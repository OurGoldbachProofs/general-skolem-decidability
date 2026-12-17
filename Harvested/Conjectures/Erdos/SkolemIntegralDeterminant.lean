import Mathlib

open NumberField Finset

theorem Conjectures.Erdos.SkolemIntegralDeterminant : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (t : ℕ) (U : ℝ), 1 ≤ U → ∀ A : Matrix (Fin t) (Fin t) K,
    (∀ i j, IsIntegral ℤ (A i j)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (A i j)‖ ≤ U) →
    Height.logHeight₁ A.det ≤ (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)) := by
  classical
  intro K _ _ t U hu A hi hb
  have hint : IsIntegral ℤ A.det := by
    rw [Matrix.det_apply]
    refine IsIntegral.sum _ fun σ _ => ?_
    exact (IsIntegral.prod _ (fun i _ => hi (σ i) i)).zsmul (Equiv.Perm.sign σ : ℤ)
  have hf (v : FinitePlace K) : Real.posLog (v A.det) = 0 := by
    rw [Real.posLog_eq_zero_iff, ← v.norm_embedding_eq, abs_of_nonneg (norm_nonneg _)]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨A.det,hint⟩ : RingOfIntegers K)
  have hu0 : 0 < U := by linarith
  have he (w : InfinitePlace K) : w A.det ≤ (t.factorial : ℝ) * U^t := by
    rw [← w.norm_embedding_eq, Matrix.det_apply', map_sum]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin t), U^t := by
        refine sum_le_sum fun σ _ => ?_
        rw [map_mul, map_intCast, map_prod, norm_mul, norm_prod]
        have hsign : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
        rw [hsign, one_mul]
        calc
          _ ≤ ∏ _i : Fin t, U := prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => hb w.embedding.toRatAlgHom (σ i) i)
          _ = _ := by simp
      _ = _ := by simp [Fintype.card_perm]
  rw [NumberField.logHeight₁_eq]
  simp_rw [hf]
  rw [finsum_zero, add_zero, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.posLog_eq_log_max_one (by rw [← w.norm_embedding_eq]; positivity)]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos t) (one_le_pow₀ hu))
      (he w))
