import Mathlib
import Conjectures.Erdos.SkolemConfluentSamples

theorem Conjectures.Erdos.SkolemSampleDescent : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (σ : K →ₐ[ℚ] ℂ) (s k : ℕ), 1 ≤ s → 1 ≤ k →
    ∀ a : Fin s → K, Function.Injective a → (∀ i, a i ≠ 0) →
    ∀ P : Fin s → Polynomial ℂ, (∀ i, (P i).natDegree < k) →
    (∀ n < s*k, ∃ b : K, σ b = ∑ i, (P i).eval (n : ℂ) * (σ (a i))^n) →
    ∃ Q : Fin s → Polynomial K, ∀ i, (Q i).natDegree < k ∧ (Q i).map σ = P i) := by
  classical
  intro K _ _ σ s k hs hk a ha ha0 P hP hvals
  let E : (Fin s → Fin k → K) →ₗ[K] (Fin (s*k) → K) :=
    { toFun := fun u n => ∑ i, (Polynomial.ofFn k (u i)).eval (n.val : K) * (a i)^n.val
      map_add' := by
        intro u v
        ext n
        simp [Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        ext n
        simp [Polynomial.eval_smul, Finset.mul_sum, mul_assoc] }
  have hin : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hz := Conjectures.Erdos.SkolemConfluentSamples K s k hs hk a ha ha0
      (fun i => Polynomial.ofFn k (u i)) (fun i => Polynomial.ofFn_natDegree_lt hk (u i))
      (fun n hn => congrFun hu ⟨n, hn⟩)
    funext i
    apply Polynomial.injective_ofFn k
    exact (hz i).trans (Polynomial.ofFn_zero k).symm
  have hsur : Function.Surjective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_pi_fintype]; simp)).mp hin
  choose b hb using fun n : Fin (s*k) => hvals n.val n.isLt
  obtain ⟨u, hu⟩ := hsur b
  let Q : Fin s → Polynomial K := fun i => Polynomial.ofFn k (u i)
  have hd (i : Fin s) : (Q i).natDegree < k := Polynomial.ofFn_natDegree_lt hk (u i)
  have he (n : ℕ) : n < s*k →
      ∑ i, (((Q i).map σ).eval (n : ℂ) - (P i).eval (n : ℂ)) * (σ (a i))^n = 0 := by
    intro hn
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← hb ⟨n,hn⟩, ← hu]
    change _ = σ (∑ i, (Q i).eval (n : K) * a i ^ n)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rfl
  have hz := Conjectures.Erdos.SkolemConfluentSamples ℂ s k hs hk (fun i => σ (a i))
    (σ.injective.comp ha) (fun i => by simpa using ha0 i)
    (fun i => (Q i).map σ - P i)
    (fun i => lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
      (max_lt (Polynomial.natDegree_map_le.trans_lt (hd i)) (hP i)))
    (fun n hn => by simpa only [Polynomial.eval_sub] using he n hn)
  exact ⟨Q, fun i => ⟨hd i, sub_eq_zero.mp (hz i)⟩⟩
