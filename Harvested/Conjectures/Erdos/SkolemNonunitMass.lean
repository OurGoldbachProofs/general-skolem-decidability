import Mathlib.NumberTheory.Height.NumberField

theorem Conjectures.Erdos.SkolemNonunitMass : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ x : K, x ≠ 0 → ∀ S : Finset (NumberField.FinitePlace K),
    (∀ w ∈ S, w x ≠ 1) →
    (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤ 2 * Height.logHeight₁ x) := by
  classical
  intro K _ _ x hx S hS
  have bound (y : K) (hy : y ≠ 0) :
      (∑ w ∈ S, Real.posLog (w y)) ≤ Height.logHeight₁ y := by
    rw [NumberField.logHeight₁_eq]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) ?_
    let T := S ∪ (NumberField.FinitePlace.hasFiniteMulSupport hy).toFinset
    have ht : Function.support (fun w : NumberField.FinitePlace K => Real.posLog (w y)) ⊆
        (T : Set (NumberField.FinitePlace K)) := by
      intro w hw
      apply Finset.mem_union.mpr
      right
      apply (NumberField.FinitePlace.hasFiniteMulSupport hy).mem_toFinset.mpr
      change w y ≠ 1
      intro e
      exact hw (by simp [e])
    rw [finsum_eq_sum_of_support_subset _ ht]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have localBound (w : NumberField.FinitePlace K) (hw : w ∈ S) :
      Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
        Real.posLog (w x) + Real.posLog (w x⁻¹) := by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, w x = (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ z := by
      rw [← NumberField.FinitePlace.norm_embedding_eq w x,
        NumberField.FinitePlace.norm_embedding',
        WithZeroMulInt.toNNReal_neg_apply _ ((w.maximalIdeal.valuation K).ne_zero_iff.mpr hx),
        NNReal.coe_zpow, NNReal.coe_natCast]
      exact ⟨_, rfl⟩
    have hn : z ≠ 0 := by
      intro he
      exact hS w hw (by rw [hz, he, zpow_zero])
    rw [map_inv₀, ← Real.abs_log_eq_posLog_add_posLog_inv, hz, Real.log_zpow, abs_mul]
    have ho : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) ho)
  calc
    _ ≤ ∑ w ∈ S, (Real.posLog (w x) + Real.posLog (w x⁻¹)) := Finset.sum_le_sum localBound
    _ ≤ Height.logHeight₁ x + Height.logHeight₁ x⁻¹ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (bound x hx) (bound _ (inv_ne_zero hx))
    _ = _ := by rw [Height.logHeight₁_inv, two_mul]
