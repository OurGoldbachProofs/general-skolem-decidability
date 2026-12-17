import Mathlib.NumberTheory.Height.NumberField

private lemma localMass : (by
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

open Finset

theorem Conjectures.Erdos.SkolemOrbitContact : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (m n : ℕ) (a b : Fin m → K), (∀ i, a i ≠ 0 ∧ b i ≠ 0) →
    let y := fun i => b i * (a i)^n
    ∀ S : Finset (NumberField.FinitePlace K),
    (∀ w ∈ S, ∃ i j, w (y i) ≠ w (y j)) →
    (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤
      2 * ∑ i, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) := by
  classical
  intro K _ _ m n a b hn y S h
  let wgt := fun w : NumberField.FinitePlace K => Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)
  have w0 : ∀ w, 0 ≤ wgt w := by
    intro w
    apply Real.log_nonneg
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  let c := fun x : K => fun w : NumberField.FinitePlace K => if w x ≠ 1 then wgt w else 0
  have c0 : ∀ x w, 0 ≤ c x w := by
    intro x w
    dsimp only [c]
    split
    · exact w0 w
    · exact le_rfl
  have ub : ∀ x : K, x ≠ 0 → (∑ w ∈ S, c x w) ≤ 2 * Height.logHeight₁ x := by
    intro x hx
    simpa only [sum_filter, c, wgt] using
      localMass K x hx (S.filter fun w => w x ≠ 1) (fun w hw => (mem_filter.mp hw).2)
  calc
    _ ≤ ∑ w ∈ S, ∑ i, (c (a i) w + c (b i) w) := by
      refine sum_le_sum ?_
      intro w hw
      obtain ⟨i, j, hij⟩ := h w hw
      have ex : ∃ k, w (a k) ≠ 1 ∨ w (b k) ≠ 1 := by
        by_contra! hall
        apply hij
        simp [y, map_mul, map_pow, (hall i).1, (hall i).2, (hall j).1, (hall j).2]
      obtain ⟨k, hk⟩ := ex
      change wgt w ≤ _
      refine le_trans ?_ (single_le_sum (f := fun r => c (a r) w + c (b r) w)
        (fun r _ => add_nonneg (c0 _ _) (c0 _ _)) (mem_univ k))
      rcases hk with ha | hb
      · exact le_add_of_le_of_nonneg (by simp [c, ha]) (c0 _ _)
      · exact le_add_of_nonneg_of_le (c0 _ _) (by simp [c, hb])
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib, mul_add]
      exact add_le_add (ub _ (hn i).1) (ub _ (hn i).2)
