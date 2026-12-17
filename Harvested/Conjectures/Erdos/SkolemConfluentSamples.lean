import Mathlib

namespace SkolemConfluentSamplesAux

open Polynomial

variable {K : Type*} [Field K]

lemma shift_degree (p : Polynomial K) :
    (p.comp (X + C 1)).natDegree = p.natDegree := by
  rw [natDegree_comp]
  simp

lemma shift_lc (p : Polynomial K) :
    (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by simp)]
  rw [(monic_X_add_C (1 : K)).leadingCoeff]
  simp

noncomputable def step (a b : K) (p : Polynomial K) : Polynomial K :=
  C a * p.comp (X + C 1) - C b * p

lemma step_bound (a b : K) (p : Polynomial K) (m : ℕ)
    (hp : p = 0 ∨ p.natDegree < m) :
    step a b p = 0 ∨ (step a b p).natDegree < m := by
  rcases hp with rfl | hp
  · simp [step]
  · right
    apply lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    apply max_lt
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rwa [shift_degree])
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hp

lemma step_same_bound (a : K) (ha : a ≠ 0) (p : Polynomial K) (m : ℕ)
    (hp : p = 0 ∨ p.natDegree < m) :
    step a a p = 0 ∨ (step a a p).natDegree < m - 1 := by
  rcases hp with rfl | hp
  · simp [step]
  by_cases hz : p = 0
  · simp [hz, step]
  by_cases hd : p.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero hd]
    simp [step]
  have hs : p.comp (X + C 1) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hz
  have he : (p.comp (X + C 1)).degree = p.degree := by
    rw [degree_eq_natDegree hs, degree_eq_natDegree hz, shift_degree]
  have hlt := degree_sub_lt_left he hs (shift_lc p)
  by_cases hq : p.comp (X + C 1) - p = 0
  · left
    simpa [step, ← mul_sub] using congrArg (fun q => C a * q) hq
  · right
    have hn : (p.comp (X + C 1) - p).natDegree < p.natDegree := by
      rw [degree_eq_natDegree hq, degree_eq_natDegree hs, shift_degree] at hlt
      exact_mod_cast hlt
    have hstep : step a a p = C a * (p.comp (X + C 1) - p) := by
      simp [step, mul_sub]
    rw [hstep, natDegree_C_mul ha]
    omega

lemma step_ne_zero (a b : K) (hab : a ≠ b) (p : Polynomial K) (hp : p ≠ 0) :
    step a b p ≠ 0 := by
  intro hz
  have hh := congrArg (fun q : Polynomial K => q.coeff p.natDegree) hz
  have hc : (p.comp (X + C 1)).coeff p.natDegree = p.leadingCoeff := by
    rw [← shift_degree p, coeff_natDegree, shift_lc]
  simp only [step, coeff_sub, coeff_C_mul, hc, coeff_natDegree, coeff_zero] at hh
  have : (a-b) * p.leadingCoeff = 0 := by linear_combination hh
  exact (mul_ne_zero (sub_ne_zero.mpr hab) (leadingCoeff_ne_zero.mpr hp)) this

lemma step_eval_sum {ι : Type*} [Fintype ι] (a : ι → K)
    (P : ι → Polynomial K) (b : K) (n : ℕ) :
    (∑ i, (step (a i) b (P i)).eval (n : K) * a i ^ n) =
      (∑ i, (P i).eval ((n+1 : ℕ) : K) * a i ^ (n+1)) -
        b * (∑ i, (P i).eval (n : K) * a i ^ n) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [step, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

variable [CharZero K]

lemma uniqueness {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) :
    ∀ (m : ι → ℕ), (∑ i, m i) = N →
    ∀ (a : ι → K), Function.Injective a → (∀ i, a i ≠ 0) →
    ∀ (P : ι → Polynomial K), (∀ i, P i = 0 ∨ (P i).natDegree < m i) →
    (∀ n : ℕ, n < N → ∑ i, (P i).eval (n : K) * a i ^ n = 0) →
    ∀ i, P i = 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m hm a ha ha0 P hP hv
    by_cases hm0 : ∀ i, m i = 0
    · intro i
      rcases hP i with h | h
      · exact h
      · have := hm0 i
        omega
    obtain ⟨j, hj⟩ := not_forall.mp hm0
    have hjpos : 0 < m j := Nat.pos_of_ne_zero hj
    let m' : ι → ℕ := fun i => if i = j then m i - 1 else m i
    have hsum : (∑ i, m' i) + 1 = N := by
      rw [← hm]
      have heq : ∀ i, m i = m' i + if i = j then 1 else 0 := by
        intro i
        by_cases h : i = j
        · subst i
          simp only [m', ↓reduceIte]
          omega
        · simp [m', h]
      conv_rhs => arg 2; ext i; rw [heq i]
      simp [Finset.sum_add_distrib]
    let Q : ι → Polynomial K := fun i => step (a i) (a j) (P i)
    have hQ : ∀ i, Q i = 0 ∨ (Q i).natDegree < m' i := by
      intro i
      by_cases h : i = j
      · subst i
        simpa [Q, m'] using step_same_bound (a j) (ha0 j) (P j) (m j) (hP j)
      · simpa [Q, m', h] using step_bound (a i) (a j) (P i) (m i) (hP i)
    have hQv : ∀ n : ℕ, n < ∑ i, m' i →
        ∑ i, (Q i).eval (n : K) * a i ^ n = 0 := by
      intro n hn
      dsimp [Q]
      rw [step_eval_sum, hv (n+1) (by omega), hv n (by omega)]
      ring
    have hQzero := ih (∑ i, m' i) (by omega) m' rfl a ha ha0 Q hQ hQv
    have hother : ∀ i, i ≠ j → P i = 0 := by
      intro i hij
      by_contra hp
      exact step_ne_zero (a i) (a j) (fun h => hij (ha h)) (P i) hp (hQzero i)
    have hjzero : P j = 0 := by
      rcases hP j with hp | hp
      · exact hp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P j)
        (f := fun n : Fin N => (n.val : K))
      · intro x y hxy
        apply Fin.ext
        exact Nat.cast_injective hxy
      · intro n
        have hn := hv n.val n.isLt
        have hs : (∑ i, (P i).eval (n.val : K) * a i ^ n.val) =
            (P j).eval (n.val : K) * a j ^ n.val := by
          apply Finset.sum_eq_single j
          · intro i _ hij
            simp [hother i hij]
          · simp
        rw [hs] at hn
        exact (mul_eq_zero.mp hn).resolve_right (pow_ne_zero _ (ha0 j))
      · simp only [Fintype.card_fin]
        have hle : m j ≤ ∑ i, m i := Finset.single_le_sum (fun i _ => Nat.zero_le (m i))
          (Finset.mem_univ j)
        omega
    intro i
    by_cases h : i = j
    · simpa [h] using hjzero
    · exact hother i h

end SkolemConfluentSamplesAux

theorem Conjectures.Erdos.SkolemConfluentSamples : (∀ (K : Type) [Field K] [CharZero K] (s k : ℕ), 1 ≤ s → 1 ≤ k →
  ∀ α : Fin s → K, Function.Injective α → (∀ i, α i ≠ 0) →
  ∀ P : Fin s → Polynomial K, (∀ i, (P i).natDegree < k) →
  (∀ n : ℕ, n < s*k → (∑ i : Fin s, (P i).eval (n : K) * (α i)^n) = 0) →
  ∀ i, P i = 0) := by
  classical
  intro K _ _ s k hs hk a ha ha0 P hP hv
  exact SkolemConfluentSamplesAux.uniqueness (s*k) (fun _ => k)
    (by simp) a ha ha0 P (fun i => Or.inr (hP i)) hv
