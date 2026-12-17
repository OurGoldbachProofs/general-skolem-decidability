import Mathlib

theorem Conjectures.Erdos.SkolemInputEnvelope : (by
  classical
  exact
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ r : ℕ, r < L →
  let U := (1+k^2)^k * (1+M)^(L*k^2) * M * (k*M)^(k+L*(k^2+1))
  ∀ n < k^2, (u (k+r+L*n)).natAbs ≤ U ∧
    ∀ (z : ℂ), ‖z‖ ≤ 1 + (M : ℝ) → ∀ j < k,
      ‖(n : ℂ)^j * (z^L)^n‖ ≤ (U : ℝ)) := by
  classical
  intro k hk L c u hu M hM hc hi r hr U n hn
  have hm : 1 ≤ M := by omega
  have hb : 0 < k * M := Nat.mul_pos hk hm
  have hsum (f : Fin k → ℤ) (s : Finset (Fin k)) :
      (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add le_rfl ih)
  have bound (t : ℕ) : (u t).natAbs ≤ M * (k*M)^t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < k
      · exact (hi t ht).trans (Nat.le_mul_of_pos_right _ (pow_pos hb _))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
      have he : k + d = d + k := Nat.add_comm _ _
      rw [he, hu]
      calc
        _ ≤ ∑ i : Fin k, (c i * u (d+i.val)).natAbs :=
          hsum (fun i => c i * u (d+i.val)) Finset.univ
        _ ≤ ∑ _i : Fin k, M * (M * (k*M)^(d+k-1)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Int.natAbs_mul]
          have hil : d + i.val < k + d := by omega
          exact Nat.mul_le_mul (hc i) ((ih _ hil).trans
            (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hb (by omega))))
        _ = k * (M * (M * (k*M)^(d+k-1))) := by simp
        _ = M * (k*M)^(d+k) := by
          have hp : (k*M)^(d+k) = (k*M)^(d+k-1) * (k*M) := by
            rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d+k by omega)]
          rw [hp]
          ring
  have hln : L*n ≤ L*k^2 := Nat.mul_le_mul_left L hn.le
  constructor
  · have ht : k+r+L*n ≤ k+L*(k^2+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    apply (bound _).trans
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left M (by positivity :
      0 < (1+k^2)^k * (1+M)^(L*k^2))) (Nat.pow_le_pow_right hb ht)
  · intro z hz j hj
    have hsmall : (1+k^2)^k * (1+M)^(L*k^2) ≤ U := by
      exact (Nat.le_mul_of_pos_right _ hm).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hb _))
    rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
      ← pow_mul]
    calc
      _ ≤ ((1 : ℝ) + (k : ℝ)^2)^k * (1 + (M : ℝ))^(L*k^2) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · have hnk : (n : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast hn.le
          exact (pow_le_pow_left₀ (by positivity) (show (n : ℝ) ≤ 1 + (k : ℝ)^2
            by linarith) j).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg (k : ℝ))) hj.le)
        · exact (pow_le_pow_left₀ (norm_nonneg z) hz (L*n)).trans
            (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg M)) hln)
      _ ≤ (U : ℝ) := by exact_mod_cast hsmall
