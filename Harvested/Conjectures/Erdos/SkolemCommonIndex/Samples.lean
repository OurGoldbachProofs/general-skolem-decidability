import Mathlib

open Polynomial Finset
namespace TailBound
noncomputable section

variable {s : ℕ} (a : Fin s → ℂ)

def delta (j i : Fin s) (P : ℂ[X]) := C (a i) * taylor 1 P - C (a j) * P

theorem step_bound (ha : ∀ i, a i ≠ 0) (j i : Fin s) (P : ℂ[X]) (d : ℕ)
    (hp : P ≠ 0 → P.natDegree < d) (hne : delta a j i P ≠ 0) :
    (delta a j i P).natDegree < if i = j then d - 1 else d := by
  have hP : P ≠ 0 := by intro h; simp [delta,h] at hne
  split_ifs with h
  · subst i
    have hlt := degree_sub_lt_left
      (p := C (a j) * taylor (1 : ℂ) P) (q := C (a j) * P)
      (by rw [degree_C_mul (ha j), degree_C_mul (ha j), degree_taylor])
      (mul_ne_zero (C_ne_zero.mpr (ha j)) ((taylor_eq_zero _ _).not.mpr hP))
      (by simp only [leadingCoeff_mul, leadingCoeff_taylor])
    change (delta a j j P).degree < _ at hlt
    rw [degree_eq_natDegree hne, degree_C_mul (ha j), degree_taylor, degree_eq_natDegree hP] at hlt
    have hnat : (delta a j j P).natDegree < P.natDegree := by exact_mod_cast hlt
    specialize hp hP
    omega
  · unfold delta
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_C_mul (ha i), natDegree_C_mul (ha j), natDegree_taylor, max_self]
    exact hp hP

theorem step_ne (i j : Fin s) (P : ℂ[X]) (hp : P ≠ 0) (hij : a i ≠ a j) :
    delta a j i P ≠ 0 := by
  intro h
  have he := congrArg leadingCoeff (sub_eq_zero.mp h)
  simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_taylor] at he
  exact hij (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) he)

theorem samples (ha : ∀ i, a i ≠ 0) (hin : Function.Injective a) (i : Fin s)
    (b : ℕ) (m : ℕ) (d : Fin s → ℕ) (P : Fin s → ℂ[X])
    (hd : (∑ j, d j) ≤ m) (hp : ∀ j, P j ≠ 0 → (P j).natDegree < d j)
    (hi : P i ≠ 0) :
    ∃ l < m, (∑ j, (P j).eval ((b+l : ℕ) : ℂ) * a j ^ (b+l)) ≠ 0 := by
  induction m generalizing d P with
  | zero =>
    have H := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := hp i hi
    omega
  | succ m ih =>
    by_cases hex : ∃ j, j ≠ i ∧ P j ≠ 0
    · obtain ⟨j,hji,hj⟩ := hex
      let e : Fin s → ℕ := fun t => if t = j then d t - 1 else d t
      have hlt : (∑ t, e t) < ∑ t, d t := by
        apply sum_lt_sum
        · intro t _
          simp only [e]; split <;> omega
        · refine ⟨j,mem_univ _,?_⟩
          have := hp j hj
          simp only [e, if_pos rfl]; omega
      obtain ⟨l,hl,hval⟩ := ih e (fun t => delta a j t (P t)) (by omega)
        (fun t => step_bound a ha j t (P t) (d t) (hp t))
        (step_ne a i j (P i) hi (hin.ne hji.symm))
      by_contra! h
      apply hval
      calc
        _ = (∑ t, (P t).eval ((b+(l+1) : ℕ) : ℂ) * a t ^ (b+(l+1))) -
              a j * (∑ t, (P t).eval ((b+l : ℕ) : ℂ) * a t ^ (b+l)) := by
          rw [Finset.mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro t _
          rw [← Nat.add_assoc, pow_succ]
          simp only [delta, eval_sub, eval_mul, eval_C, taylor_eval, Nat.cast_add, Nat.cast_one]
          ring
        _ = 0 := by rw [h _ (by omega), h l (by omega), mul_zero, sub_zero]
    · by_contra! h
      apply hi
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P i)
        (f := fun l : Fin (m+1) => ((b+l.val : ℕ) : ℂ))
      · intro x y he
        exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective (R := ℂ) he))
      · intro l
        have H := h l.val l.isLt
        rw [sum_eq_single i] at H
        · exact (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ (ha i))
        · intro j _ hji
          rw [show P j = 0 from by_contra fun hj => hex ⟨j,hji,hj⟩, eval_zero, zero_mul]
        · simp
      · rw [Fintype.card_fin]
        exact lt_of_lt_of_le (hp i hi)
          ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hd)
end
end TailBound
