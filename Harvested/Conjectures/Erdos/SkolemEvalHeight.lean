import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.GCongr

open Height Height.AdmissibleAbsValues

private lemma sk_eval_local {K : Type} [Field K] (d n : ℕ)
    (P : Polynomial K) (hp : P.natDegree ≤ d) (v : AbsoluteValue K ℝ) :
    let c := fun j : Option (Fin (d+1)) => j.elim (1 : K) (fun i => P.coeff i.val)
    let m := ⨆ j, v (c j)
    max (v (P.eval (n:K))) 1 ≤ ((d:ℝ)+1) * ((n:ℝ)+2)^d * m ∧
    (IsNonarchimedean v → max (v (P.eval (n:K))) 1 ≤ m) := by
  intro c m
  have hm : 1 ≤ m := Finite.le_ciSup_of_le none (by simp [c])
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hc (i : ℕ) (hi : i ∈ Finset.range (d+1)) : v (P.coeff i) ≤ m :=
    Finite.le_ciSup_of_le (some ⟨i, Finset.mem_range.mp hi⟩) le_rfl
  have hv (k : ℕ) : v (k : K) ≤ (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (v.add_le _ _).trans (add_le_add ih (by simp))
  have hn : (1:ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hd : (1:ℝ) ≤ d + 1 := by simp
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  constructor
  · refine max_le ?_ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hn)) hm)
    refine (v.sum_le _ _).trans ?_
    calc
      _ ≤ (Finset.range (d+1)).card • (((n:ℝ)+2)^d * m) := by
        apply Finset.sum_le_card_nsmul
        intro i hi
        rw [map_mul, map_pow, mul_comm]
        refine mul_le_mul ?_ (hc i hi) (v.nonneg _) (by positivity)
        exact (pow_le_pow_left₀ (v.nonneg _) ((hv n).trans (by simp)) _).trans
          (pow_le_pow_right₀ hn (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add_one, mul_assoc]
  · intro h
    refine max_le ?_ hm
    have hs := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)
    refine (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ ?_)
    intro i hi
    have hn' : v (n:K) ≤ 1 := h.apply_natCast_le_one (by simp) (by simp)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hn')).trans (hc i hi)

theorem Conjectures.Erdos.SkolemEvalHeight : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (d n : ℕ) (P : Polynomial K), P.natDegree ≤ d →
    let c := fun j : Option (Fin (d+1)) => j.elim (1 : K) (fun i => P.coeff i.val)
    Height.logHeight₁ (P.eval (n : K)) ≤ Height.logHeight c +
      (Module.finrank ℚ K : ℝ) * (Real.log ((d : ℝ)+1) + d * Real.log ((n : ℝ)+2))) := by
  classical
  intro K _ _ d n P hp c
  have hc : c ≠ 0 := by
    intro h
    simpa [c] using congrFun h none
  let B : ℝ := ((d:ℝ)+1) * ((n:ℝ)+2)^d
  have hpB : 0 < B := by unfold B; positivity
  have hM : mulHeight₁ (P.eval (n:K)) ≤ B ^ totalWeight K * mulHeight c := by
    rw [mulHeight₁_eq, mulHeight_eq hc, ← mul_assoc, totalWeight,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => le_trans zero_le_one (le_max_right ..)) ?_
    · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => le_trans zero_le_one
        (le_max_right ..)) (fun v _ => (sk_eval_local d n P hp v).1)
    · exact finprod_le_finprod₀ (by fun_prop) (fun v => le_trans zero_le_one (le_max_right ..))
        (by fun_prop) (fun v => (sk_eval_local d n P hp v.val).2 (isNonarchimedean _ v.prop))
    · refine Multiset.prod_map_nonneg (fun v _ => mul_nonneg hpB.le ?_)
      exact Finite.le_ciSup_of_le none (v.nonneg _)
  refine (Real.log_le_log (mulHeight₁_pos _) hM).trans_eq ?_
  rw [Real.log_mul (pow_ne_zero _ hpB.ne') (mulHeight_ne_zero c), Real.log_pow,
    NumberField.totalWeight_eq_finrank, add_comm, logHeight_eq_log_mulHeight]
  unfold B
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
