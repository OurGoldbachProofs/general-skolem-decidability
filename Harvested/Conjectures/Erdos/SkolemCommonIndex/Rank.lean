import Mathlib

namespace TailBound
open Polynomial Matrix Finset
noncomputable section

def seqVal {s : ℕ} (a : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℕ) : ℂ :=
  ∑ i, (Q i).eval (x : ℂ) * a i ^ x

theorem singular {s k d : ℕ} (h : s*k ≤ d) (a : Fin s → ℂ)
    (Q : Fin s → ℂ[X]) (hQ : ∀ i, (Q i).natDegree < k)
    (f g : Fin (d+1) → ℕ) :
    (Matrix.of fun i j => seqVal a Q (f i + g j)).det = 0 := by
  let A : Matrix (Fin (d+1)) (Fin s × Fin k) ℂ := Matrix.of fun i t =>
    (taylor (f i : ℂ) (Q t.1)).coeff t.2.val * a t.1 ^ f i
  let B : Matrix (Fin s × Fin k) (Fin (d+1)) ℂ := Matrix.of fun t j =>
    (g j : ℂ) ^ t.2.val * a t.1 ^ g j
  have heq : (Matrix.of fun i j => seqVal a Q (f i + g j)) = A * B := by
    ext i j
    rw [of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    unfold seqVal
    apply sum_congr rfl
    intro u _
    rw [Nat.cast_add, add_comm (f i : ℂ), ← taylor_eval, pow_add,
        eval_eq_sum_range' (n := k) (by rw [natDegree_taylor]; exact hQ u),
        ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    apply sum_congr rfl
    intro v _
    simp only [A,B,of_apply]
    ring
  rw [heq]
  by_contra hne
  have hle := (rank_mul_le_right A B).trans (rank_le_card_height B)
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det (A * B)).mpr (isUnit_iff_ne_zero.mpr hne)),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
  omega

theorem factorSeq {s k : ℕ} (n : ℕ) (v : ℕ → ℤ) (a : Fin s → ℂ) (P : Fin s → ℂ[X])
    (hp : ∀ i, P i ≠ 0 ∧ (P i).natDegree < k)
    (hv : ∀ x : ℕ, (v x : ℂ) = seqVal a P x)
    (hr : ∀ i, (P i).eval (n : ℂ) = 0) :
    ∃ Q : Fin s → ℂ[X], (∀ i, (Q i).natDegree < k) ∧
      ∀ x : ℕ, (v x : ℂ) = ((x : ℂ) - n) * seqVal a Q x := by
  choose Q hQ using fun i => (dvd_iff_isRoot.mpr (show (P i).IsRoot (n : ℂ) from hr i))
  refine ⟨Q, fun i => lt_of_le_of_lt (natDegree_le_of_dvd
    ⟨_,(hQ i).trans (mul_comm _ _)⟩ (hp i).1) (hp i).2, ?_⟩
  intro x
  rw [hv, seqVal, seqVal, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
end
end TailBound
