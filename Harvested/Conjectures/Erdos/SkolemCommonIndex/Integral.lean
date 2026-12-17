import Mathlib

open Finset Matrix
namespace TailBound
noncomputable section

def arg (h d : ℕ) (i j : Fin (d+1)) := h - d + i.val + (d - j.val)

def clear (v : ℕ → ℤ) (N t z : ℕ) : ℤ :=
  v z * ∏ x ∈ (range (N+1)).erase z, ((x : ℤ) - t)

def block (v : ℕ → ℤ) (h d t : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  Matrix.of fun i j => clear v (h+d) t (arg h d i j)

theorem zero_det {v : ℕ → ℤ} {n h d : ℕ} (hd : d ≤ h) (w : ℕ → ℂ)
    (hv : ∀ x, (v x : ℂ) = ((x : ℂ) - n) * w x)
    (hw : (Matrix.of fun i j => w (arg h d i j)).det = 0) :
    (block v h d n).det = 0 := by
  let c := ∏ x ∈ range (h+d+1), ((x : ℂ) - n)
  have he : (Int.castRingHom ℂ).mapMatrix (block v h d n) =
      c • (Matrix.of fun i j => w (arg h d i j)) := by
    ext i j
    let z := arg h d i j
    have hz : z ∈ range (h+d+1) := by
      rw [mem_range]; unfold z arg; omega
    change (↑(clear v (h+d) n z) : ℂ) = c * w z
    unfold clear
    push_cast
    rw [hv, mul_right_comm, Finset.mul_prod_erase _ (fun x : ℕ => (x : ℂ) - n) hz]
  have e := RingHom.map_det (Int.castRingHom ℂ) (block v h d n)
  rw [he, det_smul, hw, mul_zero] at e
  exact Int.cast_eq_zero.mp (show ((block v h d n).det : ℂ) = 0 from e)

theorem diag_det {v : ℕ → ℤ} {h d : ℕ} (hd : d ≤ h) :
    (block v h d h).det = (clear v (h+d) h h)^(d+1) := by
  have he : block v h d h = diagonal (fun _ : Fin (d+1) => clear v (h+d) h h) := by
    ext i j
    rw [block, of_apply, diagonal_apply]
    split_ifs with hij
    · rw [show arg h d i j = h by subst j; unfold arg; omega]
    · have hz : h ∈ (range (h+d+1)).erase (arg h d i j) := by
        rw [mem_erase,mem_range]
        have : i.val ≠ j.val := fun e => hij (Fin.ext e)
        unfold arg; omega
      unfold clear
      rw [prod_eq_zero hz (by simp), mul_zero]
  rw [he, det_diagonal]
  simp

theorem div_det {v : ℕ → ℤ} {n h d : ℕ} (hd : d ≤ h)
    (hz : (block v h d n).det = 0) :
    ((n : ℤ) - h) ∣ (clear v (h+d) h h)^(d+1) := by
  have hm : (n : ℤ) ≡ h [ZMOD (n : ℤ) - h] := by
    rw [Int.modEq_iff_dvd, ← neg_sub (n : ℤ) (h : ℤ)]; exact dvd_neg.mpr (dvd_refl ((n : ℤ) - h))
  have he : (block v h d n).det ≡ (block v h d h).det [ZMOD (n : ℤ) - h] := by
    rw [det_apply', det_apply']
    apply Int.ModEq.sum
    intro σ _
    apply Int.ModEq.mul (Int.ModEq.refl _)
    apply Int.ModEq.prod
    intro i _
    simp only [block, of_apply, clear]
    apply Int.ModEq.mul (Int.ModEq.refl _)
    exact Int.ModEq.prod (fun x _ => (Int.ModEq.refl _).sub hm)
  rw [hz, diag_det hd, Int.modEq_iff_dvd, sub_zero] at he
  exact he

theorem bound_det {v : ℕ → ℤ} {n h d : ℕ} (hd : d ≤ h)
    (hz : (block v h d n).det = 0) (hv : v h ≠ 0) :
    n ≤ h + ((v h).natAbs * (h+d+1)^(h+d+1))^(d+1) := by
  have hp : clear v (h+d) h h ≠ 0 := by
    apply mul_ne_zero hv
    exact prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr
      (fun e => (mem_erase.mp hx).1 (Int.ofNat_injective e))
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (pow_ne_zero (d+1) hp))
    (Int.natAbs_dvd_natAbs.mpr (div_det hd hz))
  rw [Int.natAbs_pow, clear, Int.natAbs_mul, Int.natAbs_prod] at hh
  have hprod : (∏ x ∈ (range (h+d+1)).erase h, ((x : ℤ) - h).natAbs) ≤ (h+d+1)^(h+d+1) := by
    refine le_trans (Finset.prod_le_prod (fun x hx => show ((x : ℤ) - h).natAbs ≤ h+d+1 from ?_)) ?_
    · have := mem_range.mp (mem_erase.mp hx).2
      omega
    · rw [prod_const]
      exact Nat.pow_le_pow_right (by omega) (card_erase_le.trans (card_range _).le)
  have hi := hh.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hprod) _)
  omega
end
end TailBound
