import Mathlib
import Conjectures.Erdos.SkolemIntegralDeterminant

theorem Conjectures.Erdos.SkolemCramerHeight : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (t : ℕ) (U : ℝ), 1 ≤ U → ∀ A : Matrix (Fin t) (Fin t) K,
    (∀ i j, IsIntegral ℤ (A i j)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (A i j)‖ ≤ U) →
    A.det ≠ 0 → ∀ x : Fin t → K, (∀ i, IsIntegral ℤ (A.mulVec x i)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (A.mulVec x i)‖ ≤ U) →
    ∀ i, Height.logHeight₁ (x i) ≤ 2 * (Module.finrank ℚ K : ℝ) * Real.log ((t.factorial : ℝ) * U^t)) := by
  intro K _ _ t U hu A ha hb hd x hx hy i
  let B := A.updateCol i (A.mulVec x)
  have hA := Conjectures.Erdos.SkolemIntegralDeterminant K t U hu A ha hb
  have hB := Conjectures.Erdos.SkolemIntegralDeterminant K t U hu B
    (fun j l => by
      unfold B
      rw [Matrix.updateCol_apply]
      split
      · exact hx j
      · exact ha j l)
    (fun σ j l => by
      unfold B
      rw [Matrix.updateCol_apply]
      split
      · exact hy σ j
      · exact hb σ j l)
  have hc : B.det = A.det * x i := by
    unfold B
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have he : x i = A.det⁻¹ * B.det := by rw [hc, inv_mul_cancel_left₀ hd]
  rw [he]
  apply (Height.logHeight₁_mul_le _ _).trans
  rw [Height.logHeight₁_inv, two_mul, add_mul]
  exact add_le_add hA hB
