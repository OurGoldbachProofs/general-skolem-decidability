import Mathlib
import Conjectures.Erdos.SkolemContactRestriction
import Conjectures.Erdos.SkolemDifferentDivisibility
import Conjectures.Erdos.SkolemRadicalLift

namespace FieldRad
open NumberField

noncomputable def mass (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) :=
  (discr K).natAbs * ∏ v ∈ S, v.maximalIdeal.asIdeal.absNorm

lemma nonvanish {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    v.maximalIdeal.asIdeal.absNorm ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot

lemma positive (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    0 < mass K S :=
  Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K))
    (Finset.prod_pos (fun v _ => Nat.pos_of_ne_zero (nonvanish v)))

lemma formula (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    Real.log (mass K S : ℝ) =
    Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) := by
  have hn (v : FinitePlace K) (_ : v ∈ S) : (v.maximalIdeal.asIdeal.absNorm : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonvanish v)
  rw [mass, Nat.cast_mul,Nat.cast_prod,Nat.cast_natAbs,Int.cast_abs,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
      (Finset.prod_ne_zero_iff.mpr hn), Real.log_prod hn]
end FieldRad

namespace FieldRad
open NumberField
lemma compareMass (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) (T : Finset (FinitePlace L))
    (hd : mass K S ^ Module.finrank K L ∣ mass L T) :
    (Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ K : ℝ) ≤
      (Real.log |(discr L : ℝ)| + ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ L : ℝ) := by
  have h0 : (0 : ℝ) < mass K S := Nat.cast_pos.mpr (positive K S)
  have h1 : (mass K S : ℝ)^Module.finrank K L ≤ (mass L T : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (positive L T) hd
  have h := Real.log_le_log (pow_pos h0 _) h1
  rw [Real.log_pow] at h
  have hk : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hl : 0 < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← formula, ← formula, div_le_div_iff₀ hk hl, ← Module.finrank_mul_finrank ℚ K L,
    Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h hk.le)
end FieldRad

namespace FieldRad
open NumberField
open scoped NumberField
lemma viaIdeal (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) (T : Finset (FinitePlace L))
    (hw : ∀ w, w ∈ T ↔ ∃ v ∈ S, Ideal.comap
      (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal)
    (hd : let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
          let J := I.map (algebraMap (𝓞 K) (𝓞 L))
          J ∣ differentIdeal (𝓞 K) (𝓞 L) * J.radical) :
    mass K S ^ Module.finrank K L ∣ mass L T := by
  have hl := Conjectures.Erdos.SkolemRadicalLift K L S T hw
  dsimp only at hd hl
  rw [hl] at hd
  have h := map_dvd Ideal.absNorm hd
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    map_prod, map_mul, map_prod] at h
  unfold mass
  rw [mul_pow, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
      mul_comm (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))), mul_assoc]
  exact mul_dvd_mul_left _ h
end FieldRad

theorem Conjectures.Erdos.SkolemRadicalDescent : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (y : Fin m → K), (∀ i, y i ≠ 0) →
    ∀ (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L)),
    (∀ v, v ∈ S ↔ ∃ i j, v (y i) ≠ v (y j)) →
    (∀ w, w ∈ T ↔ ∃ i j, w (algebraMap K L (y i)) ≠ w (algebraMap K L (y j))) →
    let d := (Module.finrank ℚ K : ℝ)
    let e := (Module.finrank ℚ L : ℝ)
    let R := (Real.log |(NumberField.discr K : ℝ)| +
      ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ)) / d
    let U := (Real.log |(NumberField.discr L : ℝ)| +
      ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / e
    R ≤ U) := by
  intro K _ _ L _ _ _ m y hy S T hs ht
  have hw := Conjectures.Erdos.SkolemContactRestriction K L m y hy S T hs ht
  exact FieldRad.compareMass K L S T
    (FieldRad.viaIdeal K L S T hw (Conjectures.Erdos.SkolemDifferentDivisibility K L S))
