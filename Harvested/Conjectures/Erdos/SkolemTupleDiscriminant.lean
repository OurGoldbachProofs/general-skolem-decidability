import Mathlib
import Conjectures.Erdos.SkolemGridSeparator

open Module NumberField Finset
open scoped Matrix Pointwise NumberField

namespace SkPower
-- The integral-basis comparison follows BK.bound in Beal55KummerRealization.
lemma compare_abs (K : Type) [Field K] [NumberField K]
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → K)
    (hi : ∀ i, IsIntegral ℤ (s i)) (hd : Algebra.discr ℚ s ≠ 0) :
    |(NumberField.discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ s)‖ := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let P : Matrix I I ℤ := fun i j => (RingOfIntegers.basis K).repr ⟨s i, hi i⟩ j
  let Q : Matrix I I ℚ := P.map (algebraMap ℤ ℚ)
  let B := integralBasis K
  have hv : Q.map (algebraMap ℚ K) *ᵥ (B : I → K) = s := by
    funext i
    change (∑ j, algebraMap ℚ K (algebraMap ℤ ℚ (P i j)) * B j) = s i
    calc
      _ = ∑ j, B.repr (s i) j • B j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def]
        exact congrArg (fun c : ℚ => algebraMap ℚ K c * B j)
          (integralBasis_repr_apply K ⟨s i, hi i⟩ j).symm
      _ = _ := B.sum_repr (s i)
  have hc : Algebra.discr ℚ s = (P.det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [NumberField.coe_discr, ← hv, Algebra.discr_of_matrix_mulVec]
    have he : Q.det = (P.det : ℚ) := by
      exact ((algebraMap ℤ ℚ).map_det P).symm
    rw [he]
  have hp : P.det ≠ 0 := by
    intro h
    exact hd (by rw [hc, h]; simp)
  have hpabs : (1 : ℤ) ≤ |P.det| := by
    rcases le_total 0 P.det with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hpR : (1 : ℝ) ≤ |(P.det : ℝ)| := by exact_mod_cast hpabs
  have hp2 : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    simpa using one_le_pow₀ hpR (n := 2)
  have hcR : (Algebra.discr ℚ s : ℝ) = (P.det : ℝ)^2 * (NumberField.discr K : ℝ) := by
    rw [hc]; push_cast; rfl
  calc
    |(NumberField.discr K : ℝ)| ≤ (P.det : ℝ)^2 * |(NumberField.discr K : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hp2
    _ = |(Algebra.discr ℚ s : ℝ)| := by
      rw [hcR, abs_mul, abs_of_nonneg (sq_nonneg (P.det : ℝ))]
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ s)‖ := by
      change _ = ‖((Algebra.discr ℚ s : ℚ) : ℂ)‖
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma pairs (n : ℕ) (hn : 1 ≤ n) :
    (∑ i : Fin n, (Ioi i).card) * 2 = n * (n - 1) := by
  rw [← @Nat.cast_inj ℚ, Nat.cast_mul, Nat.cast_sum]
  have ht : ∀ x : Fin n, ↑x + 1 ≤ n := by simp [Fin.is_lt]
  simp_rw [Fin.card_Ioi, Nat.sub_sub, add_comm 1]
  simp only [Nat.cast_sub, ht, Finset.card_fin, nsmul_eq_mul, sum_const, sum_sub_distrib,
    Nat.cast_add, Nat.cast_one, sum_add_distrib, mul_one]
  rw [← Nat.cast_sum, ← @Finset.sum_range ℕ _ n fun i => i, sum_range_id]
  have h₂ : 2 ∣ n * (n - 1) := n.even_mul_pred_self.two_dvd
  rw [Nat.cast_div h₂ (by norm_num : (2:ℚ) ≠ 0)]
  push_cast [hn]
  ring

end SkPower

theorem SkPower.local_bound : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (x : K) (R : ℝ), 1 ≤ R → IsIntegral ℤ x →
    Function.Injective (fun σ : K →ₐ[ℚ] ℂ => σ x) →
    (∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R) →
    let d := Module.finrank ℚ K
    |(NumberField.discr K : ℝ)| ≤ (2 * R)^(d*(d-1))) := by
  classical
  intro K _ _ x R hr hi hinj hb
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let n := finrank ℚ K
  have hn : 1 ≤ n := Module.finrank_pos
  have hcard : Fintype.card I = n := (finrank_eq_card_basis (integralBasis K)).symm
  let f : I ≃ Fin n := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin n).symm)
  let e : Fin n ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((Fintype.card_fin n).trans (AlgHom.card ℚ K ℂ).symm)
  let s : I → K := fun i => x ^ (f i).val
  let v : Fin n → ℂ := fun j => e j x
  have he : algebraMap ℚ ℂ (Algebra.discr ℚ s) = (Matrix.vandermonde v).det ^ 2 := by
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ s (f.trans e)]
    have hM : Algebra.embeddingsMatrixReindex ℚ ℂ s (f.trans e) =
        Matrix.reindex f.symm f.symm (Matrix.vandermonde v)ᵀ := by
      ext i j
      change e (f j) (x ^ (f i).val) = (e (f j) x) ^ (f i).val
      rw [map_pow]
    rw [hM, Matrix.det_reindex_self, Matrix.det_transpose]
  have hv : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hinj.comp e.injective)
  have hd : Algebra.discr ℚ s ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hv (he.symm.trans (by rw [h,map_zero]))
  refine (SkPower.compare_abs K s (fun i => hi.pow _) hd).trans ?_
  rw [he, norm_pow, Matrix.det_vandermonde, norm_prod]
  have hp : (∏ i : Fin n, ‖∏ j ∈ Ioi i, (v j - v i)‖) ≤
      (2 * R) ^ (∑ i : Fin n, (Ioi i).card) := by
    rw [← prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_prod, ← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    exact (norm_sub_le _ _).trans ((add_le_add (hb (e j)) (hb (e i))).trans_eq (two_mul R).symm)
  change _ ≤ (2 * R) ^ (n * (n - 1))
  rw [← SkPower.pairs n hn, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hp 2

open Module NumberField Finset

theorem Conjectures.Erdos.SkolemTupleDiscriminant : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (k D : ℕ), 1 ≤ k → Module.finrank ℚ K ≤ D →
    ∀ (x : Fin k → K) (R : ℝ), 1 ≤ R → (∀ i, IsIntegral ℤ (x i)) →
    Function.Injective (fun σ : K →ₐ[ℚ] ℂ => fun i => σ (x i)) →
    (∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (x i)‖ ≤ R) →
    Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
      ((D : ℝ)-1) * Real.log (2 * k * (D : ℝ)^2 * R)) := by
  classical
  intro K _ _ k D hk hd x R hr hi hinj hb
  let d := finrank ℚ K
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hdD : d ≤ D := hd
  have he : Fintype.card (Fin d) = Fintype.card (K →ₐ[ℚ] ℂ) :=
    (Fintype.card_fin d).trans (AlgHom.card ℚ K ℂ).symm
  let e := Fintype.equivOfCardEq he
  let v : Fin d → Fin k → ℂ := fun j i => e j (x i)
  have hv : Function.Injective v := hinj.comp e.injective
  obtain ⟨c,hc,hs⟩ := Conjectures.Erdos.SkolemGridSeparator k d v hv
  let y := ∑ i, (c i : K) * x i
  have hy : IsIntegral ℤ y := by
    apply IsIntegral.sum
    exact fun i _ => (isIntegral_natCast (R := ℤ) (c i)).mul (hi i)
  have hyσ (σ : K →ₐ[ℚ] ℂ) : σ y = ∑ i, (c i : ℂ) * σ (x i) := by
    simp [y,map_sum]
  have hj : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => σ y) := by
    intro σ τ h
    obtain ⟨a,rfl⟩ := e.surjective σ
    obtain ⟨b,rfl⟩ := e.surjective τ
    change e a y = e b y at h
    rw [hyσ,hyσ] at h
    exact congrArg e (hs h)
  let S := (k:ℝ) * (D:ℝ)^2 * R
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hDr : 1 ≤ (D:ℝ) := by exact_mod_cast hd1.trans hdD
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hkr (one_le_pow₀ hDr)) hr
  have hB (σ : K →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ S := by
    rw [hyσ]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, (D:ℝ)^2 * R := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul,Complex.norm_natCast]
        have hc' : (c i:ℝ) ≤ (D:ℝ)^2 := by
          exact_mod_cast (hc i).trans (Nat.pow_le_pow_left hdD 2)
        exact mul_le_mul hc' (hb σ i) (norm_nonneg _) (sq_nonneg _)
      _ = S := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; unfold S; ring
  have hbound := SkPower.local_bound K y S hS hy hj hB
  have hpos : 0 < |(discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hl := Real.log_le_log hpos hbound
  change Real.log |(discr K:ℝ)| ≤ Real.log ((2*S)^(d*(d-1))) at hl
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one] at hl
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd1
  have hle : (d:ℝ) - 1 ≤ (D:ℝ) - 1 := by gcongr
  have hlog : 0 ≤ Real.log (2*S) := Real.log_nonneg (by linarith)
  have hS' : 2 * (k:ℝ) * (D:ℝ)^2 * R = 2*S := by unfold S; ring
  rw [hS',div_le_iff₀ hdr]
  refine hl.trans ?_
  calc
    _ = ((d:ℝ)-1) * Real.log (2*S) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlog) hdr.le
