import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Conjectures.Erdos.SkolemExplicitHeightGapProof

open Polynomial NumberField

private lemma norm_coeff_prod_linear_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ∀ j : ℕ, ‖(∏ i ∈ s, (C (u i) * X - C (v i))).coeff j‖ ≤
      (s.card.choose j : ℝ) * ∏ i ∈ s, max ‖u i‖ ‖v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rcases j with _ | j
    · simp
    · simp [Polynomial.coeff_one]
  | @insert a s has ih =>
    intro j
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.prod_insert has]
    set Q : Polynomial ℂ := ∏ i ∈ s, (C (u i) * X - C (v i))
    set M : ℝ := ∏ i ∈ s, max ‖u i‖ ‖v i‖
    have hM_nonneg : 0 ≤ M := Finset.prod_nonneg fun i _ => le_max_of_le_left (norm_nonneg _)
    have hmul : (C (u a) * X - C (v a)) * Q = C (u a) * (X * Q) - C (v a) * Q := by ring
    rw [hmul, coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases j with _ | j
    · rw [coeff_X_mul_zero, mul_zero, zero_sub, norm_neg, norm_mul, Nat.choose_zero_right]
      have h0 := ih 0
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
      have h1 : ‖v a‖ * ‖Q.coeff 0‖ ≤ max ‖u a‖ ‖v a‖ * M :=
        mul_le_mul (le_max_right _ _) h0 (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
      simpa using h1
    · rw [coeff_X_mul, Nat.choose_succ_succ, Nat.cast_add]
      have hle1 : ‖u a * Q.coeff j‖ ≤ max ‖u a‖ ‖v a‖ * ((s.card.choose j : ℝ) * M) := by
        rw [norm_mul]
        exact mul_le_mul (le_max_left _ _) (ih j) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
      have hle2 : ‖v a * Q.coeff (j + 1)‖ ≤ max ‖u a‖ ‖v a‖ * ((s.card.choose (j + 1) : ℝ) * M) := by
        rw [norm_mul]
        exact mul_le_mul (le_max_right _ _) (ih (j + 1)) (norm_nonneg _)
          (le_max_of_le_left (norm_nonneg _))
      have htri := norm_sub_le (u a * Q.coeff j) (v a * Q.coeff (j + 1))
      linarith

private lemma prod_embeddings_max_eq_infinitePlace (K : Type) [Field K] [NumberField K]
    (a : 𝓞 K) (n : ℕ) :
    (∏ φ : K →+* ℂ, max ‖(n : ℂ)‖ ‖φ (a : K)‖) =
      ∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (n : K)] i)) ^ v.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => max ‖(n : ℂ)‖ ‖φ (a : K)‖)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hfiber : ∀ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = v),
      max ‖(n : ℂ)‖ ‖φ (a : K)‖ = ⨆ i : Fin 2, v (![(a : K), (n : K)] i) := by
    intro φ hφ
    have hmk : InfinitePlace.mk φ = v := (Finset.mem_filter.mp hφ).2
    have hva : v (a : K) = ‖φ (a : K)‖ := by rw [← hmk]; rfl
    have hvn : v (n : K) = ‖(n : ℂ)‖ := by
      rw [← hmk]
      change ‖φ (n : K)‖ = ‖(n : ℂ)‖
      rw [map_natCast]
    have hsup : (⨆ i : Fin 2, v (![(a : K), (n : K)] i)) = max (v (a : K)) (v (n : K)) := by
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
    rw [hsup, hva, hvn, max_comm]
  rw [Finset.prod_congr rfl hfiber, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

private lemma prod_infinitePlace_max_eq_mulHeight₁ (K : Type) [Field K] [NumberField K]
    (x : K) (n : ℕ) (hn : n ≠ 0) (a : 𝓞 K) (hax : (n : K) * x = (a : K))
    (hnorm : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (Module.finrank ℚ K - 1)) :
    (∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (n : K)] i)) ^ v.mult) =
      (n : ℝ) ^ (Module.finrank ℚ K - 1) * Height.mulHeight₁ x := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdiv : (a : K) / (n : K) = x := by
    rw [← hax, mul_div_cancel_left₀ x hnK]
  have hht : Height.mulHeight₁ x = Height.mulHeight ![(a : K), (n : K)] := by
    rw [← hdiv, Height.mulHeight₁_div_eq_mulHeight]
  have hne : ![(a : K), (n : K)] ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    exact hnK h1
  have hneO : ![a, (n : 𝓞 K)] ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    have h1K : (n : K) = 0 := by
      have := congrArg (algebraMap (𝓞 K) K) h1
      simpa using this
    exact hnK h1K
  have hfin :
      (n : ℝ) ^ (Module.finrank ℚ K - 1) *
          (∏ᶠ v : FinitePlace K, ⨆ i : Fin 2, v (![(a : K), (n : K)] i)) = 1 := by
    have habs := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := K) hneO
    have hspan : Ideal.span (Set.range ![a, (n : 𝓞 K)]) = Ideal.span {(n : 𝓞 K), a} := by
      congr 1
      ext y
      simp [or_comm]
    have hv : ∀ (v : FinitePlace K),
        (⨆ i : Fin 2, v ((![a, (n : 𝓞 K)] i : 𝓞 K) : K)) =
          ⨆ i : Fin 2, v (![(a : K), (n : K)] i) := by
      intro v
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [hspan, hnorm, Nat.cast_pow] at habs
    simpa [hv] using habs
  rw [hht, NumberField.mulHeight_eq hne]
  have hprod := congrArg (fun r : ℝ =>
    (∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (n : K)] i)) ^ v.mult) * r) hfin
  rw [mul_one] at hprod
  linarith

end Conjectures.Erdos.SkolemExplicitHeightGapProof

private lemma Conjectures.Erdos.SkolemExplicitHeightGapProof.height_one_poly : (by
  classical
  exact
    ∀ D : ℕ, 1 ≤ D →
    ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ D →
    ∀ x : K, Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) →
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧ Polynomial.aeval x P = 0 ∧
      ∀ j : ℕ, (P.coeff j).natAbs ≤ 6^D) := by
  classical
  intro D hD K _ _ hdeg x hx_ht
  obtain ⟨n, hn, a, hax, hnorm⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  let d := Module.finrank ℚ K
  let J : Ideal (NumberField.RingOfIntegers K) := Ideal.span {(n : NumberField.RingOfIntegers K), a}
  let Jint : Submodule ℤ (NumberField.RingOfIntegers K) := J.restrictScalars ℤ
  let bO := NumberField.RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)
  have hcardι : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis bO, NumberField.RingOfIntegers.rank]
  have hnJ : (n : NumberField.RingOfIntegers K) ∈ J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have haJ : a ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let φn : NumberField.RingOfIntegers K →ₗ[ℤ] Jint := {
    toFun := fun y => ⟨(n : NumberField.RingOfIntegers K) * y, Ideal.mul_mem_right y J hnJ⟩
    map_add' := fun y1 y2 => Subtype.ext (mul_add _ y1 y2)
    map_smul' := fun c y => Subtype.ext (by
      change (n : NumberField.RingOfIntegers K) * (c • y) = c • ((n : NumberField.RingOfIntegers K) * y)
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring)
  }
  let φa : NumberField.RingOfIntegers K →ₗ[ℤ] Jint := {
    toFun := fun y => ⟨a * y, Ideal.mul_mem_right y J haJ⟩
    map_add' := fun y1 y2 => Subtype.ext (mul_add a y1 y2)
    map_smul' := fun c y => Subtype.ext (by
      change a * (c • y) = c • (a * y)
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring)
  }
  have hφn_inj : Function.Injective φn := by
    intro y1 y2 hy
    have hmul : (n : NumberField.RingOfIntegers K) * y1 = (n : NumberField.RingOfIntegers K) * y2 :=
      congrArg Subtype.val hy
    have hnO : (n : NumberField.RingOfIntegers K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact mul_left_cancel₀ hnO hmul
  have hJ_fin : Module.Finite ℤ Jint := inferInstance
  have hJ_free : Module.Free ℤ Jint := inferInstance
  have hJ_rank : Module.finrank ℤ Jint = d := by
    have h1 : Module.finrank ℤ Jint ≤ Module.finrank ℤ (NumberField.RingOfIntegers K) :=
      LinearMap.finrank_le_finrank_of_injective Jint.injective_subtype
    have h2 : Module.finrank ℤ (NumberField.RingOfIntegers K) ≤ Module.finrank ℤ Jint :=
      LinearMap.finrank_le_finrank_of_injective hφn_inj
    rw [NumberField.RingOfIntegers.rank] at h1 h2
    omega
  let bJ0 := Module.Free.chooseBasis ℤ Jint
  have hcardJ : Fintype.card (Module.Free.ChooseBasisIndex ℤ Jint) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis bJ0, hJ_rank, hcardι]
  let bJ : Module.Basis ι ℤ Jint := bJ0.reindex (Fintype.equivOfCardEq hcardJ)
  let B : Matrix ι ι ℤ := LinearMap.toMatrix bJ bO Jint.subtype
  let C1 : Matrix ι ι ℤ := LinearMap.toMatrix bO bJ φn
  let C0 : Matrix ι ι ℤ := LinearMap.toMatrix bO bJ φa
  have hBdet_abs : B.det.natAbs = n ^ (d - 1) := by
    have h1 : B.det = bO.det ((↑) ∘ bJ) := by
      rw [Module.Basis.det_apply]
      congr 1
      ext i j
      dsimp only [B]
      rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      rfl
    have h2 : (bO.det ((↑) ∘ bJ)).natAbs = Nat.card (NumberField.RingOfIntegers K ⧸ Jint) :=
      Submodule.natAbs_det_basis_change bO Jint bJ
    have h3 : Nat.card (NumberField.RingOfIntegers K ⧸ Jint) = J.absNorm := by
      rw [Ideal.absNorm_apply]
      rfl
    rw [h1, h2, h3, hnorm]
  have hBdet_ne0 : B.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hBdet_abs
    exact pow_ne_zero (d - 1) hn hBdet_abs.symm
  have hBC1 : B * C1 = (n : ℤ) • (1 : Matrix ι ι ℤ) := by
    rw [← LinearMap.toMatrix_comp bO bJ bO Jint.subtype φn]
    have hcomp : Jint.subtype.comp φn = (n : ℤ) • LinearMap.id := by
      apply LinearMap.ext
      intro y
      change (n : NumberField.RingOfIntegers K) * y = (n : ℤ) • y
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [hcomp, map_smul, LinearMap.toMatrix_id]
  let M : Matrix ι ι ℤ := Algebra.leftMulMatrix bO a
  have hBC0 : B * C0 = M := by
    rw [← LinearMap.toMatrix_comp bO bJ bO Jint.subtype φa]
    have hcomp : Jint.subtype.comp φa = Algebra.lmul ℤ (NumberField.RingOfIntegers K) a := by
      apply LinearMap.ext
      intro y; rfl
    rw [hcomp]
    rfl
  let Cmat : Matrix ι ι (Polynomial ℤ) :=
    Matrix.of fun i j => Polynomial.C (C1 i j) * Polynomial.X - Polynomial.C (C0 i j)
  let P : Polynomial ℤ := Cmat.det
  have hBC_mat :
      B.map Polynomial.C * Cmat =
        (Polynomial.C (n : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Cmat, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum :
        (∑ k : ι, Polynomial.C (B i k) * (Polynomial.C (C1 k j) * Polynomial.X - Polynomial.C (C0 k j))) =
          Polynomial.C ((B * C1) i j) * Polynomial.X - Polynomial.C ((B * C0) i j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← map_mul, ← Finset.sum_mul,
        ← map_sum]
      rfl
    rw [hsum, hBC1, hBC0]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hdet_eq :
      Polynomial.C B.det * P =
        ((Polynomial.C (n : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C).det := by
    have h1 := congrArg Matrix.det hBC_mat
    rw [Matrix.det_mul] at h1
    have hmap : (B.map Polynomial.C).det = Polynomial.C B.det := by
      change ((Polynomial.C.mapMatrix) B).det = Polynomial.C B.det
      exact (RingHom.map_det Polynomial.C B).symm
    rw [hmap] at h1
    exact h1
  have hM_rat :
      M.map (algebraMap ℤ ℚ) = Algebra.leftMulMatrix (NumberField.integralBasis K) (a : K) := by
    ext i j
    rw [Matrix.map_apply]
    change algebraMap ℤ ℚ (LinearMap.toMatrix bO bO (Algebra.lmul ℤ _ a) i j) =
      LinearMap.toMatrix (NumberField.integralBasis K) (NumberField.integralBasis K) (Algebra.lmul ℚ K (a : K)) i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change algebraMap ℤ ℚ (bO.repr (a * bO j) i) =
      (NumberField.integralBasis K).repr ((a : K) * NumberField.integralBasis K j) i
    rw [NumberField.integralBasis_apply]
    have hmul : (a : K) * algebraMap (NumberField.RingOfIntegers K) K (bO j) =
        algebraMap (NumberField.RingOfIntegers K) K (a * bO j) := by
      rw [map_mul]
    rw [hmul, NumberField.integralBasis_repr_apply]
  let Qprod : Polynomial ℂ :=
    ∏ φ : K →+* ℂ, (Polynomial.C (n : ℂ) * Polynomial.X - Polynomial.C (φ (a : K)))
  have hpoly_eq : (Polynomial.C B.det * P).map (Int.castRingHom ℂ) = Qprod := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k, rfl⟩
    change ((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).eval (k : ℂ) = Qprod.eval (k : ℂ)
    rw [hdet_eq]
    let ev : Polynomial ℤ →+* ℂ :=
      (Polynomial.evalRingHom (k : ℂ)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))
    have hlhs :
        (((Polynomial.C (n : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C).det.map (Int.castRingHom ℂ)).eval (k : ℂ) =
        algebraMap ℚ ℂ ((((n : ℚ) * (k : ℚ)) • (1 : Matrix ι ι ℚ) -
          M.map (algebraMap ℤ ℚ)).det) := by
      change ev (((Polynomial.C (n : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
        M.map Polynomial.C).det) = _
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ev, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [hlhs, hM_rat]
    have hmat_norm :
        ((n : ℚ) * (k : ℚ)) • (1 : Matrix ι ι ℚ) -
          Algebra.leftMulMatrix (NumberField.integralBasis K) (a : K) =
        Algebra.leftMulMatrix (NumberField.integralBasis K) (((n : K) * (k : K)) - (a : K)) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      rw [sub_mul, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      congr 1
      have hsc : ((n : K) * (k : K)) * NumberField.integralBasis K j =
          ((n : ℚ) * (k : ℚ)) • NumberField.integralBasis K j := by
        rw [Algebra.smul_def, map_mul, map_natCast, map_natCast]
      rw [hsc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat_norm, ← Algebra.norm_eq_matrix_det (NumberField.integralBasis K),
      Algebra.norm_eq_prod_embeddings ℚ ℂ]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
      (fun φ : K →+* ℂ => φ ((n : K) * (k : K) - (a : K)))
      (fun ψ : K →ₐ[ℚ] ℂ => ψ ((n : K) * (k : K) - (a : K)))
      (fun _ => rfl)]
    simp only [Qprod, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast, map_sub, map_mul, map_natCast]
  have hQ_ne0 : Qprod ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro φ _ h0
    have hlead := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at hlead
    simp at hlead
    exact Nat.cast_ne_zero.mpr hn hlead
  have hP_ne0 : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Polynomial.map_zero] at hpoly_eq
    exact hQ_ne0 hpoly_eq.symm
  have hP_deg : P.natDegree ≤ D := by
    have h1 : (Polynomial.C B.det * P).natDegree = P.natDegree :=
      Polynomial.natDegree_C_mul hBdet_ne0
    have h2 : ((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).natDegree =
        (Polynomial.C B.det * P).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _
    have h3 : Qprod.natDegree ≤ d := by
      have hsum := Polynomial.natDegree_prod_le Finset.univ
        (fun φ : K →+* ℂ => Polynomial.C (n : ℂ) * Polynomial.X - Polynomial.C (φ (a : K)))
      have hterm : ∀ φ : K →+* ℂ,
          (Polynomial.C (n : ℂ) * Polynomial.X - Polynomial.C (φ (a : K))).natDegree ≤ 1 := by
        intro φ
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hle : ∑ φ : K →+* ℂ,
          (Polynomial.C (n : ℂ) * Polynomial.X - Polynomial.C (φ (a : K))).natDegree ≤
          ∑ _φ : K →+* ℂ, 1 := Finset.sum_le_sum fun φ _ => hterm φ
      have hcard : Fintype.card (K →+* ℂ) = d := NumberField.Embeddings.card K ℂ
      have hconst : (∑ _φ : K →+* ℂ, (1 : ℕ)) = d := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard]
      exact hsum.trans (hle.trans (le_of_eq hconst))
    rw [← h1, ← h2, hpoly_eq]
    exact h3.trans hdeg
  have hP_root : Polynomial.aeval x P = 0 := by
    have hne_emb : Nonempty (K →+* ℂ) := by
      have : Nonempty (NumberField.InfinitePlace K) := inferInstance
      exact ⟨(Classical.arbitrary (NumberField.InfinitePlace K)).embedding⟩
    obtain ⟨φ0⟩ := hne_emb
    apply φ0.injective
    rw [map_zero]
    have hev : φ0 (Polynomial.aeval x P) = (P.map (Int.castRingHom ℂ)).eval (φ0 x) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hev]
    have hmul0 : (B.det : ℂ) * (P.map (Int.castRingHom ℂ)).eval (φ0 x) = 0 := by
      have h1 : ((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).eval (φ0 x) =
          (B.det : ℂ) * (P.map (Int.castRingHom ℂ)).eval (φ0 x) := by
        simp [Polynomial.map_mul, Polynomial.eval_mul]
      rw [← h1, hpoly_eq, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ φ0) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hax_phi : (n : ℂ) * φ0 x = φ0 (a : K) := by
        have := congrArg φ0 hax
        simpa [map_mul, map_natCast] using this
      rw [hax_phi, sub_self]
    have hBdet_C : (B.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hBdet_ne0
    exact (mul_eq_zero.mp hmul0).resolve_left hBdet_C
  have hP_coeff : ∀ j : ℕ, (P.coeff j).natAbs ≤ 6 ^ D := by
    intro j
    have hcard_emb : (Finset.univ : Finset (K →+* ℂ)).card = d := NumberField.Embeddings.card K ℂ
    have hmahler := Conjectures.Erdos.SkolemExplicitHeightGapProof.norm_coeff_prod_linear_le
      Finset.univ (fun _ : K →+* ℂ => (n : ℂ)) (fun φ : K →+* ℂ => φ (a : K)) j
    rw [hcard_emb, Conjectures.Erdos.SkolemExplicitHeightGapProof.prod_embeddings_max_eq_infinitePlace,
      Conjectures.Erdos.SkolemExplicitHeightGapProof.prod_infinitePlace_max_eq_mulHeight₁
        K x n hn a hax hnorm] at hmahler
    have hcoeff_lhs :
        ‖((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).coeff j‖ =
          (n : ℝ) ^ (d - 1) * ((P.coeff j).natAbs : ℝ) := by
      have habs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
        rcases Int.natAbs_eq z with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      change ‖((B.det * P.coeff j : ℤ) : ℂ)‖ = (n : ℝ) ^ (d - 1) * ((P.coeff j).natAbs : ℝ)
      rw [Int.cast_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
        habs B.det, habs (P.coeff j), hBdet_abs, Nat.cast_pow]
    change ‖Qprod.coeff j‖ ≤ _ at hmahler
    rw [← hpoly_eq, hcoeff_lhs] at hmahler
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (d - 1) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
    have hle_ht : ((P.coeff j).natAbs : ℝ) ≤ (d.choose j : ℝ) * Height.mulHeight₁ x := by
      have h1 : (n : ℝ) ^ (d - 1) * ((P.coeff j).natAbs : ℝ) ≤
          (n : ℝ) ^ (d - 1) * ((d.choose j : ℝ) * Height.mulHeight₁ x) := by
        linarith
      exact le_of_mul_le_mul_left h1 hnpos
    have hchoose : (d.choose j : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast Nat.choose_le_two_pow d j
    have hmul_ht : Height.mulHeight₁ x ≤ Real.exp (d : ℝ) := by
      have hpos : 0 < Height.mulHeight₁ x := Height.mulHeight₁_pos x
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hx_ht
    have hexp_le : Real.exp (d : ℝ) ≤ (3 : ℝ) ^ d := by
      have h1 : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
        rw [← Real.exp_nat_mul, mul_one]
      have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      rw [h1]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h3 d
    have hbound_real : ((P.coeff j).natAbs : ℝ) ≤ (6 : ℝ) ^ D := by
      calc
        ((P.coeff j).natAbs : ℝ)
          ≤ (d.choose j : ℝ) * Height.mulHeight₁ x := hle_ht
        _ ≤ (2 : ℝ) ^ d * Real.exp (d : ℝ) :=
            mul_le_mul hchoose hmul_ht (le_of_lt (Height.mulHeight₁_pos x)) (by positivity)
        _ ≤ (2 : ℝ) ^ d * (3 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (6 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        _ ≤ (6 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hdeg
    exact_mod_cast hbound_real
  exact ⟨P, hP_ne0, hP_deg, hP_root, hP_coeff⟩

theorem Conjectures.Erdos.SkolemExplicitHeightGap : (by
  classical
  exact
    ∀ D : ℕ, 1 ≤ D →
    ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ D →
    ∀ x : K, x ≠ 0 → (∀ q : ℕ, 1 ≤ q → x^q ≠ 1) →
    let N := D * (2 * 6^D + 1)^(D+1)
    (Module.finrank ℚ K : ℝ) ≤ (N : ℝ) * Height.logHeight₁ x) := by
  classical
  intro D hD K _ _ hdeg x hx0 hnt N
  by_contra hlt
  push Not at hlt
  have hpow_ht : ∀ k : Fin (N + 1), Height.logHeight₁ (x ^ k.val) ≤ (Module.finrank ℚ K : ℝ) := by
    intro k
    rw [Height.logHeight₁_pow]
    have hnonneg : 0 ≤ Height.logHeight₁ x := Real.log_nonneg (Height.one_le_mulHeight₁ x)
    have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hmul : (k.val : ℝ) * Height.logHeight₁ x ≤ (N : ℝ) * Height.logHeight₁ x :=
      mul_le_mul_of_nonneg_right hk_le hnonneg
    linarith
  have hex : ∀ k : Fin (N + 1), ∃ P : Polynomial ℤ,
      P ≠ 0 ∧ P.natDegree ≤ D ∧ Polynomial.aeval (x ^ k.val) P = 0 ∧
      ∀ j : ℕ, (P.coeff j).natAbs ≤ 6 ^ D := fun k =>
    Conjectures.Erdos.SkolemExplicitHeightGapProof.height_one_poly D hD K hdeg (x ^ k.val) (hpow_ht k)
  let P : Fin (N + 1) → Polynomial ℤ := fun k => Classical.choose (hex k)
  have hP_ne0 : ∀ k, P k ≠ 0 := fun k => (Classical.choose_spec (hex k)).1
  have hP_deg : ∀ k, (P k).natDegree ≤ D := fun k => (Classical.choose_spec (hex k)).2.1
  have hP_root : ∀ k, Polynomial.aeval (x ^ k.val) (P k) = 0 := fun k =>
    (Classical.choose_spec (hex k)).2.2.1
  have hP_coeff : ∀ k j, ((P k).coeff j).natAbs ≤ 6 ^ D := fun k =>
    (Classical.choose_spec (hex k)).2.2.2
  let M : ℕ := 6 ^ D
  let code : Fin (N + 1) → (Fin (D + 1) → Fin (2 * M + 1)) := fun k j =>
    ⟨((P k).coeff j.val + (M : ℤ)).toNat, by
      have habs : ((P k).coeff j.val).natAbs ≤ M := hP_coeff k j.val
      have hbounds : -(M : ℤ) ≤ (P k).coeff j.val ∧ (P k).coeff j.val ≤ (M : ℤ) :=
        abs_le.mp (by
          rcases Int.natAbs_eq ((P k).coeff j.val) with h | h
          · rw [h, abs_of_nonneg (Int.natCast_nonneg _)]
            exact_mod_cast habs
          · rw [h, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
            exact_mod_cast habs)
      omega⟩
  have hcode_eq : ∀ k1 k2, code k1 = code k2 → P k1 = P k2 := by
    intro k1 k2 hceq
    apply Polynomial.ext
    intro j
    by_cases hj : j ≤ D
    · have hval := congrArg (fun f => (f ⟨j, Nat.lt_succ_of_le hj⟩).val) hceq
      have h1 : -(M : ℤ) ≤ (P k1).coeff j := (abs_le.mp (by
        have habs := hP_coeff k1 j
        rcases Int.natAbs_eq ((P k1).coeff j) with h | h
        · rw [h, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast habs
        · rw [h, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast habs)).1
      have h2 : -(M : ℤ) ≤ (P k2).coeff j := (abs_le.mp (by
        have habs := hP_coeff k2 j
        rcases Int.natAbs_eq ((P k2).coeff j) with h | h
        · rw [h, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast habs
        · rw [h, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast habs)).1
      change ((P k1).coeff j + (M : ℤ)).toNat = ((P k2).coeff j + (M : ℤ)).toNat at hval
      omega
    · have hj1 : (P k1).natDegree < j := lt_of_le_of_lt (hP_deg k1) (by omega)
      have hj2 : (P k2).natDegree < j := lt_of_le_of_lt (hP_deg k2) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj1, Polynomial.coeff_eq_zero_of_natDegree_lt hj2]
  have hcard_lt : (Finset.univ : Finset (Fin (D + 1) → Fin (2 * M + 1))).card * D <
      (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    change (2 * 6 ^ D + 1) ^ (D + 1) * D < D * (2 * 6 ^ D + 1) ^ (D + 1) + 1
    rw [mul_comm]
    omega
  have hex_fiber : ∃ c : Fin (D + 1) → Fin (2 * M + 1),
      D < (Finset.univ.filter (fun k : Fin (N + 1) => code k = c)).card := by
    by_contra hall
    push Not at hall
    have hsum :
        (Finset.univ : Finset (Fin (N + 1))).card =
          ∑ c : Fin (D + 1) → Fin (2 * M + 1),
            (Finset.univ.filter (fun k : Fin (N + 1) => code k = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := code) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have hle :
        (∑ c : Fin (D + 1) → Fin (2 * M + 1),
            (Finset.univ.filter (fun k : Fin (N + 1) => code k = c)).card) ≤
          ∑ _c : Fin (D + 1) → Fin (2 * M + 1), D :=
      Finset.sum_le_sum fun c _ => hall c
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  obtain ⟨c, hc_card⟩ := hex_fiber
  let F : Finset (Fin (N + 1)) := Finset.univ.filter (fun k => code k = c)
  have hF_gt : D < F.card := hc_card
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k0, hk0⟩ := hF_ne
  have hk0c : code k0 = c := (Finset.mem_filter.mp hk0).2
  let Q : Polynomial K := (P k0).map (Int.castRingHom K)
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    apply hP_ne0 k0
    apply Polynomial.ext
    intro j
    have hj := congrArg (fun p : Polynomial K => p.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
    change ((P k0).coeff j : K) = 0 at hj
    exact Int.cast_eq_zero.mp hj
  have hQ_deg : Q.natDegree ≤ D := Polynomial.natDegree_map_le.trans (hP_deg k0)
  have hpow_inj : Function.Injective (fun k : Fin (N + 1) => x ^ k.val) := by
    intro k1 k2 hxeq
    dsimp only at hxeq
    by_contra hne
    have hval_ne : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt1 | hlt2
    · have hmul : x ^ (k2.val - k1.val) * x ^ k1.val = 1 * x ^ k1.val := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt1), one_mul, hxeq.symm]
      have h1 : x ^ (k2.val - k1.val) = 1 := mul_right_cancel₀ (pow_ne_zero k1.val hx0) hmul
      exact hnt (k2.val - k1.val) (by omega) h1
    · have hmul : x ^ (k1.val - k2.val) * x ^ k2.val = 1 * x ^ k2.val := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt2), one_mul, hxeq]
      have h1 : x ^ (k1.val - k2.val) = 1 := mul_right_cancel₀ (pow_ne_zero k2.val hx0) hmul
      exact hnt (k1.val - k2.val) (by omega) h1
  have himg_sub : F.image (fun k : Fin (N + 1) => x ^ k.val) ⊆ Q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hkF, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot]
    have hPk : P k = P k0 := hcode_eq k k0 ((Finset.mem_filter.mp hkF).2.trans hk0c.symm)
    have hrt : Polynomial.aeval (x ^ k.val) (P k0) = 0 := by rw [← hPk]; exact hP_root k
    simpa [Q, Polynomial.aeval_def, Polynomial.eval_map] using hrt
  have hcard_le : F.card ≤ D := by
    calc
      F.card = (F.image (fun k : Fin (N + 1) => x ^ k.val)).card :=
        (Finset.card_image_of_injective F hpow_inj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ D := hQ_deg
  omega
