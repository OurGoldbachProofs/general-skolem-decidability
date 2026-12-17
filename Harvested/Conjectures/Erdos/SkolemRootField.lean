import Conjectures.Erdos.SkolemMergedTail
open Polynomial

private theorem rfBound {k M : ℕ} (c : Fin k → ℤ) (hc : ∀ i, (c i).natAbs ≤ M)
    (z : ℂ) (hz : z^k = ∑ j : Fin k, (c j : ℂ) * z^j.val) :
    ‖z‖ ≤ 1 + (M : ℝ) := by
  by_contra! h
  have hle : ‖z‖^k ≤ (∑ i ∈ Finset.range k, ‖z‖^i) * (M : ℝ) := by
    calc
      _ = ‖∑ j : Fin k, (c j : ℂ) * z^j.val‖ := by rw [← hz, norm_pow]
      _ ≤ ∑ j : Fin k, ‖(c j : ℂ) * z^j.val‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin k, ‖z‖^j.val * (M : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hc i
      _ = _ := by rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => ‖z‖^i)]
  have hs : 0 ≤ ∑ i ∈ Finset.range k, ‖z‖^i :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hp := mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ ‖z‖-1 by linarith) hs
  linarith only [hle, hp, geom_sum_mul ‖z‖ k]

private theorem rfRank (p : ℚ[X]) :
    Module.finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  classical
  let _ : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  let _ : IsGalois ℚ p.SplittingField := IsGalois.mk
  have hG : Nat.card p.Gal = Module.finrank ℚ p.SplittingField :=
    IsGalois.card_aut_eq_finrank ℚ p.SplittingField
  rw [← hG]
  apply (Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)).trans
  rw [Nat.card_perm]
  apply Nat.factorial_le
  rw [rootSet_def, Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
  apply (Multiset.toFinset_card_le _).trans
  change (p.map (algebraMap ℚ p.SplittingField)).roots.card ≤ _
  rw [← (SplittingField.splits p).natDegree_eq_card_roots, natDegree_map]

private theorem rfTuple {k : ℕ} (p : ℚ[X]) (hd : p.natDegree = k) :
    ∃ x : Fin k → p.SplittingField, ∀ z, z ∈ p.rootSet p.SplittingField ↔ ∃ i, x i = z := by
  classical
  let l := (p.aroots p.SplittingField).toList
  have hl : l.length = k := by
    unfold l
    rw [Multiset.length_toList]
    change (p.map (algebraMap ℚ p.SplittingField)).roots.card = _
    rw [← (SplittingField.splits p).natDegree_eq_card_roots, natDegree_map, hd]
  rw [← hl]
  refine ⟨l.get, fun z => ?_⟩
  rw [← List.mem_iff_get, rootSet_def]
  simp [l]

theorem Conjectures.Erdos.SkolemRootField : (by
  classical
  exact
    ∀ k M : ℕ, 1 ≤ k → 2 ≤ M → ∀ c : Fin k → ℤ, (∀ i, (c i).natAbs ≤ M) →
    ∃ (K : Type) (_f : Field K) (_nf : NumberField K) (σ : K →ₐ[ℚ] ℂ),
      Module.finrank ℚ K ≤ k.factorial ∧
      ∃ x : Fin k → K, (∀ i, IsIntegral ℤ (x i)) ∧
        Function.Injective (fun τ : K →ₐ[ℚ] ℂ => fun i => τ (x i)) ∧
        (∀ (τ : K →ₐ[ℚ] ℂ) i, ‖τ (x i)‖ ≤ 1 + (M : ℝ)) ∧
        ∀ z : ℂ, (z^k = ∑ j : Fin k, (c j : ℂ) * z^j.val) ↔ ∃ i, σ (x i) = z) := by
  classical
  intro k M hk _ c hc
  let q : ℤ[X] := ∑ i : Fin k, C (c i) * X^i.val
  have hq : q.degree < (k : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    apply Nat.cast_lt.mpr
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ (n := k-1) _ ?_) (by omega)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let a := X^k - q
  have ha : a.Monic := monic_X_pow_sub hq
  have hd : a.natDegree = k := by
    apply natDegree_eq_of_degree_eq_some
    unfold a
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hq), degree_X_pow]
  let p := a.map (algebraMap ℤ ℚ)
  have hp : p ≠ 0 := (ha.map _).ne_zero
  have hd' : p.natDegree = k := (ha.natDegree_map _).trans hd
  let K := p.SplittingField
  let _ : NumberField K := NumberField.mk
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hpc (z : ℂ) : z ∈ p.rootSet ℂ ↔ z^k = ∑ j : Fin k, (c j : ℂ) * z^j.val := by
    rw [mem_rootSet_of_ne hp]
    unfold p
    rw [aeval_map_algebraMap]
    simp [a, q, sub_eq_zero]
  obtain ⟨x, hx⟩ := rfTuple p hd'
  have hh (i : Fin k) : x i ∈ p.rootSet K := (hx _).mpr ⟨i, rfl⟩
  refine ⟨K, inferInstance, inferInstance, σ, ?_, x, ?_, ?_, ?_, ?_⟩
  · exact (rfRank p).trans (Nat.factorial_le hd'.le)
  · intro i
    refine ⟨a, ha, ?_⟩
    change aeval (x i) a = 0
    rw [← aeval_map_algebraMap ℚ]
    exact (mem_rootSet_of_ne hp).mp (hh i)
  · intro τ τ' h
    apply AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet p)
    intro y hy
    obtain ⟨i, rfl⟩ := (hx y).mp hy
    exact congrFun h i
  · intro τ i
    apply rfBound c hc
    apply (hpc _).mp
    rw [← (SplittingField.splits p).image_rootSet τ]
    exact ⟨x i, hh i, rfl⟩
  · intro z
    rw [← hpc, ← (SplittingField.splits p).image_rootSet σ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := (hx y).mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨x i, hh i, rfl⟩
