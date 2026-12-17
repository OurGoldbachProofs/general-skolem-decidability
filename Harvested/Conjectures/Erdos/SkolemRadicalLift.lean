import Mathlib
open NumberField IsDedekindDomain

theorem Conjectures.Erdos.SkolemRadicalLift : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L)),
    (∀ w, w ∈ T ↔ ∃ v ∈ S, Ideal.comap
      (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
      w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal) →
    let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
    let J := I.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
    J.radical = ∏ w ∈ T, w.maximalIdeal.asIdeal) := by
  classical
  intro K _ _ L _ _ _ S T h I J
  let f := algebraMap (RingOfIntegers K) (RingOfIntegers L)
  rw [Ideal.radical_eq_sInf, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · apply le_antisymm
    · refine le_iInf fun w => le_iInf fun hw => sInf_le ⟨?_, w.maximalIdeal.isPrime⟩
      obtain ⟨v,hv,he⟩ := (h w).mp hw
      exact (Ideal.map_le_iff_le_comap).mpr ((Ideal.comap_isPrime f _).prod_le.mpr
        ⟨v,hv,he.ge⟩)
    · apply le_sInf
      intro P hP
      obtain ⟨hj,hp⟩ := hP
      have hc : (Ideal.comap f P).IsPrime := Ideal.comap_isPrime f P
      have hi : I ≤ Ideal.comap f P := Ideal.map_le_iff_le_comap.mp hj
      obtain ⟨v,hv,hle⟩ := hc.prod_le.mp hi
      have he := (v.maximalIdeal.isMaximal.eq_of_le hc.ne_top hle).symm
      have hn : P ≠ ⊥ := by
        intro heq
        rw [heq, Ideal.comap_bot_of_injective f (FaithfulSMul.algebraMap_injective _ _)] at he
        exact v.maximalIdeal.ne_bot he.symm
      let w : FinitePlace L := FinitePlace.mk ⟨P,hp,hn⟩
      have hw : w.maximalIdeal.asIdeal = P := by
        unfold w
        rw [FinitePlace.maximalIdeal_mk]
      have hw' : w ∈ T := (h w).mpr ⟨v,hv,by rw [hw]; exact he⟩
      exact iInf₂_le_of_le w hw' hw.le
  · intro w _ u _ hu
    exact w.maximalIdeal.isCoprime_of_ne u.maximalIdeal (FinitePlace.maximalIdeal_injective.ne hu)
