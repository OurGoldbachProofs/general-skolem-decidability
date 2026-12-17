import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

namespace SkolemContactNormProof

open UniqueFactorizationMonoid

lemma ideal_map_prod {α R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset α) (g : α → Ideal R) :
    (∏ a ∈ s, g a).map f = ∏ a ∈ s, (g a).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]


lemma single_prime_dvd_different_mul_radical
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : NumberField.FinitePlace K) :
    let A := NumberField.RingOfIntegers K
    let B := NumberField.RingOfIntegers L
    let Jv := v.maximalIdeal.asIdeal.map (algebraMap A B)
    Jv ∣ differentIdeal A B * Jv.radical := by
  classical
  intro A B Jv
  haveI : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  have hp_ne : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have hJv_ne : Jv ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp_ne
  have hD_ne : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot
  have hrad_ne : Jv.radical ≠ ⊥ := by
    intro hbot
    apply hJv_ne
    exact le_bot_iff.mp (Ideal.le_radical.trans hbot.le)
  have hprod_ne : differentIdeal A B * Jv.radical ≠ ⊥ := mul_ne_zero hD_ne hrad_ne
  have hJv0 : Jv ≠ 0 := hJv_ne
  have hprod0 : differentIdeal A B * Jv.radical ≠ 0 := hprod_ne
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJv0 hprod0]
  rw [Multiset.le_iff_count]
  intro P
  set e := (normalizedFactors Jv).count P
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · rw [he0]; exact Nat.zero_le _
  · have hPmem : P ∈ normalizedFactors Jv := Multiset.count_pos.mp hepos
    have hPprime : Prime P := prime_of_normalized_factor P hPmem
    have hPnorm : normalize P = P := associated_iff_eq.mp (normalize_associated P)
    have hPe_dvd : P ^ e ∣ Jv := by
      have hrep : Multiset.replicate e P ≤ normalizedFactors Jv :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      have hd := Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate, Ideal.prod_normalizedFactors_eq_self hJv_ne] at hd
      exact hd
    have hD_dvd : P ^ (e - 1) ∣ differentIdeal A B :=
      pow_sub_one_dvd_differentIdeal_aux A K L P hp_ne hPe_dvd
    have hP_isPrime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hJv_ne).mp hPmem |>.1
    have hP_dvd_Jv : P ∣ Jv := (dvd_pow_self P (by omega)).trans hPe_dvd
    have hP_dvd_rad : P ∣ Jv.radical := by
      rw [Ideal.dvd_iff_le] at hP_dvd_Jv ⊢
      exact (Ideal.radical_mono hP_dvd_Jv).trans hP_isPrime.radical.le
    have hPe_dvd_prod : P ^ e ∣ differentIdeal A B * Jv.radical := by
      have hmul : P ^ (e - 1) * P ∣ differentIdeal A B * Jv.radical :=
        mul_dvd_mul hD_dvd hP_dvd_rad
      have hpow : P ^ (e - 1) * P = P ^ e := by
        rw [← pow_succ, Nat.sub_add_cancel hepos]
      rwa [hpow] at hmul
    have hPe0 : P ^ e ≠ 0 := pow_ne_zero e hPprime.ne_zero
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPe0 hprod0).mp
      hPe_dvd_prod
    have hcnt := Multiset.le_iff_count.mp hle P
    rw [normalizedFactors_pow, normalizedFactors_irreducible hPprime.irreducible,
      hPnorm, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at hcnt
    exact hcnt

lemma different_divisibility
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (S : Finset (NumberField.FinitePlace K)) :
    let A := NumberField.RingOfIntegers K
    let B := NumberField.RingOfIntegers L
    let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
    let J := I.map (algebraMap A B)
    J ∣ differentIdeal A B * J.radical := by
  classical
  intro A B I J
  let f := algebraMap A B
  have hJ_eq : J = ∏ v ∈ S, v.maximalIdeal.asIdeal.map f := by
    dsimp only [J, I]
    exact ideal_map_prod f S (fun v => v.maximalIdeal.asIdeal)
  conv_lhs => rw [hJ_eq]
  apply Finset.prod_dvd_of_coprime
  · intro v₁ _ v₂ _ hne
    have hne_id : v₁.maximalIdeal.asIdeal ≠ v₂.maximalIdeal.asIdeal := by
      intro h
      apply hne
      rw [← NumberField.FinitePlace.maximalIdeal_inj]
      exact IsDedekindDomain.HeightOneSpectrum.ext h
    haveI : v₁.maximalIdeal.asIdeal.IsMaximal := v₁.maximalIdeal.isMaximal
    haveI : v₂.maximalIdeal.asIdeal.IsMaximal := v₂.maximalIdeal.isMaximal
    have hcop_base : IsCoprime v₁.maximalIdeal.asIdeal v₂.maximalIdeal.asIdeal := by
      change IsCoprime _ _
      rw [Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance hne_id
    change IsCoprime _ _
    rw [Ideal.isCoprime_iff_sup_eq] at hcop_base ⊢
    rw [← Ideal.map_sup, hcop_base, Ideal.map_top]
  · intro v hv
    have hsingle := single_prime_dvd_different_mul_radical K L v
    have hJv_dvd_J : v.maximalIdeal.asIdeal.map f ∣ J := by
      rw [hJ_eq]
      exact Finset.dvd_prod_of_mem (fun u => u.maximalIdeal.asIdeal.map f) hv
    have hrad_dvd : (v.maximalIdeal.asIdeal.map f).radical ∣ J.radical := by
      rw [Ideal.dvd_iff_le] at hJv_dvd_J ⊢
      exact Ideal.radical_mono hJv_dvd_J
    exact hsingle.trans (mul_dvd_mul_left _ hrad_dvd)

lemma radical_lift
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L))
    (hT : ∀ w, w ∈ T ↔ ∃ v ∈ S, Ideal.comap
      (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
      w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal) :
    let A := NumberField.RingOfIntegers K
    let B := NumberField.RingOfIntegers L
    let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
    let J := I.map (algebraMap A B)
    J.radical = ∏ w ∈ T, w.maximalIdeal.asIdeal := by
  classical
  intro A B I J
  let f := algebraMap A B
  let R := ∏ w ∈ T, w.maximalIdeal.asIdeal
  apply le_antisymm
  · rw [← Ideal.dvd_iff_le]
    apply Finset.prod_dvd_of_coprime
    · intro w₁ _ w₂ _ hne
      have hne_id : w₁.maximalIdeal.asIdeal ≠ w₂.maximalIdeal.asIdeal := by
        intro h
        apply hne
        rw [← NumberField.FinitePlace.maximalIdeal_inj]
        exact IsDedekindDomain.HeightOneSpectrum.ext h
      haveI : w₁.maximalIdeal.asIdeal.IsMaximal := w₁.maximalIdeal.isMaximal
      haveI : w₂.maximalIdeal.asIdeal.IsMaximal := w₂.maximalIdeal.isMaximal
      change IsCoprime _ _
      rw [Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance hne_id
    · intro w hw
      rw [Ideal.dvd_iff_le]
      rcases (hT w).mp hw with ⟨v, hvS, hcomap⟩
      have hI_le_v : I ≤ v.maximalIdeal.asIdeal := by
        dsimp only [I]
        rw [← Finset.mul_prod_erase S (fun u => u.maximalIdeal.asIdeal) hvS]
        exact Ideal.mul_le_left
      have hI_le : I ≤ w.maximalIdeal.asIdeal.comap f := by
        rw [hcomap]; exact hI_le_v
      have hJ_le : J ≤ w.maximalIdeal.asIdeal := Ideal.map_le_iff_le_comap.mpr hI_le
      exact (Ideal.radical_mono hJ_le).trans w.maximalIdeal.isPrime.radical.le
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hPprime⟩ => ?_
    have hI_ne : I ≠ ⊥ := by
      dsimp only [I]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => v.maximalIdeal.ne_bot
    have hJ_ne : J ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hI_ne
    have hP_ne : P ≠ ⊥ := fun hbot => hJ_ne (le_bot_iff.mp (hJP.trans hbot.le))
    let q : IsDedekindDomain.HeightOneSpectrum B := ⟨P, hPprime, hP_ne⟩
    let w : NumberField.FinitePlace L := NumberField.FinitePlace.mk q
    have hw_eq : w.maximalIdeal.asIdeal = P := by
      have : w.maximalIdeal = q := NumberField.FinitePlace.maximalIdeal_mk q
      rw [this]
    have hI_le_comap : I ≤ P.comap f := Ideal.map_le_iff_le_comap.mp hJP
    have hPcomap_prime : (P.comap f).IsPrime := hPprime.comap f
    obtain ⟨v, hvS, hv_le⟩ := hPcomap_prime.prod_le.mp hI_le_comap
    have hcomap_eq : P.comap f = v.maximalIdeal.asIdeal :=
      (v.maximalIdeal.isMaximal.eq_of_le hPcomap_prime.ne_top hv_le).symm
    have hwT : w ∈ T := (hT w).mpr ⟨v, hvS, by rw [hw_eq]; exact hcomap_eq⟩
    have hR_le : R ≤ w.maximalIdeal.asIdeal := by
      dsimp only [R]
      rw [← Finset.mul_prod_erase T (fun u => u.maximalIdeal.asIdeal) hwT]
      exact Ideal.mul_le_left
    rwa [← hw_eq]

end SkolemContactNormProof

theorem Conjectures.Erdos.SkolemContactNorm : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L)),
    (∀ w, w ∈ T ↔ ∃ v ∈ S, Ideal.comap
      (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
      w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal) →
    ((NumberField.discr K).natAbs * ∏ v ∈ S, v.maximalIdeal.asIdeal.absNorm)^(Module.finrank K L)
      ∣ (NumberField.discr L).natAbs * ∏ w ∈ T, w.maximalIdeal.asIdeal.absNorm) := by
  classical
  intro K _ _ L _ _ _ S T hT
  let A := NumberField.RingOfIntegers K
  let B := NumberField.RingOfIntegers L
  let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
  let J := I.map (algebraMap A B)
  have hdiv : J ∣ differentIdeal A B * J.radical :=
    SkolemContactNormProof.different_divisibility K L S
  have hrad : J.radical = ∏ w ∈ T, w.maximalIdeal.asIdeal :=
    SkolemContactNormProof.radical_lift K L S T hT
  have hnorm_div : J.absNorm ∣ (differentIdeal A B).absNorm * J.radical.absNorm := by
    have h := map_dvd Ideal.absNorm hdiv
    rwa [map_mul] at h
  have hJ_norm : J.absNorm = I.absNorm ^ Module.finrank K L := by
    dsimp only [J]
    rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq A K B L]
  have hI_norm : I.absNorm = ∏ v ∈ S, v.maximalIdeal.asIdeal.absNorm := by
    dsimp only [I]
    exact map_prod Ideal.absNorm (fun v => v.maximalIdeal.asIdeal) S
  have hrad_norm : J.radical.absNorm = ∏ w ∈ T, w.maximalIdeal.asIdeal.absNorm := by
    rw [hrad]
    exact map_prod Ideal.absNorm (fun w => w.maximalIdeal.asIdeal) T
  have hdiscr : (NumberField.discr L).natAbs =
      (differentIdeal A B).absNorm * (NumberField.discr K).natAbs ^ Module.finrank K L :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K A L B
  rw [mul_pow, ← hI_norm, ← hJ_norm, hdiscr, ← hrad_norm]
  have hmul : (NumberField.discr K).natAbs ^ Module.finrank K L * J.absNorm ∣
      (NumberField.discr K).natAbs ^ Module.finrank K L *
        ((differentIdeal A B).absNorm * J.radical.absNorm) :=
    mul_dvd_mul_left _ hnorm_div
  have hrhs : (NumberField.discr K).natAbs ^ Module.finrank K L *
        ((differentIdeal A B).absNorm * J.radical.absNorm) =
      (differentIdeal A B).absNorm * (NumberField.discr K).natAbs ^ Module.finrank K L *
        J.radical.absNorm := by ring
  rwa [hrhs] at hmul
