import Mathlib
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField
set_option maxHeartbeats 400000 in



theorem Conjectures.Erdos.SkolemDifferentDivisibility : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ S : Finset (NumberField.FinitePlace K),
    let I := ∏ v ∈ S, v.maximalIdeal.asIdeal
    let J := I.map (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
    J ∣ differentIdeal (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) * J.radical) := by
  intro K _ _ L _ _ _ S
  let f := algebraMap (𝓞 K) (𝓞 L)
  let P := fun v : NumberField.FinitePlace K => v.maximalIdeal.asIdeal.map f
  let J := ∏ v ∈ S, P v
  dsimp only
  have hm : Ideal.map f (∏ v ∈ S, v.maximalIdeal.asIdeal) = J :=
    map_prod (Ideal.mapHom f) (fun v : NumberField.FinitePlace K => v.maximalIdeal.asIdeal) S
  rw [hm]
  change J ∣ differentIdeal (𝓞 K) (𝓞 L) * J.radical
  refine Finset.prod_dvd_of_coprime (s:=P) (t:=S) ?_ ?_
  · intro v _ w _ h
    have hne : v.maximalIdeal.asIdeal ≠ w.maximalIdeal.asIdeal :=
      fun e => h (NumberField.FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext e))
    apply Ideal.isCoprime_iff_sup_eq.mpr
    change P v ⊔ P w = ⊤
    unfold P
    rw [← Ideal.map_sup,Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance hne, Ideal.map_top]
  intro v hv
  have hP : P v ≠ 0 := (Ideal.map_eq_bot_iff_of_injective
    (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).not.mpr v.maximalIdeal.ne_bot
  apply (dvd_iff_emultiplicity_le hP).mpr
  intro Q hQ
  rw [(FiniteMultiplicity.of_prime_left hQ hP).emultiplicity_eq_multiplicity,
      ← pow_dvd_iff_le_emultiplicity]
  generalize he : multiplicity Q (P v) = e
  have hD : Q ^ e ∣ P v := by rw [← he]; exact pow_multiplicity_dvd _ _
  cases e with
  | zero => simp
  | succ e =>
    have hh := pow_sub_one_dvd_differentIdeal (𝓞 K) (B:=𝓞 L)
      (p:=v.maximalIdeal.asIdeal) Q (e+1) v.maximalIdeal.ne_bot hD
    have hA : Q ^ e ∣ differentIdeal (𝓞 K) (𝓞 L) := hh
    have hB : Q ∣ J := ((dvd_pow_self Q (Nat.succ_ne_zero e)).trans hD).trans
      (Finset.dvd_prod_of_mem P hv)
    have hC := Ideal.radical_mono (Ideal.dvd_iff_le.mp hB)
    have hprime := Ideal.isPrime_of_prime hQ
    rw [hprime.radical] at hC
    rw [pow_succ]
    exact mul_dvd_mul hA (Ideal.dvd_iff_le.mpr hC)
