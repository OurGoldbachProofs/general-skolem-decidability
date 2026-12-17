import Mathlib
open NumberField IsDedekindDomain WithZero
open scoped NumberField
namespace FoldPlaces

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
lemma abseq (v : FinitePlace K) (a b : K) :
    v a = v b ↔ v.maximalIdeal.valuation K a = v.maximalIdeal.valuation K b := by
  rw [← FinitePlace.norm_embedding_eq v a, ← FinitePlace.norm_embedding_eq v b,
      FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_inj]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).injective.eq_iff

set_option maxHeartbeats 800000 in
lemma res (v : FinitePlace K) (w : FinitePlace L)
    (h : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal)
    (a b : K) : w (algebraMap K L a) = w (algebraMap K L b) ↔ v a = v b := by
  letI : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := ⟨h.symm⟩
  have he := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.maximalIdeal.asIdeal
    v.maximalIdeal.ne_bot
  rw [abseq,abseq, ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L
      v.maximalIdeal w.maximalIdeal a,
    ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L
      v.maximalIdeal w.maximalIdeal b]
  exact pow_left_inj₀ bot_le bot_le he.ne'

end FoldPlaces



theorem Conjectures.Erdos.SkolemContactRestriction : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (y : Fin m → K), (∀ i, y i ≠ 0) →
    ∀ (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L)),
    (∀ v, v ∈ S ↔ ∃ i j, v (y i) ≠ v (y j)) →
    (∀ w, w ∈ T ↔ ∃ i j, w (algebraMap K L (y i)) ≠ w (algebraMap K L (y j))) →
    (∀ w, w ∈ T ↔ ∃ v ∈ S, Ideal.comap
      (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))
      w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal)) := by
  intro K _ _ L _ _ _ m y _ S T hS hT w
  rw [hT]
  constructor
  · rintro ⟨i,j,h⟩
    let v := NumberField.FinitePlace.mk (w.maximalIdeal.under (𝓞 K))
    have hv : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal := by
      unfold v
      rw [NumberField.FinitePlace.maximalIdeal_mk]
      rfl
    exact ⟨v,(hS v).mpr ⟨i,j,mt (FoldPlaces.res v w hv (y i) (y j)).mpr h⟩,hv⟩
  · rintro ⟨v,hv,h⟩
    obtain ⟨i,j,hij⟩ := (hS v).mp hv
    exact ⟨i,j,mt (FoldPlaces.res v w h (y i) (y j)).mp hij⟩
