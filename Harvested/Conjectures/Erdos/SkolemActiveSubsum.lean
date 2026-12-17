import Mathlib

theorem Conjectures.Erdos.SkolemActiveSubsum : (by
  classical
  exact
    ∀ (K : Type) [Field K] (s : ℕ) (x : Fin s → K),
    (∑ i, x i) = 0 → (∃ i, x i ≠ 0) →
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ s ∧ ∃ f : Fin m ↪ Fin s,
      (∀ i, x (f i) ≠ 0) ∧ (∑ i, x (f i)) = 0 ∧
      ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, x (f i)) ≠ 0) := by
  classical
  intro K _ s x hs hu
  let S := {I : Finset (Fin s) | I.Nonempty ∧ (∀ i ∈ I, x i ≠ 0) ∧ ∑ i ∈ I, x i = 0}
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := hu
    refine ⟨Finset.univ.filter (fun j => x j ≠ 0),
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro j _
    split <;> simp_all only [not_not]
  obtain ⟨I,hI,hm⟩ := Set.exists_min_image S Finset.card (Set.toFinite _) hn
  have hcard : 2 ≤ I.card := by
    have hpos := Finset.card_pos.mpr hI.1
    by_contra! h
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
    exact hI.2.1 j (by simp) (by simpa using hI.2.2)
  let e : Fin I.card ≃ I := I.equivFin.symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))
  refine ⟨I.card,hcard, by simpa using I.card_le_univ, f,fun i => hI.2.1 _ (e i).property,?_,?_⟩
  · exact ((Equiv.sum_comp e (fun t => x t.val)).trans (Finset.sum_attach I x)).trans hI.2.2
  · intro J hJ hne hsum
    have h : J.map f ∈ S := by
      refine ⟨hJ.map,?_, ?_⟩
      · intro k hk
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
        exact hI.2.1 _ (e j).property
      · rwa [Finset.sum_map]
    have hh := hm _ h
    rw [Finset.card_map] at hh
    apply hne
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact le_antisymm (by simpa using J.card_le_univ) hh
