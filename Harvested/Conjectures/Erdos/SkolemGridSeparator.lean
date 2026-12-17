import Mathlib

open Finset

theorem Conjectures.Erdos.SkolemGridSeparator : (by
  classical
  exact
    ∀ (k d : ℕ) (v : Fin d → Fin k → ℂ), Function.Injective v →
    ∃ c : Fin k → ℕ, (∀ i, c i ≤ d^2) ∧
      Function.Injective (fun j => ∑ i, (c i : ℂ) * v j i)) := by
  classical
  intro k d v hv
  have aux (S : Finset (Fin k)) : ∃ c : Fin k → ℕ, (∀ i, c i ≤ d^2) ∧
      ∀ j l, (∑ i ∈ S, (c i : ℂ) * v j i) = (∑ i ∈ S, (c i : ℂ) * v l i) →
        ∀ i ∈ S, v j i = v l i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c,hc,h⟩ := ih
      let z := fun j => ∑ i ∈ S, (c i : ℂ) * v j i
      let bad := fun t : Fin d × Fin d => (z t.2 - z t.1) / (v t.1 a - v t.2 a)
      have hn : ¬ (range (d^2+1)).image (fun n : ℕ => (n : ℂ)) ⊆ univ.image bad := by
        intro hh
        have hcard := (card_le_card hh).trans card_image_le
        rw [card_image_of_injective _ (Nat.cast_injective (R := ℂ)), card_range,
          card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] at hcard
        omega
      obtain ⟨w,hw,hw'⟩ := not_subset.mp hn
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
      refine ⟨Function.update c a n, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst i; simpa using Nat.le_of_lt_succ (mem_range.mp hn)
        · simpa [hia] using hc i
      · have H (j : Fin d) :
            (∑ i ∈ insert a S, ((Function.update c a n i) : ℂ) * v j i) =
              (n : ℂ) * v j a + z j := by
          rw [sum_insert ha, Function.update_self]
          congr 1
          exact sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (show i ≠ a from fun he => ha (he ▸ hi))]
        intro j l he
        rw [H, H] at he
        have heq : v j a = v l a := by
          by_contra hne
          apply hw'
          refine mem_image.mpr ⟨(j,l), mem_univ _, ?_⟩
          exact (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by linear_combination -he)
        rw [heq] at he
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact heq
        · exact h j l (add_left_cancel he) i hi
  obtain ⟨c,hc,h⟩ := aux univ
  exact ⟨c,hc,fun j l he => hv (funext fun i => h j l he i (mem_univ _))⟩
