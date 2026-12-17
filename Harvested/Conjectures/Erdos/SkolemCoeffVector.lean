import Mathlib

theorem Conjectures.Erdos.SkolemCoeffVector : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (k : ℕ) (P : Polynomial K),
    let c := fun j : Option (Fin k) => j.elim (1 : K) (fun i => P.coeff i.val)
    Height.logHeight c ≤ ∑ i : Fin k, Height.logHeight₁ (P.coeff i.val)) := by
  classical
  intro K _ _ k P
  let x : Fin k → Fin 2 → K := fun i => ![P.coeff i.val, 1]
  have hx : ∀ i, x i ≠ 0 := by
    intro i
    simp [x]
  let f : Option (Fin k) → Fin k → Fin 2 :=
    fun j i => if j = some i then 0 else 1
  let y : (Fin k → Fin 2) → K := fun I => ∏ i, x i (I i)
  have hc : (fun j : Option (Fin k) => j.elim (1 : K) (fun i => P.coeff i.val)) =
      y ∘ f := by
    funext j
    cases j with
    | none => simp [Function.comp, y, f, x]
    | some i =>
      change P.coeff i.val = ∏ a, x a (f (some i) a)
      rw [Finset.prod_eq_single i]
      · simp [f, x]
      · intro a _ ha
        simp [f, x, Ne.symm ha]
      · simp
  change Height.logHeight (fun j : Option (Fin k) =>
    j.elim (1 : K) (fun i => P.coeff i.val)) ≤ _
  rw [hc]
  refine (Height.logHeight_comp_le f y).trans ?_
  have hy : Height.logHeight y = ∑ i, Height.logHeight (x i) :=
    Height.logHeight_fun_prod_eq (ι := fun _ : Fin k => Fin 2) (x := x) hx
  rw [hy]
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    (Height.logHeight₁_eq_logHeight (P.coeff i.val)).symm)
