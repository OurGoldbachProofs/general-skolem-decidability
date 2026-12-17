import Conjectures.Erdos.SkolemMergedTail
import Conjectures.Erdos.SkolemConfluentSamples

open Polynomial Finset CobaltSkolem

private theorem tail_group {ι : Type} (s : Finset ι) (t : Finset ℂ)
    (a : ι → ℂ) (P : ι → Polynomial ℂ) (ha : ∀ i ∈ s, a i ∈ t) (n : ℕ) :
    (∑ z ∈ t, (∑ i ∈ s with a i = z, P i).eval (n : ℂ) * z^n) =
      ∑ i ∈ s, (P i).eval (n : ℂ) * (a i)^n := by
  classical
  rw [← sum_fiberwise_of_maps_to ha (fun i => (P i).eval (n : ℂ) * (a i)^n)]
  refine sum_congr rfl fun z _ => ?_
  rw [eval_finsetSum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

private theorem tail_support {s : ℕ} (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ)
    (ha : ∀ i, α i ≠ 0) (hinj : Function.Injective α) (hp : ∀ i, P i ≠ 0)
    (R : Finset ℂ) (β : ℂ → ℂ) (Q : ℂ → Polynomial ℂ)
    (hb : ∀ z ∈ R, β z ≠ 0)
    (heq : ∀ n : ℕ, (∑ i, (P i).eval (n : ℂ) * (α i)^n) =
      ∑ z ∈ R, (Q z).eval (n : ℂ) * (β z)^n) (i : Fin s) :
    ∃ z ∈ R, β z = α i := by
  classical
  let T := univ.image α ∪ R.image β
  have hA (j : Fin s) (_ : j ∈ univ) : α j ∈ T :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hB (z : ℂ) (hz : z ∈ R) : β z ∈ T :=
    mem_union_right _ (mem_image_of_mem _ hz)
  let D (z : ℂ) := (∑ j : Fin s with α j = z, P j) - (∑ b ∈ R with β b = z, Q b)
  have hzero (n : ℕ) : ∑ z : T, (D z).eval (n : ℂ) * (z : ℂ)^n = 0 := by
    rw [sum_coe_sort T (fun z => (D z).eval (n : ℂ) * z^n)]
    simp only [D, eval_sub, sub_mul, sum_sub_distrib]
    rw [tail_group _ T α P hA, tail_group _ T β Q hB, heq n, sub_self]
  have hn (z : T) : (z : ℂ) ≠ 0 := by
    rcases mem_union.mp z.property with hz | hz
    · obtain ⟨j,_,h⟩ := mem_image.mp hz
      exact h ▸ ha j
    · obtain ⟨b,hb',h⟩ := mem_image.mp hz
      exact h ▸ hb b hb'
  let m (z : T) := (D z).natDegree + 1
  have hD := SkolemConfluentSamplesAux.uniqueness (∑ z : T, m z) m rfl
    (fun z : T => (z : ℂ)) Subtype.val_injective hn (fun z => D z)
    (fun z => Or.inr (Nat.lt_succ_self _)) (fun n _ => hzero n)
    ⟨α i, hA i (mem_univ _)⟩
  change D (α i) = 0 at hD
  by_contra h
  have hnone : (R.filter fun b => β b = α i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb'
    exact h ⟨b, (mem_filter.mp hb').1, (mem_filter.mp hb').2⟩
  have hone : (univ.filter fun j => α j = α i) = {i} := by
    ext j
    simp [hinj.eq_iff]
  exact hp i (by simpa only [D, hnone, hone, sum_singleton, sum_empty, sub_zero] using hD)

private theorem tail_companion {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ)
    {z : ℂ} (hz : z ∈ rootsC (companion c).charpoly) :
    z^k = ∑ j : Fin k, (c j : ℂ) * z^j.val := by
  have he : (op (companion c)).HasEigenvalue z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, op, Matrix.charpoly_toLin',
      Matrix.charpoly_map]
    rw [rootsC, Multiset.mem_toFinset, aroots, mem_roots
      ((companion c).charpoly_monic.map _).ne_zero] at hz
    exact hz
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have row (j : Fin k) : (∑ l : Fin k, (algebraMap ℚ ℂ ((companion c) j l)) * v l) =
      z * v j := by
    have h := congrFun hv.apply_eq_smul j
    rw [op, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h
    exact h
  let a := v ⟨0,hk⟩
  have vp (n : ℕ) (hn : n < k) : v ⟨n,hn⟩ = z^n * a := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have hn' : n < k := by omega
      have h := row ⟨n,hn'⟩
      rw [sum_eq_single (⟨n+1,hn⟩ : Fin k)] at h
      · rw [pow_succ', mul_assoc, ← ih hn']
        simpa [companion, hn] using h
      · intro l _ hl
        have hne : l.val ≠ n+1 := fun e => hl (Fin.ext e)
        simp [companion, hn, hne]
      · simp
  have ha : a ≠ 0 := by
    intro h
    apply (Module.End.hasEigenvector_iff.mp hv).2
    funext j
    simpa [h] using vp j.val j.isLt
  have last := row ⟨k-1,by omega⟩
  have hlast : ¬ k-1+1 < k := by omega
  simp [companion, hlast] at last
  apply mul_right_cancel₀ ha
  calc
    _ = z * (z^(k-1) * a) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    _ = ∑ l : Fin k, (c l : ℂ) * v l := by rw [← vp (k-1) (by omega), last]
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun l _ => by rw [mul_assoc, ← vp l.val l.isLt]

theorem Conjectures.Erdos.SkolemTailSpectrum : (∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
  ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
  (
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
  ∀ i, ∃ z : ℂ, z ≠ 0 ∧ (z^k = ∑ j : Fin k, (c j : ℂ) * z^j.val) ∧ z^L = α i) := by
  classical
  intro k hk L c u hu r _ s _ _ α P h i
  obtain ⟨ha,hd,hp,hs⟩ := h
  obtain ⟨Q,_,hq⟩ := raw (companion c) (state u k 0) ⟨0,hk⟩ r L
  have hinj : Function.Injective α := by
    intro j l he
    by_contra hne
    exact hd j l hne 1 le_rfl (by simpa using he)
  obtain ⟨z,hz,hpow⟩ := tail_support α P ha hinj (fun j => (hp j).1)
    ((rootsC (companion c).charpoly).erase 0) (fun b => b^L) Q
    (fun b hb => pow_ne_zero L (mem_erase.mp hb).1)
    (fun n => by rw [← hs n, ← hq n, recur c u hu]; rfl) i
  exact ⟨z,(mem_erase.mp hz).1,tail_companion hk c (mem_erase.mp hz).2,hpow⟩
