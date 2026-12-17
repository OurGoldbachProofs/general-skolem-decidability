import Mathlib
open Polynomial hiding smul_pow
open Finset Module Module.End
namespace CobaltSkolem
noncomputable section
-- Totient estimate adapted from the first part of the public
-- SkolemKroneckerHeightStoppingThreshold proof.
lemma phiBound : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * q.totient ^ 2 := by
  have est (z : ℕ) : z ≤ z.totient ^ 2 ∨ (2 ∣ z ∧ z ≤ 2 * z.totient ^ 2) := by
    induction z using Nat.recOnPosPrimePosCoprime with
    | zero => exact Or.inl (Nat.zero_le _)
    | one => simp
    | prime_pow p k hp hk =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp, mul_pow]
        have hpk : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
        have hsq : p^k ≤ (p^k)^2 := by nlinarith
        by_cases he : p = 2
        · subst p
          right
          rw [pow_succ]
          refine ⟨dvd_mul_left _ _, ?_⟩
          simpa [Nat.reduceSub, mul_comm] using Nat.mul_le_mul_left 2 hsq
        · have hp2 : 3 ≤ p := by have := hp.two_le; omega
          have hpin : p ≤ (p-1)^2 := by
            have h1 : p-1+1=p := by omega
            have h2 : 2 ≤ p-1 := by omega
            nlinarith
          left
          rw [pow_succ]
          exact Nat.mul_le_mul hsq hpin
    | coprime a b _ _ hc ha hb =>
      rw [Nat.totient_mul hc, mul_pow]
      rcases ha with ha|⟨ea,ha⟩ <;> rcases hb with hb|⟨eb,hb⟩
      · exact Or.inl (Nat.mul_le_mul ha hb)
      · refine Or.inr ⟨dvd_mul_of_dvd_right eb _, ?_⟩
        exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
      · refine Or.inr ⟨dvd_mul_of_dvd_left ea _, ?_⟩
        exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
      · have hd := Nat.dvd_gcd ea eb
        rw [hc.gcd_eq_one] at hd
        omega
  intro q _
  rcases est q with h|h <;> omega
def period (k : ℕ) := (Icc 1 (2 * (Nat.factorial k)^2)).lcm id
def rootsC (p : ℚ[X]) : Finset ℂ := (p.aroots ℂ).toFinset
lemma cardC (p : ℚ[X]) : (rootsC p).card ≤ p.natDegree := by
  unfold rootsC aroots
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (natDegree_map _))
lemma rankSpl (p : ℚ[X]) : finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  classical
  let _ : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have he : Fintype.card (p.rootSet ℂ) = (rootsC p).card := by
    simp [rootSet,rootsC]
  have h := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p ℂ)
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (p.rootSet ℂ)),Fintype.card_perm,he] at h
  have : IsGalois ℚ p.SplittingField := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  rw [← IsGalois.card_aut_eq_finrank]
  exact h.trans (Nat.factorial_le (cardC p))
lemma torsion {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] {k : ℕ}
    (hk : finrank ℚ K ≤ k.factorial) (x : K) (q : ℕ) (hq : 0 < q) (hx : x^q = 1) :
    x ^ period k = 1 := by
  have hn : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q,hq,hx⟩)
  have hh := IsPrimitiveRoot.orderOf x
  have hirr : Irreducible (cyclotomic (Nat.lcm (orderOf x) (orderOf x)) ℚ) := by
    rw [Nat.lcm_self]
    exact cyclotomic.irreducible_rat hn
  have h := IsPrimitiveRoot.lcm_totient_le_finrank hh hh hirr
  rw [Nat.lcm_self] at h
  have hb := phiBound _ hn
  have ht : orderOf x ≤ 2 * (k.factorial)^2 :=
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.trans hk) _))
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hn,ht⟩)
lemma separate {k : ℕ} {p : ℚ[X]} (hk : p.natDegree = k) {a b : ℂ}
    (ha : a ∈ rootsC p) (hb : b ∈ rootsC p) (hn : b ≠ 0)
    {q : ℕ} (hq : 0 < q) (he : (a ^ period k)^q = (b ^ period k)^q) :
    a ^ period k = b ^ period k := by
  let _ : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  let f := IsScalarTower.toAlgHom ℚ p.SplittingField ℂ
  obtain ⟨x,hx⟩ := (Gal.mapRoots_bijective p ℂ).2 ⟨a,ha⟩
  obtain ⟨y,hy⟩ := (Gal.mapRoots_bijective p ℂ).2 ⟨b,hb⟩
  have hx' : f x = a := congrArg Subtype.val hx
  have hy' : f y = b := congrArg Subtype.val hy
  have ht : (x.val / y.val)^(period k * q) = 1 := by
    refine (show Function.Injective f from f.injective) ?_
    rw [map_pow,map_div₀,hx',hy',map_one,div_pow,pow_mul,pow_mul,he,div_self]
    exact pow_ne_zero _ (pow_ne_zero _ hn)
  by_cases h : period k = 0
  · simp [h]
  have t := torsion ((rankSpl p).trans_eq (congrArg Nat.factorial hk))
    _ _ (Nat.mul_pos (Nat.pos_of_ne_zero h) hq) ht
  have ht' := congrArg f t
  rw [map_pow,map_div₀,hx',hy',map_one,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)] at ht'
  exact ht'
variable {k : ℕ}
abbrev V (k : ℕ) := Fin k → ℂ
abbrev Op (k : ℕ) := Module.End ℂ (V k)
def nil (T : Op k) (a : ℂ) := T - a • (1 : Op k)
lemma expand (T : Op k) (a : ℂ) (w : V k) (m : ℕ) (i : Fin k) :
    (T^m) w i = ∑ j ∈ range (m+1), ((nil T a)^j) w i * a^(m-j) * (m.choose j : ℂ) := by
  have hc : Commute (nil T a) (a • (1 : Op k)) := (Commute.one_right _).smul_right a
  have he := hc.add_pow m
  rw [show nil T a + a • 1 = T by simp [nil]] at he
  rw [he,LinearMap.sum_apply]
  simp only [V, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_pow,one_pow,show (↑(m.choose j) : Op k) = (m.choose j : ℂ) • (1 : Op k) by
    simp [Nat.cast_smul_eq_nsmul]]
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,one_apply_eq_self,map_smul,Pi.smul_apply,smul_eq_mul]
  ring
lemma kill (T : Op k) (w : V k) (hw : (T^k) w = 0) {j : ℕ} (hj : k ≤ j) :
    (T^j) w = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm,pow_add,mul_apply_eq_comp,hw,map_zero]
def binPoly (T : Op k) (a : ℂ) (w : V k) (i : Fin k) : ℂ[X] :=
  ∑ j ∈ range k, C (((nil T a)^j) w i / a^j / (j.factorial : ℂ)) * descPochhammer ℂ j
lemma degBin (T : Op k) (a : ℂ) (w : V k) (i : Fin k) :
    (binPoly T a w i).natDegree ≤ k - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [mem_range] at hj
  exact natDegree_mul_le.trans (by rw [natDegree_C,descPochhammer_natDegree]; omega)
lemma valBin (T : Op k) (a : ℂ) (w : V k) (i : Fin k)
    (ha : a ≠ 0) (hw : (nil T a ^ k) w = 0) (m : ℕ) (hm : k ≤ m) :
    (T^m) w i = (binPoly T a w i).eval (m : ℂ) * a^m := by
  rw [expand T a,binPoly,eval_finsetSum,sum_mul]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show k ≤ m+1 by omega)) ?_)
  · apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := (mem_range.mp hj).le.trans hm
    rw [eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,pow_sub₀ _ ha hjm]
    field_simp
  · intro j _ hj
    rw [kill _ _ hw (le_of_not_gt (mt mem_range.mpr hj)),Pi.zero_apply,zero_mul,zero_mul]
def op (M : Matrix (Fin k) (Fin k) ℚ) : Op k :=
  Matrix.toLin' (M.map (algebraMap ℚ ℂ))
lemma decomp (M : Matrix (Fin k) (Fin k) ℚ) (v : V k) :
    ∃ w : ℂ → V k, (∑ a ∈ rootsC M.charpoly, w a) = v ∧
    ∀ a, (nil (op M) a ^ k) (w a) = 0 := by
  let T := op M
  let U (a : ℂ) := T.genEigenspace a (k : ℕ∞)
  have ht : (⨆ a ∈ rootsC M.charpoly, U a) = ⊤ := by
    apply top_unique
    rw [← iSup_maxGenEigenspace_eq_top T]
    refine iSup_le fun a => ?_
    rw [maxGenEigenspace_eq_genEigenspace_finrank,show finrank ℂ (V k) = k by simp [V]]
    by_cases h : U a = ⊥
    · exact h.le.trans bot_le
    have he := hasEigenvalue_of_hasGenEigenvalue (hasGenEigenvalue_iff.mpr h)
    have hr := (T.hasEigenvalue_iff_isRoot_charpoly a).mp he
    rw [show T = op M from rfl,op,Matrix.charpoly_toLin',Matrix.charpoly_map] at hr
    have ha : a ∈ rootsC M.charpoly := by
      rw [rootsC,Multiset.mem_toFinset,aroots,mem_roots (M.charpoly_monic.map _).ne_zero]
      exact hr
    exact le_iSup₂_of_le a ha le_rfl
  obtain ⟨w,hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := rootsC M.charpoly)
    U v).mp (by rw [ht]; trivial)
  exact ⟨fun a => w a,hw,fun a => mem_genEigenspace_nat.mp (w a).property⟩
def companion (c : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => if i.val+1 < k then (if j.val = i.val+1 then 1 else 0) else c j
def state (u : ℕ → ℤ) (k n : ℕ) : V k := fun i => (u (n+i.val) : ℂ)
lemma recur (c : Fin k → ℤ) (u : ℕ → ℤ)
    (h : ∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) (n : ℕ) :
    (op (companion c) ^ n) (state u k 0) = state u k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    funext i
    rw [op,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
    by_cases hi : i.val + 1 < k
    · rw [sum_eq_single (⟨i.val+1,hi⟩ : Fin k)]
      · simp [companion,hi,state,show n.succ+i.val = n+(i.val+1) by omega]
      · intro j _ hj
        have hj' : j.val ≠ i.val+1 := fun e => hj (Fin.ext e)
        simp [companion,hi,hj']
      · simp
    · simp [companion,hi,state,show n.succ+i.val = n+k by omega,h]
def tailP (T : Op k) (a : ℂ) (w : V k) (i : Fin k) (r L : ℕ) : ℂ[X] :=
  C (a^(k+r)) * (binPoly T a w i).comp (C ((k+r : ℕ) : ℂ) + C (L : ℂ) * X)
lemma degTail (T : Op k) (a : ℂ) (w : V k) (i : Fin k) (r L : ℕ) :
    (tailP T a w i r L).natDegree ≤ k-1 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine natDegree_comp_le.trans ?_
  have h : (C ((k+r : ℕ) : ℂ) + C (L : ℂ) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide) ?_)
    exact natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul (degBin T a w i) h).trans (by simp)
lemma valTail (T : Op k) (a : ℂ) (w : V k) (i : Fin k) (r L n : ℕ)
    (ha : a ≠ 0) (hw : (nil T a ^ k) w = 0) :
    (T^(k+r+L*n)) w i = (tailP T a w i r L).eval (n : ℂ) * (a^L)^n := by
  rw [valBin T a w i ha hw _ (by omega),tailP,eval_mul,eval_C,eval_comp,eval_add,
    eval_mul,eval_C,eval_C,eval_X,Nat.cast_add,Nat.cast_mul,pow_add,pow_mul]
  ring
lemma raw (M : Matrix (Fin k) (Fin k) ℚ) (v : V k) (i : Fin k) (r L : ℕ) :
    ∃ P : ℂ → ℂ[X], (∀ a, (P a).natDegree ≤ k-1) ∧
      ∀ n : ℕ, (op M ^ (k+r+L*n)) v i =
        ∑ a ∈ (rootsC M.charpoly).erase 0, (P a).eval (n : ℂ) * (a^L)^n := by
  obtain ⟨w,hw,hz⟩ := decomp M v
  refine ⟨fun a => tailP (op M) a (w a) i r L,fun a => degTail ..,fun n => ?_⟩
  rw [← hw,map_sum]
  simp only [V,Finset.sum_apply]
  rw [← sum_subset (erase_subset 0 (rootsC M.charpoly)) (f := fun a =>
    (op M ^ (k+r+L*n)) (w a) i) ?_]
  · exact sum_congr rfl fun a ha =>
      valTail _ a _ i r L n (mem_erase.mp ha).1 (hz a)
  · intro a ha hn
    have e : a = 0 := by simpa [ha] using hn
    subst a
    have hk : (op M ^ k) (w 0) = 0 := by simpa [nil] using hz 0
    rw [kill _ _ hk (by omega),Pi.zero_apply]
lemma merge (hk : 1 ≤ k) (p : ℚ[X]) (hp : p.natDegree = k)
    (P : ℂ → ℂ[X]) (hP : ∀ x, (P x).natDegree ≤ k-1) :
    ∃ s : ℕ, s ≤ k ∧ ∃ (α : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      (∀ i, α i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
      (∀ i, Q i ≠ 0 ∧ (Q i).natDegree < k) ∧
      ∀ n : ℕ, (∑ a ∈ (rootsC p).erase 0, (P a).eval (n : ℂ) * (a ^ period k)^n) =
        ∑ i : Fin s, (Q i).eval (n : ℂ) * (α i)^n := by
  classical
  let S := (rootsC p).erase 0
  let g : ℂ → ℂ := fun x => x ^ period k
  let A := S.image g
  let R (b : ℂ) := ∑ a ∈ S with g a = b, P a
  let B := A.filter fun b => R b ≠ 0
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥B = B.card by simp)).symm
  have src (j : Fin B.card) : ∃ a ∈ S, g a = (e j).val :=
    mem_image.mp (mem_filter.mp (e j).property).1
  refine ⟨B.card,?_,fun j => (e j).val,fun j => R (e j).val,?_,?_,?_,?_⟩
  · exact (card_filter_le ..).trans (card_image_le.trans
      ((card_le_card (erase_subset _ _)).trans ((cardC p).trans_eq hp)))
  · intro j
    obtain ⟨a,ha,he⟩ := src j
    change (e j).val ≠ 0
    rw [← he]
    exact pow_ne_zero _ (mem_erase.mp ha).1
  · intro i j hij q hq h
    obtain ⟨a,ha,he⟩ := src i
    obtain ⟨b,hb,hf⟩ := src j
    change (e i).val ^ q = (e j).val ^ q at h
    rw [← he,← hf] at h
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [← he,← hf]
    exact separate hp (mem_erase.mp ha).2 (mem_erase.mp hb).2 (mem_erase.mp hb).1 hq h
  · intro j
    exact ⟨(mem_filter.mp (e j).property).2,
      lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ P (fun a _ => hP a)) (by omega)⟩
  · intro n
    let F (b : ℂ) := (R b).eval (n : ℂ) * b^n
    have hsum : ∑ j, F (e j).val = ∑ b ∈ B, F b := by
      rw [Equiv.sum_comp e (fun b => F b.val)]
      exact (sum_subtype B (p := fun b => b ∈ B) (fun _ => Iff.rfl) F).symm
    rw [hsum, sum_subset (show B ⊆ A from filter_subset ..) (by
      intro b hb hn
      have h : R b = 0 := by simpa [B,hb] using hn
      simp [F,h])]
    rw [← sum_fiberwise_of_maps_to (s := S) (t := A) (g := g)
      (fun a ha => mem_image_of_mem _ ha) (fun a => (P a).eval (n : ℂ) * (a ^ period k)^n)]
    refine sum_congr rfl fun b hb => ?_
    unfold F R
    rw [eval_finsetSum,sum_mul]
    exact sum_congr rfl fun a ha => congrArg ((P a).eval (n : ℂ) * · ^ n) (mem_filter.mp ha).2
end
end CobaltSkolem
open CobaltSkolem

theorem Conjectures.Erdos.SkolemMergedTail : (∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ r : ℕ, r < L → ∃ s : ℕ, s ≤ k ∧
  ∃ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) := by
  intro k hk L c u hu r _
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨P,hP,hv⟩ := raw (companion c) (state u k 0) i r (period k)
  obtain ⟨s,hs,α,Q,ha,hq,hd,he⟩ := CobaltSkolem.merge hk (companion c).charpoly
    (by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]) P hP
  refine ⟨s,hs,α,Q,ha,hq,hd,fun n => ?_⟩
  rw [← he n,← hv n,recur c u hu]
  rfl
