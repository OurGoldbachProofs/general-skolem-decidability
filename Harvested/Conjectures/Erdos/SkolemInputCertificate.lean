import Mathlib
import Conjectures.Erdos.SkolemTailSpectrum
import Conjectures.Erdos.SkolemRootField
import Conjectures.Erdos.SkolemSampleDescent
import Conjectures.Erdos.SkolemInputEnvelope
import Conjectures.Erdos.SkolemIntegralDeterminant
import Conjectures.Erdos.SkolemTupleDiscriminant
import Conjectures.Erdos.SkolemSampleHeight
import Conjectures.Erdos.SkolemCoeffVector

namespace SIC
open Finset
noncomputable section

def limit (k : ℕ) := (2 * (Nat.factorial k)^2).factorial
def coeff (k : ℕ) := k*(1+k^2) + (limit k*k^2)*2 + 1 + (k+limit k*(k^2+1))*(k+1)
def total (k : ℕ) := k.factorial*(2+k+2*k.factorial+2) + limit k*2 +
  k*(2*((k^2).factorial + k^2*coeff k))

lemma fac : Primrec Nat.factorial := by
  have h : Primrec₂ (fun i b : ℕ => (i+1)*b) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ]; exact congrArg (fun v => (n+1)*v) ih

lemma computable : Computable total := by
  apply Primrec.to_comp
  unfold total coeff limit
  simp only [sq]
  repeat' first | exact Primrec.id | exact Primrec.const _ | apply Primrec.nat_add.comp
                | apply Primrec.nat_mul.comp | apply fac.comp

def Good (M : ℕ) (x : ℝ) (a : ℕ) : Prop := 1 ≤ x ∧ Real.log x ≤ a * (1+Real.log M)
variable {M k : ℕ} {x y : ℝ} {a b : ℕ}
lemma const (hM : 2 ≤ M) (n : ℕ) (hn : 1 ≤ n) : Good M n n := by
  have h : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨hn', (Real.log_le_self (by linarith : 0 ≤ (n:ℝ))).trans
    (le_mul_of_one_le_right (by positivity) (by linarith [Real.log_nonneg h]))⟩

lemma Good.mul (h : Good M x a) (g : Good M y b) : Good M (x*y) (a+b) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.1 g.1,?_⟩
  rw [Real.log_mul (by linarith [h.1]) (by linarith [g.1]),Nat.cast_add, add_mul]
  exact add_le_add h.2 g.2

lemma Good.pow (h : Good M x a) (n : ℕ) : Good M (x^n) (n*a) := by
  refine ⟨one_le_pow₀ h.1,?_⟩
  rw [Real.log_pow, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

lemma Good.le (h : Good M x a) (ha : a ≤ b) : Good M x b := by
  have hh : 0 ≤ Real.log M := by
    by_cases hm : M = 0
    · simp [hm]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by linarith))⟩

def env (k M L : ℕ) := (1+k^2)^k * (1+M)^(L*k^2) * M * (k*M)^(k+L*(k^2+1))

lemma base (hM : 2 ≤ M) : Good M M 1 ∧ Good M (1+M) 2 := by
  have h : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have ht : Real.log (1+M) ≤ Real.log (2*M) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at ht
  exact ⟨⟨h,by push_cast;linarith⟩,⟨by linarith,by
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), Real.log_nonneg h]⟩⟩

lemma envBound (hk : 1 ≤ k) (hM : 2 ≤ M) {L : ℕ} (hL : L ≤ limit k) :
    Good M (env k M L) (coeff k) := by
  obtain ⟨m,p⟩ := base hM
  have h := ((((const hM (1+k^2) (by omega)).pow k).mul (p.pow (L*k^2))).mul m).mul
    (((const hM k hk).mul m).pow (k+L*(k^2+1)))
  apply Good.le (a:=k*(1+k^2)+(L*k^2)*2+1+(k+L*(k^2+1))*(k+1))
  · unfold env
    push_cast at h ⊢
    exact h
  · unfold coeff
    gcongr

lemma limitBound (k : ℕ) : (Icc 1 (2*k.factorial^2)).lcm id ≤ limit k := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply Finset.lcm_dvd
  intro i hi
  exact Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

end
end SIC

open Module Finset SIC

set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.SkolemInputCertificate : (by
  classical
  exact
  ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
  ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
  (
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
    ∃ (K : Type) (_f : Field K) (_nf : NumberField K) (σ : K →ₐ[ℚ] ℂ),
      Module.finrank ℚ K ≤ k.factorial ∧
      ∃ (a : Fin s → K) (Q : Fin s → Polynomial K),
        (∀ i, σ (a i) = α i ∧ (Q i).map σ = P i) ∧
        let e := (Module.finrank ℚ K : ℝ)
        let B := (C k : ℝ) * (1 + Real.log (M : ℝ))
        Real.log |(NumberField.discr K : ℝ)| ≤ e * B ∧
        ∀ i, Height.logHeight₁ (a i) ≤ e * B ∧
          Height.logHeight (fun j : Option (Fin k) =>
            j.elim (1 : K) (fun l => (Q i).coeff l.val)) ≤ e * B) := by
  classical
  refine ⟨SIC.total, SIC.computable, ?_⟩
  intro k hk L c u hu M hM hc hi r hr s hs hsk α P hp
  obtain ⟨K,f,nf,σ,hdeg,x,hx,hsep,hb,hroots⟩ :=
    Conjectures.Erdos.SkolemRootField k M hk hM c hc
  let _ : Field K := f
  let _ : NumberField K := nf
  have spec := Conjectures.Erdos.SkolemTailSpectrum k hk c u hu r hr s hs hsk α P hp
  have rep (i : Fin s) : ∃ j, σ (x j) ^ L = α i := by
    obtain ⟨z,_,he,hz⟩ := spec i
    obtain ⟨j,rfl⟩ := (hroots z).mp he
    exact ⟨j,hz⟩
  choose j hj using rep
  let a : Fin s → K := fun i => (x (j i))^L
  have ha (i) : σ (a i) = α i := by simp only [a,map_pow]; exact hj i
  have hai : Function.Injective a := by
    intro i l h
    by_contra ne
    apply hp.2.1 i l ne 1 le_rfl
    rw [pow_one,pow_one,← ha i,← ha l,h]
  have haz (i) : a i ≠ 0 := fun h => hp.1 i (by rw [← ha i,h,map_zero])
  have hint (i) : IsIntegral ℤ (a i) := (hx (j i)).pow L
  have hav (τ : K →ₐ[ℚ] ℂ) (i) : ‖τ (a i)‖ ≤ (1+(M:ℝ))^L := by
    simp only [a, map_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb τ (j i)) L
  have samp (n : ℕ) :
      σ (u (k+r+L*n) : K) = ∑ i, (P i).eval (n : ℂ) * (σ (a i))^n := by
    simp only [map_intCast,ha]
    exact hp.2.2.2 n
  obtain ⟨Q,hQ⟩ := Conjectures.Erdos.SkolemSampleDescent K σ s k hs hk a hai haz P
    (fun i => (hp.2.2.1 i).2) (fun n _ => ⟨_,samp n⟩)
  have same (n : ℕ) : (∑ i, (Q i).eval (n:K) * (a i)^n) = (u (k+r+L*n) : K) := by
    apply σ.injective
    change σ (∑ i, (Q i).eval (n:K) * (a i)^n) = σ (u (k+r+L*n) : K)
    rw [samp n, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_pow]
    change σ.toRingHom ((Q i).eval (n:K)) * σ (a i)^n = _
    have hqi : (Q i).map σ.toRingHom = P i := (hQ i).2
    rw [← Polynomial.eval_map_apply, hqi, map_natCast]
  have hL : L ≤ limit k := limitBound k
  have ht : s*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hsk
  have env' := Conjectures.Erdos.SkolemInputEnvelope k hk c u hu M hM hc hi r hr
  have hU := envBound hk hM hL
  have hH := Conjectures.Erdos.SkolemSampleHeight K s k hs hk a hai haz hint Q
    (fun i => (hQ i).1) (SIC.env k M L) hU.1
    (by
      intro n _
      change IsIntegral ℤ (∑ i, (Q i).eval (n:K) * (a i)^n)
      rw [same n]
      exact isIntegral_intCast _)
    (by
      intro τ n hn
      change ‖τ (∑ i, (Q i).eval (n:K) * (a i)^n)‖ ≤ (SIC.env k M L:ℝ)
      rw [same n,map_intCast,Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact
        (Nat.cast_le (α:=ℝ)).mpr (env' n (lt_of_lt_of_le hn ht)).1)
    (by
      intro τ n l hn hl i
      simp only [a,map_pow]
      exact (env' n (lt_of_lt_of_le hn ht)).2 _ (hb τ (j i)) l hl)
  refine ⟨K,f,nf,σ,hdeg,a,Q,fun i => ⟨ha i,(hQ i).2⟩,?_⟩
  let e := (finrank ℚ K : ℝ)
  have he : 0 < e := by
    change (0:ℝ) < (finrank ℚ K:ℝ)
    exact_mod_cast (show 0 < finrank ℚ K from Module.finrank_pos)
  have hfac := Nat.factorial_pos k
  have gm := (SIC.base hM).2
  constructor
  · have hd := Conjectures.Erdos.SkolemTupleDiscriminant K k k.factorial hk hdeg x
      (1+M) gm.1 hx hsep hb
    have gb := (((SIC.const hM 2 (by decide)).mul (SIC.const hM k hk)).mul
      ((SIC.const hM k.factorial hfac).pow 2)).mul gm
    have gb' := (gb.pow k.factorial).le (b:=total k) (by unfold total; omega)
    rw [mul_comm e, ← div_le_iff₀ he]
    refine hd.trans ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (Real.log_nonneg gb.1)).trans ?_)
    have t := gb'.2
    rw [Real.log_pow] at t
    exact t
  intro i
  constructor
  · let A : Matrix (Fin 1) (Fin 1) K := fun _ _ => a i
    have dt := Conjectures.Erdos.SkolemIntegralDeterminant K 1 _ (gm.pow L).1 A
      (fun _ _ => hint i) (fun τ _ _ => hav τ i)
    have g := (gm.pow L).le (b:=total k) (by
      unfold total
      have := Nat.mul_le_mul_right 2 hL
      omega)
    have g' := mul_le_mul_of_nonneg_left g.2 he.le
    have hdet : A.det = a i := by rw [Matrix.det_unique]
    simp only [hdet,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at dt
    exact dt.trans g'
  · refine (Conjectures.Erdos.SkolemCoeffVector K k (Q i)).trans ?_
    let W := ((s*k).factorial:ℝ)*(SIC.env k M L:ℝ)^(s*k)
    have gv : Good M W ((s*k).factorial+s*k*coeff k) :=
      (SIC.const hM (s*k).factorial (Nat.factorial_pos _)).mul (hU.pow (s*k))
    have gv' := ((gv.pow 2).pow k).le (b:=total k) (by
      unfold total
      refine le_trans ?_ (Nat.le_add_left _ _)
      gcongr)
    have gg := gv'.2
    rw [Real.log_pow, Real.log_pow] at gg
    refine (sum_le_sum fun l _ => hH i l.val).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (k:ℝ)*(2*e*Real.log W) ≤ e*_
    rw [show (k:ℝ)*(2*e*Real.log W) = e*((k:ℝ)*((2:ℕ)*Real.log W)) by push_cast;ring]
    exact mul_le_mul_of_nonneg_left gg he.le
