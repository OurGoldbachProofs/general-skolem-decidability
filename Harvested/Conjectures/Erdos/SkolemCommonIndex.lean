import Mathlib
import Conjectures.Erdos.SkolemCommonIndex.Samples
import Conjectures.Erdos.SkolemCommonIndex.Rank
import Conjectures.Erdos.SkolemCommonIndex.Integral


namespace TailBound
open Finset

def periodCap (k : ℕ) := (2 * (k.factorial * k.factorial)).factorial
def sizeCap (k B d : ℕ) :=
  k + B + (B + (2*d + ((k+2) * (k+B+B*(2*d)+1) + (3*d+1)*(3*d+1)) * (d+1) + 1)) + 1
def exponent (k : ℕ) := sizeCap k (periodCap k) (k*k)

lemma factPrim : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (f := fun i a : ℕ => (i+1)*a) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((n+1) * ·) ih

theorem expComp : Computable exponent := by
  apply Primrec.to_comp
  unfold exponent sizeCap periodCap
  repeat' first | exact Primrec.id | exact Primrec.const _ | apply factPrim.comp |
    apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp

theorem leBase (M x : ℕ) (hM : 2 ≤ M) : x ≤ (M+1)^x :=
  (Nat.lt_two_pow_self (n := x)).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem growth {k M : ℕ} (hM : 2 ≤ M) (c : Fin k → ℤ) (u : ℕ → ℤ)
    (hrec : ∀ n, u (n+k) = ∑ i, c i * u (n+i.val))
    (hc : ∀ i, (c i).natAbs ≤ M) (hu : ∀ i < k, (u i).natAbs ≤ M)
    (x : ℕ) : (u x).natAbs ≤ (M+1)^((k+2)*(x+1)) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x < k
    · exact (hu _ h).trans ((Nat.le_succ _).trans
        (Nat.le_self_pow (by positivity : (k+2)*(x+1) ≠ 0) _))
    let n := x-k
    have he : x = n+k := by unfold n;omega
    have H : u x = ∑ i, c i * u (n+i.val) := (congrArg u he).trans (hrec n)
    rw [H]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin k, M * (M+1)^((k+2)*x) := by
        apply sum_le_sum
        intro i _
        have hlt : n+i.val < x := by omega
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hc _) ((ih _ hlt).trans (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ hlt)))
      _ = k * M * (M+1)^((k+2)*x) := by simp [mul_assoc]
      _ ≤ (M+1)^(k+2) * (M+1)^((k+2)*x) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (leBase _ _ hM)
          ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
      _ = _ := by rw [← pow_add]; congr 1; ring

lemma plusBound {M a b e f : ℕ} (hM : 2 ≤ M) (ha : a ≤ (M+1)^e) (hb : b ≤ (M+1)^f) :
    a+b ≤ (M+1)^(e+f+1) := by
  have h1 := ha.trans (Nat.pow_le_pow_right (by omega : M+1 > 0) (by omega : e ≤ e+f))
  have h2 := hb.trans (Nat.pow_le_pow_right (by omega : M+1 > 0) (by omega : f ≤ e+f))
  rw [pow_succ]
  exact (show a+b ≤ (M+1)^(e+f)*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))

theorem finish {M k L B r d h n y : ℕ} (hM : 2 ≤ M) (hl : L ≤ B) (hr : r < L)
    (hh : h ≤ 2*d) (hy : y ≤ (M+1)^((k+2)*(k+r+L*h+1)))
    (hn : n ≤ h + (y*(h+d+1)^(h+d+1))^(d+1)) :
    k+r+L*n ≤ (M+1)^sizeCap k B d := by
  have hy' : y ≤ (M+1)^((k+2)*(k+B+B*(2*d)+1)) := by
    apply hy.trans
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul hl hh)) _)
  have hz : (h+d+1)^(h+d+1) ≤ (M+1)^((3*d+1)*(3*d+1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ((show h+d+1 ≤ 3*d+1 by omega).trans
      (leBase M _ hM)) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  unfold sizeCap
  apply plusBound hM
  · exact (show k+r ≤ k+B by omega).trans (leBase M _ hM)
  rw [pow_add (M+1) B]
  refine Nat.mul_le_mul (hl.trans (leBase M _ hM)) (hn.trans ?_)
  apply plusBound hM (hh.trans (leBase M _ hM))
  rw [pow_mul, pow_add (M+1)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hy' hz) _
end TailBound


open TailBound

/-- A common root divides out of the sampled recurrence. The resulting Hankel
    matrix has deficient rank. Clearing denominators and reducing at an early
    nonzero sample turns it into a scalar matrix modulo the index difference. -/
theorem Conjectures.Erdos.SkolemCommonIndex : (∃ C : ℕ → ℕ, Computable C ∧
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
  ∀ n : ℕ, (∀ i, (P i).eval (n : ℂ) = 0) → k+r+L*n ≤ (M+1)^(C k)) := by
  classical
  refine ⟨exponent, expComp, ?_⟩
  intro k hk L c u hrec M hM hc hu r hr s hs hsk a P data n hrn
  obtain ⟨ha,hd,hp,hv⟩ := data
  have hin : Function.Injective a := by
    intro i j hij
    by_contra h
    exact hd i j h 1 le_rfl (by rw [hij])
  let v : ℕ → ℤ := fun x => u (k+r+L*x)
  have he : ∀ x, (v x : ℂ) = seqVal a P x := hv
  let d := k*k
  have hdim : s*k ≤ d := Nat.mul_le_mul_right k hsk
  let i : Fin s := ⟨0,hs⟩
  obtain ⟨l,hl,hval⟩ := samples a ha hin i d d (fun _ => k) P
    (by simpa using hdim) (fun j _ => (hp j).2) (hp i).1
  let h := d+l
  have hh : d ≤ h := Nat.le_add_right _ _
  have hne : v h ≠ 0 := by
    intro eq
    apply hval
    change seqVal a P h = 0
    rw [← he, eq, Int.cast_zero]
  obtain ⟨Q,hQ,hfactor⟩ := factorSeq n v a P hp he hrn
  have hz := zero_det hh (seqVal a Q) hfactor
    (singular hdim a Q hQ (fun i => h-d+i.val) (fun j => d-j.val))
  have hn := bound_det hh hz hne
  have hL : L ≤ periodCap k := by
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    apply Finset.lcm_dvd
    intro b hb
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
    rw [pow_two] at hb₂
    exact Nat.dvd_factorial hb₁ hb₂
  exact finish hM hL hr (show h ≤ 2*d by unfold h;omega)
    (growth hM c u hrec hc hu (k+r+L*h)) hn
