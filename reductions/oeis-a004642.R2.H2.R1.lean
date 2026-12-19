import OMAReductions.R_oeis_a004642_R2
import Mathlib

/-!
# Sloane's ternary zero problem, from 1458 to 86093441 and beyond

The mod-2187 observation in @Haruzame0's R1 is lifted to all depths.
The period modulo 3^(k+1) is exactly P = 2*3^k. If the first k+1 digits
have no zero, they give a binary word w. There is at most one exponent
r below P giving that word, and it is the first such exponent globally.
In each consecutive strip of P exponents starting at a positive multiple
of P, at most 2^(k+1) can survive. See sparse below.

For 1458 ≤ n < 2*3^16 we descend this tree in the kernel. We stop a branch
as soon as a zero is forced on the entire residue class. At the leaves
only the next 35 digits need to be inspected. The remaining tasks for
k ≥ 16 concern only the HIGH digits at the two translates r+P and r+2P
of the first representative of a binary word. Neither task needs to check
the entire interval or any of the finite range proved here.
-/


namespace Ternary

-- Based on the digit lemma of @Haruzame0 in the first reduction.
private theorem zeroDigit (i : ℕ) : ∀ N : ℕ, 3^i ≤ N → N/3^i%3=0 → 0 ∈ Nat.digits 3 N := by
  induction i with
  | zero =>
    intro N hN hz
    rw [Nat.digits_def' (by decide) (by simp only [pow_zero] at hN; omega)]
    simp only [pow_zero, Nat.div_one] at hz
    rw [hz]
    exact List.mem_cons_self
  | succ i ih =>
    intro N hN hz
    have hn : 0 < N := (Nat.pow_pos (by decide) : 0 < (3:ℕ)^(i+1)).trans_le hN
    rw [pow_succ] at hN hz
    rw [Nat.mul_comm (3^i) 3, ← Nat.div_div_eq_div_mul] at hz
    rw [Nat.digits_def' (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (N/3)
      ((Nat.le_div_iff_mul_le (by decide)).mpr hN) hz)

-- Lifting from 3^k to 3^(k+1) changes the high digit by a unit.
private theorem lift3 (k : ℕ) : ∃ u : ℕ,
    2^(2*3^k) = 1 + 3*3^k*(1+3*u) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+3^k*(1+3*u)^2+(3^k)^2*(1+3*u)^3,?_⟩
    rw [pow_succ,← mul_assoc,pow_mul,hu]
    ring

private theorem many (k t : ℕ) : ∃ v : ℕ,
    2^(2*3^k*t) = 1 + 3*3^k*(t+3*v) := by
  obtain ⟨u,hu⟩ := lift3 k
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+u+3^k*(t+3*v)*(1+3*u),?_⟩
    rw [Nat.mul_succ,pow_add,hv,hu]
    ring

private theorem period (k a t : ℕ) :
    2^(a+2*3^k*t) ≡ 2^a [MOD 3^(k+1)] := by
  obtain ⟨v,hv⟩ := many k t
  rw [pow_add 2 a,hv,pow_succ']
  have small : 1+3*3^k*(t+3*v) ≡ 1 [MOD 3*3^k] := by
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  simpa only [mul_one] using small.mul_left (2^a)

private theorem order3 (k t : ℕ) (h : 2^t ≡ 1 [MOD 3^(k+1)]) :
    2*3^k ∣ t := by
  induction k generalizing t with
  | zero =>
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e|e
    · simp; omega
    · have he := period 0 1 (t/2)
      rw [show 1+2*3^0*(t/2) = t by norm_num; omega] at he
      exfalso
      exact (show ¬ ((2:ℕ)^1 ≡ 1 [MOD 3^(0+1)]) by decide) (he.symm.trans h)
  | succ k ih =>
    obtain ⟨u,rfl⟩ := ih t (h.of_dvd (pow_dvd_pow 3 (by omega)))
    obtain ⟨v,hv⟩ := many k u
    rw [hv] at h
    have he : 3^(k+1+1) ∣ 3*3^k*(u+3*v) := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) (by simpa using h)
    rw [pow_succ, pow_succ' 3 k] at he
    have hd : 3 ∣ u + 3*v := Nat.dvd_of_mul_dvd_mul_left (by positivity) he
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_dvd_mul_left _ (by omega)

private theorem firstPeriod {a b k : ℕ} (h : 2^a ≡ 2^b [MOD 3^(k+1)])
    (small : a < 2*3^k) : a ≤ b := by
  by_contra! lt
  have hd : 2*3^k ∣ a-b := by
    apply order3
    apply Nat.ModEq.cancel_left_of_coprime
      ((((show Nat.Coprime 3 2 by decide).pow_left (k+1)).pow_right b).gcd_eq_one)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one]
    exact h
  exact (Nat.le_of_dvd (by omega) hd).not_gt (by omega)

private theorem readDigit {a b k : ℕ} (h : a ≡ b [MOD 3^(k+1)]) :
    a/3^k%3 = b/3^k%3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  rw [pow_succ] at h
  exact congrArg (· / 3^k) h

private theorem allDigits (a b k : ℕ) (h : ∀ i < k, a/3^i%3 = b/3^i%3) :
    a ≡ b [MOD 3^k] := by
  induction k with
  | zero => simp only [Nat.ModEq,pow_zero,Nat.mod_one]
  | succ k ih =>
    have lo := ih (fun i hi => h i (by omega))
    have hi := h k (by omega)
    unfold Nat.ModEq at lo ⊢
    rw [pow_succ]
    have ea := Nat.mod_add_div (a%(3^k*3)) (3^k)
    have eb := Nat.mod_add_div (b%(3^k*3)) (3^k)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at ea eb
    rw [lo,hi] at ea
    exact ea.symm.trans eb

-- Each node stands for all exponents a + 2*3^k*b, not only for a.
-- The four registers are a, 3^k, 2^a, 2^(2*3^k), the latter two modulo 3^51.
set_option maxHeartbeats 3500000 in
private theorem searchSound (D E : ℕ) (cap : D+E ≤ 51) :
    let scan := Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => false) (fun _ prev z => Nat.beq (z%3) 0 || prev (z/3))
    let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun a m x _ => Nat.ble a 1457 || scan E (x/m))
      (fun _ prev a m x u =>
        let U := u*u*u % 3^51
        Nat.beq (x/m%3) 0 ||
          (prev a (m*3) x U &&
           prev (a+2*m) (m*3) (x*u % 3^51) U &&
           prev (a+4*m) (m*3) (x*u*u % 3^51) U))
    (run D 0 1 1 4 = true ∧ run D 1 1 2 4 = true) →
      ∀ n : ℕ, 1457 < n → n < 2*3^D → ∃ i < 51, 2^n/3^i%3 = 0 := by
  intro scan run result n lo hi
  by_contra! none
  have skip (k a b : ℕ) (hk : k < 51) (he : n = a+2*3^k*b) :
      Nat.beq (2^a%3^51 / 3^k%3) 0 = false := by
    have hm : 2^n ≡ 2^a%3^51 [MOD 3^(k+1)] := by
      rw [he]
      apply (period k a b).trans
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : k+1 ≤ 51))).symm
    rw [← readDigit hm]
    exact Bool.eq_false_iff.mpr (fun h => none k hk (Nat.beq_eq.mp h))
  have clearTail (e k : ℕ) (h : k+e ≤ 51) :
      scan e (2^n%3^51/3^k) = false := by
    induction e generalizing k with
    | zero => rfl
    | succ e ih =>
      change (Nat.beq (2^n%3^51/3^k%3) 0 || scan e (2^n%3^51/3^k/3)) = false
      rw [skip k n 0 (by omega) (by simp), Nat.div_div_eq_div_mul,← pow_succ,
        ih (k+1) (by omega)]
      rfl
  have prod3 (a b c : ℕ) :
      (a%3^51 * (b%3^51) * (c%3^51))%3^51 = a*b*c%3^51 := by
    rw [Nat.mul_mod_mod,← Nat.mod_mul_mod (a%3^51*(b%3^51)),
      Nat.mul_mod_mod,Nat.mod_mul_mod a b,Nat.mod_mul_mod]
  have go (d k a b : ℕ) (depth : d+k = D) (ht : b < 3^d)
      (he : n = a+2*3^k*b)
      (yes : run d a (3^k) (2^a%3^51) (2^(2*3^k)%3^51) = true) : False := by
    induction d generalizing k a b with
    | zero =>
      have hb : b = 0 := by simpa using ht
      rw [hb,mul_zero,add_zero] at he
      have hk : k = D := by omega
      subst a k
      change (Nat.ble n 1457 || scan E (2^n%3^51/3^D)) = true at yes
      rw [clearTail E D cap, Bool.or_false, Nat.ble_eq] at yes
      omega
    | succ d ih =>
      let m := 3^k
      let x := 2^a%3^51
      let u := 2^(2*3^k)%3^51
      let U := u*u*u%3^51
      change (Nat.beq (x/m%3) 0 ||
        (run d a (m*3) x U && run d (a+2*m) (m*3) (x*u%3^51) U &&
         run d (a+4*m) (m*3) (x*u*u%3^51) U)) = true at yes
      have eu : U = 2^(2*3^(k+1))%3^51 := by
        unfold U u
        rw [prod3,pow_succ 3 k,← mul_assoc 2 (3^k),pow_mul 2 (2*3^k),pow_succ (2^(2*3^k)) 2, pow_two]
      have e1 : x*u%3^51 = 2^(a+2*m)%3^51 := by
        unfold x u m
        rw [Nat.mul_mod_mod,Nat.mod_mul_mod,pow_add]
      have e2 : x*u*u%3^51 = 2^(a+4*m)%3^51 := by
        unfold x u m
        rw [prod3,← pow_add,← pow_add,show a+2*3^k+2*3^k = a+4*3^k by omega]
      have skip' : Nat.beq (x/m%3) 0 = false := skip k a b (by omega) he
      rw [skip',Bool.false_or,Bool.and_eq_true,Bool.and_eq_true,eu,e1,e2] at yes
      dsimp only [x,m] at yes
      rw [← pow_succ] at yes
      rw [pow_succ] at ht
      have eq : b = 3*(b/3) ∨ b = 1+3*(b/3) ∨ b = 2+3*(b/3) := by omega
      rcases eq with h|h|h
      · exact ih (k+1) a (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.1
      · exact ih (k+1) (a+2*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.1.2
      · exact ih (k+1) (a+4*3^k) (b/3) (by omega) (by omega)
          (by rw [he]; conv => lhs; rw [h]
              ring) yes.2
  by_cases p : n%2 = 0
  · exact go D 0 0 (n/2) (by omega) (by omega) (by norm_num; omega) result.1
  · exact go D 0 1 (n/2) (by omega) (by omega) (by norm_num; omega) result.2

-- Every exponent in [1458, 86093442) has a zero in its low 51 digits.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 35000000 in
theorem lowWindow : ∀ n : ℕ, 1457 < n → n < 2*3^16 → ∃ i < 51, 2^n/3^i%3 = 0 := by
  exact searchSound 16 35 (by decide) ⟨by decide +kernel,by decide +kernel⟩

private theorem shiftZero (k x : ℕ) (h : 0 ∈ Nat.digits 3 (x/3^k)) :
    0 ∈ Nat.digits 3 x := by
  induction k generalizing x with
  | zero => simpa only [pow_zero,Nat.div_one] using h
  | succ k ih =>
    have hx : 0 < x := by
      by_contra! he
      rw [show x = 0 by omega, Nat.zero_div,Nat.digits_zero] at h
      simp at h
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h
    rw [Nat.digits_def' (by decide) hx]
    exact List.mem_cons_of_mem _ (ih _ h)

-- A low ternary word with no zeros becomes a binary word by removing one
-- from each digit. It has a unique least exponent, by the exact order above.
theorem leastWord {n k r q : ℕ} (large : 3^k ≤ n) (small : r < 2*3^k)
    (eq : n = r+2*3^k*q) (bad : 0 ∉ Nat.digits 3 (2^n)) :
    ∃ w : Fin (k+1) → Fin 2,
      IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r := by
  have nz (i : Fin (k+1)) : 2^n/3^i.val%3 ≠ 0 := by
    have le : 3^i.val ≤ 2^n :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : i.val ≤ k)).trans
        (large.trans (Nat.lt_two_pow_self (n:=n)).le)
    exact fun h => bad (zeroDigit _ _ le h)
  let w := fun i : Fin (k+1) => (⟨2^n/3^i.val%3-1,by omega⟩ : Fin 2)
  have same (i : Fin (k+1)) : 2^r/3^i.val%3 = (w i).val + 1 := by
    have hm : 2^n ≡ 2^r [MOD 3^(k+1)] := eq.symm ▸ period k r q
    rw [← readDigit (hm.of_dvd (pow_dvd_pow 3 (by omega : i.val+1 ≤ k+1)))]
    have := nz i
    dsimp [w]
    omega
  refine ⟨w,same,?_⟩
  intro b hb
  apply firstPeriod _ small
  apply allDigits
  intro i hi
  exact (same ⟨i,hi⟩).trans (hb ⟨i,hi⟩).symm

-- In either strip, at most 2^(k+1) exponents can evade the low-digit test.
-- In particular this bounds the number of actual counterexamples as well.
theorem sparse (k q : ℕ) (hq : 0 < q) :
    ((Finset.Ico (2*3^k*q) (2*3^k*(q+1))).filter
      (fun a => 0 ∉ Nat.digits 3 (2^a))).card ≤ 2^(k+1) := by
  classical
  let T := (Finset.Ico (2*3^k*q) (2*3^k*(q+1))).filter
      (fun a => 0 ∉ Nat.digits 3 (2^a))
  suffices T.card ≤ (Finset.univ : Finset (Fin (k+1) → Fin 2)).card by simpa [T] using this
  apply Finset.card_le_card_of_forall_subsingleton fun a (w : Fin (k+1) → Fin 2) =>
    IsLeast {e : ℕ | ∀ i : Fin (k+1), 2^e/3^i.val%3 = (w i).val+1} (a-2*3^k*q)
  · intro a ha
    obtain ⟨ha,bad⟩ := Finset.mem_filter.mp ha
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ha
    rw [Nat.mul_succ] at hi
    have ge : 3^k ≤ a := le_trans (by omega : 3^k ≤ 2*3^k)
      ((Nat.le_mul_of_pos_right _ hq).trans lo)
    obtain ⟨w,hw⟩ := leastWord ge (by omega : a-2*3^k*q < 2*3^k)
      (Nat.sub_add_cancel lo).symm bad
    exact ⟨w,Finset.mem_univ _,hw⟩
  · rintro w _ a ⟨ha,pa⟩ b ⟨hb,pb⟩
    have e := pa.unique pb
    have lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    have lo' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
    omega

end Ternary

-- Reduction oeis-a004642.R2.H2.R1 of step oeis-a004642.R2.H2
-- Credit: @LRC07

namespace OMA.R_oeis_a004642_R2_H2_R1
open Ternary

def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+2*3^k) / 3^(k+1))

def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+4*3^k) / 3^(k+1))

theorem main : H1 → H2 → OMA.R_oeis_a004642_R2.H2 := by
  intro left right n lo
  by_cases small : n < 2*3^16
  · obtain ⟨i,hi,z⟩ := lowWindow n lo small
    apply zeroDigit i _ _ z
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ 51 by omega)).trans
      (le_trans (show 3^51 ≤ 2^100 by decide +kernel) (Nat.pow_le_pow_right (by decide) (by omega)))
  let k := Nat.log 3 (n/2)
  have low : 3^k ≤ n/2 := Nat.pow_log_le_self 3 (by omega)
  have high : n/2 < 3^k * 3 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (n/2)
  have bk : 16 ≤ k := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k ≤ 15)
    omega
  by_contra bad
  by_cases mid : n < 4*3^k
  · let r := n-2*3^k
    have eq : n = r+2*3^k*1 := by omega
    obtain ⟨w,hw⟩ := leastWord (k:=k) (by omega) (by omega : r < 2*3^k) eq bad
    apply bad
    apply shiftZero (k+1)
    rw [eq,mul_one]
    exact left k bk w r hw
  · let r := n-4*3^k
    have eq : n = r+2*3^k*2 := by omega
    obtain ⟨w,hw⟩ := leastWord (k:=k) (by omega) (by omega : r < 2*3^k) eq bad
    apply bad
    apply shiftZero (k+1)
    rw [show n = r+4*3^k by omega]
    exact right k bk w r hw

end OMA.R_oeis_a004642_R2_H2_R1
