import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-! A bit sieve for the finite part of Erdős problem 11 in the class 5 modulo 8. -/

namespace OMA.E11Step
def limit : Nat := 1250000

/-- Set the bits at the first `2^e` multiples of `period`. -/
def repeatBits (period : Nat) : Nat → Nat :=
  Nat.rec 1 (fun e bits => bits ||| (bits <<< (period * 2^e)))

/-- Mark indices where the square of an odd candidate divides `8*j+r`. -/
def mark (r p : Nat) : Nat :=
  let period := p*p
  let start := r * (period / 8)
  if start < limit then
    repeatBits period (Nat.log2 ((limit - 1 - start) / period) + 1) <<< start
  else 0

def candidate (p : Nat) : Bool :=
  decide (p ≤ 23) || (p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
    p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0)

def sieve (r : Nat) : Nat → Nat :=
  Nat.rec 0 (fun i rest =>
    let p := 2*i+3
    if candidate p then rest ||| mark r p else rest)

def shifted (bits shift : Nat) : Nat :=
  (bits <<< shift) ||| ((1 <<< shift) - 1)

-- Exponents 1 and 2 use the residues 3 and 1 at the original index.
-- Exponents 3 through 6 use residue 5 at indices shifted by 1, 2, 4, and 8.
def intersection : Nat :=
  let r5 := sieve 5 1580
  sieve 3 1580 &&& sieve 1 1580 &&& shifted r5 1 &&& shifted r5 2 &&&
    shifted r5 4 &&& shifted r5 8

def certificate : Nat :=
  intersection &&& ((1 <<< limit) - 1)

lemma repeatBits_testBit (period e t : Nat) (ht : t < 2^e) :
    (repeatBits period e).testBit (period*t) = true := by
  induction e generalizing t with
  | zero =>
      have : t = 0 := by simpa using ht
      subst t
      simp [repeatBits]
  | succ e ih =>
      change (repeatBits period e ||| (repeatBits period e <<< (period * 2^e))).testBit
        (period*t) = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h : t < 2^e
      · exact Or.inl (ih t h)
      · right
        have hle : 2^e ≤ t := Nat.le_of_not_gt h
        have hle' := Nat.mul_le_mul_left period hle
        have hlt : t - 2^e < 2^e := by rw [pow_succ, Nat.mul_two] at ht; omega
        rw [Nat.testBit_shiftLeft, ← Nat.mul_sub_left_distrib]
        simpa only [hle', decide_true, Bool.true_and] using ih _ hlt

lemma mark_testBit (r p t : Nat) (hp : 0 < p)
    (hj : r * (p*p / 8) + p*p*t < limit) :
    (mark r p).testBit (r * (p*p / 8) + p*p*t) = true := by
  let period := p*p
  let start := r * (period / 8)
  change start + period*t < limit at hj
  change (if start < limit then
    repeatBits period (Nat.log2 ((limit - 1 - start) / period) + 1) <<< start
    else 0).testBit (start + period*t) = true
  have hstart : start < limit := by omega
  have hpos : 0 < period := Nat.mul_pos hp hp
  have hbound : t ≤ (limit - 1 - start) / period := by
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.mul_comm]
    omega
  have hlog := Nat.lt_pow_succ_log_self (b := 2) (by decide) ((limit - 1 - start) / period)
  rw [← Nat.log2_eq_log_two] at hlog
  rw [if_pos hstart, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left]
  simp [repeatBits_testBit _ _ _ (lt_of_le_of_lt hbound hlog)]

lemma candidate_of_prime (p : Nat) (hp : p.Prime) : candidate p = true := by
  by_cases h : p ≤ 23
  · simp [candidate, h]
  · have avoid (q : Nat) (hq : 1 < q) (hq' : q ≤ 23) : p % q ≠ 0 := by
      intro hd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with he | he <;> omega
    simp [candidate, h, avoid 3 (by decide) (by decide), avoid 5 (by decide) (by decide),
      avoid 7 (by decide) (by decide), avoid 11 (by decide) (by decide),
      avoid 13 (by decide) (by decide), avoid 17 (by decide) (by decide),
      avoid 19 (by decide) (by decide), avoid 23 (by decide) (by decide)]

lemma sieve_testBit (r m i j : Nat) (hi : i < m) (hc : candidate (2*i+3) = true)
    (hj : (mark r (2*i+3)).testBit j = true) : (sieve r m).testBit j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
      change (if candidate (2*m+3) then sieve r m ||| mark r (2*m+3)
        else sieve r m).testBit j = true
      by_cases h : i = m
      · subst i
        simp [hc, Nat.testBit_or, hj]
      · have hprev := ih (by omega)
        split
        · simp [Nat.testBit_or, hprev]
        · exact hprev

lemma square_mod_eight (p : Nat) (hp : p % 2 = 1) : p*p % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [Nat.mul_mod, h]

lemma progression (r p j : Nat) (hr : r < 8) (hp : p*p % 8 = 1)
    (hd : p*p ∣ 8*j+r) : ∃ t, j = r * (p*p / 8) + p*p*t := by
  obtain ⟨c, hc⟩ := hd
  have hmod : r = c % 8 := calc
    r = (8*j+r) % 8 := by omega
    _ = (p*p*c) % 8 := congrArg (fun x => x % 8) hc
    _ = c % 8 := by rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
  have hp' : p*p = 8 * (p*p / 8) + 1 := by omega
  have hc' : c = 8 * (c / 8) + r := by omega
  have hmul : p*p*c = 8 * (r * (p*p / 8) + p*p*(c / 8)) + r := calc
    p*p*c = (p*p) * (8 * (c / 8) + r) := congrArg (fun x => (p*p)*x) hc'
    _ = 8 * (p*p*(c / 8)) + (p*p)*r := by ring
    _ = 8 * (p*p*(c / 8)) + (8 * (p*p / 8) + 1)*r :=
      congrArg (fun x => 8 * (p*p*(c / 8)) + x*r) hp'
    _ = _ := by ring
  exact ⟨c / 8, by omega⟩

lemma sieve_marks (r j : Nat) (hr : r < 8) (hodd : r % 2 = 1)
    (hj : j < limit) (hns : ¬ Squarefree (8*j+r)) :
    (sieve r 1580).testBit j = true := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hd⟩ := hns
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · obtain ⟨c, hc⟩ := hd
      omega
    · exact h
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd (show 0 < 8*j+r by omega) hd
  have hpmax : p < 3163 := by
    by_contra! h
    have hprod := Nat.mul_le_mul h h
    unfold limit at hj
    omega
  have hpidx : p = 2*((p-3)/2)+3 := by omega
  obtain ⟨t, ht⟩ := progression r p j hr (square_mod_eight p hpodd) hd
  have hm : (mark r p).testBit j = true := by
    rw [ht]
    exact mark_testBit r p t (by omega) (ht ▸ hj)
  apply sieve_testBit r 1580 ((p-3)/2) j (by omega)
  · simpa only [← hpidx] using candidate_of_prime p hp
  · simpa only [← hpidx] using hm

lemma shifted_testBit (bits shift j : Nat)
    (blocked : shift ≤ j → bits.testBit (j-shift) = true) :
    (shifted bits shift).testBit j = true := by
  unfold shifted
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : shift ≤ j
  · simp [h, blocked h]
  · simp [Nat.lt_of_not_ge h]

set_option maxRecDepth 16000 in
theorem checked : certificate = 0 := by
  rfl

end OMA.E11Step

-- Step H1 of reduction Erdos11.erdos_11.variants.two_pow_two.R1.H2.R1 (reductions/Erdos11.erdos_11.variants.two_pow_two.R1.H2.R1.lean)
-- Credit: @julianibarz

open OMA.E11Step in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1.H1 := by
  intro n hmod hn
  let j := n / 8
  have heq : n = 8*j+5 := by
    dsimp [j]
    omega
  have hj : j < limit := by unfold limit; omega
  by_contra h
  have blocked (k l : Nat) (he : n = k + 2^l) : ¬ Squarefree k :=
    fun hs => h ⟨k, l, hs, he⟩
  have hm3 : (sieve 3 1580).testBit j = true :=
    sieve_marks 3 j (by decide) (by decide) hj (blocked (8*j+3) 1 (by omega))
  have hm1 : (sieve 1 1580).testBit j = true :=
    sieve_marks 1 j (by decide) (by decide) hj (blocked (8*j+1) 2 (by omega))
  have hm5 (shift l : Nat) (hpow : 8*shift = 2^l) :
      (shifted (sieve 5 1580) shift).testBit j = true := by
    apply shifted_testBit
    intro hs
    exact sieve_marks 5 (j-shift) (by decide) (by decide) (by omega)
      (blocked (8*(j-shift)+5) l (by omega))
  have hcert : certificate.testBit j = true := by
    simp only [certificate, intersection, Nat.testBit_and, hm3, hm1, hm5 1 3 (by decide),
      hm5 2 4 (by decide), hm5 4 5 (by decide), hm5 8 6 (by decide),
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, hj, decide_true, Bool.and_self]
  rw [checked] at hcert
  simp at hcert
