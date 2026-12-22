import OMAReductions.R_oeis_a261878_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @William7743
/-
A cofactor sieve for the positive integer shifts in Sun's OEIS A261878(i).
This follows the disjoint block reduction of @zepedroc. For p > b/2 the
first block contains at most one multiple of p, namely p itself. Retain
all multiples in the second block, including multiples of p squared.
Clearing denominators away from p gives a congruence without inverting
any cofactor modulo p.

Theorem prime_sieve proves H1. The remaining H2 is an open sufficient
condition involving the earlier sum alone and integer products in the
later interval. In particular it does not require comparing two rational
harmonic sums. The interval bounds are necessary, not asserted exact.
-/

namespace OMA.R_oeis_a261878_R1_H1_R1_H1_R1_H2_R1
open Finset
open OMA.S_oeis_a261878 (H)

/-- All prime tests forced by a nonnegative integral shift. -/
def H1 : Prop :=
  ∀ a b c d m : ℕ, 0 < a → 2*a ≤ b + 1 → b < c →
    H a b = H c d + m → ∀ p : ℕ, p.Prime → b < 2*p →
    let T := (Icc c d).filter (fun i => p ∣ i)
    let P := ∏ i ∈ T, i / p
    let S := ∑ i ∈ T, ∏ j ∈ T.erase i, j / p
    (if p ≤ b then P else 0) ≡ S [MOD p]

/-- Find a rejecting prime in a finite search region determined by a and b. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → 2*a ≤ b + 1 → 7 < b → b < c → c ≤ d →
    1 < H a b → d < 2*c - 2 → (∀ e : ℕ, b < 2^e → d + 1 - c < 2^e) →
    (b < 2*(d-c) ∨ b^2 < 4*d) →
    (∀ i ∈ Icc c d, ∀ p : ℕ, p.Prime → p ∣ i → p ≤ max b (d-c)) →
    let r := Int.fract (H a b)
    let L := d + 1 - c
    0 < r → (c : ℚ)*r ≤ L → (L : ℚ) ≤ d*r →
    ∃ p : ℕ, p.Prime ∧ b < 2*p ∧ p ≤ max b (d-c) ∧
      let T := (Icc c d).filter (fun i => p ∣ i)
      let P := ∏ i ∈ T, i / p
      let S := ∑ i ∈ T, ∏ j ∈ T.erase i, j / p
      ¬ (if p ≤ b then P else 0) ≡ S [MOD p]

lemma regular_sum (p : ℕ) (hp : p.Prime) (U : Finset ℕ)
    (hu : ∀ i ∈ U, ¬p ∣ i) :
    ∃ n t : ℕ, ¬p ∣ n ∧ (n : ℚ) * (∑ i ∈ U, (1 : ℚ) / i) = t := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1, 0, hp.not_dvd_one, by simp⟩
  | @insert i U hi ih =>
    have h := hu i (mem_insert_self _ _)
    have hnz : (i : ℚ) ≠ 0 := by
      exact_mod_cast (show i ≠ 0 by rintro rfl; exact h (dvd_zero p))
    obtain ⟨n, t, hn, he⟩ := ih fun j hj => hu j (mem_insert_of_mem hj)
    refine ⟨i*n, n+i*t, fun hd => (hp.dvd_mul.mp hd).elim h hn, ?_⟩
    rw [sum_insert hi]
    push_cast
    rw [← he]
    field_simp

lemma left_clear (a b p : ℕ) (ha : 0 < a) (hs : 2*a ≤ b+1)
    (hp : p.Prime) (hb : b < 2*p) :
    ∃ n t : ℕ, ¬p ∣ n ∧
      (n : ℚ)*p*H a b = n*(if p ≤ b then (1 : ℚ) else 0) + p*t := by
  have h : ∀ i ∈ (Icc a b).erase p, ¬p ∣ i := by
    intro i hi hd
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    obtain ⟨hl, hr⟩ := mem_Icc.mp hi
    exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
  obtain ⟨n,t,hn,he⟩ := regular_sum p hp _ h
  refine ⟨n,t,hn,?_⟩
  unfold H
  by_cases hpb : p ≤ b
  · have hm : p ∈ Icc a b := mem_Icc.mpr ⟨by omega,hpb⟩
    rw [if_pos hpb, ← add_sum_erase _ _ hm, ← he]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · rw [erase_eq_of_notMem (show p ∉ Icc a b from fun h => hpb (mem_Icc.mp h).2)] at he
    rw [if_neg hpb, ← he]
    ring

lemma cofactor_sum (T : Finset ℕ) (p : ℕ)
    (ht : ∀ i ∈ T, 0 < i ∧ p ∣ i) :
    ((∏ i ∈ T, i / p : ℕ) : ℚ) * p * (∑ i ∈ T, (1 : ℚ) / i) =
      ((∑ i ∈ T, ∏ j ∈ T.erase i, j / p : ℕ) : ℚ) := by
  rw [mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi0,hd⟩ := ht i hi
  rw [← prod_erase_mul T (fun j => j / p) hi, ← Nat.cast_mul, Nat.mul_assoc,
    Nat.div_mul_cancel hd, Nat.cast_mul]
  have hn : (i : ℚ) ≠ 0 := by exact_mod_cast hi0.ne'
  field_simp

lemma right_clear (c d p : ℕ) (hc : 0 < c) (hp : p.Prime) :
    let T := (Icc c d).filter (fun i => p ∣ i)
    let P := ∏ i ∈ T, i / p
    let S := ∑ i ∈ T, ∏ j ∈ T.erase i, j / p
    ∃ n t : ℕ, ¬p ∣ n ∧
      (n : ℚ)*P*p*H c d = (n : ℚ)*S + p*t := by
  intro T P S
  let U := (Icc c d).filter (fun i => ¬p ∣ i)
  obtain ⟨n, t, hn, he⟩ := regular_sum p hp U fun _ hi => (mem_filter.mp hi).2
  have hf : (P : ℚ)*p*(∑ i ∈ T, (1 : ℚ)/i) = S := by
    refine cofactor_sum T p fun i hi => ?_
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    exact ⟨hc.trans_le (mem_Icc.mp hi).1, hd⟩
  have hsplit : H c d = (∑ i ∈ T, (1 : ℚ)/i) + (∑ i ∈ U, (1 : ℚ)/i) :=
    (sum_filter_add_sum_filter_not (Icc c d) (fun i => p ∣ i) (fun i => (1 : ℚ)/i)).symm
  refine ⟨n,P*t,hn,?_⟩
  rw [hsplit, Nat.cast_mul, ← he, ← hf]
  ring

lemma cancel_denominators (p u v s t P S m z : ℕ) (hp : p.Prime)
    (hu : ¬p ∣ u) (hv : ¬p ∣ v) (x y : ℚ) (he : x = y + m)
    (hl : (u : ℚ)*p*x = (u : ℚ)*z + p*s)
    (hr : (v : ℚ)*P*p*y = (v : ℚ)*S + p*t) :
    P*z ≡ S [MOD p] := by
  have hh : u*v*(P*z) + p*(v*P*s) = u*v*S + p*(u*t+u*v*P*m) := by
    have hq : (u : ℚ)*v*(P*(z : ℚ)) + p*(v*(P : ℚ)*s) =
        (u : ℚ)*v*S + p*(u*(t : ℚ)+u*(v : ℚ)*P*m) := by
      linear_combination (u : ℚ)*v*P*p*he - (v : ℚ)*P*hl + (u : ℚ)*hr
    exact_mod_cast hq
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr
    (show ¬p ∣ u*v from fun h => (hp.dvd_mul.mp h).elim hu hv))
  change u*v*(P*z) % p = u*v*S % p
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun j => j % p) hh

theorem prime_sieve : H1 := by
  intro a b c d m ha hs hbc he p hp hb T P S
  obtain ⟨u,s,hu,hl⟩ := left_clear a b p ha hs hp hb
  obtain ⟨v,t,hv,hr⟩ := right_clear c d p (by omega) hp
  have h := cancel_denominators p u v s t P S m (if p ≤ b then 1 else 0)
    hp hu hv _ _ he (by simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hl) hr
  split_ifs at h ⊢ <;> simpa using h

lemma only_hit (c d p i : ℕ) (hw : d-c < p) (hi : i ∈ Icc c d) (hd : p ∣ i) :
    (Icc c d).filter (fun j => p ∣ j) = {i} := by
  ext j
  rw [mem_filter, mem_singleton]
  refine ⟨?_, fun h => h.symm ▸ ⟨hi,hd⟩⟩
  rintro ⟨hj,hj'⟩
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  obtain ⟨_,_⟩ := mem_Icc.mp hi
  rcases lt_trichotomy j i with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd hj')
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hj' hd)
    omega

/-- Every later denominator has all prime factors at most max(b,d-c). -/
theorem smooth_later (a b c d m : ℕ) (ha : 0 < a) (hs : 2*a ≤ b+1)
    (hbc : b < c) (he : H a b = H c d + m)
    (i : ℕ) (hi : i ∈ Icc c d) (p : ℕ) (hp : p.Prime) (hd : p ∣ i) :
    p ≤ max b (d-c) := by
  by_contra! hn
  have hw : d-c < p := by omega
  have hpb : ¬p ≤ b := by omega
  have h := prime_sieve a b c d m ha hs hbc he p hp (by omega)
  have hz : 0 ≡ 1 [MOD p] := by
    simpa only [only_hit c d p i hw hi hd, if_neg hpb, sum_singleton,
      erase_singleton, prod_empty] using h
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hz.symm)

/-- An isolated hit for a prime in the top half is p modulo p². -/
theorem isolated_hit (a b c d m : ℕ) (ha : 0 < a) (hs : 2*a ≤ b+1)
    (hbc : b < c) (he : H a b = H c d + m)
    (p : ℕ) (hp : p.Prime) (hpb : p ≤ b) (hb : b < 2*p) (hw : d-c < p) :
    ∃ i ∈ Icc c d, p ∣ i ∧ i / p ≡ 1 [MOD p] ∧ p*(p+1) ≤ i := by
  have h := prime_sieve a b c d m ha hs hbc he p hp hb
  have ht : ((Icc c d).filter (fun j => p ∣ j)).Nonempty := by
    by_contra hn
    have hz : 1 ≡ 0 [MOD p] := by
      simpa only [not_nonempty_iff_eq_empty.mp hn, if_pos hpb,
        prod_empty, sum_empty] using h
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hz)
  obtain ⟨i,hi⟩ := ht
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have hm : i / p ≡ 1 [MOD p] := by
    simpa only [only_hit c d p i hw hi hd, if_pos hpb, prod_singleton,
      sum_singleton, erase_singleton, prod_empty] using h
  refine ⟨i,hi,hd,hm,?_⟩
  have hgt : 1 < i / p := by
    by_contra! hu
    have hlo := (mem_Icc.mp hi).1
    have hle := Nat.mul_le_mul_left p hu
    rw [Nat.mul_div_cancel' hd, mul_one] at hle
    omega
  have hdiv := (Nat.modEq_iff_dvd' hgt.le).mp hm.symm
  have hlow := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdiv
  exact (Nat.mul_le_mul_left p (show p + 1 ≤ i / p by omega)).trans_eq
    (Nat.mul_div_cancel' hd)

/-- Short later blocks must start far away, independently of the shift size. -/
theorem short_or_far (a b c d m : ℕ) (ha : 0 < a) (hs : 2*a ≤ b+1)
    (hb : 7 < b) (hbc : b < c) (he : H a b = H c d + m) :
    b < 2*(d-c) ∨ b^2 < 4*d := by
  obtain ⟨p, hp, hlow, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 2) (by omega)
  by_cases h : d-c < p
  · right
    obtain ⟨i,hi,_,_,hle⟩ := isolated_hit a b c d m ha hs hbc he p hp
      (by omega) (by omega) h
    have hi' := (mem_Icc.mp hi).2
    have hsq := Nat.pow_lt_pow_left (show b < 2*p by omega) (by decide : 2 ≠ 0)
    nlinarith
  · left
    omega

lemma block_bounds (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    0 < H a b ∧ (a : ℚ)*H a b ≤ (↑(b+1-a : ℕ) : ℚ) ∧
      (↑(b+1-a : ℕ) : ℚ) ≤ (b : ℚ)*H a b := by
  have count : (∑ _i ∈ Icc a b, (1 : ℚ)) = (↑(b+1-a : ℕ) : ℚ) := by
    simp [Nat.card_Icc]
  unfold H
  refine ⟨sum_pos ?_ (nonempty_Icc.mpr hab), ?_, ?_⟩
  · intro i hi
    have : 0 < i := ha.trans_le (mem_Icc.mp hi).1
    positivity
  · rw [← count, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h : 0 < (i : ℚ) := by exact_mod_cast ha.trans_le (mem_Icc.mp hi).1
    rw [← mul_div_assoc, mul_one, div_le_iff₀ h, one_mul]
    exact_mod_cast (mem_Icc.mp hi).1
  · rw [← count, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h : 0 < (i : ℚ) := by exact_mod_cast ha.trans_le (mem_Icc.mp hi).1
    rw [← mul_div_assoc, mul_one, le_div_iff₀ h, one_mul]
    exact_mod_cast (mem_Icc.mp hi).2

lemma earlier_long (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hs : 1 < H a b) :
    2*a ≤ b+1 := by
  have hpos : 0 < (a : ℚ) := by exact_mod_cast ha
  have h : (a : ℚ) < (↑(b+1-a : ℕ) : ℚ) := by
    have hmul := mul_lt_mul_of_pos_left hs hpos
    rw [mul_one] at hmul
    exact hmul.trans_le (block_bounds a b ha hab).2.1
  have : a < b+1-a := by exact_mod_cast h
  omega

lemma fractional_localization (a b c d m : ℕ) (hc : 0 < c) (hcd : c ≤ d)
    (hend : d < 2*c - 2) (he : H a b = H c d + m) :
    let r := Int.fract (H a b)
    let L := d + 1 - c
    0 < r ∧ (c : ℚ)*r ≤ L ∧ (L : ℚ) ≤ d*r := by
  obtain ⟨hpos,hl,hr⟩ := block_bounds c d hc hcd
  have hu : H c d < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (c : ℚ) by positivity)
    rw [mul_one]
    exact hl.trans_lt (by exact_mod_cast (show d+1-c < c by omega))
  rw [he, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hpos.le,hu⟩]
  exact ⟨hpos,hl,hr⟩

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H1_R1_H1_R1.H2 := by
  intro test reject a b c d m ha hab hb hbc hcd hm hend hlength he
  have hs : 1 < H a b := by
    have h := (block_bounds c d (by omega) hcd).1
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hl := earlier_long a b (by omega) hab hs
  obtain ⟨hp,hu,hv⟩ := fractional_localization a b c d m (by omega) hcd hend he
  obtain ⟨p, hprime, hbig, _, hfail⟩ :=
    reject a b c d ha hl hb hbc hcd hs hend hlength
      (short_or_far a b c d m (by omega) hl hb hbc he)
      (smooth_later a b c d m (by omega) hl hbc he) hp hu hv
  exact hfail (test a b c d m (by omega) hl hbc he p hprime hbig)

end OMA.R_oeis_a261878_R1_H1_R1_H1_R1_H2_R1

