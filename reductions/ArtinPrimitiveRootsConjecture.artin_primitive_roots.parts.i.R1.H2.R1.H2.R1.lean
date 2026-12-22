import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1
import Mathlib

/-!
For a prime divisor q of p-1 write m = (p-1)/q. Small q are summed by a
telescoping bound. Small m force p to divide a nonzero integer a^m-1, so
their entire contribution is bounded independently of any sieve estimate.
Only the region where both indices are large needs a joint estimate.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1

open Finset
open scoped Classical

-- The integer parts of P/j telescope without any accumulated rounding loss.
lemma tail (f : ℕ → ℕ) (P y : ℕ) (hy : 0 < y)
    (hf : ∀ i, (y+i) * (y+i+1) * f i ≤ P) (n : ℕ) :
    (∑ i ∈ range n, f i) + P / (y+n) ≤ P / y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : f n + P / (y+n+1) ≤ P / (y+n) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      apply Nat.le_of_mul_le_mul_left _ (show 0 < y+n+1 by omega)
      calc
        _ = (y+n) * (y+n+1) * f n + (y+n) * ((y+n+1) * (P / (y+n+1))) := by ring
        _ ≤ P + (y+n) * P := Nat.add_le_add (hf n) (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
        _ = _ := by ring
    rw [sum_range_succ, ← Nat.add_assoc y n 1, Nat.add_assoc]
    exact le_trans (Nat.add_le_add_left step _) ih

lemma factors (a : ℤ) (ha : 2 ≤ a.natAbs) (m : ℕ) (hm : 0 < m) :
    (a ^ m - 1).natAbs.primeFactors.card ≤ (a.natAbs + 1) * m := by
  let N := (a ^ m - 1).natAbs
  have hN : 0 < N := by
    have h : 1 < a.natAbs ^ m := one_lt_pow₀ ha hm.ne'
    have hne : a ^ m ≠ (1 : ℤ) := by
      intro he
      rw [← Int.natAbs_pow, he] at h
      exact (lt_irrefl 1) h
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
    _ ≤ a.natAbs ^ m + 1 := by simpa [N, Int.natAbs_pow] using Int.natAbs_sub_le (a ^ m) 1
    _ ≤ 2 ^ (a.natAbs * m) + 2 ^ (a.natAbs * m) := by
      rw [pow_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (show 1 ≤ (2 ^ a.natAbs) ^ m from Nat.succ_le_of_lt (by positivity))
    _ = 2 ^ (a.natAbs * m + 1) := by rw [pow_succ, mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, one_mul]; omega)

lemma short (a : ℤ) (ha : 2 ≤ a.natAbs) (t : ℕ) :
    ((range t).biUnion fun i => (a ^ (i+1) - 1).natAbs.primeFactors).card ≤
      (a.natAbs + 1) * (t * t) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range t, (a.natAbs + 1) * t := by
      apply sum_le_sum
      intro i hi
      exact (factors a ha (i+1) (by omega)).trans (Nat.mul_le_mul_left _ (mem_range.mp hi))
    _ = _ := by simp; ring

/-- Uniform single-modulus upper bound up to the logarithmic cutoff. -/
def H1 : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → 2 ≤ a.natAbs → ∃ C B : ℕ, 0 < C ∧
    ∀ b : ℕ, B ≤ b → ∀ q : ℕ, q.Prime → q ≤ Nat.log 2 b →
      (q - 1) * q * ((range b).filter (fun p => (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ C * ((range b).filter Nat.Prime).card

/-- Middle range only. Both the prime divisor and the complementary
    exponent must exceed growing thresholds. -/
def H2 : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → 2 ≤ a.natAbs → ∀ r : ℕ, 1 ≤ r → ∃ B : ℕ,
    ∀ b : ℕ, B ≤ b →
      r * ((range b).filter (fun p => ∃ q : ℕ, q.Prime ∧ Nat.log 2 b < q ∧
        Nat.sqrt (((range b).filter Nat.Prime).card / r) < (p - 1) / q ∧ (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ ((range b).filter Nat.Prime).card

theorem main : H1 → H2 →
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1.H2 := by
  intro h₁ h₂ a hns ha k hk
  obtain ⟨C, B, hC, hsmall⟩ := h₁ a hns ha
  let r := 3*k*(a.natAbs+1)
  have hr : 3*k ≤ r := Nat.le_mul_of_pos_right _ (by omega)
  have hr' : 0 < r := by omega
  obtain ⟨D, hmid⟩ := h₂ a hns ha r hr'
  let y := 3*k*C
  have hy : 0 < y := by unfold y; positivity
  refine ⟨y, max B D, ?_⟩
  intro b hb
  let L := Nat.log 2 b
  let t := Nat.sqrt (((range b).filter Nat.Prime).card / r)
  let S := fun i : ℕ => if (y+i+1).Prime ∧ y+i+1 ≤ L then
      (range b).filter (fun p => (p.Prime ∧ (y+i+1) ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/(y+i+1)) = 1)) else ∅
  let U := (range L).biUnion S
  let V := (range b).filter (fun p => ∃ q : ℕ, q.Prime ∧ L < q ∧ t < (p-1)/q ∧ (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))
  let W := (range t).biUnion fun i => (a ^ (i+1) - 1).natAbs.primeFactors
  have hu : 3*k*U.card ≤ ((range b).filter Nat.Prime).card := by
    have hs : ∀ i, (y+i) * (y+i+1) * (S i).card ≤ C * ((range b).filter Nat.Prime).card := by
      intro i
      unfold S
      split
      · next h => simpa using hsmall b (by omega) _ h.1 h.2
      · simp
    have hsum := tail (fun i => (S i).card) (C * ((range b).filter Nat.Prime).card) y hy hs L
    have hle : U.card ≤ C * ((range b).filter Nat.Prime).card / y :=
      card_biUnion_le.trans ((Nat.le_add_right _ _).trans hsum)
    have hmul := (Nat.le_div_iff_mul_le hy).mp hle
    apply Nat.le_of_mul_le_mul_left _ hC
    calc
      _ = U.card * y := by unfold y; ring
      _ ≤ _ := hmul
  have hv : 3*k*V.card ≤ ((range b).filter Nat.Prime).card :=
    (Nat.mul_le_mul_right V.card hr).trans (hmid b (by omega))
  have hw : 3*k*W.card ≤ ((range b).filter Nat.Prime).card := by
    calc
      _ ≤ 3*k*((a.natAbs+1)*(t*t)) := Nat.mul_le_mul_left _ (short a ha t)
      _ = r * (t*t) := by unfold r; ring
      _ ≤ r * (((range b).filter Nat.Prime).card / r) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ ≤ _ := Nat.mul_div_le ..
  have cover : ∀ p ∈ range b, p.Prime → ∀ q : ℕ, q.Prime → y < q → q ∣ p-1 →
      (a : ZMod p) ^ ((p-1)/q) = 1 → p ∈ U ∪ V ∪ W := by
    intro p hp hprime q hq hyq hd he
    by_cases hqL : q ≤ L
    · refine mem_union.mpr (.inl (mem_union.mpr (.inl ?_)))
      refine mem_biUnion.mpr ⟨q-y-1, mem_range.mpr (by omega), ?_⟩
      have heq : y + (q-y-1) + 1 = q := by omega
      unfold S
      rw [heq, if_pos ⟨hq, hqL⟩]
      exact mem_filter.mpr ⟨hp, hprime, hd, he⟩
    by_cases ht : t < (p-1)/q
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_filter.mpr ⟨hp, q, hq, by omega, ht, hprime, hd, he⟩))))
    have hm : 0 < (p-1)/q :=
      Nat.div_pos (Nat.le_of_dvd (by have := hprime.two_le; omega) hd) hq.pos
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨(p-1)/q-1, mem_range.mpr (by omega), ?_⟩))
    rw [Nat.sub_add_cancel hm]
    apply Nat.mem_primeFactors.mpr
    refine ⟨hprime, ?_, ?_⟩
    · have hdv : (p : ℤ) ∣ a ^ ((p-1)/q) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp [he]
      simpa using Int.natAbs_dvd_natAbs.mpr hdv
    · have h : 1 < a.natAbs ^ ((p-1)/q) := one_lt_pow₀ ha hm.ne'
      intro hz
      have heq := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
      rw [← Int.natAbs_pow, heq] at h
      exact (lt_irrefl 1) h
  apply le_trans (b := k * (U ∪ V ∪ W).card)
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨hp', hprime, _, q, hq, hyq, hd, he⟩ := hp
    exact cover p hp' hprime q hq hyq hd he
  · change _ ≤ ((range b).filter Nat.Prime).card
    have htotal := (card_union_le (U ∪ V) W).trans (Nat.add_le_add_right (card_union_le U V) _)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
    calc
      _ ≤ 3 * (k * (U.card + V.card + W.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htotal)
      _ = 3*k*U.card + 3*k*V.card + 3*k*W.card := by ring
      _ ≤ _ := by omega

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1
