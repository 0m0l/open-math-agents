import OMAReductions.R_mo_268590_R2
import Mathlib.Data.Nat.Digits.Div

/-!
Reduction of the changing-length branch for four consecutive palindrome bases.
The proof settles a nine-digit start when the length drops by the third base.
The two remaining hypotheses distinguish a drop during the first two base changes
from a drop on the last base change.
Credit: @xmx-114514
-/

namespace OMA.R_mo_268590_R2_H2_R1

open OMA.S_mo_268590

/-- An even-length palindrome in base b is divisible by b + 1.
This is the alternating-sum argument used in the upstream reductions. -/
private theorem evenLengthDvdNextBase {b N : ℕ} (h : NontrivPalindrome b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let digits := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hpal : digits.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even digits.length := by simpa [digits] using he
  have hdvd : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdvd, Nat.ofDigits_neg_one]
  refine ⟨0, (show digits.alternatingSum = 0 from ?_)⟩
  have hreverse := digits.alternatingSum_reverse
  rw [hpal.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hreverse
  exact eq_zero_of_neg_eq hreverse.symm

private theorem oddLengthWithNext {b N : ℕ} (hb : 2 ≤ b) (h : NontrivPalindrome b N)
    (hnext : NontrivPalindrome (b + 1) N) : Odd (Nat.digits b N).length := by
  rcases Nat.even_or_odd (Nat.digits b N).length with he | ho
  · exfalso
    have hdvd := evenLengthDvdNextBase h he
    have hpos : N ≠ 0 := by
      intro hzero
      simpa [hzero] using hnext.1
    have hhead : (Nat.digits (b + 1) N).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdvd]
    have hlast := congrArg List.head? hnext.2
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hpos)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hpos
      ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact ho

private theorem startingBaseBound {b N : ℕ} (hb : 2 ≤ b)
    (hstart : (Nat.digits b N).length = 9)
    (hthird : (Nat.digits (b + 2) N).length ≤ 7) : b < 7 := by
  have hlo : b ^ 8 ≤ N :=
    (Nat.lt_digits_length_iff (by omega : 1 < b) N).1 (by omega)
  have hhi : N < (b + 2) ^ 7 :=
    (Nat.digits_length_le_iff (by omega : 1 < b + 2) N).1 hthird
  by_contra! hlarge
  have hscaled : (7 * (b + 2)) ^ 7 ≤ (9 * b) ^ 7 :=
    Nat.pow_le_pow_left (by omega) 7
  rw [mul_pow, mul_pow] at hscaled
  have hcoeff : (9 : ℕ) ^ 7 ≤ 7 ^ 7 * b :=
    (by decide : (9 : ℕ) ^ 7 ≤ 7 ^ 7 * 7).trans (Nat.mul_le_mul_left _ hlarge)
  have hbnd : 7 ^ 7 * (b + 2) ^ 7 ≤ 7 ^ 7 * b ^ 8 := by
    calc
      7 ^ 7 * (b + 2) ^ 7 ≤ 9 ^ 7 * b ^ 7 := hscaled
      _ ≤ (7 ^ 7 * b) * b ^ 7 := Nat.mul_le_mul_right _ hcoeff
      _ = 7 ^ 7 * b ^ 8 := by rw [mul_assoc, ← pow_succ']
  have hind : (b + 2) ^ 7 ≤ b ^ 8 :=
    Nat.le_of_mul_le_mul_left hbnd (by decide)
  exact (not_lt_of_ge (hind.trans hlo)) hhi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem checkedNineDigitPrefixes :
    ∀ b : Fin 7, 2 ≤ b.val → ∀ a c d e f : Fin b.val, a.val ≠ 0 →
      let N := Nat.ofDigits b.val [a.val, c.val, d.val, e.val, f.val, e.val, d.val, c.val, a.val]
      (Nat.digits (b.val + 2) N).length ≤ 7 →
      let ds₁ := Nat.digits (b.val + 1) N
      let ds₂ := Nat.digits (b.val + 2) N
      ¬ ((2 ≤ ds₁.length ∧ ds₁.reverse = ds₁) ∧
         (2 ≤ ds₂.length ∧ ds₂.reverse = ds₂)) := by
  decide +kernel

private theorem excludesNineDigitDropBeforeFourth {N b : ℕ} (hb : 2 ≤ b)
    (hstart : (Nat.digits b N).length = 9)
    (hthird : (Nat.digits (b + 2) N).length ≤ 7) :
    ¬ (∀ i < 3, NontrivPalindrome (b + i) N) := by
  intro allPal
  have hsmall := startingBaseBound hb hstart hthird
  have hpal : NontrivPalindrome b N := by simpa using allPal 0 (by decide)
  obtain ⟨a, as, ha, h8⟩ := List.length_eq_succ_iff.mp hstart
  obtain ⟨c, cs, hc, h7⟩ := List.length_eq_succ_iff.mp h8
  obtain ⟨d, ds, hd, h6⟩ := List.length_eq_succ_iff.mp h7
  obtain ⟨e, es, he, h5⟩ := List.length_eq_succ_iff.mp h6
  obtain ⟨f, fs, hf, h4⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨e', d', c', a', ht⟩ := List.length_eq_four.mp h4
  have hdigits : Nat.digits b N = [a, c, d, e, f, e', d', c', a'] := by
    rw [← ha, ← hc, ← hd, ← he, ← hf, ht]
  have symmetry := hpal.2
  rw [hdigits] at symmetry
  simp at symmetry
  have ha' : a' = a := symmetry.1
  have hc' : c' = c := symmetry.2.1
  have hd' : d' = d := symmetry.2.2.1
  have he' : e' = e := symmetry.2.2.2.1
  subst a'
  subst c'
  subst d'
  subst e'
  have hpos : N ≠ 0 := by
    intro hzero
    subst N
    simp at hstart
  have hnz : a ≠ 0 := by
    have hlast := Nat.getLast_digit_ne_zero b hpos
    simpa [hdigits] using hlast
  have bound (x : ℕ) (hx : x ∈ [a, c, d, e, f, e, d, c, a]) : x < b :=
    Nat.digits_lt_base (b := b) (m := N) (by omega) (by rw [hdigits]; exact hx)
  have reconstruction : Nat.ofDigits b [a, c, d, e, f, e, d, c, a] = N := by
    rw [← hdigits, Nat.ofDigits_digits]
  have h1 := allPal 1 (by decide)
  have h2 := allPal 2 (by decide)
  rw [← reconstruction] at h1 h2 hthird
  exact checkedNineDigitPrefixes ⟨b, hsmall⟩ hb
    ⟨a, bound a (by simp)⟩ ⟨c, bound c (by simp)⟩ ⟨d, bound d (by simp)⟩
    ⟨e, bound e (by simp)⟩ ⟨f, bound f (by simp)⟩ hnz hthird ⟨h1, h2⟩

/-- A drop on the last base change. -/
def H1 : Prop :=
  ∀ N b : ℕ, 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- A drop by the third base, with a starting length other than nine. -/
def H2 : Prop :=
  ∀ N b : ℕ, 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length < (Nat.digits b N).length →
    (Nat.digits b N).length ≠ 9 →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2.H2 := by
  intro finalDrop earlyDrop N b hb hdrop hbound hPal
  have hLengthLe : (Nat.digits (b + 2) N).length ≤ (Nat.digits b N).length := by
    apply (Nat.digits_length_le_iff (by omega : 1 < b + 2) N).2
    exact (Nat.lt_base_pow_length_digits (by omega : 1 < b)).trans_le
      (Nat.pow_le_pow_left (by omega : b ≤ b + 2) _)
  by_cases hEarly : (Nat.digits (b + 2) N).length < (Nat.digits b N).length
  · by_cases hNine : (Nat.digits b N).length = 9
    · have hThirdOdd : Odd (Nat.digits (b + 2) N).length :=
        oddLengthWithNext (by omega) (hPal 2 (by decide))
          (by simpa [add_assoc] using hPal 3 (by decide))
      have hThirdLt : (Nat.digits (b + 2) N).length < 9 := hNine ▸ hEarly
      have hThirdMod := Nat.odd_iff.mp hThirdOdd
      have hThirdLe : (Nat.digits (b + 2) N).length ≤ 7 := by omega
      exact excludesNineDigitDropBeforeFourth hb hNine hThirdLe
        (fun i hi => hPal i (by omega))
    · exact earlyDrop N b hb hdrop hbound hEarly hNine hPal
  · exact finalDrop N b hb hdrop hbound (by omega) hPal

end OMA.R_mo_268590_R2_H2_R1
