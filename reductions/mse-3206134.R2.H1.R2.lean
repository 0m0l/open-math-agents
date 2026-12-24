import OMAReductions.R_mse_3206134_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3206134_R2_H1_R2

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 0 < a → 0 < d → a ≤ 100 →
    ((n - 1) * d - 1) ^ 2 < 4 * a → ¬ IsPalindrome ((∏ i ∈ range n, (a + i * d)))

def H2 : Prop :=
  ∀ n a d e : ℕ, 6 ≤ n → 0 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    2 * a + (n - 1) * d = 2 * 10 ^ e →
    ¬ IsPalindrome ((∏ i ∈ range n, (a + i * d)))

def H3 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 100 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 0 < k →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    let p := (∏ i ∈ range n, (a + i * d))
    let q := Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 ≠ 0 → p % 11 = 0 →
    let c := 2 * a + (n - 1) * d
    ((c - 1) ^ n < 2 ^ n * ((q + 1) * 10 ^ k) ∧ 2 ^ n * (q * 10 ^ k) < c ^ n) →
    p / 10 ^ k ≠ q

def H4 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 100 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    let p := (∏ i ∈ range n, (a + i * d))
    let q := Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse
    10 ^ (2 * k) ≤ p → p < 10 ^ (2 * k + 1) →
    p % 10 ≠ 0 →
    let c := 2 * a + (n - 1) * d
    ((c - 1) ^ n < 2 ^ n * ((q + 1) * 10 ^ (k + 1)) ∧
      2 ^ n * (q * 10 ^ (k + 1)) < c ^ n) →
    p / 10 ^ (k + 1) ≠ q

theorem nonzeroSuffix {p : ℕ} (pos : 0 < p) (pal : IsPalindrome p) :
    p % 10 ≠ 0 := by
  intro zero
  have digits : Nat.digits 10 p = 0 :: Nat.digits 10 (p / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide) pos.ne', zero]
  have last : (Nat.digits 10 p).getLast? = some 0 := by
    rw [← pal, digits]
    simp
  have ne : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr pos.ne'
  rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
  exact Nat.getLast_digit_ne_zero 10 pos.ne' last

theorem palindromePrefix {p k : ℕ} (pal : IsPalindrome p)
    (within : k ≤ (Nat.digits 10 p).length) :
    p / 10 ^ ((Nat.digits 10 p).length - k) = Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse := by
  let digits := Nat.digits 10 p
  have size : (digits.take k).length = k := by
    exact List.length_take.trans (Nat.min_eq_left within)
  have bounded : ∀ x ∈ digits.take k, x < 10 := fun _ hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
  have suffix :
      Nat.digitsAppend 10 k (Nat.ofDigits 10 (digits.take k)) = digits.take k :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide) k).1 ⟨size, bounded⟩
  rw [Nat.self_mod_pow_eq_ofDigits_take k p (by decide), suffix,
    Nat.self_div_pow_eq_ofDigits_drop _ p (by decide), List.reverse_take, pal]

private theorem prefixFits {n a d p q place : ℕ}
    (lower : (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * p)
    (upper : 2 ^ n * p < (2 * a + (n - 1) * d) ^ n)
    (positive : 0 < place) (mirrored : p / place = q) :
    (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * ((q + 1) * place) ∧
      2 ^ n * (q * place) < (2 * a + (n - 1) * d) ^ n := by
  have le : q * place ≤ p := by rw [← mirrored]; exact Nat.div_mul_le_self _ _
  have lt : p < (q + 1) * place := by
    apply (Nat.div_lt_iff_lt_mul positive).mp
    omega
  exact ⟨lower.trans (Nat.mul_lt_mul_of_pos_left lt (by positivity)),
    (Nat.mul_le_mul_left (2 ^ n) le).trans_lt upper⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R2.H1 := by
  intro small powerCase evenCase oddCase n value long valuePos pal
  dsimp only
  intro a aDiv spanPos _ spanDiv narrow eq
  let c := sInf {r : ℕ | 2 ^ n * value < r ^ n}
  let d := (c - 2 * a) / (n - 1)
  change 2 * a < c at spanPos
  change n - 1 ∣ c - 2 * a at spanDiv
  change (c - 2 * a - 1) ^ 2 < 4 * a at narrow
  have rebuild : (n - 1) * d = c - 2 * a := Nat.mul_div_cancel' spanDiv
  have dPos : 0 < d := by
    by_contra! h
    have zero : d = 0 := Nat.eq_zero_of_le_zero h
    rw [zero, Nat.mul_zero] at rebuild
    omega
  have aPos : 0 < a := Nat.pos_of_mem_divisors aDiv
  rw [← rebuild] at narrow
  change (∏ i ∈ range n, (a + i * d)) = value at eq
  rw [← eq] at pal valuePos
  by_cases aSmall : a ≤ 100
  · exact small n a d long aPos dPos aSmall narrow pal
  by_cases special : ∃ e : ℕ, 2 * a + (n - 1) * d = 2 * 10 ^ e
  · obtain ⟨e, he⟩ := special
    exact powerCase n a d e long aPos dPos narrow he pal
  push Not at special
  have aLarge : 100 < a := by omega
  let p := (∏ i ∈ range n, (a + i * d))
  have units := nonzeroSuffix valuePos pal
  obtain ⟨lower, upper⟩ :=
    OMA.R_mse_3206134_R2.center_bracket n a d (by omega) aPos dPos narrow
  let l := (Nat.digits 10 p).length
  let k := l / 2
  have kLe : k ≤ l := Nat.div_le_self _ _
  have mirrored := palindromePrefix pal kLe
  change p / 10 ^ (l - k) = Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse at mirrored
  have bounds (h : 0 < l) : 10 ^ (l - 1) ≤ p ∧ p < 10 ^ l := by
    refine ⟨?_, Nat.lt_base_pow_length_digits (by decide)⟩
    exact (Nat.lt_digits_length_iff (by decide) p).mp (show l - 1 < l by omega)
  have lPos : 0 < l :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr valuePos.ne')
  obtain ⟨lo, hi⟩ := bounds lPos
  by_cases parity : l % 2 = 0
  · have digitCount : l = 2 * k := by dsimp only [k]; omega
    have kPos : 0 < k := by omega
    have power : l - k = k := by omega
    rw [power] at mirrored
    have divEleven : p % 11 = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) ⟨k, by omega⟩)
    rw [digitCount] at lo hi
    exact evenCase n a d k long aLarge dPos narrow kPos special lo hi units divEleven
      (prefixFits lower upper (by positivity) mirrored) mirrored
  · have digitCount : l = 2 * k + 1 := by dsimp only [k]; omega
    have power : l - k = k + 1 := by omega
    rw [power] at mirrored
    rw [show l - 1 = 2 * k by omega] at lo
    rw [digitCount] at hi
    exact oddCase n a d k long aLarge dPos narrow special lo hi units
      (prefixFits lower upper (by positivity) mirrored) mirrored

end OMA.R_mse_3206134_R2_H1_R2
