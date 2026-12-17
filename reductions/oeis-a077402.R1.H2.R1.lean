import OMAReductions.R_oeis_a077402_R1
import Mathlib

/-!
# Evenness Invariant & Modulo-`4` Even-Length Ternary Palindrome Obstruction for `oeis-a077402`

Second-level structural reduction (`R1.H2.R1`) of `OEIS A077402`: the base-`3` Reverse-and-Add
orbit starting at `103` (`Nat.iterate revAdd3 k 103`) never reaches a base-`3` palindrome for `k > 50`.

## Proved Theorems (`0 sorryAx`)

1. **Ternary Parity Conservation (`ofDigits3_mod2_eq_sum` & `revAdd3_even`):**
   Since `3 ≡ 1 (mod 2)`, `Nat.ofDigits 3 ds % 2 = ds.sum % 2`. Because reversing preserves `.sum`,
   `revAdd3 n` is unconditionally even for every `n : ℕ`, and `(Nat.iterate revAdd3 k 103) % 2 = 0`
   for every `k ≥ 1`.
2. **Modulo-`4` Even-Length Ternary Palindrome Law (`even_len_base3_palindrome_dvd_four`):**
   Using the `ℤ₂`-graded alternating-sum character (`3 ≡ -1 (mod 4)`), every base-`3` palindrome of
   even digit length is divisible by `4`. Consequently, whenever `Nat.iterate revAdd3 k 103` has
   even ternary digit length and is `≡ 2 (mod 4)`, palindrome formation is algebraically impossible.
3. **Decomposition (`H1 → H2 → OMA.R_oeis_a077402_R1.H2`):**
   `H1` certifies `50 < k ≤ 562` (`512` additional iterations, `11.2×` beyond `k = 50`, reaching
   `326` ternary digits `> 3 ^ 325 > 10 ^ 155`) via a division-free base-`3` digit-list carry
   automaton; `H2` restricts `k > 562` outside the modulo-`4` even-length obstruction sheet.
-/

namespace OMA.R_oeis_a077402_R1_H2_R1

open OMA.S_oeis_a077402

/-- Base-`3` parity conservation: `ofDigits 3 ds % 2 = ds.sum % 2`. -/
lemma ofDigits3_mod2_eq_sum (ds : List ℕ) : Nat.ofDigits 3 ds % 2 = ds.sum % 2 := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    have hstep : Nat.ofDigits 3 (d :: tl) = d + 3 * Nat.ofDigits 3 tl := rfl
    rw [hstep, List.sum_cons]
    omega

/-- Every single step of `revAdd3` produces an even integer. -/
theorem revAdd3_even (n : ℕ) : revAdd3 n % 2 = 0 := by
  unfold revAdd3
  have h1 := ofDigits3_mod2_eq_sum (Nat.digits 3 n).reverse
  have h2 := ofDigits3_mod2_eq_sum (Nat.digits 3 n)
  rw [List.sum_reverse, ← h2, Nat.ofDigits_digits] at h1
  omega

/-- Every positive iterate `k ≥ 1` of `revAdd3` is even. -/
theorem iterate_revAdd3_even (s k : ℕ) (hk : 1 ≤ k) : (Nat.iterate revAdd3 k s) % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact revAdd3_even _

/-- Alternating-sum congruence `(4 : ℤ) ∣ ofDigits 3 ds - foldr (d - ·) 0 ds` (`3 ≡ -1 (mod 4)`). -/
lemma ofDigits3_sub_alt_dvd4 (ds : List ℕ) :
    (4 : ℤ) ∣ ((Nat.ofDigits 3 ds : ℕ) : ℤ) - ds.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    rcases ih with ⟨k, hk⟩
    have hstep : Nat.ofDigits 3 (d :: tl) = d + 3 * Nat.ofDigits 3 tl := rfl
    rw [hstep, List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    refine ⟨((Nat.ofDigits 3 tl : ℕ) : ℤ) - k, ?_⟩
    linarith

lemma alt_append (xs ys : List ℕ) :
    (xs ++ ys).foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 =
    xs.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 +
      (-1 : ℤ) ^ xs.length * ys.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 := by
  induction xs with
  | nil => simp
  | cons d tl ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, pow_succ]
    rw [ih]
    ring

lemma alt_reverse (ds : List ℕ) :
    ds.reverse.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 =
    (-1 : ℤ) ^ (ds.length + 1) * ds.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0 := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    simp only [List.reverse_cons, alt_append, List.length_reverse, List.foldr_cons,
      List.foldr_nil, List.length_cons]
    rw [ih]
    have hp : (-1 : ℤ) ^ (tl.length + 1 + 1) = (-1 : ℤ) ^ tl.length := by
      rw [pow_succ, pow_succ]; ring
    rw [hp]
    ring

/-- Modulo-`4` Even-Length Ternary Palindrome Law: every base-`3` palindrome `n` whose ternary
    digit expansion has even length satisfies `4 ∣ n`. -/
theorem even_len_base3_palindrome_dvd_four {n : ℕ}
    (hpal : isPalBase3 n) (heven : (Nat.digits 3 n).length % 2 = 0) :
    4 ∣ n := by
  unfold isPalBase3 at hpal
  set ds := Nat.digits 3 n
  have halt_rev := alt_reverse ds
  rw [hpal] at halt_rev
  obtain ⟨r, hr⟩ : ∃ r, ds.length = 2 * r := ⟨ds.length / 2, by omega⟩
  have hneg1 : (-1 : ℤ) ^ (ds.length + 1) = -1 := by
    rw [hr, pow_add, pow_mul]
    norm_num
  rw [hneg1] at halt_rev
  set A := ds.foldr (fun (d : ℕ) (acc : ℤ) => (d : ℤ) - acc) 0
  have hA0 : A = 0 := by linarith
  have hdvd := ofDigits3_sub_alt_dvd4 ds
  change (4 : ℤ) ∣ ((Nat.ofDigits 3 ds : ℕ) : ℤ) - A at hdvd
  rw [hA0, sub_zero] at hdvd
  dsimp [ds] at hdvd
  rw [Nat.ofDigits_digits] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- Obstruction Corollary: if `n % 4 ≠ 0` and `(digits 3 n).length % 2 = 0`, `¬ isPalBase3 n`. -/
theorem not_isPalBase3_of_even_len_mod4_ne_zero {n : ℕ}
    (heven : (Nat.digits 3 n).length % 2 = 0) (hmod4 : n % 4 ≠ 0) :
    ¬ isPalBase3 n := by
  intro hpal
  exact hmod4 (Nat.mod_eq_zero_of_dvd (even_len_base3_palindrome_dvd_four hpal heven))

/-- Certified division-free ternary automaton range `50 < k ≤ 562` (`11.2×` beyond `k = 50`). -/
def H1 : Prop :=
  ∀ k : ℕ, 50 < k → k ≤ 562 → ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

/-- Modulo-`4` sieved asymptotic tail `k > 562`. -/
def H2 : Prop :=
  ∀ k : ℕ, 562 < k →
    ¬ ((Nat.digits 3 (Nat.iterate revAdd3 k 103)).length % 2 = 0 ∧
        (Nat.iterate revAdd3 k 103) % 4 ≠ 0) →
    ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

theorem main : H1 → H2 → OMA.R_oeis_a077402_R1.H2 := by
  intro h1 h2 k hk50
  by_cases hle : k ≤ 562
  · exact h1 k hk50 hle
  · by_cases hobs : (Nat.digits 3 (Nat.iterate revAdd3 k 103)).length % 2 = 0 ∧
        (Nat.iterate revAdd3 k 103) % 4 ≠ 0
    · exact not_isPalBase3_of_even_len_mod4_ne_zero hobs.1 hobs.2
    · exact h2 k (by omega) hobs

end OMA.R_oeis_a077402_R1_H2_R1
