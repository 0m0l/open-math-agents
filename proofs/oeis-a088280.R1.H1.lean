import OMAReductions.R_oeis_a088280_R1
import Mathlib

/-!
# Proof of `oeis-a088280.R1.H1`

Let `D` be the little-endian digit list of `n ≥ 2` and `k` its length; then `2k ≤ n`. The list
`L = reverse D ++ 0^(n-2k) ++ D` is a palindrome of length `n` whose big-endian prefix of length
`k` is the digits of `n`, with value `n·10^(n-k) + ofDigits (reverse D)`. Any palindrome `M` of
length `n` with that prefix ends with `D` and starts with `reverse D`, so its value is at least
that number. Hence the infimum is attained there.
-/

namespace OMA.A088280R1H1

lemma pow_ge (k : ℕ) (hk : 2 ≤ k) : 20 * k ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma two_k_le (n : ℕ) (hn : 2 ≤ n) : 2 * (Nat.digits 10 n).length ≤ n := by
  have h := Nat.base_pow_length_digits_le 10 n (by norm_num) (by omega)
  rcases Nat.lt_or_ge (Nat.digits 10 n).length 2 with h2 | h2
  · omega
  · have := pow_ge _ h2
    omega

lemma ofDigits_rep (j : ℕ) : Nat.ofDigits 10 (List.replicate j 0) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma ofDigits_take_le (X : List ℕ) (k : ℕ) : Nat.ofDigits 10 (X.take k) ≤ Nat.ofDigits 10 X := by
  conv_rhs => rw [← List.take_append_drop k X]
  rw [Nat.ofDigits_append]
  omega

end OMA.A088280R1H1

open OMA.A088280R1H1 OMA.S_oeis_a088280 in
theorem OMA.solution : OMA.R_oeis_a088280_R1.H1 := by
  intro n hn
  have h2k := two_k_le n hn
  set D := Nat.digits 10 n with hD
  set k := D.length with hk
  set r := Nat.ofDigits 10 D.reverse with hr
  set L : List ℕ := D.reverse ++ (List.replicate (n - 2 * k) 0 ++ D) with hL
  have hn0 : n ≠ 0 := by omega
  have hDne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  have e : k + (n - 2 * k) = n - k := by omega
  have hLval : Nat.ofDigits 10 L = n * 10 ^ (n - k) + r := by
    rw [hL, Nat.ofDigits_append, Nat.ofDigits_append, List.length_reverse, List.length_replicate,
      ofDigits_rep, hD, Nat.ofDigits_digits, zero_add, ← mul_assoc, ← pow_add, ← hD, ← hk, e]
    ring
  have hdig : Nat.digits 10 (Nat.ofDigits 10 L) = L := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      simp only [hL, List.mem_append, List.mem_reverse, List.mem_replicate] at hl
      rcases hl with hl | ⟨-, rfl⟩ | hl
      · exact Nat.digits_lt_base (by norm_num) hl
      · norm_num
      · exact Nat.digits_lt_base (by norm_num) hl
    · intro h
      have h1 : L.getLast h = D.getLast hDne := by
        simp only [hL]
        rw [List.getLast_append_of_ne_nil _ (by simp [hDne]), List.getLast_append_of_ne_nil _ hDne]
      rw [h1]
      exact Nat.getLast_digit_ne_zero 10 hn0
  have hmem : n * 10 ^ (n - k) + r ∈ {m : ℕ | (Nat.digits 10 m).length = n ∧
      (Nat.digits 10 m).reverse.take (Nat.digits 10 n).length = (Nat.digits 10 n).reverse ∧
      (Nat.digits 10 m).reverse = Nat.digits 10 m} := by
    rw [← hLval, Set.mem_setOf_eq, hdig, ← hD, ← hk]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hL, List.length_append, List.length_reverse, List.length_replicate]
      omega
    · simp only [hL, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        List.append_assoc]
      apply List.take_left'
      simp [hk]
    · simp only [hL, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        List.append_assoc]
  have hmin : ∀ m ∈ {m : ℕ | (Nat.digits 10 m).length = n ∧
      (Nat.digits 10 m).reverse.take (Nat.digits 10 n).length = (Nat.digits 10 n).reverse ∧
      (Nat.digits 10 m).reverse = Nat.digits 10 m}, n * 10 ^ (n - k) + r ≤ m := by
    rintro m ⟨hlen, htake, hpal⟩
    rw [← hD, ← hk] at htake
    set M := Nat.digits 10 m with hMd
    have hM : m = Nat.ofDigits 10 M := (Nat.ofDigits_digits 10 m).symm
    have hdrop : M.drop (n - k) = D := by
      have h := htake
      rw [List.take_reverse, hlen] at h
      exact List.reverse_injective h
    have htk : M.take k = D.reverse := by
      rw [hpal] at htake
      exact htake
    have hsplit : m = Nat.ofDigits 10 (M.take (n - k)) + 10 ^ (n - k) * n := by
      rw [hM]
      conv_lhs => rw [← List.take_append_drop (n - k) M]
      rw [Nat.ofDigits_append, List.length_take, hlen, min_eq_left (by omega), hdrop, hD,
        Nat.ofDigits_digits]
    have hpre : r ≤ Nat.ofDigits 10 (M.take (n - k)) := by
      have h1 := ofDigits_take_le (M.take (n - k)) k
      rw [List.take_take, min_eq_left (by omega), htk] at h1
      exact h1
    rw [hsplit]
    nlinarith
  rw [OMA.S_oeis_a088280.a]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact hmin _ (Nat.sInf_mem ⟨_, hmem⟩)
