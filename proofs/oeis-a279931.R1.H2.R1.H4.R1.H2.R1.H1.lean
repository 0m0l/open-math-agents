import OMAReductions.R_oeis_a279931_R1_H2_R1_H4_R1_H2_R1

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private abbrev Row (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 1852 (n^2 + d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨n^2+d, primeOK_sound h.2, ?_, ?_⟩ <;> nlinarith [h.1.1, h.1.2]

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => entry a x && checkRows (a + 1) xs

private theorem checked {n a : ℕ} (xs : List ℕ)
    (hs : checkRows a xs = true) (lo : a ≤ n) (hi : n < a + xs.length) : Row n := by
  induction xs generalizing a with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at hs
    rw [List.length_cons] at hi
    by_cases e : n = a
    · subst n
      exact entry_sound a x hs.1
    · exact ih hs.2 (by omega) (by omega)

private def data1551 : List ℕ :=
  [20,19,12,5,12,1,10,7,6,31,18,37,2,1,6,1,10,9,8,1,6,17,
   54,45,38,1,22,7,18,1,16,9,12,5,4,1,8,3,6,29,12,7,4,13,
   4,31,28,7,2,21,6,7,40,43,8,13,42,43,12,3,2,9,4,1,12,1,
   2,33,6,11,16,7,2,3,18,13,4,3,40,9,12,5,4,3,2,27,4,5,
   16,1,10,3,4,1,4,3,4,9,6,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1551 (n : ℕ) (lo : 1551 ≤ n) (hi : n ≤ 1650) : Row n :=
  checked data1551 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1651 : List ℕ :=
  [16,3,28,1,6,7,12,7,26,1,16,7,10,1,2,3,12,55,16,27,8,9,
   4,1,6,1,2,7,10,11,12,9,2,1,46,1,10,7,22,7,10,19,12,13,
   4,27,10,25,6,1,8,9,28,7,4,13,14,25,10,11,10,3,32,21,6,1,
   30,13,16,13,10,5,4,7,14,15,28,7,6,3,16,3,18,5,54,1,2,7,
   16,17,22,9,22,15,16,7,24,9,2,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1651 (n : ℕ) (lo : 1651 ≤ n) (hi : n ≤ 1750) : Row n :=
  checked data1651 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1751 : List ℕ :=
  [16,25,4,13,4,1,4,23,18,31,20,25,4,25,12,1,10,7,22,7,6,7,
   4,1,18,11,22,9,10,49,6,7,18,1,4,3,12,7,22,1,8,15,18,1,
   6,31,22,9,6,19,12,3,2,7,4,5,82,7,10,3,16,5,22,45,8,1,
   10,23,16,51,16,19,70,1,16,21,2,15,6,13,10,13,10,15,28,11,30,9,
   2,9,18,29,12,25,8,27,24,19,28,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1751 (n : ℕ) (lo : 1751 ≤ n) (hi : n ≤ 1850) : Row n :=
  checked data1751 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1551 ≤ n) (hi : n ≤ 1850) : Row n := by
  by_cases h1551 : n ≤ 1650
  · exact part1551 n (by omega) h1551
  by_cases h1651 : n ≤ 1750
  · exact part1651 n (by omega) h1651
  exact part1751 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a279931_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
