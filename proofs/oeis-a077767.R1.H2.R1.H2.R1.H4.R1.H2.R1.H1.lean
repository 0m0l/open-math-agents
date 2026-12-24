import OMAReductions.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1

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
  decide (0 < d ∧ d < n) && primeOK 2002 (n^2 + d)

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

private def data1701 : List ℕ :=
  [8,9,28,7,4,13,14,25,10,11,10,3,32,21,6,1,30,13,16,13,10,5,
   4,7,14,15,28,7,6,3,16,3,18,5,54,1,2,7,16,17,22,9,22,15,
   16,7,24,9,2,9,16,25,4,13,4,1,4,23,18,31,20,25,4,25,12,1,
   10,7,22,7,6,7,4,1,18,11,22,9,10,49,6,7,18,1,4,3,12,7,
   22,1,8,15,18,1,6,31,22,9,6,19]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1701 (n : ℕ) (lo : 1701 ≤ n) (hi : n ≤ 1800) : Row n :=
  checked data1701 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1801 : List ℕ :=
  [12,3,2,7,4,5,82,7,10,3,16,5,22,45,8,1,10,23,16,51,16,19,
   70,1,16,21,2,15,6,13,10,13,10,15,28,11,30,9,2,9,18,29,12,25,
   8,27,24,19,28,1,16,57,4,5,16,3,4,15,6,1,12,9,52,7,4,11,
   12,33,2,1,30,23,10,15,14,1,12,25,6,7,26,15,4,1,4,3,10,7,
   16,13,12,15,80,1,22,5,4,33,8,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1801 (n : ℕ) (lo : 1801 ≤ n) (hi : n ≤ 1900) : Row n :=
  checked data1801 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1901 : List ℕ :=
  [6,5,52,13,2,43,18,7,16,1,8,3,18,23,6,13,8,19,10,1,10,7,
   4,3,4,11,58,25,8,7,18,5,12,15,2,3,40,5,6,1,2,13,48,23,
   16,3,80,7,28,11,22,15,2,7,4,11,4,13,8,3,16,23,10,1,8,1,
   12,17,12,1,2,39,12,1,24,15,8,3,12,1,48,37,14,15,6,23,4,19,
   22,1,6,7,22,7,2,15,12,7,6,37]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1901 (n : ℕ) (lo : 1901 ≤ n) (hi : n ≤ 2000) : Row n :=
  checked data1901 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1701 ≤ n) (hi : n ≤ 2000) : Row n := by
  by_cases h1701 : n ≤ 1800
  · exact part1701 n (by omega) h1701
  by_cases h1801 : n ≤ 1900
  · exact part1801 n (by omega) h1801
  exact part1901 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
