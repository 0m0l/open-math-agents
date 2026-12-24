import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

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
  ∃ p : ℕ, p.Prime ∧ n * n < p ∧ p < n * (n + 1)

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 1552 (n^2 + d)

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

private def data1251 : List ℕ :=
  [8,9,34,5,4,3,4,9,12,11,10,9,4,3,16,5,10,7,8,3,6,5,
   10,1,4,1,34,35,22,31,10,15,12,41,4,57,14,13,28,1,30,15,58,1,
   6,11,28,25,20,9,28,5,18,7,16,1,34,5,12,3,2,3,4,1,4,1,
   8,37,6,1,16,15,22,1,4,7,18,19,2,3,46,23,24,15,14,7,4,19,
   6,1,8,9,18,5,4,7,4,27,18,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1251 (n : ℕ) (lo : 1251 ≤ n) (hi : n ≤ 1350) : Row n :=
  checked data1251 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1351 : List ℕ :=
  [6,25,4,1,6,5,24,15,22,9,6,49,4,7,4,1,4,13,16,49,2,19,
   22,1,6,1,4,3,10,7,28,3,4,13,12,17,12,25,8,7,6,35,4,1,
   4,31,18,7,42,9,8,15,18,25,4,1,34,3,6,1,6,13,4,27,4,1,
   10,3,28,1,16,17,4,7,2,21,10,13,18,1,20,15,18,1,6,33,2,7,
   16,1,58,37,4,7,36,7,4,9,10,19]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1351 (n : ℕ) (lo : 1351 ≤ n) (hi : n ≤ 1450) : Row n :=
  checked data1351 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1451 : List ℕ :=
  [6,13,22,25,14,1,4,7,16,1,8,7,18,17,6,15,4,33,28,13,10,13,
   20,3,4,5,10,7,16,3,10,7,10,13,8,7,10,17,22,51,20,25,34,1,
   6,7,2,87,18,13,22,9,20,1,24,7,4,25,2,7,16,5,10,25,8,37,
   4,19,6,21,20,3,4,1,4,15,4,9,10,11,6,7,4,3,34,7,42,13,
   2,9,18,5,4,7,14,1,24,5,6,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1451 (n : ℕ) (lo : 1451 ≤ n) (hi : n ≤ 1550) : Row n :=
  checked data1451 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1251 ≤ n) (hi : n ≤ 1550) : Row n := by
  by_cases h1251 : n ≤ 1350
  · exact part1251 n (by omega) h1251
  by_cases h1351 : n ≤ 1450
  · exact part1351 n (by omega) h1351
  exact part1451 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
