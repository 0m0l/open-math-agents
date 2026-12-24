import OMAReductions.R_oeis_a087811_R2_H2_R1_H2_R1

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
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 1452 (n^2 + d)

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

private def data1151 : List ℕ :=
  [18,7,28,3,32,1,4,17,18,21,16,3,28,5,108,7,14,15,16,7,18,7,
   8,1,4,1,4,7,2,7,16,7,4,1,4,13,18,25,28,9,10,15,10,13,
   4,3,4,15,6,11,10,7,4,3,22,5,18,13,2,1,12,5,28,7,2,7,
   10,5,42,13,2,7,22,37,18,15,34,9,28,23,16,13,2,13,4,7,4,3,
   2,7,6,7,10,1,2,1,4,5,6,13]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1151 (n : ℕ) (lo : 1151 ≤ n) (hi : n ≤ 1250) : Row n :=
  checked data1151 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1151 ≤ n) (hi : n ≤ 1450) : Row n := by
  by_cases h1151 : n ≤ 1250
  · exact part1151 n (by omega) h1151
  by_cases h1251 : n ≤ 1350
  · exact part1251 n (by omega) h1251
  exact part1351 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a087811_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
