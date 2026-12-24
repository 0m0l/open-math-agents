import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

private def entry (n d : ℕ) : Bool :=
  decide (1 ≤ d ∧ d ≤ n) && primeOK 5202 (d^2 + (2*n+1-d)^2)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, h.1.1, h.1.2, primeOK_sound h.2⟩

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

private def data2301 : List ℕ :=
  [4,1,1,9,5,3,1,1,2,8,13,2,5,2,5,4,4,16,9,10,3,1,
   7,2,1,25,4,2,5,3,9,14,1,5,11,8,6,10,5,5,13,4,2,5,
   8,3,11,10,4,1,5,1,22,4,8,4,2,1,4,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2301 (n : ℕ) (lo : 2301 ≤ n) (hi : n ≤ 2360) : Row n :=
  checked data2301 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2361 : List ℕ :=
  [20,4,1,5,16,14,1,1,4,15,5,2,7,2,23,5,1,6,2,26,9,3,
   5,15,3,4,2,2,20,1,5,1,1,17,5,5,1,1,5,8,20,3,5,5,
   8,10,13,16,2,10,3,3,7,4,13,5,1,6,25,18]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2361 (n : ℕ) (lo : 2361 ≤ n) (hi : n ≤ 2420) : Row n :=
  checked data2361 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2421 : List ℕ :=
  [5,7,2,9,1,4,11,2,9,3,5,6,5,4,3,3,8,1,4,11,3,9,
   1,22,8,5,1,6,22,3,10,1,15,4,1,5,2,16,7,1,5,3,5,2,
   8,23,13,1,4,5,4,1,5,10,8,5,1,1,2,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2421 (n : ℕ) (lo : 2421 ≤ n) (hi : n ≤ 2480) : Row n :=
  checked data2421 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2481 : List ℕ :=
  [3,4,2,2,5,15,12,5,2,8,19,3,2,7,1,10,8,26,4,10,3,1,
   17,4,8,4,1,1,2,5,9,11,15,5,1,5,6,10,2,5,5,1,2,7,
   3,24,1,1,7,23,4,2,2,5,10,10,9,1,22,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2481 (n : ℕ) (lo : 2481 ≤ n) (hi : n ≤ 2540) : Row n :=
  checked data2481 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2541 : List ℕ :=
  [9,26,1,2,8,3,4,5,12,18,5,2,21,4,8,4,2,16,2,1,9,2,
   1,4,3,8,2,2,7,8,4,8,5,2,8,8,1,22,9,3,4,7,7,4,
   1,3,13,1,4,1,5,3,10,5,6,4,1,12,20,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2541 (n : ℕ) (lo : 2541 ≤ n) (hi : n ≤ 2600) : Row n :=
  checked data2541 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 2301 ≤ n) (hi : n ≤ 2600) : Row n := by
  by_cases h2301 : n ≤ 2360
  · exact part2301 n (by omega) h2301
  by_cases h2361 : n ≤ 2420
  · exact part2361 n (by omega) h2361
  by_cases h2421 : n ≤ 2480
  · exact part2421 n (by omega) h2421
  by_cases h2481 : n ≤ 2540
  · exact part2481 n (by omega) h2481
  exact part2541 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh
