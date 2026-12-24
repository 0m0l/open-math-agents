import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
  decide (1 ≤ d ∧ d ≤ n) && primeOK 5802 (d^2 + (2*n+1-d)^2)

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

private def data2601 : List ℕ :=
  [4,1,6,12,8,5,2,32,2,8,8,6,1,4,5,9,4,1,5,8,3,2,1,2,5,13,1,1,20,16,
   3,1,5,9,8,5,8,11,2,3,4,22,5,10,3,14,1,10,2,5,4,1,17,5,3,20,1,2,5,6]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2601 (n : ℕ) (lo : 2601 ≤ n) (hi : n ≤ 2660) : Row n :=
  checked data2601 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2661 : List ℕ :=
  [3,2,2,19,10,10,4,2,10,1,20,1,7,4,3,15,16,2,5,1,4,3,11,2,1,4,8,6,14,6,
   4,1,5,9,10,5,3,2,4,8,5,1,22,7,3,4,4,5,9,1,4,1,17,4,1,4,6,6,4,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2661 (n : ℕ) (lo : 2661 ≤ n) (hi : n ≤ 2720) : Row n :=
  checked data2661 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2721 : List ℕ :=
  [18,23,1,5,11,3,2,5,4,13,23,11,1,20,15,14,1,1,2,13,9,3,1,10,1,10,6,2,4,1,
   3,2,1,9,1,9,2,10,7,13,8,1,7,29,13,13,29,1,5,5,4,3,2,5,1,5,3,2,2,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2721 (n : ℕ) (lo : 2721 ≤ n) (hi : n ≤ 2780) : Row n :=
  checked data2721 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2781 : List ℕ :=
  [4,1,1,7,23,3,1,10,10,3,8,1,1,19,1,5,4,2,2,11,18,12,16,4,3,5,3,2,4,1,
   18,2,15,2,5,3,2,7,2,3,13,4,7,5,5,3,7,1,2,8,8,1,7,2,5,4,4,5,2,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2781 (n : ℕ) (lo : 2781 ≤ n) (hi : n ≤ 2840) : Row n :=
  checked data2781 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2841 : List ℕ :=
  [24,2,16,5,8,8,6,11,5,1,23,13,6,7,1,9,7,2,17,5,8,1,1,2,8,19,1,2,7,3,
   5,4,2,10,11,4,3,1,2,1,13,17,2,5,16,14,1,12,5,25,8,3,10,10,3,4,8,6,7,6]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2841 (n : ℕ) (lo : 2841 ≤ n) (hi : n ≤ 2900) : Row n :=
  checked data2841 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem interval (n : ℕ) (lo : 2601 ≤ n) (hi : n ≤ 2900) : Row n := by
  by_cases h2601 : n ≤ 2660
  · exact part2601 n (by omega) h2601
  by_cases h2661 : n ≤ 2720
  · exact part2661 n (by omega) h2661
  by_cases h2721 : n ≤ 2780
  · exact part2721 n (by omega) h2721
  by_cases h2781 : n ≤ 2840
  · exact part2781 n (by omega) h2781
  exact part2841 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh

