import OMAReductions.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1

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
  ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 2052 (n^2 + d^2)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, primeOK_sound h.2⟩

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

private def data1751 : List ℕ :=
  [4,5,2,15,2,1,2,7,10,7,44,5,2,5,4,1,28,3,10,31,4,3,
   2,1,12,5,10,3,26,7,4,23,18,1,2,5,10,37,6,1,4,5,10,1,
   4,11,10,3,6,13,6,7,28,5,2,29,10,17,14,3,4,7,8,15,26,1,
   30,5,4,17,4,7,12,1,4,5,20,5,26,13,26,7,8,11,12,19,18,3,
   14,3,10,37,8,5,4,15,22,17,10,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1751 (n : ℕ) (lo : 1751 ≤ n) (hi : n ≤ 1850) : Row n :=
  checked data1751 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1851 : List ℕ :=
  [4,23,2,29,4,9,2,13,4,1,6,3,38,15,2,11,8,13,16,1,16,17,
   20,19,8,1,22,5,6,7,14,13,2,1,2,11,8,3,4,17,6,25,50,1,
   12,25,2,17,10,9,6,5,8,19,2,11,18,13,4,1,34,3,22,5,8,15,
   10,13,4,1,4,5,2,35,2,5,12,5,10,13,10,5,10,9,32,51,10,23,
   6,1,4,15,8,5,4,29,20,5,6,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1851 (n : ℕ) (lo : 1851 ≤ n) (hi : n ≤ 1950) : Row n :=
  checked data1851 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1951 : List ℕ :=
  [6,7,10,11,2,19,2,15,14,9,4,37,10,1,4,1,8,13,6,1,20,15,
   10,1,16,9,10,5,14,1,10,7,20,15,8,19,2,27,10,1,6,7,8,5,
   8,21,8,5,4,9,26,3,2,5,14,1,22,7,6,17,24,17,2,51,8,25,
   8,17,4,3,14,7,8,9,4,1,12,17,4,9,26,3,10,1,8,21,2,3,
   14,11,10,17,2,29,8,71,10,5,26,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1951 (n : ℕ) (lo : 1951 ≤ n) (hi : n ≤ 2050) : Row n :=
  checked data1951 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1751 ≤ n) (hi : n ≤ 2050) : Row n := by
  by_cases h1751 : n ≤ 1850
  · exact part1751 n (by omega) h1751
  by_cases h1851 : n ≤ 1950
  · exact part1851 n (by omega) h1851
  exact part1951 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
