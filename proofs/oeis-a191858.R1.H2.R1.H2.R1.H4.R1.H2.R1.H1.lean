import OMAReductions.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1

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
  decide (0 < d ∧ d < n) && primeOK 2502 (n^2 + d)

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

private def data2201 : List ℕ :=
  [16,35,34,21,2,7,12,7,6,1,2,33,10,5,4,7,4,3,6,61,12,3,
   2,1,4,5,4,25,32,9,6,37,10,3,2,7,24,13,12,3,16,25,22,7,
   6,15,38,3,12,29,46,7,8,13,24,5,10,3,2,1,6,23,4,3,28,1,
   12,13,10,9,16,9,12,11,12,37,4,7,6,23,10,25,2,7,6,1,18,43,
   2,3,6,13,28,1,14,3,24,5,16,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2201 (n : ℕ) (lo : 2201 ≤ n) (hi : n ≤ 2300) : Row n :=
  checked data2201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2301 : List ℕ :=
  [2,9,10,1,16,3,4,25,12,1,22,15,14,1,6,5,52,3,8,1,18,5,
   12,3,16,1,22,13,16,1,8,3,4,23,6,1,44,13,22,37,6,15,34,3,
   6,5,60,3,22,19,12,23,4,1,2,3,12,5,6,1,22,9,22,5,4,3,
   4,15,16,7,12,7,40,45,4,7,4,27,10,1,28,5,24,7,22,25,24,19,
   36,21,16,25,10,23,42,13,20,37,6,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2301 (n : ℕ) (lo : 2301 ≤ n) (hi : n ≤ 2400) : Row n :=
  checked data2301 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2401 : List ℕ :=
  [16,45,2,1,22,1,4,3,2,7,6,7,4,3,32,7,18,23,28,1,8,13,
   10,5,4,7,8,19,6,1,6,3,2,27,58,11,24,7,32,3,18,17,4,3,
   22,15,10,13,10,9,2,9,4,1,12,1,8,45,16,1,22,15,14,1,4,25,
   28,3,16,1,36,5,12,13,28,27,4,37,16,9,56,7,18,61,4,3,2,3,
   22,7,10,3,2,7,4,1,4,3,10,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2401 (n : ℕ) (lo : 2401 ≤ n) (hi : n ≤ 2500) : Row n :=
  checked data2401 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 2201 ≤ n) (hi : n ≤ 2500) : Row n := by
  by_cases h2201 : n ≤ 2300
  · exact part2201 n (by omega) h2201
  by_cases h2301 : n ≤ 2400
  · exact part2301 n (by omega) h2301
  exact part2401 n (by omega) hi

theorem OMA.solution : OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
