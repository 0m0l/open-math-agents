import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1_H2_R1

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
  ∃ d : ℕ, 0 < d ∧ d < n ∧ d % 2 ≠ n % 2 ∧ (n^2 + d).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n ∧ d % 2 ≠ n % 2) && primeOK 1601 (n^2 + d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, h.1.1, h.1.2.1, h.1.2.2, primeOK_sound h.2⟩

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

private def data1301 : List ℕ :=
  [28,5,18,7,16,1,34,5,12,3,2,3,4,1,4,1,8,37,6,1,16,15,22,1,4,7,18,19,2,3,
   46,23,24,15,14,7,4,19,6,1,8,9,18,5,4,7,4,27,18,1,6,25,4,1,6,5,24,15,22,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1301 (n : ℕ) (lo : 1301 ≤ n) (hi : n ≤ 1360) : Row n :=
  checked data1301 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1361 : List ℕ :=
  [6,49,4,7,4,1,4,13,16,49,2,19,22,1,6,1,4,3,10,7,28,3,4,13,12,17,12,25,8,7,
   6,35,4,1,4,31,18,7,42,9,8,15,18,25,4,1,34,3,6,1,6,13,4,27,4,1,10,3,28,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1361 (n : ℕ) (lo : 1361 ≤ n) (hi : n ≤ 1420) : Row n :=
  checked data1361 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1421 : List ℕ :=
  [16,17,4,7,2,21,10,13,18,1,20,15,18,1,6,33,2,7,16,1,58,37,4,7,36,7,4,9,10,19,
   6,13,22,25,14,1,4,7,16,1,8,7,18,17,6,15,4,33,28,13,10,13,20,3,4,5,10,7,16,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1421 (n : ℕ) (lo : 1421 ≤ n) (hi : n ≤ 1480) : Row n :=
  checked data1421 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1481 : List ℕ :=
  [10,7,10,13,8,7,10,17,22,51,20,25,34,1,6,7,2,87,18,13,22,9,20,1,24,7,4,25,2,7,
   16,5,10,25,8,37,4,19,6,21,20,3,4,1,4,15,4,9,10,11,6,7,4,3,34,7,42,13,2,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1481 (n : ℕ) (lo : 1481 ≤ n) (hi : n ≤ 1540) : Row n :=
  checked data1481 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1541 : List ℕ :=
  [18,5,4,7,14,1,24,5,6,1,20,19,12,5,12,1,10,7,6,31,18,37,2,1,6,1,10,9,8,1,
   6,17,54,45,38,1,22,7,18,1,16,9,12,5,4,1,8,3,6,29,12,7,4,13,4,31,28,7,2,21]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1541 (n : ℕ) (lo : 1541 ≤ n) (hi : n ≤ 1600) : Row n :=
  checked data1541 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem interval (n : ℕ) (lo : 1301 ≤ n) (hi : n ≤ 1600) : Row n := by
  by_cases h1301 : n ≤ 1360
  · exact part1301 n (by omega) h1301
  by_cases h1361 : n ≤ 1420
  · exact part1361 n (by omega) h1361
  by_cases h1421 : n ≤ 1480
  · exact part1421 n (by omega) h1421
  by_cases h1481 : n ≤ 1540
  · exact part1481 n (by omega) h1481
  exact part1541 n (by omega) hi

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  obtain ⟨d, hd, hu, hmod, hp⟩ := interval n (by omega) hh
  refine ⟨n^2+d, Finset.mem_Ioo.mpr ⟨by omega, by nlinarith⟩, ?_⟩
  exact ⟨_, 1, Nat.prime_iff.mp hp, by decide, pow_one _⟩

