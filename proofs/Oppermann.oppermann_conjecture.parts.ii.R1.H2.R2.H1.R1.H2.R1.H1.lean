import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1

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
  decide (0 < d ∧ d < n ∧ d % 2 ≠ n % 2) && primeOK 1301 (n^2 + d)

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

private def data1001 : List ℕ :=
  [16,23,12,1,8,7,12,5,10,1,2,7,28,5,16,3,20,3,22,7,10,25,
   28,7,6,17,4,9,20,37,16,13,48,15,2,1,22,5,6,31,8,3,12,5,
   16,7,10,7,18,23,12,37,8,1,4,53,4,25,28,1,18,5,22,27,14,1,
   30,13,12,1,2,7,4,7,4,15,38,9,12,1,58,3,4,15,12,7,4,9,
   8,49,10,5,10,1,14,1,12,5,40,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1001 (n : ℕ) (lo : 1001 ≤ n) (hi : n ≤ 1100) : Row n :=
  checked data1001 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1101 : List ℕ :=
  [20,3,10,5,4,1,10,19,16,71,12,9,2,3,46,23,4,15,16,27,18,5,
   4,1,14,7,12,25,30,3,2,7,12,13,22,7,14,7,12,1,6,3,2,1,
   4,1,12,13,10,1,18,7,28,3,32,1,4,17,18,21,16,3,28,5,108,7,
   14,15,16,7,18,7,8,1,4,1,4,7,2,7,16,7,4,1,4,13,18,25,
   28,9,10,15,10,13,4,3,4,15,6,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1101 (n : ℕ) (lo : 1101 ≤ n) (hi : n ≤ 1200) : Row n :=
  checked data1101 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1201 : List ℕ :=
  [10,7,4,3,22,5,18,13,2,1,12,5,28,7,2,7,10,5,42,13,2,7,
   22,37,18,15,34,9,28,23,16,13,2,13,4,7,4,3,2,7,6,7,10,1,
   2,1,4,5,6,13,8,9,34,5,4,3,4,9,12,11,10,9,4,3,16,5,
   10,7,8,3,6,5,10,1,4,1,34,35,22,31,10,15,12,41,4,57,14,13,
   28,1,30,15,58,1,6,11,28,25,20,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1201 (n : ℕ) (lo : 1201 ≤ n) (hi : n ≤ 1300) : Row n :=
  checked data1201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1001 ≤ n) (hi : n ≤ 1300) : Row n := by
  by_cases h1001 : n ≤ 1100
  · exact part1001 n (by omega) h1001
  by_cases h1101 : n ≤ 1200
  · exact part1101 n (by omega) h1101
  exact part1201 n (by omega) hi

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hl hh _
  obtain ⟨d, hd, hu, hmod, hp⟩ := interval n (by omega) hh
  refine ⟨n^2+d, Finset.mem_Ioo.mpr ⟨by omega, by nlinarith⟩, ?_⟩
  exact ⟨_, 1, Nat.prime_iff.mp hp, by decide, pow_one _⟩
