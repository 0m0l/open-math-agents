import OMAReductions.R_oeis_a087811_R2_H1_R1_H2_R1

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
  ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 1452 (n^2 - d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : n * (n-1) + n = n^2 := by have hn := h.1.2; rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _) ,pow_two]
  refine ⟨n^2-d, primeOK_sound h.2, ?_, ?_⟩ <;> omega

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
  [18,5,2,5,26,3,2,5,18,17,2,15,12,7,24,27,10,3,12,31,12,21,
   8,5,2,17,2,3,14,21,8,5,12,33,14,3,6,13,30,3,28,17,6,7,
   12,3,2,3,20,11,8,3,20,5,56,17,12,3,10,21,2,5,8,3,8,17,
   18,5,14,21,8,3,2,23,6,17,8,63,12,23,2,5,2,23,6,7,12,5,
   2,39,2,13,6,15,28,3,20,5,12,29]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1151 (n : ℕ) (lo : 1151 ≤ n) (hi : n ≤ 1250) : Row n :=
  checked data1151 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1251 : List ℕ :=
  [2,5,2,5,14,3,8,15,48,13,2,5,20,3,2,5,2,3,8,41,8,7,
   6,5,38,3,8,7,14,47,8,11,56,43,6,5,2,3,2,17,24,5,68,3,
   6,7,2,3,8,33,12,13,6,33,32,35,2,7,12,11,2,5,8,5,18,3,
   26,21,14,7,2,23,10,23,26,7,6,5,10,27,2,7,8,15,14,5,8,11,
   8,17,8,3,2,5,32,33,26,5,20,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1251 (n : ℕ) (lo : 1251 ≤ n) (hi : n ≤ 1350) : Row n :=
  checked data1251 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1351 : List ℕ :=
  [8,3,10,47,14,17,2,11,2,21,14,5,2,17,2,17,2,7,8,41,20,15,
   60,19,8,3,20,3,2,89,8,15,8,5,6,5,6,3,10,11,2,5,2,5,
   8,15,6,13,14,27,14,27,6,7,26,5,32,17,2,11,14,15,10,17,2,17,
   6,3,8,3,18,7,12,17,8,15,6,5,2,17,20,3,30,13,2,5,8,21,
   12,37,12,11,2,3,12,43,2,11,8,3]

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

theorem OMA.solution : OMA.R_oeis_a087811_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact interval n (by omega) hi
