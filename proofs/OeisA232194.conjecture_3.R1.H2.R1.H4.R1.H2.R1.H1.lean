import OMAReductions.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1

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
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 2651 (n*d+(n-d)) && primeOK 2651 (n*(n-d)+d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hn⟩,hp⟩,hq⟩ := h
  exact ⟨d,n-d,hd,by omega,by omega,primeOK_sound hp,primeOK_sound hq⟩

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

private def data2351 : List ℕ :=
  [11,85,10,125,41,41,17,5,5,17,1,75,20,31,1,3,17,9,33,19,13,47,
   23,45,3,5,6,93,14,23,5,41,25,23,16,13,6,89,58,39,14,105,29,25,
   19,15,10,23,26,29,9,47,10,3,2,5,2,29,5,9,11,7,3,5,13,37,
   42,19,6,41,16,85,23,49,13,9,17,65,18,29,1,17,58,45,23,1,25,99,
   41,9,12,35,18,29,7,49,6,103,35,33]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2351 (n : ℕ) (lo : 2351 ≤ n) (hi : n ≤ 2450) : Row n :=
  checked data2351 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2451 : List ℕ :=
  [44,1,5,49,27,9,2,3,8,17,32,51,34,23,2,1,20,63,16,9,2,1,
   35,41,7,13,72,13,1,21,17,207,9,1,1,3,22,25,6,37,6,51,25,1,
   12,7,2,23,16,17,14,11,25,135,47,19,35,13,24,11,20,1,5,83,27,5,
   2,73,6,17,7,27,19,5,77,137,11,23,31,7,9,107,5,93,2,57,42,23,
   10,23,1,55,3,11,11,5,11,9,11,31]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2451 (n : ℕ) (lo : 2451 ≤ n) (hi : n ≤ 2550) : Row n :=
  checked data2451 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2551 : List ℕ :=
  [10,5,14,5,12,175,1,83,5,21,9,41,13,3,13,13,21,89,6,23,8,11,
   18,19,7,3,16,59,35,61,9,51,34,21,9,31,21,35,14,1,6,97,38,23,
   44,9,12,43,20,47,35,7,9,5,1,45,7,25,3,7,19,47,50,5,42,7,
   6,39,1,3,6,65,5,11,2,7,20,283,6,21,47,11,8,55,6,89,5,15,
   18,1,7,87,95,13,11,61,15,3,5,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2551 (n : ℕ) (lo : 2551 ≤ n) (hi : n ≤ 2650) : Row n :=
  checked data2551 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 2351 ≤ n) (hi : n ≤ 2650) : Row n := by
  by_cases h2351 : n ≤ 2450
  · exact part2351 n (by omega) h2351
  by_cases h2451 : n ≤ 2550
  · exact part2451 n (by omega) h2451
  exact part2551 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
