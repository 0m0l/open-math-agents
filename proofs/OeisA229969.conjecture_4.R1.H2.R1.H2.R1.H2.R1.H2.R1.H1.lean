import OMAReductions.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (x = 3 ∨ x = 6) ∧ (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

private def entry (n d : ℕ) : Bool :=
  let x := if n%5 = 3 then 6 else 3
  decide (0 < d ∧ x+d < n) &&
    primeOK (min 64 ((2*d+1)-1)) (2*d+1) && primeOK 4800 (2*x*d*(n-x-d)-1) && primeOK 4800 (2*x*d*(n-x-d)+1)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  let x : ℕ := if n%5 = 3 then 6 else 3
  obtain ⟨⟨⟨⟨hd, hx⟩,h1⟩,h2⟩,h3⟩ := h
  change x + d < n at hx
  refine ⟨x,d,n-x-d,hd, by omega, by omega, ?_, primeOK_sound h1, primeOK_sound h2, primeOK_sound h3⟩
  unfold x
  split <;> simp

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

private def data2455 : List ℕ :=
  [2,35,20,21,69,14,18,21,575,5,18,3,18,30,2,39,18,15,15,9,39,6,14,65,75,3,11,1,15,11,
   2,8,14,215,39,9,11,8,35,15,2,18,48,11,5,5,320,89,5,6,14,2,176,1,9,18,6,8,6,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2455 (n : ℕ) (lo : 2455 ≤ n) (hi : n ≤ 2514) : Row n :=
  checked data2455 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2515 : List ℕ :=
  [5,3,15,11,44,9,5,29,11,9,3,5,1,36,20,33,21,51,15,81,75,48,26,6,6,14,5,11,140,2,
   8,2,6,1,1,5,11,1,11,29,78,15,8,5,1,14,8,15,26,1,14,21,114,125,5,54,15,9,2,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2515 (n : ℕ) (lo : 2515 ≤ n) (hi : n ≤ 2574) : Row n :=
  checked data2515 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2575 : List ℕ :=
  [2,2,15,1,131,18,3,14,51,15,8,3,146,5,30,15,5,63,6,15,2,6,9,21,6,53,1,20,1,9,
   29,6,3,111,2,35,1,1,455,51,2,30,6,5,134,33,2,83,1,14,5,1,1,146,14,20,2,51,1,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2575 (n : ℕ) (lo : 2575 ≤ n) (hi : n ≤ 2634) : Row n :=
  checked data2575 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2635 : List ℕ :=
  [18,81,35,41,15,39,20,51,26,41,63,53,11,191,2,14,156,1,51,75,105,3,41,2,2,5,18,3,21,14,
   9,1,26,2,21,68,8,35,15,2,33,98,11,26,140,8,1,1,36,39,20,63,11,5,11,3,5,6,81,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2635 (n : ℕ) (lo : 2635 ≤ n) (hi : n ≤ 2694) : Row n :=
  checked data2635 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2695 : List ℕ :=
  [8,11,5,21,11,14,8,1,11,75,5,2,35,1,1,39,36,11,2,6,15,2,18,1,35,90,3,53,30,26,
   14,21,6,5,35,3,1,20,35,9,3,81,11,2,5,14,2,6,1,11,39,1,33,6,6,2,3,18,315,245]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2695 (n : ℕ) (lo : 2695 ≤ n) (hi : n ≤ 2754) : Row n :=
  checked data2695 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem interval (n : ℕ) (lo : 2455 ≤ n) (hi : n ≤ 2754) : Row n := by
  by_cases h2455 : n ≤ 2514
  · exact part2455 n (by omega) h2455
  by_cases h2515 : n ≤ 2574
  · exact part2515 n (by omega) h2515
  by_cases h2575 : n ≤ 2634
  · exact part2575 n (by omega) h2575
  by_cases h2635 : n ≤ 2694
  · exact part2635 n (by omega) h2635
  exact part2695 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh

