import OMAReductions.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1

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
    primeOK (min 64 ((2*d+1)-1)) (2*d+1) && primeOK 4300 (2*x*d*(n-x-d)-1) && primeOK 4300 (2*x*d*(n-x-d)+1)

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

private def data2155 : List ℕ :=
  [2,41,1,51,2,39,98,9,2,89,8,2,6,1,21,9,1,1,11,29,3,30,
   8,131,14,63,2,41,1,14,50,3,21,5,56,39,128,5,15,5,9,48,9,81,
   5,33,3,11,15,11]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2155 (n : ℕ) (lo : 2155 ≤ n) (hi : n ≤ 2204) : Row n :=
  checked data2155 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2205 : List ℕ :=
  [30,8,1,35,39,135,15,9,30,21,14,63,44,11,6,5,6,51,6,41,54,6,
   1,2,95,2,2,21,1,11,8,23,1,35,14,35,53,26,551,14,2,2,9,1,
   35,53,2,3,1,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2205 (n : ℕ) (lo : 2205 ≤ n) (hi : n ≤ 2254) : Row n :=
  checked data2205 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2255 : List ℕ :=
  [5,20,68,26,30,2,11,36,36,2,8,35,3,41,81,14,75,9,5,9,2,96,
   6,41,11,350,8,21,26,1,9,1,6,21,1,54,1,39,6,44,2,20,1,366,
   2,2,135,5,11,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2255 (n : ℕ) (lo : 2255 ≤ n) (hi : n ≤ 2304) : Row n :=
  checked data2255 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2305 : List ℕ :=
  [14,56,6,6,1,14,53,36,81,15,23,15,1,2,21,18,1,6,1,6,14,1,
   81,51,9,29,3,39,176,200,29,83,1,36,1,105,65,39,2,6,95,5,20,11,
   20,14,1,6,596,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2305 (n : ℕ) (lo : 2305 ≤ n) (hi : n ≤ 2354) : Row n :=
  checked data2305 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2355 : List ℕ :=
  [3,11,303,11,81,29,35,3,26,2,3,8,18,141,14,23,3,5,65,5,3,11,
   9,6,1,89,8,6,11,2,23,2,41,1,21,2,1,9,95,35,14,6,11,146,
   20,29,2,1,1,5]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2355 (n : ℕ) (lo : 2355 ≤ n) (hi : n ≤ 2404) : Row n :=
  checked data2355 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2405 : List ℕ :=
  [9,6,18,15,14,8,5,1,20,26,29,155,3,41,14,30,135,68,11,174,3,6,
   3,15,1,39,1,53,21,44,9,1,5,315,2,9,23,1,2,140,83,140,8,6,
   11,23,15,3,5,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2405 (n : ℕ) (lo : 2405 ≤ n) (hi : n ≤ 2454) : Row n :=
  checked data2405 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 2155 ≤ n) (hi : n ≤ 2454) : Row n := by
  by_cases h2155 : n ≤ 2204
  · exact part2155 n (by omega) h2155
  by_cases h2205 : n ≤ 2254
  · exact part2205 n (by omega) h2205
  by_cases h2255 : n ≤ 2304
  · exact part2255 n (by omega) h2255
  by_cases h2305 : n ≤ 2354
  · exact part2305 n (by omega) h2305
  by_cases h2355 : n ≤ 2404
  · exact part2355 n (by omega) h2355
  exact part2405 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh
