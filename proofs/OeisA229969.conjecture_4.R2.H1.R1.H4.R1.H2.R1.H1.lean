import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1_H2_R1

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
  n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

private def entry (n d : ℕ) : Bool :=
  if n % 5 ≠ 3 then
    decide (0 < d ∧ d < n-3) &&
      primeOK (min 64 ((2*d+1)-1)) (2*d+1) && primeOK 4000 (6*d*(n-3-d)-1) && primeOK 4000 (6*d*(n-3-d)+1)
  else true

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  intro hmod
  simp only [entry, if_pos hmod, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hx⟩,h1⟩,h2⟩,h3⟩ := h
  exact ⟨d,hd,hx,primeOK_sound h1,primeOK_sound h2,primeOK_sound h3⟩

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

private def data1951 : List ℕ :=
  [83,9,0,1,3,5,1,0,6,44,35,141,0,6,48,3,1,0,50,54,18,20,
   0,2,5,1,53,0,2,3,8,5,0,26,9,65,8,0,26,50,2,6,0,1,
   3,155,3,0,1,230]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1951 (n : ℕ) (lo : 1951 ≤ n) (hi : n ≤ 2000) : Row n :=
  checked data1951 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2001 : List ℕ :=
  [6,14,0,99,35,48,20,0,9,29,1,3,0,2,18,1,26,0,9,2,21,1,
   0,15,3,65,6,0,14,5,1,3,0,11,168,2,21,0,15,2,113,9,0,1,
   14,1,63,0,20,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2001 (n : ℕ) (lo : 2001 ≤ n) (hi : n ≤ 2050) : Row n :=
  checked data2001 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2051 : List ℕ :=
  [96,50,0,5,9,3,5,0,120,5,63,111,0,90,39,8,1,0,6,98,18,8,
   0,5,30,6,119,0,5,14,5,9,0,35,33,11,29,0,11,15,2,3,0,1,
   20,30,6,0,26,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2051 (n : ℕ) (lo : 2051 ≤ n) (hi : n ≤ 2100) : Row n :=
  checked data2051 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2101 : List ℕ :=
  [15,99,0,35,3,1,5,0,5,18,8,6,0,2,75,36,11,0,9,44,5,5,
   0,21,18,56,11,0,11,63,5,44,0,26,9,5,15,0,14,20,1,3,0,15,
   33,51,69,0,26,320]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2101 (n : ℕ) (lo : 2101 ≤ n) (hi : n ≤ 2150) : Row n :=
  checked data2101 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2151 : List ℕ :=
  [3,35,0,119,2,41,1,0,2,39,98,9,0,89,8,2,6,0,21,9,1,1,
   0,29,3,30,8,0,14,63,2,41,0,14,50,3,21,0,56,39,128,5,0,5,
   9,48,9,0,5,33]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2151 (n : ℕ) (lo : 2151 ≤ n) (hi : n ≤ 2200) : Row n :=
  checked data2151 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2201 : List ℕ :=
  [3,11,0,11,30,8,1,0,39,135,15,9,0,21,14,63,44,0,6,5,6,51,
   0,41,54,6,1,0,95,2,2,21,0,11,8,23,1,0,14,35,53,26,0,14,
   2,2,9,0,35,53]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2201 (n : ℕ) (lo : 2201 ≤ n) (hi : n ≤ 2250) : Row n :=
  checked data2201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1951 ≤ n) (hi : n ≤ 2250) : Row n := by
  by_cases h1951 : n ≤ 2000
  · exact part1951 n (by omega) h1951
  by_cases h2001 : n ≤ 2050
  · exact part2001 n (by omega) h2001
  by_cases h2051 : n ≤ 2100
  · exact part2051 n (by omega) h2051
  by_cases h2101 : n ≤ 2150
  · exact part2101 n (by omega) h2101
  by_cases h2151 : n ≤ 2200
  · exact part2151 n (by omega) h2151
  exact part2201 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
