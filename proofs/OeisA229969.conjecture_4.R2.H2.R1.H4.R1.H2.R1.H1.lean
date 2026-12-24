import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1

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
  n % 5 = 3 → ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime

private def entry (n d : ℕ) : Bool :=
  if n % 5 = 3 then
    decide (0 < d ∧ d < n-6) &&
      primeOK (min 64 ((2*d+1)-1)) (2*d+1) && primeOK 4000 (12*d*(n-6-d)-1) && primeOK 4000 (12*d*(n-6-d)+1)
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
  [0,0,2,0,0,0,0,30,0,0,0,0,90,0,0,0,0,131,0,0,0,0,
   15,0,0,0,0,21,0,0,0,0,260,0,0,0,0,5,0,0,0,0,1,0,
   0,0,0,35,0,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1951 (n : ℕ) (lo : 1951 ≤ n) (hi : n ≤ 2000) : Row n :=
  checked data1951 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2001 : List ℕ :=
  [0,0,11,0,0,0,0,15,0,0,0,0,2,0,0,0,0,35,0,0,0,0,
   11,0,0,0,0,2,0,0,0,0,6,0,0,0,0,1,0,0,0,0,11,0,
   0,0,0,86,0,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2001 (n : ℕ) (lo : 2001 ≤ n) (hi : n ≤ 2050) : Row n :=
  checked data2001 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2051 : List ℕ :=
  [0,0,21,0,0,0,0,2,0,0,0,0,6,0,0,0,0,81,0,0,0,0,
   156,0,0,0,0,81,0,0,0,0,6,0,0,0,0,2,0,0,0,0,1,0,
   0,0,0,5,0,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2051 (n : ℕ) (lo : 2051 ≤ n) (hi : n ≤ 2100) : Row n :=
  checked data2051 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2101 : List ℕ :=
  [0,0,231,0,0,0,0,21,0,0,0,0,11,0,0,0,0,20,0,0,0,0,
   30,0,0,0,0,81,0,0,0,0,21,0,0,0,0,6,0,0,0,0,2,0,
   0,0,0,56,0,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2101 (n : ℕ) (lo : 2101 ≤ n) (hi : n ≤ 2150) : Row n :=
  checked data2101 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2151 : List ℕ :=
  [0,0,2,0,0,0,0,51,0,0,0,0,2,0,0,0,0,1,0,0,0,0,
   11,0,0,0,0,131,0,0,0,0,1,0,0,0,0,5,0,0,0,0,15,0,
   0,0,0,81,0,0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2151 (n : ℕ) (lo : 2151 ≤ n) (hi : n ≤ 2200) : Row n :=
  checked data2151 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2201 : List ℕ :=
  [0,0,15,0,0,0,0,35,0,0,0,0,30,0,0,0,0,11,0,0,0,0,
   6,0,0,0,0,2,0,0,0,0,1,0,0,0,0,35,0,0,0,0,551,0,
   0,0,0,1,0,0]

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

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
