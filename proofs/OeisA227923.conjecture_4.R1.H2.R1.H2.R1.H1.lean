import OMAReductions.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1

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
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ 0 < n-d) &&
    primeOK (min 240 ((6*d-1)-1)) (6*d-1) && primeOK (min 240 ((12*d-1)-1)) (12*d-1) &&
    primeOK (min 240 ((6*(n-d)-1)-1)) (6*(n-d)-1) && primeOK (min 240 ((6*(n-d)+5)-1)) (6*(n-d)+5)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,h1⟩,h2⟩,h3⟩,h4⟩ := h
  obtain ⟨hx,hy⟩ := hb
  exact ⟨d,n-d,hx,hy,by omega,primeOK_sound h1, primeOK_sound h2, primeOK_sound h3, primeOK_sound h4⟩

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

private def data1152 : List ℕ :=
  [9,1,2,172,4,5,14,7,22,9,19,1,1,2,4,4,5,7,1,2,9,4,
   5,32,7,14,9,70,42,19,19,14,15,1,2,49,1,2,47,4,5,9,7,32,
   9,399,14,1,2,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1152 (n : ℕ) (lo : 1152 ≤ n) (hi : n ≤ 1201) : Row n :=
  checked data1152 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1202 : List ℕ :=
  [4,5,42,7,19,9,39,1,2,42,4,5,30,7,29,9,49,32,22,127,14,15,
   40,82,39,19,30,42,22,47,70,49,47,72,49,29,30,70,32,72,99,1,2,47,
   4,5,1,2,42,4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1202 (n : ℕ) (lo : 1202 ≤ n) (hi : n ≤ 1251) : Row n :=
  checked data1202 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1252 : List ℕ :=
  [5,109,1,1,2,4,1,2,7,4,5,9,1,1,2,4,4,5,7,7,9,9,
   32,1,2,14,4,5,72,7,19,9,30,22,22,30,14,15,82,49,29,19,30,32,
   22,40,114,42,47,47]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1252 (n : ℕ) (lo : 1252 ≤ n) (hi : n ≤ 1301) : Row n :=
  checked data1252 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1302 : List ℕ :=
  [39,29,1,1,2,4,4,5,7,7,9,9,1,2,42,4,1,2,7,4,5,19,
   7,22,9,14,15,72,322,14,15,29,30,22,19,74,74,22,357,99,29,30,40,32,
   29,30,1,1,2,4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1302 (n : ℕ) (lo : 1302 ≤ n) (hi : n ≤ 1351) : Row n :=
  checked data1302 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1352 : List ℕ :=
  [4,1,1,2,4,4,5,7,7,9,9,15,47,322,14,14,15,22,22,19,19,1,
   1,2,4,4,5,7,7,9,9,1,2,32,4,5,15,7,42,9,19,40,22,1,
   2,15,4,5,47,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1352 (n : ℕ) (lo : 1352 ≤ n) (hi : n ≤ 1401) : Row n :=
  checked data1352 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1402 : List ℕ :=
  [29,9,22,1,2,60,4,5,107,7,30,9,32,42,22,70,14,15,47,39,40,19,
   1,2,22,4,5,47,7,49,9,29,30,82,32,14,15,135,127,47,19,39,40,1,
   2,74,4,5,1,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1402 (n : ℕ) (lo : 1402 ≤ n) (hi : n ≤ 1451) : Row n :=
  checked data1402 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1152 ≤ n) (hi : n ≤ 1451) : Row n := by
  by_cases h1152 : n ≤ 1201
  · exact part1152 n (by omega) h1152
  by_cases h1202 : n ≤ 1251
  · exact part1202 n (by omega) h1202
  by_cases h1252 : n ≤ 1301
  · exact part1252 n (by omega) h1252
  by_cases h1302 : n ≤ 1351
  · exact part1302 n (by omega) h1302
  by_cases h1352 : n ≤ 1401
  · exact part1352 n (by omega) h1352
  exact part1402 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh
