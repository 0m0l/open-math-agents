import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1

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
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

private def entry (n d : ℕ) : Bool :=
  decide (1 < d ∧ 1 < n-d ∧ d ≠ n-d) &&
    primeOK (min 240 ((6*d-1)-1)) (6*d-1) && primeOK (min 240 ((12*d-1)-1)) (12*d-1) &&
    primeOK (min 240 ((6*(n-d)-1)-1)) (6*(n-d)-1) && primeOK (min 240 ((6*(n-d)+1)-1)) (6*(n-d)+1)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,h1⟩,h2⟩,h3⟩,h4⟩ := h
  obtain ⟨hx,hy,hne⟩ := hb
  exact ⟨d,n-d,hx,hy,hne,by omega,primeOK_sound h1, primeOK_sound h2, primeOK_sound h3, primeOK_sound h4⟩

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

private def data1305 : List ℕ :=
  [40,399,14,15,49,85,109,19,70,49,2,114,4,5,159,7,99,9,30,99,32,124,
   2,15,4,5,109,7,40,9,22,114,2,120,4,5,399,7,30,9,32,124,22,315,
   14,2,329,4,5,19]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1305 (n : ℕ) (lo : 1305 ≤ n) (hi : n ≤ 1354) : Row n :=
  checked data1305 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1355 : List ℕ :=
  [7,264,9,110,99,47,159,14,15,29,30,344,19,110,109,22,169,2,60,2,5,4,
   5,30,7,32,9,47,70,2,15,4,5,40,7,42,9,22,135,22,47,14,15,85,
   29,2,19,4,5,22]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1355 (n : ℕ) (lo : 1355 ≤ n) (hi : n ≤ 1404) : Row n :=
  checked data1355 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1405 : List ℕ :=
  [7,184,2,60,4,5,29,7,15,9,172,289,19,70,14,15,39,40,110,19,2,204,
   4,5,47,7,49,9,85,29,2,344,4,5,114,2,484,4,5,39,7,74,9,15,
   114,340,334,14,15,49]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1405 (n : ℕ) (lo : 1405 ≤ n) (hi : n ≤ 1454) : Row n :=
  checked data1405 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1455 : List ℕ :=
  [22,74,19,60,124,22,329,29,30,82,32,264,29,30,99,32,99,2,40,4,2,344,
   4,5,2,7,4,5,60,7,15,9,14,15,19,85,14,15,60,124,22,19,2,60,
   4,5,679,2,30,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1455 (n : ℕ) (lo : 1455 ≤ n) (hi : n ≤ 1504) : Row n :=
  checked data1455 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1505 : List ℕ :=
  [5,4,5,70,2,15,4,5,40,7,15,9,15,85,19,47,14,15,85,22,30,19,
   32,215,22,30,29,30,60,32,40,29,30,400,32,40,39,2,70,4,5,39,7,110,
   2,127,4,5,120,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1505 (n : ℕ) (lo : 1505 ≤ n) (hi : n ≤ 1554) : Row n :=
  checked data1505 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data1555 : List ℕ :=
  [15,9,124,85,2,60,4,5,215,7,70,9,60,135,22,30,14,2,135,2,2,4,
   4,5,2,7,4,5,110,7,15,9,14,15,19,120,14,15,120,22,22,19,40,175,
   22,30,29,29,30,32]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part1555 (n : ℕ) (lo : 1555 ≤ n) (hi : n ≤ 1604) : Row n :=
  checked data1555 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 1305 ≤ n) (hi : n ≤ 1604) : Row n := by
  by_cases h1305 : n ≤ 1354
  · exact part1305 n (by omega) h1305
  by_cases h1355 : n ≤ 1404
  · exact part1355 n (by omega) h1355
  by_cases h1405 : n ≤ 1454
  · exact part1405 n (by omega) h1405
  by_cases h1455 : n ≤ 1504
  · exact part1455 n (by omega) h1455
  by_cases h1505 : n ≤ 1554
  · exact part1505 n (by omega) h1505
  exact part1555 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _ _
  exact interval n (by omega) hh
