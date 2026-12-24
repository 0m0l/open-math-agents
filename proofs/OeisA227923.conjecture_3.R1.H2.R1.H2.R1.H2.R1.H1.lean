import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1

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
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ 0 < n-d) &&
    primeOK (min 240 ((6*d-1)-1)) (6*d-1) && primeOK (min 240 ((12*d-1)-1)) (12*d-1) &&
    primeOK (min 240 ((6*(n-d)+1)-1)) (6*(n-d)+1) && primeOK (min 240 ((6*(n-d)+5)-1)) (6*(n-d)+5)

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

private def data4151 : List ℕ :=
  [60,74,135,1,2,15,4,5,32,7,70,1,2,322,4,5,14,7,42,9,30,19,
   1,2,14,4,5,175,7,19,9,29,22,247,32,14,1,2,172,4,5,39,7,22,
   9,399,70,107,72,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4151 (n : ℕ) (lo : 4151 ≤ n) (hi : n ≤ 4200) : Row n :=
  checked data4151 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data4201 : List ℕ :=
  [15,30,42,32,19,184,204,1,2,49,4,5,60,7,29,9,260,1,2,242,4,5,
   70,1,2,9,4,5,22,7,14,9,47,107,49,19,14,15,22,99,114,19,1,2,
   22,4,5,107,7,109]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4201 (n : ℕ) (lo : 4201 ≤ n) (hi : n ≤ 4250) : Row n :=
  checked data4201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data4251 : List ℕ :=
  [9,29,30,47,32,14,1,2,42,4,5,39,7,1,2,49,4,5,247,7,15,9,
   120,1,2,135,4,5,72,7,39,9,60,42,22,30,14,15,47,357,49,19,30,1,
   2,40,4,5,82,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4251 (n : ℕ) (lo : 4251 ≤ n) (hi : n ≤ 4300) : Row n :=
  checked data4251 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data4301 : List ℕ :=
  [260,9,30,627,32,99,14,15,917,47,170,19,40,72,22,60,110,240,302,47,114,29,
   30,1,2,70,4,5,392,7,114,9,40,1,2,175,1,2,317,4,5,9,7,127,
   9,205,14,15,107,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4301 (n : ℕ) (lo : 4301 ≤ n) (hi : n ≤ 4350) : Row n :=
  checked data4301 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data4351 : List ℕ :=
  [15,1,2,637,4,5,204,7,152,9,175,29,30,652,14,15,74,32,127,19,400,39,
   22,247,39,40,114,1,2,29,4,5,1,2,49,4,1,2,7,4,5,15,7,152,
   9,14,15,47,22,14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4351 (n : ℕ) (lo : 4351 ≤ n) (hi : n ≤ 4400) : Row n :=
  checked data4351 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data4401 : List ℕ :=
  [15,109,70,22,19,29,30,22,32,74,29,30,120,32,29,30,1,2,42,4,5,40,
   7,42,9,40,1,2,47,4,5,99,7,637,9,85,60,22,267,14,15,60,107,317,
   19,30,70,1,2,99]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part4401 (n : ℕ) (lo : 4401 ≤ n) (hi : n ≤ 4450) : Row n :=
  checked data4401 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 4151 ≤ n) (hi : n ≤ 4450) : Row n := by
  by_cases h4151 : n ≤ 4200
  · exact part4151 n (by omega) h4151
  by_cases h4201 : n ≤ 4250
  · exact part4201 n (by omega) h4201
  by_cases h4251 : n ≤ 4300
  · exact part4251 n (by omega) h4251
  by_cases h4301 : n ≤ 4350
  · exact part4301 n (by omega) h4301
  by_cases h4351 : n ≤ 4400
  · exact part4351 n (by omega) h4351
  exact part4401 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _
  exact interval n (by omega) hh
