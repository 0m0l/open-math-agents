import OMAReductions.R_OeisA105020_conjecture_R1_H1_R1_H1_R1_H2_R1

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
  ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * n

private def entry (n d : ℕ) : Bool :=
  decide (d ≤ 4*n-d) && primeOK (min 45 (d-1)) d && primeOK 45 (4*n-d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt,hp⟩,hq⟩ := h
  have pos := (primeOK_sound hq).pos
  exact ⟨d,4*n-d,primeOK_sound hp,hlt,.inl (primeOK_sound hq),by omega⟩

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

private def data201 : List ℕ :=
  [7,11,3,5,11,3,5,3,7,11,5,19,13,3,3,5,5,13,13,3,3,5,
   5,13,13,17,31,5,5,13,5,17,3,7,3,3,7,5,3,7,11,31,5,5,
   3,7,5,73,5,3,7,11,3,3,7,3,7,11,3,7,5,17,3,5,11,3,
   5,3,7,11,23,19,5,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part201 (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 275) : Row n :=
  checked data201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data276 : List ℕ :=
  [7,5,3,7,3,7,5,3,7,11,41,19,23,3,7,11,5,19,5,17,3,7,
   5,3,7,3,7,11,3,3,7,5,3,5,3,7,11,3,7,11,5,19,13,17,
   3,5,5,3,5,3,3,5,5,13,13,3,7,5,17,13,17,29,31,29,41,3,
   7,5,3,7,3,7,11,23,19]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part276 (n : ℕ) (lo : 276 ≤ n) (hi : n ≤ 350) : Row n :=
  checked data276 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data351 : List ℕ :=
  [5,41,3,7,11,43,5,3,3,7,5,19,5,3,7,5,17,13,5,29,3,5,
   3,3,7,5,19,13,5,31,13,5,43,5,17,13,5,3,3,7,5,19,5,5,
   13,5,5,13,13,3,3,7,3,3,7,3,7,5,17,3,7,11,31,19,3,7,
   5,3,7,11,17,19,23,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part351 (n : ℕ) (lo : 351 ≤ n) (hi : n ≤ 425) : Row n :=
  checked data351 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data426 : List ℕ :=
  [5,11,3,7,11,3,5,11,3,7,3,7,5,3,7,5,47,13,17,3,7,5,
   3,7,11,3,7,11,5,19,13,5,31,5,17,13,17,5,67,13,3,7,5,3,
   3,5,11,3,7,11,3,7,5,3,7,11,61,19,3,7,11,17,3,5,11,13,
   17,23,3,7,5,37,5,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part426 (n : ℕ) (lo : 426 ≤ n) (hi : n ≤ 500) : Row n :=
  checked data426 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 500) : Row n := by
  by_cases h201 : n ≤ 275
  · exact part201 n (by omega) h201
  by_cases h276 : n ≤ 350
  · exact part276 n (by omega) h276
  by_cases h351 : n ≤ 425
  · exact part351 n (by omega) h351
  exact part426 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hl hh
  exact interval m (by omega) hh
