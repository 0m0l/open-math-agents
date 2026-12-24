import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1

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
  ∃ k < 4 * n, (4 * n * k + 1).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < 4*n) && primeOK 2000 (4*n*d+1)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, h.1.2, primeOK_sound h.2⟩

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

private def data3651 : List ℕ :=
  [2,6,5,6,1,5,1,1,5,7,3,2,1,1,6,4,1,3,3,3,3,6,
   9,3,2,7,12,1,1,6,4,4,9,1,1,5,7,1,3,3,3,2,9,6,
   6,2,6,5,1,6,5,4,1,2,1,7,6,3,6,5,3,4,6,6,4,8,
   1,3,2,2,12,5,10,1,3,4,6,5,2,6,3,1,3,2,2,10,6,4,
   1,2,3,1,3,8,4,3,5,10,6,6]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part3651 (n : ℕ) (lo : 3651 ≤ n) (hi : n ≤ 3750) : Row n :=
  checked data3651 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data3751 : List ℕ :=
  [3,5,1,1,3,8,12,5,5,3,2,2,1,2,1,4,2,1,1,2,2,4,
   8,3,1,5,5,3,6,1,4,5,6,1,6,3,1,15,2,1,5,6,1,17,
   3,3,5,1,3,5,3,6,8,1,7,2,4,1,8,1,9,2,3,15,8,2,
   1,3,1,3,3,1,4,2,6,9,5,1,3,6,2,1,15,11,3,2,1,4,
   2,1,3,11,1,1,3,3,4,5,6,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part3751 (n : ℕ) (lo : 3751 ≤ n) (hi : n ≤ 3850) : Row n :=
  checked data3751 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data3851 : List ℕ :=
  [2,2,1,5,2,3,5,4,3,2,7,9,5,6,1,9,2,1,6,3,10,2,
   1,1,6,4,7,8,2,4,3,5,4,5,1,3,11,5,6,2,7,1,8,2,
   1,8,2,6,2,1,4,5,8,7,3,2,1,9,7,1,3,1,3,6,1,3,
   2,3,6,3,7,4,6,2,4,24,5,3,3,3,4,21,1,1,2,2,1,6,
   2,1,3,4,1,15,5,3,5,8,1,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part3851 (n : ℕ) (lo : 3851 ≤ n) (hi : n ≤ 3950) : Row n :=
  checked data3851 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 3651 ≤ n) (hi : n ≤ 3950) : Row n := by
  by_cases h3651 : n ≤ 3750
  · exact part3651 n (by omega) h3651
  by_cases h3751 : n ≤ 3850
  · exact part3751 n (by omega) h3751
  exact part3851 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
