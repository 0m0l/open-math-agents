import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
  ∃ d : ℕ, 0 < d ∧ d < n ∧ d % 2 ≠ n % 2 ∧ (n^2 + d).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n ∧ d % 2 ≠ n % 2) && primeOK 452 (n^2 + d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, h.1.1, h.1.2.1, h.1.2.2, primeOK_sound h.2⟩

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

private def data152 : List ℕ :=
  [13,8,3,4,1,10,3,20,1,10,5,4,7,14,25,4,5,10,1,2,3,18,
   17,6,1,4,3,10,1,10,25,4,1,6,7,12,9,8,7,12,7,4,7,14,
   15,12,5,6,9,22,9,4,1,18,1,4,7,10,1,10,9,8,21,4,7,4,
   3,2,7,6,13,10,1,2,33,10,7,12,1,16,7,4,11,4,1,2,15,10,
   1,18,3,2,3,4,5,18,3,2,1,28]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part152 (n : ℕ) (lo : 152 ≤ n) (hi : n ≤ 251) : Row n :=
  checked data152 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data252 : List ℕ :=
  [17,4,37,2,1,18,5,22,1,20,15,22,1,4,13,4,13,6,1,12,15,2,
   3,4,31,4,7,8,1,16,7,18,1,8,3,4,19,16,21,10,33,4,5,12,
   7,2,3,12,1,16,25,2,3,22,1,4,9,2,37,10,23,4,1,8,3,4,
   17,10,7,2,3,18,11,24,1,8,15,6,7,6,9,10,21,12,5,22,15,20,
   1,12,5,10,7,2,7,4,19,42,1,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part252 (n : ℕ) (lo : 252 ≤ n) (hi : n ≤ 351) : Row n :=
  checked data252 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data352 : List ℕ :=
  [7,24,13,6,3,4,9,22,7,16,15,2,3,16,7,10,3,2,43,12,5,4,
   7,2,21,22,13,10,7,16,7,12,1,4,1,2,7,16,11,16,25,10,15,16,
   1,18,3,8,1,6,7,4,7,14,1,4,7,28,9,16,7,10,5,18,3,2,
   13,12,1,16,7,2,3,4,23,4,7,2,1,6,5,18,3,4,1,10,17,16,
   1,2,25,22,1,6,13,2,9,10,19,16]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part352 (n : ℕ) (lo : 352 ≤ n) (hi : n ≤ 451) : Row n :=
  checked data352 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 152 ≤ n) (hi : n ≤ 451) : Row n := by
  by_cases h152 : n ≤ 251
  · exact part152 n (by omega) h152
  by_cases h252 : n ≤ 351
  · exact part252 n (by omega) h252
  exact part352 n (by omega) hi

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  obtain ⟨d, hd, hu, hmod, hp⟩ := interval n (by omega) hh
  exact ⟨n^2+d,hp,by nlinarith,by nlinarith⟩
