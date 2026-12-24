import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
  ∃ d : ℕ, 0 < d ∧ d < n ∧ d % 2 ≠ n % 2 ∧ (n^2 - d).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n ∧ d % 2 ≠ n % 2) && primeOK 452 (n^2 - d)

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
  [5,10,27,2,7,18,11,20,11,2,7,8,3,14,5,6,5,2,21,10,3,2,
   5,32,5,2,17,12,19,12,5,2,5,8,5,6,5,44,3,2,7,6,3,14,
   23,6,5,20,11,14,3,6,5,2,3,8,3,12,11,2,5,8,17,6,7,2,
   3,10,3,18,5,2,17,26,5,8,7,8,11,2,5,2,5,6,5,2,11,2,
   7,8,15,20,23,8,7,2,11,10,3,12]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part152 (n : ℕ) (lo : 152 ≤ n) (hi : n ≤ 251) : Row n :=
  checked data152 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data252 : List ℕ :=
  [5,2,3,14,15,2,11,2,11,8,5,6,5,2,3,2,3,8,7,8,11,2,
   35,6,13,12,5,2,33,20,31,12,5,2,23,8,5,24,11,8,5,2,13,12,
   3,32,3,2,11,2,5,2,3,24,7,20,15,2,3,18,17,2,23,2,17,6,
   5,12,3,34,3,2,5,6,3,8,3,8,7,14,3,8,17,2,19,2,15,8,
   3,2,5,6,39,52,15,8,23,12,3,10]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part252 (n : ℕ) (lo : 252 ≤ n) (hi : n ≤ 351) : Row n :=
  checked data252 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data352 : List ℕ :=
  [17,8,5,2,3,2,5,2,7,14,3,10,5,12,7,6,15,22,3,2,11,6,
   5,8,5,6,11,12,17,22,21,6,5,18,5,2,11,18,7,2,15,10,5,6,
   17,30,11,2,21,12,5,18,5,2,5,32,7,12,11,8,11,12,13,2,3,22,
   3,18,11,2,15,8,27,2,17,20,17,2,21,8,5,12,5,2,3,48,7,24,
   3,2,5,2,13,8,15,2,5,2,7,8]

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

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hh
  obtain ⟨d, hd, hu, hmod, hp⟩ := interval n (by omega) hh
  have he : n*(n-1) + n = n^2 := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _), pow_two]
  exact ⟨n^2-d,hp,by omega,by rw [← pow_two]; omega⟩
