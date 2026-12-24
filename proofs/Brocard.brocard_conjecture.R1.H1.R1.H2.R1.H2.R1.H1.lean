import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1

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
  decide (0 < d ∧ d < n ∧ d % 2 ≠ n % 2) && primeOK 964 (n^2 + d)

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

private def data664 : List ℕ :=
  [7,4,5,4,3,8,7,16,17,24,1,2,3,4,7,10,1,2,9,28,11,4,
   1,28,7,16,1,16,7,38,3,6,1,10,7,2,1,16,35,4,1,16,3,4,
   7,6,3,2,19,4,1,12,1,4,15,12,11,22,15,8,13,16,5,30,3,16,
   7,6,25,18,7,8,3,18,7,16,1,8,13,4,7,4,3,8,7,18,1,12,
   3,2,7,4,5,52,33,8,1,12,19,4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part664 (n : ℕ) (lo : 664 ≤ n) (hi : n ≤ 763) : Row n :=
  checked data664 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data764 : List ℕ :=
  [1,26,13,4,5,16,3,8,25,10,11,6,3,2,25,6,1,18,7,8,1,4,
   5,4,3,8,19,16,5,12,15,4,7,40,5,22,7,22,9,28,5,4,3,2,
   7,10,13,22,9,4,21,18,1,12,3,2,39,16,29,4,13,8,1,4,7,36,
   7,22,15,54,5,34,3,2,13,22,13,12,15,14,3,4,11,4,15,28,9,10,
   5,4,13,8,13,22,17,6,1,16,3,22]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part764 (n : ℕ) (lo : 764 ≤ n) (hi : n ≤ 863) : Row n :=
  checked data764 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data864 : List ℕ :=
  [1,24,15,2,3,10,19,30,27,58,3,24,5,18,13,8,27,12,53,4,25,2,
   7,34,5,6,1,8,3,24,23,12,13,2,43,10,13,18,9,2,21,4,1,18,
   13,2,1,28,7,24,3,32,15,18,5,40,1,10,9,24,17,16,37,32,7,6,
   1,16,15,2,13,4,1,28,15,8,13,6,13,12,15,4,1,28,13,6,1,40,
   9,4,5,6,7,2,3,10,1,18,3,4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part864 (n : ℕ) (lo : 864 ≤ n) (hi : n ≤ 963) : Row n :=
  checked data864 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 664 ≤ n) (hi : n ≤ 963) : Row n := by
  by_cases h664 : n ≤ 763
  · exact part664 n (by omega) h664
  by_cases h764 : n ≤ 863
  · exact part764 n (by omega) h764
  exact part864 n (by omega) hi

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh hpar
  obtain ⟨d, hd, hu, hmod, hp⟩ := interval n (by omega) hh
  obtain ⟨m, hm⟩ := hpar
  refine ⟨d/2, by omega, by omega, ?_⟩
  rw [show 2*(d/2) = d by omega]
  exact hp
