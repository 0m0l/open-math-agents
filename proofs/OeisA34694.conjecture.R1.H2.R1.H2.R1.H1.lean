import OMAReductions.R_OeisA34694_conjecture_R1_H2_R1_H2_R1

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
  ∃ k : ℕ, 0 < k ∧ k < 4 * n ∧ Nat.Coprime (4 * n * k + 1) ((4 * n - 1).factorial)

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < 4*n) && primeOK 2000 (4*n*d+1)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hu⟩, hp⟩ := h
  have p := primeOK_sound hp
  refine ⟨d, hd, hu, (Nat.coprime_factorial_iff p.ne_one).mpr ?_⟩
  rw [p.minFac_eq]
  nlinarith [Nat.sub_le (4*n) 1]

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

private def data2501 : List ℕ :=
  [3,1,25,12,5,9,6,3,1,11,2,4,5,2,1,2,1,4,6,2,3,2,
   1,13,2,3,4,8,2,7,2,9,1,11,1,4,2,4,3,6,3,1,3,1,
   1,2,6,1,2,4,7,9,3,3,2,4,7,3,6,4,8,4,1,15,2,4,
   5,1,3,3,3,1,5,2,1,5,4,1,3,1,7,14,1,1,2,3,9,9,
   1,3,8,1,6,2,4,3,5,3,3,6]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2501 (n : ℕ) (lo : 2501 ≤ n) (hi : n ≤ 2600) : Row n :=
  checked data2501 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2601 : List ℕ :=
  [2,12,3,3,4,2,1,1,2,3,3,2,1,1,2,2,7,5,1,7,8,4,
   3,3,1,3,2,1,6,12,3,1,9,10,6,2,4,3,6,2,4,6,5,3,
   3,2,1,8,1,1,12,4,1,3,5,3,14,5,7,5,4,15,3,1,3,8,
   9,4,3,5,4,2,3,3,2,7,1,11,2,7,3,1,1,5,2,3,6,1,
   15,2,2,6,5,5,1,2,1,3,8,2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2601 (n : ℕ) (lo : 2601 ≤ n) (hi : n ≤ 2700) : Row n :=
  checked data2601 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2701 : List ℕ :=
  [3,2,13,10,5,2,4,3,1,9,3,6,1,2,1,4,2,5,6,5,3,1,
   6,10,9,3,1,4,3,2,9,11,3,1,2,3,1,6,1,6,2,2,1,5,
   2,10,2,1,10,5,3,16,3,3,7,3,6,4,2,5,9,15,9,1,3,2,
   1,14,2,9,32,5,1,2,3,4,5,1,1,6,4,9,5,2,6,5,1,3,
   3,1,3,11,1,1,5,2,4,3,1,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2701 (n : ℕ) (lo : 2701 ≤ n) (hi : n ≤ 2800) : Row n :=
  checked data2701 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 2501 ≤ n) (hi : n ≤ 2800) : Row n := by
  by_cases h2501 : n ≤ 2600
  · exact part2501 n (by omega) h2501
  by_cases h2601 : n ≤ 2700
  · exact part2601 n (by omega) h2601
  exact part2701 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
