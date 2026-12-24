import OMAReductions.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1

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

private def data2801 : List ℕ :=
  [2,5,1,2,2,7,6,9,7,2,9,6,3,1,1,9,7,1,3,4,4,15,10,3,5,9,4,3,1,1,
   9,1,3,5,4,3,2,1,7,2,5,1,8,3,3,2,2,1,12,7,3,2,6,10,3,3,7,3,1,13]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2801 (n : ℕ) (lo : 2801 ≤ n) (hi : n ≤ 2860) : Row n :=
  checked data2801 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2861 : List ℕ :=
  [5,5,6,3,2,9,2,19,3,2,8,1,20,1,3,3,2,3,3,2,7,2,6,10,2,7,1,6,5,10,
   3,4,9,3,5,4,36,1,1,2,2,9,5,1,1,8,12,1,8,9,7,2,9,1,2,5,6,8,1,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2861 (n : ℕ) (lo : 2861 ≤ n) (hi : n ≤ 2920) : Row n :=
  checked data2861 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2921 : List ℕ :=
  [2,1,4,3,1,4,2,11,1,5,9,10,5,2,3,12,2,3,6,3,4,2,3,1,2,3,1,6,2,1,
   2,6,1,2,1,4,5,1,3,3,2,6,9,3,4,3,5,3,2,2,9,5,3,1,2,8,1,5,2,4]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2921 (n : ℕ) (lo : 2921 ≤ n) (hi : n ≤ 2980) : Row n :=
  checked data2921 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2981 : List ℕ :=
  [5,2,1,2,1,4,17,1,3,6,2,1,15,7,1,5,2,3,2,2,3,5,3,15,3,2,6,3,1,1,
   8,1,6,2,2,7,2,1,3,3,2,4,3,1,1,3,1,1,11,4,3,17,5,6,2,3,1,3,1,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2981 (n : ℕ) (lo : 2981 ≤ n) (hi : n ≤ 3040) : Row n :=
  checked data2981 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data3041 : List ℕ :=
  [2,2,10,3,3,13,14,5,1,5,4,9,3,7,10,5,5,3,2,1,15,9,1,7,3,3,1,15,1,1,
   9,1,3,2,1,3,6,5,6,8,3,1,3,5,3,15,2,3,5,6,18,6,1,1,8,4,9,5,2,1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part3041 (n : ℕ) (lo : 3041 ≤ n) (hi : n ≤ 3100) : Row n :=
  checked data3041 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem interval (n : ℕ) (lo : 2801 ≤ n) (hi : n ≤ 3100) : Row n := by
  by_cases h2801 : n ≤ 2860
  · exact part2801 n (by omega) h2801
  by_cases h2861 : n ≤ 2920
  · exact part2861 n (by omega) h2861
  by_cases h2921 : n ≤ 2980
  · exact part2921 n (by omega) h2921
  by_cases h2981 : n ≤ 3040
  · exact part2981 n (by omega) h2981
  exact part3041 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA34694_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh

