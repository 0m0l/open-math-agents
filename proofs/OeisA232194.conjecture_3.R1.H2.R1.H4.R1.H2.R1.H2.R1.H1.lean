import OMAReductions.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1_H2_R1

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
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

private def entry (n d : ℕ) : Bool :=
  decide (0 < d ∧ d < n) && primeOK 2951 (n*d+(n-d)) && primeOK 2951 (n*(n-d)+d)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hn⟩,hp⟩,hq⟩ := h
  exact ⟨d,n-d,hd,by omega,by omega,primeOK_sound hp,primeOK_sound hq⟩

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

private def data2651 : List ℕ :=
  [3,1,5,5,2,17,6,13,23,27,23,21,48,23,2,5,26,65,9,11,23,17,5,1,6,71,10,33,20,13,
   8,11,13,3,2,35,11,13,11,9,25,37,9,19,19,9,1,3,5,37,2,17,64,1,17,23,7,23,1,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2651 (n : ℕ) (lo : 2651 ≤ n) (hi : n ≤ 2710) : Row n :=
  checked data2651 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2711 : List ℕ :=
  [17,31,23,45,13,3,15,43,28,23,112,1,3,101,9,21,25,5,33,19,2,21,28,75,12,1,2,3,23,11,
   77,17,23,3,8,17,20,23,14,29,13,11,20,13,2,35,11,73,9,7,5,75,13,29,8,13,10,5,14,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2711 (n : ℕ) (lo : 2711 ≤ n) (hi : n ≤ 2770) : Row n :=
  checked data2711 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2771 : List ℕ :=
  [2,25,5,101,14,5,2,29,25,9,23,31,5,35,6,17,26,59,11,47,3,21,10,5,3,17,55,35,46,11,
   27,181,18,11,19,9,122,23,13,27,7,51,53,5,21,3,62,5,35,11,50,201,20,91,12,19,35,5,1,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2771 (n : ℕ) (lo : 2771 ≤ n) (hi : n ≤ 2830) : Row n :=
  checked data2771 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2831 : List ℕ :=
  [5,61,33,23,29,45,36,95,11,33,7,1,3,65,33,21,40,15,6,47,13,95,23,33,6,95,11,189,26,37,
   6,55,20,35,23,11,26,59,1,39,1,1,3,25,3,23,2,99,8,59,18,101,5,5,39,71,25,65,14,77]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2831 (n : ℕ) (lo : 2831 ≤ n) (hi : n ≤ 2890) : Row n :=
  checked data2831 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data2891 : List ℕ :=
  [5,1,20,5,14,19,2,13,20,3,5,21,9,95,16,5,1,13,30,31,9,27,79,35,6,5,21,83,8,43,
   17,91,9,35,8,1,2,29,13,11,5,25,29,19,2,111,46,35,11,31,13,15,13,39,3,43,11,23,1,7]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part2891 (n : ℕ) (lo : 2891 ≤ n) (hi : n ≤ 2950) : Row n :=
  checked data2891 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem interval (n : ℕ) (lo : 2651 ≤ n) (hi : n ≤ 2950) : Row n := by
  by_cases h2651 : n ≤ 2710
  · exact part2651 n (by omega) h2651
  by_cases h2711 : n ≤ 2770
  · exact part2711 n (by omega) h2711
  by_cases h2771 : n ≤ 2830
  · exact part2771 n (by omega) h2771
  by_cases h2831 : n ≤ 2890
  · exact part2831 n (by omega) h2831
  exact part2891 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh

