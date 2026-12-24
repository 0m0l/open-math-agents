import OMAReductions.R_oeis_a352991_R1

/-!
# OEIS A352991, step H1 of R1 (squares): the whole known tail of N

Notation as in R1: N is the concatenation of the rotation by r of 1, 2, ..., m, and x is its last
block (x = m when r = 0, else x = r). The rotation puts the blocks r+1, ..., m first and 1, ..., r
last, so N always ends with the full concatenation T = 123...x (when r = 0, N is T itself).

Proved here: N agrees with T on all the digits of T, that is N mod 10^k = T where k is the number
of digits of T. So if N is a square, some square ends with the digits of T. This new condition is
added to the hypotheses of the parent step (which keep all their old conditions); it contains the
2-adic and 5-adic information of the whole tail, not just of the last block.
By computer (m up to 3000, all r): of the cases left by the parent step, about 68 percent fail the
new condition; among the last blocks x up to 3000 only 208 pass it (1, 6, 41, 49, 81, 89, ...).

The step is split into the identity rotation (N = 123...m, one parameter) and the proper
rotations (r at least 1, where x = r).
-/

namespace OMA.R_oeis_a352991_R1_H1_R1

/-- No rotation: 123...m is not a square (when some square ends with its digits). -/
def H1 : Prop :=
  ∀ m b : ℕ, 2 ≤ m → m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ m → m % 4 ∈ [0, 1] ∧ m % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24]) →
    (m < 10 → m ∈ [1, 6, 9]) →
    (∃ c : ℕ, c ^ 2 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 m))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 m)) →
    OMA.S_oeis_a352991.concat (List.range' 1 m) ≠ b ^ 2

/-- Proper rotations, r at least 1: N ends with 123...r. -/
def H2 : Prop :=
  ∀ m r b : ℕ, 2 ≤ m → 1 ≤ r → r < m → m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ r → r % 4 ∈ [0, 1] ∧ r % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24]) →
    (r < 10 → r ∈ [1, 6, 9]) →
    (∃ c : ℕ, c ^ 2 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 r))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 r)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 2

/-- Concatenating a list after a prefix: the suffix gives the low digits. -/
lemma concat_append (l L : List ℕ) :
    OMA.S_oeis_a352991.concat (l ++ L) =
      OMA.S_oeis_a352991.concat L +
        10 ^ (L.reverse.flatMap (Nat.digits 10)).length * OMA.S_oeis_a352991.concat l := by
  simp [OMA.S_oeis_a352991.concat, List.reverse_append, Nat.ofDigits_append]

lemma concat_lt (L : List ℕ) :
    OMA.S_oeis_a352991.concat L < 10 ^ (L.reverse.flatMap (Nat.digits 10)).length := by
  unfold OMA.S_oeis_a352991.concat
  apply Nat.ofDigits_lt_base_pow_length (by norm_num)
  intro d hd
  simp only [List.mem_flatMap] at hd
  obtain ⟨a, _, ha⟩ := hd
  exact Nat.digits_lt_base (by norm_num) ha

/-- The whole tail: N agrees with the concatenation of its last blocks on as many digits as
that concatenation has. -/
lemma tail_eq (l L : List ℕ) :
    OMA.S_oeis_a352991.concat (l ++ L) %
        10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat L)).length =
      OMA.S_oeis_a352991.concat L := by
  rw [concat_append]
  have hK : (Nat.digits 10 (OMA.S_oeis_a352991.concat L)).length ≤
      (L.reverse.flatMap (Nat.digits 10)).length :=
    (Nat.digits_length_le_iff (by norm_num) _).2 (concat_lt L)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hK
  rw [he, pow_add, mul_assoc, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by norm_num))]

/-- The rotated list ends with 1, 2, ..., x. -/
lemma tail_rot (m r : ℕ) (hr : r < m) (e : ℕ) (b : ℕ)
    (hN : OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) = b ^ e) :
    b ^ e % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat
        (List.range' 1 (if r = 0 then m else r)))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 (if r = 0 then m else r)) := by
  obtain ⟨l, hl⟩ := OMA.R_oeis_a352991_R1.rot_shape m r hr
  rw [← hN, hl, tail_eq]

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1.H1 := by
  intro h1 h2 m r x b hm hr hx h9 hA hB hN
  have ht := tail_rot m r hr 2 b hN
  by_cases h0 : r = 0
  · subst h0
    simp only [if_pos] at hx ht
    subst x
    rw [List.rotate_zero] at hN
    exact h1 m b hm h9 hA hB ⟨b, ht⟩ hN
  · simp only [if_neg h0] at hx ht
    subst x
    exact h2 m r b hm (by omega) hr h9 hA hB ⟨b, ht⟩ hN

end OMA.R_oeis_a352991_R1_H1_R1
