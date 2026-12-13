import OMAReductions.R_oeis_a352991_R1

/-!
# OEIS A352991, step H2 of R1 (odd prime exponents): the whole known tail of N

Notation as in R1: N is the concatenation of the rotation by r of 1, 2, ..., m, and x is its last
block (x = m when r = 0, else x = r). The rotation puts the blocks r+1, ..., m first and 1, ..., r
last, so N always ends with the full concatenation T = 123...x.

Proved here: N agrees with T on all the digits of T (N mod 10^k = T, k the number of digits of T).
So if N is a p-th power, some p-th power ends with the digits of T. This new condition is added to
the hypotheses of the parent step (which keep all their old conditions), and the step is split by
the exponent, where the condition bites very differently. By computer (m up to 3000, all r), of the
cases left by the parent step the new condition removes about 10 percent for cubes, 84 percent
for fifth powers (a fifth power prime to 10 is 1, 7, 18 or 24 mod 25) and 21 percent for
seventh powers.
-/

namespace OMA.R_oeis_a352991_R1_H2_R1

/-- Cubes. -/
def H1 : Prop :=
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 3 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 3

/-- Fifth powers. -/
def H2 : Prop :=
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5

/-- Prime exponents at least 7. -/
def H3 : Prop :=
  ∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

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

lemma prime_cases (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
  have h2le := hp.two_le
  by_contra hc
  have : p = 4 ∨ p = 6 := by omega
  rcases this with e | e <;> subst e <;> norm_num at hp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a352991_R1.H2 := by
  intro h1 h2 h3 m r x b p hm hr hx hp hp2 h9 hA hB hC hN
  have ht := tail_rot m r hr p b hN
  rw [← hx] at ht
  rcases prime_cases p hp hp2 with e | e | e
  · subst e
    exact h1 m r x b hm hr hx h9 hA hB hC ⟨b, ht⟩ hN
  · subst e
    exact h2 m r x b hm hr hx h9 hA hB hC ⟨b, ht⟩ hN
  · exact h3 m r x b p hm hr hx hp e h9 hA hB hC ⟨b, ht⟩ hN

end OMA.R_oeis_a352991_R1_H2_R1
