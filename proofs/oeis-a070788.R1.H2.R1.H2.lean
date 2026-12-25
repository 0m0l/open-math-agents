import OMAReductions.R_oeis_a070788_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Symmetry resolves the ambiguity due to decimal carries.
private lemma double_digit_bound (a : List ℕ) (ha : ∀ x ∈ a, x ≤ 18) :
    Nat.ofDigits 10 a + 2 ≤ 2 * 10 ^ a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := ha x List.mem_cons_self
    have h := ih (fun y hy => ha y (List.mem_cons_of_mem x hy))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

/-- If the first digit differs, the difference is at least ten by the units
    place. At the opposite end this exceeds the entire interior contribution. -/
private lemma outer_le {x y u v p : ℕ} (hv : v + 2 ≤ 2 * p)
    (he : x + 10 * (u + p * x) = y + 10 * (v + p * y)) : x ≤ y := by
  by_contra h
  have hgap : y + 10 ≤ x := by omega
  have hp := Nat.mul_le_mul_left p hgap
  rw [Nat.mul_add] at hp
  omega

theorem OMA.solution : OMA.R_oeis_a070788_R1_H2_R1.H2 := by
  intro a b hlen ha hb da db he
  replace ha := List.Palindrome.of_reverse_eq ha
  replace hb := List.Palindrome.of_reverse_eq hb
  induction ha generalizing b with
  | nil => simpa using hlen.symm
  | singleton x =>
    cases hb with
    | nil => simp at hlen
    | singleton y => simpa using he
    | cons_concat y pb => simp at hlen
  | @cons_concat x a pa ih =>
    cases hb with
    | nil => simp at hlen
    | singleton y => simp at hlen
    | @cons_concat y b pb =>
      have hlen' : a.length = b.length := by simpa using hlen
      have da' : ∀ z ∈ a, z ≤ 18 :=
        fun z hz => da z (List.mem_cons_of_mem x (List.mem_append_left _ hz))
      have db' : ∀ z ∈ b, z ≤ 18 :=
        fun z hz => db z (List.mem_cons_of_mem y (List.mem_append_left _ hz))
      simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero, add_zero, hlen'] at he
      have had := double_digit_bound a da'
      rw [hlen'] at had
      have hxy := le_antisymm (outer_le (double_digit_bound b db') he) (outer_le had he.symm)
      subst y
      have hab : a = b := ih b hlen' da' db' (by omega) pb
      rw [hab]
