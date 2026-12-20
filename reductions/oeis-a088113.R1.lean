import OMAStatements.S_oeis_a088113

-- Credit: @TheBeems
-- Fixed-depth endpoint obstruction: desk #1963421. Use whole-digit moments.
namespace OMA.R_oeis_a088113_R1

open OMA.S_oeis_a088113

private theorem diagonal (xs : List ℕ) :
    (List.zipWith Nat.mul xs xs).sum = (xs.map (fun d => d * d)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipWith, List.map_cons, List.sum_cons, ih]
    <;> rfl

-- A one-point lower bound on the second moment.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    24 * (Nat.digits 10 (a n)).length ≤
      ((Nat.digits 10 (a n)).map (fun d => d * d)).sum

-- A two-point upper bound for reflection about the middle.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (List.zipWith Nat.mul (Nat.digits 10 (a n)) (Nat.digits 10 (a n)).reverse).sum <
      24 * (Nat.digits 10 (a n)).length

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088113.main := by
  intro h1 h2
  obtain ⟨L, hl⟩ := h1
  obtain ⟨R, hr⟩ := h2
  change Set.Finite {n : ℕ | 1 ≤ n ∧ IsPalindrome10 (a n)}
  apply (Set.finite_Iio (L + R)).subset
  intro n hn
  change n < L + R
  by_contra! h
  have he : (Nat.digits 10 (a n)).reverse = Nat.digits 10 (a n) := hn.2
  have hu := hr n (by omega)
  rw [he, diagonal] at hu
  exact (not_lt_of_ge (hl n (by omega))) hu

end OMA.R_oeis_a088113_R1
