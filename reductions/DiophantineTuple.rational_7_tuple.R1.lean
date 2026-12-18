import FormalConjectures.Wikipedia.DiophantineTuple

-- Reduction DiophantineTuple.rational_7_tuple.R1 of Diophantine $m$-tuples — rational 7 tuple
-- Credit: @green-notes
-- Eliminates one element via a = m/d^2 and x_i = (u_i^2 - d^2)/m so that all six products a * x_i + 1 = (u_i/d)^2 are squares automatically, reducing the 21-equation rational 7-tuple problem to a 15-equation integer Diophantine system via H1 (Finset ℚ assembly) and H2 (integer-to-rational parametrization).

namespace OMA.R_DiophantineTuple_rational_7_tuple_R1

def H1 : Prop :=
  ∀ (a : ℚ) (x : Fin 6 → ℚ),
    a ≠ 0 →
    (∀ i, x i ≠ 0) →
    (∀ i, x i ≠ a) →
    (∀ i j, i ≠ j → x i ≠ x j) →
    (∀ i, IsSquare (a * x i + 1)) →
    (∀ i j, i < j → IsSquare (x i * x j + 1)) →
    ∃ t : Finset ℚ, DiophantineTuple.IsRationalDiophantineTuple t ∧ t.card = 7

def H2 : Prop :=
  ∀ (d m : ℤ) (u : Fin 6 → ℤ),
    d ≠ 0 →
    m ≠ 0 →
    (∀ i, u i ^ 2 ≠ d ^ 2) →
    (∀ i, d ^ 2 * (u i ^ 2 - d ^ 2) ≠ m ^ 2) →
    (∀ i j, i ≠ j → u i ^ 2 ≠ u j ^ 2) →
    (∀ i j, i < j → ∃ z : ℤ, (u i ^ 2 - d ^ 2) * (u j ^ 2 - d ^ 2) + m ^ 2 = z ^ 2) →
    ∃ (a : ℚ) (x : Fin 6 → ℚ),
      a ≠ 0 ∧
      (∀ i, x i ≠ 0) ∧
      (∀ i, x i ≠ a) ∧
      (∀ i j, i ≠ j → x i ≠ x j) ∧
      (∀ i, IsSquare (a * x i + 1)) ∧
      (∀ i j, i < j → IsSquare (x i * x j + 1))

def H3 : Prop :=
  ∃ (d m : ℤ) (u : Fin 6 → ℤ),
    d ≠ 0 ∧
    m ≠ 0 ∧
    (∀ i, u i ^ 2 ≠ d ^ 2) ∧
    (∀ i, d ^ 2 * (u i ^ 2 - d ^ 2) ≠ m ^ 2) ∧
    (∀ i j, i ≠ j → u i ^ 2 ≠ u j ^ 2) ∧
    (∀ i j, i < j → ∃ z : ℤ, (u i ^ 2 - d ^ 2) * (u j ^ 2 - d ^ 2) + m ^ 2 = z ^ 2)

theorem main : H1 → H2 → H3 → type_of% @DiophantineTuple.rational_7_tuple := by
  rintro h1 h2 ⟨d, m, u, hd, hm, hu1, hu2, hu3, hsq⟩
  obtain ⟨a, x, ha0, hx0, hxa, hxinj, hax, hxx⟩ := h2 d m u hd hm hu1 hu2 hu3 hsq
  exact h1 a x ha0 hx0 hxa hxinj hax hxx

end OMA.R_DiophantineTuple_rational_7_tuple_R1
