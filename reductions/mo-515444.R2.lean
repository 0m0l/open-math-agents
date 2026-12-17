import OMAStatements.S_mo_515444

/-!
# The shifted Pascal matrix: the quintic case

Reduction credit: @bigdegenenergy.

At size 5 the determinant is `t^5 - 15t^4 + 65t^3 - 90t^2 + 31t - 1`.
Modulo 2 this is `t^5 + t^4 + t^3 + t + 1`. Its remainders upon
 division by `t`, `t+1`, and `t^2+t+1` are respectively `1`, `1`, and
`t+1`. A reducible quintic over a field has an irreducible factor of degree
at most two, and these divisors exhaust those possibilities over F₂. Monicity
and Gauss's lemma then give irreducibility over ℚ in this case.
-/

namespace OMA.R_mo_515444_R2

/-- The size-five characteristic polynomial is irreducible over ℚ. -/
def H1 : Prop :=
  Irreducible (OMA.S_mo_515444.shiftedPascal 5).charpoly

/-- The complementary assertion for positive sizes other than five. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 → Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly

theorem main : H1 → H2 → type_of% @OMA.S_mo_515444.main := by
  intro h1 h2 n hn
  by_cases h : n = 5
  · subst n
    exact h1
  · exact h2 n hn h

end OMA.R_mo_515444_R2
