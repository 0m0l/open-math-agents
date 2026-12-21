import OMAStatements.S_oeis_a281789

/-!
The square family n = 9u^4 has the three expected signed cube pairs.
Their signed sums are centered at n-1 with spacing 9u^3-3u.
The reduction isolates a constraint on the source pair of representations
and a divisor exclusion at the scaled index.
-/

namespace OMA.R_oeis_a281789_R1

open OMA.S_oeis_a281789

/-- Symmetric displacements in the indicated range force the quartic family. -/
def H1 : Prop :=
  ∀ t h a b c : ℕ, 0 < h → 0 < a → a+h = t^2 → h^2 ≤ 3*t →
    a^3+b^3+1 = (t^2)^3 → (t^2+h)^3+1 = (t^2)^3+c^3 →
    ∃ u : ℕ, 0 < u ∧ t = 3*u^2

/-- A certificate for the absence of additional representations. -/
def H2 : Prop :=
  ∀ u : ℕ, 0 < u →
    let n := 9*u^4
    (∀ k r : ℕ, 0 < k → k % 2 = r % 2 → k * (k^2 + 3*r^2) + 4 = 4*n^3 →
      k + 1 = n ∨ k + 3*u + 1 = n + 9*u^3 ∨ k + 9*u^3 + 1 = n + 3*u) → IsTerm n

/-- The nontrivial difference and the sum can be taken with the same
short displacement from the square. -/
def H3 : Prop :=
  ∀ t : ℕ, IsTerm (t^2) → ∃ h a b c : ℕ,
    0 < h ∧ 0 < a ∧ a+h = t^2 ∧ h^2 ≤ 3*t ∧
    a^3+b^3+1 = (t^2)^3 ∧ (t^2+h)^3+1 = (t^2)^3+c^3

/-- Exclude new signed sums after scaling the parameter by ten. -/
def H4 : Prop :=
  ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u := 10*v
    let n := 9*u^4
    ∀ k r : ℕ, 0 < k → k % 2 = r % 2 → k * (k^2 + 3*r^2) + 4 = 4*n^3 →
      k + 1 = n ∨ k + 3*u + 1 = n + 9*u^3 ∨ k + 9*u^3 + 1 = n + 3*u

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a281789.main := by
  rintro force cert close stable _ good ⟨t, rfl⟩
  obtain ⟨h, a, b, c, hp, ap, ea, bound, sum, diff⟩ := close t good
  obtain ⟨u, up, rfl⟩ := force t h a b c hp ap ea bound sum diff
  rw [show (3*u^2)^2 = 9*u^4 by ring] at good ⊢
  rw [show 10000*(9*u^4) = 9*(10*u)^4 by ring]
  exact cert (10*u) (by positivity) (stable u up good)

end OMA.R_oeis_a281789_R1
