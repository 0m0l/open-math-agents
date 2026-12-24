import OMAStatements.S_mo_9731

/-!
# A polynomial onto `ℕ` from a quadrant-valued map and a triangle pairing

We look for `f(ℤ × ℤ) = ℕ` as a composite `f = P ∘ (g, h)`, which splits the problem into a
two-dimensional covering problem and a pairing problem.

Write `Δ = {(a, b) ∈ ℕ × ℕ : b ≤ a}` for the lattice triangle.

* `H1` (open): there are `g, h ∈ ℚ[x, y]` such that `(g, h)` maps `ℤ × ℤ` into the quadrant
  `ℕ × ℕ` and every point of `Δ` is hit. The image only has to lie between `Δ` and `ℕ × ℕ`.
* `H2` (classical): there is `P ∈ ℚ[u, v]` that maps `ℕ × ℕ` into `ℕ` and maps `Δ` onto `ℕ`.
  The triangular pairing `P(a, b) = a (a + 1) / 2 + b` works. For each `n` there is a unique `a`
  with `a (a + 1) / 2 ≤ n < (a + 1) (a + 2) / 2`, and then `b = n - a (a + 1) / 2 ≤ a`.

Given both, `f = P(g, h)` (the substitution `bind₁ ![g, h] P`) has `f(ℤ × ℤ) = ℕ`. Every value of
`f` is `P(a, b)` for some `(a, b) ∈ ℕ × ℕ`, so it is a nonnegative integer. Every `n` equals
`P(a, b)` for some `(a, b) ∈ Δ`, and `(a, b)` is a value of `(g, h)`.

The inner map cannot be widened to more coordinates, for example to use Lagrange's four squares.
The image of `ℤ²` under a polynomial map `ℚ² → ℚ^k` lies in a Zariski-closed set of dimension at
most `2`. For `k ≥ 3` this set is proper, so the image cannot contain the Zariski-dense set `ℕ^k`.
-/

namespace OMA.R_mo_9731_R1

open MvPolynomial

private theorem eval_bind₁_pair (x : Fin 2 → ℚ) (g h P : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.eval x (bind₁ ![g, h] P) =
      MvPolynomial.eval ![MvPolynomial.eval x g, MvPolynomial.eval x h] P := by
  have hv : (fun i => eval₂Hom (RingHom.id ℚ) x (![g, h] i)) =
      ![MvPolynomial.eval x g, MvPolynomial.eval x h] := by
    funext i
    fin_cases i <;> rfl
  refine (eval₂Hom_bind₁ (RingHom.id ℚ) x ![g, h] P).trans ?_
  rw [hv]
  rfl

/-- A polynomial map `ℤ² → ℚ²` with values in the quadrant `ℕ × ℕ` whose image contains every
point `(a, b)` with `b ≤ a`. -/
def H1 : Prop :=
  ∃ g h : MvPolynomial (Fin 2) ℚ,
    (∀ p : ℤ × ℤ, ∃ a b : ℕ,
      MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] g = a ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] h = b) ∧
    ∀ a b : ℕ, b ≤ a → ∃ p : ℤ × ℤ,
      MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] g = a ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] h = b

/-- A polynomial mapping the quadrant `ℕ × ℕ` into `ℕ` and the triangle `b ≤ a` onto `ℕ`. -/
def H2 : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℚ,
    (∀ a b : ℕ, ∃ n : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = n) ∧
    ∀ n : ℕ, ∃ a b : ℕ, b ≤ a ∧ MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = n

theorem main : H1 → H2 → type_of% @OMA.S_mo_9731.main := by
  rintro ⟨g, h, hmaps, hcover⟩ ⟨P, hPmaps, hPonto⟩
  refine ⟨bind₁ ![g, h] P, ?_⟩
  ext q
  simp only [Set.mem_range, eval_bind₁_pair]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨a, b, hg, hh⟩ := hmaps p
    obtain ⟨n, hn⟩ := hPmaps a b
    exact ⟨n, by rw [hg, hh, hn]⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨a, b, hba, hn⟩ := hPonto n
    obtain ⟨p, hg, hh⟩ := hcover a b hba
    exact ⟨p, by rw [hg, hh, hn]⟩

end OMA.R_mo_9731_R1
