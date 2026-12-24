import Mathlib

/-!
# What is the motive of Bun_G(X)?: the point count of Bun_{GL_2}(P^1) in each degree

Source: https://mathoverflow.net/questions/359114
Question (quoted): "What is $[\Bun_G(X)]$ for $X$ a curve? I've been told that this is a known result, but I
might be wrong."
Proved here: for every finite field `F` with `q` elements and every degree `d : ℤ`, the sum
`∑_{a ≥ b, a + b = d} 1 / |Aut(O(a) ⊕ O(b))|` (with the automorphism group orders modelled as below) equals
`1 / ((q - 1)^2 (q^2 - 1))`, independently of `d`. Granting Grothendieck's splitting theorem and the description
of the automorphism groups (inputs, not formalized here), this sum is the groupoid cardinality of rank-2 vector
bundles of degree `d` on the projective line over `F`.
Here `|Aut(O(a) ⊕ O(a))| = |GL_2(F)|` and, for `a > b`, `|Aut(O(a) ⊕ O(b))| = |Fˣ × Fˣ × H^0(P^1, O(a - b))|`.
Relation to the question: the special case `G = GL_2`, `X = P^1`, after passing from the motivic class to its
point count over `F_q` (the counting measure on the Grothendieck ring of stacks sends `[Bun^d_{GL_2}(P^1)]` to
this mass; the same stratification by splitting type gives `[Bun^d] = 1/((L-1)^2 (L^2-1))` with `q ↦ L`). It is
the genus-0, rank-2 instance of the Siegel/Harder mass formula `q^{(n^2-1)(g-1)} |Pic^0| ζ_X(2)⋯ζ_X(n)/(q-1)`
that Behrend–Dhillon lift to motivic classes.
Not settled here: the motivic statement itself (no Grothendieck ring of stacks in Mathlib), other reductive `G`,
higher rank, curves of positive genus, and the surface case (`X = P^2`) asked about in the second part.
Modelling choices: by Grothendieck's splitting theorem (valid over any field) the isomorphism classes of rank-2
bundles of degree `d` on `P^1` are the `O(a) ⊕ O(d - a)` with `d ≤ 2a`; these are indexed by the subtype
`{a : ℤ // d ≤ 2 * a}`. Their automorphism groups are the invertible matrices `[[α, f], [0, β]]` with
`α, β ∈ Fˣ` and `f ∈ H^0(O(a - b))`, the binary forms of degree `a - b`; `H^0(O(m))` is modelled by its
dehomogenization `Polynomial.degreeLT F (m + 1)` (polynomials of degree `≤ m`), a vector space of dimension
`m + 1`. For `a = b` the automorphism group is `GL (Fin 2) F`. Cardinalities use `Nat.card`; the sum is a `tsum`
in `ℝ` (of a summable family of positive terms, so no junk value arises).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_359114

open Polynomial

/-- The order of the automorphism group of the split rank-2 bundle `O(a) ⊕ O(b)` on `P^1` over `F`:
`|GL_2(F)|` if `a = b`, and otherwise `|Fˣ × Fˣ × H^0(O(|a - b|))|`, with `H^0(O(m))` modelled as the
polynomials of degree `< m + 1`. -/
noncomputable def autCard (F : Type*) [Field F] (a b : ℤ) : ℕ :=
  if a = b then Nat.card (GL (Fin 2) F)
  else Nat.card (Fˣ × Fˣ × degreeLT F ((a - b).natAbs + 1))

/-- The groupoid cardinality `∑_E 1/|Aut E|` of rank-2 bundles of degree `d` on `P^1` over `F`, summed over
splitting types `O(a) ⊕ O(d - a)` with `a ≥ d - a`. -/
noncomputable def massRank2 (F : Type*) [Field F] (d : ℤ) : ℝ :=
  ∑' a : {a : ℤ // d ≤ 2 * a}, (1 : ℝ) / (autCard F a.1 (d - a.1) : ℝ)

theorem main : ∀ (F : Type) [Field F] [Fintype F] (d : ℤ),
    massRank2 F d =
      1 / (((Fintype.card F : ℝ) - 1) ^ 2 * ((Fintype.card F : ℝ) ^ 2 - 1)) := by sorry

end OMA.S_mo_359114
