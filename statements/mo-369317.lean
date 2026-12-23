import Mathlib

/-!
# Is there an algorithm to determine if there exists a dominant map between two curves?

Source: https://mathoverflow.net/questions/369317
Credit: @chenyangsu

The asker (Ben C) is given smooth projective curves `C₁`, `C₂` over a field `k` through affine
plane models `f₁(x, y) = 0` and `f₂(x, y) = 0` with `f₁, f₂ ∈ k[x, y]`, and asks for an algorithm
that decides whether a nonconstant (hence dominant) morphism `C₁ → C₂` defined over `k` exists.
The asker names `k = 𝔽̄_p` as the case of interest for their applications. Over a general field
the answer depends on how `k` is presented, so this file states the question for `k = 𝔽̄_p`
with `p` a fixed prime, and for maps of every degree.

Conventions.
* `𝔽̄_p` is `AlgebraicClosure (ZMod p)`.
* Input encoding. A finite input must name finitely many elements of `𝔽̄_p`. These all lie in
  `𝔽_p(θ) = 𝔽_p[θ]` for one algebraic `θ`. The input is a list `g` (the coefficients of a
  polynomial `g ∈ 𝔽_p[t]`, constant term first) and two lists `c₁`, `c₂` of monomial codes.
  A code `(i, j, a)` stands for the term `a(θ) x^i y^j`, where `a ∈ 𝔽_p[t]` is again given by
  its coefficient list. The decoded plane curve is the sum of these terms. The decision must
  be correct for every root `θ ∈ 𝔽̄_p` of `g` whenever `g` is irreducible over `𝔽_p`. Every
  pair of plane curves over `𝔽̄_p` arises this way. The roots of an irreducible `g` are
  conjugate under `Aut(𝔽̄_p / 𝔽_p)`, and conjugation preserves the existence of a map, so the
  required answer does not depend on the choice of root.
* Curves. A plane model is an irreducible `f ∈ 𝔽̄_p[x, y]`. Over the algebraically closed field
  `𝔽̄_p` this is geometric irreducibility. The smooth projective curve birational to `f = 0`
  has function field `Frac(𝔽̄_p[x, y] / (f))`, and every smooth projective curve over `𝔽̄_p`
  has such a plane model.
* Maps. Nonconstant morphisms `C₁ → C₂` of smooth projective curves over `k` correspond to
  `k`-algebra homomorphisms `k(C₂) → k(C₁)` of function fields (Hartshorne, Algebraic
  Geometry, I.6.12 and II.6.8). So a nonconstant map exists if and only if there is an
  `𝔽̄_p`-algebra homomorphism `Frac(𝔽̄_p[x, y] / (f₂)) → Frac(𝔽̄_p[x, y] / (f₁))`.
  Constant maps give no such homomorphism. This is the rational-map form of the question in
  the source. The asker's later rewording with polynomial `a, b` is not used, because a
  nonconstant map between the curves need not be given by polynomials in `x, y`.
* Algorithm. A decision procedure is a function from codes to `Bool` that is `Computable` in
  the sense of Mathlib (partial recursive over the standard `Primcodable` encodings of `ℕ`,
  lists and pairs). Its output on inputs that violate the hypotheses is unconstrained.
-/

namespace OMA.S_mo_369317

/-- The polynomial over `ZMod p` with coefficient list `l` (constant term first). -/
noncomputable def decodePoly (p : ℕ) (l : List ℕ) : Polynomial (ZMod p) :=
  (l.mapIdx fun i a => Polynomial.C (a : ZMod p) * Polynomial.X ^ i).sum

/-- The plane curve equation over `𝔽̄_p` encoded by `c`, with `θ` substituted for `t`:
the code `(i, j, a)` is the term `a(θ) x^i y^j`. -/
noncomputable def decodeCurve (p : ℕ) [Fact p.Prime] (θ : AlgebraicClosure (ZMod p))
    (c : List (ℕ × ℕ × List ℕ)) : MvPolynomial (Fin 2) (AlgebraicClosure (ZMod p)) :=
  (c.map fun m => MvPolynomial.C (Polynomial.aeval θ (decodePoly p m.2.2)) *
    MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ m.2.1).sum

/-- The function field `Frac(k[x, y] / (f))` of the plane curve `f = 0`. -/
abbrev FunField (k : Type) [Field k] (f : MvPolynomial (Fin 2) k) : Type :=
  FractionRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {f})

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ dec : List ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × List ℕ) → Bool,
      Computable dec ∧
      ∀ (g : List ℕ) (c₁ c₂ : List (ℕ × ℕ × List ℕ)) (θ : AlgebraicClosure (ZMod p)),
        Irreducible (decodePoly p g) → Polynomial.aeval θ (decodePoly p g) = 0 →
        Irreducible (decodeCurve p θ c₁) → Irreducible (decodeCurve p θ c₂) →
        (dec (g, c₁, c₂) = true ↔
          Nonempty (FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₂) →ₐ[AlgebraicClosure (ZMod p)]
            FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₁))) := by
  sorry

end OMA.S_mo_369317
