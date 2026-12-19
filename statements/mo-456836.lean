import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_456836

/-- Symmetric 2x2 integer linking matrix `[[a, b], [b, c]]` of a 2-component
framed link in `S^3` giving an integral Dehn surgery presentation of a closed
oriented 3-manifold. -/
structure SymMat2 where
  a : ℤ
  b : ℤ
  c : ℤ

/-- Determinant of a symmetric 2x2 integer linking matrix (giving the order of
`H_1(M; Z)` up to sign when nonzero). -/
def det2 (A : SymMat2) : ℤ :=
  A.a * A.c - A.b * A.b

/-- Numerator of the torsion linking form `x^T adj(A) y` on `Z^2 / A Z^2`,
representing `lambda_A([x], [y]) = linkingNum2 A x y / det2 A (mod Z)`. -/
def linkingNum2 (A : SymMat2) (x y : ℤ × ℤ) : ℤ :=
  x.1 * (A.c * y.1 - A.b * y.2) + x.2 * (-A.b * y.1 + A.a * y.2)

/-- Kirby II handle-slide move replacing `A` by `P_k^T A P_k` where
`P_k = [[1, k], [0, 1]]` slides the second component `k` times over the first. -/
def handleSlide12 (k : ℤ) (A : SymMat2) : SymMat2 :=
  ⟨A.a, A.b + k * A.a, A.c + 2 * k * A.b + k * k * A.a⟩

/-- Kirby I blow-up of a 1-component `m`-framed unknot by adding a disjoint
`eps`-framed unknot (`eps = ±1`). -/
def blowUp1 (m eps : ℤ) : SymMat2 :=
  ⟨m, 0, eps⟩

/-- Two-component linear chain surgery presentation `[[a1, 1], [1, a2]]`,
producing the lens space `L(a1 * a2 - 1, a2)` via the continued fraction
`a1 - 1 / a2 = (a1 * a2 - 1) / a2`. -/
def chain2 (a1 a2 : ℤ) : SymMat2 :=
  ⟨a1, 1, a2⟩

/-- Whitehead's homotopy equivalence criterion for lens spaces `L(p, q1)` and
`L(p, q2)` produced by `(-p/q1)`- and `(-p/q2)`-Dehn surgery on the unknot:
`q1 * q2 ≡ ± k^2 (mod p)` for some integer `k`. -/
def lensHomotopyEquiv (p q1 q2 : ℤ) : Prop :=
  ∃ k : ℤ, (q1 * q2 - k * k) % p = 0 ∨ (q1 * q2 + k * k) % p = 0

/-- Reidemeister-Brody homeomorphism (Kirby equivalence) criterion for lens
spaces `L(p, q1)` and `L(p, q2)`: `q1 ≡ ± q2 (mod p)` or `q1 * q2 ≡ ± 1 (mod p)`. -/
def lensHomeoEquiv (p q1 q2 : ℤ) : Prop :=
  (q1 - q2) % p = 0 ∨ (q1 + q2) % p = 0 ∨ (q1 * q2 - 1) % p = 0 ∨ (q1 * q2 + 1) % p = 0

/-- Relationship between Dehn surgery presentations, Kirby calculus, and homotopy
equivalence of closed oriented 3-manifolds:
1. Kirby II handle slides preserve both the determinant and the torsion linking
   form (via the induced unimodular change of basis `(x1, x2) -> (x1, k*x1 + x2)`).
2. Kirby I blow-up of a 1-component `m`-framed unknot by an `eps`-framed unknot
   (`eps^2 = 1`) scales both `det2` and the linking numerator on the first
   component by `eps`, preserving the torsion linking form mod `Z`.
3. Kirby equivalence (homeomorphism) implies homotopy equivalence for all lens
   space surgery parameters `(p, q1, q2)`, and homotopy equivalence is reflexive,
   symmetric, and transitive on invertible residues mod `p`.
4. Homotopy equivalence is strictly coarser than Kirby equivalence: `L(7, 1)`
   and `L(7, 2)` are homotopy equivalent with isometric torsion linking forms
   and equal determinant `7` (comparing the 7-framed unknot and `chain2 4 2`),
   yet are not homeomorphic (cannot be connected by Kirby moves).
5. Homotopy equivalence is strictly finer than equality of `H_1` order:
   `chain2 3 2` has determinant `5` (same `H_1 = Z/5Z` as the 5-framed unknot),
   yet `L(5, 1)` and `L(5, 2)` are not homotopy equivalent. -/
theorem main :
    (∀ (A : SymMat2) (k : ℤ) (x y : ℤ × ℤ),
      det2 (handleSlide12 k A) = det2 A ∧
      linkingNum2 (handleSlide12 k A) (x.1, k * x.1 + x.2) (y.1, k * y.1 + y.2) =
        linkingNum2 A x y) ∧
    (∀ (m eps x y : ℤ), eps * eps = 1 →
      det2 (blowUp1 m eps) = eps * m ∧
      eps * det2 (blowUp1 m eps) = m ∧
      linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = eps * (x * y) ∧
      eps * linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = x * y) ∧
    (∀ (p q1 q2 : ℤ), lensHomeoEquiv p q1 q2 → lensHomotopyEquiv p q1 q2) ∧
    (∀ (p q1 q2 q3 u : ℤ),
      lensHomotopyEquiv p q1 q1 ∧
      (lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q1) ∧
      ((q2 * u - 1) % p = 0 →
        lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q3 →
          lensHomotopyEquiv p q1 q3)) ∧
    (lensHomotopyEquiv 7 1 2 ∧
      ¬ lensHomeoEquiv 7 1 2 ∧
      det2 (chain2 4 2) = 7 ∧
      ∀ x y : ℤ, ((3 * x) * (3 * y) - linkingNum2 (chain2 4 2) (x, 0) (y, 0)) % 7 = 0) ∧
    (det2 (chain2 3 2) = 5 ∧ ¬ lensHomotopyEquiv 5 1 2) := by
  sorry

end OMA.S_mo_456836
