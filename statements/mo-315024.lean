import Mathlib

/-!
Source: https://mathoverflow.net/questions/315024/variation-formula-of-aps-eta-invariant-and-chern-simons-theory

The five questions ask for the algebra in the APS eta variation calculation.
In an oriented orthonormal coframe, let ψⁱ be left wedge by the ith covector,
χⁱ contraction by its metric dual, S the Hodge star, P the degree parity,
and J the sign that is positive in degrees 1 and 2.

1. S ψⁱ S = P χⁱ and S χⁱ S = ψⁱ P. In the first identity parity acts
   on the output, so on a q-form the sign multiplying contraction is
   (-1)^(q-1) when q > 0. This agrees with the poster's exponent
   (q-1)(3-q) in positive degrees. Both sides of the wedge-conjugation
   identity vanish on degree zero.
2. The coordinate exterior covariant derivative alternates the coefficient
   derivatives Dᵢ by left wedge. Its Hodge conjugate uses P χⁱ instead.
   The theorem gives the coordinate expansion for ∂ᵢ plus the action of Bᵢ.
3. D S J S D J and S D J D S J are respectively the negatives of the
   wedge-wedge and contraction-contraction commutator sums with P on the
   right and the factor 1/2. Summing over i < j absorbs that factor.
4. For the stated X, the odd trace of (S δD + δD S) J X equals the full
   trace of S δD J X. Each odd trace of the δD S term supplies the even
   trace of the S δD term at the same indices.
5. The trace over the coefficients comes from the action on the
   Lie-algebra factor. For the coefficient actions δBᵢ and curvature
   represented on that factor, the full trace factors as the form trace
   times the matrix trace of their product. In the adjoint representation
   the matrices are those of the adjoint actions.

The basis is indexed by the three-bit mask of an increasing wedge of
coframe vectors. Rows are outputs and columns are inputs. This is a
pointwise calculation. Coefficient operators can compose in either order,
so the coordinate and curvature identities use a ring of operators.
The curvature calculation uses the coordinate wedge basis and the
orthonormal star at the point. Curvature and the fixed-metric variation
act on the coefficient factor. The trace claims are linear in that factor,
so they are stated for each pair of terms in the two sums. The moment
integral and heat expansion precede the numbered questions.
-/

namespace OMA.S_mo_315024

abbrev FormMatrix := Matrix (Fin 8) (Fin 8) ℤ

/-- Number of basis covectors in a wedge. -/
def degree (s : Fin 8) : ℕ :=
  (if s.val.testBit 0 then 1 else 0) +
  (if s.val.testBit 1 then 1 else 0) +
  (if s.val.testBit 2 then 1 else 0)

/-- The sign of left insertion counts occupied positions before i. -/
def insertionSign (i : Fin 3) (s : Fin 8) : ℤ :=
  (-1) ^ ((if 0 < i.val && s.val.testBit 0 then 1 else 0) +
          (if 1 < i.val && s.val.testBit 1 then 1 else 0))

def wedge (i : Fin 3) : FormMatrix :=
  fun r s => if !s.val.testBit i.val && (r.val == s.val + 2 ^ i.val)
    then insertionSign i s else 0

def contract (i : Fin 3) : FormMatrix := (wedge i).transpose

/-- The sign of concatenating a wedge with its ordered complement. -/
def hodgeSign (s : Fin 8) : ℤ :=
  (-1) ^ ((if s.val.testBit 1 && !s.val.testBit 0 then 1 else 0) +
          (if s.val.testBit 2 && !s.val.testBit 0 then 1 else 0) +
          (if s.val.testBit 2 && !s.val.testBit 1 then 1 else 0))

def hodge : FormMatrix :=
  fun r s => if r.val + s.val = 7 then hodgeSign s else 0

def parity : FormMatrix := Matrix.diagonal fun s => (-1) ^ degree s

def middleSign : FormMatrix :=
  Matrix.diagonal fun s => if degree s = 1 ∨ degree s = 2 then 1 else -1

def oddWeight (s : Fin 8) : ℤ := if degree s % 2 = 1 then 1 else 0

def evenWeight (s : Fin 8) : ℤ := 1 - oddWeight s

/-- The matrix of a form operator tensored with a coefficient operator. -/
def block {R : Type} [Ring R] (A : FormMatrix) (a : R) : Matrix (Fin 8) (Fin 8) R :=
  fun r s => A r s • a

def exteriorD {R : Type} [Ring R] (d : Fin 3 → R) : Matrix (Fin 8) (Fin 8) R :=
  ∑ i, block (wedge i) (d i)

def commutator {R : Type} [Ring R] (a b : R) : R := a * b - b * a

/-- Half the ordered curvature sum, written using its three increasing pairs. -/
def curvature {R : Type} [Ring R] (op : Fin 3 → FormMatrix) (d : Fin 3 → R) :
    Matrix (Fin 8) (Fin 8) R :=
  block (op 0 * op 1 * parity) (commutator (d 0) (d 1)) +
  block (op 0 * op 2 * parity) (commutator (d 0) (d 2)) +
  block (op 1 * op 2 * parity) (commutator (d 1) (d 2))

/-- The numerator of the (i,j) term of X in the ordered sum. -/
def xTerm (i j : Fin 3) : FormMatrix :=
  (wedge i * wedge j + contract i * contract j) * parity

def epsilon (i j k : Fin 3) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0
  else if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1 else -1

/-- Trace on the form indices with a weight, and ordinary trace on the
coefficient indices in a chosen basis of the Lie algebra. -/
def weightedTrace {K : Type} [CommRing K] {n : ℕ} (w : Fin 8 → ℤ)
    (T : Matrix (Fin 8) (Fin 8) (Matrix (Fin n) (Fin n) K)) : K :=
  ∑ s, w s • Matrix.trace (T s s)

/-- Coordinate matrix of the adjoint action x ↦ [a,x]. -/
noncomputable def adjointMatrix {K L : Type} [CommRing K] [LieRing L] [LieAlgebra K L]
    {n : ℕ} (e : Module.Basis (Fin n) K L) (a : L) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix e e (LieAlgebra.ad K L a)

theorem main :
    (∀ i, hodge * wedge i * hodge = parity * contract i ∧
      hodge * contract i * hodge = wedge i * parity ∧
      ∀ r s, (hodge * wedge i * hodge) r s =
        (-1 : ℤ) ^ (degree s - 1) * contract i r s) ∧
    (∀ (R : Type) [Ring R] (derivative gauge : Fin 3 → R),
      let D := exteriorD derivative + exteriorD gauge
      let S := block hodge (1 : R)
      D = exteriorD (fun i => derivative i + gauge i) ∧
      S * D * S = ∑ i, block (parity * contract i) (derivative i + gauge i)) ∧
    (∀ (R : Type) [Ring R] (d : Fin 3 → R),
      let D := exteriorD d
      let S := block hodge (1 : R)
      let J := block middleSign (1 : R)
      D * S * J * S * D * J = -curvature wedge d ∧
      S * D * J * D * S * J = -curvature contract d) ∧
    (∀ (K : Type) [CommRing K] (n : ℕ) (i j k : Fin 3) (a b : Matrix (Fin n) (Fin n) K),
      let S := block hodge (1 : Matrix (Fin n) (Fin n) K)
      let J := block middleSign (1 : Matrix (Fin n) (Fin n) K)
      let V := block (wedge i) a
      let X := block (xTerm j k) b
      weightedTrace oddWeight (V * S * J * X) =
        weightedTrace evenWeight (S * V * J * X) ∧
      weightedTrace oddWeight ((S * V + V * S) * J * X) =
        weightedTrace (fun _ => 1) (S * V * J * X) ∧
      weightedTrace (fun _ => 1) (S * V * J * X) =
        (2 * epsilon i j k) • Matrix.trace (a * b)) ∧
    (∀ (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L]
      (n : ℕ) (e : Module.Basis (Fin n) K L) (a b : L),
      Matrix.trace (adjointMatrix e a * adjointMatrix e b) =
        LinearMap.trace K L (LieAlgebra.ad K L a ∘ₗ LieAlgebra.ad K L b)) := by
  sorry

end OMA.S_mo_315024
