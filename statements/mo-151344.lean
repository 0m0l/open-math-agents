import Mathlib

/-!
# How to perform this matrix integral?

Source: https://mathoverflow.net/questions/151344
Credit: @laurilehtinen

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

In the quiver matrix model (Dijkgraaf–Vafa `hep-th/0207106`, Cachazo–Intriligator–Vafa / CKR
`hep-th/0311258`), the bifundamental matter fields `Q_{ab}` are complex `N_a × N_b` matrices
satisfying `Q_{ba} = Q_{ab}†` (`Q_{ab}ᴴ`), and `Φ_i` are complex `N_i × N_i` matrices.
The coupling constants `s_{ij}` are antisymmetric (`s_{ij} = -s_{ji}`), with `s_{ij} = 1` when
`i < j` and nodes `i, j` are linked in the quiver diagram, and `s_{ij} = 0` otherwise.

Because the product `∏_{⟨a, b⟩} dQ_{ab}` runs over pairs with `s_{ab} ≠ 0`, integrating out the
independent complex matrices `Q_{ab}` for linked pairs `e = (a, b)` with `a < b` (equipped with
standard Lebesgue measure `∏_{p,q} d(Re Q_{pq}) d(Im Q_{pq})`, matching `MeasureTheory.volume`
on `Fin (N a) → Fin (N b) → ℂ`) requires positive-definiteness of the real part of the quadratic
form `(1 / g_s) * Tr(Q Φ_b Qᴴ - Qᴴ Φ_a Q)` on each linked edge for absolute convergence, and
produces the exact Kronecker determinant factor
`∏_{e=(a,b) ∈ E} (-π * g_s)^(N_a * N_b) * (det(Φ_a ⊗ 1 - 1 ⊗ Φ_b))⁻¹`.
-/

namespace OMA.S_mo_151344

open MeasureTheory

/-- Antisymmetric coupling constants `s_{ij}` of an undirected quiver link relation:
`1` if `i < j` and `linked i j`, `-1` if `j < i` and `linked i j`, and `0` otherwise. -/
def sCoeff {r : ℕ} (linked : Fin r → Fin r → Prop) [DecidableRel linked] (i j : Fin r) : ℤ :=
  if linked i j then (if i < j then 1 else if j < i then -1 else 0) else 0

/-- The set `E` of linked ordered pairs `(a, b)` with `a < b` (so `s_{ab} = 1`). -/
def linkedEdges {r : ℕ} (linked : Fin r → Fin r → Prop) [DecidableRel linked] :
    Finset (Fin r × Fin r) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ linked e.1 e.2

/-- The space of `N_a × N_b` complex matrices for an edge `e = (a, b)`, represented as a function
type so it inherits the canonical Lebesgue product measure `MeasureTheory.volume`. -/
abbrev EdgeMat {r : ℕ} (N : Fin r → ℕ) (e : Fin r × Fin r) :=
  Fin (N e.1) → Fin (N e.2) → ℂ

/-- Full off-diagonal bifundamental matrix family `Q_{ij}` reconstructed from the independent
matrices `Q_{ab}` (`a < b`, linked) by enforcing `Q_{ba} = Q_{ab}ᴴ` and `Q_{ij} = 0` for
unlinked pairs. -/
def fullQ {r : ℕ} {N : Fin r → ℕ} (linked : Fin r → Fin r → Prop) [DecidableRel linked]
    (Q : (e : linkedEdges linked) → EdgeMat N e.1) (i j : Fin r) :
    Matrix (Fin (N i)) (Fin (N j)) ℂ :=
  if h1 : (i, j) ∈ linkedEdges linked then
    Matrix.of (Q ⟨(i, j), h1⟩)
  else if h2 : (j, i) ∈ linkedEdges linked then
    (Matrix.of (Q ⟨(j, i), h2⟩)).conjTranspose
  else
    0

/-- Convergence condition on a linked edge `(a, b)`: the real part of the quadratic form
`(1 / g_s) * (Tr(Q Φ_b Qᴴ) - Tr(Qᴴ Φ_a Q))` is strictly positive for all nonzero `Q`. -/
def EdgePosDef {m n : ℕ} (g_s : ℂ) (Φa : Matrix (Fin m) (Fin m) ℂ)
    (Φb : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ Q : Matrix (Fin m) (Fin n) ℂ, Q ≠ 0 →
    0 < ((1 / g_s) * (Matrix.trace (Q * Φb * Q.conjTranspose) -
      Matrix.trace (Q.conjTranspose * Φa * Q))).re

/-- The Kronecker operator `Φ_a ⊗ 1 - 1 ⊗ Φ_b` acting on `ℂ^{N_a} ⊗ ℂ^{N_b}`. -/
def kronDiff {m n : ℕ} (Φa : Matrix (Fin m) (Fin m) ℂ) (Φb : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.kronecker Φa (1 : Matrix (Fin n) (Fin n) ℂ) -
    Matrix.kronecker (1 : Matrix (Fin m) (Fin m) ℂ) Φb

/-- Exact evaluation of the quiver matrix integral in MathOverflow 151344:
(1) the antisymmetric superpotential trace `∑_{i,j} s_{ij} Tr(Q_{ij} Φ_j Q_{ji})` with
    `Q_{ba} = Q_{ab}ᴴ` equals `∑_{(a,b) ∈ E} s_{ab} (Tr(Q_{ab} Φ_b Q_{ab}ᴴ) - Tr(Q_{ab}ᴴ Φ_a Q_{ab}))`;
(2) whenever each linked edge `(a, b) ∈ E` satisfies `EdgePosDef g_s Φ_a Φ_b`, every Kronecker
    determinant `det(Φ_a ⊗ 1 - 1 ⊗ Φ_b)` is nonzero and integrating out the bifundamental matrices
    `Q_{ab}` evaluates to
    `∏_{(a,b) ∈ E} (-π * g_s)^(N_a * N_b) * (det(Φ_a ⊗ 1 - 1 ⊗ Φ_b))⁻¹`. -/
theorem main :
    ∀ (r : ℕ) (N : Fin r → ℕ) (linked : Fin r → Fin r → Prop) [DecidableRel linked],
      (∀ i j, linked i j → linked j i) →
      (∀ i, ¬linked i i) →
      ∀ (Φ : (i : Fin r) → Matrix (Fin (N i)) (Fin (N i)) ℂ) (g_s : ℂ),
        g_s ≠ 0 →
        (∀ Q : (e : linkedEdges linked) → EdgeMat N e.1,
          ∑ i : Fin r, ∑ j : Fin r,
              (sCoeff linked i j : ℂ) *
                Matrix.trace (fullQ linked Q i j * Φ j * fullQ linked Q j i) =
            ∑ e : linkedEdges linked,
              (sCoeff linked e.1.1 e.1.2 : ℂ) *
                (Matrix.trace (Matrix.of (Q e) * Φ e.1.2 * (Matrix.of (Q e)).conjTranspose) -
                  Matrix.trace ((Matrix.of (Q e)).conjTranspose * Φ e.1.1 * Matrix.of (Q e)))) ∧
        ((∀ e : linkedEdges linked, EdgePosDef g_s (Φ e.1.1) (Φ e.1.2)) →
          (∀ e : linkedEdges linked, (kronDiff (Φ e.1.1) (Φ e.1.2)).det ≠ 0) ∧
          (∫ Q : (e : linkedEdges linked) → EdgeMat N e.1,
              Complex.exp (∑ e : linkedEdges linked,
                -((sCoeff linked e.1.1 e.1.2 : ℂ) / g_s) *
                  (Matrix.trace (Matrix.of (Q e) * Φ e.1.2 * (Matrix.of (Q e)).conjTranspose) -
                    Matrix.trace ((Matrix.of (Q e)).conjTranspose * Φ e.1.1 * Matrix.of (Q e))))) =
            ∏ e : linkedEdges linked,
              ((-(Real.pi : ℂ) * g_s) ^ (N e.1.1 * N e.1.2) *
                (kronDiff (Φ e.1.1) (Φ e.1.2)).det⁻¹)) := by
  sorry

end OMA.S_mo_151344
