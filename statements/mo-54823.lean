import Mathlib

/-!
# Central extension and SL₂/SU(2) outer automorphism of psl(2|2), and non-existence for n ≥ 3

Source: https://mathoverflow.net/questions/54823 (question body, unanswered, 0 answers).

The question notes that the Lie superalgebra `psl(2|2)` (unlike `psl(n|n)` for
`n ≥ 3`) admits a 3-dimensional central extension whose central generators form
an `sl_2` triplet `(C, P, K)`, and that an `SL_2` outer automorphism rotates any
vector `(C, P, K)` (in the compact real form `su(2|2)`) to `(C', 0, 0)`, asking
whether this extends to the quantum deformation `U_q(su(2|2))`.

This statement formalizes the classical Lie superalgebra theorem underlying the
question:

1. **The 3-dimensional central extension `ExtPSL22 k` of `psl(2|2)` (any `Field k`,
   `CharZero k`).**
   On `(sl_2 × sl_2) × (M_2 × M_2) × (k × k × k)` (dimension `17 = 6 + 8 + 3`),
   the centrally extended superbracket satisfies even/odd parity, graded
   skew-symmetry, all four graded Jacobi identities (even-even-even,
   even-even-odd, even-odd-odd, odd-odd-odd), centrality of `(C, P, K)`, and
   nontriviality of all three central charges `C, P, K` (each occurs as a nonzero
   value of `[X, Y]` on odd elements).
2. **The `SL_2(k)` outer automorphism action on `ExtPSL22 k`.**
   Every `g ∈ SL_2(k)` defines a parity-preserving `k`-linear automorphism
   `outerAut g` of `ExtPSL22 k` preserving the full centrally extended
   superbracket, fixing `sl_2 ⊕ sl_2` pointwise, acting on the odd part
   `M_2 × M_2` as a doublet via the adjugate involution `σ(X) = adjugate X`,
   and acting on the central triple `(C, P, K)` via the adjoint representation
   `Z ↦ g Z g⁻¹` on `Z = !![C, -P; K, -C]`, satisfying `outerAut 1 = id` and
   `outerAut (g * h) = outerAut g ∘ outerAut h`.
3. **Rotating any central vector to `(C', 0, 0)`.**
   Over `ℂ`, for the compact real form `(C, P, K) = (c, p, -conj p)` with
   `c : ℝ, p : ℂ` (corresponding to `su(2|2)`), there exists `g ∈ SU(2)`
   (i.e. `g ∈ SL_2(ℂ)` with `gᴴ * g = 1`) such that `outerAut g` sends
   `(c, p, -conj p)` to `(√(c² + ‖p‖²), 0, 0)`. Over any algebraically closed
   field `k`, every `(C, P, K)` with `C² - P K ≠ 0` is sent by some `g ∈ SL_2(k)`
   to `(C', 0, 0)` with `C'² = C² - P K ≠ 0`.
4. **Uniqueness of `n = 2` (failure for all `n ≥ 3`).**
   Over any characteristic-0 field `k` and every `n ≥ 3`, there is NO nonzero
   symmetric bilinear form `ω : M_n(k) × M_n(k) → k` that is invariant under the
   left `sl_n(k)` action `B ↦ A * B` (i.e. `ω(A B_1, B_2) + ω(B_1, A B_2) = 0`
   for all traceless `A : M_n(k)`), explaining why the `(P, K)` central
   extension exists uniquely for `n = 2` and not for `psl(n|n)` with `n ≥ 3`.

Conventions:
- `2 × 2` matrices are `Matrix (Fin 2) (Fin 2) k`.
- Adjugate involution is `adj2 X := !![X 1 1, -X 0 1; -X 1 0, X 0 0]`.
- `ExtPSL22 k` splits explicitly into even part `(sl_2 × sl_2) × (k × k × k)`
  and odd part `M_2 × M_2`, represented as `((M_2 × M_2) × (M_2 × M_2) × (k × k × k))`
  with the first factor restricted to traceless matrices (`IsSL2Pair`).

What is NOT formalized:
- The quantum deformation `U_q(su(2|2))` and the open question of whether the
  `SU(2)` outer automorphism lifts to `U_q(su(2|2))` (the question itself is
  unanswered on MO).

Credit: @yhay81
-/

namespace OMA.S_mo_54823

/-- `2 × 2` adjugate map `!![a, b; c, d] ↦ !![d, -b; -c, a]`. -/
def adj2 {k : Type} [CommRing k] (X : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of ![![X 1 1, -X 0 1], ![-X 1 0, X 0 0]]

/-- Underlying space of the centrally extended `psl(2|2)`:
`((A, D), (B, C_odd), (c, p, k))`. -/
abbrev ExtPSL22 (k : Type) : Type :=
  (Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k) ×
  (Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k) ×
  (k × k × k)

/-- Membership in `ExtPSL22`: both even `2 × 2` blocks are traceless. -/
def InExtPSL22 {k : Type} [CommRing k] (x : ExtPSL22 k) : Prop :=
  x.1.1.trace = 0 ∧ x.1.2.trace = 0

/-- Traceless part `M - (1/2) tr(M) I` of a `2 × 2` matrix. -/
noncomputable def traceless2 {k : Type} [Field k] (M : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k :=
  M - ((2 : k)⁻¹ * M.trace) • (1 : Matrix (Fin 2) (Fin 2) k)

/-- The centrally extended `psl(2|2)` superbracket on `ExtPSL22 k`. -/
noncomputable def superBr {k : Type} [Field k] (x y : ExtPSL22 k) : ExtPSL22 k :=
  let (A₁, D₁) := x.1; let (B₁, C₁) := x.2.1
  let (A₂, D₂) := y.1; let (B₂, C₂) := y.2.1
  ((A₁ * A₂ - A₂ * A₁ + traceless2 (B₁ * C₂ + B₂ * C₁),
    D₁ * D₂ - D₂ * D₁ + traceless2 (C₁ * B₂ + C₂ * B₁)),
   (A₁ * B₂ - B₂ * D₁ - (A₂ * B₁ - B₁ * D₂),
    D₁ * C₂ - C₂ * A₁ - (D₂ * C₁ - C₁ * A₂)),
   ((2 : k)⁻¹ * (B₁ * C₂ + B₂ * C₁).trace,
    (B₁ * adj2 B₂).trace,
    (C₁ * adj2 C₂).trace))

/-- Even projection `(A, D, 0, 0, c, p, k)` of an element of `ExtPSL22 k`. -/
def evenPart {k : Type} [Zero k] (x : ExtPSL22 k) : ExtPSL22 k :=
  (x.1, (0, 0), x.2.2)

/-- Odd projection `(0, 0, B, C_odd, 0, 0, 0)` of an element of `ExtPSL22 k`. -/
def oddPart {k : Type} [Zero k] (x : ExtPSL22 k) : ExtPSL22 k :=
  ((0, 0), x.2.1, (0, 0, 0))

/-- Matrix packing `Z(c, p, k) = !![c, -p; k, -c]` of the central triple. -/
def centralMat {k : Type} [CommRing k] (z : k × k × k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of ![![z.1, -z.2.1], ![z.2.2, -z.1]]

/-- The `SL_2(k)` outer automorphism action on `ExtPSL22 k`. -/
def outerAut {k : Type} [CommRing k] (g : Matrix (Fin 2) (Fin 2) k) (x : ExtPSL22 k) :
    ExtPSL22 k :=
  let α := g 0 0; let β := g 0 1; let γ := g 1 0; let δ := g 1 1
  let (B, C) := x.2.1
  let (c, p, q) := x.2.2
  (x.1,
   (α • B + β • adj2 C, γ • adj2 B + δ • C),
   ((α * δ + β * γ) * c + α * γ * p + β * δ * q,
    2 * α * β * c + α ^ 2 * p + β ^ 2 * q,
    2 * γ * δ * c + γ ^ 2 * p + δ ^ 2 * q))

/-- Centrally extended `psl(2|2)` Lie superalgebra axioms, `SL_2` outer
automorphism group action, `SU(2)` / `SL_2` rotation of central triples to
`(C', 0, 0)`, and non-existence of `(P, K)`-type forms for all `n ≥ 3`. -/
theorem main :
    (∀ (k : Type) [Field k] [CharZero k],
      (∀ x y : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 (superBr x y)) ∧
      (∀ x y : ExtPSL22 k,
        superBr (evenPart x) (evenPart y) = -superBr (evenPart y) (evenPart x)) ∧
      (∀ x y : ExtPSL22 k,
        superBr (evenPart x) (oddPart y) = -superBr (oddPart y) (evenPart x)) ∧
      (∀ x y : ExtPSL22 k,
        superBr (oddPart x) (oddPart y) = superBr (oddPart y) (oddPart x)) ∧
      (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
        superBr (superBr (evenPart x) (evenPart y)) (evenPart z) +
        superBr (superBr (evenPart y) (evenPart z)) (evenPart x) +
        superBr (superBr (evenPart z) (evenPart x)) (evenPart y) = 0) ∧
      (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
        superBr (superBr (evenPart x) (evenPart y)) (oddPart z) +
        superBr (superBr (evenPart y) (oddPart z)) (evenPart x) +
        superBr (superBr (oddPart z) (evenPart x)) (evenPart y) = 0) ∧
      (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
        superBr (evenPart x) (superBr (oddPart y) (oddPart z)) =
        superBr (superBr (evenPart x) (oddPart y)) (oddPart z) +
        superBr (oddPart y) (superBr (evenPart x) (oddPart z))) ∧
      (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
        superBr (superBr (oddPart x) (oddPart y)) (oddPart z) +
        superBr (superBr (oddPart y) (oddPart z)) (oddPart x) +
        superBr (superBr (oddPart z) (oddPart x)) (oddPart y) = 0) ∧
      (∀ (c p q : k) (y : ExtPSL22 k), superBr ((0, 0), (0, 0), (c, p, q)) y = 0) ∧
      (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (1, 0, 0)) ∧
      (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (0, 1, 0)) ∧
      (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (0, 0, 1))) ∧
    (∀ (k : Type) [Field k] [CharZero k] (g h : Matrix (Fin 2) (Fin 2) k),
      g.det = 1 → h.det = 1 →
      (∀ x : ExtPSL22 k, outerAut 1 x = x) ∧
      (∀ x : ExtPSL22 k, outerAut (g * h) x = outerAut g (outerAut h x)) ∧
      (∀ x : ExtPSL22 k, InExtPSL22 x → InExtPSL22 (outerAut g x)) ∧
      (∀ x y : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y →
        outerAut g (superBr x y) = superBr (outerAut g x) (outerAut g y)) ∧
      (∀ z : k × k × k,
        centralMat (outerAut g ((0, 0), (0, 0), z)).2.2 =
          g * centralMat z * adj2 g)) ∧
    (∀ (c : ℝ) (p : ℂ),
      ∃ g : Matrix (Fin 2) (Fin 2) ℂ,
        g.det = 1 ∧ g.conjTranspose * g = 1 ∧
        (outerAut g ((0, 0), (0, 0), ((c : ℂ), p, -starRingEnd ℂ p))).2.2 =
          (((Real.sqrt (c ^ 2 + ‖p‖ ^ 2) : ℝ) : ℂ), 0, 0)) ∧
    (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (c p q : k),
      c ^ 2 - p * q ≠ 0 →
      ∃ (g : Matrix (Fin 2) (Fin 2) k) (c' : k),
        g.det = 1 ∧ c' ^ 2 = c ^ 2 - p * q ∧
        (outerAut g ((0, 0), (0, 0), (c, p, q))).2.2 = (c', 0, 0)) ∧
    (∀ (n : ℕ) (k : Type) [Field k] [CharZero k], 3 ≤ n →
      ∀ ω : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k →ₗ[k] k,
        (∀ B₁ B₂, ω B₁ B₂ = ω B₂ B₁) →
        (∀ (A B₁ B₂ : Matrix (Fin n) (Fin n) k), A.trace = 0 → ω (A * B₁) B₂ + ω B₁ (A * B₂) = 0) →
        ω = 0) := by sorry

end OMA.S_mo_54823
