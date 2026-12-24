import Mathlib

/-!
# Untwisted affine Lie algebras, infinitesimal Gauss decomposition, and formal delta cancellation

Source: https://mathoverflow.net/questions/121033 (question body, answer, and comments).

The question asks about matching the classical limit `q → 1` of Drinfeld's
current generators for a quantum affine algebra `U_q(ĝ)` with the loop currents
`x(z) = ∑_{k ∈ ℤ} (x ⊗ t^k) z^k` of the untwisted affine Lie algebra
`ĝ = g ⊗ ℂ[t, t⁻¹] ⊕ ℂ c ⊕ ℂ d`. The answer explains that in the classical
limit `L = I + ε L_cl` (modulo `ε²`), the multiplicative Gauss / triangular
decomposition `L = L_- · D · U_+` linearizes to the additive triangular
decomposition `L_cl = L_{-,cl} + D_cl + U_{+,cl}`. The comments discuss
cancelling `z_1 - z_2` in the formal power series ring `ℂ[[z_1, z_2]]` for
positive currents, in contrast to bilateral `ℤ`-indexed currents where the
formal delta function satisfies `(z_1 - z_2) δ(z_1, z_2) = 0`.

This statement formalizes four exact algebraic components:

1. **Untwisted affine Lie algebra `ĝ` (any `CommRing k`, any Lie algebra `(L, br)`
   with invariant symmetric bilinear form `κ`).**
   On `AffineLie k L := (ℤ →₀ L) × k × k`, the Kac bracket satisfies
   bilinearity, alternating (`[u, u] = 0`), the Jacobi identity, centrality of
   `c = (0, 1, 0)`, and the mode relations
   `[x(m), y(n)] = [x, y](m + n) + m δ_{m+n, 0} κ(x, y) c` and
   `[d, x(m)] = m x(m)`.
2. **Infinitesimal (dual-number) Gauss decomposition (all `n : ℕ`, any `CommRing R`).**
   In `Matrix (Fin n) (Fin n) (R[X] / (X²))`, letting `ε = mk X`, we have
   `(1 + ε L_-)(1 + ε D)(1 + ε U_+) = 1 + ε (L_- + D + U_+)` for all matrices
   `L_-, D, U_+`. Moreover, every matrix `M` decomposes uniquely into
   `L_- + D + U_+` with `L_-` strictly lower triangular, `D` diagonal, and
   `U_+` strictly upper triangular, so `1 + ε M` has a unique triangular Gauss
   factorization of the form `(1 + ε L_-)(1 + ε D)(1 + ε U_+)`.
3. **Exact `GL_2(R)` Gauss factorization (any `CommRing R`, invertible `a`).**
   For any `2 × 2` matrix `M = !![a, b; c, d]` with `a : Rˣ`, there is a unique
   factorization `M = !![1, 0; l, 1] * !![d_0, 0; 0, d_1] * !![1, u; 0, 1]`,
   given explicitly by `l = c * a⁻¹`, `d_0 = a`, `d_1 = d - c * a⁻¹ * b`,
   `u = a⁻¹ * b`, whose `1 + ε M` specialization recovers part 2 for `n = 2`.
4. **Cancellation of `z_1 - z_2` in `k[[z_1, z_2]]` vs bilateral formal delta.**
   Over any `CommRing k`, `MvPowerSeries.X 0 - MvPowerSeries.X 1` is a
   non-zero-divisor in `MvPowerSeries (Fin 2) k` (so it cancels on positive
   currents). In contrast, on bilateral formal series `ℤ × ℤ → k` over any
   nontrivial `CommRing k`, the formal delta series `δ(m, n) = 1` if `m + n = 0`
   else `0` is nonzero yet annihilated by `z_1 - z_2` via
   `δ(m - 1, n) - δ(m, n - 1) = 0`.

Conventions:
- Dual numbers are `Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2}`.
- Positive bivariate formal power series are `MvPowerSeries (Fin 2) k`.
- Loops `x(m)` are `Finsupp.single m x` inside `AffineLie k L = (ℤ →₀ L) × k × k`.

What is NOT formalized:
- Lusztig's integral form and the full equivalence between the classical limit
  `q → 1` of Drinfeld's `U_q(ĝ)` presentation and `U(ĝ)` (nor the `RLL = LLR`
  RTT presentation for quantum affine algebras).

Credit: @yhay81
-/

namespace OMA.S_mo_121033

/-- Underlying module of the untwisted affine Lie algebra `L ⊗ k[t, t⁻¹] ⊕ k c ⊕ k d`. -/
abbrev AffineLie (k L : Type) [Zero L] : Type := (ℤ →₀ L) × k × k

/-- The loop element `x ⊗ t^m` in `AffineLie k L`. -/
noncomputable def loopEl {k L : Type} [CommRing k] [AddCommGroup L] (m : ℤ) (x : L) :
    AffineLie k L :=
  (Finsupp.single m x, 0, 0)

/-- The central element `c = (0, 1, 0)`. -/
def centralEl (k L : Type) [CommRing k] [Zero L] : AffineLie k L := (0, 1, 0)

/-- The degree derivation element `d = (0, 0, 1)`. -/
def derivEl (k L : Type) [CommRing k] [Zero L] : AffineLie k L := (0, 0, 1)

/-- The Kac affine Lie bracket on `AffineLie k L` induced by a bracket `br` and
bilinear form `κ`. -/
noncomputable def affineBracket {k L : Type} [CommRing k] [AddCommGroup L] [Module k L]
    (br : L →ₗ[k] L →ₗ[k] L) (κ : L →ₗ[k] L →ₗ[k] k)
    (u v : AffineLie k L) : AffineLie k L :=
  (u.1.sum (fun m x => v.1.sum (fun n y => Finsupp.single (m + n) (br x y)))
    + v.1.sum (fun n y => Finsupp.single n ((u.2.2 * (n : k)) • y))
    - u.1.sum (fun m x => Finsupp.single m ((v.2.2 * (m : k)) • x)),
   u.1.sum (fun m x => v.1.sum (fun n y =>
     if m + n = 0 then (m : k) * κ x y else 0)),
   0)

/-- Dual numbers `R[X] / (X^2)`. -/
abbrev DualNum (R : Type) [CommRing R] : Type :=
  Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 2}

/-- The nilpotent infinitesimal `ε = mk X` in `DualNum R`. -/
noncomputable def eps (R : Type) [CommRing R] : DualNum R :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) Polynomial.X

/-- First-order lift `I + ε M` of a matrix `M : Matrix (Fin n) (Fin n) R`. -/
noncomputable def infLift {n : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (DualNum R) :=
  1 + eps R • M.map (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ 2}) ∘ Polynomial.C)

/-- Strictly lower triangular matrices. -/
def IsStrictLower {n : ℕ} {R : Type} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → M i j = 0

/-- Diagonal matrices. -/
def IsDiagMat {n : ℕ} {R : Type} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≠ j → M i j = 0

/-- Strictly upper triangular matrices. -/
def IsStrictUpper {n : ℕ} {R : Type} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → M i j = 0

/-- The bilateral formal delta series `δ(m, n) = 1` if `m + n = 0`, else `0`. -/
def formalDelta (k : Type) [CommRing k] : ℤ × ℤ → k :=
  fun p => if p.1 + p.2 = 0 then 1 else 0

/-- Untwisted affine Lie algebra axioms, dual-number Gauss decomposition,
exact `GL_2` Gauss factorization, and `z_1 - z_2` cancellation in `k[[z_1, z_2]]`
contrasted with the bilateral formal delta function. -/
theorem main :
    (∀ (k L : Type) [CommRing k] [AddCommGroup L] [Module k L]
      (br : L →ₗ[k] L →ₗ[k] L) (κ : L →ₗ[k] L →ₗ[k] k),
      (∀ x : L, br x x = 0) →
      (∀ x y z : L, br (br x y) z + br (br y z) x + br (br z x) y = 0) →
      (∀ x y : L, κ x y = κ y x) →
      (∀ x y z : L, κ (br x y) z = κ x (br y z)) →
      (∀ u : AffineLie k L, affineBracket br κ u u = 0) ∧
      (∀ u v w : AffineLie k L,
        affineBracket br κ (affineBracket br κ u v) w +
        affineBracket br κ (affineBracket br κ v w) u +
        affineBracket br κ (affineBracket br κ w u) v = 0) ∧
      (∀ u : AffineLie k L, affineBracket br κ (centralEl k L) u = 0) ∧
      (∀ (m n : ℤ) (x y : L),
        affineBracket br κ (loopEl m x) (loopEl n y) =
          loopEl (m + n) (br x y) +
            (if m + n = 0 then (m : k) * κ x y else 0) • centralEl k L) ∧
      (∀ (m : ℤ) (x : L),
        affineBracket br κ (derivEl k L) (loopEl m x) = (m : k) • loopEl m x)) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R],
      (∀ (Lm D Up : Matrix (Fin n) (Fin n) R),
        infLift Lm * infLift D * infLift Up = infLift (Lm + D + Up)) ∧
      (∀ (M : Matrix (Fin n) (Fin n) R),
        ∃! t : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R,
          IsStrictLower t.1 ∧ IsDiagMat t.2.1 ∧ IsStrictUpper t.2.2 ∧
          infLift M = infLift t.1 * infLift t.2.1 * infLift t.2.2)) ∧
    (∀ (R : Type) [CommRing R] (a : Rˣ) (b c d : R),
      let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![(a : R), b], ![c, d]]
      ∃! t : R × R × R × R,
        M = Matrix.of ![![1, 0], ![t.1, 1]] *
            Matrix.of ![![t.2.1, 0], ![0, t.2.2.1]] *
            Matrix.of ![![1, t.2.2.2], ![0, 1]]) ∧
    (∀ (k : Type) [CommRing k] (f g : MvPowerSeries (Fin 2) k),
      (MvPowerSeries.X 0 - MvPowerSeries.X 1) * f =
        (MvPowerSeries.X 0 - MvPowerSeries.X 1) * g → f = g) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      formalDelta k ≠ 0 ∧
      ∀ m n : ℤ, formalDelta k (m - 1, n) - formalDelta k (m, n - 1) = 0) := by sorry

end OMA.S_mo_121033
