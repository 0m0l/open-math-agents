import Mathlib

/-!
# Vanishing Cycles Exact Sequence, Separating vs. Non-Separating Nodes, and Picard–Lefschetz Monodromy

Source: https://mathoverflow.net/questions/424218

This file formalizes the exact-sequence algebra and monodromy structure from the answer
to MathOverflow 424218 (*Vanishing cycles exact sequence for degeneration of curves*):
1. **Non-separating node reduction of the pair LES (answer, equation `(1)`):**
   Given an exact sequence of `R`-modules
   `0 → H1X0 →[i1] H1Xe →[α] R →[δ] H2X0 →[i2] H2Xe → 0`
   (arising from the long exact sequence of `(X, X_η)` using `H*(X) ≅ H*(X₀)` and
   excision `H*(X, X_η) ≅ H*(B², S¹)` concentrated in degree `2` with value `R`):
   - Over any commutative ring `R`, if `α` is surjective, then `δ = 0`, `i1` is injective with
     `range i1 = ker α`, and `i2` is bijective (giving the two short exact sequences
     `0 → H1X0 → H1Xe → R → 0` and `0 → H2X0 → H2Xe → 0`).
   - Over any field `k`, `α ≠ 0` already forces `α` to be surjective, so the same splitting
     holds and `finrank k H1Xe = finrank k H1X0 + 1` and `finrank k H2X0 = finrank k H2Xe`
     (assuming finite-dimensionality).
   - **Separating node (`α = 0`):** If `α = 0`, then `i1` is bijective (`H¹(X₀) ≅ H¹(X_η)`)
     and `0 → R →[δ] H2X0 →[i2] H2Xe → 0` is short exact (with `finrank k H2X0 = finrank k H2Xe + 1`
     over a field, matching a nodal curve with two irreducible components).
2. **Picard–Lefschetz monodromy and invariant cycles (answer):**
   For any commutative ring `R`, any `R`-module `H`, any skew-symmetric (or alternating,
   `ω v v = 0`) bilinear pairing `ω : H →ₗ[R] H →ₗ[R] R`, and any vanishing cycle `γ : H`,
   define the Picard–Lefschetz operator `plMonodromy ω γ x = x + ω x γ • γ` (a linear
   automorphism with inverse `x ↦ x - ω x γ • γ`). Prove:
   - `plMonodromy ω γ` fixes `γ`,
   - `plMonodromy ω γ` is unipotent: `(plMonodromy ω γ - id)² = 0`,
   - `plMonodromy ω γ` preserves `ω`: `ω (T x) (T y) = ω x y`,
   - **Invariant cycles = `ker α`:** for `γ ≠ 0` over an integral domain `R` (or whenever
     `r • γ = 0 → r = 0`), `plMonodromy ω γ x = x ↔ ω x γ = 0`.
3. **Explicit genus-1 degeneration to a nodal rational curve (`ℤ²` symplectic lattice):**
   For `H = ℤ × ℤ` with standard symplectic pairing `ω (a, b) (c, d) = a * d - b * c` and
   vanishing cycle `γ = (1, 0)`, prove that `α (a, b) = ω (a, b) γ = -b` is surjective,
   `ker α = ℤ ∙ γ`, `plMonodromy ω γ (a, b) = (a - b, b)` (the classical Dehn-twist matrix
   `[[1, -1], [0, 1]]`), and its `n`-th iterate sends `(a, b) ↦ (a - n * b, b)`.

Conventions:
- Uses `LinearMap`, `LinearEquiv`, `Module.finrank`, and `Submodule` from Mathlib.

What is not stated:
- Complex analytic families of curves over a disk, tubular neighborhoods, excision/Thom
  isomorphisms in Betti cohomology, and multi-vanishing-cycle Lefschetz pencils are not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_424218

universe u

/-- Picard–Lefschetz monodromy operator `T(x) = x + ω(x, γ) • γ`. -/
def plMonodromy {R H : Type u} [CommRing R] [AddCommGroup H] [Module R H]
    (ω : H →ₗ[R] H →ₗ[R] R) (γ : H) : H →ₗ[R] H :=
  LinearMap.id + (ω.flip γ).smulRight γ

/-- Inverse Picard–Lefschetz operator `T⁻¹(x) = x - ω(x, γ) • γ`. -/
def plMonodromyInv {R H : Type u} [CommRing R] [AddCommGroup H] [Module R H]
    (ω : H →ₗ[R] H →ₗ[R] R) (γ : H) : H →ₗ[R] H :=
  LinearMap.id - (ω.flip γ).smulRight γ

/-- Standard symplectic pairing on `ℤ × ℤ`: `ω((a, b), (c, d)) = a * d - b * c`. -/
def stdSymp : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun p :=
    { toFun := fun q => p.1 * q.2 - p.2 * q.1
      map_add' := fun q₁ q₂ => by simp; ring
      map_smul' := fun r q => by simp; ring }
  map_add' p₁ p₂ := by
    apply LinearMap.ext; intro q; simp; ring
  map_smul' r p := by
    apply LinearMap.ext; intro q; simp; ring

/-- Exact-sequence splitting for non-separating (`α` surjective / nonzero) and separating
(`α = 0`) nodes, Picard–Lefschetz monodromy properties and invariant-cycles characterization,
and the explicit genus-1 Dehn-twist computation on `ℤ × ℤ`. -/
theorem main : (∀ (R H1X0 H1Xe H2X0 H2Xe : Type u) [CommRing R] [AddCommGroup H1X0] [Module R H1X0] [AddCommGroup H1Xe] [Module R H1Xe] [AddCommGroup H2X0] [Module R H2X0] [AddCommGroup H2Xe] [Module R H2Xe] (i1 : H1X0 →ₗ[R] H1Xe) (α : H1Xe →ₗ[R] R) (δ : R →ₗ[R] H2X0) (i2 : H2X0 →ₗ[R] H2Xe), Function.Injective i1 → LinearMap.ker α = LinearMap.range i1 → LinearMap.ker δ = LinearMap.range α → LinearMap.ker i2 = LinearMap.range δ → Function.Surjective i2 → (Function.Surjective α → δ = 0 ∧ Function.Bijective i2) ∧ (α = 0 → Function.Bijective i1 ∧ Function.Injective δ)) ∧ (∀ (k H1X0 H1Xe H2X0 H2Xe : Type u) [Field k] [AddCommGroup H1X0] [Module k H1X0] [AddCommGroup H1Xe] [Module k H1Xe] [AddCommGroup H2X0] [Module k H2X0] [AddCommGroup H2Xe] [Module k H2Xe] [FiniteDimensional k H1X0] [FiniteDimensional k H1Xe] [FiniteDimensional k H2X0] [FiniteDimensional k H2Xe] (i1 : H1X0 →ₗ[k] H1Xe) (α : H1Xe →ₗ[k] k) (δ : k →ₗ[k] H2X0) (i2 : H2X0 →ₗ[k] H2Xe), Function.Injective i1 → LinearMap.ker α = LinearMap.range i1 → LinearMap.ker δ = LinearMap.range α → LinearMap.ker i2 = LinearMap.range δ → Function.Surjective i2 → (α ≠ 0 → δ = 0 ∧ Function.Bijective i2 ∧ Module.finrank k H1Xe = Module.finrank k H1X0 + 1 ∧ Module.finrank k H2X0 = Module.finrank k H2Xe) ∧ (α = 0 → Function.Bijective i1 ∧ Function.Injective δ ∧ Module.finrank k H1X0 = Module.finrank k H1Xe ∧ Module.finrank k H2X0 = Module.finrank k H2Xe + 1)) ∧ (∀ (R H : Type u) [CommRing R] [AddCommGroup H] [Module R H] (ω : H →ₗ[R] H →ₗ[R] R) (γ : H), (∀ x : H, ω x x = 0) → (∀ x y : H, ω x y = -ω y x) → (plMonodromy ω γ).comp (plMonodromyInv ω γ) = LinearMap.id ∧ (plMonodromyInv ω γ).comp (plMonodromy ω γ) = LinearMap.id ∧ plMonodromy ω γ γ = γ ∧ (plMonodromy ω γ - LinearMap.id).comp (plMonodromy ω γ - LinearMap.id) = 0 ∧ (∀ x y : H, ω (plMonodromy ω γ x) (plMonodromy ω γ y) = ω x y) ∧ ((∀ r : R, r • γ = 0 → r = 0) → ∀ x : H, plMonodromy ω γ x = x ↔ ω x γ = 0)) ∧ (Function.Surjective (stdSymp.flip ((1 : ℤ), (0 : ℤ))) ∧ (∀ p : ℤ × ℤ, stdSymp.flip ((1 : ℤ), (0 : ℤ)) p = 0 ↔ ∃ n : ℤ, p = n • ((1 : ℤ), (0 : ℤ))) ∧ (∀ (n : ℕ) (a b : ℤ), ((plMonodromy stdSymp ((1 : ℤ), (0 : ℤ))) ^ n) (a, b) = (a - (n : ℤ) * b, b))) := by sorry

end OMA.S_mo_424218
