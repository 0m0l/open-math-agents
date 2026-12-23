import Mathlib

/-!
# Additive characters from coarse quotient maps

Source: https://mathoverflow.net/questions/474505
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Let `Γ` be a (finitely generated) amenable group, `q : Γ → ℝ` a coarse quotient map, `ν` an (extremal)
invariant mean on `ℓ∞Γ`, and `σ(s) := q - s • q` with `(s • q)(x) = q(s⁻¹ x)`, a 1-cocycle with values
in `ℓ∞Γ ⊂ L²(ν)`. The asker expects both of the following to be true:
(1) `[σ] ≠ 0` in the reduced cohomology `H̄¹(Γ, L²(ν))`;
(2) the additive character `ν ∘ σ` is nonzero on `Γ`.
`main` is the conjunction of (1) and (2), for every such `Γ`, `q`, `ν`.

## Conventions

* `ℓ∞Γ` is Mathlib's `lp (fun _ : Γ => ℝ) ∞` (real scalars: real invariant means correspond affinely
  to invariant states on the complex `ℓ∞Γ`, so extremality is the same, and for the real cocycle `σ`
  approximating by real functions is as good as by complex ones).
* Coarse structure on `Γ`. The question requires `σ(s) = q - s • q ∈ ℓ∞Γ` for every coarse `q`, i.e. that
  `x` and `s⁻¹ x` are uniformly close: this is the coarse structure of the right-invariant word metric
  `d(x, y) = |x y⁻¹|`, whose balls are `B(x, δ) = B_δ x` with `B_δ` finite. Hence
  - `q` coarse (uniformly bornologous) iff for each `s`, `sup_x |q (s x) - q x| < ∞` (`IsCoarse`);
  - `q` co-coarsely continuous with constant `K` (S. Zhang's definition of coarse quotient map:
    for every `r > 0` there is `δ` with `B(q x, r) ⊆ N_K(q(B(x, δ)))` for all `x`) iff for every `r > 0`
    there is a finite `F ⊆ Γ` such that every `y` with `|y - q x| < r` is within `K` of some `q (s x)`,
    `s ∈ F` (`IsCoCoarselyContinuous`).
* Invariant means: linear, positive, normalised (`ν 1 = 1`) functionals on `ℓ∞Γ`, invariant under the
  action `(s • f)(x) = f(s⁻¹ x)`. They are automatically norm-continuous. Extremal = extreme point of the
  (convex) set of invariant means.
* `L²(ν)` is the Hilbert space completion of `ℓ∞Γ` for `‖f‖² = ν(f²)`; the topology on cocycles is
  that of pointwise convergence on `Γ`. The class `[σ]` vanishes in `H̄¹(Γ, L²(ν))` iff `σ` is in the
  closure of the coboundaries `s ↦ ξ - s • ξ`, `ξ ∈ L²(ν)`, i.e. iff for every finite `F ⊆ Γ` and every
  `ε > 0` some `ξ` has `‖σ(s) - (ξ - s • ξ)‖² < ε` for all `s ∈ F`. As `ℓ∞Γ` is dense in `L²(ν)` and
  `‖ξ - s • ξ‖ ≤ 2 ‖ξ‖`, `ξ` may be taken in `ℓ∞Γ`: that is `ReducedClassNonzero` below.
-/

namespace OMA.S_mo_474505

open scoped ENNReal

/-- `ℓ∞Γ`, real valued. -/
abbrev Linf (Γ : Type) : Type := lp (fun _ : Γ => ℝ) ∞

/-- The left translation action on `ℓ∞Γ`: `(s • f)(x) = f(s⁻¹ x)`. -/
def translate {Γ : Type} [Group Γ] (s : Γ) (f : Linf Γ) : Linf Γ :=
  ⟨fun x => f (s⁻¹ * x), by
    refine memℓp_infty_iff.mpr ((memℓp_infty_iff.mp (lp.memℓp f)).mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨s⁻¹ * x, rfl⟩⟩

/-- `q` is coarse (uniformly bornologous) for the right-invariant word metric of `Γ`. -/
def IsCoarse {Γ : Type} [Group Γ] (q : Γ → ℝ) : Prop :=
  ∀ s : Γ, ∃ C : ℝ, ∀ x : Γ, |q (s * x) - q x| ≤ C

/-- `q` is co-coarsely continuous with some constant `K`. -/
def IsCoCoarselyContinuous {Γ : Type} [Group Γ] (q : Γ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ r : ℝ, 0 < r → ∃ F : Finset Γ, ∀ x : Γ, ∀ y : ℝ, |y - q x| < r →
    ∃ s ∈ F, |q (s * x) - y| ≤ K

/-- A coarse quotient map `Γ → ℝ`. -/
def IsCoarseQuotientMap {Γ : Type} [Group Γ] (q : Γ → ℝ) : Prop :=
  IsCoarse q ∧ IsCoCoarselyContinuous q

/-- The 1-cocycle `σ(s) = q - s • q`, i.e. `σ(s)(x) = q x - q (s⁻¹ x)`, bounded because `q` is coarse. -/
def sigma {Γ : Type} [Group Γ] (q : Γ → ℝ) (hq : IsCoarse q) (s : Γ) : Linf Γ :=
  ⟨fun x => q x - q (s⁻¹ * x), by
    obtain ⟨C, hC⟩ := hq s⁻¹
    refine memℓp_infty_iff.mpr ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h := hC x
    show ‖q x - q (s⁻¹ * x)‖ ≤ C
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h⟩

/-- The set of (left) invariant means on `ℓ∞Γ`. -/
def invariantMeans (Γ : Type) [Group Γ] : Set (Linf Γ → ℝ) :=
  {ν | (∀ f g : Linf Γ, ν (f + g) = ν f + ν g) ∧ (∀ (c : ℝ) (f : Linf Γ), ν (c • f) = c * ν f) ∧
    (∀ f : Linf Γ, (∀ x, 0 ≤ f x) → 0 ≤ ν f) ∧ ν 1 = 1 ∧
    (∀ (s : Γ) (f : Linf Γ), ν (translate s f) = ν f)}

/-- `[σ] ≠ 0` in the reduced cohomology `H̄¹(Γ, L²(ν))`: `σ` is not a limit, uniformly on finite sets,
of coboundaries `s ↦ f - s • f` in the norm `‖g‖² = ν(g²)` of `L²(ν)` (see the header). -/
def ReducedClassNonzero {Γ : Type} [Group Γ] (ν : Linf Γ → ℝ) (σ : Γ → Linf Γ) : Prop :=
  ¬ ∀ F : Finset Γ, ∀ ε : ℝ, 0 < ε → ∃ f : Linf Γ, ∀ s ∈ F,
      ν ((σ s - (f - translate s f)) * (σ s - (f - translate s f))) < ε

/-- For every finitely generated group `Γ`, coarse quotient map `q : Γ → ℝ` and extremal invariant mean
`ν` on `ℓ∞Γ` (so `Γ` is amenable): (1) `[σ] ≠ 0` in `H̄¹(Γ, L²(ν))` and (2) `ν ∘ σ ≠ 0`. -/
theorem main :
    ∀ (Γ : Type) [Group Γ] [Group.FG Γ] (q : Γ → ℝ) (hq : IsCoarseQuotientMap q),
      ∀ ν : Linf Γ → ℝ, ν ∈ (invariantMeans Γ).extremePoints ℝ →
        ReducedClassNonzero ν (sigma q hq.1) ∧ ∃ s : Γ, ν (sigma q hq.1 s) ≠ 0 := by
  sorry

end OMA.S_mo_474505
