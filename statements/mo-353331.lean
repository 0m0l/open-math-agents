import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# MathOverflow 353331: On the role of `◇` (Jensen's diamond principle)

Source: https://mathoverflow.net/questions/353331

MathOverflow 353331 discusses Jensen's combinatorial principle `◇` on `ω₁`, its structural
equivalents, and its consequences (starting with `◇ → CH`).

We formalize `ω₁ = Ordinal.omega.{0} 1`, the club filter and stationary sets on `ω₁`,
Jensen's diamond `◇` (`Diamond`), Kunen's countable-family diamond `◇⁻` (`DiamondMinus`),
and function-guessing diamond (`DiamondFunc`) using native Mathlib ordinals and cardinals,
and state four foundational theorems:
1. The club filter on `ω₁` contains all tails `Set.Ioo α₀ ω₁` and is closed under countable
   intersections (`⋂ n : ℕ, C n`).
2. Jensen's theorem: `◇` implies the Continuum Hypothesis (`Cardinal.continuum = Cardinal.aleph 1`).
3. Kunen's equivalence theorem: `◇ ↔ ◇⁻`.
4. Function-guessing equivalence: `◇` is equivalent to guessing every function `f : ω₁ → ω₁`
   on a stationary subset of `ω₁`.
-/

namespace OMA.S_mo_353331

/-- The first uncountable ordinal `ω₁` in `Type 0`. -/
noncomputable abbrev omega1 : Ordinal.{0} := Ordinal.omega.{0} 1

/-- A club (closed unbounded) subset of `ω₁`: every element lies below `ω₁`, it is unbounded
below `ω₁`, and it contains every ordinal `α < ω₁` that is a limit point of `C`. -/
def IsClub (C : Set Ordinal.{0}) : Prop :=
  (∀ α ∈ C, α < omega1) ∧
  (∀ α < omega1, ∃ β ∈ C, α < β) ∧
  (∀ α < omega1, (∃ β ∈ C, β < α) → (∀ γ < α, ∃ β ∈ C, γ < β ∧ β < α) → α ∈ C)

/-- A subset `S` of `ω₁` is stationary if it intersects every club subset of `ω₁`. -/
def IsStationary (S : Set Ordinal.{0}) : Prop :=
  ∀ C : Set Ordinal.{0}, IsClub C → ∃ α ∈ C, α ∈ S

/-- Jensen's diamond principle `◇`: there exists a sequence `⟨A_α : α < ω₁⟩` with
`A_α ⊆ α` such that every subset `X ⊆ ω₁` is guessed stationarily often. -/
def Diamond : Prop :=
  ∃ A : Ordinal.{0} → Set Ordinal.{0},
    (∀ α < omega1, A α ⊆ Set.Iio α) ∧
    ∀ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 →
      IsStationary { α : Ordinal.{0} | α < omega1 ∧ X ∩ Set.Iio α = A α }

/-- Kunen's weak diamond principle `◇⁻`: each `α < ω₁` is assigned a countable family
`⟨B(α, n) : n ∈ ℕ⟩` of subsets of `α` that guesses every `X ⊆ ω₁` stationarily often. -/
def DiamondMinus : Prop :=
  ∃ B : Ordinal.{0} → ℕ → Set Ordinal.{0},
    (∀ α < omega1, ∀ n : ℕ, B α n ⊆ Set.Iio α) ∧
    ∀ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 →
      IsStationary { α : Ordinal.{0} | α < omega1 ∧ ∃ n : ℕ, X ∩ Set.Iio α = B α n }

/-- Function-guessing form of `◇`: there exists a sequence of functions `⟨G_α : α < ω₁⟩`
that agrees with every function `f : ω₁ → ω₁` on initial segments stationarily often. -/
def DiamondFunc : Prop :=
  ∃ G : Ordinal.{0} → (Ordinal.{0} → Ordinal.{0}),
    ∀ f : Ordinal.{0} → Ordinal.{0}, (∀ ξ < omega1, f ξ < omega1) →
      IsStationary { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, f ξ = G α ξ }

/-- Main theorem for MathOverflow 353331:
1. Tail clubs and countable-intersection closure of the club filter on `ω₁`.
2. Jensen's theorem: `◇` implies the Continuum Hypothesis (`2^ℵ₀ = ℵ₁`).
3. Kunen's equivalence: `◇ ↔ ◇⁻`.
4. Function-guessing equivalence: `◇ ↔ DiamondFunc`. -/
theorem main :
    (∀ α₀ < omega1, IsClub (Set.Ioo α₀ omega1)) ∧
    (∀ C : ℕ → Set Ordinal.{0}, (∀ n : ℕ, IsClub (C n)) → IsClub (⋂ n : ℕ, C n)) ∧
    (Diamond → Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ∧
    (Diamond ↔ DiamondMinus) ∧
    (Diamond ↔ DiamondFunc) := by
  sorry

end OMA.S_mo_353331
