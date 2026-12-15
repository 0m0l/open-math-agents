import Mathlib

/-!
# A continuous derivation `C^∞(M) → C^∞(M)'` need not be of the form `a ↦ Ψ(· · D̃ a)`
Source: https://mathoverflow.net/questions/80189

For a compact connected oriented manifold `M` (the asker has a compact connected Lie group in mind) and
`A = C^∞(M)` with its Fréchet topology, the asker studies continuous bilinear forms `D : A × A → ℝ` with
`D(fg)(h) = D(g)(hf) + D(f)(gh)` (continuous derivations `A → A'`), and hopes to show that every such `D`
has the form `D(a)(b) = Ψ(b · D̃(a))` for a continuous derivation `D̃ : A → A` (a vector field) and some
`Ψ ∈ A'`.

Here `M` is the compact connected Lie group `T² = ℝ²/ℤ²`; `A` is the algebra of smooth `ℤ²`-periodic functions
`ℝ × ℝ → ℝ` (`IsSmoothPer`) with the Fréchet topology given by the seminorms
`sup_{j ≤ k, x} ‖D^j f(x)‖` (`Bd k f M` says that this seminorm is at most `M`). Continuity of a bilinear
form / linear functional / linear map is expressed by the existence of `k`, `C` with the corresponding
bound.

`main` says that the hoped-for statement is FALSE: it is not the case that every continuous bilinear
derivation `D` admits a continuous derivation `D̃ : A → A` and a continuous functional `Ψ` with
`D a b = Ψ (b * D̃ a)` for all `a b ∈ A`.
(The proof exhibits `D a b = b(p) ∂₁a(p) + ∫_{[0,1]²} b ∂₂a` and shows that already for arbitrary maps
`D̃ : A → A` and arbitrary linear `Ψ` no such pair exists.)
-/

namespace OMA.S_mo_80189

/-- Smooth functions on the torus `ℝ²/ℤ²`, as smooth `ℤ²`-periodic functions on `ℝ × ℝ`. -/
def IsSmoothPer (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ (∀ x y, f (x + 1, y) = f (x, y)) ∧
    (∀ x y, f (x, y + 1) = f (x, y))

/-- All derivatives of `f` of order at most `k` are bounded by `M` (a seminorm of the Fréchet topology). -/
def Bd (k : ℕ) (f : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M

theorem main :
    ¬ ∀ D : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ,
      -- `D` is bilinear on `A × A`
      ((∀ f f' g, IsSmoothPer f → IsSmoothPer f' → IsSmoothPer g → D (f + f') g = D f g + D f' g) ∧
        (∀ (c : ℝ) f g, IsSmoothPer f → IsSmoothPer g → D (c • f) g = c * D f g) ∧
        (∀ f g g', IsSmoothPer f → IsSmoothPer g → IsSmoothPer g' → D f (g + g') = D f g + D f g') ∧
        (∀ (c : ℝ) f g, IsSmoothPer f → IsSmoothPer g → D f (c • g) = c * D f g)) →
      -- `D` is continuous
      (∃ (k : ℕ) (C : ℝ), ∀ f g, IsSmoothPer f → IsSmoothPer g → ∀ M N : ℝ, Bd k f M → Bd k g N →
        |D f g| ≤ C * M * N) →
      -- the derivation identity `D(fg)(h) = D(g)(hf) + D(f)(gh)`
      (∀ f g h, IsSmoothPer f → IsSmoothPer g → IsSmoothPer h →
        D (f * g) h = D g (h * f) + D f (g * h)) →
      -- the hoped-for conclusion: a continuous derivation `Dt : A → A` and a continuous `Ψ ∈ A'`
      ∃ (Dt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (Ψ : (ℝ × ℝ → ℝ) → ℝ),
        (∀ f, IsSmoothPer f → IsSmoothPer (Dt f)) ∧
        (∀ f f', IsSmoothPer f → IsSmoothPer f' → Dt (f + f') = Dt f + Dt f') ∧
        (∀ (c : ℝ) f, IsSmoothPer f → Dt (c • f) = c • Dt f) ∧
        (∀ f g, IsSmoothPer f → IsSmoothPer g → Dt (f * g) = f * Dt g + g * Dt f) ∧
        (∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∀ f, IsSmoothPer f → ∀ M : ℝ, Bd k f M → Bd m (Dt f) (C * M)) ∧
        (∀ f f', IsSmoothPer f → IsSmoothPer f' → Ψ (f + f') = Ψ f + Ψ f') ∧
        (∀ (c : ℝ) f, IsSmoothPer f → Ψ (c • f) = c * Ψ f) ∧
        (∃ (k : ℕ) (C : ℝ), ∀ f, IsSmoothPer f → ∀ M : ℝ, Bd k f M → |Ψ f| ≤ C * M) ∧
        (∀ a b, IsSmoothPer a → IsSmoothPer b → D a b = Ψ (b * Dt a)) := by
  sorry

end OMA.S_mo_80189
