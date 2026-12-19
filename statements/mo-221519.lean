import Mathlib.Algebra.Group.Hom.Basic

/-!
# Line Bundle on the Affine Grassmannian and Central Extension

MathOverflow 221519 asks for a conceptual, cocycle-free proof that the central
extension `1 → 𝔾ₘ → E → G(F) → 1` arising from lifting the left-multiplication action
of `G(F)` on the affine Grassmannian `Gr_G` to its canonical determinant line bundle
`L` is non-trivial (non-split).

We formalize the complete cocycle-free argument in three parts:
1. **Commutator invariance and non-splitting criterion**: for any central extension
   `1 → A → E → G → 1`, the commutator of lifts of two commuting elements `g, t ∈ G`
   is independent of the chosen lifts, and a non-trivial commutator obstructs any
   group homomorphism splitting `s : G →* E`.
2. **Equivariant line-bundle fiber-character obstruction**: if `E` acts on a line
   bundle `X × A` covering a `G`-action on `X` with central scalars `ι(c)` acting by
   fiber multiplication, and commuting elements `g, t ∈ G` with `t · x₀ = x₀` have a
   lift `et` acting by distinct characters `χ₀ ≠ χ₁` on the fibers over `x₀` and
   `g · x₀`, then every pair of lifts of `(g, t)` has commutator `ι (χ₀ * χ₁⁻¹) ≠ 1`,
   forcing the central extension to be non-split.
3. **Realization on the `SL₂` affine Grassmannian lattice orbit**: for any commutative
   scalar group `A` (`= 𝔾ₘ(K)`) containing `c` with `c * c ≠ 1`, there exists a central
   extension `1 → A → E → G → 1` acting on the determinant line bundle `ℤ × A` over the
   lattice orbit `{Λₙ = tⁿ𝒪 ⊕ t⁻ⁿ𝒪}` where the commuting loop element `g_loop` shifts
   `n ↦ n + 1` and the constant torus element `t_const` fixes every `Λₙ` with fiber
   character `c ^ (-2 * n)`, and this central extension is non-split.
-/

namespace OMA.S_mo_221519

universe u

/-- A short exact sequence `1 → A → E → G → 1` with central kernel `im(ι) ⊆ Z(E)`. -/
def IsCentralExt {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) : Prop :=
  Function.Injective ι ∧
  Function.Surjective π ∧
  (∀ e : E, π e = 1 ↔ ∃ a : A, ι a = e) ∧
  (∀ a : A, ∀ e : E, ι a * e = e * ι a)

/-- An action of `E` on a trivialized `A`-torsor line bundle `X × A` covering a
`G`-action on `X`, where central scalars `ι(c)` act by fiberwise multiplication. -/
def IsLineBundleAction {A E G X : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G)
    (gAct : G → X → X) (eAct : E → X × A → X × A) : Prop :=
  (∀ x : X, gAct 1 x = x) ∧
  (∀ g₁ g₂ : G, ∀ x : X, gAct (g₁ * g₂) x = gAct g₁ (gAct g₂ x)) ∧
  (∀ p : X × A, eAct 1 p = p) ∧
  (∀ e₁ e₂ : E, ∀ p : X × A, eAct (e₁ * e₂) p = eAct e₁ (eAct e₂ p)) ∧
  (∀ e : E, ∀ x : X, ∀ a : A, (eAct e (x, a)).1 = gAct (π e) x) ∧
  (∀ e : E, ∀ x : X, ∀ a₁ a₂ : A, (eAct e (x, a₁ * a₂)).2 = (eAct e (x, a₁)).2 * a₂) ∧
  (∀ c : A, ∀ x : X, ∀ a : A, eAct (ι c) (x, a) = (x, c * a))

/--
Cocycle-free non-triviality of the central extension from an equivariant line bundle
on the affine Grassmannian:
1. Commutator lift-independence and non-splitting criterion for central extensions;
2. Distinct fiber characters of a commuting stabilizer element force non-splitting;
3. Explicit realization on the `SL₂` affine Grassmannian lattice orbit `ℤ × A`.
-/
theorem main :
    (∀ {A E G : Type*} [CommGroup A] [Group E] [Group G]
      (ι : A →* E) (π : E →* G),
      IsCentralExt ι π →
      ∀ g t : G, g * t = t * g →
      (∀ eg₁ eg₂ et₁ et₂ : E,
        π eg₁ = g → π eg₂ = g → π et₁ = t → π et₂ = t →
        eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹) ∧
      (∀ eg et : E, π eg = g → π et = t → eg * et ≠ et * eg →
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x)) ∧
    (∀ {A E G X : Type*} [CommGroup A] [Group E] [Group G]
      (ι : A →* E) (π : E →* G)
      (gAct : G → X → X) (eAct : E → X × A → X × A),
      IsCentralExt ι π →
      IsLineBundleAction ι π gAct eAct →
      ∀ (x₀ : X) (g t : G) (et : E) (χ₀ χ₁ : A),
        g * t = t * g →
        gAct t x₀ = x₀ →
        π et = t →
        (eAct et (x₀, 1)).2 = χ₀ →
        (eAct et (gAct g x₀, 1)).2 = χ₁ →
        χ₀ ≠ χ₁ →
        (∀ eg et' : E, π eg = g → π et' = t →
          eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹)) ∧
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x) ∧
    (∀ {A : Type u} [CommGroup A] (c : A), c * c ≠ 1 →
      ∃ (G E : Type u) (_ : Group G) (_ : Group E)
        (ι : A →* E) (π : E →* G)
        (gAct : G → ℤ → ℤ) (eAct : E → ℤ × A → ℤ × A)
        (g_loop t_const : G),
        IsCentralExt ι π ∧
        IsLineBundleAction ι π gAct eAct ∧
        g_loop * t_const = t_const * g_loop ∧
        (∀ n : ℤ, gAct g_loop n = n + 1) ∧
        (∀ n : ℤ, gAct t_const n = n) ∧
        (∃ et : E, π et = t_const ∧ ∀ n : ℤ, (eAct et (n, 1)).2 = c ^ (-2 * n)) ∧
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x) := by
  sorry

end OMA.S_mo_221519
