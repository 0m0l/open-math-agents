import Mathlib

/-!
# Kahler property and finite covering

Source: https://mathoverflow.net/questions/410249
Credit: @qadmium
Darboux charts specify the given symplectic form. In holomorphic coordinates the pulled-back form must be invariant under multiplication by i and positive on (u, iu) for nonzero u. Positivity forces the smooth coordinate maps to have invertible derivatives. The base can have an independently chosen complex atlas.
-/

namespace OMA.S_mo_410249

open scoped Manifold ContDiff

abbrev E (n : ℕ) := Fin n → ℂ

def standardForm {n : ℕ} (u v : E n) : ℝ :=
  ∑ i, ((u i).re * (v i).im - (u i).im * (v i).re)

def DarbouxAtlas (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∀ e ∈ atlas (E n) M, ∀ d ∈ atlas (E n) M, ∀ z ∈ e.target, e.symm z ∈ d.source →
    let L := fderiv ℝ (d ∘ e.symm) z
    ∀ u v, standardForm (L u) (L v) = standardForm u v

def KahlerPullback (n : ℕ) {M Y : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [TopologicalSpace Y] (p : Y → M) : Prop :=
  ∃ _ : ChartedSpace (E n) Y, IsManifold 𝓘(ℂ, E n) ω Y ∧
    ∀ c ∈ atlas (E n) Y, ∀ e ∈ atlas (E n) M,
      let U := c.target ∩ (p ∘ c.symm) ⁻¹' e.source
      let f := e ∘ p ∘ c.symm
      ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U,
        let L := fderiv ℝ f z
        let w := fun u v => standardForm (L u) (L v)
        (∀ u v, w (Complex.I • u) (Complex.I • v) = w u v) ∧
        ∀ u, u ≠ 0 → 0 < w u (Complex.I • u)

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
      DarbouxAtlas n M →
      ∀ (Y : Type) [TopologicalSpace Y] (p : Y → M),
        IsCoveringMap p → Function.Surjective p → (∀ x, Set.Finite {y | p y = x}) →
        KahlerPullback n p → KahlerPullback n (id : M → M) := by
  sorry

end OMA.S_mo_410249
