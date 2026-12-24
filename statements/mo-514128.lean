import Mathlib

/-!
# All $CY4$ have even third Chern class?

Source: https://mathoverflow.net/questions/514128
Credit: @qadmium
Conventions: smooth projective over ℂ with trivial canonical bundle, as in the author's
MO 514126 and arXiv:2610.02061 §1.2. Projectivity uses a holomorphic embedding (Chow).
In real dimension eight with c₁ = 0, the Wu pairing determines c₃ mod 2 by
a w₆ = a² w₄ = a⁴ in H⁸ for all a in H² with mod-two coefficients (Milnor–Stasheff,
§11, and arXiv:0710.0734 p. 7). Divisibility by 2 is equivalent to zero reduction,
including on torsion. Cochains use the Alexander–Whitney cup product.
-/

namespace OMA.S_mo_514128

open scoped Manifold ContDiff

abbrev V := Fin 4 → ℂ

def IsProjective (X : Type) [TopologicalSpace X] [ChartedSpace V X] : Prop :=
  ∃ (N : ℕ) (p : X → Fin (N + 1) → ℂ),
    (∀ x, p x ≠ 0) ∧
    (∀ x y, (∃ a : ℂ, p x = a • p y) → x = y) ∧
    ∀ e ∈ atlas V X, ∀ i : Fin (N + 1),
      let U := {z ∈ e.target | p (e.symm z) i ≠ 0}
      let g := fun z => (p (e.symm z) i)⁻¹ • p (e.symm z)
      IsOpen U ∧ ContDiffOn ℂ ω g U ∧
        ∀ z ∈ U, Function.Injective (fderiv ℂ g z)

def TrivialCanonical (X : Type) [TopologicalSpace X] [ChartedSpace V X] : Prop :=
  ∃ h : OpenPartialHomeomorph X V → V → ℂ,
    ∀ e ∈ atlas V X, ContDiffOn ℂ ω (h e) e.target ∧
      ∀ z ∈ e.target, h e z ≠ 0 ∧
        ∀ d ∈ atlas V X, e.symm z ∈ d.source →
          h e z = h d (d (e.symm z)) * LinearMap.det (fderiv ℂ (d ∘ e.symm) z).toLinearMap

abbrev Simplex (X : Type) [TopologicalSpace X] (p : ℕ) :=
  C(↥(stdSimplex ℝ (Fin (p + 1))), X)

abbrev Cochain (X : Type) [TopologicalSpace X] (p : ℕ) := Simplex X p → ZMod 2

variable {X : Type} [TopologicalSpace X] {p q : ℕ}

noncomputable def face (σ : Simplex X q) (ι : Fin (p + 1) → Fin (q + 1)) : Simplex X p :=
  σ.comp ⟨stdSimplex.map ι, stdSimplex.continuous_map ι⟩

noncomputable def δ (u : Cochain X p) : Cochain X (p + 1) :=
  fun σ => ∑ i : Fin (p + 2), u (face σ i.succAbove)

noncomputable def cup (u : Cochain X p) (v : Cochain X q) : Cochain X (p + q) :=
  fun σ =>
    u (face σ (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right p q)))) *
    v (face σ (Fin.natAdd p))

def RepresentsThirdChernModTwo (c : Cochain X 6) : Prop :=
  δ c = 0 ∧ ∀ a : Cochain X 2, δ a = 0 →
    ∃ b : Cochain X 7, cup a c - cup (cup a a) (cup a a) = δ b

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
      ∃ c : Cochain X 6, RepresentsThirdChernModTwo c ∧ ∃ b : Cochain X 5, c = δ b := by
  sorry

end OMA.S_mo_514128
