import Mathlib

/-!
# Compact induction as a tensor product

Source: https://mathoverflow.net/questions/391013

For a locally profinite group `G`, a closed subgroup `H`, and left Haar
measures on both groups, the proposed isomorphism identifies compact
induction of a smooth representation `σ` with the balanced tensor
product of the full Hecke algebra of `G` and `σ` over the full Hecke
algebra of `H`. The proposed right action is
`(f ⋅ φ)(g) = ∫ h, φ(h) f(hg) dμ_H(h)`.

We use the usual complex coefficients. The left Hecke action is integrated
right translation in the function model, so equivariance can be expressed
using right translation itself. Compact induction requires left
`H`-equivariance, right invariance under one compact open subgroup for
each function, and compact support in `H ∖ G`. The proposed isomorphisms
are natural in the smooth representation. We state the balanced tensor
product through its universal property.
-/

namespace OMA.S_mo_391013

open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The underlying vector space of the full Hecke algebra. -/
def Hecke (G : Type) [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.comp₂ hg.1 (fun x y => x + y), hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

instance heckeCoeFun (G : Type) [TopologicalSpace G] :
    CoeFun (Hecke G) (fun _ => G → ℂ) := ⟨Subtype.val⟩

def Smooth (H : Subgroup G) (σ : H →* (W →ₗ[ℂ] W)) : Prop :=
  ∀ w : W, ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
    ∀ h : K, σ (h : H) w = w

def CompactInduced (H : Subgroup G) (σ : H →* (W →ₗ[ℂ] W)) (f : G → W) : Prop :=
  (∀ (h : H) (g : G), f ((h : G) * g) = σ h (f g)) ∧
  (∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ (g : G) (k : K),
    f (g * (k : G)) = f g) ∧
  IsCompact (Quotient.mk (QuotientGroup.rightRel H) '' Function.support f)

/-- Integrate the orbit map algebraically on the support of the test function.
Smoothness makes the orbit map take finitely many values on that compact set. -/
noncomputable def integrated {H : Subgroup G} [MeasurableSpace H] (μ : Measure H)
    (σ : H →* (W →ₗ[ℂ] W)) (φ : Hecke H) (w : W) : W := by
  classical
  exact ∑ᶠ v : W, (∫ h : H, if σ h w = v then φ h else 0 ∂μ) • v

noncomputable def rightAction {H : Subgroup G} [MeasurableSpace H] (μ : Measure H)
    (φ : Hecke H) (f : Hecke G) (g : G) : ℂ :=
  ∫ h : H, φ h * f ((h : G) * g) ∂μ

/-- A bilinear map is balanced for the stated Hecke actions. -/
def IsBalanced {H : Subgroup G} [MeasurableSpace H] (μ : Measure H)
    (σ : H →* (W →ₗ[ℂ] W)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Hecke G →ₗ[ℂ] W →ₗ[ℂ] V) : Prop :=
  ∀ (φ : Hecke H) (f r : Hecke G) (w : W),
    (∀ g, r g = rightAction μ φ f g) →
    B r w = B f (integrated μ σ φ w)

/-- The tensor product is characterized by the spanning property and
unique factorization of balanced bilinear maps. -/
def pureSpan (B : Hecke G →ₗ[ℂ] W →ₗ[ℂ] (G → W)) : Submodule ℂ (G → W) :=
  Submodule.span ℂ {u | ∃ (f : Hecke G) (w : W), u = B f w}

def generator (B : Hecke G →ₗ[ℂ] W →ₗ[ℂ] (G → W)) (f : Hecke G) (w : W) : pureSpan B :=
  ⟨B f w, Submodule.subset_span ⟨f, w, rfl⟩⟩

structure Comparison {H : Subgroup G} [MeasurableSpace H] (μ : Measure H)
    (σ : H →* (W →ₗ[ℂ] W)) where
  generate : Hecke G →ₗ[ℂ] W →ₗ[ℂ] (G → W)
  balanced : IsBalanced μ σ generate
  range_eq : (pureSpan generate : Set (G → W)) = {f | CompactInduced H σ f}
  equivariant : ∀ (t : G) (f r : Hecke G) (w : W),
    (∀ g, r g = f (g * t)) → ∀ g, generate r w g = generate f w (g * t)
  universal : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (B : Hecke G →ₗ[ℂ] W →ₗ[ℂ] V), IsBalanced μ σ B →
    ∃! L : pureSpan generate →ₗ[ℂ] V, ∀ f w, L (generator generate f w) = B f w

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (_ : IsClosed (H : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
    ∃ C : ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (σ : H →* (W →ₗ[ℂ] W)), Smooth H σ → Comparison μH σ,
      ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ρ : H →* (V →ₗ[ℂ] V)) (σ : H →* (W →ₗ[ℂ] W))
        (hρ : Smooth H ρ) (hσ : Smooth H σ) (L : V →ₗ[ℂ] W),
        (∀ h v, L (ρ h v) = σ h (L v)) →
        ∀ (f : Hecke G) (v : V) (g : G),
          L ((C V ρ hρ).generate f v g) =
            (C W σ hσ).generate f (L v) g := by
  sorry

end OMA.S_mo_391013
