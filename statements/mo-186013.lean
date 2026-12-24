import Mathlib

open scoped Manifold ContDiff Topology unitInterval
open Filter

noncomputable section
namespace OMA.S_mo_186013
namespace SemiFlat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  (V : Type) [TopologicalSpace V] [ChartedSpace H V] [IsManifold J ∞ V]

/-- A Hermitian line in unitary Čech coordinates. The convention is z_i = g_ij z_j.
All chart data outside their specified open sets are ignored. -/
structure Line (ι : Type) where
  U : ι → Set V
  opened : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → V → ℂ
  smooth : ∀ i j, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (g i j) (U i ∩ U j)
  unitary : ∀ i j x, x ∈ U i → x ∈ U j → ‖g i j x‖ = 1
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    g i j x * g j k x = g i k x

structure DiffLoop where
  F : I → (V ≃ₘ⟮J, J⟯ V)
  cont : Continuous (fun q : I × V => F q.1 q.2)
  start : ∀ x, F 0 x = x
  finish : ∀ x, F 1 x = x

variable {J V} {ι : Type}

def DiffLoop.orbit (D : DiffLoop J V) (x : V) : Path x x where
  toFun t := D.F t x
  continuous_toFun := D.cont.comp (continuous_id.prodMk continuous_const)
  source' := D.start x
  target' := D.finish x

/-- A change of unitary frames on the same line. The cover can be chosen
arbitrarily fine when presenting the bundle. -/
def Reframe (L B : Line J V ι) : Prop :=
  L.U = B.U ∧ ∃ b : ι → V → ℂ, (∀ i, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (b i) (L.U i)) ∧
    (∀ i x, x ∈ L.U i → ‖b i x‖ = 1) ∧
    ∀ i j x, x ∈ L.U i → x ∈ L.U j → b i x * L.g i j x = B.g i j x * b j x

/-- A discrete reduction of the line: on a covering space there are
locally constant unit coordinates gluing to a section of the pulled-back line. -/
def Reduction {P : Type} [TopologicalSpace P] (p : P → V) (B : Line J V ι) : Prop :=
  ∃ r : ι → P → ℂ, (∀ i a, p a ∈ B.U i → ‖r i a‖ = 1) ∧
    (∀ i a, p a ∈ B.U i → ∀ᶠ b in 𝓝 a, r i b = r i a) ∧
    ∀ i j a, p a ∈ B.U i → p a ∈ B.U j → r i a = B.g i j (p a) * r j a

/-- Only the evaluation classes in the fundamental group enter this test.
It suffices that each class fixes one sheet over its basepoint. -/
def Criterion (L : Line J V ι) (c : ∀ x : V, Path.Homotopic.Quotient x x) : Prop :=
  ∃ (B : Line J V ι), Reframe L B ∧
    ∃ (P : Type) (_ : TopologicalSpace P) (p : P → V) (h : IsCoveringMap p),
      Reduction p B ∧ ∀ x, ∃ a : p ⁻¹' {x}, h.monodromy (c x) a = a

/-- Local forms of d + A, with the skew-Hermitian and change-of-frame laws. -/
structure Connection (B : Line J V ι) where
  A : ι → (x : V) → TangentSpace J x →L[ℝ] ℂ
  smooth : ∀ i, ContMDiffOn J.tangent 𝓘(ℝ, ℂ) ∞
    (fun q : TangentBundle J V => A i q.1 q.2) {q | q.1 ∈ B.U i}
  skew : ∀ i x, x ∈ B.U i → ∀ v, (A i x v).re = 0
  glue : ∀ i j x, x ∈ B.U i → x ∈ B.U j → ∀ v,
    mvfderiv J (B.g i j) x v + A i x v * B.g i j x = B.g i j x * A j x v

variable {B : Line J V ι} {x : V}

/-- Local scalar parallel transport by the exponential of the negative line integral.
For the zero local forms this extends to continuous paths. -/
def Horizontal (C : Connection B) (γ : Path x x) (z : ι → I → ℂ) : Prop :=
  (∀ i j t, γ t ∈ B.U i → γ t ∈ B.U j → z i t = B.g i j (γ t) * z j t) ∧
  ∀ i t, γ t ∈ B.U i → ∀ᶠ (s : I) in 𝓝 t,
    IntervalIntegrable (fun u : ℝ => C.A i (γ.extend u)
      (mfderiv 𝓘(ℝ, ℝ) J γ.extend u 1)) MeasureTheory.volume (t : ℝ) (s : ℝ) ∧
    z i s = Complex.exp (-(∫ u in (t : ℝ)..(s : ℝ),
      C.A i (γ.extend u) (mfderiv 𝓘(ℝ, ℝ) J γ.extend u 1))) * z i t

/-- Every initial scalar has a horizontal lift, and every such lift
returns the initial scalar in the same chart. -/
def IdentityHolonomy (C : Connection B) (γ : Path x x) : Prop :=
  ∀ i, x ∈ B.U i → ∀ w : ℂ,
    (∃ z, Horizontal C γ z ∧ z i 0 = w) ∧
    ∀ z, Horizontal C γ z → z i 0 = w → z i 1 = w

def HasSemiFlat (L : Line J V ι) (D : DiffLoop J V) : Prop :=
  ∃ B, Reframe L B ∧ ∃ C : Connection B, ∀ x, IdentityHolonomy C (D.orbit x)

end SemiFlat
open SemiFlat

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold J ∞ V]
    {ι : Type} (L : Line J V ι) (D : DiffLoop J V),
    Criterion L (fun x => Path.Homotopic.Quotient.mk (D.orbit x)) → HasSemiFlat L D := by sorry

end OMA.S_mo_186013
