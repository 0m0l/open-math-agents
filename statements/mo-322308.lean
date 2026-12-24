import Mathlib

/-!
Source: https://mathoverflow.net/questions/322308

Let a finite-rank real vector bundle over a smooth manifold have a linear connection.
A smooth covariant functor on finite-dimensional real vector spaces induces a connection on
the bundle with transition maps F(g). For a smooth contravariant functor the transition maps
are F(g⁻¹). In both cases the induced connection is locally d + D ∘ ω, where ω is the original
connection one-form and D is the derivative at the identity of the resulting map on invertible
endomorphisms. In the contravariant case D = −dF at the identity.

We use the transition-function presentation from the question. The cocycle convention is that
gᵢⱼ takes coordinates in j to coordinates in i. A smooth connection is given by smooth,
fiberwise linear one-forms satisfying ωᵢ gᵢⱼ + dgᵢⱼ = gᵢⱼ ωⱼ on the overlaps. Only the restriction
of the functor to endomorphisms of the typical fiber is used. Its identity, multiplication
and smoothness laws are the restrictions of the functor laws, with multiplication reversed
in the contravariant case. Units of the endomorphism algebra are the general linear group.

For the principal-bundle comparison, in each local trivialization the associated connection
for a smooth representation ρ has one-form dρ at the identity applied to the local principal
connection form. The theorem proves that the representation obtained by applying F to ρ is
smooth and its derivative at the identity is D ∘ dρ. Thus the two constructions use the same
transitions and the same connection forms for any principal bundle and connection.
-/

open scoped Manifold ContDiff
open Set

namespace OMA.S_mo_322308

noncomputable section

abbrev End (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure SmoothEndAction (V : Type*) (W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (contra : Bool) where
  map : End V → End W
  smooth : ContDiff ℝ ∞ map
  map_one : map 1 = 1
  map_mul : ∀ a b, map (a * b) = if contra then map b * map a else map a * map b

/-- Smooth near every unit and agrees there with the intended action on transition maps. -/
def action {contra : Bool} (F : SmoothEndAction V W contra) (a : End V) : End W :=
  if contra then F.map (Ring.inverse a) else F.map a

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

def transition {ι : Type*} (g : ι → ι → M → (End V)ˣ) (i j : ι) (x : M) : End V :=
  g i j x

structure BundleAtlas {ι : Type*} (U : ι → Set M) (g : ι → ι → M → (End V)ˣ) : Prop where
  openSet : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, End V) ∞ (transition g i j) (U i ∩ U j)
  ident : ∀ i x, x ∈ U i → g i i x = 1
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x

abbrev Forms (ι : Type*) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ι → (x : M) → TangentSpace I x →L[ℝ] End V

/-- The manifold differential with its target tangent space identified with the endomorphisms. -/
def dToEnd (f : M → End V) (x : M) : TangentSpace I x →L[ℝ] End V :=
  (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, End V) f x)

structure ConnectionInAtlas [IsManifold I ∞ M] {ι : Type*} (U : ι → Set M)
    (g : ι → ι → M → (End V)ˣ) (form : Forms (M := M) I ι V) : Prop where
  smooth : ∀ i, ContMDiffOn I.tangent 𝓘(ℝ, End V) ∞
    (fun p : TangentBundle I M => form i p.proj p.2) {p | p.proj ∈ U i}
  gauge : ∀ i j x, x ∈ U i → x ∈ U j → ∀ v : TangentSpace I x,
    form i x v * transition g i j x +
      dToEnd I (transition g i j) x v =
    transition g i j x * form j x v

theorem main :
    ∀ [FiniteDimensional ℝ E] [IsManifold I ∞ M]
      [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
      {ι : Type*} {K L G : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
      [FiniteDimensional ℝ K] [TopologicalSpace L] (J : ModelWithCorners ℝ K L)
      [Group G] [TopologicalSpace G] [ChartedSpace L G] [IsManifold J ∞ G]
      (contra : Bool) (F : SmoothEndAction V W contra) (U : ι → Set M)
      (g : ι → ι → M → (End V)ˣ) (form : Forms (M := M) I ι V),
      BundleAtlas I U g → ConnectionInAtlas I U g form →
    ∃ (φ : (End V)ˣ →* (End W)ˣ) (D : End V →L[ℝ] End W)
      (Ω : Forms (M := M) I ι W),
      (∀ a : (End V)ˣ, (φ a : End W) = action F a) ∧
      D = fderiv ℝ (action F) 1 ∧
      D = (if contra then -fderiv ℝ F.map 1 else fderiv ℝ F.map 1) ∧
      BundleAtlas I U (fun i j x => φ (g i j x)) ∧
      ConnectionInAtlas I U (fun i j x => φ (g i j x)) Ω ∧
      (∀ i x v, Ω i x v = D (form i x v)) ∧
      (∀ ρ : G →* (End V)ˣ,
        ContMDiff J 𝓘(ℝ, End V) ∞ (fun z => (ρ z : End V)) →
          ContMDiff J 𝓘(ℝ, End W) ∞ (fun z => (φ (ρ z) : End W)) ∧
          dToEnd J (fun z => (φ (ρ z) : End W)) 1 =
            D.comp (dToEnd J (fun z => (ρ z : End V)) 1)) := by
  sorry

end

end OMA.S_mo_322308
