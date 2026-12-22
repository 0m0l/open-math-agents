import Mathlib

/-!
# Restriction function as a Morse function

Source: https://mathoverflow.net/questions/398277

Every smooth embedding of a closed surface into real three-space admits a smooth
isotopy through embeddings for which the restriction of any given ambient Morse
function to the final embedded surface is Morse. Here closed means compact and
without boundary. The restriction is expressed by pullback along the final embedding.
-/

open Set Topology
open scoped ContDiff

namespace OMA.S_mo_398277

abbrev Coordinates := Fin 2 → ℝ
abbrev Ambient := Fin 3 → ℝ

/-- At a critical point the Hessian has zero kernel. -/
def MorseAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : Prop :=
  fderiv ℝ f x = 0 →
    ∀ w : E, (∀ v : E, fderiv ℝ (fderiv ℝ f) x v w = 0) → w = 0

def AmbientMorse (h : Ambient → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ ∀ x, MorseAt h x

variable {M : Type} [TopologicalSpace M] [ChartedSpace Coordinates M]

def SmoothSurfaceMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → E) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (f ∘ (chartAt Coordinates p).symm)
    (chartAt Coordinates p).target

/-- A topological embedding that is smooth and immersive in the surface charts. -/
def SurfaceEmbedding (e : M → Ambient) : Prop :=
  IsEmbedding e ∧ SmoothSurfaceMap e ∧
    ∀ (p : M) (x : Coordinates), x ∈ (chartAt Coordinates p).target →
      Function.Injective (fderiv ℝ (e ∘ (chartAt Coordinates p).symm) x)

def SurfaceMorse (f : M → ℝ) : Prop :=
  SmoothSurfaceMap f ∧
    ∀ p : M, ∃ q : M, p ∈ (chartAt Coordinates q).source ∧
      MorseAt (f ∘ (chartAt Coordinates q).symm) (chartAt Coordinates q p)

def SmoothIsotopy (e : M → Ambient) (F : ℝ → M → Ambient) : Prop :=
  F 0 = e ∧
    (∀ t ∈ Icc (0 : ℝ) 1, SurfaceEmbedding (F t)) ∧
    ∀ q : M, ContDiffOn ℝ ∞
      (fun z : ℝ × Coordinates => F z.1 ((chartAt Coordinates q).symm z.2))
      (Icc (0 : ℝ) 1 ×ˢ (chartAt Coordinates q).target)

theorem main : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace Coordinates M] [IsManifold (modelWithCornersSelf ℝ Coordinates) ∞ M]
    (e : M → Ambient), SurfaceEmbedding e → ∀ h : Ambient → ℝ, AmbientMorse h →
    ∃ F : ℝ → M → Ambient, SmoothIsotopy e F ∧ SurfaceMorse (h ∘ F 1) := by
  sorry

end OMA.S_mo_398277
