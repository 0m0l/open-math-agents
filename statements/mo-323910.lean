import Mathlib

/-!
# Sheaves on Rectifiable Sets

Source: https://mathoverflow.net/questions/323910
Credit: @samuelkahessay

The question asks for a useful structure sheaf in geometric measure
theory and suggests Lipschitz maps in the comments. Take real locally
Lipschitz functions. The result below gives the sheaf gluing law, a
reconstruction of maps from unital ring homomorphisms, and a criterion
for countable m-rectifiability in terms of lifting real characters.

Use the sup metric on coordinate spaces. This is bi-Lipschitz equivalent
to the Euclidean metric in every finite dimension. We state the criterion
for any prescribed exceptional set E. Taking E empty gives exact coverage.
Allowing an E of zero m-dimensional Hausdorff measure gives the usual
coverage up to an m-null set. Neither compactness nor closedness is needed.
-/

namespace OMA.S_mo_323910

open Set
open scoped NNReal

/-- On each relative open use the subring of locally Lipschitz functions,
with ordinary restriction. -/
noncomputable def L (X : Type) [MetricSpace X] : Subring (X → ℝ) where
  carrier := {f | LocallyLipschitz f}
  zero_mem' := LocallyLipschitz.const 0
  one_mem' := LocallyLipschitz.const 1
  neg_mem' h := LocallyLipschitz.neg h
  add_mem' h k := LocallyLipschitz.add h k
  mul_mem' h k :=
    (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun p : ℝ × ℝ => p.1 * p.2)
      (by fun_prop)).comp (LocallyLipschitz.prodMk h k)

def Gluing (X : Type) [MetricSpace X] : Prop :=
  ∀ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∀ s : ∀ i, L ↥(U i),
      (∀ i j (x : X) (a : x ∈ U i) (b : x ∈ U j), (s i).val ⟨x,a⟩ = (s j).val ⟨x,b⟩) →
      ∃! f : L X, ∀ i (x : U i), f.val x.val = (s i).val x

noncomputable def ev {X : Type} [MetricSpace X] (x : X) : L X →+* ℝ :=
  (Pi.evalRingHom (fun _ : X => ℝ) x).comp (L X).subtype

abbrev Plane (m : ℕ) := Fin m → ℝ

variable {n : ℕ}

/-- Cover outside E by countably many Lipschitz images of parameter sets. -/
def Parametrized (m : ℕ) (S : Set (Plane n)) (E : Set S) : Prop :=
  ∃ (ι : Type), Countable ι ∧ ∃ (D : ι → Set (Plane m)) (f : ∀ i, D i → S),
    (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧
    ∀ x : S, x ∉ E → ∃ i z, f i z = x

/-- The corresponding test on characters. No boundedness, continuity or
real-linearity assumption is imposed on any ring homomorphism. -/
def CharacterTest (m : ℕ) (S : Set (Plane n)) (E : Set S) : Prop :=
  ∃ (ι : Type), Countable ι ∧ ∃ (D : ι → Set (Plane m)) (φ : ∀ i, L ↥S →+* L ↥(D i)),
    ∀ χ : L ↥S →+* ℝ, (∀ x ∈ E, χ ≠ ev x) →
      ∃ (i : ι) (ψ : L ↥(D i) →+* ℝ), ψ.comp (φ i) = χ

theorem main : (∀ (X : Type) [MetricSpace X], Gluing X) ∧
    ∀ (n : ℕ) (S : Set (Plane n)),
      (∀ (X : Type) [MetricSpace X] (φ : L ↥S →+* L X),
        ∃! f : X → S, LocallyLipschitz f ∧
          ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x)) ∧
      ∀ (m : ℕ) (E : Set S), Parametrized m S E ↔ CharacterTest m S E := by
  sorry

end OMA.S_mo_323910
