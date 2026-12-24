import Mathlib

/-! # Mapping into Hurewicz cofibrations
https://mathoverflow.net/questions/49289 -/

open Set
open scoped unitInterval
namespace OMA.S_mo_49289

/-- The homotopy extension property, with arbitrary target spaces. -/
def Hurewicz {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : C(X, Z)) (h : C(A × I, Z)),
    (∀ a, h (a, 0) = f (i a)) →
    ∃ H : C(X × I, Z), (∀ x, H (x, 0) = f x) ∧ ∀ a t, H (i a, t) = h (a, t)

def postcomp {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] (i : C(A, X)) : C(C(Y, A), C(Y, X)) :=
  ⟨fun f => i.comp f, by fun_prop⟩

/-- Closed sets are detected by continuous maps from compact Hausdorff spaces. -/
def CompactlyGenerated (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : C(K, X)), IsClosed (f ⁻¹' s)) → IsClosed s

/-- Compactness cannot be dropped, even when all spaces, including the
compact-open mapping spaces, are compactly generated Hausdorff spaces. -/
theorem main :
    ¬ (∀ (A X Y : Type) [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space A] [T2Space X] [T2Space Y] (i : C(A, X)),
      CompactlyGenerated A → CompactlyGenerated X → CompactlyGenerated Y →
      CompactlyGenerated C(Y, A) → CompactlyGenerated C(Y, X) →
      Hurewicz i → Hurewicz (postcomp (Y := Y) i)) := by sorry
end OMA.S_mo_49289
