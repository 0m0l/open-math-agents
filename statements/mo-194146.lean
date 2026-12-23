import Mathlib

/-!
# Flatness detects surjectivity of maps of plane regions

Source: https://mathoverflow.net/questions/194146
Credit: @kent234535

The post explicitly requests an application of torsion-free flatness over the
ring of holomorphic functions on a region. We use the Bézout property supplied
in the post. The application concerns all nonconstant holomorphic maps of plane
regions: pullback is flat, and it is faithfully flat exactly for surjective maps.
-/

namespace OMA.S_mo_194146

def holomorphicSubring (D : Set ℂ) : Subring (D → ℂ) where
  carrier := {f | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ ∀ z : D, f z = g z}
  zero_mem' := ⟨0, differentiableOn_const 0, fun _ => rfl⟩
  one_mem' := ⟨1, differentiableOn_const 1, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f + g, hf.add hg, fun z => by change a z + b z = f z + g z; rw [hfa, hgb]⟩
  mul_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f * g, hf.mul hg, fun z => by change a z * b z = f z * g z; rw [hfa, hgb]⟩
  neg_mem' := by
    rintro a ⟨f, hf, hfa⟩
    exact ⟨-f, hf.neg, fun z => by change -a z = -f z; rw [hfa]⟩

abbrev Hol (D : Set ℂ) := ↥(holomorphicSubring D)

def pullback {D U : Set ℂ} (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U)
    (hUD : Set.MapsTo F U D) : Hol D →+* Hol U where
  toFun a :=
    ⟨fun z => a.val ⟨F z, hUD z.property⟩, by
      obtain ⟨g, hg, hga⟩ := a.property
      exact ⟨g ∘ F, hg.comp hF hUD, fun z => hga ⟨F z, hUD z.property⟩⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem main :
    ∀ {D U : Set ℂ}, IsOpen D → IsConnected D → IsOpen U → IsConnected U →
    ∀ [IsBezout (Hol D)] (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U)
    (hUD : Set.MapsTo F U D), (∃ x ∈ U, ∃ y ∈ U, F x ≠ F y) →
    (pullback F hF hUD).Flat ∧
      ((pullback F hF hUD).FaithfullyFlat ↔ Set.SurjOn F U D) := by
  sorry

end OMA.S_mo_194146
