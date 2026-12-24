import Mathlib

/-!
# Automorphy index of a Banach space in its operator space

Source: https://mathoverflow.net/questions/498377
Credit: @kent234535

This answers the source's explicit question for `c₀` over the real or complex numbers.
Interleaving the two blocks as even and odd coordinates gives the usual `c₀` isometrically.
The equivalence of embeddings keeps the domain marking fixed, as in the question.
-/

open scoped ZeroAtInfty Cardinal

namespace OMA.S_mo_498377

variable (𝕜 : Type) [RCLike 𝕜]

abbrev CNull := C₀(ℕ, 𝕜)
abbrev Seq := CNull 𝕜 × CNull 𝕜
abbrev Operators := Seq 𝕜 →L[𝕜] Seq 𝕜

def Embedding :=
  { f : Seq 𝕜 →L[𝕜] Operators 𝕜 // ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖f x‖ }

def Equivalent {𝕜 : Type} [RCLike 𝕜] (f g : Embedding 𝕜) : Prop :=
  ∃ T : Operators 𝕜 ≃L[𝕜] Operators 𝕜, ∀ x, T (f.1 x) = g.1 x

def embeddingSetoid : Setoid (Embedding 𝕜) where
  r := Equivalent
  iseqv :=
    ⟨fun f => ⟨ContinuousLinearEquiv.refl 𝕜 (Operators 𝕜), fun _ => rfl⟩,
     fun ⟨T, hT⟩ => ⟨T.symm, fun x => by rw [← hT x, T.symm_apply_apply]⟩,
     fun ⟨T, hT⟩ ⟨U, hU⟩ => ⟨T.trans U, fun x => by
       change U (T _) = _
       rw [hT, hU]⟩⟩

def Orbits := Quotient (embeddingSetoid 𝕜)

theorem main : Cardinal.mk (Orbits 𝕜) = 𝔠 := by
  sorry

end OMA.S_mo_498377
