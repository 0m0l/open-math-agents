import Mathlib

/-!
# Does a binary self-dual [72,36,16] code exist?

Source: https://arxiv.org/abs/2612.10610
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_type_ii_code_72

open Matrix

/-- A binary linear code `C ⊆ 𝔽₂ⁿ` is self-dual if it equals its dual
`C^⊥ = {v | u ⬝ᵥ v = 0 for all u ∈ C}`. -/
def IsSelfDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ v : Fin n → ZMod 2, v ∈ C ↔ ∀ u ∈ C, u ⬝ᵥ v = 0

open Classical in
/-- The open question of Sloane (1973), as in Baek and Kim (arXiv:2612.10610): is there a binary
self-dual `[72, 36, 16]` code, that is, a self-dual linear code `C ⊆ 𝔽₂⁷²` of dimension 36 whose
minimum Hamming distance, the least Hamming weight of a nonzero codeword, is 16? -/
theorem main : ∃ C : Submodule (ZMod 2) (Fin 72 → ZMod 2),
    IsSelfDual C ∧ Module.finrank (ZMod 2) C = 36 ∧
      (∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c) ∧ ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = 16 := by
  sorry

end OMA.S_type_ii_code_72
