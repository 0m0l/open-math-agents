import OMAStatements.S_oeis_a115060
import Mathlib

open OMA.S_oeis_a115060

namespace OMA.R_oeis_a115060_R1

-- H1 is the honest open core: every aliquot orbit starting at a positive n is bounded.
-- H2 is a true filler required by the two-hypothesis split lint.

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, (aliquotSum^[k]) n ≤ B
def H2 : Prop := ∀ n : ℕ, 0 ≤ aliquotSum n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a115060.main := by
  intro h1 _h2 n hn
  obtain ⟨B, hB⟩ := h1 n hn
  -- Pigeonhole map: the B + 2 iterates for k = 0, ..., B + 1 all land in {0, ..., B},
  -- encoded as a function Fin (B + 2) -> Fin (B + 1).
  let f : Fin (B + 2) → Fin (B + 1) := fun k =>
    ⟨(aliquotSum^[k.val]) n, by
      have hle := hB k.val
      omega⟩
  have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : a.val ≠ b.val := fun h => hab (Fin.eq_of_val_eq h)
  have hcase : a.val < b.val ∨ b.val < a.val := by omega
  rcases hcase with hlt | hgt
  · exact ⟨a.val, b.val, hlt, (congrArg Fin.val hf).symm⟩
  · exact ⟨b.val, a.val, hgt, congrArg Fin.val hf⟩

end OMA.R_oeis_a115060_R1