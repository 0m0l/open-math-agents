import Mathlib

/-!
# Automorphisms of the homeomorphism group of the Cantor space

Source: https://mathoverflow.net/questions/378886
Credit: Sushil (MathOverflow question); Matatyahu Rubin (reconstruction).
See https://pi.math.cornell.edu/~justin/Limited2Cornell/reconstruction_top.pdf.

The Cantor space is modeled as the countable product of the discrete
two-point space. Its homeomorphism group acts locally densely:
homeomorphisms supported on a small clopen neighborhood can move any
point of that neighborhood throughout it. Rubin's reconstruction
theorem consequently realizes every abstract group automorphism by
conjugation by a unique homeomorphism.
-/

namespace OMA.S_mo_378886

abbrev Cantor := ℕ → Bool
abbrev G := Cantor ≃ₜ Cantor

theorem main :
    ∀ φ : G ≃* G, ∃! h : G, ∀ g : G, φ g = h * g * h⁻¹ := by
  sorry

end OMA.S_mo_378886
