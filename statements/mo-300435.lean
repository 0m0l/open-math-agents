import Mathlib

/-!
# Sign preserving Galois automorphisms

Source: https://mathoverflow.net/questions/300435

For each automorphism, read the frequency of the image of the root of
unity among the n-th roots. The sign of the original real element is
preserved exactly when the cosine sum at the new frequency has the
same sign as the cosine sum at the original frequency.
-/

namespace OMA.S_mo_300435

open IntermediateField

def generator (ζ : ℂ) : ℚ⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩

noncomputable def rootAt (n j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j / (n : ℂ)))

noncomputable def cosineSum (n k j : ℕ) (a : ℕ → ℚ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, (a i : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * i / n)

theorem main : ∀ (n k : ℕ), 0 < n → k < n → ∀ (ζ : ℂ), ζ ^ n = 1 →
    ∀ (a : ℕ → ℚ) (σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯),
    let α : ℚ⟮ζ⟯ := ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * generator ζ ^ i
    (α : ℂ).im = 0 →
      (↑(σ α) : ℂ).im = 0 ∧
      ∃ j < n, ∃ j' < n, ζ = rootAt n j ∧ (↑(σ (generator ζ)) : ℂ) = rootAt n j' ∧
        (α : ℂ).re = cosineSum n k j a ∧ (↑(σ α) : ℂ).re = cosineSum n k j' a := by
  sorry

end OMA.S_mo_300435
