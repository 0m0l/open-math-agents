import Mathlib

/-!
# How soon must two lens-space counting sequences differ?

Source: https://arxiv.org/abs/2305.10950
Credit: @SkylerIreland

Let `p ≥ 3` be an integer. For a unit `q` modulo `p` and an integer `2 ≤ ℓ < p`, define
`F_{p,q}(ℓ) = #{b ∈ ℤ : 1 ≤ b < ℓ, ℓ + (q - 1) b ≡ 0 (mod p)}` and
`S_{p,q}(ℓ) = (F_{p,q}(ℓ), F_{p,-q}(ℓ))`.

Prove or disprove: for every such `p` and every two units `q, r` modulo `p`, if
`S_{p,q}(ℓ) ≠ S_{p,r}(ℓ)` for some integer `2 ≤ ℓ < p`, then the least such `ℓ` satisfies
`3 ℓ ≤ p + 4`. Composite orders `p` are included. For `p = 12 t + 8`, `q = 3`, `r = 1 + p/2`
the first difference occurs at `ℓ = 4 t + 4`, so the constant is sharp.

The least such `ℓ` is the `ℓ` with `S_{p,q}(ℓ) ≠ S_{p,r}(ℓ)` and `S_{p,q}(k) = S_{p,r}(k)` for
every `2 ≤ k < ℓ`.
-/

namespace OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050

/-- `F p q ℓ = #{b : 1 ≤ b < ℓ, ℓ + (q - 1) b ≡ 0 (mod p)}`. -/
def F (p : ℕ) (q : ZMod p) (ℓ : ℕ) : ℕ :=
  ((Finset.Ico 1 ℓ).filter fun b : ℕ => (ℓ : ZMod p) + (q - 1) * (b : ZMod p) = 0).card

/-- `S p q ℓ = (F p q ℓ, F p (-q) ℓ)`. -/
def S (p : ℕ) (q : ZMod p) (ℓ : ℕ) : ℕ × ℕ :=
  (F p q ℓ, F p (-q) ℓ)

theorem main : ∀ p : ℕ, 3 ≤ p → ∀ q r : (ZMod p)ˣ, ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < p →
    S p q ℓ ≠ S p r ℓ → (∀ k : ℕ, 2 ≤ k → k < ℓ → S p q k = S p r k) → 3 * ℓ ≤ p + 4 := by
  sorry

end OMA.S_how_soon_must_two_lens_space_counting_sequences_differ_p_0050
