import OMAReductions.R_mo_203696_R1

-- Reduction mo-203696.R1.H1.R1 of step mo-203696.R1.H1
-- Credit: @EN1AK

/-!
# Separate the additive-combinatorial input from digit encoding

The first hypothesis is a power-saving majority statement for explicit subset sums of powers of
three in `ZMod q`.  The second is the finite, purely syntactic encoding of such a subset sum by a
natural number whose ternary digits are zero and one.  Together they give the majority formulation
in the parent reduction.
-/

namespace OMA.R_mo_203696_R1_H1_R1

open OMA.S_mo_203696
open scoped BigOperators

/-- Polynomial-scale majority coverage by the concrete subset sums of the first `k` powers of 3. -/
def H1 : Prop :=
  ∃ a d T₀ : ℕ, ∀ T ≥ T₀, ∃ E : Finset ℕ, E.card ≤ T ^ d ∧
    ∀ q, 0 < q → q ≤ T ^ (d + 1) → Nat.Coprime 3 q → q ∉ E →
      (∃ k : ℕ, 0 < k ∧ 3 ^ k ≤ T ^ a ∧ (q ∣ 3 ^ k - 1 ∨ q ∣ 3 ^ k - 2)) ∨
      (∃ k : ℕ, 3 ^ k ≤ T ^ a ∧
        q < 2 * ((Finset.univ : Finset (Finset (Fin k))).image
          (fun s => ∑ i : Fin k, if i ∈ s then (3 : ZMod q) ^ (i : ℕ) else 0)).card)

/-- Every finite subset sum of powers of three is represented by a zero-one ternary word. -/
def H2 : Prop :=
  ∀ (q k : ℕ) (s : Finset (Fin k)), ∃ u : ℕ, u < 3 ^ k ∧ ZeroOneDigits 3 u ∧
    (u : ZMod q) = ∑ i : Fin k, if i ∈ s then (3 : ZMod q) ^ (i : ℕ) else 0

theorem main : H1 → H2 → OMA.R_mo_203696_R1.H1 := by
  intro h₁ h₂
  obtain ⟨a, d, T₀, h⟩ := h₁
  refine ⟨a, d, T₀, fun T hT => ?_⟩
  obtain ⟨E, hE, hgood⟩ := h T hT
  refine ⟨E, hE, fun q hq hqT hc hout => ?_⟩
  rcases hgood q hq hqT hc hout with hshort | ⟨k, hk, hcard⟩
  · exact Or.inl hshort
  · refine Or.inr ⟨k, (Finset.univ : Finset (Finset (Fin k))).image
      (fun s => ∑ i : Fin k, if i ∈ s then (3 : ZMod q) ^ (i : ℕ) else 0), hk, hcard, ?_⟩
    intro z hz
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
    exact h₂ q k s

end OMA.R_mo_203696_R1_H1_R1
