import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Disjoint NP pairs and separators in NP ∩ coNP

A language `L ∈ NP ∩ coNP` yields the disjoint NP pair `(L, Lᶜ)`. If `L` is complete for
`NP ∩ coNP` and every disjoint NP pair `(A, B)` has a separator `S ∈ NP ∩ coNP`, then the
reduction of `S` to `L` maps `A` into `L` and `B` into `Lᶜ`, so `(L, Lᶜ)` is complete for
disjoint NP pairs under polynomial-time pair reductions. Hence Pudlák's `DisjNP` conjecture,
together with `NP ∩ coNP`-separability of disjoint NP pairs, rules out a complete language in
`NP ∩ coNP`. This is the NP-pair counterpart of the coNP-pair reduction `R1`.

- `H1`: no disjoint NP pair is complete under polynomial-time pair reductions (`DisjNP`).
- `H2`: every disjoint NP pair has a separator in `NP ∩ coNP`.
-/

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R2

open ComplexityTheory PudlakFiniteDomain

/-- No disjoint NP pair is complete under polynomial-time pair reductions. -/
def H1 : Prop :=
  ¬ ∃ U V : DecisionProblem, U ∈ NP ∧ V ∈ NP ∧ (∀ x, ¬ (U x ∧ V x)) ∧
    ∀ A B : DecisionProblem, A ∈ NP → B ∈ NP → (∀ x, ¬ (A x ∧ B x)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A x → U (f x)) ∧ (∀ x, B x → V (f x))

/-- Every disjoint NP pair has a separator in NP ∩ coNP. -/
def H2 : Prop :=
  ∀ A B : DecisionProblem, A ∈ NP → B ∈ NP → (∀ x, ¬ (A x ∧ B x)) →
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      (∀ x, A x → S x = true) ∧ (∀ x, B x → S x = false)

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.np_inter_conp_no_complete_language := by
  intro h1 h2
  rintro ⟨L, hL⟩
  apply h1
  refine ⟨L, Lᶜ, hL.1.1, hL.1.2, ?_, ?_⟩
  · rintro x ⟨hx, hnx⟩
    change (!(L x)) = true at hnx
    simp [hx] at hnx
  · intro A B hA hB hAB
    obtain ⟨S, hS, hpos, hneg⟩ := h2 A B hA hB hAB
    obtain ⟨f, hf, heq⟩ := hL.2 S hS
    refine ⟨f, hf, ?_, ?_⟩
    · intro x hx
      rw [← heq x]
      exact hpos x hx
    · intro x hx
      change (!(L (f x))) = true
      rw [← heq x, hneg x hx]
      rfl

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R2
