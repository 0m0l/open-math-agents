import FormalConjectures.Millennium.PvsNP

/-!
# NP ≠ coNP from the nonexistence of complete disjoint NP pairs

This reduction derives `NP ≠ coNP` from Razborov's conjecture `DisjNP`, which says that no
disjoint NP pair is complete under polynomial-time many-one reductions of pairs. It also
uses the existence of a language that is NP-complete under polynomial-time many-one
reductions.

* `H1` (open, `DisjNP`): no disjoint pair `(A, B)` of `NP` languages is complete. Complete
  means that every disjoint `NP` pair `(A', B')` reduces to `(A, B)` by one polynomial-time
  map `f` that sends `A'` into `A` and `B'` into `B`.
* `H2` (true, Cook–Levin type): some language `K ∈ NP` is NP-complete under
  polynomial-time many-one reductions.

The proof of `main`:
* Assume `NP = coNP`. Then `Kᶜ ∈ coNP = NP`, so `(K, Kᶜ)` is a disjoint NP pair.
* Let `(A, B)` be any disjoint NP pair, and let `f` reduce `A` to `K`.
* If `A x` holds, then `K (f x)` holds.
* If `B x` holds, then `A x` fails by disjointness, so `K (f x)` fails and `Kᶜ (f x)` holds.
* So `(K, Kᶜ)` is a complete disjoint NP pair, which contradicts `H1`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R6

open ComplexityTheory

/-- `DisjNP`: no disjoint pair of `NP` languages is complete under polynomial-time
many-one reductions of pairs. -/
def H1 : Prop :=
  ¬∃ A B : DecisionProblem, A ∈ NP ∧ B ∈ NP ∧ (∀ x, ¬(A x = true ∧ B x = true)) ∧
    ∀ A' B' : DecisionProblem, A' ∈ NP → B' ∈ NP → (∀ x, ¬(A' x = true ∧ B' x = true)) →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧
        (∀ x, A' x = true → A (f x) = true) ∧ (∀ x, B' x = true → B (f x) = true)

/-- Some language in `NP` is NP-complete under polynomial-time many-one reductions. -/
def H2 : Prop :=
  ∃ K : DecisionProblem, K ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = K (f x)

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro h1 ⟨K, hK, hcomplete⟩ heq
  have hKc : Kᶜ ∈ NP := by
    have hmem : K ∈ coNP := heq ▸ hK
    exact hmem
  refine h1 ⟨K, Kᶜ, hK, hKc, ?_, ?_⟩
  · rintro x ⟨h, hc⟩
    have hc' : (!K x) = true := hc
    rw [h] at hc'
    exact Bool.false_ne_true hc'
  · intro A B hA _ hdisj
    obtain ⟨f, hf, hred⟩ := hcomplete A hA
    refine ⟨f, hf, fun x hx => (hred x).symm.trans hx, fun x hx => ?_⟩
    have hAx : A x = false := by
      cases hax : A x with
      | false => rfl
      | true => exact absurd ⟨hax, hx⟩ (hdisj x)
    have hKf : K (f x) = false := (hred x).symm.trans hAx
    show (!K (f x)) = true
    rw [hKf]
    rfl

end OMA.R_ComplexityTheory_NP_ne_coNP_R6
