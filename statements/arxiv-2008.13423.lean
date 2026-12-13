import Mathlib

/-!
# Normalizer of a subgroup containing the complement in a semidirect product

Source: https://arxiv.org/abs/2008.13423, Lemma 4.1 (Riccardo Aragona, Roberto Civino,
Norberto Gavioli and Carlo Maria Scoppola, "A chain of normalizers in the Sylow 2-subgroups of
the symmetric group on 2^n letters")

Let G = A ⋊ B be a semidirect product (A normal in G, B a complement of A) and let H be a
subgroup of G containing B. If every commutator [x, b] with x in N_A(H ∩ A) and b in B lies
in H, then N_G(H) = N_A(H ∩ A) ⋊ B.

Modelling notes. The semidirect product is internal: A and B are subgroups of G with A normal,
A ⊓ B = ⊥ and A ⊔ B = ⊤. The subgroup N_A(H ∩ A) is `Subgroup.normalizer (H ⊓ A) ⊓ A`. The
conclusion that N_G(H) is the internal semidirect product of N_A(H ∩ A) by B is stated as: B normalizes
N_A(H ∩ A), the two subgroups meet trivially, and their join is the normalizer of H. The
commutator [x, b] is written out as x * b * x⁻¹ * b⁻¹; since x and b range over subgroups, the
hypothesis is equivalent for the other usual convention x⁻¹ * b⁻¹ * x * b. This is the paper's
auxiliary lemma, not its conjecture on the normalizer chain.
-/

namespace OMA.S_arxiv_2008_13423

theorem main : ∀ (G : Type) [Group G] (A B H : Subgroup G), A.Normal → A ⊓ B = ⊥ → A ⊔ B = ⊤ →
    B ≤ H →
    (∀ x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A, ∀ b ∈ B,
      x * b * x⁻¹ * b⁻¹ ∈ H) →
    B ≤ Subgroup.normalizer
        ((Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A : Subgroup G) : Set G) ∧
      (Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A) ⊓ B = ⊥ ∧
      Subgroup.normalizer (H : Set G) =
        (Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A) ⊔ B := by
  sorry

end OMA.S_arxiv_2008_13423
