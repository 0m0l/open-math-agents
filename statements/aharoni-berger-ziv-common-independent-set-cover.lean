import Mathlib

/-!
# Aharoni–Berger–Ziv conjecture: covering a ground set by k+1 common independent sets of two matroids

Source: https://arxiv.org/abs/2612.26857 (abstract and Section 1 of v1, where the conjecture of
Aharoni, Berger and Ziv is recalled; it carries no number there)

Bérczi, Chandrasekaran, Király and Szabo (Coherent Colorings of Matroids) recall the conjecture of
R. Aharoni, E. Berger and R. Ziv (The edge covering number of the intersection of two matroids,
Discrete Math. 312 (2012) 81–85): if two matroids on a common ground set can each be covered by k
independent sets, then 2k − 1 common independent sets always suffice to cover the ground set
(Berger and Guo), and the conjecture asserts that even k + 1 are sufficient. In the notation of
Section 1, for matroids M₁, M₂ on the same finite ground set E, χ(M₁ ∩ M₂) is the least number of
common independent sets covering E and χ(Mᵢ) the least number of independent sets of Mᵢ covering E;
the conjecture reads χ(M₁ ∩ M₂) ≤ max {χ(M₁), χ(M₂)} + 1.

As the problem page puts it: let k ≥ 1 be an integer and let M₁, M₂ be two matroids on a common
finite ground set E such that, for each i ∈ {1, 2}, the set E can be covered by k independent sets
of Mᵢ. Then there are k + 1 sets S₁, …, S_{k+1} ⊆ E with E = S₁ ∪ … ∪ S_{k+1}, each independent in
both M₁ and M₂. The case k = 1 is trivial, the case k = 2 was proved by Aharoni, Berger and Ziv,
and the open problem is the case k ≥ 3.

Conventions:
- Matroids are Mathlib `Matroid α` on a type α in any universe; the common ground set E is a set
  with `M₁.E = E` and `M₂.E = E`, assumed finite (`E.Finite`), and independence is `Matroid.Indep`.
- k is a natural number with 1 ≤ k, as on the problem page. All k ≥ 1 are stated, as the conjecture
  is posed, so the statement includes the known cases k = 1 and k = 2; its open content is k ≥ 3.
- A cover of E by k independent sets of Mᵢ is a family `I : Fin k → Set α` of sets independent in Mᵢ
  (possibly empty or repeated) with `E ⊆ ⋃ j, I j`. As independent sets lie in the ground set
  (`Matroid.Indep.subset_ground`), the union is then exactly E.
- The k + 1 sets are a family `S : Fin (k + 1) → Set α`, each independent in M₁ and in M₂, with
  `E = ⋃ j, S j`; the condition Sⱼ ⊆ E follows from independence. The sets may be empty or overlap;
  as the page notes, this is equivalent to a partition of E into k + 1 common independent sets.
- A matroid with a loop has no cover of E by independent sets, so for it the hypothesis fails, as
  in the source, which assumes both covers exist.

Not stated here: the results of the source paper itself, which concern only the special case of
coherent colorings (both matroids obtained from one matroid by turning a subset into coloops).

Credit: @cenyejinxi
-/

namespace OMA.S_aharoni_berger_ziv_common_independent_set_cover

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (α : Type*) (E : Set α) (M₁ M₂ : Matroid α), E.Finite → M₁.E = E → M₂.E = E →
        (∃ I : Fin k → Set α, (∀ j, M₁.Indep (I j)) ∧ E ⊆ ⋃ j, I j) →
        (∃ I : Fin k → Set α, (∀ j, M₂.Indep (I j)) ∧ E ⊆ ⋃ j, I j) →
        ∃ S : Fin (k + 1) → Set α,
          (∀ j, M₁.Indep (S j) ∧ M₂.Indep (S j)) ∧ E = ⋃ j, S j := by
  sorry

end OMA.S_aharoni_berger_ziv_common_independent_set_cover
