import Mathlib

namespace OMA.S_mo_454078

/-- General lemma behind the second question: if `v n : G →* H` are proper
epimorphisms (surjective but not injective) that converge into `G` — i.e. for
every finite subset of `G` they are eventually injective on it — then for any
finite generating tuple `S0` of `G`, the images `v n (S0 ·)` meet infinitely
many `Aut(H)`-orbits in the space of `ι`-indexed tuples of elements of `H`.
Equivalently: no finite set `C` of tuples can meet every `Aut(H)`-orbit of the
family `{v n (S0 ·) : n}`. -/
theorem main :
    ∀ (G H : Type*) [Group G] [Group H]
      (ι : Type*) [Fintype ι]
      (S0 : ι → G),
      Subgroup.closure (Set.range S0) = ⊤ →
      ∀ (v : ℕ → G →* H),
        (∀ n, Function.Surjective (v n)) →
        (∀ n, ¬ Function.Injective (v n)) →
        (∀ S : Finset G, ∃ N : ℕ, ∀ n ≥ N, Set.InjOn (v n) (S : Set G)) →
        ∀ (C : Finset (ι → H)),
          ∃ n, ∀ α : H ≃* H, ∀ T ∈ C, (fun i => α (v n (S0 i))) ≠ T := by
  sorry

end OMA.S_mo_454078
