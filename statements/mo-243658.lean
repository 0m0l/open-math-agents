import Mathlib

/-!
# Bounded products of Kazhdan subgroups
Source: https://mathoverflow.net/questions/243658
The asker wants to know how the expansion constant of a finite group G = H_1 H_2 ... H_n depends on the
constant of the factors H_i, on n and on the sizes of the generating sets S_i.

We use the Kazhdan-constant form of expansion (as in Kassabov-Lubotzky-Nikolov): a subset S of a group K is
an epsilon-Kazhdan set if for every unitary representation of K on a complex inner product space V and every
v in V there is a K-fixed vector w with epsilon * dist(v, w) <= delta whenever every s in S moves v by at
most delta. Claim: if each S_i is an epsilon-Kazhdan set of H_i and G = H_1 ... H_n (ordered product), then
the union of the S_i is an (epsilon / (2 n))-Kazhdan set of G. The constant is independent of the |S_i|.
-/

namespace OMA.S_mo_243658

/-- `S` is an `ε`-Kazhdan set of the group `K`. -/
def IsKazhdan (K : Type) [Group K] (S : Set K) (ε : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : K →* (V ≃ₗᵢ[ℂ] V)) (v : V),
    ∃ w : V, (∀ k : K, π k w = w) ∧
      ∀ δ : ℝ, (∀ s ∈ S, ‖π s v - v‖ ≤ δ) → ε * ‖v - w‖ ≤ δ

theorem main : ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (_hn : 0 < n) (H : Fin n → Subgroup G)
    (S : ∀ i, Set (H i)) (ε : ℝ) (_hε : 0 < ε),
    (∀ i, IsKazhdan (H i) (S i) ε) →
    (∀ g : G, ∃ h : ∀ i, H i, g = (List.ofFn fun i => (h i : G)).prod) →
    IsKazhdan G (⋃ i, (fun s : H i => (s : G)) '' S i) (ε / (2 * n)) := by
  sorry

end OMA.S_mo_243658
