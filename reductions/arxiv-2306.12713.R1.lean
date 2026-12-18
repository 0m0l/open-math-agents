import OMAStatements.S_arxiv_2306_12713

-- Credit: @dynamicwebpaige

/-!
Reduction of the Oberwolfach problem (`arxiv-2306.12713`, Ringel 1967) into:

* `H1`: Walecki's theorem (1892) — the single-cycle (connected 2-regular) case for all `v ≥ 3`,
  both odd and even `v`; and
* `H2`: the multi-cycle Oberwolfach conjecture — disconnected 2-regular graphs `F` with `6 ≤ v`
  whose cycle type is not one of the four known exceptions `{3, 3}`, `{4, 5}`, `{3, 3, 5}`,
  `{3, 3, 3, 3}`.

This file proves the 2-regular component structure lemmas showing that every connected component of
a 2-regular graph on `Fin v` has at least `3` vertices, so every disconnected 2-regular graph on
`Fin v` (`v ≥ 1`) has at least two disjoint components and hence `6 ≤ v`.
-/

namespace OMA.R_arxiv_2306_12713_R1

/-- Every connected component of a 2-regular graph on `Fin v` has at least `3` vertices. -/
lemma three_le_ncard_component_supp {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (c : F.ConnectedComponent) :
    3 ≤ c.supp.ncard := by
  obtain ⟨x, rfl⟩ := c.exists_rep
  obtain ⟨y, z, hyz, hnbr⟩ := Set.ncard_eq_two.mp (hreg x)
  have hxy : F.Adj x y := by
    change y ∈ F.neighborSet x
    rw [hnbr]
    simp
  have hxz : F.Adj x z := by
    change z ∈ F.neighborSet x
    rw [hnbr]
    simp
  have hx_mem : x ∈ (F.connectedComponentMk x).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hy_mem : y ∈ (F.connectedComponentMk x).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hxy.reachable.symm
  have hz_mem : z ∈ (F.connectedComponentMk x).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hxz.reachable.symm
  have hsub : ({x, y, z} : Set (Fin v)) ⊆ (F.connectedComponentMk x).supp := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hx_mem
    · exact hy_mem
    · exact hz_mem
  have hcard_triple : ({x, y, z} : Set (Fin v)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hyz]
    · simp [hxy.ne, hxz.ne]
  calc
    3 = ({x, y, z} : Set (Fin v)).ncard := hcard_triple.symm
    _ ≤ (F.connectedComponentMk x).supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- A disconnected 2-regular graph on `Fin v` with `0 < v` has at least `6` vertices. -/
lemma six_le_of_not_connected {v : ℕ} (F : SimpleGraph (Fin v)) (hv : 0 < v)
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (hnotconn : ¬ F.Connected) :
    6 ≤ v := by
  have _ : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  have hnotpre : ¬ F.Preconnected := fun hpre => hnotconn ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨x, y, hnotreach⟩ := hnotpre
  set c₁ := F.connectedComponentMk x
  set c₂ := F.connectedComponentMk y
  have hne : c₁ ≠ c₂ := by
    intro heq
    exact hnotreach (SimpleGraph.ConnectedComponent.eq.mp heq)
  have hdisj : Disjoint c₁.supp c₂.supp := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw1 hw2
    exact hne (hw1.symm.trans hw2)
  have hc1 : 3 ≤ c₁.supp.ncard := three_le_ncard_component_supp F hreg c₁
  have hc2 : 3 ≤ c₂.supp.ncard := three_le_ncard_component_supp F hreg c₂
  have hunion : (c₁.supp ∪ c₂.supp).ncard = c₁.supp.ncard + c₂.supp.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hle : (c₁.supp ∪ c₂.supp).ncard ≤ (Set.univ : Set (Fin v)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have huniv : (Set.univ : Set (Fin v)).ncard = v := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Walecki's theorem (1892): for every `v ≥ 3` and every connected 2-regular graph `F` on `Fin v`,
`K_v` (for odd `v`) or `K_v` minus a perfect matching (for even `v`) decomposes into edge-disjoint
copies of `F`. -/
def H1 : Prop :=
  ∀ (v : ℕ) (F : SimpleGraph (Fin v)), 3 ≤ v →
    (∀ x, (F.neighborSet x).ncard = 2) → F.Connected →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤

/-- Multi-cycle Oberwolfach conjecture: for every `v ≥ 6` and every disconnected 2-regular graph `F`
on `Fin v` outside the four exceptional cycle types, `K_v` (minus a perfect matching if `v` is even)
decomposes into edge-disjoint copies of `F`. -/
def H2 : Prop :=
  ∀ (v : ℕ) (F : SimpleGraph (Fin v)), 6 ≤ v →
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    OMA.S_arxiv_2306_12713.cycleType F ∉
        ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_12713.main := by
  intro h1 h2 v F hv hreg hnotexc
  by_cases hconn : F.Connected
  · exact h1 v F hv hreg hconn
  · have hv6 : 6 ≤ v := six_le_of_not_connected F (by omega) hreg hconn
    exact h2 v F hv6 hreg hconn hnotexc

end OMA.R_arxiv_2306_12713_R1
