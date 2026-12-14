import OMAStatements.S_mo_348891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  refine ⟨?_, ?_⟩
  · intro n G H queried _ _ hcard hagree
    have key : ∀ a ∈ queried, ∀ b, G.Adj a b ↔ H.Adj a b := by
      intro a ha b
      rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, hagree a ha b]
    ext u v
    by_cases hu : u ∈ queried
    · exact key u hu v
    by_cases hv : v ∈ queried
    · rw [G.adj_comm, H.adj_comm]; exact key v hv u
    by_cases huv : u = v
    · subst huv; simp
    exfalso
    have hsub : ({u, v} : Finset (Fin n)) ⊆ queriedᶜ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simpa
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair huv, Finset.card_compl, Fintype.card_fin] at h1
    have h2 := Finset.card_le_univ queried
    rw [Fintype.card_fin] at h2
    omega
  · intro n queried hn hcard
    have hc : 1 < queriedᶜ.card := by
      have h2 := Finset.card_le_univ queried
      rw [Fintype.card_fin] at h2
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_compl] at hx hy
    obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
      by_contra hcon
      push_neg at hcon
      have hs : (Finset.univ : Finset (Fin n)) ⊆ {x, y} := by
        intro w _
        by_cases hw : w = x
        · simp [hw]
        · simp [hcon w hw]
      have h3 := Finset.card_le_card hs
      rw [Finset.card_univ, Fintype.card_fin] at h3
      have h4 := Finset.card_le_two (a := x) (b := y)
      omega
    let H : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(x, y)}
    have hadj : ∀ a b, a ≠ b → a ≠ x → a ≠ y → H.Adj a b := by
      intro a b hab hax hay
      simp only [H, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      refine ⟨hab, ?_⟩
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hax h
      · exact hay h
    refine ⟨H, ?_, ?_, ?_⟩
    · haveI : Nonempty (Fin n) := ⟨z⟩
      rw [SimpleGraph.connected_iff]
      refine ⟨?_, inferInstance⟩
      have hz : ∀ w, H.Reachable z w := by
        intro w
        by_cases hw : z = w
        · subst hw; rfl
        · exact (hadj z w hw hzx hzy).reachable
      intro a b
      exact (hz a).symm.trans (hz b)
    · intro h
      have : H.Adj x y := by rw [h]; exact (SimpleGraph.top_adj x y).mpr hxy
      simp [H] at this
    · intro u hu v
      by_cases huv : u = v
      · subst huv; simp
      have hux : u ≠ x := by rintro rfl; exact hx hu
      have huy : u ≠ y := by rintro rfl; exact hy hu
      have e1 : (⊤ : SimpleGraph (Fin n)).dist u v = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj u v).mpr huv)
      have e2 : H.dist u v = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj u v huv hux huy)
      rw [e1, e2]
