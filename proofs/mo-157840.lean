import OMAStatements.S_mo_157840
import Mathlib


namespace X157
open SimpleGraph OMA.S_mo_157840

theorem not_adj_34 (len : TreeEdge 2 → ℕ) :
    ¬ (subdivision 2 len).Adj (Sum.inl ⟨3, by decide⟩) (Sum.inl ⟨4, by decide⟩) := by
  intro h
  simp only [subdivision, SimpleGraph.fromRel_adj, forward] at h
  obtain ⟨_, h | h⟩ := h
  · obtain ⟨e, _, h1, h2⟩ := h
    have : e.val < 6 := Nat.lt_of_lt_of_le e.isLt (by norm_num)
    omega
  · obtain ⟨e, _, h1, h2⟩ := h
    have : e.val < 6 := Nat.lt_of_lt_of_le e.isLt (by norm_num)
    omega

noncomputable def next (len : TreeEdge 2 → ℕ) (e : TreeEdge 2) (he : e.val + 1 < 7) :
    Vertex 2 len :=
  if h : len e = 0 then Sum.inl ⟨e.val + 1, he⟩ else Sum.inr ⟨e, ⟨0, Nat.pos_of_ne_zero h⟩⟩

theorem adj_next (len : TreeEdge 2 → ℕ) (e : TreeEdge 2) (he : e.val + 1 < 7) (hp : e.val / 2 < 7) :
    (subdivision 2 len).Adj (Sum.inl ⟨e.val / 2, hp⟩) (next len e he) := by
  unfold next
  split_ifs with h
  · simp only [subdivision, SimpleGraph.fromRel_adj, forward]
    refine ⟨by simp; omega, Or.inl ⟨e, h, rfl, rfl⟩⟩
  · simp only [subdivision, SimpleGraph.fromRel_adj, forward]
    exact ⟨by simp, Or.inl (by simp)⟩

end X157

open SimpleGraph in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157840.main) := by
  intro H
  obtain ⟨N, hN⟩ := H 2
  obtain ⟨len, hlen⟩ := hN (OMA.S_mo_157840.Vertex N (fun _ => 0)) ⊤
    ⟨fun _ => 0, SimpleGraph.IsContained.of_le le_top⟩
  have complete : ∀ {W : Type} (T : SimpleGraph W),
      T ⊴ (⊤ : SimpleGraph (OMA.S_mo_157840.Vertex N (fun _ => 0))) → ∀ a b, a ≠ b → T.Adj a b := by
    intro W T ⟨f⟩ a b hab
    exact f.map_adj_iff.mp (by simpa using f.injective.ne hab)
  rcases hlen with h1 | h2
  · exact X157.not_adj_34 len (complete _ h1 _ _ (by simp))
  · let e2 : OMA.S_mo_157840.TreeEdge 2 := ⟨2, by decide⟩
    let e4 : OMA.S_mo_157840.TreeEdge 2 := ⟨4, by decide⟩
    have a1 := X157.adj_next len e2 (by decide) (by decide)
    have a2 := X157.adj_next len e4 (by decide) (by decide)
    let E1 : (OMA.S_mo_157840.subdivision 2 len).edgeSet := ⟨_, (SimpleGraph.mem_edgeSet _).mpr a1⟩
    let E2 : (OMA.S_mo_157840.subdivision 2 len).edgeSet := ⟨_, (SimpleGraph.mem_edgeSet _).mpr a2⟩
    have hne : E1 ≠ E2 := by
      intro h
      have := congrArg (fun E : (OMA.S_mo_157840.subdivision 2 len).edgeSet => E.1) h
      simp only [E1, E2, Sym2.eq_iff] at this
      unfold X157.next at this
      split_ifs at this <;> simp [e2, e4] at this
    have hadj := complete _ h2 E1 E2 hne
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    simp only [E1, E2, Sym2.mem_iff] at hv1 hv2
    unfold X157.next at hv1 hv2
    split_ifs at hv1 hv2 <;> rcases hv1 with rfl | rfl <;> simp [e2, e4] at hv2
