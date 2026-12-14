import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1
-- Credit: @zepedroc

/-! The one-vertex separator split of the nested reduction, using the cycle characterization of bridges. -/

open Finset SimpleGraph

namespace FanVertexSplit

variable {V : Type} {G : SimpleGraph V} {x : V} {S : Set V}

private theorem same_shore_on_walk
    (hs : ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S))
    {a b : V} (p : G.Walk a b) (hx : x ∉ p.support.tail) :
    ∀ v ∈ p.support, v ≠ x → (v ∈ S ↔ b ∈ S) := by
  induction p with
  | nil => simp
  | @cons a w b haw p ih =>
    change x ∉ p.support at hx
    intro v hv hvx
    rw [Walk.support_cons, List.mem_cons] at hv
    have hwx : w ≠ x := fun h => hx (h ▸ p.start_mem_support)
    have htail : x ∉ p.support.tail := fun h => hx (List.mem_of_mem_tail h)
    rcases hv with rfl | hv
    · exact (hs _ w hvx hwx haw).trans (ih htail w p.start_mem_support hwx)
    · exact ih htail v hv hvx

private theorem cycle_through_separator
    (hs : ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S))
    (p : G.Walk x x) (hp : p.IsCycle) :
    ∃ b, b ≠ x ∧ ∀ v ∈ p.support, v ≠ x → (v ∈ S ↔ b ∈ S) := by
  cases p with
  | nil => exact (Walk.not_isCycle_nil hp).elim
  | cons h q =>
    have hpath := ((Walk.cons_isCycle_iff q h).mp hp).1.reverse
    have hnodup := hpath.support_nodup
    rw [← q.reverse.cons_tail_support, List.nodup_cons] at hnodup
    refine ⟨_, h.ne.symm, ?_⟩
    intro v hv hvx
    have hvq : v ∈ q.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact (List.mem_cons.mp hv).resolve_left hvx
    exact same_shore_on_walk hs q.reverse hnodup.1 v hvq hvx

private theorem cycle_on_one_shore
    (hs : ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S))
    {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    ∃ b, b ≠ x ∧ ∀ v ∈ p.support, v ≠ x → (v ∈ S ↔ b ∈ S) := by
  classical
  by_cases hx : x ∈ p.support
  · obtain ⟨b, hbx, hb⟩ := cycle_through_separator hs (p.rotate x hx)
      ((Walk.isCycle_rotate hx).mpr hp)
    exact ⟨b, hbx, fun v hv => hb v ((p.mem_support_rotate_iff x hx).mpr hv)⟩
  · exact ⟨a, fun ha => hx (ha ▸ p.start_mem_support),
      same_shore_on_walk hs p (fun h => hx (List.mem_of_mem_tail h))⟩

private def shore (G : SimpleGraph V) (x : V) (S : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a = x ∨ a ∈ S) ∧ (b = x ∨ b ∈ S)
  symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private theorem shore_le : shore G x S ≤ G := fun _ _ h => h.1

private theorem shore_bridgeless (hG : G.IsBridgeless)
    (hs : ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    (shore G x S).IsBridgeless := by
  intro e he hb
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := shore_le he
    have h := hG s(a, b) hab
    rw [isBridge_iff_forall_cycle_notMem hab] at h
    push Not at h
    obtain ⟨u, p, hp, hep⟩ := h
    obtain ⟨v, _, hsame⟩ := cycle_on_one_shore hs p hp
    have hv : v ∈ S := by
      change G.Adj a b ∧ (a = x ∨ a ∈ S) ∧ (b = x ∨ b ∈ S) at he
      by_cases ha : a = x
      · have hb : b ≠ x := ha ▸ hab.ne.symm
        exact (hsame b (p.snd_mem_support_of_mem_edges hep) hb).mp (he.2.2.resolve_left hb)
      · exact (hsame a (p.fst_mem_support_of_mem_edges hep) ha).mp (he.2.1.resolve_left ha)
    have hins (w : V) (hw : w ∈ p.support) : w = x ∨ w ∈ S := by
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr ((hsame w hw hwx).mpr hv)
    have hedge (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (shore G x S).edgeSet := by
      induction e using Sym2.ind with
      | _ y z =>
        exact ⟨p.adj_of_mem_edges he, hins y (p.fst_mem_support_of_mem_edges he),
          hins z (p.snd_mem_support_of_mem_edges he)⟩
    exact hb.notMem_edges_of_isCycle (hp.transfer hedge)
      (by simpa only [Walk.edges_transfer] using hep)

private theorem shore_nonempty [Fintype V] [DecidableRel (shore G x S).Adj]
    (hs : ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S))
    {u : V} (hux : u ≠ x) (hu : u ∈ S) (hsupp : u ∈ G.support) :
    (shore G x S).edgeFinset.Nonempty := by
  obtain ⟨w, huw⟩ := G.mem_support.mp hsupp
  refine ⟨s(u, w), mem_edgeFinset.mpr ⟨huw, Or.inr hu, ?_⟩⟩
  by_cases hw : w = x
  · exact Or.inl hw
  · exact Or.inr ((hs u w hux hw huw).mp hu)

private theorem shore_lt {v : V} (hvx : v ≠ x) (hv : v ∉ S) (hsupp : v ∈ G.support) :
    shore G x S < G := by
  apply lt_of_le_of_ne shore_le
  intro heq
  obtain ⟨w, hvw⟩ := G.mem_support.mp hsupp
  have hvw' : (shore G x S).Adj v w := heq.symm ▸ hvw
  exact hv (hvw'.2.1.resolve_left hvx)

/-- Diestel's one-vertex separation, for bridgeless graphs on a fixed vertex type. -/
private theorem split : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hG ⟨x, S, u, v, hux, hvx, hsupU, hsupV, hu, hv, hS⟩
  classical
  have hSc (a b : V) (ha : a ≠ x) (hb : b ≠ x) (hab : G.Adj a b) :
      a ∈ Sᶜ ↔ b ∈ Sᶜ :=
    not_congr (hS a b ha hb hab)
  refine ⟨shore G x S, shore G x Sᶜ, shore_lt hvx hv hsupV,
    shore_lt hux (fun h => h hu) hsupU, shore_bridgeless hG hS, shore_bridgeless hG hSc,
    shore_nonempty hS hux hu hsupU, shore_nonempty hSc hvx hv hsupV, ?_, ?_⟩
  · ext a b
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hab
      by_cases ha : a = x
      · by_cases hb : b ∈ S
        · exact Or.inl ⟨hab, Or.inl ha, Or.inr hb⟩
        · exact Or.inr ⟨hab, Or.inl ha, Or.inr hb⟩
      · by_cases hb : b = x
        · by_cases hsa : a ∈ S
          · exact Or.inl ⟨hab, Or.inr hsa, Or.inl hb⟩
          · exact Or.inr ⟨hab, Or.inr hsa, Or.inl hb⟩
        · by_cases hsa : a ∈ S
          · exact Or.inl ⟨hab, Or.inr hsa, Or.inr ((hS a b ha hb hab).mp hsa)⟩
          · exact Or.inr ⟨hab, Or.inr hsa, Or.inr ((hSc a b ha hb hab).mp hsa)⟩
  · rw [← Set.ncard_singleton x]
    refine Set.ncard_le_ncard ?_ (Set.finite_singleton x)
    intro w hw
    obtain ⟨a, ha⟩ := (shore G x S).mem_support.mp hw.1
    obtain ⟨b, hb⟩ := (shore G x Sᶜ).mem_support.mp hw.2
    by_contra hn
    have hne : w ≠ x := fun h => hn (Set.mem_singleton_iff.mpr h)
    exact (hb.2.1.resolve_left hne) (ha.2.1.resolve_left hne)

end FanVertexSplit


theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H1 :=
  FanVertexSplit.split
