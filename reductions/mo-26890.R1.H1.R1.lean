import OMAReductions.R_mo_26890_R1
import Mathlib

/-!
Reduction of step H1 of mo-26890.R1 (even k) to the Okamura-type trail lemma:
in a (2m+2)-edge-connected graph, for distinct s, t, u there is an s-u trail through t whose
edge removal leaves a 2m-edge-connected graph (a corollary of the trail theorem in
Okamura, "Paths in k-edge-connected graphs", J. Combin. Theory Ser. B, 1988).
H1 is the case m = 0 (only the trail is needed), H2 the cases m >= 1.
-/

namespace OMA.R_mo_26890_R1_H1_R1

open SimpleGraph

/-- k = 2: a 2-edge-connected graph has an s-u trail through t, for distinct s, t, u. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 2 →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support

/-- k = 2m+2 with m >= 1: an s-u trail through t whose removal leaves the graph
2m-edge-connected. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ m → G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m)

lemma sub3 {n : ℕ} {G : SimpleGraph (Fin n)} {s t u : Fin n} (p : G.Walk s u)
    (ht : t ∈ p.support) (hst : s ≠ t) (htu : t ≠ u) :
    [s, t, u].Sublist p.support := by
  classical
  rw [← p.take_spec ht, Walk.support_append]
  have h1 : [s, t].Sublist (p.takeUntil t ht).support := by
    obtain ⟨l, hl⟩ : ∃ l, (p.takeUntil t ht).support = s :: l :=
      ⟨_, (Walk.cons_tail_support _).symm⟩
    have htl : t ∈ l := by
      have := (p.takeUntil t ht).end_mem_support
      rw [hl] at this
      rcases List.mem_cons.mp this with h | h
      · exact absurd h.symm hst
      · exact h
    rw [hl]
    exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr htl)
  have h2 : [u].Sublist (p.dropUntil t ht).support.tail := by
    apply List.singleton_sublist.mpr
    have := (p.dropUntil t ht).end_mem_support
    rw [← Walk.cons_tail_support] at this
    rcases List.mem_cons.mp this with h | h
    · exact absurd h.symm htu
    · exact h
  exact h1.append h2

theorem step_of_L (hL : (∀ (m n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m))) (m : ℕ)
    (ih : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected (2*m) →
      ∀ t : Fin (2*m+1) ↪ Fin n,
        ∃ (b : Fin n) (p : G.Walk (t 0) b), p.IsTrail ∧ (List.ofFn t).Sublist p.support)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsEdgeConnected (2*m+2))
    (t : Fin (2*m+1+1+1) ↪ Fin n) :
    ∃ (b : Fin n) (p : G.Walk (t 0) b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  have h01 : t 0 ≠ t (Fin.succ 0) := fun h => (Fin.succ_ne_zero 0) (t.injective h).symm
  have h12 : t (Fin.succ 0) ≠ t (Fin.succ (Fin.succ 0)) := fun h =>
    (Fin.succ_ne_zero 0) (Fin.succ_injective _ (t.injective h)).symm
  have h02 : t 0 ≠ t (Fin.succ (Fin.succ 0)) := fun h =>
    (Fin.succ_ne_zero _) (t.injective h).symm
  obtain ⟨p, hp, ht1, hc⟩ := hL m n G hG _ _ _ h01 h12 h02
  let t' : Fin (2*m+1) ↪ Fin n :=
    ⟨fun i => t (Fin.succ (Fin.succ i)), fun i j h =>
      Fin.succ_injective _ (Fin.succ_injective _ (t.injective h))⟩
  obtain ⟨b, q, hq, hs⟩ := ih n _ hc t'
  let q' : G.Walk (t (Fin.succ (Fin.succ 0))) b := q.mapLe (G.deleteEdges_le _)
  have hqe : q'.edges = q.edges := Walk.edges_mapLe_eq_edges _ _
  have hqs : q'.support = q.support := Walk.support_mapLe_eq_support _ _
  refine ⟨b, p.append q', ?_, ?_⟩
  · rw [Walk.isTrail_append]
    refine ⟨hp, ?_, ?_⟩
    · rw [Walk.isTrail_def, hqe]; exact hq.edges_nodup
    · rw [hqe]
      intro e he he'
      have := q.edges_subset_edgeSet he'
      rw [edgeSet_deleteEdges] at this
      exact this.2 he
  · have hof : List.ofFn (fun i => t i) =
        [t 0, t (Fin.succ 0), t (Fin.succ (Fin.succ 0))] ++
          List.ofFn (fun i : Fin (2*m) => t' i.succ) := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      rfl
    have hof' : List.ofFn (fun i => t' i) = t' 0 :: List.ofFn (fun i : Fin (2*m) => t' i.succ) := by
      rw [List.ofFn_succ]
    rw [hof', ← Walk.cons_tail_support q] at hs
    have hrest := List.cons_sublist_cons.mp hs
    rw [hof, Walk.support_append, hqs]
    exact (sub3 p ht1 h01 h12).append hrest

theorem main_of_L (hL : (∀ (m n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m))) :
    ∀ (m n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected (2*m) →
      ∀ t : Fin (2*m+1) ↪ Fin n,
        ∃ (b : Fin n) (p : G.Walk (t 0) b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  intro m
  induction m with
  | zero =>
    intro n G _ t
    refine ⟨t 0, Walk.nil, by simp, ?_⟩
    simp [List.ofFn_succ]
  | succ m ih =>
    intro n G hG t
    exact step_of_L hL m ih n G hG t

theorem H1_of_L (hL : (∀ (m n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m))) :
    ∀ (k n : ℕ), 0 < k → k % 2 = 0 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k+1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  intro k n _ hk _ G hG t
  obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
  obtain ⟨b, p, hp, hs⟩ := main_of_L hL m n G hG t
  exact ⟨_, b, p, hp, hs⟩

theorem main : H1 → H2 → OMA.R_mo_26890_R1.H1 := by
  intro h1 h2
  apply H1_of_L
  intro m n G hG s t u hst htu hsu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨p, hp, ht⟩ := h1 n G hG s t u hst htu hsu
    refine ⟨p, hp, ht, ?_⟩
    intro a b S hS
    exact absurd hS (by simp)
  · exact h2 m n G hm hG s t u hst htu hsu

end OMA.R_mo_26890_R1_H1_R1
