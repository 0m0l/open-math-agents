import OMAStatements.S_mo_364094
import Mathlib.Dynamics.PeriodicPts.Lemmas

open OMA.S_mo_364094
open SimpleGraph Function

theorem OMA.solution : type_of% @OMA.S_mo_364094.main := by
  classical
  intro V _ _ G rot
  let f := dartSucc G rot
  change Bijective f ∧ _
  let inv : G.Dart → G.Dart := fun d =>
    ⟨((rot d.fst).symm ⟨d.snd, d.adj⟩ |>.val, d.fst),
      ((rot d.fst).symm ⟨d.snd, d.adj⟩).property.symm⟩
  have left : LeftInverse inv f := by
    intro d
    apply Dart.ext
    change (((rot d.snd).symm (rot d.snd ⟨d.fst, d.adj.symm⟩)).val, d.snd) = d.toProd
    rw [Equiv.symm_apply_apply]
  haveI : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  refine ⟨⟨left.injective, Finite.injective_iff_surjective.mp left.injective⟩, ?_⟩
  intro hG e
  let d (n : ℕ) := f^[n] e
  have step (n : ℕ) : (d (n + 1)).fst = (d n).snd := by
    simp only [d, iterate_succ_apply']
    rfl
  let H := G.deleteEdges {e.edge}
  have bridge : ¬ H.Reachable e.snd e.fst := by
    have hb := isAcyclic_iff_forall_isBridge.mp hG e.edge_mem
    exact fun h => (isBridge_iff.mp hb) h.symm
  have extend (a : G.Dart) (ha : H.Reachable e.snd a.fst) (hne : a ≠ e.symm) :
      H.Reachable e.snd a.snd := by
    have he : a.edge ≠ e.edge := by
      intro he
      rcases (dart_edge_eq_iff a e).mp he with h | h
      · exact bridge (h ▸ ha)
      · exact hne h
    exact ha.trans (deleteEdges_adj.mpr ⟨a.adj, by simpa [Dart.edge] using he⟩).reachable
  constructor
  · obtain ⟨n, hn, hp⟩ := mem_periodicPts.mp (left.injective.mem_periodicPts e)
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n =>
      have hd : d (n + 1) = e := hp
      have hs : (d n).snd = e.fst :=
        (step n).symm.trans (congrArg (fun a : G.Dart => a.fst) hd)
      cases n with
      | zero => exact (e.snd_ne_fst hs).elim
      | succ k => exact ⟨k, hs⟩
  · change ∀ k, (d (k + 1)).snd = e.fst →
      (∀ j < k, (d (j + 1)).snd ≠ e.fst) → d (k + 1) = e.symm
    intro k hk hmin
    have reach : ∀ n ≤ k, H.Reachable e.snd (d (n + 1)).fst := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [step]
        exact Reachable.rfl
      | succ n ih =>
        intro hn
        rw [step (n + 1)]
        exact extend _ (ih (Nat.le_of_succ_le hn)) (fun he =>
          hmin n (Nat.lt_of_succ_le hn) (congrArg (fun a : G.Dart => a.snd) he))
    by_contra h
    exact bridge (hk ▸ extend _ (reach k le_rfl) h)
