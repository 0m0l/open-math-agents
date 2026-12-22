import OMAStatements.S_arxiv_2203_04664
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  classical
  intro V _ G ht p
  constructor
  · intro greedy u v t huv hut
    let H := G.deleteEdges {s(u,v)}
    have hn : ¬ H.Reachable u v := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic huv)
    let S := Finset.univ.filter (fun x => H.Reachable v x)
    have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    obtain ⟨x,hx,hm⟩ := Finset.exists_min_image S (fun x => dist (p x) (p t)) ⟨v,hv⟩
    have hvx := (Finset.mem_filter.mp hx).2
    have hxt : x ≠ t := by
      rintro rfl
      exact hn (hut.trans hvx.symm)
    obtain ⟨y,hxy,hy⟩ := greedy x t hxt
    have he : s(x,y) = s(u,v) := by
      by_contra hh
      have ha : H.Adj x y := deleteEdges_adj.mpr ⟨hxy,hh⟩
      exact (not_lt_of_ge (hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvx.trans ha.reachable⟩))) hy
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (hn hvx.symm)
    · simpa only [_root_.dist_comm (p t)] using hy
  · intro half s t hst
    obtain ⟨w,hw⟩ := ht.isConnected.exists_isPath s t
    cases w with
    | nil => exact False.elim (hst rfl)
    | @cons _ u _ h q =>
      have hn := ((Walk.isTrail_cons h q).mp hw.isTrail).2
      have hr := (q.toDeleteEdges {s(u,s)} (by
        intro e he heq
        change e = s(u,s) at heq
        rw [heq, Sym2.eq_swap] at he
        exact hn he)).reachable
      exact ⟨u,h, by simpa only [_root_.dist_comm (p t)] using half u s t h.symm hr⟩
