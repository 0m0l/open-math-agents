import OMAReductions.R_Erdos544_erdos_544_parts_i_R1
import Mathlib

/-! A finite Ramsey transfer for the proposed graph extension. -/

open Filter SimpleGraph

namespace RamseyWindows

def RamseyAt (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), completeGraph (Fin 3) ⊑ G ∨ completeGraph (Fin k) ⊑ Gᶜ

theorem ramsey_at_bound (k : ℕ) : RamseyAt ((3 + k).choose 3) k := by
  classical
  intro G
  let c (s : Finset (Fin ((3 + k).choose 3))) := !decide (G.IsClique ↑s)
  have color {u v} (hne : u ≠ v) : c {u, v} = !decide (G.Adj u v) := by
    simp [c, hne]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose 3 k c Finset.univ (by simp) with
    ⟨s, _, hs, red⟩ | ⟨s, _, hs, blue⟩
  · left
    rw [← not_cliqueFree_iff_top_isContained]
    intro h
    apply h s
    refine ⟨fun u hu v hv hne => ?_, hs⟩
    have sub : ({u, v} : Finset _) ⊆ s := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv)
    have eq := red {u, v} sub (Finset.card_pair hne)
    simpa [color hne] using eq
  · right
    rw [← not_cliqueFree_iff_top_isContained]
    intro h
    apply h s
    refine ⟨fun u hu v hv hne => ?_, hs⟩
    have sub : ({u, v} : Finset _) ⊆ s := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv)
    have eq := blue {u, v} sub (Finset.card_pair hne)
    exact (compl_adj G u v).mpr ⟨hne, by simpa [color hne] using eq⟩

theorem at_ramsey (k : ℕ) : RamseyAt (classicalRamsey 3 k) k := by
  change sInf {n | RamseyAt n k} ∈ {n | RamseyAt n k}
  exact Nat.sInf_mem ⟨_, ramsey_at_bound k⟩

theorem ramsey_pos {k : ℕ} (hk : 0 < k) : 0 < classicalRamsey 3 k := by
  by_contra! h
  have hz : classicalRamsey 3 k = 0 := by omega
  have hh := at_ramsey k
  rw [hz] at hh
  rcases hh ⊥ with ht | hi
  · obtain ⟨e⟩ := ht
    exact (e 0).elim0
  · obtain ⟨e⟩ := hi
    exact (e ⟨0, hk⟩).elim0

theorem critical {k : ℕ} (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (classicalRamsey 3 k - 1)), G.CliqueFree 3 ∧ Gᶜ.CliqueFree k := by
  have h : classicalRamsey 3 k - 1 < sInf {n : ℕ | RamseyAt n k} :=
    Nat.sub_lt (ramsey_pos hk) (by decide)
  obtain ⟨G, hG⟩ := not_forall.mp (Nat.notMem_of_lt_sInf h)
  exact ⟨G, not_not.mp (fun h3 => hG (Or.inl ((not_cliqueFree_iff_top_isContained 3).mp h3))),
    not_not.mp (fun hk' => hG (Or.inr ((not_cliqueFree_iff_top_isContained k).mp hk')))⟩

theorem lower {n k : ℕ} (G : SimpleGraph (Fin n))
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) : n < classicalRamsey 3 k := by
  by_contra! h
  let e : Fin (classicalRamsey 3 k) ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let emb := Embedding.comap e G
  rcases at_ramsey k (G.comap e) with htri | hind
  · exact (not_cliqueFree_iff_top_isContained 3).mpr (htri.trans emb.isContained) h3
  · exact (not_cliqueFree_iff_top_isContained k).mpr
      (hind.trans ((Embedding.complEquiv (G := G.comap e) (H := G)).toFun emb).isContained) hk

theorem triangle_iff {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) := by
  classical
  constructor
  · rintro h u v w ⟨a,b,c⟩
    exact h {u,v,w} (is3Clique_triple_iff.mpr ⟨a,c,b⟩)
  · intro h t ht
    obtain ⟨u,v,w,a,b,c,-⟩ := is3Clique_iff.mp ht
    exact h u v w ⟨a,c,b⟩

theorem indep_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Gᶜ.CliqueFree k ↔
      ∀ s : Finset V, s.card = k → ∃ u ∈ s, ∃ v ∈ s, G.Adj u v := by
  classical
  constructor
  · intro h s hs
    by_contra! noedge
    have hi : G.IsIndepSet (s : Set V) := fun u hu v hv _ => noedge u hu v hv
    exact h s ⟨by simpa only [isClique_compl] using hi, hs⟩
  · intro h s hs
    obtain ⟨u,hu,v,hv,ha⟩ := h s hs.card_eq
    have hi : G.IsIndepSet (s : Set V) := by simpa only [isClique_compl] using hs.isClique
    exact (hi hu hv ha.ne) ha

end RamseyWindows

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R1.H1 := by
  intro extend
  apply tendsto_atTop.mpr
  intro x
  obtain ⟨M,hM⟩ := exists_nat_ge x
  obtain ⟨K,hK⟩ := extend M
  filter_upwards [eventually_ge_atTop (max K 1)] with k hb
  have hk : 0 < k := by omega
  obtain ⟨G,hG,hi⟩ := RamseyWindows.critical hk
  obtain ⟨H,hH,hHi⟩ := hK k (le_of_max_le_left hb) _
    ⟨G,(RamseyWindows.triangle_iff G).mp hG,(RamseyWindows.indep_iff G k).mp hi⟩
  have h := RamseyWindows.lower H
    ((RamseyWindows.triangle_iff H).mpr hH) ((RamseyWindows.indep_iff H (k+1)).mpr hHi)
  have hp := RamseyWindows.ramsey_pos hk
  have hn : classicalRamsey 3 k + M ≤ classicalRamsey 3 (k+1) := by omega
  have hr : (classicalRamsey 3 k : ℝ) + M ≤ classicalRamsey 3 (k+1) := by exact_mod_cast hn
  linarith
