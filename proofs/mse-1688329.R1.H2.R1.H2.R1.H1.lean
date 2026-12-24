import OMAReductions.R_mse_1688329_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1688329_R1_H2_R1_H2_R1_H1
open Classical in
/-- number of neighbours -/
noncomputable def d {V : Type} [Fintype V] (K : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun w => K.Adj v w).card

theorem le_d {V : Type} [Fintype V] (K : SimpleGraph V) (v : V) (T : Finset V)
    (h : ∀ t ∈ T, K.Adj v t) : T.card ≤ d K v := by
  classical
  exact Finset.card_le_card fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h t ht⟩

theorem d_spec {V : Type} [Fintype V] (K : SimpleGraph V) (v : V) :
    ∃ T : Finset V, T.card = d K v ∧ ∀ t, t ∈ T ↔ K.Adj v t := by
  classical
  exact ⟨Finset.univ.filter fun w => K.Adj v w, by unfold d; congr, by simp⟩

/-- nonempty subgraph all of whose non-isolated vertices have degree at least 3 -/
def P {V : Type} [Fintype V] (G K : SimpleGraph V) : Prop :=
  K ≤ G ∧ (∃ a b, K.Adj a b) ∧ ∀ v w, K.Adj v w → 3 ≤ d K v

theorem exists_min {V : Type} [Fintype V] (G : SimpleGraph V) (hG : P G G) :
    ∃ K, P G K ∧ ∀ L, P G L → L ≤ K → L = K := by
  classical
  obtain ⟨K, hK⟩ := (Set.toFinite {K | P G K}).exists_minimal ⟨G, hG⟩
  exact ⟨K, hK.prop, fun L hL hLK => le_antisymm hLK (hK.le_of_le hL hLK)⟩

theorem edge_crit {V : Type} [Fintype V] (G K : SimpleGraph V) (hK : P G K)
    (hmin : ∀ L, P G L → L ≤ K → L = K) (a b : V) (hab : K.Adj a b) :
    d K a = 3 ∨ d K b = 3 := by
  classical
  by_contra hcon
  push Not at hcon
  have ha : 4 ≤ d K a := by have := hK.2.2 a b hab; omega
  have hb : 4 ≤ d K b := by have := hK.2.2 b a hab.symm; omega
  let L := K.deleteEdges {s(a, b)}
  have hLK : L ≤ K := SimpleGraph.deleteEdges_le _
  have hL : ∀ v w, L.Adj v w ↔ K.Adj v w ∧ s(v, w) ≠ s(a, b) := by
    intro v w; simp [L, SimpleGraph.deleteEdges_adj]
  have hda : 3 ≤ d L a := by
    obtain ⟨T, hT, hT2⟩ := d_spec K a
    have h1 := le_d L a (T.erase b) (by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_erase.mp hw
      refine (hL a w).2 ⟨(hT2 w).1 hw2, fun h => ?_⟩
      rcases Sym2.eq_iff.mp h with h | h
      · exact hw1 h.2
      · exact hab.ne h.1)
    have h2 := Finset.pred_card_le_card_erase (s := T) (a := b)
    omega
  have hdb : 3 ≤ d L b := by
    obtain ⟨T, hT, hT2⟩ := d_spec K b
    have h1 := le_d L b (T.erase a) (by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_erase.mp hw
      refine (hL b w).2 ⟨(hT2 w).1 hw2, fun h => ?_⟩
      rcases Sym2.eq_iff.mp h with h | h
      · exact hab.ne h.1.symm
      · exact hw1 h.2)
    have h2 := Finset.pred_card_le_card_erase (s := T) (a := a)
    omega
  have hPL : P G L := by
    refine ⟨hLK.trans hK.1, ?_, ?_⟩
    · obtain ⟨T, hT, hT2⟩ := d_spec L a
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨a, w, (hT2 w).1 hw⟩
    · intro v w hvw
      by_cases hva : v = a
      · exact hva ▸ hda
      by_cases hvb : v = b
      · exact hvb ▸ hdb
      obtain ⟨T, hT, hT2⟩ := d_spec K v
      refine (hK.2.2 v w (hLK hvw)).trans (hT ▸ le_d L v T ?_)
      intro x hx
      refine (hL v x).2 ⟨(hT2 x).1 hx, fun h => ?_⟩
      have : v ∈ s(a, b) := h ▸ Sym2.mem_mk_left v x
      rcases Sym2.mem_iff.mp this with h | h
      · exact hva h
      · exact hvb h
  have := hmin L hPL hLK
  have h3 : L.Adj a b := this ▸ hab
  exact ((hL a b).1 h3).2 rfl

theorem vert_crit {V : Type} [Fintype V] [DecidableEq V] (G K : SimpleGraph V) (hK : P G K)
    (hmin : ∀ L, P G L → L ≤ K → L = K) (U : Finset V) (hU : U.Nonempty)
    (hd : ∀ u ∈ U, ∃ T : Finset V, 3 ≤ T.card ∧ ∀ t ∈ T, K.Adj u t ∧ t ∈ U)
    (v w : V) (hvw : K.Adj v w) : v ∈ U := by
  classical
  let L : SimpleGraph V :=
    { Adj := fun x y => K.Adj x y ∧ x ∈ U ∧ y ∈ U
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => K.loopless.irrefl x h.1⟩ }
  have hLK : L ≤ K := fun _ _ h => h.1
  have hPL : P G L := by
    refine ⟨hLK.trans hK.1, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hU
      obtain ⟨T, hT, hT2⟩ := hd u hu
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨u, t, (hT2 t ht).1, hu, (hT2 t ht).2⟩
    · intro x y hxy
      obtain ⟨T, hT, hT2⟩ := hd x hxy.2.1
      exact hT.trans (le_d L x T fun t ht => ⟨(hT2 t ht).1, hxy.2.1, (hT2 t ht).2⟩)
  have h3 : L.Adj v w := (hmin L hPL hLK) ▸ hvw
  exact h3.2.1

end OMA.P_mse_1688329_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ _ G _ hG
  classical
  have hdG : ∀ v, d G v = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    unfold d
    congr
  have hPG : P G G := by
    refine ⟨le_rfl, ?_, fun v _ _ => by rw [hdG]; exact hG v⟩
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have h := hG v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    exact ⟨v, w, (G.mem_neighborFinset v w).mp hw⟩
  obtain ⟨K, hK, hmin⟩ := exists_min G hPG
  let W := {v : V // ∃ w, K.Adj v w}
  let K' : SimpleGraph W := K.comap Subtype.val
  have hdeg : ∀ w : W, K'.degree w = d K w.1 := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold d
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, w.1, hx.symm⟩, hx, rfl⟩
  have hthree : ∀ w : W, 3 ≤ K'.degree w := by
    intro w
    obtain ⟨x, hx⟩ := w.2
    rw [hdeg]
    exact hK.2.2 _ x hx
  have hset : ∀ U : Finset W, U.Nonempty →
      (∀ u ∈ U, 3 ≤ (K'.neighborFinset u ∩ U).card) → U = Finset.univ := by
    intro U hU hd
    apply Finset.eq_univ_of_forall
    intro w
    obtain ⟨x, hx⟩ := w.2
    have := vert_crit G K hK hmin (U.map (Function.Embedding.subtype _)) (hU.map) (by
      intro u hu
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      refine ⟨(K'.neighborFinset u' ∩ U).map (Function.Embedding.subtype _), ?_, ?_⟩
      · rw [Finset.card_map]; exact hd u' hu'
      · intro t ht
        obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ht'
        exact ⟨(K'.mem_neighborFinset _ _).mp h1, Finset.mem_map_of_mem _ h2⟩) w.1 x hx
    obtain ⟨w', hw', he⟩ := Finset.mem_map.mp this
    have : w' = w := Subtype.ext he
    exact this ▸ hw'
  obtain ⟨a, b, hab⟩ := hK.2.1
  let r : W := ⟨a, b, hab⟩
  have hreach : ∀ w, K'.Reachable r w := by
    have := hset (Finset.univ.filter fun w => K'.Reachable r w)
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r⟩⟩ (by
        intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        have h := hthree u
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
        refine h.trans (Finset.card_le_card ?_)
        intro t ht
        refine Finset.mem_inter.mpr ⟨ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact hu'.trans ((K'.mem_neighborFinset _ _).mp ht).reachable)
    intro w
    exact (Finset.mem_filter.mp ((Finset.ext_iff.mp this w).2 (Finset.mem_univ w))).2
  refine ⟨W, inferInstance, inferInstance, K', inferInstance,
    ⟨Subtype.val, fun h => hK.1 h⟩, Subtype.val_injective, ?_, hthree, ?_, hset⟩
  · have : Nonempty W := ⟨r⟩
    exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)
  · intro x y hxy
    rw [hdeg, hdeg]
    exact edge_crit G K hK hmin _ _ hxy
