-- Credit: @longvvy
import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
A connected cubic bipartite det-extremal graph supplies a 3-edge-connected
cubic bipartite piece whose signing has at most one negative edge and whose
deletion of that designated edge embeds into the original graph.
-/

namespace Erdos151Piece

open Finset SimpleGraph
open scoped SimpleGraph

/- ### Cut pairs and edge-connectivity characterization -/

private def cutPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset (V × V) :=
  (A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2)

private lemma cutPairs_card_le_encard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Set (Sym2 V)} {u₀ v₀ : V}
    (hno : ¬ (G.deleteEdges s).Reachable u₀ v₀) :
    ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ ((cutPairs G A).card : ℕ∞) ≤ s.encard := by
  classical
  let A : Finset V := Finset.univ.filter (fun x => (G.deleteEdges s).Reachable u₀ x)
  have huA : u₀ ∈ A := by simp [A]
  have hvA : v₀ ∉ A := by simp [A, hno]
  refine ⟨A, ⟨u₀, huA⟩, fun h => hvA (h ▸ Finset.mem_univ v₀), ?_⟩
  let f : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hinj : Set.InjOn f (cutPairs G A : Set (V × V)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, cutPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hq.1.2 (h1 ▸ hp.1.1))
  have hsub : ((cutPairs G A).image f : Set (Sym2 V)) ⊆ s := by
    intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hxy
    by_contra hns
    have hadj : (G.deleteEdges s).Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy.2, hns⟩
    have hx : (G.deleteEdges s).Reachable u₀ x := (Finset.mem_filter.mp hxy.1.1).2
    have hy : (G.deleteEdges s).Reachable u₀ y := hx.trans hadj.reachable
    exact hxy.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  calc ((cutPairs G A).card : ℕ∞)
      = (((cutPairs G A).image f).card : ℕ∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ = ((cutPairs G A).image f : Set (Sym2 V)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ s.encard := Set.encard_le_encard hsub

private lemma isEdgeConnected_three_of_cutPairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcut : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 3 ≤ (cutPairs G A).card) :
    G.IsEdgeConnected 3 := by
  intro u v s hs
  by_contra hno
  obtain ⟨A, hne, hne_u, hle⟩ := cutPairs_card_le_encard hno
  have h3 : 3 ≤ (cutPairs G A).card := hcut A hne hne_u
  have hlt : ((cutPairs G A).card : ℕ∞) < 3 := lt_of_le_of_lt hle hs
  have : (3 : ℕ∞) ≤ ((cutPairs G A).card : ℕ∞) := by exact_mod_cast h3
  exact not_lt_of_ge this hlt

private lemma cutPairs_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {A : Finset V} (hne : A.Nonempty) (hne_u : A ≠ Finset.univ) :
    1 ≤ (cutPairs G A).card := by
  obtain ⟨u, hu⟩ := hne
  have hex : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    apply hne_u
    ext x
    simp [h x]
  obtain ⟨v, hv⟩ := hex
  have hwalk : G.Reachable u v := hconn u v
  obtain ⟨w⟩ := hwalk
  suffices ∀ {x y : V} (p : G.Walk x y), x ∈ A → y ∉ A → (cutPairs G A).Nonempty by
    exact Finset.card_pos.mpr (this w hu hv)
  intro x y p
  induction p with
  | nil => intro hx hy; exact False.elim (hy hx)
  | @cons a b c hab rest ih =>
    intro ha hc
    by_cases hb : b ∈ A
    · exact ih hb hc
    · exact ⟨(a, b), by simp [cutPairs, ha, hb, hab]⟩

private lemma cutPairs_compl_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (cutPairs G (Finset.univ \ A)).card = (cutPairs G A).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ hpq
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  · intro p hp
    simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not]
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

/- ### Bipartite cubic cut-counting lemma -/

private lemma cubic_bipartite_cut_balance {V K : Type} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row col : K ↪ V}
    (hbip : G.IsBipartiteWith (Set.range row) (Set.range col))
    (hcubic : ∀ v, G.degree v = 3)
    (A : Finset V) :
    let R : Finset V := Finset.univ.image row
    let C : Finset V := Finset.univ.image col
    let cutR := (cutPairs G A).filter (fun p => p.1 ∈ R)
    let cutC := (cutPairs G A).filter (fun p => p.1 ∈ C)
    let inRC := ((A ∩ R) ×ˢ (A ∩ C)).filter (fun p => G.Adj p.1 p.2)
    cutR.card + cutC.card = (cutPairs G A).card ∧
    3 * (A ∩ R).card = inRC.card + cutR.card ∧
    3 * (A ∩ C).card = inRC.card + cutC.card := by
  intro R C cutR cutC inRC
  have hRC_disj : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    rcases Finset.mem_image.mp hxR with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨k₂, _, h⟩
    exact Set.disjoint_left.mp hbip.1 ⟨k₁, rfl⟩ ⟨k₂, h⟩
  have hRC_cov : ∀ v : V, v ∈ R ∨ v ∈ C := by
    intro v
    have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree, hcubic v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    rcases hbip.2 hadj with ⟨⟨k, hk⟩, _⟩ | ⟨⟨k, hk⟩, _⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hR_adj_C : ∀ {x y : V}, x ∈ R → G.Adj x y → y ∈ C := by
    intro x y hx hadj
    rcases hbip.2 hadj with ⟨_, ⟨k, hk⟩⟩ | ⟨hxC, _⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    · exfalso
      rcases hxC with ⟨k, hk⟩
      exact Finset.disjoint_left.mp hRC_disj hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hC_adj_R : ∀ {x y : V}, x ∈ C → G.Adj x y → y ∈ R := by
    intro x y hx hadj
    rcases hbip.2 hadj with ⟨hxR, _⟩ | ⟨_, ⟨k, hk⟩⟩
    · exfalso
      rcases hxR with ⟨k, hk⟩
      exact Finset.disjoint_right.mp hRC_disj hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hpart : cutR.card + cutC.card = (cutPairs G A).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [cutR, cutC, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hRC_cov p.1 with hR | hC
        · exact Or.inl ⟨h, hR⟩
        · exact Or.inr ⟨h, hC⟩
    · rw [Finset.disjoint_left]
      intro p hpR hpC
      exact Finset.disjoint_left.mp hRC_disj (Finset.mem_filter.mp hpR).2 (Finset.mem_filter.mp hpC).2
  have hsumR : 3 * (A ∩ R).card = inRC.card + cutR.card := by
    have h1 : 3 * (A ∩ R).card = ∑ x ∈ A ∩ R, (G.neighborFinset x).card := by
      have hdeg : ∀ x, (G.neighborFinset x).card = 3 := hcubic
      simp [hdeg, mul_comm]
    have h2 : inRC.card = ∑ x ∈ A ∩ R, ((A ∩ C).filter (G.Adj x)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.card_filter]
    have h3 : cutR.card = ∑ x ∈ A ∩ R, ((Finset.univ \ A).filter (G.Adj x)).card := by
      have hcutR_eq : cutR = ((A ∩ R) ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2) := by
        ext ⟨x, y⟩
        simp only [cutR, cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [hcutR_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.card_filter]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxR : x ∈ R := (Finset.mem_inter.mp hx).2
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        by_cases hyA : y ∈ A
        · exact Or.inl ⟨⟨hyA, hR_adj_C hxR hadj⟩, hadj⟩
        · exact Or.inr ⟨hyA, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hy1).1).1
  have hsumC : 3 * (A ∩ C).card = inRC.card + cutC.card := by
    have h1 : 3 * (A ∩ C).card = ∑ y ∈ A ∩ C, (G.neighborFinset y).card := by
      have hdeg : ∀ y, (G.neighborFinset y).card = 3 := hcubic
      simp [hdeg, mul_comm]
    have h2 : inRC.card = ∑ y ∈ A ∩ C, ((A ∩ R).filter (G.Adj y)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [G.adj_comm]
    have h3 : cutC.card = ∑ y ∈ A ∩ C, ((Finset.univ \ A).filter (G.Adj y)).card := by
      have hcutC_eq : cutC = ((A ∩ C) ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2) := by
        ext ⟨y, x⟩
        simp only [cutC, cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [hcutC_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.card_filter]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyC : y ∈ C := (Finset.mem_inter.mp hy).2
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨⟨hxA, hC_adj_R hyC hadj⟩, hadj⟩
        · exact Or.inr ⟨hxA, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hx1).1).1
  exact ⟨hpart, hsumR, hsumC⟩

/- ### Hall matching helper for almost-3-regular bipartite subgraphs -/

private lemma hall_matching_of_deg_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (rel : α → β → Prop) [DecidableRel rel]
    (hcard : Fintype.card α = Fintype.card β)
    (hdeg_left : ∀ S : Finset α, 3 * S.card - 2 ≤ ∑ a ∈ S, (Finset.univ.filter (rel a)).card)
    (hdeg_right : ∀ b : β, (Finset.univ.filter (fun a => rel a b)).card ≤ 3) :
    ∃ e : α ≃ β, ∀ a, rel a (e a) := by
  have hhall : ∀ S : Finset α, S.card ≤ (Finset.univ.filter (fun b => ∃ a ∈ S, rel a b)).card := by
    intro S
    let N := Finset.univ.filter (fun b => ∃ a ∈ S, rel a b)
    have hlow : 3 * S.card - 2 ≤ ((S ×ˢ N).filter (fun p => rel p.1 p.2)).card := by
      have hsum : ∑ a ∈ S, (Finset.univ.filter (rel a)).card =
          ((S ×ˢ N).filter (fun p => rel p.1 p.2)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        have : (Finset.univ.filter (rel a)).card = (N.filter (rel a)).card := by
          congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, N]
          exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
        rw [this]
        simp only [Finset.card_filter]
      rw [← hsum]
      exact hdeg_left S
    have hhigh : ((S ×ˢ N).filter (fun p => rel p.1 p.2)).card ≤ 3 * N.card := by
      have hsum : ((S ×ˢ N).filter (fun p => rel p.1 p.2)).card =
          ∑ b ∈ N, (S.filter (fun a => rel a b)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.card_filter]
      rw [hsum]
      calc ∑ b ∈ N, (S.filter (fun a => rel a b)).card
          ≤ ∑ b ∈ N, (Finset.univ.filter (fun a => rel a b)).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.2
        _ ≤ ∑ _b ∈ N, 3 := Finset.sum_le_sum fun b _ => hdeg_right b
        _ = 3 * N.card := by simp [mul_comm]
    change S.card ≤ N.card
    omega
  obtain ⟨f, hfinj, hfrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hhall
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  exact ⟨Equiv.ofBijective f hfbij, hfrel⟩

/- ### Main proof of H1 -/

private theorem solve_H1 :
    OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V K _ _ _ G _ row col hbip hconn hcubic hsign
  classical
  obtain ⟨ε, hε⟩ := hsign
  have hV_ne : Nonempty V := hconn.nonempty
  have hK_ne : Nonempty K := by
    obtain ⟨v⟩ := hV_ne
    have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree, hcubic v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rcases hbip.2 ((SimpleGraph.mem_neighborFinset G v w).mp hw) with ⟨⟨k, _⟩, _⟩ | ⟨_, ⟨k, _⟩⟩
    · exact ⟨k⟩
    · exact ⟨k⟩
  -- Base case: G is already 3-edge-connected
  by_cases h3ec : G.IsEdgeConnected 3
  · obtain ⟨k₀⟩ := hK_ne
    refine ⟨V, K, inferInstance, inferInstance, inferInstance, G, inferInstance, row, col, k₀, k₀,
      hV_ne, hbip, hcubic, h3ec, ⟨1, ε, fun p hp => by simpa using hε p hp⟩, ?_⟩
    exact ⟨⟨⟨id, fun h => h.1⟩, Function.injective_id⟩⟩
  -- Non-3-edge-connected case: extract a minimum-cardinality side of a ≤2-edge cut
  have hex_cut : ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ (cutPairs G A).card ≤ 2 := by
    by_contra hno
    push Not at hno
    apply h3ec
    refine isEdgeConnected_three_of_cutPairs fun A hne hne_u => ?_
    have := hno A hne hne_u
    omega
  let S_cuts : Finset (Finset V) :=
    Finset.univ.filter (fun A => A.Nonempty ∧ A ≠ Finset.univ ∧ (cutPairs G A).card ≤ 2)
  have hS_ne : S_cuts.Nonempty := by
    obtain ⟨A, h1, h2, h3⟩ := hex_cut
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, h1, h2, h3⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := S_cuts.exists_min_image Finset.card hS_ne
  obtain ⟨hA_ne, hA_nu, hA_le2⟩ := (Finset.mem_filter.mp hA_mem).2
  have hmin : ∀ B : Finset V, B.Nonempty → B ≠ Finset.univ → B.card < A.card →
      3 ≤ (cutPairs G B).card := by
    intro B hB1 hB2 hBlt
    by_contra hB3
    have hBm : B ∈ S_cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB1, hB2, by omega⟩
    have := hA_min B hBm
    omega
  -- Setup bipartition finsets R, C
  let R : Finset V := Finset.univ.image row
  let C : Finset V := Finset.univ.image col
  have hRC_disj : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    rcases Finset.mem_image.mp hxR with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨k₂, _, h⟩
    exact Set.disjoint_left.mp hbip.1 ⟨k₁, rfl⟩ ⟨k₂, h⟩
  have hRC_cov : ∀ v : V, v ∈ R ∨ v ∈ C := by
    intro v
    have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree, hcubic v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rcases hbip.2 ((SimpleGraph.mem_neighborFinset G v w).mp hw) with ⟨⟨k, hk⟩, _⟩ | ⟨⟨k, hk⟩, _⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hR_adj_C : ∀ {x y : V}, x ∈ R → G.Adj x y → y ∈ C := by
    intro x y hx hadj
    rcases hbip.2 hadj with ⟨_, ⟨k, hk⟩⟩ | ⟨⟨k, hk⟩, _⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    · exact False.elim (Finset.disjoint_left.mp hRC_disj hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩))
  have hC_adj_R : ∀ {x y : V}, x ∈ C → G.Adj x y → y ∈ R := by
    intro x y hx hadj
    rcases hbip.2 hadj with ⟨⟨k, hk⟩, _⟩ | ⟨_, ⟨k, hk⟩⟩
    · exact False.elim (Finset.disjoint_right.mp hRC_disj hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩))
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  -- Balance equations for A
  have hA_pos : 1 ≤ (cutPairs G A).card := cutPairs_pos_of_connected hconn hA_ne hA_nu
  obtain ⟨hcut_sum, hbalR, hbalC⟩ := cubic_bipartite_cut_balance hbip hcubic A
  set cutR := (cutPairs G A).filter (fun p => p.1 ∈ R)
  set cutC := (cutPairs G A).filter (fun p => p.1 ∈ C)
  set inRC := ((A ∩ R) ×ˢ (A ∩ C)).filter (fun p => G.Adj p.1 p.2)
  change cutR.card + cutC.card = (cutPairs G A).card at hcut_sum
  change 3 * (A ∩ R).card = inRC.card + cutR.card at hbalR
  change 3 * (A ∩ C).card = inRC.card + cutC.card at hbalC
  have hcut_both : cutR.card = 1 ∧ cutC.card = 1 ∧ (A ∩ R).card = (A ∩ C).card := by
    have hr2 : cutR.card ≤ 2 := by omega
    have hc2 : cutC.card ≤ 2 := by omega
    interval_cases h1 : cutR.card <;> interval_cases h2 : cutC.card <;> omega
  obtain ⟨hcutR_one, hcutC_one, hAR_eq_AC⟩ := hcut_both
  obtain ⟨⟨u, x⟩, hcutR_eq⟩ := Finset.card_eq_one.mp hcutR_one
  obtain ⟨⟨v, y⟩, hcutC_eq⟩ := Finset.card_eq_one.mp hcutC_one
  have hux_mem : (u, x) ∈ cutR := hcutR_eq ▸ Finset.mem_singleton_self (u, x)
  have hvy_mem : (v, y) ∈ cutC := hcutC_eq ▸ Finset.mem_singleton_self (v, y)
  simp only [cutR, cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
    Finset.mem_univ, true_and] at hux_mem
  simp only [cutC, cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
    Finset.mem_univ, true_and] at hvy_mem
  obtain ⟨⟨⟨huA, hxA⟩, hux_adj⟩, huR⟩ := hux_mem
  obtain ⟨⟨⟨hvA, hyA⟩, hvy_adj⟩, hvC⟩ := hvy_mem
  have hxC : x ∈ C := hR_adj_C huR hux_adj
  have hyR : y ∈ R := hC_adj_R hvC hvy_adj
  have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hRC_disj huR (h ▸ hvC)
  have hxy_ne : x ≠ y := fun h => Finset.disjoint_left.mp hRC_disj hyR (h ▸ hxC)
  have hcut_char : ∀ p q, p ∈ A → q ∉ A → G.Adj p q → (p = u ∧ q = x) ∨ (p = v ∧ q = y) := by
    intro p q hpA hqA hadj
    have hmem : (p, q) ∈ cutPairs G A := by simp [cutPairs, hpA, hqA, hadj]
    rcases hRC_cov p with hpR | hpC
    · have : (p, q) ∈ cutR := Finset.mem_filter.mpr ⟨hmem, hpR⟩
      rw [hcutR_eq, Finset.mem_singleton] at this
      exact Or.inl (Prod.mk.inj this)
    · have : (p, q) ∈ cutC := Finset.mem_filter.mpr ⟨hmem, hpC⟩
      rw [hcutC_eq, Finset.mem_singleton] at this
      exact Or.inr (Prod.mk.inj this)
  -- Show 3 ≤ |A ∩ R| and rule out G.Adj u v by minimality of A
  have hAR_ge3 : 3 ≤ (A ∩ R).card := by
    have hin_le : inRC.card ≤ (A ∩ R).card * (A ∩ C).card := by
      calc inRC.card ≤ ((A ∩ R) ×ˢ (A ∩ C)).card := Finset.card_filter_le _ _
        _ = (A ∩ R).card * (A ∩ C).card := Finset.card_product _ _
    have h1 : 1 ≤ (A ∩ R).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, huR⟩⟩
    nlinarith
  have hnot_uv : ¬ G.Adj u v := by
    intro huv_adj
    let A' := (A.erase u).erase v
    have hA'_card : A'.card + 2 = A.card := by
      have hv_in : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvA⟩
      have h1 : A'.card + 1 = (A.erase u).card := Finset.card_erase_add_one hv_in
      have h2 := Finset.card_erase_add_one huA
      omega
    have hA_ge6 : 6 ≤ A.card := by
      have hsub : (A ∩ R) ∪ (A ∩ C) ⊆ A := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hdisj : Disjoint (A ∩ R) (A ∩ C) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hRC_disj
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      omega
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    have hA'_nu : A' ≠ Finset.univ := fun h => by
      have : x ∈ A' := h ▸ Finset.mem_univ x
      exact hxA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))
    have hA'_lt : A'.card < A.card := by omega
    have hcutA'_le : (cutPairs G A').card ≤ 2 := by
      let S_u := (((G.neighborFinset u).erase x).erase v).image (fun p => (p, u))
      let S_v := (((G.neighborFinset v).erase y).erase u).image (fun p => (p, v))
      have hsub : cutPairs G A' ⊆ S_u ∪ S_v := by
        intro ⟨p, q⟩ hpq
        simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hpq
        obtain ⟨⟨hpA', hqA'⟩, hadj⟩ := hpq
        have hpA : p ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpA')
        have hpu : p ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hpA')
        have hpv : p ≠ v := Finset.ne_of_mem_erase hpA'
        have hqA : q ∈ A := by
          by_contra hq_notA
          rcases hcut_char p q hpA hq_notA hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hpu rfl
          · exact hpv rfl
        have hquv : q = u ∨ q = v := by
          by_contra h
          push Not at h
          exact hqA' (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hqA⟩⟩)
        rcases hquv with hqu | hqv
        · rw [hqu] at hadj ⊢
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨hpv, Finset.mem_erase.mpr ⟨fun hpx => hxA (hpx ▸ hpA), ?_⟩⟩
          exact (SimpleGraph.mem_neighborFinset G u p).mpr hadj.symm
        · rw [hqv] at hadj ⊢
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨hpu, Finset.mem_erase.mpr ⟨fun hpy => hyA (hpy ▸ hpA), ?_⟩⟩
          exact (SimpleGraph.mem_neighborFinset G v p).mpr hadj.symm
      have hSu_le : S_u.card ≤ 1 := by
        calc S_u.card ≤ (((G.neighborFinset u).erase x).erase v).card := Finset.card_image_le
          _ = 1 := by
            have hx_in : x ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u x).mpr hux_adj
            have hv_in : v ∈ (G.neighborFinset u).erase x :=
              Finset.mem_erase.mpr ⟨fun h => hxA (h ▸ hvA), (SimpleGraph.mem_neighborFinset G u v).mpr huv_adj⟩
            have h1 := Finset.card_erase_add_one hv_in
            have h2 := Finset.card_erase_add_one hx_in
            have h3 : (G.neighborFinset u).card = 3 := hcubic u
            omega
      have hSv_le : S_v.card ≤ 1 := by
        calc S_v.card ≤ (((G.neighborFinset v).erase y).erase u).card := Finset.card_image_le
          _ = 1 := by
            have hy_in : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hvy_adj
            have hu_in : u ∈ (G.neighborFinset v).erase y :=
              Finset.mem_erase.mpr ⟨fun h => hyA (h ▸ huA), (SimpleGraph.mem_neighborFinset G v u).mpr huv_adj.symm⟩
            have h1 := Finset.card_erase_add_one hu_in
            have h2 := Finset.card_erase_add_one hy_in
            have h3 : (G.neighborFinset v).card = 3 := hcubic v
            omega
      calc (cutPairs G A').card ≤ (S_u ∪ S_v).card := Finset.card_le_card hsub
        _ ≤ S_u.card + S_v.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have := hmin A' hA'_ne hA'_nu hA'_lt
    omega
  -- Construct U, I, J, r, c, a, b, and graph P on U
  let U := ↥A
  let I := {k : K // row k ∈ A}
  let I_col := {k : K // col k ∈ A}
  have hcard_I : Fintype.card I = (A ∩ R).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun k _ => row k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_inter.mpr ⟨hk, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
    · intro k₁ _ k₂ _ h; exact row.injective h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwA, hwR⟩
      rcases Finset.mem_image.mp hwR with ⟨k, _, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwA⟩, rfl⟩
  have hcard_Icol : Fintype.card I_col = (A ∩ C).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun k _ => col k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_inter.mpr ⟨hk, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
    · intro k₁ _ k₂ _ h; exact col.injective h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwA, hwC⟩
      rcases Finset.mem_image.mp hwC with ⟨k, _, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwA⟩, rfl⟩
  let eA : I ≃ I_col := Fintype.equivOfCardEq (by omega)
  let rEmb : I ↪ U := ⟨fun i => ⟨row i.1, i.2⟩, fun i₁ i₂ h => Subtype.ext (row.injective (congrArg Subtype.val h))⟩
  let cEmb : I ↪ U := ⟨fun i => ⟨col (eA i).1, (eA i).2⟩, fun i₁ i₂ h =>
    eA.injective (Subtype.ext (col.injective (congrArg Subtype.val h)))⟩
  obtain ⟨ka, _, hka⟩ := Finset.mem_image.mp huR
  obtain ⟨kb, _, hkb⟩ := Finset.mem_image.mp hvC
  let a : I := ⟨ka, hka ▸ huA⟩
  let b : I := eA.symm ⟨kb, hkb ▸ hvA⟩
  have hrEmb_val : ∀ i : I, (rEmb i).1 = row i.1 := fun _ => rfl
  have hcEmb_val : ∀ i : I, (cEmb i).1 = col (eA i).1 := fun _ => rfl
  have hra : (rEmb a).1 = u := hka
  have hcb : (cEmb b).1 = v := by
    rw [hcEmb_val]
    simp only [b, Equiv.apply_symm_apply]
    exact hkb
  let P : SimpleGraph U := {
    Adj := fun p q => G.Adj p.1 q.1 ∨ (p.1 = u ∧ q.1 = v) ∨ (p.1 = v ∧ q.1 = u)
    symm := ⟨fun _ _ h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨fun p h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.ne rfl
      · exact huv_ne (h1.symm.trans h2)
      · exact huv_ne (h2.symm.trans h1)⟩
  }
  -- 1. Nonempty U
  have hU_ne : Nonempty U := ⟨⟨u, huA⟩⟩
  -- 2. Bipartiteness of P
  have hP_bip : P.IsBipartiteWith (Set.range rEmb) (Set.range cEmb) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro w ⟨i, rfl⟩ ⟨j, hj⟩
      have hv_eq : row i.1 = col (eA j).1 := congrArg Subtype.val hj.symm
      exact Set.disjoint_left.mp hbip.1 ⟨i.1, rfl⟩ ⟨(eA j).1, hv_eq.symm⟩
    · intro p q hpq
      rcases hpq with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hbip.2 hadj with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ | ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        · exact Or.inl ⟨⟨⟨k₁, hk₁ ▸ p.2⟩, Subtype.ext hk₁⟩,
            ⟨eA.symm ⟨k₂, hk₂ ▸ q.2⟩, Subtype.ext (by rw [hcEmb_val]; simp only [Equiv.apply_symm_apply]; exact hk₂)⟩⟩
        · exact Or.inr ⟨⟨eA.symm ⟨k₁, hk₁ ▸ p.2⟩, Subtype.ext (by rw [hcEmb_val]; simp only [Equiv.apply_symm_apply]; exact hk₁)⟩,
            ⟨⟨k₂, hk₂ ▸ q.2⟩, Subtype.ext hk₂⟩⟩
      · exact Or.inl ⟨⟨a, Subtype.ext (hra.trans h1.symm)⟩, ⟨b, Subtype.ext (hcb.trans h2.symm)⟩⟩
      · exact Or.inr ⟨⟨b, Subtype.ext (hcb.trans h1.symm)⟩, ⟨a, Subtype.ext (hra.trans h2.symm)⟩⟩
  -- 3. P is cubic
  have hP_cubic : ∀ w : U, P.degree w = 3 := by
    intro w
    rw [SimpleGraph.degree]
    by_cases hwu : w.1 = u
    · have hbij : (P.neighborFinset w).card = (insert v ((G.neighborFinset u).erase x)).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          have hadj : P.Adj w q := (SimpleGraph.mem_neighborFinset P w q).mp hq
          rcases hadj with hg | ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [hwu] at hg
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hqx => hxA (hqx ▸ q.2), ?_⟩)
            exact (SimpleGraph.mem_neighborFinset G u q.1).mpr hg
          · rw [h2]; exact Finset.mem_insert_self v _
          · exact False.elim (huv_ne (hwu.symm.trans h1))
        · intro q₁ _ q₂ _ h; exact Subtype.ext h
        · intro z hz
          rcases Finset.mem_insert.mp hz with hzv | hz'
          · rw [hzv]
            refine ⟨⟨v, hvA⟩, (SimpleGraph.mem_neighborFinset P w ⟨v, hvA⟩).mpr ?_, rfl⟩
            exact Or.inr (Or.inl ⟨hwu, rfl⟩)
          · rcases Finset.mem_erase.mp hz' with ⟨hzx, hzN⟩
            have hguz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzN
            have hzA : z ∈ A := by
              by_contra hznA
              rcases hcut_char u z huA hznA hguz with ⟨_, rfl⟩ | ⟨h, _⟩
              · exact hzx rfl
              · exact huv_ne h
            refine ⟨⟨z, hzA⟩, (SimpleGraph.mem_neighborFinset P w ⟨z, hzA⟩).mpr ?_, rfl⟩
            exact Or.inl (hwu.symm ▸ hguz)
      rw [hbij, Finset.card_insert_of_notMem]
      · have hxN : x ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u x).mpr hux_adj
        have := Finset.card_erase_add_one hxN
        have h3 : (G.neighborFinset u).card = 3 := hcubic u
        omega
      · intro hv_mem
        exact hnot_uv ((SimpleGraph.mem_neighborFinset G u v).mp (Finset.mem_of_mem_erase hv_mem))
    · by_cases hwv : w.1 = v
      · have hbij : (P.neighborFinset w).card = (insert u ((G.neighborFinset v).erase y)).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq
            have hadj : P.Adj w q := (SimpleGraph.mem_neighborFinset P w q).mp hq
            rcases hadj with hg | ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [hwv] at hg
              refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hqy => hyA (hqy ▸ q.2), ?_⟩)
              exact (SimpleGraph.mem_neighborFinset G v q.1).mpr hg
            · exact False.elim (huv_ne (h1.symm.trans hwv))
            · rw [h2]; exact Finset.mem_insert_self u _
          · intro q₁ _ q₂ _ h; exact Subtype.ext h
          · intro z hz
            rcases Finset.mem_insert.mp hz with hzu | hz'
            · rw [hzu]
              refine ⟨⟨u, huA⟩, (SimpleGraph.mem_neighborFinset P w ⟨u, huA⟩).mpr ?_, rfl⟩
              exact Or.inr (Or.inr ⟨hwv, rfl⟩)
            · rcases Finset.mem_erase.mp hz' with ⟨hzy, hzN⟩
              have hgvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hzN
              have hzA : z ∈ A := by
                by_contra hznA
                rcases hcut_char v z hvA hznA hgvz with ⟨h, _⟩ | ⟨_, rfl⟩
                · exact huv_ne h.symm
                · exact hzy rfl
              refine ⟨⟨z, hzA⟩, (SimpleGraph.mem_neighborFinset P w ⟨z, hzA⟩).mpr ?_, rfl⟩
              exact Or.inl (hwv.symm ▸ hgvz)
        rw [hbij, Finset.card_insert_of_notMem]
        · have hyN : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hvy_adj
          have := Finset.card_erase_add_one hyN
          have h3 : (G.neighborFinset v).card = 3 := hcubic v
          omega
        · intro hu_mem
          exact hnot_uv ((SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_of_mem_erase hu_mem)).symm
      · have hbij : (P.neighborFinset w).card = (G.neighborFinset w.1).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq
            have hadj : P.Adj w q := (SimpleGraph.mem_neighborFinset P w q).mp hq
            rcases hadj with hg | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (SimpleGraph.mem_neighborFinset G w.1 q.1).mpr hg
            · exact False.elim (hwu h1)
            · exact False.elim (hwv h1)
          · intro q₁ _ q₂ _ h; exact Subtype.ext h
          · intro z hz
            have hgwz : G.Adj w.1 z := (SimpleGraph.mem_neighborFinset G w.1 z).mp hz
            have hzA : z ∈ A := by
              by_contra hznA
              rcases hcut_char w.1 z w.2 hznA hgwz with ⟨h, _⟩ | ⟨h, _⟩
              · exact hwu h
              · exact hwv h
            exact ⟨⟨z, hzA⟩, (SimpleGraph.mem_neighborFinset P w ⟨z, hzA⟩).mpr (Or.inl hgwz), rfl⟩
        rw [hbij]
        exact hcubic w.1
  -- 4. P is 3-edge-connected
  have hP_3ec : P.IsEdgeConnected 3 := by
    refine isEdgeConnected_three_of_cutPairs fun B hB_ne hB_nu => ?_
    -- WLOG ⟨v, hvA⟩ ∉ B by replacing B with univ \ B if needed
    suffices ∀ D : Finset U, D.Nonempty → D ≠ Finset.univ → (⟨v, hvA⟩ : U) ∉ D →
        3 ≤ (cutPairs P D).card by
      by_cases hvB : (⟨v, hvA⟩ : U) ∈ B
      · rw [← cutPairs_compl_card P B]
        refine this (Finset.univ \ B) ?_ ?_ (by simp [hvB])
        · by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hB_nu
          ext z
          simp only [Finset.mem_univ, iff_true]
          by_contra hz
          have : z ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          rw [hemp] at this
          exact Finset.notMem_empty z this
        · intro h
          obtain ⟨z, hz⟩ := hB_ne
          have : z ∈ Finset.univ \ B := h.symm ▸ Finset.mem_univ z
          exact (Finset.mem_sdiff.mp this).2 hz
      · exact this B hB_ne hB_nu hvB
    intro D hD_ne hD_nu hvD
    let D_V : Finset V := D.map ⟨Subtype.val, Subtype.val_injective⟩
    have hDV_ne : D_V.Nonempty := hD_ne.map
    have hDV_sub : D_V ⊆ A := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨w, _, rfl⟩
      exact w.2
    have hDV_lt : D_V.card < A.card := by
      have hv_not : v ∉ D_V := by
        intro hv_in
        rcases Finset.mem_map.mp hv_in with ⟨w, hwD, hwv⟩
        have hw_eq : w = ⟨v, hvA⟩ := Subtype.ext hwv
        exact hvD (hw_eq ▸ hwD)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hDV_sub, fun h => hv_not (h ▸ hvA)⟩)
    have hDV_nu : D_V ≠ Finset.univ := fun h => hxA (hDV_sub (h ▸ Finset.mem_univ x))
    have hGD_ge3 : 3 ≤ (cutPairs G D_V).card := hmin D_V hDV_ne hDV_nu hDV_lt
    by_cases huD : (⟨u, huA⟩ : U) ∈ D
    · -- Subcase u ∈ D, v ∉ D: (cutPairs P D).erase (⟨u,_⟩, ⟨v,_⟩) bijects with (cutPairs G D_V).erase (u, x)
      have huv_inP : ((⟨u, huA⟩ : U), (⟨v, hvA⟩ : U)) ∈ cutPairs P D := by
        simp [cutPairs, huD, hvD, P]
      have hux_inG : (u, x) ∈ cutPairs G D_V := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hux_adj⟩
        · exact Finset.mem_map.mpr ⟨⟨u, huA⟩, huD, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => hxA (hDV_sub h)⟩
      have hbij : ((cutPairs P D).erase (⟨u, huA⟩, ⟨v, hvA⟩)).card =
          ((cutPairs G D_V).erase (u, x)).card := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.2.1)) ?_ ?_ ?_
        · intro ⟨p, q⟩ hpq
          rcases Finset.mem_erase.mp hpq with ⟨hne, hmem⟩
          simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hmem
          obtain ⟨⟨hpD, hqD⟩, hadj⟩ := hmem
          have hpv : p.1 ≠ v := fun h => hvD ((Subtype.ext h : p = ⟨v, hvA⟩) ▸ hpD)
          have hgad : G.Adj p.1 q.1 := by
            rcases hadj with hg | ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact hg
            · exact False.elim (hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
            · exact False.elim (hpv h1)
          refine Finset.mem_erase.mpr ⟨fun heq => hxA ((Prod.mk.inj heq).2 ▸ q.2), ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hgad⟩
          · exact Finset.mem_map.mpr ⟨p, hpD, rfl⟩
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q.1, fun h => ?_⟩
            rcases Finset.mem_map.mp h with ⟨q', hq'D, hqq'⟩
            have hq_eq : q' = q := Subtype.ext hqq'
            exact hqD (hq_eq ▸ hq'D)
        · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
          exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
        · intro ⟨p₁, q₁⟩ hpq
          rcases Finset.mem_erase.mp hpq with ⟨hne, hmem⟩
          simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hmem
          obtain ⟨⟨hpDV, hqDV⟩, hadj⟩ := hmem
          rcases Finset.mem_map.mp hpDV with ⟨p, hpD, rfl⟩
          have hpv : p.1 ≠ v := fun h => hvD ((Subtype.ext h : p = ⟨v, hvA⟩) ▸ hpD)
          have hqA : q₁ ∈ A := by
            by_contra hqnA
            rcases hcut_char p.1 q₁ p.2 hqnA hadj with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact hne (Prod.ext h1 h2)
            · exact hpv h1
          have hqD : (⟨q₁, hqA⟩ : U) ∉ D := fun h => hqDV (Finset.mem_map.mpr ⟨⟨q₁, hqA⟩, h, rfl⟩)
          refine ⟨(p, ⟨q₁, hqA⟩), ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, ?_⟩
          · have h1 : p.1 = u := congrArg Subtype.val (Prod.mk.inj heq).1
            have h2 : q₁ = v := congrArg Subtype.val (Prod.mk.inj heq).2
            change G.Adj p.1 q₁ at hadj
            rw [h1, h2] at hadj
            exact hnot_uv hadj
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpD,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqD⟩⟩, Or.inl hadj⟩
      have h1 := Finset.card_erase_add_one huv_inP
      have h2 := Finset.card_erase_add_one hux_inG
      omega
    · -- Subcase u ∉ D, v ∉ D: cutPairs P D bijects directly with cutPairs G D_V
      have hbij : (cutPairs P D).card = (cutPairs G D_V).card := by
        refine Finset.card_bij (fun pq _ => (pq.1.1, pq.2.1)) ?_ ?_ ?_
        · intro ⟨p, q⟩ hpq
          simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hpq
          obtain ⟨⟨hpD, hqD⟩, hadj⟩ := hpq
          have hpu : p.1 ≠ u := fun h => huD ((Subtype.ext h : p = ⟨u, huA⟩) ▸ hpD)
          have hpv : p.1 ≠ v := fun h => hvD ((Subtype.ext h : p = ⟨v, hvA⟩) ▸ hpD)
          have hgad : G.Adj p.1 q.1 := by
            rcases hadj with hg | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hg
            · exact False.elim (hpu h1)
            · exact False.elim (hpv h1)
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hgad⟩
          · exact Finset.mem_map.mpr ⟨p, hpD, rfl⟩
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q.1, fun h => ?_⟩
            rcases Finset.mem_map.mp h with ⟨q', hq'D, hqq'⟩
            have hq_eq : q' = q := Subtype.ext hqq'
            exact hqD (hq_eq ▸ hq'D)
        · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
          exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
        · intro ⟨p₁, q₁⟩ hpq
          simp only [cutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hpq
          obtain ⟨⟨hpDV, hqDV⟩, hadj⟩ := hpq
          rcases Finset.mem_map.mp hpDV with ⟨p, hpD, rfl⟩
          have hpu : p.1 ≠ u := fun h => huD ((Subtype.ext h : p = ⟨u, huA⟩) ▸ hpD)
          have hpv : p.1 ≠ v := fun h => hvD ((Subtype.ext h : p = ⟨v, hvA⟩) ▸ hpD)
          have hqA : q₁ ∈ A := by
            by_contra hqnA
            rcases hcut_char p.1 q₁ p.2 hqnA hadj with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hpu h1
            · exact hpv h1
          have hqD : (⟨q₁, hqA⟩ : U) ∉ D := fun h => hqDV (Finset.mem_map.mpr ⟨⟨q₁, hqA⟩, h, rfl⟩)
          exact ⟨(p, ⟨q₁, hqA⟩), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpD,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqD⟩⟩, Or.inl hadj⟩, rfl⟩
      omega
  -- 5. Copy P.deleteEdges {s(r a, c b)} ⊑ G
  have hP_copy : P.deleteEdges {s(rEmb a, cEmb b)} ⊑ G := by
    refine ⟨⟨⟨Subtype.val, ?_⟩, Subtype.val_injective⟩⟩
    intro p q hpq
    rw [SimpleGraph.deleteEdges_adj] at hpq
    obtain ⟨hadj, hne⟩ := hpq
    rcases hadj with hg | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hg
    · exfalso; apply hne
      have hp : p = rEmb a := Subtype.ext (h1.trans hra.symm)
      have hq : q = cEmb b := Subtype.ext (h2.trans hcb.symm)
      rw [hp, hq]
      exact Set.mem_singleton _
    · exfalso; apply hne
      have hp : p = cEmb b := Subtype.ext (h1.trans hcb.symm)
      have hq : q = rEmb a := Subtype.ext (h2.trans hra.symm)
      rw [hp, hq, Sym2.eq_swap]
      exact Set.mem_singleton _
  -- 6. Signing law on P via Hall matchings m₀ (on V \ A) and m₁ (on (V \ A) \ {x, y})
  let J := {k : K // row k ∉ A}
  let J_col := {k : K // col k ∉ A}
  have hcard_J : Fintype.card J = Fintype.card J_col := by
    have hR : Fintype.card J = Fintype.card K - Fintype.card I :=
      Fintype.card_subtype_compl (fun k : K => row k ∈ A)
    have hC : Fintype.card J_col = Fintype.card K - Fintype.card I_col :=
      Fintype.card_subtype_compl (fun k : K => col k ∈ A)
    omega
  let eB : J ≃ J_col := Fintype.equivOfCardEq hcard_J
  -- Locate a' (y) and b' (x) in J
  obtain ⟨ka', _, hka'⟩ := Finset.mem_image.mp hyR
  obtain ⟨kb', _, hkb'⟩ := Finset.mem_image.mp hxC
  let a' : J := ⟨ka', hka' ▸ hyA⟩
  let b' : J := eB.symm ⟨kb', hkb' ▸ hxA⟩
  have hrow_a' : row a'.1 = y := hka'
  have hcol_b' : col (eB b').1 = x := by simp [b', hkb']
  -- Matching m₀ : Perm J on G[V \ A]
  let rel₀ : J → J → Prop := fun j₁ j₂ => G.Adj (row j₂.1) (col (eB j₁).1)
  have hm₀_ex : ∃ m₀ : Equiv.Perm J, ∀ j : J, G.Adj (row (m₀ j).1) (col (eB j).1) := by
    refine hall_matching_of_deg_bound rel₀ rfl ?_ ?_
    · intro S
      have hsum_ge : ∑ j ∈ S, (Finset.univ.filter (rel₀ j)).card + (if b' ∈ S then 1 else 0) =
          3 * S.card := by
        have h3 : 3 * S.card = ∑ _j ∈ S, 3 := by simp [mul_comm]
        have hite : (if b' ∈ S then 1 else 0) = ∑ j ∈ S, if j = b' then 1 else 0 := by
          rw [Finset.sum_ite_eq']
        rw [h3, hite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdeg : (G.neighborFinset (col (eB j).1)).card = 3 := hcubic (col (eB j).1)
        by_cases hjb : j = b'
        · subst hjb
          rw [if_pos rfl]
          have huN : u ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u).mpr hux_adj.symm
          have hbij : (Finset.univ.filter (rel₀ b')).card = ((G.neighborFinset x).erase u).card := by
            refine Finset.card_bij (fun j₂ _ => row j₂.1) ?_ ?_ ?_
            · intro j₂ hj₂
              have hadj : G.Adj (row j₂.1) x := hcol_b' ▸ (Finset.mem_filter.mp hj₂).2
              exact Finset.mem_erase.mpr ⟨fun h => j₂.2 (h ▸ huA),
                (SimpleGraph.mem_neighborFinset G x (row j₂.1)).mpr hadj.symm⟩
            · intro j₁ _ j₂ _ h; exact Subtype.ext (row.injective h)
            · intro w hw
              rcases Finset.mem_erase.mp hw with ⟨hwu, hwN⟩
              have hadj : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hwN
              have hwR : w ∈ R := hC_adj_R hxC hadj
              rcases Finset.mem_image.mp hwR with ⟨kw, _, rfl⟩
              have hwA : row kw ∉ A := by
                intro h_inA
                rcases hcut_char (row kw) x h_inA hxA hadj.symm with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hwu h1
                · exact Finset.disjoint_left.mp hRC_disj (Finset.mem_image.mpr ⟨kw, Finset.mem_univ kw, rfl⟩) (h1 ▸ hvC)
              exact ⟨⟨kw, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                show G.Adj (row kw) (col (eB b').1); rw [hcol_b']; exact hadj.symm⟩, rfl⟩
          rw [hbij, Finset.card_erase_add_one huN]
          exact hcubic x
        · rw [if_neg hjb, add_zero]
          have hcol_nex : col (eB j).1 ≠ x := fun h =>
            hjb (eB.injective (Subtype.ext (col.injective (h.trans hcol_b'.symm))))
          have hbij : (Finset.univ.filter (rel₀ j)).card = (G.neighborFinset (col (eB j).1)).card := by
            refine Finset.card_bij (fun j₂ _ => row j₂.1) ?_ ?_ ?_
            · intro j₂ hj₂
              exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj₂).2.symm
            · intro j₁ _ j₂ _ h; exact Subtype.ext (row.injective h)
            · intro w hw
              have hadj : G.Adj (col (eB j).1) w := (SimpleGraph.mem_neighborFinset G _ w).mp hw
              have hwR : w ∈ R := hC_adj_R (Finset.mem_image.mpr ⟨(eB j).1, Finset.mem_univ _, rfl⟩) hadj
              rcases Finset.mem_image.mp hwR with ⟨kw, _, rfl⟩
              have hwA : row kw ∉ A := by
                intro h_inA
                rcases hcut_char (row kw) (col (eB j).1) h_inA (eB j).2 hadj.symm with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hcol_nex h2
                · exact Finset.disjoint_left.mp hRC_disj (Finset.mem_image.mpr ⟨kw, Finset.mem_univ kw, rfl⟩) (h1 ▸ hvC)
              exact ⟨⟨kw, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
          rw [hbij]; exact hdeg
      split_ifs at hsum_ge <;> omega
    · intro j₂
      have hcard_le : (Finset.univ.filter (fun j₁ => rel₀ j₁ j₂)).card ≤ (G.neighborFinset (row j₂.1)).card := by
        have : (Finset.univ.filter (fun j₁ => rel₀ j₁ j₂)).card =
            ((Finset.univ.filter (fun j₁ => rel₀ j₁ j₂)).image (fun j₁ => col (eB j₁).1)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro x₁ _ x₂ _ h
          exact eB.injective (Subtype.ext (col.injective h))
        rw [this]
        apply Finset.card_le_card
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j₁, hj₁, rfl⟩
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj₁).2
      exact le_trans hcard_le (le_of_eq (hcubic (row j₂.1)))
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  -- Matching m₁ : Perm J with m₁ b' = a' and ∀ j ≠ b', G.Adj (row (m₁ j).1) (col (eB j).1)
  let J' := {j : J // j ≠ b'}
  let J'' := {j : J // j ≠ a'}
  let rel₁ : J' → J'' → Prop := fun j₁ j₂ => G.Adj (row j₂.1.1) (col (eB j₁.1).1)
  have hcard_J' : Fintype.card J' = Fintype.card J'' := by
    simp [J', J'', Fintype.card_subtype_compl]
  have hm₁_ex : ∃ m₁ : Equiv.Perm J, m₁ b' = a' ∧
      ∀ j : J, j ≠ b' → G.Adj (row (m₁ j).1) (col (eB j).1) := by
    obtain ⟨f₁, hf₁⟩ := hall_matching_of_deg_bound rel₁ hcard_J' (by
      intro S
      -- Count pairs from S to J'': each j₁ ∈ S has 3 neighbors in R' = insert y R'',
      -- and at most 2 of them hit y (since y is adjacent to v ∈ A)!
      have htot : ∀ j₁ ∈ S, (Finset.univ.filter (rel₁ j₁)).card +
          (if G.Adj y (col (eB j₁.1).1) then 1 else 0) = 3 := by
        intro j₁ _
        have hcol_nex : col (eB j₁.1).1 ≠ x := fun h =>
          j₁.2 (eB.injective (Subtype.ext (col.injective (h.trans hcol_b'.symm))))
        have hbij : (Finset.univ.filter (rel₁ j₁)).card =
            ((G.neighborFinset (col (eB j₁.1).1)).erase y).card := by
          refine Finset.card_bij (fun j₂ _ => row j₂.1.1) ?_ ?_ ?_
          · intro j₂ hj₂
            have hadj : G.Adj (row j₂.1.1) (col (eB j₁.1).1) := (Finset.mem_filter.mp hj₂).2
            refine Finset.mem_erase.mpr ⟨fun h => j₂.2 (Subtype.ext (row.injective (h.trans hka'.symm))),
              (SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.ext (row.injective h))
          · intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwy, hwN⟩
            have hadj : G.Adj (col (eB j₁.1).1) w := (SimpleGraph.mem_neighborFinset G _ w).mp hwN
            have hwR : w ∈ R := hC_adj_R (Finset.mem_image.mpr ⟨(eB j₁.1).1, Finset.mem_univ _, rfl⟩) hadj
            rcases Finset.mem_image.mp hwR with ⟨kw, _, rfl⟩
            have hwA : row kw ∉ A := by
              intro h_inA
              rcases hcut_char (row kw) (col (eB j₁.1).1) h_inA (eB j₁.1).2 hadj.symm with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hcol_nex h2
              · exact Finset.disjoint_left.mp hRC_disj (Finset.mem_image.mpr ⟨kw, Finset.mem_univ kw, rfl⟩) (h1 ▸ hvC)
            have hne_a' : (⟨kw, hwA⟩ : J) ≠ a' := fun h => hwy (congrArg (fun t : J => row t.1) h |>.trans hrow_a')
            exact ⟨⟨⟨kw, hwA⟩, hne_a'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
        rw [hbij]
        by_cases hy_adj : G.Adj y (col (eB j₁.1).1)
        · rw [if_pos hy_adj]
          have hyN : y ∈ G.neighborFinset (col (eB j₁.1).1) :=
            (SimpleGraph.mem_neighborFinset G _ y).mpr hy_adj.symm
          rw [Finset.card_erase_add_one hyN]
          exact hcubic _
        · rw [if_neg hy_adj, add_zero]
          have hyN : y ∉ G.neighborFinset (col (eB j₁.1).1) := fun h =>
            hy_adj ((SimpleGraph.mem_neighborFinset G _ y).mp h).symm
          rw [Finset.erase_eq_of_notMem hyN]
          exact hcubic _
      have hsum : ∑ j₁ ∈ S, (Finset.univ.filter (rel₁ j₁)).card +
          (S.filter (fun j₁ => G.Adj y (col (eB j₁.1).1))).card = 3 * S.card := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        calc ∑ j₁ ∈ S, ((Finset.univ.filter (rel₁ j₁)).card +
              if G.Adj y (col (eB j₁.1).1) then 1 else 0)
            = ∑ _j₁ ∈ S, 3 := Finset.sum_congr rfl htot
          _ = 3 * S.card := by simp [mul_comm]
      have hy_le2 : (S.filter (fun j₁ => G.Adj y (col (eB j₁.1).1))).card ≤ 2 := by
        have hinj_c : (S.filter (fun j₁ => G.Adj y (col (eB j₁.1).1))).card =
            ((S.filter (fun j₁ => G.Adj y (col (eB j₁.1).1))).image (fun j₁ => col (eB j₁.1).1)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro x₁ _ x₂ _ h
          exact Subtype.ext (eB.injective (Subtype.ext (col.injective h)))
        rw [hinj_c]
        have hsub : ((S.filter (fun j₁ => G.Adj y (col (eB j₁.1).1))).image (fun j₁ => col (eB j₁.1).1)) ⊆
            (G.neighborFinset y).erase v := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨j₁, hj₁, rfl⟩
          exact Finset.mem_erase.mpr ⟨fun h => (eB j₁.1).2 (h ▸ hvA),
            (SimpleGraph.mem_neighborFinset G y _).mpr (Finset.mem_filter.mp hj₁).2⟩
        have hvN : v ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y v).mpr hvy_adj.symm
        have h1 := Finset.card_erase_add_one hvN
        have h2 : (G.neighborFinset y).card = 3 := hcubic y
        have h3 := Finset.card_le_card hsub
        omega
      omega) (by
      intro j₂
      have hcard_le : (Finset.univ.filter (fun j₁ => rel₁ j₁ j₂)).card ≤
          (G.neighborFinset (row j₂.1.1)).card := by
        have : (Finset.univ.filter (fun j₁ => rel₁ j₁ j₂)).card =
            ((Finset.univ.filter (fun j₁ => rel₁ j₁ j₂)).image (fun j₁ => col (eB j₁.1).1)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro x₁ _ x₂ _ h
          exact Subtype.ext (eB.injective (Subtype.ext (col.injective h)))
        rw [this]
        apply Finset.card_le_card
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j₁, hj₁, rfl⟩
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj₁).2
      exact le_trans hcard_le (le_of_eq (hcubic (row j₂.1.1))))
    let m₁_fn : J → J := fun j => if h : j = b' then a' else (f₁ ⟨j, h⟩).1
    have hm₁_inj : Function.Injective m₁_fn := by
      intro j₁ j₂ h
      by_cases h1 : j₁ = b' <;> by_cases h2 : j₂ = b'
      · exact h1.trans h2.symm
      · simp only [m₁_fn, dif_pos h1, dif_neg h2] at h
        exact False.elim ((f₁ ⟨j₂, h2⟩).2 h.symm)
      · simp only [m₁_fn, dif_neg h1, dif_pos h2] at h
        exact False.elim ((f₁ ⟨j₁, h1⟩).2 h)
      · simp only [m₁_fn, dif_neg h1, dif_neg h2] at h
        exact congrArg Subtype.val (f₁.injective (Subtype.ext h))
    let m₁ : Equiv.Perm J := Equiv.ofBijective m₁_fn (Finite.injective_iff_bijective.mp hm₁_inj)
    refine ⟨m₁, by simp [m₁, m₁_fn], fun j hj => ?_⟩
    simpa [m₁, m₁_fn, hj] using hf₁ ⟨j, hj⟩
  obtain ⟨m₁, hm₁_b', hm₁_adj⟩ := hm₁_ex
  -- Build equivalences σ_R, σ_C : I ⊕ J ≃ K and glue permutations
  let σR : I ⊕ J ≃ K := {
    toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun k => if h : row k ∈ A then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k, h⟩
    left_inv := fun t => by
      cases t with
      | inl i => simp [i.2]
      | inr j => simp [j.2]
    right_inv := fun k => by
      by_cases h : row k ∈ A <;> simp [h]
  }
  let σC : I ⊕ J ≃ K := {
    toFun := Sum.elim (fun i => (eA i).1) (fun j => (eB j).1)
    invFun := fun k =>
      if h : col k ∈ A then Sum.inl (eA.symm ⟨k, h⟩) else Sum.inr (eB.symm ⟨k, h⟩)
    left_inv := fun t => by
      cases t with
      | inl i => simp [(eA i).2]
      | inr j => simp [(eB j).2]
    right_inv := fun k => by
      by_cases h : col k ∈ A <;> simp [h]
  }
  let τ : Equiv.Perm K := σC.symm.trans σR
  let signVal : ℤˣ := -(Equiv.Perm.sign m₀ * Equiv.Perm.sign m₁)
  let commonVal : ℤˣ := ε * Equiv.Perm.sign τ * Equiv.Perm.sign m₀
  have hP_sign : ∀ p : Equiv.Perm I, (∀ j, P.Adj (rEmb (p j)) (cEmb j)) →
      Equiv.Perm.sign p * (if p b = a then signVal else 1) = commonVal := by
    intro p hp
    have unit_sq : ∀ z : ℤˣ, z * z = 1 := fun z => by
      rcases Int.units_eq_one_or z with rfl | rfl <;> decide
    by_cases hpba : p b = a
    · -- Type 1: p uses s(r a, c b) = s(u, v)
      let π₁ : Equiv.Perm (I ⊕ J) :=
        Equiv.swap (Sum.inl a) (Sum.inr a') * Equiv.Perm.sumCongr p m₁
      let q₁ : Equiv.Perm K := τ * σC.permCongr π₁
      have hq₁_adj : ∀ k : K, G.Adj (row (q₁ k)) (col k) := by
        intro k
        have hq_eq : q₁ k = σR (π₁ (σC.symm k)) := by
          simp [q₁, τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
        rw [hq_eq]
        set t := σC.symm k
        have hk : k = σC t := (σC.apply_symm_apply k).symm
        rw [hk]
        cases t with
        | inl i =>
          by_cases hib : i = b
          · subst hib
            have hπ : π₁ (Sum.inl b) = Sum.inr a' := by
              simp [π₁, Equiv.Perm.mul_apply, hpba]
            rw [hπ]
            show G.Adj (row a'.1) (col (eA b).1)
            have : col (eA b).1 = v := hcb
            rw [hrow_a', this]
            exact hvy_adj.symm
          · have hpia : p i ≠ a := fun h => hib (p.injective (h.trans hpba.symm))
            have hπ : π₁ (Sum.inl i) = Sum.inl (p i) := by
              simp [π₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hpia) Sum.inl_ne_inr]
            rw [hπ]
            show G.Adj (row (p i).1) (col (eA i).1)
            rcases hp i with hg | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hg
            · exfalso; exact hpia (rEmb.injective (Subtype.ext (h1.trans hra.symm)))
            · exfalso
              have hr : (rEmb (p i)).1 ∈ R := Finset.mem_image.mpr ⟨(p i).1, Finset.mem_univ _, rfl⟩
              exact Finset.disjoint_left.mp hRC_disj hr (h1 ▸ hvC)
        | inr j =>
          by_cases hjb : j = b'
          · subst hjb
            have hπ : π₁ (Sum.inr b') = Sum.inl a := by
              simp [π₁, Equiv.Perm.mul_apply, hm₁_b']
            rw [hπ]
            show G.Adj (row a.1) (col (eB b').1)
            rw [← hrEmb_val, hra, hcol_b']
            exact hux_adj
          · have hmja : m₁ j ≠ a' := fun h => hjb (m₁.injective (h.trans hm₁_b'.symm))
            have hπ : π₁ (Sum.inr j) = Sum.inr (m₁ j) := by
              simp [π₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hmja)]
            rw [hπ]
            exact hm₁_adj j hjb
      have hsign_q₁ : Equiv.Perm.sign q₁ = ε := hε q₁ hq₁_adj
      have hsign_π₁ : Equiv.Perm.sign π₁ = -1 * (Equiv.Perm.sign p * Equiv.Perm.sign m₁) := by
        simp only [π₁, map_mul, Equiv.Perm.sign_swap Sum.inl_ne_inr, Equiv.Perm.sign_sumCongr]
      have hcalc : Equiv.Perm.sign τ * (-1 * (Equiv.Perm.sign p * Equiv.Perm.sign m₁)) = ε := by
        rwa [map_mul, Equiv.Perm.sign_permCongr, hsign_π₁] at hsign_q₁
      rw [if_pos hpba]
      have hsq_τ := unit_sq (Equiv.Perm.sign τ)
      have hsq_m₁ := unit_sq (Equiv.Perm.sign m₁)
      have hstep : Equiv.Perm.sign p = -(ε * Equiv.Perm.sign τ * Equiv.Perm.sign m₁) := by
        calc Equiv.Perm.sign p
            = (Equiv.Perm.sign τ * Equiv.Perm.sign τ) * Equiv.Perm.sign p *
                (Equiv.Perm.sign m₁ * Equiv.Perm.sign m₁) := by rw [hsq_τ, hsq_m₁, one_mul, mul_one]
          _ = -((Equiv.Perm.sign τ * (-1 * (Equiv.Perm.sign p * Equiv.Perm.sign m₁))) *
                Equiv.Perm.sign τ * Equiv.Perm.sign m₁) := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
                rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h2 | h2 <;>
                rcases Int.units_eq_one_or (Equiv.Perm.sign m₁) with h3 | h3 <;>
                simp [h1, h2, h3]
          _ = -(ε * Equiv.Perm.sign τ * Equiv.Perm.sign m₁) := by rw [hcalc]
      rw [hstep]
      simp only [signVal, commonVal]
      rcases Int.units_eq_one_or ε with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign m₀) with h3 | h3 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign m₁) with h4 | h4 <;>
      simp [h1, h2, h3, h4]
    · -- Type 0: p avoids s(r a, c b)
      let π₀ : Equiv.Perm (I ⊕ J) := Equiv.Perm.sumCongr p m₀
      let q₀ : Equiv.Perm K := τ * σC.permCongr π₀
      have hq₀_adj : ∀ k : K, G.Adj (row (q₀ k)) (col k) := by
        intro k
        have hq_eq : q₀ k = σR (π₀ (σC.symm k)) := by
          simp [q₀, τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
        rw [hq_eq]
        set t := σC.symm k
        have hk : k = σC t := (σC.apply_symm_apply k).symm
        rw [hk]
        cases t with
        | inl i =>
          show G.Adj (row (p i).1) (col (eA i).1)
          rcases hp i with hg | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hg
          · exfalso
            have hpi : p i = a := rEmb.injective (Subtype.ext (h1.trans hra.symm))
            have hib : i = b := cEmb.injective (Subtype.ext (h2.trans hcb.symm))
            exact hpba (hib ▸ hpi)
          · exfalso
            have hr : (rEmb (p i)).1 ∈ R := Finset.mem_image.mpr ⟨(p i).1, Finset.mem_univ _, rfl⟩
            exact Finset.disjoint_left.mp hRC_disj hr (h1 ▸ hvC)
        | inr j =>
          exact hm₀ j
      have hsign_q₀ : Equiv.Perm.sign q₀ = ε := hε q₀ hq₀_adj
      have hcalc : Equiv.Perm.sign τ * (Equiv.Perm.sign p * Equiv.Perm.sign m₀) = ε := by
        rwa [map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr] at hsign_q₀
      rw [if_neg hpba, mul_one]
      simp only [commonVal]
      rcases Int.units_eq_one_or ε with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h3 | h3 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign m₀) with h4 | h4 <;>
      simp_all
  exact ⟨U, I, inferInstance, inferInstance, inferInstance, P, inferInstance, rEmb, cEmb, a, b,
    hU_ne, hP_bip, hP_cubic, hP_3ec, ⟨signVal, commonVal, hP_sign⟩, hP_copy⟩

end Erdos151Piece

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  Erdos151Piece.solve_H1
