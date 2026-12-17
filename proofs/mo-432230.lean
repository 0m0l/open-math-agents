import OMAStatements.S_mo_432230
import Mathlib

namespace OMA.P432230
open OMA.S_mo_432230 SimpleGraph Finset

variable {V : Type*} [Fintype V]

lemma mem_spine {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) :
    v ∈ spineNeighborhood p ↔ v ∈ p.support ∨ ∃ u ∈ p.support, G.Adj u v := by
  unfold spineNeighborhood
  simp

lemma pw_eq (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    pathWeight G s = (2 + ∑ v ∈ s, G.degree v) - s.card := by
  unfold pathWeight
  convert rfl

lemma inner_walk [DecidableEq V] {G : SimpleGraph V} {a b x y : V} (p : G.Walk a b)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : G.Walk x y, ∀ e ∈ q.edges, e ∈ p.edges := by
  refine ⟨(p.takeUntil x hx).reverse.append (p.takeUntil y hy), ?_⟩
  intro e he
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
  rcases he with h | h
  · exact p.edges_takeUntil_subset_edges hx h
  · exact p.edges_takeUntil_subset_edges hy h

lemma chord [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V} (p : G.Walk a b)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hadj : G.Adj x y) :
    s(x, y) ∈ p.edges := by
  obtain ⟨q, hq⟩ := inner_walk p hx hy
  have hb := isAcyclic_iff_forall_isBridge.mp hG (G.mem_edgeSet.mpr hadj)
  exact hq _ (isBridge_iff_forall_walk_mem_edges.mp hb q)

lemma one_nbr [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V} (p : G.Walk a b)
    {w x y : V} (hw : w ∉ p.support) (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hwx : G.Adj w x) (hwy : G.Adj w y) : x = y := by
  by_contra hne
  obtain ⟨q, hq⟩ := inner_walk p hy hx
  have hb := isAcyclic_iff_forall_isBridge.mp hG (G.mem_edgeSet.mpr hwx)
  have hmem := isBridge_iff_forall_walk_mem_edges.mp hb (Walk.cons hwy q)
  rw [Walk.edges_cons, List.mem_cons] at hmem
  rcases hmem with h | h
  · exact hne (Sym2.congr_right.mp h)
  · exact hw (p.fst_mem_support_of_mem_edges (hq _ h))

lemma card_supp [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

lemma pairs_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {a b : V} (p : G.Walk a b) :
    (p.support.toFinset ×ˢ p.support.toFinset).filter (fun xy => G.Adj xy.1 xy.2) =
      (p.darts.map (fun d => d.toProd)).toFinset ∪
        (p.darts.map (fun d => d.toProd.swap)).toFinset := by
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product, List.mem_toFinset, mem_union, List.mem_map]
  constructor
  · rintro ⟨⟨hx, hy⟩, hadj⟩
    have he := chord hG p hx hy hadj
    rw [Walk.edges, List.mem_map] at he
    obtain ⟨d, hd, hde⟩ := he
    rw [Dart.edge] at hde
    rcases Sym2.eq_iff.mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨d, hd, Prod.ext h1 h2⟩
    · exact Or.inr ⟨d, hd, Prod.ext h2 h1⟩
  · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
    · have h1 := p.dart_fst_mem_support_of_mem_darts hd
      have h2 := p.dart_snd_mem_support_of_mem_darts hd
      have h3 := d.adj
      simp only [Prod.ext_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨h1, h2⟩, h3⟩
    · have h1 := p.dart_fst_mem_support_of_mem_darts hd
      have h2 := p.dart_snd_mem_support_of_mem_darts hd
      have h3 := d.adj
      simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨h2, h1⟩, h3.symm⟩

lemma card_pairs [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ((p.support.toFinset ×ˢ p.support.toFinset).filter (fun xy => G.Adj xy.1 xy.2)).card =
      2 * p.length := by
  rw [pairs_eq hG p]
  have hdn := Walk.darts_nodup_of_support_nodup hp.support_nodup
  have hen := Walk.edges_nodup_of_support_nodup hp.support_nodup
  have n1 : (p.darts.map (fun d => d.toProd)).Nodup :=
    hdn.map (fun d d' h => Dart.ext d d' h)
  have n2 : (p.darts.map (fun d => d.toProd.swap)).Nodup :=
    hdn.map (fun d d' h => Dart.ext d d' (Prod.swap_injective h))
  rw [card_union_of_disjoint, List.toFinset_card_of_nodup n1, List.toFinset_card_of_nodup n2,
    List.length_map, List.length_map, Walk.length_darts]
  · ring
  · rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [List.mem_toFinset, List.mem_map] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨d', hd', hdd⟩ := h2
    have hedge : d'.edge = d.edge := by
      rw [Dart.edge, Dart.edge, ← hdd]
      exact Sym2.eq_swap
    have := List.inj_on_of_nodup_map (by simpa [Walk.edges] using hen) hd' hd hedge
    subst this
    have hne := d'.adj.ne
    apply hne
    have := congrArg Prod.fst hdd
    simpa using this.symm

lemma key [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card + p.support.toFinset.card =
      2 + ∑ v ∈ p.support.toFinset, G.degree v := by
  set S := p.support.toFinset with hS
  have hsplit : ∀ v, G.degree v = (S.filter (G.Adj v)).card +
      ((G.neighborFinset v).filter (fun w => w ∉ S)).card := by
    intro v
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (fun w => w ∈ S)]
    congr 2
    ext w
    simp [mem_neighborFinset, and_comm]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  have K1 : ∑ v ∈ S, (S.filter (G.Adj v)).card = 2 * p.length := by
    rw [← card_pairs hG p hp, card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have hdisj : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' →
      Disjoint ((G.neighborFinset v).filter (fun w => w ∉ S))
        ((G.neighborFinset v').filter (fun w => w ∉ S)) := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_neighborFinset] at h1 h2
    apply hne
    rw [hS, List.mem_toFinset] at hv hv' h1
    exact one_nbr hG p h1.2 hv hv' h1.1.symm h2.1.symm
  have K2 : ∑ v ∈ S, ((G.neighborFinset v).filter (fun w => w ∉ S)).card =
      ((spineNeighborhood p).filter (fun w => w ∉ S)).card := by
    rw [← card_biUnion hdisj]
    congr 1
    ext w
    simp only [mem_biUnion, mem_filter, mem_neighborFinset, mem_spine, hS, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, hadj, hw⟩
      exact ⟨Or.inr ⟨v, hv, hadj⟩, hw⟩
    · rintro ⟨h | ⟨v, hv, hadj⟩, hw⟩
      · exact absurd h hw
      · exact ⟨v, hv, hadj, hw⟩
  have K4 : (spineNeighborhood p).card = S.card +
      ((spineNeighborhood p).filter (fun w => w ∉ S)).card := by
    have hsub : S ⊆ spineNeighborhood p := by
      intro v hv
      rw [mem_spine]
      rw [hS, List.mem_toFinset] at hv
      exact Or.inl hv
    rw [← Finset.card_filter_add_card_filter_not (s := spineNeighborhood p)
      (fun w => w ∈ S)]
    congr 2
    ext w
    simp only [mem_filter]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hsub h, h⟩
  rw [K1, K2, K4, card_supp p hp]
  ring


lemma cat_spine [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) : IsCaterpillarSet G (spineNeighborhood p) := by
  have hin : ∀ x ∈ p.support, x ∈ (spineNeighborhood p : Set V) := by
    intro x hx
    rw [Finset.mem_coe, mem_spine]
    exact Or.inl hx
  refine ⟨⟨?_, hG.isAcyclic.induce _⟩, a, b, p, hp, fun v hv => (mem_spine p v).mpr (Or.inl hv),
    subset_rfl⟩
  apply G.induce_connected_of_patches a (hin a p.start_mem_support)
  intro v hv
  rw [Finset.mem_coe, mem_spine] at hv
  rcases hv with hv | ⟨u, hu, huv⟩
  · refine ⟨{x | x ∈ p.support}, fun x hx => hin x hx, p.start_mem_support, hv, ?_⟩
    exact (p.connected_induce_support).preconnected _ _
  · refine ⟨{x | x ∈ p.support} ∪ {v}, ?_, Or.inl p.start_mem_support, Or.inr rfl, ?_⟩
    · rintro x (hx | hx)
      · exact hin x hx
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [Finset.mem_coe, mem_spine]
        exact Or.inr ⟨u, hu, huv⟩
    · have hsing : (G.induce ({v} : Set V)).Preconnected := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        rw [Set.mem_singleton_iff] at hx hy
        subst hx
        subst hy
        exact Reachable.refl _
      exact (G.connected_induce_union (p.connected_induce_support).preconnected hsing hu
        (Set.mem_singleton v) huv).preconnected _ _

lemma cd_eq (G : SimpleGraph V) (hG : G.IsTree) :
    caterpillarDistance G = weightedPathFormula G := by
  classical
  unfold caterpillarDistance weightedPathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨-, a, b, p, hp, -, hsN⟩ := hs.2
    have hk := key hG.isAcyclic p hp
    calc s.card ≤ (spineNeighborhood p).card := Finset.card_le_card hsN
      _ = pathWeight G p.support.toFinset := by rw [pw_eq]; omega
      _ ≤ _ := Finset.le_sup (f := pathWeight G)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, p, hp, rfl⟩)
  · apply Finset.sup_le
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨a, b, p, hp, rfl⟩ := hs.2
    have hk := key hG.isAcyclic p hp
    calc pathWeight G p.support.toFinset = (spineNeighborhood p).card := by rw [pw_eq]; omega
      _ ≤ _ := Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, cat_spine hG p hp⟩)

lemma deg_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
    H.degree (φ v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have : H.neighborFinset (φ v) = (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
    ext w
    rw [Finset.mem_map, mem_neighborFinset]
    constructor
    · intro h
      refine ⟨φ.symm w, ?_, by simp⟩
      rw [mem_neighborFinset, ← φ.map_adj_iff]
      simpa using h
    · rintro ⟨u, hu, rfl⟩
      rw [mem_neighborFinset] at hu
      simpa using φ.map_adj_iff.mpr hu
  rw [this, card_map]

lemma wpf_le {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (hc : Fintype.card V = Fintype.card W) :
    weightedPathFormula H ≤ weightedPathFormula G := by
  classical
  unfold weightedPathFormula
  rw [hc]
  apply Nat.sub_le_sub_left
  apply Finset.sup_le
  intro s hs
  rw [Finset.mem_filter] at hs
  obtain ⟨a, b, p, hp, rfl⟩ := hs.2
  have hq : (p.map φ.toHom).IsPath := (Walk.isPath_map_iff_of_injective φ.injective).mpr hp
  have hw : pathWeight G p.support.toFinset = pathWeight H (p.map φ.toHom).support.toFinset := by
    have hmap : (p.support.map φ.toHom).toFinset = p.support.toFinset.image φ := by
      ext x
      simp
    rw [pw_eq, pw_eq, Walk.support_map, hmap, Finset.card_image_of_injective _
      φ.injective, Finset.sum_image (fun x _ y _ h => φ.injective h)]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (deg_iso φ v).symm
  rw [hw]
  exact Finset.le_sup (f := pathWeight H)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, p.map φ.toHom, hq, rfl⟩)

lemma wpf_iso {G H : SimpleGraph V} (φ : G ≃g H) :
    weightedPathFormula G = weightedPathFormula H :=
  le_antisymm (wpf_le φ.symm rfl) (wpf_le φ rfl)

lemma orbit_sum {Gp α : Type*} [Group Gp] [MulAction Gp α] [Finite Gp] [Fintype α]
    [Fintype (MulAction.orbitRel.Quotient Gp α)] (H : α → ℚ)
    (hH : ∀ (g : Gp) x, H (g • x) = H x) :
    ∑ x : α, (Nat.card (MulAction.stabilizer Gp x) : ℚ) * H x =
      (Nat.card Gp : ℚ) * ∑ ω : MulAction.orbitRel.Quotient Gp α, H ω.out := by
  classical
  rw [Fintype.sum_equiv (MulAction.selfEquivSigmaOrbits Gp α)
    (fun x => (Nat.card (MulAction.stabilizer Gp x) : ℚ) * H x)
    (fun σ => (Nat.card (MulAction.stabilizer Gp (σ.2 : α)) : ℚ) * H σ.2) (fun x => rfl),
    Fintype.sum_sigma, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun ω => ?_
  have hcard : ∀ y : α, y ∈ MulAction.orbit Gp ω.out →
      (Nat.card (MulAction.stabilizer Gp y) : ℚ) * Nat.card (MulAction.orbit Gp ω.out) =
        Nat.card Gp := by
    intro y hy
    rw [← MulAction.orbit_eq_iff.mpr hy]
    have h1 := Subgroup.card_mul_index (MulAction.stabilizer Gp y)
    rw [MulAction.index_stabilizer, Set.ncard_eq_toFinset_card'] at h1
    rw [Nat.card_eq_fintype_card (α := MulAction.orbit Gp y), ← Set.toFinset_card]
    exact_mod_cast h1
  have hne : (Nat.card (MulAction.orbit Gp ω.out) : ℚ) ≠ 0 := by
    haveI : Nonempty (MulAction.orbit Gp ω.out) := ⟨⟨ω.out, MulAction.mem_orbit_self _⟩⟩
    have : 0 < Nat.card (MulAction.orbit Gp ω.out) := Nat.card_pos
    exact_mod_cast this.ne'
  have hy : ∀ y : MulAction.orbit Gp ω.out,
      (Nat.card (MulAction.stabilizer Gp (y : α)) : ℚ) * H y =
        ((Nat.card Gp : ℚ) / Nat.card (MulAction.orbit Gp ω.out)) * H ω.out := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := hy
    rw [hH]
    congr 1
    rw [eq_div_iff hne]
    exact hcard _ ⟨g, rfl⟩
  rw [Fintype.sum_congr _ _ hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  field_simp

end OMA.P432230

open OMA.S_mo_432230 OMA.P432230 in
theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  intro n hn b
  have hinv : ∀ (g : Equiv.Perm (Fin n)) (T : LabelledTree n),
      weightedPathFormula (g • T).val = weightedPathFormula T.val := fun g T =>
    wpf_iso (SimpleGraph.Iso.comap g.symm T.val)
  have hdel : ∀ t : FreeTree n, deletion t = weightedPathFormula t.out.val := fun t =>
    cd_eq _ t.out.property
  let E : LabelledTree n → Prop := fun T => b = false ∨ 0 < weightedPathFormula T.val
  classical
  let H1 : LabelledTree n → ℚ := fun T => if E T then (weightedPathFormula T.val : ℚ) else 0
  let H2 : LabelledTree n → ℚ := fun T => if E T then 1 else 0
  have hH1 : ∀ (g : Equiv.Perm (Fin n)) T, H1 (g • T) = H1 T := by
    intro g T
    simp only [H1, E, hinv]
  have hH2 : ∀ (g : Equiv.Perm (Fin n)) T, H2 (g • T) = H2 T := by
    intro g T
    simp only [H2, E, hinv]
  have hN : (Nat.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Equiv.Perm (Fin n))).ne'
  unfold freeMean weightedMean
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.card_filter]
  have e1 : ∀ T : LabelledTree n, (if (b = false ∨ 0 < weightedPathFormula T.val) then
      (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ) else 0) =
      (Nat.card (MulAction.stabilizer (Equiv.Perm (Fin n)) T) : ℚ) * H1 T := by
    intro T
    simp only [H1, E, automorphisms]
    split_ifs <;> simp
  have e2 : ∀ T : LabelledTree n, (if (b = false ∨ 0 < weightedPathFormula T.val) then
      (automorphisms T : ℚ) else 0) =
      (Nat.card (MulAction.stabilizer (Equiv.Perm (Fin n)) T) : ℚ) * H2 T := by
    intro T
    simp only [H2, E, automorphisms]
    split_ifs <;> simp
  simp only [e1, e2]
  rw [@orbit_sum (Equiv.Perm (Fin n)) (LabelledTree n) _ _ _ (Fintype.ofFinite _)
      (Fintype.ofFinite _) H1 hH1,
    @orbit_sum (Equiv.Perm (Fin n)) (LabelledTree n) _ _ _ (Fintype.ofFinite _)
      (Fintype.ofFinite _) H2 hH2, mul_div_mul_left _ _ hN]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [H1, E, hdel]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [H2, E, hdel]
