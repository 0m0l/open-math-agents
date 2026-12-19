import OMAStatements.S_mo_403353
import Mathlib

namespace OMA.P_mo_403353

open OMA.S_mo_403353
open scoped BigOperators

private lemma admissible_edge_card_ge_two {v : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) {e : Finset (Fin v)} (he : e ∈ E) : 2 ≤ e.card := by
  have h := (hadm.2 e he e he).mpr rfl
  rwa [Finset.inter_self] at h

private lemma sum_edge_card_eq_sum_degree {v : ℕ} (E : EdgeFamily v) :
    ∑ e ∈ E, e.card = ∑ x : Fin v, degree E x := by
  classical
  have h1 : ∀ e ∈ E, e.card = ∑ x : Fin v, if x ∈ e then 1 else 0 := fun e _ => by
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∀ x : Fin v, degree E x = ∑ e ∈ E, if x ∈ e then 1 else 0 := fun x => by
    simp only [degree, Finset.sum_boole, Nat.cast_id]
  calc
    ∑ e ∈ E, e.card = ∑ e ∈ E, ∑ x : Fin v, if x ∈ e then 1 else 0 := Finset.sum_congr rfl h1
    _ = ∑ x : Fin v, ∑ e ∈ E, if x ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ x : Fin v, degree E x := Finset.sum_congr rfl fun x _ => (h2 x).symm

private lemma phi_eq_card_add_excess {v : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) :
    phi E w = E.card + ∑ x : Fin v, (w x - degree E x) := by
  have hge2 : ∀ e ∈ E, 2 ≤ e.card := fun e he => admissible_edge_card_ge_two hadm he
  have hsum_e : ∑ e ∈ E, (e.card - 1) + E.card = ∑ e ∈ E, e.card := by
    calc
      ∑ e ∈ E, (e.card - 1) + E.card = ∑ e ∈ E, (e.card - 1) + ∑ _e ∈ E, 1 := by simp
      _ = ∑ e ∈ E, (e.card - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ e ∈ E, e.card := by
        refine Finset.sum_congr rfl fun e he => ?_
        have := hge2 e he
        omega
  have hle_e : E.card ≤ ∑ e ∈ E, (e.card - 1) := by
    calc
      E.card = ∑ _e ∈ E, 1 := by simp
      _ ≤ ∑ e ∈ E, (e.card - 1) := Finset.sum_le_sum fun e he => by
        have := hge2 e he
        omega
  have hsum_w : ∑ x : Fin v, (w x - degree E x) + ∑ x : Fin v, degree E x = ∑ x : Fin v, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdx : degree E x ≤ w x := le_trans (le_max_left _ _) (hadm.1 x)
    omega
  have hdeg := sum_edge_card_eq_sum_degree E
  unfold phi
  omega

private lemma degree_le_card {v : ℕ} (E : EdgeFamily v) (x : Fin v) :
    degree E x ≤ E.card :=
  Finset.card_filter_le E (fun e => x ∈ e)

private lemma weight_le_of_labeled {n v : ℕ} (G : Labeled n v) (x : Fin v) :
    G.val.weight x ≤ n := by
  have hadm := G.prop.2.1
  have hphi := G.prop.2.2
  rw [phi_eq_card_add_excess hadm] at hphi
  have hdx : degree (edges G.val.graph) x ≤ G.val.weight x :=
    le_trans (le_max_left _ _) (hadm.1 x)
  have hdeg_le : degree (edges G.val.graph) x ≤ (edges G.val.graph).card :=
    degree_le_card _ x
  have hex_le : G.val.weight x - degree (edges G.val.graph) x ≤
      ∑ y : Fin v, (G.val.weight y - degree (edges G.val.graph) y) :=
    Finset.single_le_sum (fun y _ => Nat.zero_le (G.val.weight y - degree (edges G.val.graph) y))
      (Finset.mem_univ x)
  omega

private lemma vertex_bound_of_labeled {n v : ℕ} (G : Labeled n v) :
    v ≤ vertexBound n := by
  classical
  set E := edges G.val.graph
  set w := G.val.weight
  have hadm : admissible E w := G.prop.2.1
  have hphi : phi E w = n := G.prop.2.2
  have hdecomp : n = E.card + ∑ x : Fin v, (w x - degree E x) := by
    rw [← hphi, phi_eq_card_add_excess hadm]
  have hm_le : E.card ≤ n := by omega
  let V2 : Finset (Fin v) := Finset.univ.filter (fun x => 2 ≤ degree E x)
  let V1 : Finset (Fin v) := Finset.univ.filter (fun x => degree E x ≤ 1)
  have hv_split : V2.card + V1.card = v := by
    have hunion : V2 ∪ V1 = Finset.univ := by
      ext x
      simp only [V2, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (by omega)
    have hdisj : Disjoint V2 V1 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [V2, V1, Finset.mem_filter] at hx1 hx2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpair_ex : ∀ x ∈ V2, ∃ s ∈ E.powersetCard 2, ∀ e ∈ s, x ∈ e := by
    intro x hx
    have hx2 : 2 ≤ (E.filter (fun e => x ∈ e)).card := (Finset.mem_filter.mp hx).2
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hx2
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨fun e he => (Finset.mem_filter.mp (hs_sub he)).1, hs_card⟩, ?_⟩
    intro e he
    exact (Finset.mem_filter.mp (hs_sub he)).2
  choose pairFun hpairMem hpairInc using fun (x : Fin v) (hx : x ∈ V2) => hpair_ex x hx
  have hV2_le : V2.card ≤ n.choose 2 := by
    have hinj : Set.InjOn (fun x : Fin v => if hx : x ∈ V2 then pairFun x hx else ∅) (V2 : Set (Fin v)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only [dif_pos hx, dif_pos hy] at hxy
      have hcard2 : (pairFun x hx).card = 2 := (Finset.mem_powersetCard.mp (hpairMem x hx)).2
      have hsubE : pairFun x hx ⊆ E := (Finset.mem_powersetCard.mp (hpairMem x hx)).1
      obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by omega : 1 < (pairFun x hx).card)
      have hx_ef : x ∈ e ∩ f := Finset.mem_inter.mpr ⟨hpairInc x hx e he, hpairInc x hx f hf⟩
      have hy_ef : y ∈ e ∩ f := Finset.mem_inter.mpr
        ⟨hpairInc y hy e (hxy ▸ he), hpairInc y hy f (hxy ▸ hf)⟩
      by_contra hne
      have h2 : 2 ≤ (e ∩ f).card := by
        have hsub : {x, y} ⊆ e ∩ f := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hpairCard : ({x, y} : Finset (Fin v)).card = 2 := Finset.card_pair hne
        exact hpairCard ▸ Finset.card_le_card hsub
      exact hef ((hadm.2 e (hsubE he) f (hsubE hf)).mp h2)
    have hmap : V2.card ≤ (E.powersetCard 2).card := by
      refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ V2 then pairFun x hx else ∅) ?_ hinj
      intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      rw [dif_pos hx]
      exact hpairMem x hx
    rw [Finset.card_powersetCard] at hmap
    exact hmap.trans (Nat.choose_le_choose 2 hm_le)
  have hV1_le : V1.card ≤ n / 2 := by
    have hsum1 : 2 * V1.card ≤ ∑ x ∈ V1, (w x - degree E x) := by
      calc
        2 * V1.card = ∑ _x ∈ V1, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ V1, (w x - degree E x) := Finset.sum_le_sum fun x hx => by
          have hx1 : degree E x ≤ 1 := (Finset.mem_filter.mp hx).2
          have hw3 : 3 ≤ w x := le_trans (le_max_right _ _) (hadm.1 x)
          omega
    have hsum2 : ∑ x ∈ V1, (w x - degree E x) ≤ ∑ x : Fin v, (w x - degree E x) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ V1)
    have h2v1 : 2 * V1.card ≤ n := by omega
    omega
  unfold vertexBound
  omega

private abbrev ValidPair (n v : ℕ) :=
  {d : EdgeFamily v × (Fin v → Fin (n + 1)) //
    admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n}

private noncomputable def toValidPair {n v : ℕ} (G : Labeled n v) : ValidPair n v :=
  ⟨(edges G.val.graph, fun x => ⟨G.val.weight x, Nat.lt_succ_of_le (weight_le_of_labeled G x)⟩),
    G.prop.2.1, G.prop.2.2⟩

private noncomputable def ofValidPair {n v : ℕ} (d : ValidPair n v) : Labeled n v :=
  ⟨{ graph :=
      { vertexSet := Set.univ
        edgeSet := {s : Set (Fin v) | ∃ e ∈ d.1.1, (e : Set (Fin v)) = s}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ => Set.mem_univ _ }
     weight := fun x => (d.1.2 x : ℕ) },
   by
     have hedges : edges
         ({ vertexSet := Set.univ
            edgeSet := {s : Set (Fin v) | ∃ e ∈ d.1.1, (e : Set (Fin v)) = s}
            subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ => Set.mem_univ _ } : Hypergraph (Fin v)) =
         d.1.1 := by
       ext e
       simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
         Finset.coe_inj, exists_eq_right]
     refine ⟨rfl, ?_, ?_⟩
     · rw [hedges]; exact d.prop.1
     · rw [hedges]; exact d.prop.2⟩

private lemma ofValidPair_toValidPair {n v : ℕ} (G : Labeled n v) :
    ofValidPair (toValidPair G) = G := by
  classical
  apply Subtype.ext
  rcases G with ⟨⟨H, w⟩, hV, _, _⟩
  simp only [ofValidPair, toValidPair]
  congr 1
  · apply Hypergraph.ext
    · exact hV.symm
    · ext s
      simp only [Set.mem_ofPred_eq, edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact he
      · intro hs
        refine ⟨(Set.toFinite s).toFinset, ?_, ?_⟩
        · simpa using hs
        · simp

private lemma toValidPair_ofValidPair {n v : ℕ} (d : ValidPair n v) :
    toValidPair (ofValidPair d) = d := by
  apply Subtype.ext
  rcases d with ⟨⟨E, w⟩, _, _⟩
  apply Prod.ext
  · ext e
    simp only [toValidPair, ofValidPair, edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Finset.coe_inj, exists_eq_right]
  · ext x
    rfl

private noncomputable def labeledEquiv (n v : ℕ) : Labeled n v ≃ ValidPair n v where
  toFun := toValidPair
  invFun := ofValidPair
  left_inv := ofValidPair_toValidPair
  right_inv := toValidPair_ofValidPair

private lemma finite_labeled (n v : ℕ) : Finite (Labeled n v) :=
  Finite.of_equiv (ValidPair n v) (labeledEquiv n v).symm

private lemma edges_image_perm {v : ℕ} (H : Hypergraph (Fin v)) (σ : Equiv.Perm (Fin v)) :
    edges (H.image σ) = (edges H).image (fun e => e.map σ.toEmbedding) := by
  classical
  ext e
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Hypergraph.mem_edgeSet_image]
  constructor
  · rintro ⟨s, hs, hse⟩
    refine ⟨(Set.toFinite s).toFinset, ?_, ?_⟩
    · simpa [Set.Finite.coe_toFinset] using hs
    · apply Finset.coe_injective
      simpa [Finset.coe_map, Set.Finite.coe_toFinset] using hse
  · rintro ⟨e', he', rfl⟩
    exact ⟨(e' : Set (Fin v)), he', by simp [Finset.coe_map]⟩

private lemma degree_image_perm {v : ℕ} (E : EdgeFamily v) (σ : Equiv.Perm (Fin v)) (x : Fin v) :
    degree (E.image (fun e => e.map σ.toEmbedding)) x = degree E (σ.symm x) := by
  classical
  unfold degree
  have hbij : ((E.image (fun e => e.map σ.toEmbedding)).filter (fun e => x ∈ e)) =
      (E.filter (fun e => σ.symm x ∈ e)).image (fun e => e.map σ.toEmbedding) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, hx⟩
      refine ⟨e', ⟨he', ?_⟩, rfl⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hy
    · rintro ⟨e', ⟨he', hx⟩, rfl⟩
      refine ⟨⟨e', he', rfl⟩, ?_⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨σ.symm x, hx, σ.apply_symm_apply x⟩
  rw [hbij, Finset.card_image_of_injective]
  intro e₁ e₂ h
  exact Finset.map_injective σ.toEmbedding h

private lemma relabel_mem_labeled {n v : ℕ} (G : Labeled n v) (σ : Equiv.Perm (Fin v)) :
    (relabel G.val σ).graph.vertexSet = Set.univ ∧
      admissible (edges (relabel G.val σ).graph) (relabel G.val σ).weight ∧
      phi (edges (relabel G.val σ).graph) (relabel G.val σ).weight = n := by
  have hadm := G.prop.2.1
  have hedges := edges_image_perm G.val.graph σ
  refine ⟨?_, ?_, ?_⟩
  · change σ '' G.val.graph.vertexSet = Set.univ
    rw [G.prop.1, Set.image_univ, Equiv.range_eq_univ]
  · dsimp only [relabel]
    rw [hedges]
    constructor
    · intro x
      rw [degree_image_perm]
      exact hadm.1 (σ.symm x)
    · intro e he f hf
      rw [Finset.mem_image] at he hf
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨f', hf', rfl⟩ := hf
      have hinter : e'.map σ.toEmbedding ∩ f'.map σ.toEmbedding = (e' ∩ f').map σ.toEmbedding := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          obtain rfl : a = b := σ.injective hab.symm
          exact ⟨a, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [hinter, Finset.card_map, Finset.map_inj]
      exact hadm.2 e' he' f' hf'
  · dsimp only [relabel]
    rw [phi, hedges]
    have hsum1 : ∑ x : Fin v, G.val.weight (σ.symm x) = ∑ x : Fin v, G.val.weight x :=
      Equiv.sum_comp σ.symm G.val.weight
    have hsum2 : ∑ e ∈ (edges G.val.graph).image (fun e => e.map σ.toEmbedding), (e.card - 1) =
        ∑ e ∈ edges G.val.graph, (e.card - 1) := by
      rw [Finset.sum_image (f := fun e : Finset (Fin v) => e.card - 1)]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_map]
      · intro e₁ _ e₂ _ h
        exact Finset.map_injective σ.toEmbedding h
    rw [hsum1, hsum2]
    exact G.prop.2.2

private noncomputable instance instMulActionLabeled (n v : ℕ) :
    MulAction (Equiv.Perm (Fin v)) (Labeled n v) where
  smul σ G := ⟨relabel G.val σ, relabel_mem_labeled G σ⟩
  one_smul G := by
    apply Subtype.ext
    change relabel G.val (1 : Equiv.Perm (Fin v)) = G.val
    rcases G with ⟨⟨H, w⟩, _, _, _⟩
    dsimp only [relabel]
    congr 1
    apply Hypergraph.ext
    · change (1 : Equiv.Perm (Fin v)) '' H.vertexSet = H.vertexSet
      simp
    · change Set.image (1 : Equiv.Perm (Fin v)) '' H.edgeSet = H.edgeSet
      simp
  mul_smul σ τ G := by
    apply Subtype.ext
    change relabel G.val (σ * τ) = relabel (relabel G.val τ) σ
    rcases G with ⟨⟨H, w⟩, _, _, _⟩
    dsimp only [relabel]
    congr 1
    change H.image (⇑σ ∘ ⇑τ) = (H.image ⇑τ).image ⇑σ
    exact (Hypergraph.image_image H).symm

private lemma smul_labeled_def {n v : ℕ} (σ : Equiv.Perm (Fin v)) (G : Labeled n v) :
    (σ • G).val = relabel G.val σ := rfl

private lemma nat_card_fixedBy_eq_fixedCount (n v : ℕ) (σ : Equiv.Perm (Fin v)) :
    Nat.card (MulAction.fixedBy (Labeled n v) σ) = fixedCount n v σ := by
  classical
  have : Finite (Labeled n v) := finite_labeled n v
  have hmem : ∀ G : Labeled n v,
      G ∈ MulAction.fixedBy (Labeled n v) σ ↔
        (edges G.val.graph).image (fun e => e.map σ.toEmbedding) = edges G.val.graph ∧
          ∀ x, G.val.weight (σ x) = G.val.weight x := by
    intro G
    rw [MulAction.mem_fixedBy]
    constructor
    · intro h
      have hval : (σ • G).val = G.val := congrArg Subtype.val h
      rw [smul_labeled_def] at hval
      rcases G with ⟨⟨H, w⟩, _, _, _⟩
      simp only [relabel] at hval
      have hH : H.image σ = H := congrArg Weighted.graph hval
      have hw : (fun x => w (σ.symm x)) = w := congrArg Weighted.weight hval
      refine ⟨?_, fun x => ?_⟩
      · rw [← edges_image_perm H σ, hH]
      · have hx := congrFun hw (σ x)
        simpa using hx.symm
    · rintro ⟨hE, hw⟩
      apply Subtype.ext
      rw [smul_labeled_def]
      rcases G with ⟨⟨H, w⟩, hV, _, _⟩
      dsimp only [relabel] at hE hw ⊢
      congr 1
      · apply Hypergraph.ext
        · change σ '' H.vertexSet = H.vertexSet
          rw [hV, Set.image_univ, Equiv.range_eq_univ]
        · ext s
          have hfin : ∃ e : Finset (Fin v), (e : Set (Fin v)) = s :=
            ⟨(Set.toFinite s).toFinset, Set.Finite.coe_toFinset _⟩
          rcases hfin with ⟨e, rfl⟩
          have h1 : (e : Set (Fin v)) ∈ (H.image σ).edgeSet ↔ e ∈ edges (H.image σ) := by
            simp [edges]
          have h2 : (e : Set (Fin v)) ∈ H.edgeSet ↔ e ∈ edges H := by
            simp [edges]
          rw [h1, h2, edges_image_perm, hE]
      · ext x
        have hx := hw (σ.symm x)
        simpa using hx.symm
  let P : EdgeFamily v × (Fin v → Fin (n + 1)) → Prop := fun d =>
    admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n ∧
      d.1.image (fun e => e.map σ.toEmbedding) = d.1 ∧ (∀ x, d.2 (σ x) = d.2 x)
  let eqv : MulAction.fixedBy (Labeled n v) σ ≃ {d : EdgeFamily v × (Fin v → Fin (n + 1)) // P d} :=
    { toFun := fun ⟨G, hG⟩ =>
        let d := toValidPair G
        ⟨d.1, d.prop.1, d.prop.2, by
          have h := (hmem G).mp hG
          exact ⟨h.1, fun x => Fin.ext (h.2 x)⟩⟩
      invFun := fun ⟨d, hd1, hd2, hd3, hd4⟩ =>
        ⟨ofValidPair ⟨d, hd1, hd2⟩, (hmem _).mpr (by
          have hedges : edges (ofValidPair ⟨d, hd1, hd2⟩).val.graph = d.1 := by
            ext e
            simp [ofValidPair, edges]
          rw [hedges]
          exact ⟨hd3, fun x => congrArg Fin.val (hd4 x)⟩)⟩
      left_inv := fun ⟨G, _⟩ => by
        apply Subtype.ext
        exact ofValidPair_toValidPair G
      right_inv := fun ⟨d, hd1, hd2, _, _⟩ => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (toValidPair_ofValidPair ⟨d, hd1, hd2⟩) }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private noncomputable def orbitSliceTo (n v : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin v)) (Labeled n v) →
      {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} :=
  Quotient.lift (fun G : Labeled n v =>
      (⟨Set.range (relabel G.val), G, rfl⟩ :
        {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)}))
    fun G₁ G₂ (h : G₁ ∈ MulAction.orbit (Equiv.Perm (Fin v)) G₂) => by
      obtain ⟨σ, hσ⟩ := h
      change σ • G₂ = G₁ at hσ
      apply Subtype.ext
      change Set.range (relabel G₁.val) = Set.range (relabel G₂.val)
      ext W
      simp only [Set.mem_range]
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * σ, ?_⟩
        change ((τ * σ) • G₂).val = (τ • G₁).val
        rw [mul_smul, hσ]
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * σ⁻¹, ?_⟩
        change ((τ * σ⁻¹) • G₁).val = (τ • G₂).val
        rw [← hσ, smul_smul, mul_assoc, inv_mul_cancel, mul_one]

private noncomputable def orbitSliceEquiv (n v : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin v)) (Labeled n v) ≃
      {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} where
  toFun := orbitSliceTo n v
  invFun C := Quotient.mk'' C.prop.choose
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h G =>
      apply Quotient.sound'
      let C := orbitSliceTo n v (Quotient.mk'' G)
      have hspec : Set.range (relabel G.val) = Set.range (relabel C.prop.choose.val) :=
        C.prop.choose_spec
      have hmem : G.val ∈ Set.range (relabel C.prop.choose.val) := by
        rw [← hspec]
        exact ⟨(1 : Equiv.Perm (Fin v)), by
          change ((1 : Equiv.Perm (Fin v)) • G).val = G.val
          rw [one_smul]⟩
      obtain ⟨σ, hσ⟩ := hmem
      refine ⟨σ⁻¹, ?_⟩
      change σ⁻¹ • G = C.prop.choose
      have hact : σ • C.prop.choose = G := Subtype.ext hσ
      rw [← hact, smul_smul, inv_mul_cancel, one_smul]
  right_inv C := by
    apply Subtype.ext
    change Set.range (relabel C.prop.choose.val) = C.val
    exact C.prop.choose_spec.symm

end OMA.P_mo_403353

open OMA.S_mo_403353 OMA.P_mo_403353
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_403353.main := by
  classical
  intro n
  have hL_fin : ∀ v : ℕ, Finite (Labeled n v) := finite_labeled n
  have hL_card : ∀ v : ℕ, Nat.card (Labeled n v) = fixedCount n v (Equiv.refl _) := by
    intro v
    have h1 : Nat.card (Labeled n v) = Fintype.card (ValidPair n v) := by
      rw [Nat.card_congr (labeledEquiv n v), Nat.card_eq_fintype_card]
    rw [h1, Fintype.card_subtype]
    unfold fixedCount
    congr 1
    ext ⟨E, w⟩
    simp [Finset.image_id']
  have hO_fin : ∀ v : ℕ,
      Finite {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} := by
    intro v
    have : Finite (Labeled n v) := hL_fin v
    have : Finite (MulAction.orbitRel.Quotient (Equiv.Perm (Fin v)) (Labeled n v)) :=
      Quotient.finite _
    exact Finite.of_equiv _ (orbitSliceEquiv n v)
  have hO_card : ∀ v : ℕ,
      Nat.card {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} =
        (∑ σ : Equiv.Perm (Fin v), fixedCount n v σ) / v.factorial := by
    intro v
    have : Finite (Labeled n v) := hL_fin v
    have : Fintype (Labeled n v) := Fintype.ofFinite _
    have : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin v)) (Labeled n v)) :=
      Fintype.ofFinite _
    have : ∀ σ : Equiv.Perm (Fin v), Fintype (MulAction.fixedBy (Labeled n v) σ) :=
      fun σ => Fintype.ofFinite _
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin v)) (Labeled n v)
    have hsum_eq : ∑ σ : Equiv.Perm (Fin v), Fintype.card (MulAction.fixedBy (Labeled n v) σ) =
        ∑ σ : Equiv.Perm (Fin v), fixedCount n v σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.card_eq_nat_card, nat_card_fixedBy_eq_fixedCount]
    rw [hsum_eq, Fintype.card_perm, Fintype.card_fin] at hburn
    have hdiv : (∑ σ : Equiv.Perm (Fin v), fixedCount n v σ) / v.factorial =
        Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin v)) (Labeled n v)) := by
      rw [hburn, Nat.mul_div_cancel _ (Nat.factorial_pos v)]
    rw [hdiv, Nat.card_congr (orbitSliceEquiv n v).symm, Nat.card_eq_fintype_card]
  have hU_eqv : Unlabeled n ≃
      Σ v : Fin (vertexBound n + 1),
        {C : Set (Weighted (v : ℕ)) // ∃ G : Labeled n (v : ℕ), C = Set.range (relabel G.val)} :=
    { toFun := fun ⟨v, C⟩ =>
        let G := C.prop.choose
        ⟨⟨v, Nat.lt_succ_of_le (vertex_bound_of_labeled G)⟩, C⟩
      invFun := fun ⟨v, C⟩ => ⟨(v : ℕ), C⟩
      left_inv := fun ⟨v, C⟩ => rfl
      right_inv := fun ⟨⟨v, hv⟩, C⟩ => rfl }
  have hU_fin : Finite (Unlabeled n) := by
    have : ∀ v : Fin (vertexBound n + 1),
        Finite {C : Set (Weighted (v : ℕ)) // ∃ G : Labeled n (v : ℕ), C = Set.range (relabel G.val)} :=
      fun v => hO_fin v.val
    exact Finite.of_equiv _ hU_eqv.symm
  have hU_card : Nat.card (Unlabeled n) = countFormula n := by
    rw [Nat.card_congr hU_eqv, Nat.card_sigma, Fin.sum_univ_eq_sum_range
      (fun v => Nat.card {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)})]
    unfold countFormula
    refine Finset.sum_congr rfl fun v _ => hO_card v
  refine ⟨⟨hU_fin, hU_card⟩, fun v => ⟨⟨hL_fin v, hL_card v⟩, fun G =>
    ⟨vertex_bound_of_labeled G, weight_le_of_labeled G⟩⟩⟩
