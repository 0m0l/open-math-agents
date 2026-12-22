import OMAStatements.S_opg_3_decomposition_conjecture
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,mem_singleton → 𝒥,card_pos → 𝒦,card_image_of_injective → 𝒪,mem_insert → 𝒬,mem_image → 𝒯,card_singleton → 𝒱,card_bij → 𝒲,filter_eq_empty_iff → 𝒳,disjoint_left → 𝒵,mem_erase → 𝒶,card_insert_of_notMem → 𝒷,card_union_of_disjoint → 𝒻,card_eq_zero → 𝒽,mem_product → 𝒾,card_erase_of_mem → 𝒿,card_le_card → 𝓀,card_pair → 𝓁,mem_compl → 𝓂,mem_singleton_self → 𝓃,mem_union → 𝓆,mem_insert_of_mem → 𝓉,ssubset_iff_subset_ne → 𝓌,mem_sigma → 𝓐,eq_of_subset_of_card_le → 𝓑,card_lt_card → 𝓒,subset_univ → 𝓓,card_eq_one → 𝓔,sum_le_sum → 𝓗,sum_congr → 𝓘,card_univ → 𝓙,mem_insert_self → 𝓚,card_sigma → 𝓜,sum_add_distrib → 𝓨,card_le_one → 𝓫,card_eq_two → 𝓬,card_empty → 𝓯,sum_const → 𝓰,sum_boole → 𝓱,sum_union → 𝓿,sum_sub_distrib → 𝔀,sum_pair → 𝔁,sum_bij → 𝔂,sum_attach → 𝔃,subset_insert → 𝔄,mem_coe → 𝔅,mem_biUnion → 𝔇,eq_empty_iff_forall_notMem → 𝔈,card_le_two → 𝔉,card_le_card_of_injOn → 𝔊,card_image_of_injOn → 𝔍,card_biUnion → 𝔎,add_sum_erase → 𝔏
open Fintype renaming card → 𝒴,card_subtype → 𝓍,card_fin → 𝓮,equivFinOfCardEq → 𝓼,card_le_of_injective → 𝓽,card_coe → 𝓾
open Function renaming Injective → 𝓎
open List renaming mem_cons_of_mem → 𝒰,mem_cons → 𝒸,mem_flatMap → 𝒹,nodup_cons → 𝓈,mem_cons_self → 𝓋,toFinset_card_of_nodup → 𝓥,exists_mem_of_ne_nil → 𝓧,mem_toFinset → 𝓴,not_mem_nil → 𝓶,nil_append → 𝔐,mem_singleton → 𝔑,flatMap_nil → 𝔒,flatMap_cons → 𝔓,cons_append → 𝔔
open Nat renaming card_eq_fintype_card → 𝓊,card → 𝓏,findGreatest_is_greatest → 𝓣,strong_induction_on → 𝓩,findGreatest_spec → 𝓪,not_odd_iff_even → 𝓭,lt_succ_self → 𝓷,findGreatest → 𝓸,add_assoc → 𝓹
open Set renaming mem_singleton_iff → 𝒩,toFinite → 𝓅,ncard_eq_toFinset_card' → 𝓇,ncard_le_ncard → 𝓖,ncard_coe_finset → 𝓛,mem_singleton → 𝓠,ncard_image_of_injective → 𝓢,ncard_insert_of_notMem → 𝓦,ncard_union_eq → 𝓲,mem_insert_iff → 𝓳,disjoint_left → 𝓵


/-!
Original Lean 4 formalization of the 3-Decomposition Conjecture (Hoffmann-Ostenhof)
for finite connected cubic simple graphs, following Jicheng Ma (arXiv:2608.25385v3):
  - Section 1: Basic degree, matching, bridgelessness, and cycle-graph lemmas
  - Section 2: Schonberger's theorem via Mathlib's SimpleGraph.tutte
  - Section 3: Borse-Waphare removable cycle theorem (Theorem 2.2)
-/

namespace OMAProof3Decomp

open Finset BigOperators SimpleGraph

/-- Degree via `Set.ncard` matching the upstream statement. -/
private noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

private lemma deg_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : deg G v = G.degree v := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← 𝓛                   ,
    SimpleGraph.coe_neighborFinset]

private lemma deg_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : deg G v = (𝒢.filter           (fun w : V => G.Adj v w)).card := by
  rw [deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma deg_sdiff {V : Type*} [Fintype V] (G H : SimpleGraph V) (hHG : H ≤ G) (v : V) :
    deg (G \ H) v + deg H v = deg G v := by
  classical
  rw [deg_eq_card_filter, deg_eq_card_filter, deg_eq_card_filter]
  rw [← 𝒻                            ]
  · congr 1
    ext w
    simp only [𝓆               , 𝒜                , 𝒞              , true_and,
      SimpleGraph.sdiff_adj]
    constructor
    · rintro (⟨hg, _⟩ | hh)
      · exact hg
      · exact hHG hh
    · intro hg
      by_cases hh : H.Adj v w
      · exact Or.inr hh
      · exact Or.inl ⟨hg, hh⟩
  · rw [𝒵                   ]
    intro w hw1 hw2
    simp only [𝒜                , 𝒞              , true_and, SimpleGraph.sdiff_adj] at hw1 hw2
    exact hw1.2 hw2

private lemma deg_sup_of_disjoint {V : Type*} [Fintype V] (A B : SimpleGraph V)
    (hd : Disjoint A B) (v : V) :
    deg (A ⊔ B) v = deg A v + deg B v := by
  have hle : B ≤ A ⊔ B := le_sup_right
  have hsdiff : (A ⊔ B) \ B = A := by
    ext x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
    constructor
    · rintro ⟨hA | hB, hnotB⟩
      · exact hA
      · exact False.elim (hnotB hB)
    · intro hA
      refine ⟨Or.inl hA, fun hB => ?_⟩
      have hbot : (A ⊓ B).Adj x y := ⟨hA, hB⟩
      rw [hd.eq_bot] at hbot
      exact hbot
  have h := deg_sdiff (A ⊔ B) B hle v
  rw [hsdiff] at h
  omega

private lemma deg_mono {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) (v : V) :
    deg H v ≤ deg G v := by
  have hs := deg_sdiff G H h v
  omega

private lemma deg_le_one_iff {V : Type*} [Fintype V] (M : SimpleGraph V) :
    (∀ v : V, deg M v ≤ 1) ↔ (∀ u v w : V, M.Adj u v → M.Adj u w → v = w) := by
  classical
  constructor
  · intro h u v w huv huw
    have hcard := h u
    rw [deg_eq_card_filter] at hcard
    have hv : v ∈ 𝒢.filter           (fun x : V => M.Adj u x) := by simp [huv]
    have hw : w ∈ 𝒢.filter           (fun x : V => M.Adj u x) := by simp [huw]
    exact 𝓫.1                  hcard v hv w hw
  · intro h u
    rw [deg_eq_card_filter]
    refine 𝓫.2                  ?_
    intro v hv w hw
    simp only [𝒜                , 𝒞              , true_and] at hv hw
    exact h u v w hv hw

/-- Bridgeless: removing any single edge leaves its endpoints reachable. -/
private def IsBridgeless {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v

private lemma isBridgeless_iff_not_isBridge {V : Type*} (G : SimpleGraph V) :
    IsBridgeless G ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  constructor
  · intro h e he hbr
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      rw [SimpleGraph.isBridge_iff] at hbr
      exact hbr (h u v huv)
  · intro h u v huv
    have hnot := h s(u, v) huv
    rw [SimpleGraph.isBridge_iff] at hnot
    tauto

/-- Even cardinality of symmetric irreflexive relation on a subset `A`. -/
private lemma even_card_adj_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Even ((A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
  let S := (A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
  let G_A : SimpleGraph A := G.induce (A : Set V)
  have hsum : S.card = ∑ x : A, G_A.degree x := by
    have h1 : S.card = ∑ x ∈ A, (A.filter (fun y => G.Adj x y)).card := by
      rw [← 𝓜                ]
      refine 𝒲               (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [S, 𝒜                , 𝒾                 , 𝓐               ] at hp ⊢
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · intro p _ q _ h
        cases p; cases q
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        simp only [𝓐               , 𝒜                ] at hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simp only [S, 𝒜                , 𝒾                 ]
        exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
    rw [h1, ← 𝔃                 A (fun x => (A.filter (fun y => G.Adj x y)).card)]
    refine 𝓘                rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine 𝒲               (fun y hy => ⟨y, (𝒜.1                 hy).1⟩) ?_ ?_ ?_
    · intro y hy
      simp only [𝒜                , SimpleGraph.mem_neighborFinset, G_A, SimpleGraph.induce_adj] at hy ⊢
      exact hy.2
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, G_A, SimpleGraph.induce_adj] at hy
      exact ⟨y.1, 𝒜.2                 ⟨y.2, hy⟩, by ext; rfl⟩
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- Handshaking on a vertex subset `A`: sum of `G`-degrees in `A` equals internal pairs plus boundary edges. -/
private lemma sum_deg_eq_internal_add_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ x ∈ A, deg G x =
      ((A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)).card +
      ((A ×ˢ Aᶜ).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
  have h1 : ∀ x ∈ A, deg G x =
      (A.filter (fun y => G.Adj x y)).card + (Aᶜ.filter (fun y => G.Adj x y)).card := by
    intro x _
    rw [deg_eq_card_filter, ← 𝒻                            ]
    · congr 1
      ext y
      simp only [𝒜                , 𝒞              , true_and, 𝓆               ,
        𝓂               ]
      tauto
    · rw [𝒵                   ]
      intro y hy1 hy2
      simp only [𝒜                , 𝓂               ] at hy1 hy2
      exact hy2.1 hy1.1
  rw [𝓘                rfl h1, 𝓨                     ]
  have hprod : ∀ B : Finset V,
      ∑ x ∈ A, (B.filter (fun y => G.Adj x y)).card =
        ((A ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    intro B
    rw [← 𝓜                ]
    refine 𝒲               (fun s _ => (s.1, s.2)) ?_ ?_ ?_
    · intro s hs
      simp only [𝓐               , 𝒜                , 𝒾                 ] at hs ⊢
      exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
    · intro s₁ _ s₂ _ h
      cases s₁; cases s₂
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro p hp
      simp only [𝒜                , 𝒾                 ] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
  rw [hprod A, hprod Aᶜ]

/-- If a cut between `A` and `Aᶜ` has size 1, that single edge is a bridge. -/
private lemma not_cut_card_eq_one_of_isBridgeless {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbr : IsBridgeless G) (A : Finset V) :
    ((A ×ˢ Aᶜ).filter (fun p : V × V => G.Adj p.1 p.2)).card ≠ 1 := by
  intro hcard1
  rcases 𝓔.1                  hcard1 with ⟨⟨x₀, y₀⟩, hEq⟩
  have hmem : (x₀, y₀) ∈ (A ×ˢ Aᶜ).filter (fun p : V × V => G.Adj p.1 p.2) := by
    rw [hEq]; exact 𝓃                         _
  simp only [𝒜                , 𝒾                 , 𝓂               ] at hmem
  rcases hmem with ⟨⟨hx₀, hy₀⟩, hadj⟩
  have hreach := hbr x₀ y₀ hadj
  rcases hreach with ⟨w⟩
  -- A walk in `G.deleteEdges {s(x₀, y₀)}` from `x₀ ∈ A` to `y₀ ∉ A` must cross from `A` to `Aᶜ`.
  have hcross : ∀ {u v : V} (q : (G.deleteEdges {s(x₀, y₀)}).Walk u v),
      u ∈ A → v ∉ A → ∃ a ∈ A, ∃ b ∉ A, (G.deleteEdges {s(x₀, y₀)}).Adj a b := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact False.elim (hv hu)
    | @cons u z v huz q' ih =>
      intro hu hv
      by_cases hz : z ∈ A
      · exact ih hz hv
      · exact ⟨u, hu, z, hz, huz⟩
  rcases hcross w hx₀ hy₀ with ⟨a, ha, b, hb, hab⟩
  rw [SimpleGraph.deleteEdges_adj] at hab
  have hab_in : (a, b) ∈ (A ×ˢ Aᶜ).filter (fun p : V × V => G.Adj p.1 p.2) := by
    simp only [𝒜                , 𝒾                 , 𝓂               ]
    exact ⟨⟨ha, hb⟩, hab.1⟩
  rw [hEq, 𝒥                   , Prod.mk.injEq] at hab_in
  exact hab.2 (by rw [hab_in.1, hab_in.2]; simp)

/-- Theorem 2.1 (Schonberger): Every finite simple bridgeless cubic graph has a perfect matching
containing any prescribed edge. -/
private lemma schonberger {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (hbr : IsBridgeless K) (hcubic : ∀ v : V, deg K v = 3)
    {u₀ v₀ : V} (he : K.Adj u₀ v₀) :
    ∃ M : SimpleGraph V, M ≤ K ∧ (∀ v : V, deg M v = 1) ∧ M.Adj u₀ v₀ := by
  classical
  have huv_ne : u₀ ≠ v₀ := he.ne
  -- Total vertices is even by handshaking.
  have hevenV : Even (𝒴            V) := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := K)
    have h3 : ∑ v : V, K.degree v = 3 * 𝒴            V := by
      have : ∀ v : V, K.degree v = 3 := fun v => (deg_eq_degree K v).symm.trans (hcubic v)
      simp [this, mul_comm]
    rw [h3] at hsum
    have : Even (3 * 𝒴            V) := hsum ▸ even_two_mul _
    rcases this with ⟨r, hr⟩
    refine ⟨r - 𝒴            V, ?_⟩
    omega
  -- Delete `{u₀, v₀}` to obtain `K'` on `W`.
  let W := {w : V // w ≠ u₀ ∧ w ≠ v₀}
  let K' : SimpleGraph W := K.induce {w : V | w ≠ u₀ ∧ w ≠ v₀}
  have hcardW : 𝒴            W + 2 = 𝒴            V := by
    have hsub : (𝒢.filter           (fun w : V => w ≠ u₀ ∧ w ≠ v₀)).card +
        ({u₀, v₀} : Finset V).card = (𝒢           : Finset V).card := by
      rw [← 𝒻                            ]
      · congr 1
        ext w
        simp only [𝓆               , 𝒜                , 𝒞              , true_and,
          𝒬                , 𝒥                   ]
        tauto
      · rw [𝒵                   ]
        intro w hw1 hw2
        simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
          𝒥                   ] at hw1 hw2
        rcases hw2 with rfl | rfl
        · exact hw1.1 rfl
        · exact hw1.2 rfl
    rw [𝓁                huv_ne, 𝓙               ] at hsub
    simpa [W, 𝓍                   ] using hsub
  have hevenW : Even (𝒴            W) := by
    rcases hevenV with ⟨r, hr⟩
    refine ⟨r - 1, ?_⟩
    omega
  -- Prove `K'` has no Tutte violator.
  have hno_viol : ∀ U : Set W, ¬ K'.IsTutteViolator U := by
    intro U hviol
    unfold SimpleGraph.IsTutteViolator at hviol
    set H' := ((⊤ : K'.Subgraph).deleteVerts U).coe
    set c := H'.oddComponents.ncard
    -- Parity: `Odd c ↔ Odd U.ncard`.
    have hpar : Odd c ↔ Odd U.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents]
      have hV_H' : 𝓏        ((⊤ : K'.Subgraph).deleteVerts U).verts + U.ncard = 𝒴            W := by
        have hverts : ((⊤ : K'.Subgraph).deleteVerts U).verts = Uᶜ := by
          ext w; simp [SimpleGraph.Subgraph.deleteVerts]
        rw [hverts, Nat.card_coe_set_eq]
        have h1 : (𝒢.filter           (fun w : W => w ∉ U)).card +
            (𝒢.filter           (fun w : W => w ∈ U)).card = 𝒴            W := by
          rw [← 𝒻                            ]
          · rw [← 𝓙               ]; congr 1; ext w; simp; tauto
          · rw [𝒵                   ]; intro w h1 h2; simp at h1 h2; exact h1 h2
        have hc1 : Uᶜ.ncard = (𝒢.filter           (fun w : W => w ∉ U)).card := by
          rw [𝓇                          ]; congr 1; ext w; simp
        have hc2 : U.ncard = (𝒢.filter           (fun w : W => w ∈ U)).card := by
          rw [𝓇                          ]; congr 1; ext w; simp
        omega
      rcases hevenW with ⟨r, hr⟩
      constructor <;> intro hodd <;> rcases hodd with ⟨m, hm⟩
      · refine ⟨r - 1 - m, ?_⟩; omega
      · refine ⟨r - 1 - m, ?_⟩; omega
    have hc_ge : U.ncard + 2 ≤ c := by
      by_cases hU : Odd U.ncard
      · rcases hU with ⟨m, hm⟩
        rcases hpar.2 ⟨m, hm⟩ with ⟨m', hm'⟩
        omega
      · have hUe : Even U.ncard := 𝓭.1                    hU
        have hce : Even c := 𝓭.1                    (fun hc => hU (hpar.1 hc))
        rcases hUe with ⟨m, hm⟩
        rcases hce with ⟨m', hm'⟩
        omega
    -- Lift `S_U = {u₀, v₀} ∪ U` in `V`.
    let S_U : Finset V := ({u₀, v₀} : Finset V) ∪
      (𝒢.filter           (fun w : W => w ∈ U)).image Subtype.val
    -- Map each odd component `comp` to its lifted Finset in `V`.
    let liftComp (comp : H'.ConnectedComponent) : Finset V :=
      (𝒢.filter           (fun x : ((⊤ : K'.Subgraph).deleteVerts U).verts => x ∈ comp.supp)).image
        (fun x => x.1.1)
    let oddFin : Finset H'.ConnectedComponent :=
      𝒢.filter           (fun comp => comp ∈ H'.oddComponents)
    have hodd_card : oddFin.card = c := by
      change (𝒢.filter           (fun comp => comp ∈ H'.oddComponents)).card =
        H'.oddComponents.ncard
      rw [𝓇                          ]
      congr 1; ext comp; simp
    -- Every odd component `comp` has `liftComp comp` disjoint from `S_U`, odd size, and all boundary edges into `S_U`.
    have hcomp_disj_SU : ∀ comp : H'.ConnectedComponent, Disjoint (liftComp comp) S_U := by
      intro comp
      rw [𝒵                   ]
      intro v hv hvS
      simp only [liftComp, 𝒯               , 𝒜                , 𝒞              , true_and] at hv
      rcases hv with ⟨x, _, rfl⟩
      simp only [S_U, 𝓆               , 𝒬                , 𝒥                   ,
        𝒯               , 𝒜                , 𝒞              , true_and] at hvS
      rcases hvS with (h | h) | ⟨w, hwU, hw_eq⟩
      · exact x.1.2.1 h
      · exact x.1.2.2 h
      · have hxU : x.1 ∉ U := by
          have := x.2
          simp [SimpleGraph.Subgraph.deleteVerts] at this
          exact this
        exact hxU (Subtype.ext hw_eq ▸ hwU)
    have hcomp_pw : Pairwise (fun c₁ c₂ : H'.ConnectedComponent =>
        Disjoint (liftComp c₁) (liftComp c₂)) := by
      intro c₁ c₂ hne
      rw [𝒵                   ]
      intro v hv1 hv2
      simp only [liftComp, 𝒯               , 𝒜                , 𝒞              , true_and] at hv1 hv2
      rcases hv1 with ⟨x₁, hx₁, rfl⟩
      rcases hv2 with ⟨x₂, hx₂, heq⟩
      have hx_eq : x₁ = x₂ := Subtype.ext (Subtype.ext heq.symm)
      subst hx_eq
      exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx₁ hx₂)
    have hcomp_cut_ge3 : ∀ comp ∈ oddFin,
        3 ≤ (((liftComp comp) ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card := by
      intro comp hcomp
      set A := liftComp comp
      -- Every edge from `A` to `Aᶜ` actually lands in `S_U`.
      have hcut_eq : ((A ×ˢ Aᶜ).filter (fun p : V × V => K.Adj p.1 p.2)) =
          ((A ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)) := by
        ext ⟨a, b⟩
        simp only [𝒜                , 𝒾                 , 𝓂               ]
        constructor
        · rintro ⟨⟨ha, hbA⟩, hab⟩
          refine ⟨⟨ha, ?_⟩, hab⟩
          by_contra hbS
          -- Since `b ∉ S_U`, `b` lifts to a vertex of `H'` adjacent to `a`'s preimage, hence in `comp`!
          have hb_ne_u : b ≠ u₀ := fun h => hbS (by simp [S_U, h])
          have hb_ne_v : b ≠ v₀ := fun h => hbS (by simp [S_U, h])
          let bw : W := ⟨b, hb_ne_u, hb_ne_v⟩
          have hbw_notU : bw ∉ U := fun h => hbS (by
            simp only [S_U, 𝓆               , 𝒯               , 𝒜                ,
              𝒞              , true_and]
            exact Or.inr ⟨bw, h, rfl⟩)
          let bx : ((⊤ : K'.Subgraph).deleteVerts U).verts := ⟨bw, by
            simp [SimpleGraph.Subgraph.deleteVerts, hbw_notU]⟩
          simp only [A, liftComp, 𝒯               , 𝒜                , 𝒞              , true_and] at ha
          rcases ha with ⟨ax, hax, hax_eq⟩
          have hax_notU : ax.1 ∉ U := by
            have := ax.2; simp [SimpleGraph.Subgraph.deleteVerts] at this; exact this
          have hadj_K' : K'.Adj ax.1 bx.1 := by
            change K.Adj ax.1.1 bx.1.1
            rw [hax_eq]; exact hab
          have hadj_H' : H'.Adj ax bx :=
            SimpleGraph.Subgraph.deleteVerts_adj.2
              ⟨trivial, hax_notU, trivial, hbw_notU, SimpleGraph.Subgraph.top_adj.2 hadj_K'⟩
          have hbx_mem : bx ∈ comp.supp :=
            (comp.mem_supp_congr_adj hadj_H').1 hax
          apply hbA
          simp only [A, liftComp, 𝒯               , 𝒜                , 𝒞              , true_and]
          exact ⟨bx, hbx_mem, rfl⟩
        · rintro ⟨⟨ha, hbS⟩, hab⟩
          refine ⟨⟨ha, ?_⟩, hab⟩
          exact fun hbA => 𝒵.1                    (hcomp_disj_SU comp) hbA hbS
      rw [← hcut_eq]
      -- Show `A.card` is odd.
      have hA_odd : Odd A.card := by
        have hcomp_odd : Odd comp.supp.ncard := (𝒜.1                 hcomp).2
        have hcardA : A.card = comp.supp.ncard := by
          rw [𝓇                          ]
          have hinj : Set.InjOn (fun x : ((⊤ : K'.Subgraph).deleteVerts U).verts => x.1.1)
              (𝒢.filter           (fun x => x ∈ comp.supp) : Set _) := by
            intro x _ y _ hxy
            exact Subtype.ext (Subtype.ext hxy)
          rw [𝔍                          hinj]
          congr 1; ext x; simp
        rw [hcardA]
        exact hcomp_odd
      have hhand := sum_deg_eq_internal_add_cut K A
      have hsum3 : ∑ x ∈ A, deg K x = 3 * A.card := by
        simp [hcubic, mul_comm]
      rw [hsum3] at hhand
      have heven_int := even_card_adj_pairs K A
      have hcut_odd : Odd ((A ×ˢ Aᶜ).filter (fun p : V × V => K.Adj p.1 p.2)).card := by
        rcases hA_odd with ⟨m, hm⟩
        rcases heven_int with ⟨r, hr⟩
        refine ⟨3 * m + 1 - r, ?_⟩
        omega
      have hne1 := not_cut_card_eq_one_of_isBridgeless K hbr A
      rcases hcut_odd with ⟨t, ht⟩
      omega
    -- Lower bound: `3 * c ≤ |{(x, y) | x ∉ S_U, y ∈ S_U, K.Adj x y}|`.
    have hlow : 3 * c ≤
        ((S_Uᶜ ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card := by
      calc 3 * c
          = ∑ _comp ∈ oddFin, 3 := by simp [hodd_card, mul_comm]
        _ ≤ ∑ comp ∈ oddFin,
              (((liftComp comp) ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card :=
            𝓗                 hcomp_cut_ge3
        _ = (oddFin.biUnion (fun comp =>
              ((liftComp comp) ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2))).card := by
            rw [𝔎                  ]
            intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [𝒵                   ]
            intro p hp1 hp2
            simp only [𝒜                , 𝒾                 ] at hp1 hp2
            exact 𝒵.1                    (hcomp_pw hne) hp1.1.1 hp2.1.1
        _ ≤ ((S_Uᶜ ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card := by
            refine 𝓀                   ?_
            intro p hp
            simp only [𝔇                 , 𝒜                , 𝒾                 ,
              𝓂               ] at hp ⊢
            rcases hp with ⟨comp, _, ⟨hp1, hp2⟩, hadj⟩
            exact ⟨⟨𝒵.1                    (hcomp_disj_SU comp) hp1, hp2⟩, hadj⟩
    -- Upper bound: `|{(x, y) | x ∉ S_U, y ∈ S_U, K.Adj x y}| ≤ 3 * U.ncard + 4`.
    have hhigh : ((S_Uᶜ ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card ≤
        3 * U.ncard + 4 := by
      have hcount : ((S_Uᶜ ×ˢ S_U).filter (fun p : V × V => K.Adj p.1 p.2)).card =
          ∑ y ∈ S_U, (S_Uᶜ.filter (fun x => K.Adj x y)).card := by
        rw [← 𝓜                ]
        refine 𝒲               (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro p hp
          simp only [𝒜                , 𝒾                 , 𝓐               ] at hp ⊢
          exact ⟨hp.1.2, hp.1.1, hp.2⟩
        · intro p _ q _ h
          cases p; cases q
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.2 h.1
        · intro s hs
          simp only [𝓐               , 𝒜                ] at hs
          exact ⟨(s.2, s.1), by simp [hs], rfl⟩
      rw [hcount]
      have hdisj_SU : Disjoint ({u₀, v₀} : Finset V)
          ((𝒢.filter           (fun w : W => w ∈ U)).image Subtype.val) := by
        rw [𝒵                   ]
        intro y hy1 hy2
        simp only [𝒬                , 𝒥                   , 𝒯               ,
          𝒜                , 𝒞              , true_and] at hy1 hy2
        rcases hy2 with ⟨w, _, rfl⟩
        rcases hy1 with h | h
        · exact w.2.1 h
        · exact w.2.2 h
      rw [𝓿                hdisj_SU, 𝔁               huv_ne]
      have hle_u₀ : (S_Uᶜ.filter (fun x => K.Adj x u₀)).card ≤ 2 := by
        have hv₀_in : v₀ ∈ 𝒢.filter           (fun x : V => K.Adj u₀ x) := by simp [he]
        have hsub : S_Uᶜ.filter (fun x => K.Adj x u₀) ⊆
            (𝒢.filter           (fun x : V => K.Adj u₀ x)).erase v₀ := by
          intro x hx
          simp only [𝒜                , 𝓂               , 𝒶               ,
            𝒞              , true_and] at hx ⊢
          refine ⟨fun h => hx.1 (by simp [S_U, h]), hx.2.symm⟩
        have h1 := 𝓀                   hsub
        rw [𝒿                        hv₀_in, ← deg_eq_card_filter, hcubic u₀] at h1
        exact h1
      have hle_v₀ : (S_Uᶜ.filter (fun x => K.Adj x v₀)).card ≤ 2 := by
        have hu₀_in : u₀ ∈ 𝒢.filter           (fun x : V => K.Adj v₀ x) := by simp [he.symm]
        have hsub : S_Uᶜ.filter (fun x => K.Adj x v₀) ⊆
            (𝒢.filter           (fun x : V => K.Adj v₀ x)).erase u₀ := by
          intro x hx
          simp only [𝒜                , 𝓂               , 𝒶               ,
            𝒞              , true_and] at hx ⊢
          refine ⟨fun h => hx.1 (by simp [S_U, h]), hx.2.symm⟩
        have h1 := 𝓀                   hsub
        rw [𝒿                        hu₀_in, ← deg_eq_card_filter, hcubic v₀] at h1
        exact h1
      have hle_U : ∑ y ∈ (𝒢.filter           (fun w : W => w ∈ U)).image Subtype.val,
          (S_Uᶜ.filter (fun x => K.Adj x y)).card ≤ 3 * U.ncard := by
        have hterm : ∀ y ∈ (𝒢.filter           (fun w : W => w ∈ U)).image Subtype.val,
            (S_Uᶜ.filter (fun x => K.Adj x y)).card ≤ 3 := by
          intro y _
          have hsub : S_Uᶜ.filter (fun x => K.Adj x y) ⊆
              𝒢.filter           (fun x : V => K.Adj y x) := by
            intro x hx; simp only [𝒜                , 𝒞              , true_and] at hx ⊢
            exact hx.2.symm
          have h1 := 𝓀                   hsub
          rw [← deg_eq_card_filter, hcubic y] at h1
          exact h1
        have hsumU := 𝓗                 hterm
        rw [𝓰               , smul_eq_mul,
          𝒪                              _ Subtype.val_injective] at hsumU
        have hUcard : (𝒢.filter           (fun w : W => w ∈ U)).card = U.ncard := by
          rw [𝓇                          ]; congr 1; ext w; simp
        rw [hUcard] at hsumU
        omega
      omega
    omega
  -- By Tutte's theorem, `K'` has a perfect matching `M'`.
  rcases SimpleGraph.tutte.2 hno_viol with ⟨M', hM'⟩
  -- Build `M` on `V` from `M'` plus the edge `s(u₀, v₀)`.
  let M : SimpleGraph V :=
    { Adj := fun a b =>
        (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) ∨
        ∃ (ha : a ≠ u₀ ∧ a ≠ v₀) (hb : b ≠ u₀ ∧ b ≠ v₀), M'.Adj ⟨a, ha⟩ ⟨b, hb⟩
      symm := ⟨fun a b h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hM⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨hb, ha, hM.symm⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨ha, _, hM⟩
        · exact huv_ne h
        · exact huv_ne h.symm
        · exact M'.loopless.irrefl ⟨a, ha⟩ hM⟩ }
  refine ⟨M, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
  · intro a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hM⟩
    · exact he
    · exact he.symm
    · exact hM.adj_sub
  · intro a
    rw [deg_eq_card_filter]
    by_cases ha_u : a = u₀
    · rw [ha_u]
      have hfilt : 𝒢.filter           (fun b : V => M.Adj u₀ b) = {v₀} := by
        ext b
        simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨ha, _, _⟩)
          · rfl
          · exact False.elim (huv_ne h)
          · exact False.elim (ha.1 rfl)
        · rintro rfl; exact Or.inl rfl
      rw [hfilt, 𝒱                    ]
    · by_cases ha_v : a = v₀
      · rw [ha_v]
        have hfilt : 𝒢.filter           (fun b : V => M.Adj v₀ b) = {u₀} := by
          ext b
          simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨ha, _, _⟩)
            · exact False.elim (huv_ne h.symm)
            · rfl
            · exact False.elim (ha.2 rfl)
          · rintro rfl; exact Or.inr (Or.inl rfl)
        rw [hfilt, 𝒱                    ]
      · have ha : a ≠ u₀ ∧ a ≠ v₀ := ⟨ha_u, ha_v⟩
        rcases hM'.1 (hM'.2 ⟨a, ha⟩) with ⟨b, hb_adj, hb_uniq⟩
        have hfilt : 𝒢.filter           (fun x : V => M.Adj a x) = {b.1} := by
          ext x
          simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨ha', hx', hM⟩)
            · exact False.elim (ha_u h)
            · exact False.elim (ha_v h)
            · exact congrArg Subtype.val (hb_uniq ⟨x, hx'⟩ hM)
          · rintro rfl
            exact Or.inr (Or.inr ⟨ha, b.2, hb_adj⟩)
        rw [hfilt, 𝒱                    ]

private lemma sum_deg_eq_two_mul_ncard_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, deg G v = 2 * G.edgeSet.ncard := by
  classical
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
  have h2 : ∀ v : V, deg G v = G.degree v := fun v => deg_eq_degree G v
  simp_rw [h2, h1]
  rw [← 𝓛                   , SimpleGraph.coe_edgeFinset]

private lemma sum_deg_comp_eq_two_mul_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (comp : G.ConnectedComponent) (D : Finset V)
    (hD : ∀ x : V, x ∈ D ↔ x ∈ comp.supp) :
    ∑ v ∈ D, deg G v = 2 * comp.toSimpleGraph.edgeSet.ncard := by
  classical
  have hsum := sum_deg_eq_two_mul_ncard_edgeSet comp.toSimpleGraph
  rw [← hsum]
  refine 𝔂              (fun v hv => (⟨v, (hD v).1 hv⟩ : ↥comp)) ?_ ?_ ?_ ?_
  · intro _ _; exact 𝒞               _
  · intro a _ b _ h; exact congrArg Subtype.val h
  · intro v _; exact ⟨v.1, (hD v.1).2 v.2, by ext; rfl⟩
  · intro v hv
    rw [deg_eq_card_filter, deg_eq_card_filter]
    refine 𝒲               (fun w hw => (⟨w, (comp.mem_supp_congr_adj (𝒜.1                 hw).2).1
        ((hD v).1 hv)⟩ : ↥comp)) ?_ ?_ ?_
    · intro w hw
      simp only [𝒜                , 𝒞              , true_and,
        SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro w hw
      simp only [𝒜                , 𝒞              , true_and,
        SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj] at hw
      exact ⟨w.1, 𝒜.2                 ⟨𝒞               _, hw⟩, by ext; rfl⟩

private lemma isTree_ncard_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsTree) :
    G.edgeSet.ncard + 1 = 𝓏        V := by
  classical
  have h1 := h.card_edgeFinset
  rw [← 𝓛                   , SimpleGraph.coe_edgeFinset, ← 𝓊                       ] at h1
  exact h1

/-- Connected graph on `m` vertices has at least `m - 1` edges, with equality iff it is a tree. -/
private lemma card_edgeFinset_ge_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    𝓏        V ≤ G.edgeSet.ncard + 1 ∧
      (G.edgeSet.ncard + 1 = 𝓏        V ↔ G.IsTree) := by
  classical
  rcases hconn.exists_isTree_le with ⟨T, hTG, hTree⟩
  have hTcard : T.edgeSet.ncard + 1 = 𝓏        V := isTree_ncard_edgeSet hTree
  have hsub : T.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hTG
  have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard := 𝓖                  hsub (𝓅            _)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hEqSet : T.edgeSet = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (𝓅            _)
    have hEqG : T = G := by
      ext u v
      have hmem : s(u, v) ∈ T.edgeSet ↔ s(u, v) ∈ G.edgeSet := by rw [hEqSet]
      simpa [SimpleGraph.mem_edgeSet] using hmem
    exact hEqG ▸ hTree
  · intro hGtree
    exact isTree_ncard_edgeSet hGtree

private lemma comp_ncard_ge_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (comp : G.ConnectedComponent) (D : Finset V)
    (hD : ∀ x : V, x ∈ D ↔ x ∈ comp.supp) :
    D.card ≤ comp.toSimpleGraph.edgeSet.ncard + 1 ∧
      (comp.toSimpleGraph.edgeSet.ncard + 1 = D.card ↔ comp.toSimpleGraph.IsTree) := by
  classical
  have h := card_edgeFinset_ge_card_sub_one comp.toSimpleGraph comp.connected_toSimpleGraph
  have hcard : 𝓏        ↥comp = D.card := by
    rw [𝓊                       ]
    refine 𝒲               (fun (v : ↥comp) _ => v.1) ?_ ?_ ?_
    · intro v _; exact (hD v.1).2 v.2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, (hD x).1 hx⟩, 𝒞               _, rfl⟩
  rwa [hcard] at h

/-- Helper: every walk in `G` whose edges are disjoint from `S` lifts to a walk in `G.deleteEdges S`. -/
private lemma walk_lift_deleteEdges {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (p : G.Walk u v) (hdisj : ∀ e ∈ p.edges, e ∉ S) :
    ∃ q : (G.deleteEdges S).Walk u v, q.edges = p.edges ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a b c hab p' ih =>
    have h1 : s(a, b) ∉ S := hdisj _ (by simp)
    have h2 : ∀ e ∈ p'.edges, e ∉ S := fun e he => hdisj e (by simp [he])
    rcases ih h2 with ⟨q', hq'e, hq's⟩
    have hab' : (G.deleteEdges S).Adj a b := (SimpleGraph.deleteEdges_adj).2 ⟨hab, h1⟩
    exact ⟨.cons hab' q', by simp [hq'e], by simp [hq's]⟩

/-- Theorem 2.2 (Borse-Waphare): If `Q` is a connected subgraph on `S_Q`, every vertex outside
`S_Q` has degree ≥ 3 in `G`, and `G \ Q` has a cycle, then `G \ Q` has a cycle whose edge
deletion leaves `G` connected. -/
private lemma borse_waphare {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (Q : SimpleGraph V) (hQG : Q ≤ G) (S_Q : Finset V) (hQne : S_Q.Nonempty)
    (hQconn : ∀ u ∈ S_Q, ∀ v ∈ S_Q, Q.Reachable u v)
    (hQsupp : ∀ u v, Q.Adj u v → u ∈ S_Q ∧ v ∈ S_Q)
    (hdeg : ∀ v ∉ S_Q, 3 ≤ deg G v)
    (hcyc : ¬ (G \ Q).IsAcyclic) :
    ∃ (v : V) (p : (G \ Q).Walk v v), p.IsCycle ∧ (G \ p.toSubgraph.spanningCoe).Connected := by
  classical
  let Good (H : SimpleGraph V) (S_H : Finset V) : Prop :=
    Q ≤ H ∧ H ≤ G ∧ S_Q ⊆ S_H ∧
    (∀ u v, H.Adj u v → u ∈ S_H ∧ v ∈ S_H) ∧
    (∀ u ∈ S_H, ∀ v ∈ S_H, H.Reachable u v) ∧
    ¬ (G \ H).IsAcyclic
  let P (k : ℕ) : Prop := ∃ (H : SimpleGraph V) (S_H : Finset V), Good H S_H ∧ H.edgeSet.ncard = k
  have hQgood : Good Q S_Q := ⟨le_rfl, hQG, Finset.Subset.refl _, hQsupp, hQconn, hcyc⟩
  have hQle : Q.edgeSet.ncard ≤ G.edgeSet.ncard :=
    𝓖                  (SimpleGraph.edgeSet_mono hQG) (𝓅            _)
  let m := 𝓸                P G.edgeSet.ncard
  have hmP : P m := 𝓪                     (P := P) (m := Q.edgeSet.ncard) hQle ⟨Q, S_Q, hQgood, rfl⟩
  have hm_max : ∀ k, m < k → k ≤ G.edgeSet.ncard → ¬ P k := fun k h1 h2 =>
    𝓣                            h1 h2
  rcases hmP with ⟨H, S_H, ⟨hQH, hHG, hSQH, hHsupp, hHconn, hFcyc⟩, hHcard⟩
  set F := G \ H
  have hF_le_G : F ≤ G := sdiff_le
  have hF_le_GQ : F ≤ G \ Q := by
    intro a b hab
    exact ⟨hab.1, fun hq => hab.2 (hQH hq)⟩
  -- Every vertex in `V` is `F`-reachable to some vertex in `S_H`.
  have hF_to_SH : ∀ u : V, ∃ s ∈ S_H, F.Reachable u s := by
    intro u
    rcases hQne with ⟨w₀, hw₀⟩
    have hw₀H : w₀ ∈ S_H := hSQH hw₀
    rcases hconn u w₀ with ⟨w⟩
    have haux : ∀ {a b : V} (q : G.Walk a b), b ∈ S_H → ∃ s ∈ S_H, F.Reachable a s := by
      intro a b q
      induction q with
      | nil => intro hb; exact ⟨_, hb, SimpleGraph.Reachable.refl _⟩
      | @cons a z b haz q' ih =>
        intro hb
        by_cases ha : a ∈ S_H
        · exact ⟨a, ha, SimpleGraph.Reachable.refl _⟩
        · rcases ih hb with ⟨s, hs, hreach⟩
          have hazF : F.Adj a z := ⟨haz, fun hH => ha (hHsupp a z hH).1⟩
          exact ⟨s, hs, hazF.reachable.trans hreach⟩
    exact haux w hw₀H
  -- Pick a cycle `c₀` in `F`.
  have hFcyc_ex : ∃ (v₀ : V) (c₀ : F.Walk v₀ v₀), c₀.IsCycle := by
    by_contra hno
    apply hFcyc
    intro v c hc
    exact hno ⟨v, c, hc⟩
  rcases hFcyc_ex with ⟨v₀, c₀, hc₀⟩
  -- Find an edge `F.Adj a b` with `a ∈ S_H` in the `F`-component of `v₀`.
  have hedge_ex : ∃ a b : V, a ∈ S_H ∧ F.Adj a b ∧ F.Reachable v₀ a := by
    by_cases hv₀ : v₀ ∈ S_H
    · cases hc₀_eq : c₀ with
      | nil => exact False.elim (hc₀.ne_nil hc₀_eq)
      | @cons _ w _ hv₀w _ =>
        exact ⟨v₀, w, hv₀, hv₀w, SimpleGraph.Reachable.refl _⟩
    · rcases hF_to_SH v₀ with ⟨s, hs, ⟨w⟩⟩
      have hfirst : ∀ {x y : V} (q : F.Walk x y), x ∉ S_H → y ∈ S_H →
          ∃ a b : V, a ∈ S_H ∧ F.Adj a b ∧ F.Reachable x a := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact False.elim (hx hy)
        | @cons x z y hxz q' ih =>
          intro hx hy
          by_cases hz : z ∈ S_H
          · exact ⟨z, x, hz, hxz.symm, hxz.reachable⟩
          · rcases ih hz hy with ⟨a, b, ha, hab, hr⟩
            exact ⟨a, b, ha, hab, hxz.reachable.trans hr⟩
      exact hfirst w hv₀ hs
  rcases hedge_ex with ⟨a, b, haSH, habF, hreach_v₀a⟩
  -- Adding `s(a, b)` to `H` strictly increases `|E(H)|`, so `F' = F.deleteEdges {s(a, b)}` must be acyclic!
  let H' : SimpleGraph V := H ⊔ SimpleGraph.edge a b
  let S_H' : Finset V := insert b S_H
  have hab_ne : a ≠ b := habF.ne
  have hnotHab : ¬ H.Adj a b := habF.2
  have hF'_eq : G \ H' = F.deleteEdges {s(a, b)} := by
    ext x y
    simp only [H', F, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.deleteEdges_adj, 𝒩                    , Sym2.eq_iff]
    constructor
    · rintro ⟨hG, hnot⟩
      refine ⟨⟨hG, fun hH => hnot (Or.inl hH)⟩, fun h => hnot (Or.inr ⟨h, hG.ne⟩)⟩
    · rintro ⟨⟨hG, hnotH⟩, hnotE⟩
      refine ⟨hG, fun h => ?_⟩
      rcases h with hH | ⟨hE, _⟩
      · exact hnotH hH
      · exact hnotE hE
  have hF'_acyc : (F.deleteEdges {s(a, b)}).IsAcyclic := by
    by_contra hnot_acyc
    have hH'good : Good H' S_H' := by
      refine ⟨le_trans hQH le_sup_left, sup_le hHG ?_, Finset.Subset.trans hSQH (𝔄                    b S_H), ?_, ?_, ?_⟩
      · intro x y hxy
        simp only [SimpleGraph.edge_adj] at hxy
        rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact habF.1
        · exact habF.1.symm
      · intro x y hxy
        rcases hxy with hH | hE
        · exact ⟨𝓉                        (hHsupp x y hH).1, 𝓉                        (hHsupp x y hH).2⟩
        · simp only [SimpleGraph.edge_adj] at hE
          rcases hE.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · exact ⟨𝓉                        haSH, 𝓚                      b S_H⟩
          · exact ⟨𝓚                      b S_H, 𝓉                        haSH⟩
      · intro u hu v hv
        have hto_a : ∀ z ∈ S_H', H'.Reachable z a := by
          intro z hz
          rcases 𝒬.1                 hz with rfl | hzH
          · exact (SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.edge_adj, hab_ne.symm])))
          · exact (hHconn z hzH a haSH).map (SimpleGraph.Hom.ofLE le_sup_left)
        exact (hto_a u hu).trans (hto_a v hv).symm
      · rw [hF'_eq]; exact hnot_acyc
    have hH'card : H'.edgeSet.ncard = m + 1 := by
      rw [← hHcard]
      have hset : H'.edgeSet = insert s(a, b) H.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [H', SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
            𝓳                 , Sym2.eq_iff]
          constructor
          · rintro (hH | ⟨hE, _⟩)
            · exact Or.inr hH
            · exact Or.inl hE
          · rintro (hE | hH)
            · exact Or.inr ⟨hE, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab_ne; exact hab_ne.symm⟩
            · exact Or.inl hH
      rw [hset, 𝓦                          _ (𝓅            _)]
      exact hnotHab
    have hH'le : m + 1 ≤ G.edgeSet.ncard := by
      rw [← hH'card]
      exact 𝓖                  (SimpleGraph.edgeSet_mono hH'good.2.1) (𝓅            _)
    exact hm_max (m + 1) (𝓷                m) hH'le ⟨H', S_H', hH'good, hH'card⟩
  -- Since `c₀` is a cycle in `F` and `F.deleteEdges {s(a, b)}` is acyclic, `s(a, b) ∈ c₀.edges`, so `F'` reaches `b → a`.
  have hab_in_c₀ : s(a, b) ∈ c₀.edges := by
    by_contra hnot
    rcases walk_lift_deleteEdges c₀ (fun e he hmem => by
      rw [𝒩                    ] at hmem
      rw [hmem] at he
      exact hnot he) with ⟨q, hqe, hqs⟩
    have hq_cyc : q.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, hqe]; exact hc₀.edges_nodup
      · intro hqnil
        have hnil_e : q.edges = [] := by rw [hqnil]; rfl
        rw [hqe] at hnil_e
        cases c₀ with
        | nil => exact hc₀.ne_nil rfl
        | cons _ _ => simp at hnil_e
      · rw [hqs]; exact hc₀.support_nodup
    exact hF'_acyc q hq_cyc
  have hnotbr : ¬ F.IsBridge s(a, b) := fun hbr =>
    (SimpleGraph.isBridge_iff_forall_cycle_notMem (G := F) habF).1 hbr c₀ hc₀ hab_in_c₀
  have hF'_reach : (F.deleteEdges {s(a, b)}).Reachable b a := by
    rw [SimpleGraph.isBridge_iff] at hnotbr
    push Not at hnotbr
    exact hnotbr.symm
  -- Build explicit cycle `p` in `F` using `s(a, b)` + simple path `q : F'.Walk b a`.
  rcases hF'_reach.exists_isPath with ⟨q, hq_path⟩
  let qF : F.Walk b a := q.mapLe (SimpleGraph.deleteEdges_le {s(a, b)})
  have hqF_path : qF.IsPath := hq_path.mapLe (SimpleGraph.deleteEdges_le {s(a, b)})
  have hnot_in_qF : s(a, b) ∉ qF.edges := by
    intro hmem
    have hmem_q : s(a, b) ∈ q.edges := by simpa [qF] using hmem
    have h_edge : (F.deleteEdges {s(a, b)}).Adj a b := q.edges_subset_edgeSet hmem_q
    rw [SimpleGraph.deleteEdges_adj] at h_edge
    exact h_edge.2 (𝓠                 _)
  let p : F.Walk a a := SimpleGraph.Walk.cons habF qF
  have hp_cyc : p.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqF_path, hnot_in_qF⟩
  let pGQ : (G \ Q).Walk a a := p.mapLe hF_le_GQ
  have hpGQ_cyc : pGQ.IsCycle := hp_cyc.mapLe hF_le_GQ
  have hC_eq : pGQ.toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
    ext x y
    simp [pGQ, SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.adj_toSubgraph_mapLe]
  set C := p.toSubgraph.spanningCoe
  have hC_le_F : C ≤ F := p.toSubgraph.spanningCoe_le
  have hH_le_GC : H ≤ G \ C := by
    intro x y hH
    exact ⟨hHG hH, fun hC => (hC_le_F hC).2 hH⟩
  -- Prove `(G \ C).Connected` via `F_rem = F \ C`.
  set F_rem := F \ C
  have hFrem_le_GC : F_rem ≤ G \ C := fun _ _ h => ⟨h.1.1, h.2⟩
  have hFrem_le_F' : F_rem ≤ F.deleteEdges {s(a, b)} := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy.1, fun hmem => ?_⟩
    simp only [𝒩                    , Sym2.eq_iff] at hmem
    apply hxy.2
    have hpab : s(a, b) ∈ p.edges := by simp [p]
    have hCab : C.Adj a b := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 hpab
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hCab
    · exact hCab.symm
  have hFrem_acyc : F_rem.IsAcyclic := hF'_acyc.anti hFrem_le_F'
  -- Key claim: every component of `F_rem` meets `S_H`.
  have hFrem_to_SH : ∀ u : V, ∃ s ∈ S_H, F_rem.Reachable u s := by
    intro u
    by_contra hno
    push Not at hno
    let comp := F_rem.connectedComponentMk u
    let D : Finset V := 𝒢.filter           (fun v : V => v ∈ comp.supp)
    have huD : u ∈ D := by simp [D, comp]
    have hD_disj_SH : ∀ v ∈ D, v ∉ S_H := by
      intro v hv hvS
      have hv_reach : F_rem.Reachable u v := by
        simp only [D, 𝒜                , 𝒞              , true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff, comp] at hv
        exact SimpleGraph.ConnectedComponent.exact hv.symm
      exact hno v hvS hv_reach
    -- `D` meets `p.support`.
    have hD_meets_p : ∃ x ∈ D, x ∈ p.support := by
      rcases hF_to_SH u with ⟨s, hs, ⟨w⟩⟩
      have hhit : ∀ {y z : V} (r : F.Walk y z), y ∈ D → z ∉ D →
          ∃ x ∈ D, x ∈ p.support := by
        intro y z r
        induction r with
        | nil => intro hy hz; exact False.elim (hz hy)
        | @cons y w' z hyw r' ih =>
          intro hy hz
          by_cases hw' : w' ∈ D
          · exact ih hw' hz
          · have hC_adj : C.Adj y w' := by
              by_contra hnotC
              have hFrem_adj : F_rem.Adj y w' := ⟨hyw, hnotC⟩
              apply hw'
              simp only [D, 𝒜                , 𝒞              , true_and] at hy ⊢
              exact (comp.mem_supp_congr_adj hFrem_adj).1 hy
            have hy_p : y ∈ p.support := p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert hC_adj)
            exact ⟨y, hy, hy_p⟩
      exact hhit w huD (fun hsD => hD_disj_SH s hsD hs)
    rcases hD_meets_p with ⟨x₀, hx₀D, hx₀p⟩
    -- `D` contains AT MOST ONE vertex of `p.support`!
    have hD_uniq_p : ∀ x ∈ D, x ∈ p.support → x = x₀ := by
      intro x hxD hxp
      by_contra hne
      have hx_reach : F_rem.Reachable x x₀ := by
        simp only [D, 𝒜                , 𝒞              , true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff, comp] at hxD hx₀D
        exact SimpleGraph.ConnectedComponent.exact (hxD.trans hx₀D.symm)
      rcases hx_reach.exists_isPath with ⟨r, hr_path⟩
      let r' : (F.deleteEdges {s(a, b)}).Walk x x₀ := r.mapLe hFrem_le_F'
      have hr'_path : r'.IsPath := hr_path.mapLe hFrem_le_F'
      -- Also `x, x₀ ∈ p.support = q.support`, so `q` gives a path `s'` in `F'` using ONLY edges of `q`!
      have hx_q : x ∈ q.support := by
        have hp_s : p.support = a :: q.support := by simp [p, qF]
        rw [hp_s, 𝒸            ] at hxp
        rcases hxp with rfl | hq
        · exact SimpleGraph.Walk.end_mem_support q
        · exact hq
      have hx₀_q : x₀ ∈ q.support := by
        have hp_s : p.support = a :: q.support := by simp [p, qF]
        rw [hp_s, 𝒸            ] at hx₀p
        rcases hx₀p with rfl | hq
        · exact SimpleGraph.Walk.end_mem_support q
        · exact hq
      have hs'_ex : ∃ s' : (F.deleteEdges {s(a, b)}).Walk x x₀,
          s'.IsPath ∧ ∀ e ∈ s'.edges, e ∈ q.edges := by
        have hreach_sub : q.toSubgraph.coe.Reachable ⟨x, q.mem_verts_toSubgraph.2 hx_q⟩
            ⟨x₀, q.mem_verts_toSubgraph.2 hx₀_q⟩ := by
          have h1 : q.toSubgraph.coe.Reachable ⟨b, q.start_mem_verts_toSubgraph⟩
              ⟨x, q.mem_verts_toSubgraph.2 hx_q⟩ := by
            let ht := q.takeUntil x hx_q
            have hlift : ∀ {u₁ v₁ : V} (w₁ : (F.deleteEdges {s(a, b)}).Walk u₁ v₁),
                (∀ e ∈ w₁.edges, e ∈ q.edges) →
                ∀ (hu₁ : u₁ ∈ q.toSubgraph.verts) (hv₁ : v₁ ∈ q.toSubgraph.verts),
                  q.toSubgraph.coe.Reachable ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ := by
              intro u₁ v₁ w₁
              induction w₁ with
              | nil => intro _ hu₁ hv₁; exact SimpleGraph.Reachable.refl _
              | @cons u₁ z v₁ huz w₁' ih =>
                intro hw₁ hu₁ hv₁
                have he : s(u₁, z) ∈ q.edges := hw₁ _ (by simp)
                have hadj : q.toSubgraph.Adj u₁ z := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 he
                have hz : z ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert hadj.symm
                exact (SimpleGraph.Adj.reachable hadj).trans (ih (fun e he' => hw₁ e (by simp [he'])) hz hv₁)
            exact hlift ht (fun e he => (SimpleGraph.Walk.edges_takeUntil_subset_edges q hx_q) he)
              q.start_mem_verts_toSubgraph (q.mem_verts_toSubgraph.2 hx_q)
          have h2 : q.toSubgraph.coe.Reachable ⟨b, q.start_mem_verts_toSubgraph⟩
              ⟨x₀, q.mem_verts_toSubgraph.2 hx₀_q⟩ := by
            let ht := q.takeUntil x₀ hx₀_q
            have hlift : ∀ {u₁ v₁ : V} (w₁ : (F.deleteEdges {s(a, b)}).Walk u₁ v₁),
                (∀ e ∈ w₁.edges, e ∈ q.edges) →
                ∀ (hu₁ : u₁ ∈ q.toSubgraph.verts) (hv₁ : v₁ ∈ q.toSubgraph.verts),
                  q.toSubgraph.coe.Reachable ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ := by
              intro u₁ v₁ w₁
              induction w₁ with
              | nil => intro _ hu₁ hv₁; exact SimpleGraph.Reachable.refl _
              | @cons u₁ z v₁ huz w₁' ih =>
                intro hw₁ hu₁ hv₁
                have he : s(u₁, z) ∈ q.edges := hw₁ _ (by simp)
                have hadj : q.toSubgraph.Adj u₁ z := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 he
                have hz : z ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert hadj.symm
                exact (SimpleGraph.Adj.reachable hadj).trans (ih (fun e he' => hw₁ e (by simp [he'])) hz hv₁)
            exact hlift ht (fun e he => (SimpleGraph.Walk.edges_takeUntil_subset_edges q hx₀_q) he)
              q.start_mem_verts_toSubgraph (q.mem_verts_toSubgraph.2 hx₀_q)
          exact h1.symm.trans h2
        rcases hreach_sub.exists_isPath with ⟨sc, hsc⟩
        let fHom : q.toSubgraph.coe →g F.deleteEdges {s(a, b)} := q.toSubgraph.hom
        refine ⟨sc.map fHom, hsc.map Subtype.val_injective, ?_⟩
        have hmap_e : ∀ {u₁ v₁ : q.toSubgraph.verts} (w : q.toSubgraph.coe.Walk u₁ v₁),
            ∀ e ∈ (w.map fHom).edges, e ∈ q.edges := by
          intro u₁ v₁ w
          induction w with
          | nil => intro e he; simp at he
          | @cons u₁ z v₁ huz w' ih =>
            intro e he
            simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, 𝒸            ] at he
            rcases he with rfl | he'
            · exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 huz
            · exact ih e he'
        exact hmap_e sc
      rcases hs'_ex with ⟨s', hs'_path, hs'_edges⟩
      have heq_paths : r' = s' :=
        congrArg Subtype.val (hF'_acyc.path_unique ⟨r', hr'_path⟩ ⟨s', hs'_path⟩)
      have hs'_nonempty : s'.edges ≠ [] := by
        intro hnil
        cases s' with
        | nil => exact hne rfl
        | cons _ _ => simp at hnil
      rcases 𝓧                         s'.edges hs'_nonempty with ⟨e, he_s'⟩
      have he_r' : e ∈ r'.edges := heq_paths ▸ he_s'
      have he_r : e ∈ r.edges := by simpa [r'] using he_r'
      have he_Frem : e ∈ F_rem.edgeSet := r.edges_subset_edgeSet he_r
      have he_q : e ∈ q.edges := hs'_edges e he_s'
      have he_p : e ∈ p.edges := by simp [p, qF, he_q]
      induction e using Sym2.ind with
      | _ u₁ v₁ =>
        have hFrem_adj : F_rem.Adj u₁ v₁ := he_Frem
        have hC_adj : C.Adj u₁ v₁ := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 he_p
        exact hFrem_adj.2 hC_adj
    -- Now count degrees inside the finite tree `comp.toSimpleGraph` (`F_rem` induced on `D`).
    have htree_comp : comp.toSimpleGraph.IsTree := hFrem_acyc.isTree_connectedComponent comp
    have hD_mem : ∀ x : V, x ∈ D ↔ x ∈ comp.supp := fun x => by simp [D]
    have htree_ncard : comp.toSimpleGraph.edgeSet.ncard + 1 = D.card :=
      (comp_ncard_ge_sub_one F_rem comp D hD_mem).2.2 htree_comp
    have hsum_ncard : ∑ v ∈ D, deg F_rem v = 2 * comp.toSimpleGraph.edgeSet.ncard :=
      sum_deg_comp_eq_two_mul_ncard F_rem comp D hD_mem
    have hdeg_val : ∀ v ∈ D, (if v = x₀ then 1 else 3) ≤ deg F_rem v := by
      intro v hvD
      have hv_notSH : v ∉ S_H := hD_disj_SH v hvD
      have hdegH0 : deg H v = 0 := by
        rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
        intro w _ hHw
        exact hv_notSH (hHsupp v w hHw).1
      have hdegF : deg F v = deg G v := by
        have hs : deg F v + deg H v = deg G v := deg_sdiff G H hHG v
        omega
      have hdegG3 : 3 ≤ deg G v := hdeg v (fun h => hv_notSH (hSQH h))
      have hdegFrem : deg F_rem v + deg C v = deg F v := deg_sdiff F C hC_le_F v
      split_ifs with hvx
      · have hdegC2 : deg C v = 2 := by
          unfold deg
          exact hp_cyc.ncard_neighborSet_toSubgraph_eq_two (hvx ▸ hx₀p)
        omega
      · have hvp : v ∉ p.support := fun h => hvx (hD_uniq_p v hvD h)
        have hdegC0 : deg C v = 0 := by
          rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
          intro w _ hCw
          exact hvp (p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert hCw))
        omega
    have hsum_lb : 1 + 3 * (D.card - 1) ≤ ∑ v ∈ D, deg F_rem v := by
      have h1 : ∑ v ∈ D, (if v = x₀ then 1 else 3) ≤ ∑ v ∈ D, deg F_rem v :=
        𝓗                 hdeg_val
      have h2 : ∑ v ∈ D, (if v = x₀ then 1 else 3) = 1 + 3 * (D.card - 1) := by
        rw [← 𝔏                    _ _ hx₀D]
        have hfst : (if x₀ = x₀ then 1 else 3) = 1 := if_pos rfl
        have hrest : ∑ v ∈ D.erase x₀, (if v = x₀ then 1 else 3) = 3 * (D.card - 1) := by
          have hconst : ∀ v ∈ D.erase x₀, (if v = x₀ then 1 else 3) = 3 := by
            intro v hv
            have hne : v ≠ x₀ := (𝒶.1                hv).1
            simp [hne]
          rw [𝓘                rfl hconst, 𝓰               , smul_eq_mul,
            𝒿                        hx₀D, mul_comm]
        omega
      omega
    have hD_pos : 1 ≤ D.card := 𝒦.2               ⟨x₀, hx₀D⟩
    omega
  -- Conclude `(G \ C).Connected`!
  refine ⟨a, pGQ, hpGQ_cyc, ?_⟩
  rw [hC_eq]
  rcases hQne with ⟨w₀, hw₀⟩
  haveI : Nonempty V := ⟨w₀⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hto : ∀ z : V, (G \ C).Reachable z w₀ := by
    intro z
    rcases hFrem_to_SH z with ⟨s, hs, hzs⟩
    have h1 : (G \ C).Reachable z s := hzs.map (SimpleGraph.Hom.ofLE hFrem_le_GC)
    have h2 : (G \ C).Reachable s w₀ := (hHconn s hs w₀ (hSQH hw₀)).map (SimpleGraph.Hom.ofLE hH_le_GC)
    exact h1.trans h2
  exact (hto u).trans (hto v).symm


/-- `{2, 3}`-graph: every vertex has degree 2 or 3. -/
private def IsTwoThree {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ v : V, deg H v = 2 ∨ deg H v = 3

/-- Set of degree-2 vertices (terminals). -/
private noncomputable def terminals {V : Type*} [Fintype V] (H : SimpleGraph V) : Finset V := by
  classical
  exact 𝒢.filter           (fun v : V => deg H v = 2)

/-- Set of vertices exposed (degree 0) by a matching `M`. -/
private noncomputable def exposed {V : Type*} [Fintype V] (M : SimpleGraph V) : Finset V := by
  classical
  exact 𝒢.filter           (fun v : V => deg M v = 0)

private lemma mem_terminals_iff {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    v ∈ terminals H ↔ deg H v = 2 := by
  classical
  unfold terminals
  simp

private lemma mem_exposed_iff {V : Type*} [Fintype V] (M : SimpleGraph V) (v : V) :
    v ∈ exposed M ↔ deg M v = 0 := by
  classical
  unfold exposed
  simp

private lemma deg_eq_one_exists_unique {V : Type*} [Fintype V] (M : SimpleGraph V)
    {v : V} (hv : deg M v = 1) : ∃! w : V, M.Adj v w := by
  classical
  rw [deg_eq_card_filter] at hv
  rcases 𝓔.1                  hv with ⟨w, hw⟩
  refine ⟨w, ?_, ?_⟩
  · have hm : w ∈ 𝒢.filter           (fun x : V => M.Adj v x) := hw ▸ 𝓃                         w
    exact (𝒜.1                 hm).2
  · intro y hy
    have hm : y ∈ 𝒢.filter           (fun x : V => M.Adj v x) := 𝒜.2                 ⟨𝒞               _, hy⟩
    rw [hw, 𝒥                   ] at hm
    exact hm

private lemma deg_eq_two_exists_pair {V : Type*} [Fintype V] (H : SimpleGraph V)
    {v : V} (hv : deg H v = 2) :
    ∃ a b : V, a ≠ b ∧ ∀ w : V, H.Adj v w ↔ w = a ∨ w = b := by
  classical
  rw [deg_eq_card_filter] at hv
  rcases 𝓬.1                  hv with ⟨a, b, hab, hset⟩
  refine ⟨a, b, hab, fun w => ?_⟩
  have hm : w ∈ 𝒢.filter           (fun x : V => H.Adj v x) ↔ w ∈ ({a, b} : Finset V) := by
    rw [hset]
  simpa using hm

private lemma deg_eq_three_third_nbr {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {v a b : V} (hv : deg H v = 3) (hab : a ≠ b) (ha : H.Adj v a) (hb : H.Adj v b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ ∀ w : V, H.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
  classical
  rw [deg_eq_card_filter] at hv
  set S := 𝒢.filter           (fun x : V => H.Adj v x)
  have haS : a ∈ S := 𝒜.2                 ⟨𝒞               _, ha⟩
  have hbS : b ∈ S := 𝒜.2                 ⟨𝒞               _, hb⟩
  have hbS' : b ∈ S.erase a := 𝒶.2                ⟨hab.symm, hbS⟩
  have hcard1 : ((S.erase a).erase b).card = 1 := by
    rw [𝒿                        hbS', 𝒿                        haS]
    omega
  rcases 𝓔.1                  hcard1 with ⟨c, hc⟩
  have hc_mem : c ∈ (S.erase a).erase b := hc ▸ 𝓃                         c
  have hcb : c ≠ b := (𝒶.1                hc_mem).1
  have hca : c ≠ a := (𝒶.1                (𝒶.1                hc_mem).2).1
  have hcS : c ∈ S := (𝒶.1                (𝒶.1                hc_mem).2).2
  refine ⟨c, hca, hcb, fun w => ?_⟩
  constructor
  · intro hw
    have hwS : w ∈ S := 𝒜.2                 ⟨𝒞               _, hw⟩
    by_cases hwa : w = a
    · exact Or.inl hwa
    · by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      · right; right
        have hwm : w ∈ (S.erase a).erase b :=
          𝒶.2                ⟨hwb, 𝒶.2                ⟨hwa, hwS⟩⟩
        rw [hc, 𝒥                   ] at hwm
        exact hwm
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact (𝒜.1                 hcS).2

/-- A finite nonempty graph with minimum degree ≥ 2 is not acyclic. -/
private lemma not_isAcyclic_of_min_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (R : SimpleGraph V) (hdeg : ∀ v : V, 2 ≤ deg R v) :
    ¬ R.IsAcyclic := by
  classical
  intro hacyc
  let v₀ : V := Classical.arbitrary V
  let comp := R.connectedComponentMk v₀
  set S := 𝒢.filter           (fun x : V => x ∈ comp.supp)
  have htree : comp.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent comp
  have hS_mem : ∀ x : V, x ∈ S ↔ x ∈ comp.supp := fun x => by simp [S]
  have hcard_e : comp.toSimpleGraph.edgeSet.ncard + 1 = S.card :=
    (comp_ncard_ge_sub_one R comp S hS_mem).2.2 htree
  have hsum : ∑ v ∈ S, deg R v = 2 * comp.toSimpleGraph.edgeSet.ncard :=
    sum_deg_comp_eq_two_mul_ncard R comp S hS_mem
  have hlb : 2 * S.card ≤ ∑ v ∈ S, deg R v := by
    calc 2 * S.card
        = ∑ _v ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, deg R v := 𝓗                 fun v _ => hdeg v
  have hne_c : 1 ≤ S.card := 𝒦.2               ⟨v₀, 𝒜.2                 ⟨𝒞               _, rfl⟩⟩
  omega

/-- Lemma 3.1: For any component `L` of `H \ M` in a `{2, 3}`-graph `H` with matching `M ≤ H`,
`z(L) - t(L) = 2 * (e(L) + 1 - v(L)) - 2`. -/
private lemma component_handshaking {V : Type*} [Fintype V] [DecidableEq V]
    (H M : SimpleGraph V) (hH : IsTwoThree H) (hMH : M ≤ H) (hM : ∀ v : V, deg M v ≤ 1)
    (L : (H \ M).ConnectedComponent) :
    let S_L : Finset V := by classical exact 𝒢.filter           (fun v : V => v ∈ L.supp)
    let tL : ℕ := by classical exact (S_L.filter (fun v : V => deg H v = 2)).card
    let zL : ℕ := by classical exact (S_L.filter (fun v : V => deg M v = 0)).card
    let eL : ℕ := L.toSimpleGraph.edgeSet.ncard
    (S_L.card ≤ eL + 1) ∧
    (eL + 1 = S_L.card ↔ L.toSimpleGraph.IsTree) ∧
    ((zL : ℤ) - (tL : ℤ) = 2 * ((eL : ℤ) + 1 - (S_L.card : ℤ)) - 2) := by
  classical
  dsimp only
  set S_L : Finset V := 𝒢.filter           (fun v : V => v ∈ L.supp)
  set tL : ℕ := (S_L.filter (fun v : V => deg H v = 2)).card
  set zL : ℕ := (S_L.filter (fun v : V => deg M v = 0)).card
  set eL : ℕ := L.toSimpleGraph.edgeSet.ncard
  have hSL_mem : ∀ x : V, x ∈ S_L ↔ x ∈ L.supp := fun x => by simp [S_L]
  have htree_iff := comp_ncard_ge_sub_one (H \ M) L S_L hSL_mem
  refine ⟨htree_iff.1, htree_iff.2, ?_⟩
  have hsum : ∑ v ∈ S_L, deg (H \ M) v = 2 * eL :=
    sum_deg_comp_eq_two_mul_ncard (H \ M) L S_L hSL_mem
  have hpt : ∀ v ∈ S_L,
      (deg (H \ M) v : ℤ) =
        2 + (if deg M v = 0 then (1 : ℤ) else 0) - (if deg H v = 2 then (1 : ℤ) else 0) := by
    intro v _
    have hs := deg_sdiff H M hMH v
    have hHv := hH v
    have hMv := hM v
    split_ifs <;> omega
  have hsumZ : (2 * eL : ℤ) =
      2 * (S_L.card : ℤ) + (zL : ℤ) - (tL : ℤ) := by
    have h1 : (∑ v ∈ S_L, (deg (H \ M) v : ℤ)) = (2 * eL : ℤ) := by
      exact_mod_cast hsum
    rw [← h1, 𝓘                rfl hpt, 𝔀                     , 𝓨                     ]
    have hconst : (∑ _v ∈ S_L, (2 : ℤ)) = 2 * (S_L.card : ℤ) := by
      simp [mul_comm]
    have hz : (∑ v ∈ S_L, (if deg M v = 0 then (1 : ℤ) else 0)) = (zL : ℤ) := by
      rw [𝓱               ]
    have ht : (∑ v ∈ S_L, (if deg H v = 2 then (1 : ℤ) else 0)) = (tL : ℤ) := by
      rw [𝓱               ]
    rw [hconst, hz, ht]
  omega

/-- Lemma 3.2: If all `k ≥ 2` terminals lie in one component `L` of `H \ M` and `|exposed M| = k - 2`,
then `L` is a tree containing every exposed vertex, and every vertex outside `L` has degree 3 in `H`
and degree 2 in `H \ M`. -/
private lemma good_matching_props {V : Type*} [Fintype V] [DecidableEq V]
    (H M : SimpleGraph V) (hH : IsTwoThree H) (hMH : M ≤ H) (hM : ∀ v : V, deg M v ≤ 1)
    (hk : 2 ≤ (terminals H).card) (hexp : (exposed M).card = (terminals H).card - 2)
    (L : (H \ M).ConnectedComponent) (hL_terms : ∀ u ∈ terminals H, u ∈ L.supp) :
    L.toSimpleGraph.IsTree ∧
    (∀ v : V, deg M v = 0 → v ∈ L.supp) ∧
    (∀ v : V, v ∉ L.supp → deg H v = 3 ∧ deg (H \ M) v = 2) := by
  classical
  have hhand := component_handshaking H M hH hMH hM L
  dsimp only at hhand
  set S_L : Finset V := 𝒢.filter           (fun v : V => v ∈ L.supp)
  have htL : (S_L.filter (fun v : V => deg H v = 2)).card = (terminals H).card := by
    congr 1
    ext v
    simp only [S_L, 𝒜                , 𝒞              , true_and, mem_terminals_iff]
    exact ⟨fun h => h.2, fun h => ⟨hL_terms v ((mem_terminals_iff H v).2 h), h⟩⟩
  have hz_sub : S_L.filter (fun v : V => deg M v = 0) ⊆ exposed M := by
    intro v hv
    simp only [𝒜                , mem_exposed_iff] at hv ⊢
    exact hv.2
  have hz_le : (S_L.filter (fun v : V => deg M v = 0)).card ≤ (exposed M).card :=
    𝓀                   hz_sub
  rcases hhand with ⟨hge, htree_iff, heq⟩
  have h_eqs : (S_L.filter (fun v : V => deg M v = 0)).card = (exposed M).card ∧
      L.toSimpleGraph.edgeSet.ncard + 1 = S_L.card := by
    omega
  have htree : L.toSimpleGraph.IsTree := htree_iff.1 h_eqs.2
  have hz_eq : S_L.filter (fun v : V => deg M v = 0) = exposed M :=
    𝓑                              hz_sub (by omega)
  have hall_exp : ∀ v : V, deg M v = 0 → v ∈ L.supp := by
    intro v hv
    have hm : v ∈ S_L.filter (fun v : V => deg M v = 0) :=
      hz_eq ▸ (mem_exposed_iff M v).2 hv
    exact (𝒜.1                 (𝒜.1                 hm).1).2
  refine ⟨htree, hall_exp, fun v hv => ?_⟩
  have hv_not_term : deg H v ≠ 2 := fun h => hv (hL_terms v ((mem_terminals_iff H v).2 h))
  have hv_degH : deg H v = 3 := (hH v).resolve_left hv_not_term
  have hv_not_exp : deg M v ≠ 0 := fun h => hv (hall_exp v h)
  have hv_degM : deg M v = 1 := by have := hM v; omega
  have hs := deg_sdiff H M hMH v
  exact ⟨hv_degH, by omega⟩

/-- Lemma 3.3: Moving an exposed vertex `x ∉ S_Q` into `S_Q` along an alternating `N`/`M` path. -/
private lemma alternating_path_move {V : Type*} [Fintype V] [DecidableEq V]
    (H M N : SimpleGraph V) (hMH : M ≤ H) (hNH : N ≤ H)
    (hM : ∀ v : V, deg M v ≤ 1) (hN : ∀ v : V, deg N v ≤ 1)
    (v₀ x : V)
    (hx_out : x ∉ ((H \ M).connectedComponentMk v₀).supp)
    (hx_M0 : deg M x = 0) (hx_N1 : deg N x = 1)
    (hM_exp : ∀ v : V, deg M v = 0 → v = x ∨ v ∈ ((H \ M).connectedComponentMk v₀).supp)
    (hN_exp : ∀ v : V, deg N v = 0 → v ∈ ((H \ M).connectedComponentMk v₀).supp) :
    ∃ M' : SimpleGraph V, M' ≤ H ∧ (∀ v : V, deg M' v ≤ 1) ∧
      (exposed M').card = (exposed M).card ∧
      (∀ u ∈ ((H \ M).connectedComponentMk v₀).supp, (H \ M').Reachable v₀ u) ∧
      (∀ v : V, deg M' v = 0 → v ∈ ((H \ M).connectedComponentMk v₀).supp) := by
  classical
  set Q := (H \ M).connectedComponentMk v₀
  have hM_uniq := (deg_le_one_iff M).1 hM
  have hN_uniq := (deg_le_one_iff N).1 hN
  -- Alternating chain invariant: reversed list `pairs` of `(x_i, y_i)` N-edges and current endpoint `cur ∉ Q.supp`.
  let GoodChain (pairs : List (V × V)) (cur : V) : Prop :=
    let verts := cur :: pairs.flatMap (fun p => [p.1, p.2])
    verts.Nodup ∧
    (∀ v ∈ verts, v ∉ Q.supp) ∧
    (x ∈ verts) ∧
    (∀ p ∈ pairs, N.Adj p.1 p.2) ∧
    (∀ v ∈ pairs.flatMap (fun p => [p.1, p.2]),
      v = x ∨ ∃ w ∈ verts, M.Adj v w) ∧
    (cur = x ∨ ∃ w ∈ pairs.flatMap (fun p => [p.1, p.2]), M.Adj cur w)
  -- Strong induction on `Fintype.card V - verts.length` to extend any `GoodChain` until hitting `Q.supp`.
  have hextend : ∀ n : ℕ, ∀ (pairs : List (V × V)) (cur : V),
      GoodChain pairs cur →
      𝒴            V - (cur :: pairs.flatMap (fun p => [p.1, p.2])).length ≤ n →
      ∃ (pairs' : List (V × V)) (d : V),
        d ∈ Q.supp ∧
        (pairs'.flatMap (fun p => [p.1, p.2])).Nodup ∧
        (∀ v ∈ pairs'.flatMap (fun p => [p.1, p.2]), v ∉ Q.supp) ∧
        x ∈ pairs'.flatMap (fun p => [p.1, p.2]) ∧
        (∀ p ∈ pairs', N.Adj p.1 p.2) ∧
        (∀ v ∈ pairs'.flatMap (fun p => [p.1, p.2]),
          v = x ∨ ∃ w ∈ d :: pairs'.flatMap (fun p => [p.1, p.2]), M.Adj v w) ∧
        (∃ w ∈ pairs'.flatMap (fun p => [p.1, p.2]), M.Adj d w) := by
    intro n
    induction n with
    | zero =>
      intro pairs cur hG hlen
      exfalso
      -- `cur :: ...` is Nodup and avoids `Q.supp`, which contains `v₀`, so its length < |V|!
      have hnd : (cur :: pairs.flatMap (fun p => [p.1, p.2])).Nodup := hG.1
      have hnot_v₀ : v₀ ∉ (cur :: pairs.flatMap (fun p => [p.1, p.2])) := fun hm =>
        hG.2.1 v₀ hm (by simp [Q])
      have hcard_lt : (cur :: pairs.flatMap (fun p => [p.1, p.2])).toFinset.card < 𝒴            V := by
        refine 𝓒                   (𝓌.2                            ⟨𝓓                  _, fun h => ?_⟩)
        have : v₀ ∈ (cur :: pairs.flatMap (fun p => [p.1, p.2])).toFinset := h.symm ▸ 𝒞               v₀
        exact hnot_v₀ (𝓴.1                 this)
      rw [𝓥                           hnd] at hcard_lt
      omega
    | succ n ih =>
      intro pairs cur hG hlen
      rcases hG with ⟨hnd, hout, hx_in, hNpairs, hMverts, hMcur⟩
      set oldV := cur :: pairs.flatMap (fun p => [p.1, p.2])
      have hcur_out : cur ∉ Q.supp := hout cur (by simp [oldV])
      -- `cur` is covered by `N`.
      have hcur_N1 : deg N cur = 1 := by
        have h0 : deg N cur ≠ 0 := fun h => hcur_out (hN_exp cur h)
        have hle := hN cur
        omega
      rcases deg_eq_one_exists_unique N hcur_N1 with ⟨y, hNcy, _⟩
      -- Show `y ∉ oldV`.
      have hy_not_old : y ∉ oldV := by
        intro hy
        simp only [oldV, 𝒸            , 𝒹               ] at hy
        rcases hy with hyc | ⟨p, hp, hyp⟩
        · exact N.loopless.irrefl cur (hyc ▸ hNcy)
        · simp only [𝒸            , 𝓶               , or_false] at hyp
          have hnd_p := 𝓈.1               hnd
          have hcur_not_flat : cur ∉ pairs.flatMap (fun p => [p.1, p.2]) := hnd_p.1
          rcases hyp with hyp1 | hyp2
          · rw [hyp1] at hNcy
            have hcur_eq : cur = p.2 := hN_uniq p.1 cur p.2 hNcy.symm (hNpairs p hp)
            exact hcur_not_flat (hcur_eq ▸ 𝒹.2                ⟨p, hp, by simp⟩)
          · rw [hyp2] at hNcy
            have hcur_eq : cur = p.1 := hN_uniq p.2 cur p.1 hNcy.symm (hNpairs p hp).symm
            exact hcur_not_flat (hcur_eq ▸ 𝒹.2                ⟨p, hp, by simp⟩)
      -- Show `¬ M.Adj cur y`.
      have hnot_Mcy : ¬ M.Adj cur y := by
        intro hMcy
        rcases hMcur with hcx | ⟨w, hw, hMcw⟩
        · rw [hcx] at hMcy
          have : 0 < deg M x := by
            rw [deg_eq_card_filter]
            exact 𝒦.2               ⟨y, 𝒜.2                 ⟨𝒞               _, hMcy⟩⟩
          omega
        · have hyw : y = w := hM_uniq cur y w hMcy hMcw
          exact hy_not_old (𝒰                    cur (hyw ▸ hw))
      -- Therefore `(H \ M).Adj cur y`, so `y ∉ Q.supp`.
      have hHM_cy : (H \ M).Adj cur y := ⟨hNH hNcy, hnot_Mcy⟩
      have hy_out : y ∉ Q.supp := fun hyQ => hcur_out ((Q.mem_supp_congr_adj hHM_cy).2 hyQ)
      -- Since `y ∉ Q.supp` and `y ≠ x` (as `x ∈ oldV` and `y ∉ oldV`), `y` is covered by `M`!
      have hy_ne_x : y ≠ x := fun h => hy_not_old (h ▸ hx_in)
      have hy_M1 : deg M y = 1 := by
        have h0 : deg M y ≠ 0 := fun h => by
          rcases hM_exp y h with h1 | h2
          · exact hy_ne_x h1
          · exact hy_out h2
        have hle := hM y
        omega
      rcases deg_eq_one_exists_unique M hy_M1 with ⟨nxt, hMynxt, _⟩
      -- Show `nxt ∉ y :: oldV`.
      have hnxt_ne_y : nxt ≠ y := fun h => M.loopless.irrefl y (h ▸ hMynxt)
      have hnxt_not_old : nxt ∉ oldV := by
        intro hnxt
        have hnxt_ne_x : nxt ≠ x := by
          intro h
          have : 0 < deg M x := by
            rw [deg_eq_card_filter]
            exact 𝒦.2               ⟨y, 𝒜.2                 ⟨𝒞               _, h ▸ hMynxt.symm⟩⟩
          omega
        simp only [oldV, 𝒸            ] at hnxt
        rcases hnxt with hnc | hnxt_flat
        · rw [hnc] at hMynxt
          exact hnot_Mcy hMynxt.symm
        · rcases hMverts nxt hnxt_flat with h1 | ⟨w, hw, hMw⟩
          · exact hnxt_ne_x h1
          · have hyw : y = w := hM_uniq nxt y w hMynxt.symm hMw
            exact hy_not_old (hyw ▸ hw)
      let pairs1 := (cur, y) :: pairs
      have hflat1 : pairs1.flatMap (fun p => [p.1, p.2]) = cur :: y :: pairs.flatMap (fun p => [p.1, p.2]) := by
        simp [pairs1]
      have hnd1 : (pairs1.flatMap (fun p => [p.1, p.2])).Nodup := by
        rw [hflat1]
        have hnd_p := 𝓈.1               hnd
        refine 𝓈.2               ⟨?_, 𝓈.2               ⟨?_, hnd_p.2⟩⟩
        · simp only [𝒸            ]
          rintro (hcy | hc)
          · exact N.loopless.irrefl cur (hcy ▸ hNcy)
          · exact hnd_p.1 hc
        · exact fun hy => hy_not_old (𝒰                    cur hy)
      have hout1 : ∀ v ∈ pairs1.flatMap (fun p => [p.1, p.2]), v ∉ Q.supp := by
        rw [hflat1]
        intro v hv
        simp only [𝒸            ] at hv
        rcases hv with rfl | rfl | hv'
        · exact hcur_out
        · exact hy_out
        · exact hout v (𝒰                    cur hv')
      have hx_in1 : x ∈ pairs1.flatMap (fun p => [p.1, p.2]) := by
        rw [hflat1]
        simp only [oldV, 𝒸            ] at hx_in
        rcases hx_in with hxc | hx'
        · rw [hxc]; exact 𝓋                 
        · exact 𝒰                    cur (𝒰                    y hx')
      have hNpairs1 : ∀ p ∈ pairs1, N.Adj p.1 p.2 := by
        intro p hp
        rcases 𝒸.1             hp with rfl | hp'
        · exact hNcy
        · exact hNpairs p hp'
      have hMverts1 : ∀ v ∈ pairs1.flatMap (fun p => [p.1, p.2]),
          v = x ∨ ∃ w ∈ nxt :: pairs1.flatMap (fun p => [p.1, p.2]), M.Adj v w := by
        rw [hflat1]
        intro v hv
        simp only [𝒸            ] at hv
        rcases hv with hvc | hvy | hv'
        · rw [hvc]
          rcases hMcur with hcx | ⟨w, hw, hMw⟩
          · exact Or.inl hcx
          · exact Or.inr ⟨w, 𝒰                    nxt (𝒰                    cur (𝒰                    y hw)), hMw⟩
        · rw [hvy]
          exact Or.inr ⟨nxt, 𝓋                 , hMynxt⟩
        · rcases hMverts v hv' with h1 | ⟨w, hw, hMw⟩
          · exact Or.inl h1
          · simp only [oldV, 𝒸            ] at hw
            rcases hw with hwc | hw'
            · rw [hwc] at hMw
              exact Or.inr ⟨cur, 𝒰                    nxt 𝓋                 , hMw⟩
            · exact Or.inr ⟨w, 𝒰                    nxt (𝒰                    cur (𝒰                    y hw')), hMw⟩
      by_cases hnxtQ : nxt ∈ Q.supp
      · exact ⟨pairs1, nxt, hnxtQ, hnd1, hout1, hx_in1, hNpairs1, hMverts1,
          ⟨y, by rw [hflat1]; exact 𝒰                    cur 𝓋                 , hMynxt.symm⟩⟩
      · -- Recurse with `pairs1`, `nxt`!
        have hnd2 : (nxt :: pairs1.flatMap (fun p => [p.1, p.2])).Nodup := by
          refine 𝓈.2               ⟨?_, hnd1⟩
          rw [hflat1]
          simp only [𝒸            ]
          rintro (h1 | h2 | h3)
          · exact hnxt_not_old (h1 ▸ 𝓋                 )
          · exact hnxt_ne_y h2
          · exact hnxt_not_old (𝒰                    cur h3)
        have hG1 : GoodChain pairs1 nxt := by
          refine ⟨hnd2, ?_, 𝒰                    nxt hx_in1, hNpairs1, hMverts1, ?_⟩
          · intro v hv
            rcases 𝒸.1             hv with rfl | hv'
            · exact hnxtQ
            · exact hout1 v hv'
          · exact Or.inr ⟨y, by rw [hflat1]; exact 𝒰                    cur 𝓋                 , hMynxt.symm⟩
        have hlen1 : 𝒴            V - (nxt :: pairs1.flatMap (fun p => [p.1, p.2])).length ≤ n := by
          have h1 : (nxt :: pairs1.flatMap (fun p => [p.1, p.2])).length = oldV.length + 2 := by
            simp [oldV, hflat1]
          have hnot_v₀ : v₀ ∉ oldV := fun hm => hout v₀ hm (by simp [Q])
          have hcard_lt : oldV.length < 𝒴            V := by
            have hc : oldV.toFinset.card < 𝒴            V := by
              refine 𝓒                   (𝓌.2                            ⟨𝓓                  _, fun h => ?_⟩)
              exact hnot_v₀ (𝓴.1                 (h.symm ▸ 𝒞               v₀))
            rwa [𝓥                           hnd] at hc
          omega
        exact ih pairs1 nxt hG1 hlen1
  have hbase : GoodChain [] x := by
    refine ⟨by simp, ?_, by simp, by simp, by simp, Or.inl rfl⟩
    intro v hv
    simp only [𝔒               , 𝔑                 ] at hv
    exact hv ▸ hx_out
  rcases hextend (𝒴            V) [] x hbase (Nat.sub_le _ _) with
    ⟨pairs, d, hdQ, hndP, houtP, hxP, hNpairs, hMverts, ⟨yd, hydP, hMdy⟩⟩
  set Pverts := pairs.flatMap (fun p => [p.1, p.2])
  have hd_notP : d ∉ Pverts := fun h => houtP d h hdQ
  -- Build `M'` directly: swap `M` to `N` on `pairs`, drop `d`'s `M`-edge.
  let M' : SimpleGraph V :=
    { Adj := fun u v =>
        (u, v) ∈ pairs ∨ (v, u) ∈ pairs ∨
        (u ∉ Pverts ∧ v ∉ Pverts ∧ u ≠ d ∧ v ≠ d ∧ M.Adj u v)
      symm := ⟨fun u v h => by
        rcases h with h1 | h2 | ⟨hu, hv, hud, hvd, hMuv⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨hv, hu, hvd, hud, hMuv.symm⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with h1 | h2 | ⟨_, _, _, _, hMuu⟩
        · exact N.loopless.irrefl u (hNpairs (u, u) h1)
        · exact N.loopless.irrefl u (hNpairs (u, u) h2)
        · exact M.loopless.irrefl u hMuu⟩ }
  -- Helper: no vertex in `Pverts` appears twice across `pairs`.
  have hpairs_uniq1 : ∀ a b₁ b₂ : V, (a, b₁) ∈ pairs → (a, b₂) ∈ pairs → b₁ = b₂ := fun a b₁ b₂ h1 h2 =>
    hN_uniq a b₁ b₂ (hNpairs _ h1) (hNpairs _ h2)
  have hpairs_uniq2 : ∀ a₁ a₂ b : V, (a₁, b) ∈ pairs → (a₂, b) ∈ pairs → a₁ = a₂ := fun a₁ a₂ b h1 h2 =>
    hN_uniq b a₁ a₂ (hNpairs _ h1).symm (hNpairs _ h2).symm
  have hpairs_no_both : ∀ a b c : V, (a, b) ∈ pairs → (c, a) ∈ pairs → False := by
    intro a b c h1 h2
    have hbc : b = c := hN_uniq a b c (hNpairs _ h1) (hNpairs _ h2).symm
    subst hbc
    -- Both `(a, b)` and `(b, a)` in `pairs` would duplicate `a` in `Pverts`!
    have hmem_count : ∀ l : List (V × V), (l.flatMap (fun p => [p.1, p.2])).Nodup →
        (a, b) ∈ l → (b, a) ∈ l → False := by
      intro l
      induction l with
      | nil => intro _ h1 _; simp at h1
      | cons hd tl ih =>
        intro hnd h1 h2
        simp only [𝔓                , 𝔔               , 𝔐              , 𝓈              ] at hnd
        rcases 𝒸.1             h1 with h1e | h1' <;> rcases 𝒸.1             h2 with h2e | h2'
        · have hab : a = b := congrArg Prod.fst (h1e.trans h2e.symm)
          rw [← h1e] at hnd
          exact hnd.1 (𝒸.2             (Or.inl hab))
        · rw [← h1e] at hnd
          exact hnd.1 (𝒰                    _ (𝒹.2                ⟨(b, a), h2', by simp⟩))
        · rw [← h2e] at hnd
          exact hnd.1 (𝒰                    _ (𝒹.2                ⟨(a, b), h1', by simp⟩))
        · exact ih hnd.2.2 h1' h2'
    exact hmem_count pairs hndP h1 h2
  have hM'_le_H : M' ≤ H := by
    intro u v h
    rcases h with h1 | h2 | ⟨_, _, _, _, hMuv⟩
    · exact hNH (hNpairs _ h1)
    · exact hNH (hNpairs _ h2).symm
    · exact hMH hMuv
  have hM'_deg : ∀ u : V, deg M' u ≤ 1 := by
    rw [deg_le_one_iff]
    intro u v w huv huw
    rcases huv with h1 | h2 | ⟨huP, hvP, hud, hvd, hMuv⟩ <;>
    rcases huw with h3 | h4 | ⟨huP', hwP, _, _, hMuw⟩
    · exact hpairs_uniq1 u v w h1 h3
    · exact False.elim (hpairs_no_both u v w h1 h4)
    · exact False.elim (huP' (𝒹.2                ⟨(u, v), h1, by simp⟩))
    · exact False.elim (hpairs_no_both u w v h3 h2)
    · exact hpairs_uniq2 v w u h2 h4
    · exact False.elim (huP' (𝒹.2                ⟨(v, u), h2, by simp⟩))
    · exact False.elim (huP (𝒹.2                ⟨(u, w), h3, by simp⟩))
    · exact False.elim (huP (𝒹.2                ⟨(w, u), h4, by simp⟩))
    · exact hM_uniq u v w hMuv hMuw
  -- Characterize `deg M' u = 0` for every `u : V`.
  have hM'_deg0_iff : ∀ u : V, deg M' u = 0 ↔ u = d ∨ (u ≠ x ∧ deg M u = 0) := by
    intro u
    by_cases huP : u ∈ Pverts
    · -- Every `u ∈ Pverts` has an incident edge in `pairs`, hence `deg M' u ≠ 0`, and `u ≠ d`, and either `u = x` or `deg M u ≠ 0`.
      rcases 𝒹.1                huP with ⟨p, hp, hup⟩
      simp only [𝒸            , 𝓶               , or_false] at hup
      have hpos : 0 < deg M' u := by
        rw [deg_eq_card_filter]
        rcases hup with hup1 | hup2
        · rw [hup1]
          exact 𝒦.2               ⟨p.2, 𝒜.2                 ⟨𝒞               _, Or.inl hp⟩⟩
        · rw [hup2]
          exact 𝒦.2               ⟨p.1, 𝒜.2                 ⟨𝒞               _, Or.inr (Or.inl hp)⟩⟩
      constructor
      · intro h0; omega
      · rintro (hud | ⟨hux, hMu0⟩)
        · exact False.elim (hd_notP (hud ▸ huP))
        · rcases hMverts u huP with h1 | ⟨w, _, hMuw⟩
          · exact False.elim (hux h1)
          · have : 0 < deg M u := by
              rw [deg_eq_card_filter]
              exact 𝒦.2               ⟨w, 𝒜.2                 ⟨𝒞               _, hMuw⟩⟩
            omega
    · by_cases hud : u = d
      · rw [hud]
        have h0 : deg M' d = 0 := by
          rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
          intro w _ hdw
          rcases hdw with h1 | h2 | ⟨_, _, hne, _, _⟩
          · exact hd_notP (𝒹.2                ⟨(d, w), h1, by simp⟩)
          · exact hd_notP (𝒹.2                ⟨(w, d), h2, by simp⟩)
          · exact hne rfl
        exact ⟨fun _ => Or.inl rfl, fun _ => h0⟩
      · -- `u ∉ Pverts` and `u ≠ d`: `M'.Adj u w ↔ M.Adj u w`!
        have hux : u ≠ x := fun h => huP (h ▸ hxP)
        have hiff_adj : ∀ w : V, M'.Adj u w ↔ M.Adj u w := by
          intro w
          constructor
          · rintro (h1 | h2 | ⟨_, _, _, _, hMuw⟩)
            · exact False.elim (huP (𝒹.2                ⟨(u, w), h1, by simp⟩))
            · exact False.elim (huP (𝒹.2                ⟨(w, u), h2, by simp⟩))
            · exact hMuw
          · intro hMuw
            refine Or.inr (Or.inr ⟨huP, ?_, hud, ?_, hMuw⟩)
            · intro hwP
              rcases hMverts w hwP with hwx | ⟨z, hz, hMwz⟩
              · rw [hwx] at hMuw
                have : 0 < deg M x := by
                  rw [deg_eq_card_filter]
                  exact 𝒦.2               ⟨u, 𝒜.2                 ⟨𝒞               _, hMuw.symm⟩⟩
                omega
              · have huz : u = z := hM_uniq w u z hMuw.symm hMwz
                rcases 𝒸.1             hz with hzd | hzP
                · rw [hzd] at huz; exact hud huz
                · exact huP (huz ▸ hzP)
            · intro hwd
              rw [hwd] at hMuw
              have huyd : u = yd := hM_uniq d u yd hMuw.symm hMdy
              exact huP (huyd ▸ hydP)
        have hdeg_eq : deg M' u = deg M u := by
          rw [deg_eq_card_filter, deg_eq_card_filter]
          congr 1; ext w; simp [hiff_adj w]
        rw [hdeg_eq]
        constructor
        · intro h; exact Or.inr ⟨hux, h⟩
        · rintro (h | ⟨_, h⟩)
          · exact False.elim (hud h)
          · exact h
  have hexp_eq : exposed M' = insert d ((exposed M).erase x) := by
    ext u
    simp only [mem_exposed_iff, 𝒬                , 𝒶               , hM'_deg0_iff]
  have hd_not_exp : d ∉ (exposed M).erase x := by
    intro hd_in
    have hd0 : deg M d = 0 := (mem_exposed_iff M d).1 (𝒶.1                hd_in).2
    have hpos : 0 < deg M d := by
      rw [deg_eq_card_filter]
      exact 𝒦.2               ⟨yd, 𝒜.2                 ⟨𝒞               _, hMdy⟩⟩
    omega
  have hx_in_exp : x ∈ exposed M := (mem_exposed_iff M x).2 hx_M0
  have hexp_card : (exposed M').card = (exposed M).card := by
    rw [hexp_eq, 𝒷                            hd_not_exp, 𝒿                        hx_in_exp]
    have hpos : 1 ≤ (exposed M).card := 𝒦.2               ⟨x, hx_in_exp⟩
    omega
  have hQ_stay : ∀ u ∈ Q.supp, (H \ M').Reachable v₀ u := by
    intro u hu
    have hr : (H \ M).Reachable v₀ u := SimpleGraph.ConnectedComponent.exact hu.symm
    rcases hr with ⟨w⟩
    have hlift : ∀ {a b : V} (q : (H \ M).Walk a b), a ∈ Q.supp → (H \ M').Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac q' ih =>
        intro haQ
        have hcQ : c ∈ Q.supp := (Q.mem_supp_congr_adj hac).1 haQ
        have hac' : (H \ M').Adj a c := by
          refine ⟨hac.1, fun hM'ac => ?_⟩
          rcases hM'ac with h1 | h2 | ⟨_, _, _, _, hMac⟩
          · exact houtP a (𝒹.2                ⟨(a, c), h1, by simp⟩) haQ
          · exact houtP c (𝒹.2                ⟨(c, a), h2, by simp⟩) hcQ
          · exact hac.2 hMac
        exact hac'.reachable.trans (ih hcQ)
    exact hlift w (by simp [Q])
  have hall_in_Q : ∀ v : V, deg M' v = 0 → v ∈ Q.supp := by
    intro v hv
    rw [hM'_deg0_iff] at hv
    rcases hv with hvd | ⟨hvx, hvM0⟩
    · rw [hvd]; exact hdQ
    · exact (hM_exp v hvM0).resolve_left hvx
  exact ⟨M', hM'_le_H, hM'_deg, hexp_card, hQ_stay, hall_in_Q⟩

/-- Lemma 3.5: Any connected bridgeless `{2, 3}`-graph `H` with `k ≥ 3` terminals has a matching
covering every degree-3 vertex and at least one terminal. -/
private lemma exists_matching_covering_deg3_and_terminal {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) (hbr : IsBridgeless H) (hH : IsTwoThree H)
    (hk : 3 ≤ (terminals H).card) :
    ∃ N : SimpleGraph V, N ≤ H ∧ (∀ v : V, deg N v ≤ 1) ∧
      (∀ v : V, deg H v = 3 → deg N v = 1) ∧
      ∃ s ∈ terminals H, deg N s = 1 := by
  classical
  set k := (terminals H).card
  have hk3 : 3 ≤ k := hk
  have hcard_t : 𝒴            (terminals H) = k := 𝓾                (terminals H)
  let eT : Fin k ≃ terminals H := (𝓼                        hcard_t).symm
  let t : Fin k → V := fun j => (eT j).1
  have ht_inj : 𝓎                  t := fun i j h => eT.injective (Subtype.ext h)
  have ht_mem : ∀ j : Fin k, deg H (t j) = 2 := fun j => (mem_terminals_iff H (t j)).1 (eT j).2
  let parent (j : Fin k) : Fin (k - 2) :=
    if h0 : j.val = 0 then ⟨0, by omega⟩
    else if hlast : j.val = k - 1 then ⟨k - 3, by omega⟩
    else ⟨j.val - 1, by omega⟩
  -- Build simple cubic bridgeless graph `K` on `V ⊕ Fin (k - 2)`.
  let K : SimpleGraph (V ⊕ Fin (k - 2)) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | Sum.inl u, Sum.inr i => ∃ j : Fin k, t j = u ∧ parent j = i
        | Sum.inr i, Sum.inl u => ∃ j : Fin k, t j = u ∧ parent j = i
        | Sum.inr i₁, Sum.inr i₂ => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun x h => by
        cases x <;> simp only at h
        · exact H.loopless.irrefl _ h
        · omega⟩ }
  -- Helper: path inside `Fin (k - 2)` avoiding an edge `s(inr a, inr b)` or entirely inside `Fin (k - 2)`.
  have hpath_inr : ∀ (a b : Fin (k - 2)) (S : Set (Sym2 (V ⊕ Fin (k - 2)))),
      (∀ (i : Fin (k - 2)) (hi : i.val + 1 < k - 2),
        (a.val ≤ i.val ∧ i.val < b.val) ∨ (b.val ≤ i.val ∧ i.val < a.val) →
        s(Sum.inr i, Sum.inr ⟨i.val + 1, hi⟩) ∉ S) →
      (K.deleteEdges S).Reachable (Sum.inr a) (Sum.inr b) := by
    intro a b S hS
    have hup : ∀ d : ℕ, ∀ (x : Fin (k - 2)), (hx : x.val + d < k - 2) →
        (∀ (m : ℕ) (hm : m < d),
          s(Sum.inr ⟨x.val + m, by omega⟩, Sum.inr ⟨x.val + m + 1, by omega⟩) ∉ S) →
        (K.deleteEdges S).Reachable (Sum.inr x) (Sum.inr ⟨x.val + d, hx⟩) := by
      intro d
      induction d with
      | zero =>
        intro x hx _; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        intro x hx hfree
        have h1 := ih x (by omega) (fun m hm => hfree m (by omega))
        have hstep : (K.deleteEdges S).Adj (Sum.inr ⟨x.val + d, by omega⟩) (Sum.inr ⟨x.val + d + 1, hx⟩) := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨Or.inl rfl, hfree d (𝓷                d)⟩
        exact h1.trans hstep.reachable
    by_cases hab : a.val ≤ b.val
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      have h1 := hup (b.val - a.val) a (by omega) (fun m hm => by
        have hi := hS ⟨a.val + m, by omega⟩ (by dsimp; omega) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
        simpa [𝓹            ] using hi)
      have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (k - 2)) = b := Fin.ext (by dsimp; omega)
      rwa [heq] at h1
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      have h1 := hup (a.val - b.val) b (by omega) (fun m hm => by
        have hi := hS ⟨b.val + m, by omega⟩ (by dsimp; omega) (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
        simpa [𝓹            ] using hi)
      have heq : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (k - 2)) = a := Fin.ext (by dsimp; omega)
      rw [heq] at h1
      exact h1.symm
  -- Helper: any two `V`-vertices are reachable in `K.deleteEdges S` if `S` contains no `inl`-`inl` edge.
  have hpath_inl : ∀ (u v : V) (S : Set (Sym2 (V ⊕ Fin (k - 2)))),
      (∀ x y : V, s(Sum.inl x, Sum.inl y) ∉ S) →
      (K.deleteEdges S).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v S hS
    rcases hconn u v with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab w' ih =>
      have hstep : (K.deleteEdges S).Adj (Sum.inl a) (Sum.inl b) :=
        SimpleGraph.deleteEdges_adj.2 ⟨hab, hS a b⟩
      exact hstep.reachable.trans ih
  -- `K` is bridgeless.
  have hK_br : IsBridgeless K := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases hbr u v hxy with ⟨w⟩
        have hlift : ∀ {a b : V}, (H.deleteEdges {s(u, v)}).Walk a b →
            (K.deleteEdges {s(Sum.inl u, Sum.inl v)}).Reachable (Sum.inl a) (Sum.inl b) := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            rw [SimpleGraph.deleteEdges_adj] at hab
            have hstep : (K.deleteEdges {s(Sum.inl u, Sum.inl v)}).Adj (Sum.inl a) (Sum.inl b) := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hab.1, fun hm => ?_⟩
              simp only [𝒩                    , Sym2.eq_iff, Sum.inl.injEq] at hm
              apply hab.2
              simp only [𝒩                    , Sym2.eq_iff]
              exact hm
            exact hstep.reachable.trans ih
        exact hlift w
      | inr i =>
        rcases hxy with ⟨j, rfl, rfl⟩
        -- Pick another terminal `j' ≠ j` (possible since `k ≥ 3`).
        let j' : Fin k := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hjne : j' ≠ j := by
          intro h
          have hv := congrArg Fin.val h
          simp only [j'] at hv
          split_ifs at hv <;> simp only at hv <;> omega
        have htne : t j' ≠ t j := fun h => hjne (ht_inj h)
        have h1 : (K.deleteEdges {s(Sum.inl (t j), Sum.inr (parent j))}).Reachable
            (Sum.inl (t j)) (Sum.inl (t j')) :=
          hpath_inl (t j) (t j') _ (fun a b hm => by simp [Sym2.eq_iff] at hm)
        have h2 : (K.deleteEdges {s(Sum.inl (t j), Sum.inr (parent j))}).Adj
            (Sum.inl (t j')) (Sum.inr (parent j')) := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨⟨j', rfl, rfl⟩, fun hm => by simp [Sym2.eq_iff, htne] at hm⟩
        have h3 : (K.deleteEdges {s(Sum.inl (t j), Sum.inr (parent j))}).Reachable
            (Sum.inr (parent j')) (Sum.inr (parent j)) :=
          hpath_inr (parent j') (parent j) _ (fun _ _ _ hm => by simp [Sym2.eq_iff] at hm)
        exact h1.trans (h2.reachable.trans h3)
    | inr i =>
      cases y with
      | inl u =>
        -- Symmetric to `inl u ~ inr i`!
        rcases hxy with ⟨j, rfl, rfl⟩
        let j' : Fin k := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hjne : j' ≠ j := by
          intro h; have hv := congrArg Fin.val h; simp only [j'] at hv; split_ifs at hv <;> simp only at hv <;> omega
        have htne : t j' ≠ t j := fun h => hjne (ht_inj h)
        have h1 : (K.deleteEdges {s(Sum.inr (parent j), Sum.inl (t j))}).Reachable
            (Sum.inl (t j)) (Sum.inl (t j')) :=
          hpath_inl (t j) (t j') _ (fun a b hm => by simp [Sym2.eq_iff] at hm)
        have h2 : (K.deleteEdges {s(Sum.inr (parent j), Sum.inl (t j))}).Adj
            (Sum.inl (t j')) (Sum.inr (parent j')) := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨⟨j', rfl, rfl⟩, fun hm => by simp [Sym2.eq_iff, htne] at hm⟩
        have h3 : (K.deleteEdges {s(Sum.inr (parent j), Sum.inl (t j))}).Reachable
            (Sum.inr (parent j')) (Sum.inr (parent j)) :=
          hpath_inr (parent j') (parent j) _ (fun _ _ _ hm => by simp [Sym2.eq_iff] at hm)
        exact (h1.trans (h2.reachable.trans h3)).symm
      | inr i₂ =>
        -- Caterpillar edge `i ~ i₂` (`|i - i₂| = 1`): route through `t 0` at `0` and `t (k-1)` at `k-3`!
        have hroute : ∀ (a b : Fin (k - 2)), a.val + 1 = b.val →
            (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable (Sum.inr a) (Sum.inr b) := by
          intro a b hab
          let j0 : Fin k := ⟨0, by omega⟩
          let jL : Fin k := ⟨k - 1, by omega⟩
          have hp0 : parent j0 = ⟨0, by omega⟩ := by simp [parent, j0]
          have hpL : parent jL = ⟨k - 3, by omega⟩ := by
            simp only [parent, jL]
            have hne0 : k - 1 ≠ 0 := by omega
            simp [hne0]
          have h1 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable
              (Sum.inr a) (Sum.inr ⟨0, by omega⟩) :=
            hpath_inr a ⟨0, by omega⟩ _ (fun z _ hz hm => by
              simp only [𝒩                    , Sym2.eq_iff, Sum.inr.injEq] at hm
              rcases hz with ⟨hza, hzb⟩ | ⟨_, hza⟩
              · dsimp at hzb; omega
              · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                have hv1 := congrArg Fin.val h1 <;>
                have hv2 := congrArg Fin.val h2 <;>
                dsimp only at hv1 hv2 <;> omega)
          have h2 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Adj
              (Sum.inr ⟨0, by omega⟩) (Sum.inl (t j0)) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨⟨j0, rfl, hp0⟩, fun hm => by simp [Sym2.eq_iff] at hm⟩
          have h3 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable
              (Sum.inl (t j0)) (Sum.inl (t jL)) :=
            hpath_inl (t j0) (t jL) _ (fun _ _ hm => by simp [Sym2.eq_iff] at hm)
          have h4 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Adj
              (Sum.inl (t jL)) (Sum.inr ⟨k - 3, by omega⟩) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨⟨jL, rfl, hpL⟩, fun hm => by simp [Sym2.eq_iff] at hm⟩
          have h5 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable
              (Sum.inr ⟨k - 3, by omega⟩) (Sum.inr b) :=
            hpath_inr ⟨k - 3, by omega⟩ b _ (fun z _ hz hm => by
              simp only [𝒩                    , Sym2.eq_iff, Sum.inr.injEq] at hm
              rcases hz with ⟨hza, hzb⟩ | ⟨hzb, _⟩
              · dsimp at hza; have := b.isLt; omega
              · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                have hv1 := congrArg Fin.val h1 <;>
                have hv2 := congrArg Fin.val h2 <;>
                dsimp only at hv1 hv2 <;> omega)
          exact h1.trans (h2.reachable.trans (h3.trans (h4.reachable.trans h5)))
        rcases hxy with h1 | h2
        · exact hroute i i₂ h1
        · have hr := hroute i₂ i h2
          rw [Sym2.eq_swap] at hr
          exact hr.symm
  -- `K` is 3-regular.
  have hK_cubic : ∀ x : V ⊕ Fin (k - 2), deg K x = 3 := by
    intro x
    rw [deg_eq_card_filter]
    cases x with
    | inl u =>
      -- Partition neighbors of `inl u` into `inl`-neighbors (deg H u) and `inr`-neighbors (1 if terminal, 0 else).
      have hsplit : (𝒢.filter           (fun y : V ⊕ Fin (k - 2) => K.Adj (Sum.inl u) y)).card =
          (𝒢.filter           (fun v : V => H.Adj u v)).card +
          (𝒢.filter           (fun i : Fin (k - 2) => ∃ j : Fin k, t j = u ∧ parent j = i)).card := by
        let A := (𝒢.filter           (fun v : V => H.Adj u v)).image (Sum.inl : V → V ⊕ Fin (k - 2))
        let B := (𝒢.filter           (fun i : Fin (k - 2) => ∃ j : Fin k, t j = u ∧ parent j = i)).image (Sum.inr : Fin (k - 2) → V ⊕ Fin (k - 2))
        have hEq : 𝒢.filter           (fun y : V ⊕ Fin (k - 2) => K.Adj (Sum.inl u) y) = A ∪ B := by
          ext y
          cases y with
          | inl v => simp [A, B, K]
          | inr i => simp [A, B, K]
        have hdisj : Disjoint A B := by
          rw [𝒵                   ]
          intro y hyA hyB
          simp only [A, B, 𝒯               ] at hyA hyB
          rcases hyA with ⟨_, _, rfl⟩
          rcases hyB with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        rw [hEq, 𝒻                             hdisj,
          𝒪                              _ (@Sum.inl_injective V (Fin (k - 2))),
          𝒪                              _ (@Sum.inr_injective V (Fin (k - 2)))]
      rw [hsplit, ← deg_eq_card_filter]
      rcases hH u with hu2 | hu3
      · have huT : u ∈ terminals H := (mem_terminals_iff H u).2 hu2
        let j₀ : Fin k := eT.symm ⟨u, huT⟩
        have htj₀ : t j₀ = u := by simp [t, j₀]
        have hB : 𝒢.filter           (fun i : Fin (k - 2) => ∃ j : Fin k, t j = u ∧ parent j = i) =
            {parent j₀} := by
          ext i
          simp only [𝒜                , 𝒞              , true_and, 𝒥                   ]
          constructor
          · rintro ⟨j, hju, rfl⟩
            have : j = j₀ := ht_inj (hju.trans htj₀.symm)
            rw [this]
          · rintro rfl; exact ⟨j₀, htj₀, rfl⟩
        rw [hu2, hB, 𝒱                    ]
      · have hB : 𝒢.filter           (fun i : Fin (k - 2) => ∃ j : Fin k, t j = u ∧ parent j = i) = ∅ := by
          rw [𝒳                         ]
          rintro i _ ⟨j, rfl, _⟩
          have := ht_mem j; omega
        rw [hu3, hB, 𝓯                ]
    | inr i =>
      -- Partition neighbors of `inr i` into `inl`-neighbors (preimages of `i` under `parent`) and `inr`-neighbors (`i ± 1`).
      have hsplit : (𝒢.filter           (fun y : V ⊕ Fin (k - 2) => K.Adj (Sum.inr i) y)).card =
          (𝒢.filter           (fun j : Fin k => parent j = i)).card +
          (𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val)).card := by
        let A := (𝒢.filter           (fun j : Fin k => parent j = i)).image (fun j : Fin k => (Sum.inl (t j) : V ⊕ Fin (k - 2)))
        let B := (𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val)).image (Sum.inr : Fin (k - 2) → V ⊕ Fin (k - 2))
        have hEq : 𝒢.filter           (fun y : V ⊕ Fin (k - 2) => K.Adj (Sum.inr i) y) = A ∪ B := by
          ext y
          cases y with
          | inl u =>
            simp only [A, B, K, 𝒜                , 𝒞              , true_and, 𝓆               ,
              𝒯               , Sum.inl.injEq, Sum.inr_ne_inl, and_false, exists_false, or_false]
            tauto
          | inr i₂ =>
            simp only [A, B, K, 𝒜                , 𝒞              , true_and, 𝓆               ,
              𝒯               , Sum.inl_ne_inr, and_false, exists_false, false_or, Sum.inr.injEq,
              exists_eq_right]
        have hdisj : Disjoint A B := by
          rw [𝒵                   ]
          intro y hyA hyB
          simp only [A, B, 𝒯               ] at hyA hyB
          rcases hyA with ⟨_, _, rfl⟩
          rcases hyB with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        have hinjA : 𝓎                  (fun j : Fin k => (Sum.inl (t j) : V ⊕ Fin (k - 2))) :=
          Sum.inl_injective.comp ht_inj
        rw [hEq, 𝒻                             hdisj,
          𝒪                              _ hinjA,
          𝒪                              _ Sum.inr_injective]
      rw [hsplit]
      by_cases hkeq3 : k = 3
      · -- `k = 3`: `i = 0`, all 3 terminals map to `0`, 0 internal neighbors!
        have hA : (𝒢.filter           (fun j : Fin k => parent j = i)).card = 3 := by
          have hall : 𝒢.filter           (fun j : Fin k => parent j = i) = 𝒢           := by
            ext j; simp only [𝒜                , 𝒞              , true_and, iff_true]
            apply Fin.ext; dsimp [parent]; split_ifs <;> omega
          rw [hall, 𝓙               , 𝓮               ]; omega
        have hB : (𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val)).card = 0 := by
          rw [𝒽                  , 𝒳                         ]
          intro i₂ _; omega
        omega
      · -- `k ≥ 4`: 3 cases for `i.val = 0`, `i.val = k - 3`, or `0 < i.val < k - 3`.
        have hi_lt := i.isLt
        by_cases hi0 : i.val = 0
        · have hA : 𝒢.filter           (fun j : Fin k => parent j = i) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext j; have hj_lt := j.isLt
            simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
              𝒥                   , Fin.ext_iff, parent]
            split_ifs <;> dsimp only <;> omega
          have hB : 𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val) = {⟨1, by omega⟩} := by
            ext i₂; simp only [𝒜                , 𝒞              , true_and, 𝒥                   , Fin.ext_iff]
            omega
          rw [hA, hB, 𝓁                (by intro h; have := congrArg Fin.val h; dsimp at this; omega), 𝒱                    ]
        · by_cases hiL : i.val = k - 3
          · have hA : 𝒢.filter           (fun j : Fin k => parent j = i) = {⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} := by
              ext j; have hj_lt := j.isLt
              simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
                𝒥                   , Fin.ext_iff, parent]
              split_ifs <;> dsimp only <;> omega
            have hB : 𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val) = {⟨k - 4, by omega⟩} := by
              ext i₂; simp only [𝒜                , 𝒞              , true_and, 𝒥                   , Fin.ext_iff]
              omega
            rw [hA, hB, 𝓁                (by intro h; have := congrArg Fin.val h; dsimp at this; omega), 𝒱                    ]
          · have hA : 𝒢.filter           (fun j : Fin k => parent j = i) = {⟨i.val + 1, by omega⟩} := by
              ext j; have hj_lt := j.isLt
              simp only [𝒜                , 𝒞              , true_and, 𝒥                   , Fin.ext_iff, parent]
              split_ifs <;> dsimp only <;> omega
            have hB : 𝒢.filter           (fun i₂ : Fin (k - 2) => i.val + 1 = i₂.val ∨ i₂.val + 1 = i.val) =
                {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
              ext i₂; simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
                𝒥                   , Fin.ext_iff]
              omega
            rw [hA, hB, 𝒱                    , 𝓁                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  -- Pick any edge of `K` (e.g. `inl (t 0) ~ inr (parent 0)`) and apply Schonberger!
  have heK : K.Adj (Sum.inl (t ⟨0, by omega⟩)) (Sum.inr (parent ⟨0, by omega⟩)) :=
    ⟨⟨0, by omega⟩, rfl, rfl⟩
  rcases schonberger K hK_br hK_cubic heK with ⟨P, hPK, hPdeg, _⟩
  let N : SimpleGraph V :=
    { Adj := fun u v => P.Adj (Sum.inl u) (Sum.inl v)
      symm := ⟨fun u v h => h.symm⟩
      loopless := ⟨fun u h => P.loopless.irrefl (Sum.inl u) h⟩ }
  have hNH : N ≤ H := fun u v h => hPK h
  have hN_le1 : ∀ v : V, deg N v ≤ 1 := by
    intro v
    rw [deg_eq_card_filter]
    have h1 := hPdeg (Sum.inl v)
    rw [deg_eq_card_filter] at h1
    have hsub : (𝒢.filter           (fun w : V => N.Adj v w)).image Sum.inl ⊆
        𝒢.filter           (fun y : V ⊕ Fin (k - 2) => P.Adj (Sum.inl v) y) := by
      intro y hy
      simp only [𝒯               , 𝒜                , 𝒞              , true_and] at hy ⊢
      rcases hy with ⟨w, hw, rfl⟩
      exact hw
    have hc := 𝓀                   hsub
    rw [𝒪                              _ Sum.inl_injective, h1] at hc
    exact hc
  have hN_deg3 : ∀ v : V, deg H v = 3 → deg N v = 1 := by
    intro v hv3
    rcases deg_eq_one_exists_unique P (hPdeg (Sum.inl v)) with ⟨y, hPy, _⟩
    cases y with
    | inl w =>
      have hpos : 1 ≤ deg N v := by
        rw [deg_eq_card_filter]
        exact 𝒦.2               ⟨w, 𝒜.2                 ⟨𝒞               _, hPy⟩⟩
      have := hN_le1 v; omega
    | inr i =>
      rcases hPK hPy with ⟨j, rfl, _⟩
      have := ht_mem j; omega
  -- Count terminals exposed by `N`: each exposed terminal matches to a DISTINCT vertex in `Fin (k - 2)`,
  -- so at most `k - 2 < k` terminals are exposed; hence at least 1 terminal is covered by `N`!
  have hex_term : ∃ s ∈ terminals H, deg N s = 1 := by
    by_contra hnone
    push Not at hnone
    have hmap : ∀ j : Fin k, ∃ i : Fin (k - 2), P.Adj (Sum.inl (t j)) (Sum.inr i) := by
      intro j
      rcases deg_eq_one_exists_unique P (hPdeg (Sum.inl (t j))) with ⟨y, hPy, _⟩
      cases y with
      | inl w =>
        have hpos : 1 ≤ deg N (t j) := by
          rw [deg_eq_card_filter]
          exact 𝒦.2               ⟨w, 𝒜.2                 ⟨𝒞               _, hPy⟩⟩
        have hle := hN_le1 (t j)
        exact False.elim (hnone (t j) (eT j).2 (by omega))
      | inr i => exact ⟨i, hPy⟩
    choose f hf using hmap
    have hfinj : 𝓎                  f := by
      intro j₁ j₂ hfeq
      have hP1 := hf j₁
      have hP2 := hf j₂
      rw [hfeq] at hP1
      have huniq := (deg_le_one_iff P).1 (fun x => le_of_eq (hPdeg x))
      have heq := huniq (Sum.inr (f j₂)) (Sum.inl (t j₁)) (Sum.inl (t j₂)) hP1.symm hP2.symm
      exact ht_inj (Sum.inl.inj heq)
    have hcard_le := 𝓽                            f hfinj
    simp only [𝓮               ] at hcard_le
    omega
  exact ⟨N, hNH, hN_le1, hN_deg3, hex_term⟩

/-- Base case `k = 2` of Theorem 1.3: every connected bridgeless `{2, 3}`-graph with 2 terminals
has a perfect matching whose complement puts both terminals in the same component. -/
private lemma thm_1_3_base_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) (hbr : IsBridgeless H) (hH : IsTwoThree H)
    (hk : (terminals H).card = 2) :
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = 0 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  classical
  rcases 𝓬.1                  hk with ⟨s, t, hst, hterm_eq⟩
  have hs_deg : deg H s = 2 := (mem_terminals_iff H s).1 (hterm_eq ▸ 𝓚                      s {t})
  have ht_deg : deg H t = 2 := (mem_terminals_iff H t).1 (hterm_eq ▸ 𝓉                        (𝓃                         t))
  -- Build simple bridgeless cubic graph `K` on `V ⊕ Fin 4` (`K_4 - (0, 1)` attached to `s, t`).
  let K : SimpleGraph (V ⊕ Fin 4) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | Sum.inl u, Sum.inr i => (u = s ∧ i = 0) ∨ (u = t ∧ i = 1)
        | Sum.inr i, Sum.inl u => (u = s ∧ i = 0) ∨ (u = t ∧ i = 1)
        | Sum.inr i, Sum.inr j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · exact ⟨h.1.symm, fun ⟨h1, h2⟩ => h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => h.2.1 ⟨h2, h1⟩⟩⟩
      loopless := ⟨fun x h => by
        cases x <;> simp only at h
        · exact H.loopless.irrefl _ h
        · exact h.1 rfl⟩ }
  have hpath_inl : ∀ (u v : V) (S : Set (Sym2 (V ⊕ Fin 4))),
      (∀ x y : V, s(Sum.inl x, Sum.inl y) ∉ S) →
      (K.deleteEdges S).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v S hS
    rcases hconn u v with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab w' ih =>
      have hstep : (K.deleteEdges S).Adj (Sum.inl a) (Sum.inl b) :=
        SimpleGraph.deleteEdges_adj.2 ⟨hab, hS a b⟩
      exact hstep.reachable.trans ih
  have hK_br : IsBridgeless K := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases hbr u v hxy with ⟨w⟩
        have hlift : ∀ {a b : V}, (H.deleteEdges {s(u, v)}).Walk a b →
            (K.deleteEdges {s(Sum.inl u, Sum.inl v)}).Reachable (Sum.inl a) (Sum.inl b) := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            rw [SimpleGraph.deleteEdges_adj] at hab
            have hstep : (K.deleteEdges {s(Sum.inl u, Sum.inl v)}).Adj (Sum.inl a) (Sum.inl b) := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hab.1, fun hm => ?_⟩
              simp only [𝒩                    , Sym2.eq_iff, Sum.inl.injEq] at hm
              apply hab.2; simp only [𝒩                    , Sym2.eq_iff]; exact hm
            exact hstep.reachable.trans ih
        exact hlift w
      | inr i =>
        rcases hxy with ⟨hu, hi⟩ | ⟨hu, hi⟩
        · rw [hu, hi]
          have h1 := hpath_inl s t {s(Sum.inl s, Sum.inr 0)} (fun _ _ hm => by simp [Sym2.eq_iff] at hm)
          have h2 : (K.deleteEdges {s(Sum.inl s, Sum.inr 0)}).Adj (Sum.inl t) (Sum.inr 1) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inr ⟨rfl, rfl⟩, fun hm => by simp [Sym2.eq_iff, hst.symm] at hm⟩
          have h3 : (K.deleteEdges {s(Sum.inl s, Sum.inr 0)}).Adj (Sum.inr 1) (Sum.inr 2) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨by simp [K], fun hm => by simp at hm⟩
          have h4 : (K.deleteEdges {s(Sum.inl s, Sum.inr 0)}).Adj (Sum.inr 2) (Sum.inr 0) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨by simp [K], fun hm => by simp at hm⟩
          exact h1.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))
        · rw [hu, hi]
          have h1 := hpath_inl t s {s(Sum.inl t, Sum.inr 1)} (fun _ _ hm => by simp at hm)
          have h2 : (K.deleteEdges {s(Sum.inl t, Sum.inr 1)}).Adj (Sum.inl s) (Sum.inr 0) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inl ⟨rfl, rfl⟩, fun hm => by simp [hst] at hm⟩
          have h3 : (K.deleteEdges {s(Sum.inl t, Sum.inr 1)}).Adj (Sum.inr 0) (Sum.inr 2) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨by simp [K], fun hm => by simp at hm⟩
          have h4 : (K.deleteEdges {s(Sum.inl t, Sum.inr 1)}).Adj (Sum.inr 2) (Sum.inr 1) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨by simp [K], fun hm => by simp at hm⟩
          exact h1.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))
    | inr i =>
      cases y with
      | inl u =>
        -- Symmetric via `Sym2.eq_swap`.
        rcases hxy with ⟨hu, hi⟩ | ⟨hu, hi⟩
        · rw [hu, hi]
          have h1 := hpath_inl s t {s(Sum.inr 0, Sum.inl s)} (fun _ _ hm => by simp at hm)
          have h2 : (K.deleteEdges {s(Sum.inr 0, Sum.inl s)}).Adj (Sum.inl t) (Sum.inr 1) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inr ⟨rfl, rfl⟩, fun hm => by simp [hst.symm] at hm⟩
          have h3 : (K.deleteEdges {s(Sum.inr 0, Sum.inl s)}).Adj (Sum.inr 1) (Sum.inr 2) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨by simp [K], fun hm => by simp at hm⟩
          have h4 : (K.deleteEdges {s(Sum.inr 0, Sum.inl s)}).Adj (Sum.inr 2) (Sum.inr 0) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨by simp [K], fun hm => by simp at hm⟩
          exact (h1.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))).symm
        · rw [hu, hi]
          have h1 := hpath_inl t s {s(Sum.inr 1, Sum.inl t)} (fun _ _ hm => by simp at hm)
          have h2 : (K.deleteEdges {s(Sum.inr 1, Sum.inl t)}).Adj (Sum.inl s) (Sum.inr 0) := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inl ⟨rfl, rfl⟩, fun hm => by simp [hst] at hm⟩
          have h3 : (K.deleteEdges {s(Sum.inr 1, Sum.inl t)}).Adj (Sum.inr 0) (Sum.inr 2) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨by simp [K], fun hm => by simp at hm⟩
          have h4 : (K.deleteEdges {s(Sum.inr 1, Sum.inl t)}).Adj (Sum.inr 2) (Sum.inr 1) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨by simp [K], fun hm => by simp at hm⟩
          exact (h1.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))).symm
      | inr j =>
        -- Every edge of `K_4 - (0, 1)` lies on triangle `0-2-3` or `1-2-3`.
        have htri : ∀ a b c : Fin 4,
            K.Adj (Sum.inr a) (Sum.inr c) → K.Adj (Sum.inr c) (Sum.inr b) →
            c ≠ a → c ≠ b →
            (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Reachable (Sum.inr a) (Sum.inr b) := by
          intro a b c hac hcb hca hcb_ne
          have h1 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Adj (Sum.inr a) (Sum.inr c) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨hac, fun hm => ?_⟩
            simp only [𝒩                    , Sym2.eq_iff, Sum.inr.injEq] at hm
            rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hcb_ne h2
            · exact hca h2
          have h2 : (K.deleteEdges {s(Sum.inr a, Sum.inr b)}).Adj (Sum.inr c) (Sum.inr b) := by
            rw [SimpleGraph.deleteEdges_adj]; refine ⟨hcb, fun hm => ?_⟩
            simp only [𝒩                    , Sym2.eq_iff, Sum.inr.injEq] at hm
            rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hca h1
            · exact hcb_ne h1
          exact h1.reachable.trans h2.reachable
        fin_cases i <;> fin_cases j <;> simp [K] at hxy
        · exact htri 0 2 3 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 0 3 2 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 1 2 3 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 1 3 2 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 2 0 3 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 2 1 3 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 2 3 0 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 3 0 2 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 3 1 2 (by simp [K]) (by simp [K]) (by decide) (by decide)
        · exact htri 3 2 0 (by simp [K]) (by simp [K]) (by decide) (by decide)
  have hK_cubic : ∀ x : V ⊕ Fin 4, deg K x = 3 := by
    intro x
    rw [deg_eq_card_filter]
    cases x with
    | inl u =>
      have hsplit : (𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inl u) y)).card =
          (𝒢.filter           (fun v : V => H.Adj u v)).card +
          (𝒢.filter           (fun i : Fin 4 => (u = s ∧ i = 0) ∨ (u = t ∧ i = 1))).card := by
        let A := (𝒢.filter           (fun v : V => H.Adj u v)).image (Sum.inl : V → V ⊕ Fin 4)
        let B := (𝒢.filter           (fun i : Fin 4 => (u = s ∧ i = 0) ∨ (u = t ∧ i = 1))).image (Sum.inr : Fin 4 → V ⊕ Fin 4)
        have hEq : 𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inl u) y) = A ∪ B := by
          ext y; cases y <;> simp [A, B, K]
        have hdisj : Disjoint A B := by
          rw [𝒵                   ]; intro y hA hB
          simp only [A, B, 𝒯               ] at hA hB
          rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
        rw [hEq, 𝒻                             hdisj,
          𝒪                              _ (@Sum.inl_injective V (Fin 4)),
          𝒪                              _ (@Sum.inr_injective V (Fin 4))]
      rw [hsplit, ← deg_eq_card_filter]
      by_cases hus : u = s
      · rw [hus]
        have hB : 𝒢.filter           (fun i : Fin 4 => (s = s ∧ i = 0) ∨ (s = t ∧ i = 1)) = {0} := by
          ext i; simp [hst]
        rw [hs_deg, hB, 𝒱                    ]
      · by_cases hut : u = t
        · rw [hut]
          have hB : 𝒢.filter           (fun i : Fin 4 => (t = s ∧ i = 0) ∨ (t = t ∧ i = 1)) = {1} := by
            ext i; simp [hst.symm]
          rw [ht_deg, hB, 𝒱                    ]
        · have hu3 : deg H u = 3 := (hH u).resolve_left fun h2 => by
            have hm : u ∈ ({s, t} : Finset V) := hterm_eq ▸ (mem_terminals_iff H u).2 h2
            simp only [𝒬                , 𝒥                   ] at hm
            rcases hm with rfl | rfl
            · exact hus rfl
            · exact hut rfl
          have hB : 𝒢.filter           (fun i : Fin 4 => (u = s ∧ i = 0) ∨ (u = t ∧ i = 1)) = ∅ := by
            ext i; simp [hus, hut]
          rw [hu3, hB, 𝓯                ]
    | inr i =>
      fin_cases i <;> dsimp only
      · have hEq : 𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 0) y) =
            {Sum.inl s, Sum.inr 2, Sum.inr 3} := by
          ext y; cases y with
          | inl u => simp [K]
          | inr j => fin_cases j <;> simp [K]
        change (𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 0) y)).card = 3
        rw [hEq, 𝒷                            (by simp), 𝓁                (by intro h; injection h with h'; exact absurd h' (by decide))]
      · have hEq : 𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 1) y) =
            {Sum.inl t, Sum.inr 2, Sum.inr 3} := by
          ext y; cases y with
          | inl u => simp [K]
          | inr j => fin_cases j <;> simp [K]
        change (𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 1) y)).card = 3
        rw [hEq, 𝒷                            (by simp), 𝓁                (by intro h; injection h with h'; exact absurd h' (by decide))]
      · have hEq : 𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 2) y) =
            {Sum.inr 0, Sum.inr 1, Sum.inr 3} := by
          ext y; cases y with
          | inl u => simp [K]
          | inr j => fin_cases j <;> simp [K]
        change (𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 2) y)).card = 3
        rw [hEq, 𝒷                            (by simp), 𝓁                (by intro h; injection h with h'; exact absurd h' (by decide))]
      · have hEq : 𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 3) y) =
            {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
          ext y; cases y with
          | inl u => simp [K]
          | inr j => fin_cases j <;> simp [K]
        change (𝒢.filter           (fun y : V ⊕ Fin 4 => K.Adj (Sum.inr 3) y)).card = 3
        rw [hEq, 𝒷                            (by simp), 𝓁                (by intro h; injection h with h'; exact absurd h' (by decide))]
  -- Apply Schonberger to `K` containing an `H`-edge incident to `s`.
  rcases deg_eq_two_exists_pair H hs_deg with ⟨u₀, _, _, hu₀_iff⟩
  have hsu₀ : H.Adj s u₀ := (hu₀_iff u₀).2 (Or.inl rfl)
  rcases schonberger K hK_br hK_cubic (u₀ := Sum.inl s) (v₀ := Sum.inl u₀) hsu₀ with ⟨P, hPK, hPdeg, hPsu₀⟩
  have hP_uniq := (deg_le_one_iff P).1 (fun x => le_of_eq (hPdeg x))
  have hnot_s0 : ¬ P.Adj (Sum.inl s) (Sum.inr 0) := fun h =>
    Sum.inl_ne_inr (hP_uniq (Sum.inl s) (Sum.inl u₀) (Sum.inr 0) hPsu₀ h)
  -- Deduce `¬ P.Adj (Sum.inl t) (Sum.inr 1)` by matching inside `{0, 1, 2, 3}`.
  have hnot_t1 : ¬ P.Adj (Sum.inl t) (Sum.inr 1) := by
    intro hPt1
    rcases deg_eq_one_exists_unique P (hPdeg (Sum.inr 0)) with ⟨y0, hPy0, _⟩
    cases y0 with
    | inl u =>
      rcases hPK hPy0 with ⟨rfl, _⟩ | ⟨_, h01⟩
      · exact hnot_s0 hPy0.symm
      · exact absurd h01 (by decide)
    | inr j0 =>
      have hj0K := hPK hPy0
      rcases deg_eq_one_exists_unique P (hPdeg (Sum.inr 2)) with ⟨y2, hPy2, _⟩
      rcases deg_eq_one_exists_unique P (hPdeg (Sum.inr 3)) with ⟨y3, hPy3, _⟩
      fin_cases j0
      · exact hj0K.1 rfl
      · exact hj0K.2.1 ⟨rfl, rfl⟩
      · -- `0` matched to `2`; where does `3` go? Not `0`, not `2`, not `1` (matched to `t`)!
        cases y3 with
        | inl u => rcases hPK hPy3 with ⟨_, h30⟩ | ⟨_, h31⟩ <;> exact absurd (by assumption) (by decide)
        | inr j3 =>
          have hj3K := hPK hPy3
          fin_cases j3
          · have hne := hP_uniq (Sum.inr 0) (Sum.inr 2) (Sum.inr 3) hPy0 hPy3.symm
            injection hne with h'; exact absurd h' (by decide)
          · exact Sum.inl_ne_inr (hP_uniq (Sum.inr 1) (Sum.inl t) (Sum.inr 3) hPt1.symm hPy3.symm)
          · have hne := hP_uniq (Sum.inr 2) (Sum.inr 0) (Sum.inr 3) hPy0.symm hPy3.symm
            injection hne with h'; exact absurd h' (by decide)
          · exact hj3K.1 rfl
      · -- `0` matched to `3`; where does `2` go?
        cases y2 with
        | inl u => rcases hPK hPy2 with ⟨_, h20⟩ | ⟨_, h21⟩ <;> exact absurd (by assumption) (by decide)
        | inr j2 =>
          have hj2K := hPK hPy2
          fin_cases j2
          · have hne := hP_uniq (Sum.inr 0) (Sum.inr 3) (Sum.inr 2) hPy0 hPy2.symm
            injection hne with h'; exact absurd h' (by decide)
          · exact Sum.inl_ne_inr (hP_uniq (Sum.inr 1) (Sum.inl t) (Sum.inr 2) hPt1.symm hPy2.symm)
          · exact hj2K.1 rfl
          · have hne := hP_uniq (Sum.inr 3) (Sum.inr 0) (Sum.inr 2) hPy0.symm hPy2.symm
            injection hne with h'; exact absurd h' (by decide)
  -- Restrict `P` to `V`: perfect matching `M ≤ H`!
  let M : SimpleGraph V :=
    { Adj := fun u v => P.Adj (Sum.inl u) (Sum.inl v)
      symm := ⟨fun u v h => h.symm⟩
      loopless := ⟨fun u h => P.loopless.irrefl (Sum.inl u) h⟩ }
  have hM_deg1 : ∀ v : V, deg M v = 1 := by
    intro v
    rcases deg_eq_one_exists_unique P (hPdeg (Sum.inl v)) with ⟨y, hPy, hy_uniq⟩
    cases y with
    | inl w =>
      rw [deg_eq_card_filter]
      have hEq : 𝒢.filter           (fun z : V => M.Adj v z) = {w} := by
        ext z
        simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
        exact ⟨fun h => Sum.inl.inj (hy_uniq (Sum.inl z) h), fun h => h ▸ hPy⟩
      rw [hEq, 𝒱                    ]
    | inr i =>
      rcases hPK hPy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnot_s0 hPy)
      · exact False.elim (hnot_t1 hPy)
  have hexp0 : (exposed M).card = 0 := by
    rw [𝒽                  , 𝔈                                ]
    intro v hv
    have := (mem_exposed_iff M v).1 hv
    have := hM_deg1 v
    omega
  -- By Lemma 3.1 parity on `L = (H \ M).connectedComponentMk s`, `t ∈ L.supp`!
  let L := (H \ M).connectedComponentMk s
  have hL_all : ∀ u ∈ terminals H, u ∈ L.supp := by
    have hhand := component_handshaking H M hH (fun _ _ h => hPK h) (fun v => le_of_eq (hM_deg1 v)) L
    dsimp only at hhand
    set S_L : Finset V := 𝒢.filter           (fun v : V => v ∈ L.supp)
    have hz0 : (S_L.filter (fun v : V => deg M v = 0)).card = 0 := by
      rw [𝒽                  , 𝒳                         ]
      intro v _; have := hM_deg1 v; omega
    have hs_in : s ∈ S_L.filter (fun v : V => deg H v = 2) := by
      simp [S_L, L, hs_deg]
    have ht_ge1 : 1 ≤ (S_L.filter (fun v : V => deg H v = 2)).card := 𝒦.2               ⟨s, hs_in⟩
    have ht_sub : S_L.filter (fun v : V => deg H v = 2) ⊆ terminals H := by
      intro v hv; exact (mem_terminals_iff H v).2 (𝒜.1                 hv).2
    have ht_le2 : (S_L.filter (fun v : V => deg H v = 2)).card ≤ 2 :=
      le_trans (𝓀                   ht_sub) (le_of_eq hk)
    have ht_eq2 : (S_L.filter (fun v : V => deg H v = 2)).card = 2 := by omega
    have hEqT : S_L.filter (fun v : V => deg H v = 2) = terminals H :=
      𝓑                              ht_sub (by omega)
    intro u hu
    rw [← hEqT] at hu
    exact (𝒜.1                 (𝒜.1                 hu).1).2
  exact ⟨M, fun _ _ h => hPK h, fun v => le_of_eq (hM_deg1 v), hexp0, L, hL_all⟩


/-- Helper: map a walk under a function `f : V → V'` that sends every `H`-edge either to equality
or to an `H'`-edge, avoiding deleted edges in `S'`. -/
private lemma walk_collapse_reachable {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}
    (f : V → V') (hf : ∀ a b : V, H.Adj a b → f a = f b ∨ H'.Adj (f a) (f b))
    {u v : V} (h : H.Reachable u v) : H'.Reachable (f u) (f v) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

/-- Helper: in a connected `{2, 3}`-graph `H`, if `A` is a subset with no boundary edges (`A` closed under `H.Adj`),
and `A` is nonempty, then `A = Finset.univ`. -/
private lemma eq_univ_of_closed_adj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) (A : Finset V) (hne : A.Nonempty)
    (hclosed : ∀ u ∈ A, ∀ v : V, H.Adj u v → v ∈ A) :
    A = 𝒢           := by
  rcases hne with ⟨u₀, hu₀⟩
  ext v
  simp only [𝒞              , iff_true]
  rcases hconn u₀ v with ⟨w⟩
  have haux : ∀ {a b : V} (q : H.Walk a b), a ∈ A → b ∈ A := by
    intro a b q
    induction q with
    | nil => intro ha; exact ha
    | @cons a c b hac _ ih => intro ha; exact ih (hclosed a ha c hac)
  exact haux w hu₀

/-- Target specification for Theorem 1.3 at parameter `k`. -/
private def Thm13Spec (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  H.Connected → IsBridgeless H → IsTwoThree H → (terminals H).card = k →
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = k - 2 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp

/-- Theorem 1.3 Reduction 1: two adjacent terminals. -/
private lemma thm_1_3_red1 (k_pred : ℕ) (hk_pred_ge2 : 2 ≤ k_pred)
    (ih_k : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (H' : SimpleGraph V'), Thm13Spec k_pred V' H')
    (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hconn : H.Connected) (hbr : IsBridgeless H) (hH : IsTwoThree H)
    (hterm : (terminals H).card = k_pred + 1)
    (hadj_t : ∃ u v : V, u ∈ terminals H ∧ v ∈ terminals H ∧ H.Adj u v) :
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = k_pred + 1 - 2 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  classical
  rcases hadj_t with ⟨u, v, huT, hvT, huv⟩
  have huv_ne : u ≠ v := huv.ne
  have hu2 : deg H u = 2 := (mem_terminals_iff H u).1 huT
  have hv2 : deg H v = 2 := (mem_terminals_iff H v).1 hvT
  rcases deg_eq_two_exists_pair H hu2 with ⟨u1, u2, hu12, hu_iff⟩
  have hv_in_u : v = u1 ∨ v = u2 := (hu_iff v).1 huv
  obtain ⟨x, hx_def⟩ : ∃ x : V, x = if v = u1 then u2 else u1 := ⟨_, rfl⟩
  have hxv : x ≠ v := by
    rw [hx_def]; split_ifs with h
    · intro heq; exact hu12 (h.symm.trans heq.symm)
    · intro heq; exact hu12 (heq.trans (hv_in_u.resolve_left h))
  have hux : H.Adj u x := by
    rw [hu_iff, hx_def]; split_ifs <;> simp
  have hu_nbrs : ∀ w : V, H.Adj u w ↔ w = v ∨ w = x := by
    intro w; rw [hu_iff, hx_def]
    split_ifs with h
    · rw [h]
    · rw [hv_in_u.resolve_left h]; exact or_comm
  rcases deg_eq_two_exists_pair H hv2 with ⟨v1, v2, hv12, hv_iff⟩
  have hu_in_v : u = v1 ∨ u = v2 := (hv_iff u).1 huv.symm
  obtain ⟨y, hy_def⟩ : ∃ y : V, y = if u = v1 then v2 else v1 := ⟨_, rfl⟩
  have hyu : y ≠ u := by
    rw [hy_def]; split_ifs with h
    · intro heq; exact hv12 (h.symm.trans heq.symm)
    · intro heq; exact hv12 (heq.trans (hu_in_v.resolve_left h))
  have hvy : H.Adj v y := by
    rw [hv_iff, hy_def]; split_ifs <;> simp
  have hv_nbrs : ∀ w : V, H.Adj v w ↔ w = u ∨ w = y := by
    intro w; rw [hv_iff, hy_def]
    split_ifs with h
    · rw [h]
    · rw [hu_in_v.resolve_left h]; exact or_comm
  by_cases hxy : x = y
  · -- Triangle `u - v - x`: either `H = C_3` (`deg x = 2`) or `x`'s 3rd edge is a bridge!
    subst hxy
    have hxu : H.Adj x u := hux.symm
    have hxv_adj : H.Adj x v := hvy.symm
    rcases hH x with hx2 | hx3
    · -- `deg H x = 2`: `{u, v, x}` is closed, so `V = {u, v, x}` and `M = edge u v` works!
      have hx_nbrs : ∀ w : V, H.Adj x w ↔ w = u ∨ w = v := by
        rcases deg_eq_two_exists_pair H hx2 with ⟨a, b, hab, hab_iff⟩
        have ha : u = a ∨ u = b := (hab_iff u).1 hxu
        have hb : v = a ∨ v = b := (hab_iff v).1 hxv_adj
        intro w; rw [hab_iff]
        rcases ha with rfl | rfl <;> rcases hb with h1 | h1
        · exact False.elim (huv_ne h1.symm)
        · rw [h1]
        · rw [h1]; tauto
        · exact False.elim (huv_ne h1.symm)
      have hVeq : ({u, v, x} : Finset V) = 𝒢           := by
        apply eq_univ_of_closed_adj H hconn _ ⟨u, by simp⟩
        intro a ha b hab
        simp only [𝒬                , 𝒥                   ] at ha ⊢
        rcases ha with rfl | rfl | rfl
        · rcases (hu_nbrs b).1 hab with rfl | rfl <;> simp
        · rcases (hv_nbrs b).1 hab with rfl | rfl <;> simp
        · rcases (hx_nbrs b).1 hab with rfl | rfl <;> simp
      have hterm_all : terminals H = 𝒢           := by
        ext w
        simp only [mem_terminals_iff, 𝒞              , iff_true]
        have hw : w ∈ ({u, v, x} : Finset V) := hVeq.symm ▸ 𝒞               w
        simp only [𝒬                , 𝒥                   ] at hw
        rcases hw with rfl | rfl | rfl
        · exact hu2
        · exact hv2
        · exact hx2
      have hk_eq3 : k_pred + 1 = 3 := by
        rw [← hterm, hterm_all, ← hVeq,
          𝒷                            (by simp [huv_ne, hyu.symm]),
          𝓁                hxv.symm]
      let M : SimpleGraph V := SimpleGraph.edge u v
      have hMH : M ≤ H := by
        intro a b hab
        simp only [M, SimpleGraph.edge_adj] at hab
        rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
      have hM_deg : ∀ w : V, deg M w = if w = x then 0 else 1 := by
        intro w
        rw [deg_eq_card_filter]
        have hw : w ∈ ({u, v, x} : Finset V) := hVeq.symm ▸ 𝒞               w
        simp only [𝒬                , 𝒥                   ] at hw
        rcases hw with hwu | hwv | hwx
        · rw [hwu]
          have hne : u ≠ x := hyu.symm
          simp only [hne, ↓reduceIte]
          have hF : 𝒢.filter           (fun z : V => M.Adj u z) = {v} := by
            ext z; simp [M, SimpleGraph.edge_adj, huv_ne, eq_comm]; intro h1 h2; exact huv_ne (h2.trans h1.symm)
          rw [hF, 𝒱                    ]
        · rw [hwv]
          have hne : v ≠ x := hxv.symm
          simp only [hne, ↓reduceIte]
          have hF : 𝒢.filter           (fun z : V => M.Adj v z) = {u} := by
            ext z; simp [M, SimpleGraph.edge_adj, huv_ne.symm, eq_comm]; intro h1 h2; exact huv_ne (h1.trans h2.symm)
          rw [hF, 𝒱                    ]
        · rw [hwx]
          simp only [↓reduceIte]
          rw [𝒽                  , 𝒳                         ]
          intro z _ hz
          simp only [M, SimpleGraph.edge_adj] at hz
          rcases hz.1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hyu h1
          · exact hxv h1
      refine ⟨M, hMH, fun w => by rw [hM_deg w]; split_ifs <;> omega, ?_,
        (H \ M).connectedComponentMk x, ?_⟩
      · have hexp_eq : exposed M = {x} := by
          ext w; simp [mem_exposed_iff, hM_deg]
        rw [hexp_eq, 𝒱                    ]; omega
      · intro w _
        have hw : w ∈ ({u, v, x} : Finset V) := hVeq.symm ▸ 𝒞               w
        simp only [𝒬                , 𝒥                   ] at hw
        have hHM_xu : (H \ M).Adj x u := ⟨hxu, by simp [M, SimpleGraph.edge_adj, hyu, hxv]⟩
        have hHM_xv : (H \ M).Adj x v := ⟨hxv_adj, by simp [M, SimpleGraph.edge_adj, hyu, hxv]⟩
        rcases hw with rfl | rfl | rfl
        · exact SimpleGraph.ConnectedComponent.sound hHM_xu.reachable.symm
        · exact SimpleGraph.ConnectedComponent.sound hHM_xv.reachable.symm
        · rfl
    · -- `deg H x = 3`: cut of `{u, v, x}` has size 1 -> contradicts bridgelessness!
      exfalso
      rcases deg_eq_three_third_nbr H hx3 huv_ne hxu hxv_adj with ⟨z, hzu, hzv, hx_nbrs⟩
      have hzx : z ≠ x := fun h => H.loopless.irrefl x (h ▸ (hx_nbrs z).2 (Or.inr (Or.inr rfl)))
      let A : Finset V := {u, v, x}
      have hcut1 : ((A ×ˢ Aᶜ).filter (fun p : V × V => H.Adj p.1 p.2)) = {(x, z)} := by
        ext ⟨a, b⟩
        simp only [A, 𝒜                , 𝒾                 , 𝒬                ,
          𝒥                   , 𝓂               , Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          push Not at hb
          rcases ha with rfl | rfl | rfl
          · rcases (hu_nbrs b).1 hab with rfl | rfl
            · exact False.elim (hb.2.1 rfl)
            · exact False.elim (hb.2.2 rfl)
          · rcases (hv_nbrs b).1 hab with rfl | rfl
            · exact False.elim (hb.1 rfl)
            · exact False.elim (hb.2.2 rfl)
          · rcases (hx_nbrs b).1 hab with rfl | rfl | rfl
            · exact False.elim (hb.1 rfl)
            · exact False.elim (hb.2.1 rfl)
            · exact ⟨rfl, rfl⟩
        · rintro ⟨hax, hbz⟩
          rw [hax, hbz]
          exact ⟨⟨Or.inr (Or.inr rfl), by simp [hzu, hzv, hzx]⟩,
            (hx_nbrs z).2 (Or.inr (Or.inr rfl))⟩
      have hcard1 : ((A ×ˢ Aᶜ).filter (fun p : V × V => H.Adj p.1 p.2)).card = 1 := by
        rw [hcut1, 𝒱                    ]
      exact not_cut_card_eq_one_of_isBridgeless H hbr A hcard1
  · -- `x ≠ y`: contract `{u, v}` into `u` on `V' = {w : V // w ≠ v}`!
    have hxv_ne : x ≠ v := hxv
    have hyv_ne : y ≠ v := fun h => H.loopless.irrefl v (h ▸ hvy)
    have hnot_uy : ¬ H.Adj u y := by
      intro huy
      rcases (hu_nbrs y).1 huy with h1 | h2
      · exact hyv_ne h1
      · exact hxy h2.symm
    have hnot_vx : ¬ H.Adj v x := by
      intro hvx
      rcases (hv_nbrs x).1 hvx with h1 | h2
      · exact H.loopless.irrefl u (h1 ▸ hux)
      · exact hxy h2
    let V' := {w : V // w ≠ v}
    let H₁ : SimpleGraph V' :=
      { Adj := fun a b => H.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = u)
        symm := ⟨fun a b h => by
          rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact H.loopless.irrefl a.1 h1
          · exact hyu (h2.symm.trans h1)
          · exact hyu (h1.symm.trans h2)⟩ }
    let collapse : V → V' := fun w => if h : w = v then ⟨u, huv_ne⟩ else ⟨w, h⟩
    have hcol_adj : ∀ a b : V, H.Adj a b →
        collapse a = collapse b ∨ H₁.Adj (collapse a) (collapse b) := by
      intro a b hab
      by_cases ha : a = v <;> by_cases hb : b = v
      · rw [ha, hb] at hab; exact False.elim (H.loopless.irrefl v hab)
      · rw [ha] at hab ⊢
        rcases (hv_nbrs b).1 hab with hbu | hby
        · left; rw [hbu]; simp [collapse, huv_ne]
        · right; rw [hby]; simp [collapse, hyv_ne, H₁]
      · rw [hb] at hab ⊢
        rcases (hv_nbrs a).1 hab.symm with hau | hay
        · left; rw [hau]; simp [collapse, huv_ne]
        · right; rw [hay]; simp [collapse, hyv_ne, H₁]
      · right; simp [collapse, ha, hb, H₁, hab]
    have hH₁_conn : H₁.Connected := by
      haveI : Nonempty V' := ⟨⟨u, huv_ne⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hr := walk_collapse_reachable collapse hcol_adj (hconn a.1 b.1)
      have hca : collapse a.1 = a := by simp [collapse, a.2]
      have hcb : collapse b.1 = b := by simp [collapse, b.2]
      rwa [hca, hcb] at hr
    have hH₁_br : IsBridgeless H₁ := by
      intro a b hab
      by_cases h_uy : (a.1 = u ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = u)
      · -- Route `v → y` in `H.deleteEdges {s(v, y)}` via `collapse`!
        have hcol_del : ∀ p q : V, (H.deleteEdges {s(v, y)}).Adj p q →
            collapse p = collapse q ∨
            (H₁.deleteEdges {s(a, b)}).Adj (collapse p) (collapse q) := by
          intro p q hpq
          rw [SimpleGraph.deleteEdges_adj] at hpq
          rcases hcol_adj p q hpq.1 with heq | hadj1
          · exact Or.inl heq
          · right
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hadj1, fun hm => ?_⟩
            simp only [𝒩                    , Sym2.eq_iff] at hm
            have hne_vy : ¬ ((p = v ∧ q = y) ∨ (p = y ∧ q = v)) := fun h =>
              hpq.2 (by simp [Sym2.eq_iff, h])
            have h_pair : ((collapse p).1 = u ∧ (collapse q).1 = y) ∨
                ((collapse p).1 = y ∧ (collapse q).1 = u) := by
              rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases h_uy with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inl ⟨by rw [h1, ha], by rw [h2, hb]⟩
                · exact Or.inr ⟨by rw [h1, ha], by rw [h2, hb]⟩
              · rcases h_uy with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inr ⟨by rw [h1, hb], by rw [h2, ha]⟩
                · exact Or.inl ⟨by rw [h1, hb], by rw [h2, ha]⟩
            by_cases hp : p = v <;> by_cases hq : q = v
            · rw [hp, hq] at hpq; exact H.loopless.irrefl v hpq.1
            · rw [hp] at h_pair; simp only [collapse, ↓reduceDIte, hq] at h_pair
              rcases h_pair with ⟨_, hqy⟩ | ⟨huy, _⟩
              · exact hne_vy (Or.inl ⟨hp, hqy⟩)
              · exact hyu huy.symm
            · rw [hq] at h_pair; simp only [collapse, ↓reduceDIte, hp] at h_pair
              rcases h_pair with ⟨_, huy⟩ | ⟨hpy, _⟩
              · exact hyu huy.symm
              · exact hne_vy (Or.inr ⟨hpy, hq⟩)
            · simp only [collapse, hp, hq, ↓reduceDIte] at h_pair
              rcases h_pair with ⟨hpu, hqy⟩ | ⟨hpy, hqu⟩
              · rw [hpu, hqy] at hpq; exact hnot_uy hpq.1
              · rw [hpy, hqu] at hpq; exact hnot_uy hpq.1.symm
        have hr := walk_collapse_reachable collapse hcol_del (hbr v y hvy)
        have hcv : (collapse v).1 = u := by simp [collapse]
        have hcy : (collapse y).1 = y := by simp [collapse, hyv_ne]
        rcases h_uy with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 : collapse v = a := Subtype.ext (hcv.trans ha.symm)
          have h2 : collapse y = b := Subtype.ext (hcy.trans hb.symm)
          rwa [h1, h2] at hr
        · have h1 : collapse v = b := Subtype.ext (hcv.trans hb.symm)
          have h2 : collapse y = a := Subtype.ext (hcy.trans ha.symm)
          rw [h1, h2] at hr; exact hr.symm
      · -- `H.Adj a.1 b.1` and `{a.1, b.1} ≠ {u, y}`: route via `H.deleteEdges {s(a.1, b.1)}`!
        have hab_H : H.Adj a.1 b.1 := by
          rcases hab with h | h | h
          · exact h
          · exact False.elim (h_uy (Or.inl h))
          · exact False.elim (h_uy (Or.inr h))
        have hcol_del : ∀ p q : V, (H.deleteEdges {s(a.1, b.1)}).Adj p q →
            collapse p = collapse q ∨
            (H₁.deleteEdges {s(a, b)}).Adj (collapse p) (collapse q) := by
          intro p q hpq
          rw [SimpleGraph.deleteEdges_adj] at hpq
          rcases hcol_adj p q hpq.1 with heq | hadj1
          · exact Or.inl heq
          · right
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hadj1, fun hm => ?_⟩
            simp only [𝒩                    , Sym2.eq_iff] at hm
            by_cases hp : p = v <;> by_cases hq : q = v
            · rw [hp, hq] at hpq; exact H.loopless.irrefl v hpq.1
            · rw [hp] at hpq hadj1 hm
              rcases (hv_nbrs q).1 hpq.1 with hqu | hqy
              · rw [hqu] at hadj1; simp [collapse, huv_ne] at hadj1
              · rw [hqy] at hm
                rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h_uy (Or.inl ⟨by simpa [collapse] using congrArg Subtype.val h1.symm,
                    by simpa [collapse, hyv_ne] using congrArg Subtype.val h2.symm⟩)
                · exact h_uy (Or.inr ⟨by simpa [collapse, hyv_ne] using congrArg Subtype.val h2.symm,
                    by simpa [collapse] using congrArg Subtype.val h1.symm⟩)
            · rw [hq] at hpq hadj1 hm
              rcases (hv_nbrs p).1 hpq.1.symm with hpu | hpy
              · rw [hpu] at hadj1; simp [collapse, huv_ne] at hadj1
              · rw [hpy] at hm
                rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h_uy (Or.inr ⟨by simpa [collapse, hyv_ne] using congrArg Subtype.val h1.symm,
                    by simpa [collapse] using congrArg Subtype.val h2.symm⟩)
                · exact h_uy (Or.inl ⟨by simpa [collapse] using congrArg Subtype.val h2.symm,
                    by simpa [collapse, hyv_ne] using congrArg Subtype.val h1.symm⟩)
            · apply hpq.2
              simp only [𝒩                    , Sym2.eq_iff]
              rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by simpa [collapse, hp] using congrArg Subtype.val h1,
                  by simpa [collapse, hq] using congrArg Subtype.val h2⟩
              · right; exact ⟨by simpa [collapse, hp] using congrArg Subtype.val h1,
                  by simpa [collapse, hq] using congrArg Subtype.val h2⟩
        have hr := walk_collapse_reachable collapse hcol_del (hbr a.1 b.1 hab_H)
        have hca : collapse a.1 = a := by simp [collapse, a.2]
        have hcb : collapse b.1 = b := by simp [collapse, b.2]
        rwa [hca, hcb] at hr
    -- Degrees in `H₁`: `deg H₁ a = deg H a.1` for EVERY `a : V'`!
    have hH₁_deg : ∀ a : V', deg H₁ a = deg H a.1 := by
      intro a
      by_cases hau : a.1 = u
      · rw [hau, hu2, deg_eq_card_filter]
        have h1 : 𝒢.filter           (fun b : V' => H₁.Adj a b) = {⟨x, hxv_ne⟩, ⟨y, hyv_ne⟩} := by
          ext b
          simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
            𝒥                   , H₁, hau]
          constructor
          · rintro (hH | hby | ⟨huy, _⟩)
            · rcases (hu_nbrs b.1).1 hH with hbv | hbx
              · exact False.elim (b.2 hbv)
              · exact Or.inl (Subtype.ext hbx)
            · exact Or.inr (Subtype.ext hby)
            · exact False.elim (hyu huy.symm)
          · rintro (rfl | rfl)
            · exact Or.inl hux
            · exact Or.inr (Or.inl rfl)
        rw [h1, 𝓁                (fun h => hxy (congrArg Subtype.val h))]
      · rw [deg_eq_card_filter, deg_eq_card_filter]
        by_cases hay : a.1 = y
        · -- Replace neighbor `v` with neighbor `u`!
          refine 𝒲               (fun (b : V') _ => if b.1 = u then v else b.1) ?_ ?_ ?_
          · intro b hb
            simp only [𝒜                , 𝒞              , true_and, H₁, hay] at hb ⊢
            split_ifs with hbu
            · exact hvy.symm
            · rcases hb with hH | ⟨h1, _⟩ | h2
              · exact hH
              · exact False.elim (hyu h1)
              · exact False.elim (hbu h2)
          · intro b₁ _ b₂ _ heq
            split_ifs at heq with h1 h2
            · exact Subtype.ext (h1.trans h2.symm)
            · exact False.elim (b₂.2 heq.symm)
            · exact False.elim (b₁.2 heq)
            · exact Subtype.ext heq
          · intro w hw
            simp only [𝒜                , 𝒞              , true_and, hay] at hw
            by_cases hwv : w = v
            · refine ⟨⟨u, huv_ne⟩, ?_, by simp [hwv]⟩
              simp [H₁, hay]
            · have hwu : w ≠ u := fun h => hnot_uy (h ▸ hw.symm)
              refine ⟨⟨w, hwv⟩, ?_, by simp [hwu]⟩
              simp [H₁, hay, hw]
        · -- `a.1 ∉ {u, v, y}`: `a.1` is not adjacent to `v`, so neighbors are identical!
          refine 𝒲               (fun (b : V') _ => b.1) ?_ ?_ ?_
          · intro b hb
            simp only [𝒜                , 𝒞              , true_and, H₁] at hb ⊢
            rcases hb with hH | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hH
            · exact False.elim (hau h1)
            · exact False.elim (hay h1)
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro w hw
            simp only [𝒜                , 𝒞              , true_and] at hw
            have hwv : w ≠ v := fun h => by
              rw [h] at hw
              rcases (hv_nbrs a.1).1 hw.symm with h1 | h2
              · exact hau h1
              · exact hay h2
            exact ⟨⟨w, hwv⟩, by simp [H₁, hw], rfl⟩
    have hH₁_23 : IsTwoThree H₁ := fun a => by rw [hH₁_deg a]; exact hH a.1
    have hH₁_terms : (terminals H₁).card = k_pred := by
      have hcard_er : ((terminals H).erase v).card = k_pred := by
        rw [𝒿                        hvT, hterm]; omega
      rw [← hcard_er]
      refine 𝒲               (fun (a : V') _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [mem_terminals_iff, hH₁_deg] at ha
        exact 𝒶.2                ⟨a.2, (mem_terminals_iff H a.1).2 ha⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        rcases 𝒶.1                hw with ⟨hwv, hwT⟩
        refine ⟨⟨w, hwv⟩, ?_, rfl⟩
        rw [mem_terminals_iff, hH₁_deg]
        exact (mem_terminals_iff H w).1 hwT
    -- Apply outer IH (`k_pred`) to `H₁`!
    rcases ih_k V' H₁ hH₁_conn hH₁_br hH₁_23 hH₁_terms with
      ⟨M₁, hM₁H₁, hM₁deg, hM₁exp, L₁, hL₁_terms⟩
    have hM₁_uniq := (deg_le_one_iff M₁).1 hM₁deg
    let u' : V' := ⟨u, huv_ne⟩
    let y' : V' := ⟨y, hyv_ne⟩
    by_cases hM₁_uy : M₁.Adj u' y'
    · -- Subcase A: `M₁.Adj u' y'`. Replace `u'-y'` by `v-y`! `u` becomes exposed!
      let M : SimpleGraph V :=
        { Adj := fun a b =>
            (a = v ∧ b = y) ∨ (a = y ∧ b = v) ∨
            ∃ (ha : a ≠ v) (hb : b ≠ v), M₁.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
              ¬ ((a = u ∧ b = y) ∨ (a = y ∧ b = u))
          symm := ⟨fun a b h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hM, hne⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨hb, ha, hM.symm, fun h => hne (by tauto)⟩)⟩
          loopless := ⟨fun a h => by
            rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨ha, _, hM, _⟩
            · exact hyv_ne h.symm
            · exact hyv_ne h
            · exact M₁.loopless.irrefl ⟨a, ha⟩ hM⟩ }
      have hMH : M ≤ H := by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hM, hne⟩
        · exact hvy
        · exact hvy.symm
        · rcases hM₁H₁ hM with hH | h1 | h2
          · exact hH
          · exact False.elim (hne (Or.inl h1))
          · exact False.elim (hne (Or.inr h2))
      have hM_deg : ∀ w : V, deg M w ≤ 1 := by
        rw [deg_le_one_iff]
        intro a b c hab hac
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hM1, hne1⟩ <;>
        rcases hac with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨ha', hc, hM2, hne2⟩
        · rfl
        · exact False.elim (hyv_ne h1.symm)
        · exact False.elim (ha' rfl)
        · exact False.elim (hyv_ne h1)
        · rfl
        · have hcu : (⟨c, hc⟩ : V') = u' := hM₁_uniq y' ⟨c, hc⟩ u' hM2 hM₁_uy.symm
          exact False.elim (hne2 (Or.inr ⟨rfl, congrArg Subtype.val hcu⟩))
        · exact False.elim (ha h1)
        · have hay' : (⟨a, ha⟩ : V') = y' := Subtype.ext h1
          have hbu : (⟨b, hb⟩ : V') = u' := hM₁_uniq y' ⟨b, hb⟩ u' (hay' ▸ hM1) hM₁_uy.symm
          exact False.elim (hne1 (Or.inr ⟨h1, congrArg Subtype.val hbu⟩))
        · exact congrArg Subtype.val (hM₁_uniq ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hM1 hM2)
      have hM_exp_iff : ∀ w : V, deg M w = 0 ↔
          w = u ∨ ∃ hw : w ≠ v, deg M₁ ⟨w, hw⟩ = 0 := by
        intro w
        by_cases hwv : w = v
        · rw [hwv]
          have hpos : 0 < deg M v := by
            rw [deg_eq_card_filter]; exact 𝒦.2               ⟨y, by simp [M]⟩
          constructor
          · intro h0; omega
          · rintro (h | ⟨h, _⟩); exact False.elim (huv_ne h.symm); exact False.elim (h rfl)
        · by_cases hwu : w = u
          · rw [hwu]
            have h0 : deg M u = 0 := by
              rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
              intro z _ hz
              rcases hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hz', hMz, hne⟩
              · exact huv_ne h
              · exact hyu h.symm
              · have hzy : (⟨z, hz'⟩ : V') = y' := hM₁_uniq u' ⟨z, hz'⟩ y' hMz hM₁_uy
                exact hne (Or.inl ⟨rfl, congrArg Subtype.val hzy⟩)
            exact ⟨fun _ => Or.inl rfl, fun _ => h0⟩
          · by_cases hwy : w = y
            · rw [hwy]
              have hposM : 0 < deg M y := by
                rw [deg_eq_card_filter]; exact 𝒦.2               ⟨v, by simp [M]⟩
              have hposM1 : 0 < deg M₁ y' := by
                rw [deg_eq_card_filter]; exact 𝒦.2               ⟨u', by simp [hM₁_uy.symm]⟩
              constructor
              · intro h0; omega
              · rintro (h | ⟨hyv', h0⟩)
                · exact False.elim (hyu h)
                · have : (⟨y, hyv'⟩ : V') = y' := rfl
                  rw [this] at h0; omega
            · have hiff_adj : ∀ z : V, M.Adj w z ↔ ∃ hz : z ≠ v, M₁.Adj ⟨w, hwv⟩ ⟨z, hz⟩ := by
                intro z
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hz, hM, _⟩)
                  · exact False.elim (hwv h)
                  · exact False.elim (hwy h)
                  · exact ⟨hz, hM⟩
                · rintro ⟨hz, hM⟩
                  exact Or.inr (Or.inr ⟨hwv, hz, hM, fun h => by
                    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hwu h1
                    · exact hwy h1⟩)
              have hdeg_eq : deg M w = deg M₁ ⟨w, hwv⟩ := by
                rw [deg_eq_card_filter, deg_eq_card_filter]
                refine 𝒲               (fun z hz => ⟨z, ((hiff_adj z).1 (𝒜.1                 hz).2).1⟩) ?_ ?_ ?_
                · intro z hz
                  exact 𝒜.2                 ⟨𝒞               _, ((hiff_adj z).1 (𝒜.1                 hz).2).2⟩
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro z hz
                  exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, (hiff_adj z.1).2 ⟨z.2, (𝒜.1                 hz).2⟩⟩, Subtype.ext rfl⟩
              rw [hdeg_eq]
              exact ⟨fun h => Or.inr ⟨hwv, h⟩, fun h => by
                rcases h with h1 | ⟨_, h2⟩
                · exact False.elim (hwu h1)
                · exact h2⟩
      have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
        have hEq : exposed M = insert u ((exposed M₁).image Subtype.val) := by
          ext w
          simp only [mem_exposed_iff, 𝒬                , 𝒯               , hM_exp_iff]
          constructor
          · rintro (rfl | ⟨hw, h0⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨w, hw⟩, h0, rfl⟩
          · rintro (rfl | ⟨a, h0, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨a.2, h0⟩
        have hu_not : u ∉ (exposed M₁).image Subtype.val := by
          simp only [𝒯               , mem_exposed_iff]
          rintro ⟨a, ha0, hau⟩
          have : a = u' := Subtype.ext hau
          subst this
          have hpos : 0 < deg M₁ u' := by
            rw [deg_eq_card_filter]; exact 𝒦.2               ⟨y', by simp [hM₁_uy]⟩
          omega
        rw [hEq, 𝒷                            hu_not,
          𝒪                              _ Subtype.val_injective, hM₁exp]
        omega
      -- Every `(H₁ \ M₁)`-edge stays in `H \ M` (since `u'-y' ∈ M₁`), and `u-v` is in `H \ M`!
      have hlift_reach : ∀ a b : V', (H₁ \ M₁).Reachable a b → (H \ M).Reachable a.1 b.1 := by
        intro a b hr
        rcases hr with ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q c hpq _ ih =>
          have hnot_pq_uy : ¬ ((p.1 = u ∧ q.1 = y) ∨ (p.1 = y ∧ q.1 = u)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hpq.2 (by rw [show p = u' from Subtype.ext h1, show q = y' from Subtype.ext h2]; exact hM₁_uy)
            · exact hpq.2 (by rw [show p = y' from Subtype.ext h1, show q = u' from Subtype.ext h2]; exact hM₁_uy.symm)
          have hpq_H : H.Adj p.1 q.1 := by
            rcases hpq.1 with hH | h1 | h2
            · exact hH
            · exact False.elim (hnot_pq_uy (Or.inl h1))
            · exact False.elim (hnot_pq_uy (Or.inr h2))
          have hpq_notM : ¬ M.Adj p.1 q.1 := by
            rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hM, _⟩)
            · exact p.2 h
            · exact q.2 h
            · exact hpq.2 hM
          exact (SimpleGraph.Adj.reachable (G := H \ M) ⟨hpq_H, hpq_notM⟩).trans ih
      let L := (H \ M).connectedComponentMk u
      have huv_HM : (H \ M).Adj u v := by
        refine ⟨huv, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩)
        · exact huv_ne h
        · exact hyu h.symm
        · exact h rfl
      refine ⟨M, hMH, hM_deg, hexp_card, L, fun w hwT => ?_⟩
      by_cases hwv : w = v
      · subst hwv
        exact SimpleGraph.ConnectedComponent.sound huv_HM.reachable.symm
      · have hwT1 : (⟨w, hwv⟩ : V') ∈ terminals H₁ := by
          rw [mem_terminals_iff, hH₁_deg]; exact (mem_terminals_iff H w).1 hwT
        have huT1 : u' ∈ terminals H₁ := by rw [mem_terminals_iff, hH₁_deg]; exact hu2
        have hr1 : (H₁ \ M₁).Reachable u' ⟨w, hwv⟩ :=
          SimpleGraph.ConnectedComponent.exact
            ((hL₁_terms u' huT1).trans (hL₁_terms ⟨w, hwv⟩ hwT1).symm)
        exact SimpleGraph.ConnectedComponent.sound (hlift_reach u' ⟨w, hwv⟩ hr1).symm
    · -- Subcase B: `¬ M₁.Adj u' y'`. Direct lift of `M₁` to `V`! `v` is exposed, `u-v-y` replaces `u-y`!
      let M : SimpleGraph V :=
        { Adj := fun a b => ∃ (ha : a ≠ v) (hb : b ≠ v), M₁.Adj ⟨a, ha⟩ ⟨b, hb⟩
          symm := ⟨fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
          loopless := ⟨fun a ⟨ha, _, h⟩ => M₁.loopless.irrefl ⟨a, ha⟩ h⟩ }
      have hMH : M ≤ H := by
        intro a b ⟨ha, hb, hM⟩
        rcases hM₁H₁ hM with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hH
        · exact False.elim (hM₁_uy (by rw [show u' = ⟨a, ha⟩ from Subtype.ext h1.symm, show y' = ⟨b, hb⟩ from Subtype.ext h2.symm]; exact hM))
        · exact False.elim (hM₁_uy (by rw [show u' = ⟨b, hb⟩ from Subtype.ext h2.symm, show y' = ⟨a, ha⟩ from Subtype.ext h1.symm]; exact hM.symm))
      have hM_deg_eq : ∀ w : V, deg M w = if hw : w = v then 0 else deg M₁ ⟨w, hw⟩ := by
        intro w
        split_ifs with hwv
        · subst hwv
          rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
          rintro z _ ⟨h, _, _⟩; exact h rfl
        · rw [deg_eq_card_filter, deg_eq_card_filter]
          refine 𝒲               (fun z hz => ⟨z, (𝒜.1                 hz).2.2.1⟩) ?_ ?_ ?_
          · intro z hz
            rcases (𝒜.1                 hz).2 with ⟨_, hz', hM⟩
            exact 𝒜.2                 ⟨𝒞               _, hM⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro z hz
            exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, hwv, z.2, (𝒜.1                 hz).2⟩, Subtype.ext rfl⟩
      have hM_deg : ∀ w : V, deg M w ≤ 1 := fun w => by
        rw [hM_deg_eq w]; split_ifs; omega; exact hM₁deg _
      have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
        have hEq : exposed M = insert v ((exposed M₁).image Subtype.val) := by
          ext w
          simp only [mem_exposed_iff, 𝒬                , 𝒯               , hM_deg_eq]
          by_cases hwv : w = v
          · simp [hwv]
          · simp only [hwv, ↓reduceDIte, false_or]
            exact ⟨fun h => ⟨⟨w, hwv⟩, h, rfl⟩, fun ⟨a, h, ha⟩ => by
              have : a = ⟨w, hwv⟩ := Subtype.ext ha; rwa [← this]⟩
        have hv_not : v ∉ (exposed M₁).image Subtype.val := by
          simp only [𝒯               ]; rintro ⟨a, _, ha⟩; exact a.2 ha
        rw [hEq, 𝒷                            hv_not,
          𝒪                              _ Subtype.val_injective, hM₁exp]
        omega
      have huv_HM : (H \ M).Adj u v := ⟨huv, fun ⟨_, hv, _⟩ => hv rfl⟩
      have hvy_HM : (H \ M).Adj v y := ⟨hvy, fun ⟨hv, _, _⟩ => hv rfl⟩
      have hlift_reach : ∀ a b : V', (H₁ \ M₁).Reachable a b → (H \ M).Reachable a.1 b.1 := by
        intro a b hr
        rcases hr with ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q c hpq _ ih =>
          have hstep : (H \ M).Reachable p.1 q.1 := by
            rcases hpq.1 with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (SimpleGraph.Adj.reachable (G := H \ M) ⟨hH, fun ⟨_, _, hM⟩ => hpq.2 hM⟩)
            · rw [h1, h2]; exact huv_HM.reachable.trans hvy_HM.reachable
            · rw [h1, h2]; exact hvy_HM.reachable.symm.trans huv_HM.reachable.symm
          exact hstep.trans ih
      let L := (H \ M).connectedComponentMk u
      refine ⟨M, hMH, hM_deg, hexp_card, L, fun w hwT => ?_⟩
      by_cases hwv : w = v
      · subst hwv; exact SimpleGraph.ConnectedComponent.sound huv_HM.reachable.symm
      · have hwT1 : (⟨w, hwv⟩ : V') ∈ terminals H₁ := by
          rw [mem_terminals_iff, hH₁_deg]; exact (mem_terminals_iff H w).1 hwT
        have huT1 : u' ∈ terminals H₁ := by rw [mem_terminals_iff, hH₁_deg]; exact hu2
        have hr1 : (H₁ \ M₁).Reachable u' ⟨w, hwv⟩ :=
          SimpleGraph.ConnectedComponent.exact
            ((hL₁_terms u' huT1).trans (hL₁_terms ⟨w, hwv⟩ hwT1).symm)
        exact SimpleGraph.ConnectedComponent.sound (hlift_reach u' ⟨w, hwv⟩ hr1).symm

/-- Helper for Theorem 1.3 Reduction 2 when the collapsed vertex `s'` is matched in `M₂`. -/
private lemma thm_1_3_red2_matched (k_pred : ℕ)
    (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (s a b x y : V) (hs2 : deg H s = 2) (ha3 : deg H a = 3) (hb3 : deg H b = 3)
    (hsa : H.Adj s a) (hsb : H.Adj s b) (hab : H.Adj a b) (hax : H.Adj a x) (hby : H.Adj b y)
    (hxs : x ≠ s) (hys : y ≠ s) (hxy : x ≠ y)
    (hs_in : s ≠ a ∧ s ≠ b) (hx_in : x ≠ a ∧ x ≠ b) (hy_in : y ≠ a ∧ y ≠ b)
    (H₂ : SimpleGraph {w : V // w ≠ a ∧ w ≠ b})
    (hH₂_adj : ∀ p q : {w : V // w ≠ a ∧ w ≠ b},
      H₂.Adj p q ↔ H.Adj p.1 q.1 ∨ (p.1 = s ∧ (q.1 = x ∨ q.1 = y)) ∨ ((p.1 = x ∨ p.1 = y) ∧ q.1 = s))
    (hH₂_deg : ∀ p : {w : V // w ≠ a ∧ w ≠ b}, deg H₂ p = deg H p.1)
    (M₂ : SimpleGraph {w : V // w ≠ a ∧ w ≠ b})
    (hM₂H₂ : M₂ ≤ H₂) (hM₂deg : ∀ v, deg M₂ v ≤ 1)
    (hM₂exp : (exposed M₂).card = k_pred + 1 - 2)
    (L₂ : (H₂ \ M₂).ConnectedComponent)
    (hL₂_terms : ∀ u ∈ terminals H₂, u ∈ L₂.supp)
    (a₁ b₁ x₁ y₁ : V)
    (hsym : (a₁ = a ∧ b₁ = b ∧ x₁ = x ∧ y₁ = y) ∨ (a₁ = b ∧ b₁ = a ∧ x₁ = y ∧ y₁ = x))
    (hx1_in : x₁ ≠ a ∧ x₁ ≠ b)
    (hMsx₁ : M₂.Adj ⟨s, hs_in⟩ ⟨x₁, hx1_in⟩) :
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = k_pred + 1 - 2 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  classical
  let V' := {w : V // w ≠ a ∧ w ≠ b}
  let s' : V' := ⟨s, hs_in⟩
  have hM₂_uniq := (deg_le_one_iff M₂).1 hM₂deg
  have h_a1b1 : H.Adj a₁ b₁ := by rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩; exact hab; exact hab.symm
  have h_sa1 : H.Adj s a₁ := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hsa; exact hsb
  have h_sb1 : H.Adj s b₁ := by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hsb; exact hsa
  have h_a1x1 : H.Adj a₁ x₁ := by rcases hsym with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact hax; exact hby
  have h_b1y1 : H.Adj b₁ y₁ := by rcases hsym with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩; exact hby; exact hax
  have hy1_in : y₁ ≠ a ∧ y₁ ≠ b := by rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hy_in; exact hx_in
  have ha1_ne_b1 : a₁ ≠ b₁ := h_a1b1.ne
  have ha1_ne_x1 : a₁ ≠ x₁ := h_a1x1.ne
  have ha1_ne_s : a₁ ≠ s := h_sa1.ne.symm
  have hb1_ne_s : b₁ ≠ s := h_sb1.ne.symm
  have hx1_ne_s : x₁ ≠ s := by rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hxs; exact hys
  have hy1_ne_s : y₁ ≠ s := by rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hys; exact hxs
  have hx1_ne_y1 : x₁ ≠ y₁ := by rcases hsym with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hxy; exact Ne.symm hxy
  have hnot_M2_sy1 : ¬ M₂.Adj s' ⟨y₁, hy1_in⟩ := fun h =>
    hx1_ne_y1 (congrArg Subtype.val (hM₂_uniq s' ⟨x₁, hx1_in⟩ ⟨y₁, hy1_in⟩ hMsx₁ h))
  have hmem_V' : ∀ w : V, (w ≠ a ∧ w ≠ b) ↔ (w ≠ a₁ ∧ w ≠ b₁) := by
    intro w
    rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · exact Iff.rfl
    · exact and_comm
  have ha1_not : ¬ (a₁ ≠ a ∧ a₁ ≠ b) := fun h => ((hmem_V' a₁).1 h).1 rfl
  have hb1_not : ¬ (b₁ ≠ a ∧ b₁ ≠ b) := fun h => ((hmem_V' b₁).1 h).2 rfl
  have hx1_ne_b1 : x₁ ≠ b₁ := ((hmem_V' x₁).1 hx1_in).2
  -- Replace `s'-x₁'` by `{a₁-x₁, s-b₁}`!
  let M : SimpleGraph V :=
    { Adj := fun p q =>
        (p = a₁ ∧ q = x₁) ∨ (p = x₁ ∧ q = a₁) ∨
        (p = s ∧ q = b₁) ∨ (p = b₁ ∧ q = s) ∨
        ∃ (hp : p ≠ a ∧ p ≠ b) (hq : q ≠ a ∧ q ≠ b),
          M₂.Adj ⟨p, hp⟩ ⟨q, hq⟩ ∧ ¬ ((p = s ∧ q = x₁) ∨ (p = x₁ ∧ q = s))
      symm := ⟨fun p q h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM, hne⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, hp, hM.symm, fun h => hne (by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩)⟩)))⟩
      loopless := ⟨fun p h => by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hp, _, hM, _⟩
        · exact ha1_ne_x1 h
        · exact ha1_ne_x1 h.symm
        · exact hb1_ne_s h.symm
        · exact hb1_ne_s h
        · exact M₂.loopless.irrefl ⟨p, hp⟩ hM⟩ }
  have hMH : M ≤ H := by
    intro p q h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM, hne⟩
    · exact h_a1x1
    · exact h_a1x1.symm
    · exact h_sb1
    · exact h_sb1.symm
    · rcases (hH₂_adj ⟨p, hp⟩ ⟨q, hq⟩).1 (hM₂H₂ hM) with hH | ⟨hps, hqx | hqy⟩ | ⟨hpx | hpy, hqs⟩
      · exact hH
      · rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
        · exact False.elim (hne (Or.inl ⟨hps, hqx⟩))
        · exact False.elim (hnot_M2_sy1 (by rw [show s' = ⟨p, hp⟩ from Subtype.ext hps.symm, show (⟨y₁, hy1_in⟩ : V') = ⟨q, hq⟩ from Subtype.ext hqx.symm]; exact hM))
      · rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩
        · exact False.elim (hnot_M2_sy1 (by rw [show s' = ⟨p, hp⟩ from Subtype.ext hps.symm, show (⟨y₁, hy1_in⟩ : V') = ⟨q, hq⟩ from Subtype.ext hqy.symm]; exact hM))
        · exact False.elim (hne (Or.inl ⟨hps, hqy⟩))
      · rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
        · exact False.elim (hne (Or.inr ⟨hpx, hqs⟩))
        · exact False.elim (hnot_M2_sy1 (by rw [show s' = ⟨q, hq⟩ from Subtype.ext hqs.symm, show (⟨y₁, hy1_in⟩ : V') = ⟨p, hp⟩ from Subtype.ext hpx.symm]; exact hM.symm))
      · rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩
        · exact False.elim (hnot_M2_sy1 (by rw [show s' = ⟨q, hq⟩ from Subtype.ext hqs.symm, show (⟨y₁, hy1_in⟩ : V') = ⟨p, hp⟩ from Subtype.ext hpy.symm]; exact hM.symm))
        · exact False.elim (hne (Or.inr ⟨hpy, hqs⟩))
  have hM_adj_a1 : ∀ z : V, M.Adj a₁ z ↔ z = x₁ := fun z =>
    ⟨fun h => by
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hp, _, _, _⟩
      · exact h2
      · exact False.elim (ha1_ne_x1 h1)
      · exact False.elim (ha1_ne_s h1)
      · exact False.elim (ha1_ne_b1 h1)
      · exact False.elim (ha1_not hp),
     fun h => Or.inl ⟨rfl, h⟩⟩
  have hM_adj_x1 : ∀ z : V, M.Adj x₁ z ↔ z = a₁ := fun z =>
    ⟨fun h => by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hq, hM, hne⟩
      · exact False.elim (ha1_ne_x1 h1.symm)
      · exact h2
      · exact False.elim (hx1_ne_s h1)
      · exact False.elim (hx1_ne_b1 h1)
      · have hzs : (⟨z, hq⟩ : V') = s' := hM₂_uniq ⟨x₁, hx1_in⟩ ⟨z, hq⟩ s' hM hMsx₁.symm
        exact False.elim (hne (Or.inr ⟨rfl, congrArg Subtype.val hzs⟩)),
     fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hM_adj_s : ∀ z : V, M.Adj s z ↔ z = b₁ := fun z =>
    ⟨fun h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, hq, hM, hne⟩
      · exact False.elim (ha1_ne_s h1.symm)
      · exact False.elim (hx1_ne_s h1.symm)
      · exact h2
      · exact False.elim (hb1_ne_s h1.symm)
      · have hzx : (⟨z, hq⟩ : V') = ⟨x₁, hx1_in⟩ := hM₂_uniq s' ⟨z, hq⟩ ⟨x₁, hx1_in⟩ hM hMsx₁
        exact False.elim (hne (Or.inl ⟨rfl, congrArg Subtype.val hzx⟩)),
     fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  have hM_adj_b1 : ∀ z : V, M.Adj b₁ z ↔ z = s := fun z =>
    ⟨fun h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨hp, _, _, _⟩
      · exact False.elim (ha1_ne_b1 h1.symm)
      · exact False.elim (hx1_ne_b1 h1.symm)
      · exact False.elim (hb1_ne_s h1)
      · exact h2
      · exact False.elim (hb1_not hp),
     fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
  have hM_adj_other : ∀ (p : V) (hpa1 : p ≠ a₁), p ≠ x₁ → p ≠ s → ∀ (hpb1 : p ≠ b₁),
      ∀ z : V, M.Adj p z ↔ ∃ hz : z ≠ a ∧ z ≠ b, M₂.Adj ⟨p, (hmem_V' p).2 ⟨hpa1, hpb1⟩⟩ ⟨z, hz⟩ := by
    intro p hpa1 hpx1 hps hpb1 z
    have hp_in : p ≠ a ∧ p ≠ b := (hmem_V' p).2 ⟨hpa1, hpb1⟩
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hz, hM, _⟩)
      · exact False.elim (hpa1 h)
      · exact False.elim (hpx1 h)
      · exact False.elim (hps h)
      · exact False.elim (hpb1 h)
      · exact ⟨hz, hM⟩
    · rintro ⟨hz, hM⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp_in, hz, hM, fun h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hps h1; exact hpx1 h1⟩)))
  have hM_deg : ∀ v : V, deg M v ≤ 1 := by
    rw [deg_le_one_iff]
    intro p q r hpq hpr
    by_cases hpa1 : p = a₁
    · rw [hpa1] at hpq hpr; rw [(hM_adj_a1 q).1 hpq, (hM_adj_a1 r).1 hpr]
    · by_cases hpx1 : p = x₁
      · rw [hpx1] at hpq hpr; rw [(hM_adj_x1 q).1 hpq, (hM_adj_x1 r).1 hpr]
      · by_cases hps : p = s
        · rw [hps] at hpq hpr; rw [(hM_adj_s q).1 hpq, (hM_adj_s r).1 hpr]
        · by_cases hpb1 : p = b₁
          · rw [hpb1] at hpq hpr; rw [(hM_adj_b1 q).1 hpq, (hM_adj_b1 r).1 hpr]
          · rcases (hM_adj_other p hpa1 hpx1 hps hpb1 q).1 hpq with ⟨hq, hM1⟩
            rcases (hM_adj_other p hpa1 hpx1 hps hpb1 r).1 hpr with ⟨hr, hM2⟩
            exact congrArg Subtype.val (hM₂_uniq ⟨p, (hmem_V' p).2 ⟨hpa1, hpb1⟩⟩ ⟨q, hq⟩ ⟨r, hr⟩ hM1 hM2)
  have hexp_eq : exposed M = (exposed M₂).image Subtype.val := by
    ext w
    simp only [mem_exposed_iff, 𝒯               ]
    by_cases hw_s : w = s
    · rw [hw_s]
      have h1 : 0 < deg M s := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨b₁, by simp [hM_adj_s]⟩
      have h2 : 0 < deg M₂ s' := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨⟨x₁, hx1_in⟩, by simp [s', hMsx₁]⟩
      constructor
      · intro h0; omega
      · rintro ⟨p, hp0, hps⟩; have : p = s' := Subtype.ext hps; rw [this] at hp0; omega
    · by_cases hw_x1 : w = x₁
      · rw [hw_x1]
        have h1 : 0 < deg M x₁ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨a₁, by simp [hM_adj_x1]⟩
        have h2 : 0 < deg M₂ ⟨x₁, hx1_in⟩ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨s', by simp [s', hMsx₁.symm]⟩
        constructor
        · intro h0; omega
        · rintro ⟨p, hp0, hpx⟩; have : p = ⟨x₁, hx1_in⟩ := Subtype.ext hpx; rw [this] at hp0; omega
      · by_cases hw_a1 : w = a₁
        · rw [hw_a1]
          have h1 : 0 < deg M a₁ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨x₁, by simp [hM_adj_a1]⟩
          constructor
          · intro h0; omega
          · rintro ⟨p, _, hp⟩; exact False.elim (ha1_not (hp ▸ p.2))
        · by_cases hw_b1 : w = b₁
          · rw [hw_b1]
            have h1 : 0 < deg M b₁ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨s, by simp [hM_adj_b1]⟩
            constructor
            · intro h0; omega
            · rintro ⟨p, _, hp⟩; exact False.elim (hb1_not (hp ▸ p.2))
          · have hw_in : w ≠ a ∧ w ≠ b := (hmem_V' w).2 ⟨hw_a1, hw_b1⟩
            have hiff := hM_adj_other w hw_a1 hw_x1 hw_s hw_b1
            have hdeg_eq : deg M w = deg M₂ ⟨w, hw_in⟩ := by
              rw [deg_eq_card_filter, deg_eq_card_filter]
              refine 𝒲               (fun z hz => ⟨z, ((hiff z).1 (𝒜.1                 hz).2).1⟩) ?_ ?_ ?_
              · intro z hz; exact 𝒜.2                 ⟨𝒞               _, ((hiff z).1 (𝒜.1                 hz).2).2⟩
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro z hz; exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, (hiff z.1).2 ⟨z.2, (𝒜.1                 hz).2⟩⟩, Subtype.ext rfl⟩
            rw [hdeg_eq]
            exact ⟨fun h => ⟨⟨w, hw_in⟩, h, rfl⟩, fun ⟨p, hp0, hp⟩ => by
              have : p = ⟨w, hw_in⟩ := Subtype.ext hp; rwa [← this]⟩
  have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
    rw [hexp_eq, 𝒪                              _ Subtype.val_injective, hM₂exp]
  have hy1b1_HM : (H \ M).Adj y₁ b₁ := by
    refine ⟨h_b1y1.symm, fun h => ?_⟩
    have := (hM_adj_b1 y₁).1 h.symm
    exact hy1_ne_s this
  have hb1a1_HM : (H \ M).Adj b₁ a₁ := by
    refine ⟨h_a1b1.symm, fun h => ?_⟩
    have := (hM_adj_b1 a₁).1 h
    exact ha1_ne_s this
  have ha1s_HM : (H \ M).Adj a₁ s := by
    refine ⟨h_sa1.symm, fun h => ?_⟩
    have := (hM_adj_a1 s).1 h
    exact hx1_ne_s this.symm
  have hlift : ∀ p q : V', (H₂ \ M₂).Reachable p q → (H \ M).Reachable p.1 q.1 := by
    intro p q hr
    rcases hr with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u1 u2 c hu _ ih =>
      have hstep : (H \ M).Reachable u1.1 u2.1 := by
        have hnot_sx1 : ¬ ((u1.1 = s ∧ u2.1 = x₁) ∨ (u1.1 = x₁ ∧ u2.1 = s)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hu.2 (by rw [show u1 = s' from Subtype.ext h1, show u2 = ⟨x₁, hx1_in⟩ from Subtype.ext h2]; exact hMsx₁)
          · exact hu.2 (by rw [show u1 = ⟨x₁, hx1_in⟩ from Subtype.ext h1, show u2 = s' from Subtype.ext h2]; exact hMsx₁.symm)
        rcases (hH₂_adj u1 u2).1 hu.1 with hH | ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
        · refine SimpleGraph.Adj.reachable (G := H \ M) ⟨hH, ?_⟩
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, hM, _⟩)
          · exact ((hmem_V' u1.1).1 u1.2).1 h
          · exact ((hmem_V' u2.1).1 u2.2).1 h
          · exact ((hmem_V' u2.1).1 u2.2).2 h
          · exact ((hmem_V' u1.1).1 u1.2).2 h
          · exact hu.2 hM
        · rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
          · exact False.elim (hnot_sx1 (Or.inl ⟨h1, h2⟩))
          · rw [h1, h2]; exact (hy1b1_HM.reachable.trans (hb1a1_HM.reachable.trans ha1s_HM.reachable)).symm
        · rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩
          · rw [h1, h2]; exact (hy1b1_HM.reachable.trans (hb1a1_HM.reachable.trans ha1s_HM.reachable)).symm
          · exact False.elim (hnot_sx1 (Or.inl ⟨h1, h2⟩))
        · rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
          · exact False.elim (hnot_sx1 (Or.inr ⟨h1, h2⟩))
          · rw [h1, h2]; exact hy1b1_HM.reachable.trans (hb1a1_HM.reachable.trans ha1s_HM.reachable)
        · rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩
          · rw [h1, h2]; exact hy1b1_HM.reachable.trans (hb1a1_HM.reachable.trans ha1s_HM.reachable)
          · exact False.elim (hnot_sx1 (Or.inr ⟨h1, h2⟩))
      exact hstep.trans ih
  refine ⟨M, hMH, hM_deg, hexp_card, (H \ M).connectedComponentMk s, fun w hwT => ?_⟩
  have hw2 : deg H w = 2 := (mem_terminals_iff H w).1 hwT
  have hwa : w ≠ a := fun h => by rw [h] at hw2; omega
  have hwb : w ≠ b := fun h => by rw [h] at hw2; omega
  have hwT2 : (⟨w, hwa, hwb⟩ : V') ∈ terminals H₂ := by rw [mem_terminals_iff, hH₂_deg]; exact hw2
  have hsT2 : s' ∈ terminals H₂ := by rw [mem_terminals_iff, hH₂_deg]; exact hs2
  have hr2 : (H₂ \ M₂).Reachable s' ⟨w, hwa, hwb⟩ :=
    SimpleGraph.ConnectedComponent.exact
      ((hL₂_terms s' hsT2).trans (hL₂_terms ⟨w, hwa, hwb⟩ hwT2).symm)
  exact SimpleGraph.ConnectedComponent.sound (hlift s' ⟨w, hwa, hwb⟩ hr2).symm

/-- Theorem 1.3 Reduction 2: a terminal with adjacent degree-3 neighbors. -/
private lemma thm_1_3_red2 (k_pred : ℕ) (hk3 : 3 ≤ k_pred + 1) (n : ℕ)
    (ih_n : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], 𝒴            V' < n →
      ∀ (H' : SimpleGraph V'), Thm13Spec (k_pred + 1) V' H')
    (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hcardV : 𝒴            V = n) (hconn : H.Connected) (hbr : IsBridgeless H) (hH : IsTwoThree H)
    (hterm : (terminals H).card = k_pred + 1)
    (hadj_t : ∀ u v : V, u ∈ terminals H → v ∈ terminals H → ¬ H.Adj u v)
    (htri : ∃ s ∈ terminals H, ∃ a b : V, H.Adj s a ∧ H.Adj s b ∧ H.Adj a b) :
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = k_pred + 1 - 2 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  classical
  rcases htri with ⟨s, hsT, a, b, hsa, hsb, hab⟩
  have hs2 : deg H s = 2 := (mem_terminals_iff H s).1 hsT
  have hab_ne : a ≠ b := hab.ne
  have hsa_ne : s ≠ a := hsa.ne
  have hsb_ne : s ≠ b := hsb.ne
  have ha3 : deg H a = 3 := (hH a).resolve_left fun h2 => hadj_t s a hsT ((mem_terminals_iff H a).2 h2) hsa
  have hb3 : deg H b = 3 := (hH b).resolve_left fun h2 => hadj_t s b hsT ((mem_terminals_iff H b).2 h2) hsb
  have hs_nbrs : ∀ w : V, H.Adj s w ↔ w = a ∨ w = b := by
    rcases deg_eq_two_exists_pair H hs2 with ⟨u1, u2, hu12, hu_iff⟩
    have ha' : a = u1 ∨ a = u2 := (hu_iff a).1 hsa
    have hb' : b = u1 ∨ b = u2 := (hu_iff b).1 hsb
    intro w; rw [hu_iff]
    rcases ha' with rfl | rfl <;> rcases hb' with h1 | h1
    · exact False.elim (hab_ne h1.symm)
    · rw [h1]
    · rw [h1]; tauto
    · exact False.elim (hab_ne h1.symm)
  rcases deg_eq_three_third_nbr H ha3 hsb_ne hsa.symm hab with ⟨x, hxs, hxb, ha_nbrs⟩
  rcases deg_eq_three_third_nbr H hb3 hsa_ne hsb.symm hab.symm with ⟨y, hys, hya, hb_nbrs⟩
  have hax : H.Adj a x := (ha_nbrs x).2 (Or.inr (Or.inr rfl))
  have hby : H.Adj b y := (hb_nbrs y).2 (Or.inr (Or.inr rfl))
  have hxa : x ≠ a := hax.ne.symm
  have hyb : y ≠ b := hby.ne.symm
  by_cases hxy : x = y
  · exfalso
    subst hxy
    rcases hH x with hx2 | hx3
    · -- `deg H x = 2`: `{s, a, b, x}` is all of `V`, only 2 terminals `{s, x}`, contradicts `k ≥ 3`!
      have hx_nbrs : ∀ w : V, H.Adj x w ↔ w = a ∨ w = b := by
        rcases deg_eq_two_exists_pair H hx2 with ⟨u1, u2, hu12, hu_iff⟩
        have ha' : a = u1 ∨ a = u2 := (hu_iff a).1 hax.symm
        have hb' : b = u1 ∨ b = u2 := (hu_iff b).1 hby.symm
        intro w; rw [hu_iff]
        rcases ha' with rfl | rfl <;> rcases hb' with h1 | h1
        · exact False.elim (hab_ne h1.symm)
        · rw [h1]
        · rw [h1]; tauto
        · exact False.elim (hab_ne h1.symm)
      have hVeq : ({s, a, b, x} : Finset V) = 𝒢           := by
        apply eq_univ_of_closed_adj H hconn _ ⟨s, by simp⟩
        intro u hu w huw
        simp only [𝒬                , 𝒥                   ] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl
        · rcases (hs_nbrs w).1 huw with rfl | rfl <;> simp
        · rcases (ha_nbrs w).1 huw with rfl | rfl | rfl <;> simp
        · rcases (hb_nbrs w).1 huw with rfl | rfl | rfl <;> simp
        · rcases (hx_nbrs w).1 huw with rfl | rfl <;> simp
      have hterm_sub : terminals H ⊆ {s, x} := by
        intro w hwT
        have hw : w ∈ ({s, a, b, x} : Finset V) := hVeq.symm ▸ 𝒞               w
        simp only [𝒬                , 𝒥                   ] at hw ⊢
        rcases hw with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · rw [h2] at hwT; have := (mem_terminals_iff H a).1 hwT; omega
        · rw [h3] at hwT; have := (mem_terminals_iff H b).1 hwT; omega
        · exact Or.inr h4
      have hle2 : (terminals H).card ≤ 2 :=
        le_trans (𝓀                   hterm_sub) 𝔉                 
      omega
    · -- `deg H x = 3`: cut of `{s, a, b, x}` has size 1 -> contradicts bridgelessness!
      rcases deg_eq_three_third_nbr H hx3 hab_ne hax.symm hby.symm with ⟨z, hza, hzb, hx_nbrs⟩
      have hzx : z ≠ x := fun h => H.loopless.irrefl x (h ▸ (hx_nbrs z).2 (Or.inr (Or.inr rfl)))
      have hzs : z ≠ s := fun h => by
        have hxz : H.Adj x z := (hx_nbrs z).2 (Or.inr (Or.inr rfl))
        rw [h] at hxz
        rcases (hs_nbrs x).1 hxz.symm with h1 | h2
        · exact hxa h1
        · exact hxb h2
      let A : Finset V := {s, a, b, x}
      have hcut1 : ((A ×ˢ Aᶜ).filter (fun p : V × V => H.Adj p.1 p.2)) = {(x, z)} := by
        ext ⟨p, q⟩
        simp only [A, 𝒜                , 𝒾                 , 𝒬                ,
          𝒥                   , 𝓂               , Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hp, hq⟩, hpq⟩
          push Not at hq
          rcases hp with rfl | rfl | rfl | rfl
          · rcases (hs_nbrs q).1 hpq with rfl | rfl
            · exact False.elim (hq.2.1 rfl)
            · exact False.elim (hq.2.2.1 rfl)
          · rcases (ha_nbrs q).1 hpq with rfl | rfl | rfl
            · exact False.elim (hq.1 rfl)
            · exact False.elim (hq.2.2.1 rfl)
            · exact False.elim (hq.2.2.2 rfl)
          · rcases (hb_nbrs q).1 hpq with rfl | rfl | rfl
            · exact False.elim (hq.1 rfl)
            · exact False.elim (hq.2.1 rfl)
            · exact False.elim (hq.2.2.2 rfl)
          · rcases (hx_nbrs q).1 hpq with rfl | rfl | rfl
            · exact False.elim (hq.2.1 rfl)
            · exact False.elim (hq.2.2.1 rfl)
            · exact ⟨rfl, rfl⟩
        · rintro ⟨hpx, hqz⟩
          rw [hpx, hqz]
          exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hzs, hza, hzb, hzx]⟩,
            (hx_nbrs z).2 (Or.inr (Or.inr rfl))⟩
      exact not_cut_card_eq_one_of_isBridgeless H hbr A (by rw [hcut1, 𝒱                    ])
  · -- `x ≠ y`: contract triangle `{s, a, b}` to `s` on `V' = {w : V // w ≠ a ∧ w ≠ b}`!
    have hs_in : s ≠ a ∧ s ≠ b := ⟨hsa_ne, hsb_ne⟩
    have hx_in : x ≠ a ∧ x ≠ b := ⟨hxa, hxb⟩
    have hy_in : y ≠ a ∧ y ≠ b := ⟨hya, hyb⟩
    have hnot_sx : ¬ H.Adj s x := fun h => by
      rcases (hs_nbrs x).1 h with h1 | h2; exact hxa h1; exact hxb h2
    have hnot_sy : ¬ H.Adj s y := fun h => by
      rcases (hs_nbrs y).1 h with h1 | h2; exact hya h1; exact hyb h2
    let V' := {w : V // w ≠ a ∧ w ≠ b}
    let H₂ : SimpleGraph V' :=
      { Adj := fun p q =>
          H.Adj p.1 q.1 ∨
          (p.1 = s ∧ (q.1 = x ∨ q.1 = y)) ∨
          ((p.1 = x ∨ p.1 = y) ∧ q.1 = s)
        symm := ⟨fun p q h => by
          rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun p h => by
          rcases h with h1 | ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
          · exact H.loopless.irrefl p.1 h1
          · exact hxs (h2.symm.trans h1)
          · exact hys (h2.symm.trans h1)
          · exact hxs (h1.symm.trans h2)
          · exact hys (h1.symm.trans h2)⟩ }
    let col : V → V' := fun w =>
      if h : w ≠ a ∧ w ≠ b then ⟨w, h⟩ else ⟨s, hs_in⟩
    have hcol_adj : ∀ p q : V, H.Adj p q →
        col p = col q ∨ H₂.Adj (col p) (col q) := by
      intro p q hpq
      by_cases hp : p ≠ a ∧ p ≠ b <;> by_cases hq : q ≠ a ∧ q ≠ b
      · right; simp [col, hp, hq, H₂, hpq]
      · have hq_ab : q = a ∨ q = b := by tauto
        rcases hq_ab with rfl | rfl
        · rcases (ha_nbrs p).1 hpq.symm with rfl | rfl | rfl
          · left; simp [col, hs_in]
          · exact False.elim (hp.2 rfl)
          · right; simp [col, hp, hq, H₂]
        · rcases (hb_nbrs p).1 hpq.symm with rfl | rfl | rfl
          · left; simp [col, hs_in]
          · exact False.elim (hp.1 rfl)
          · right; simp [col, hp, hq, H₂]
      · have hp_ab : p = a ∨ p = b := by tauto
        rcases hp_ab with rfl | rfl
        · rcases (ha_nbrs q).1 hpq with rfl | rfl | rfl
          · left; simp [col, hs_in]
          · exact False.elim (hq.2 rfl)
          · right; simp [col, hp, hq, H₂]
        · rcases (hb_nbrs q).1 hpq with rfl | rfl | rfl
          · left; simp [col, hs_in]
          · exact False.elim (hq.1 rfl)
          · right; simp [col, hp, hq, H₂]
      · left; simp [col, hp, hq]
    have hH₂_conn : H₂.Connected := by
      haveI : Nonempty V' := ⟨⟨s, hs_in⟩⟩
      refine SimpleGraph.Connected.mk fun p q => ?_
      have hr := walk_collapse_reachable col hcol_adj (hconn p.1 q.1)
      have hcp : col p.1 = p := by simp [col, p.2]
      have hcq : col q.1 = q := by simp [col, q.2]
      rwa [hcp, hcq] at hr
    have hH₂_br : IsBridgeless H₂ := by
      intro p q hpq
      -- Helper: if edge `{p.1, q.1}` corresponds uniquely to `H`-edge `(e1, e2)` (so no other `H`-edge maps to `s(p, q)`), route via `H.deleteEdges {s(e1, e2)}`!
      have hroute_by : ∀ (e1 e2 : V), H.Adj e1 e2 →
          col e1 = p → col e2 = q →
          (∀ u1 u2 : V, H.Adj u1 u2 → s(col u1, col u2) = s(p, q) → s(u1, u2) = s(e1, e2)) →
          (H₂.deleteEdges {s(p, q)}).Reachable p q := by
        intro e1 e2 he12 hce1 hce2 huniq
        have hcd : ∀ u1 u2 : V, (H.deleteEdges {s(e1, e2)}).Adj u1 u2 →
            col u1 = col u2 ∨ (H₂.deleteEdges {s(p, q)}).Adj (col u1) (col u2) := by
          intro u1 u2 hu
          rw [SimpleGraph.deleteEdges_adj] at hu
          rcases hcol_adj u1 u2 hu.1 with heq | hadj2
          · exact Or.inl heq
          · right; rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hadj2, fun hm => hu.2 (by rw [𝒩                    ] at hm ⊢; exact huniq u1 u2 hu.1 hm)⟩
        have hr := walk_collapse_reachable col hcd (hbr e1 e2 he12)
        rwa [hce1, hce2] at hr
      -- Check the unique preimage of each `H₂`-edge!
      have hpre_sx : ∀ u1 u2 : V, H.Adj u1 u2 →
          ((col u1).1 = s ∧ (col u2).1 = x) ∨ ((col u1).1 = x ∧ (col u2).1 = s) →
          s(u1, u2) = s(a, x) := by
        intro u1 u2 hu hpair
        have h1 : ∀ w1 w2 : V, H.Adj w1 w2 → (col w1).1 = s → (col w2).1 = x → w1 = a ∧ w2 = x := by
          intro w1 w2 hw hc1 hc2
          have hw2x : w2 = x := by
            dsimp [col] at hc2; split_ifs at hc2 with h; exact hc2; exact False.elim (hxs hc2.symm)
          rw [hw2x] at hw
          by_cases hw1 : w1 ≠ a ∧ w1 ≠ b
          · dsimp [col] at hc1; rw [dif_pos hw1] at hc1; dsimp at hc1
            exact False.elim (hnot_sx (hc1 ▸ hw))
          · have : w1 = a ∨ w1 = b := by tauto
            rcases this with hwa | hwb
            · exact ⟨hwa, hw2x⟩
            · rw [hwb] at hw
              rcases (hb_nbrs x).1 hw with h | h | h
              · exact False.elim (hxs h)
              · exact False.elim (hxa h)
              · exact False.elim (hxy h)
        rcases hpair with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rcases h1 u1 u2 hu hc1 hc2 with ⟨rfl, rfl⟩; rfl
        · rcases h1 u2 u1 hu.symm hc2 hc1 with ⟨rfl, rfl⟩; exact Sym2.eq_swap
      have hpre_sy : ∀ u1 u2 : V, H.Adj u1 u2 →
          ((col u1).1 = s ∧ (col u2).1 = y) ∨ ((col u1).1 = y ∧ (col u2).1 = s) →
          s(u1, u2) = s(b, y) := by
        intro u1 u2 hu hpair
        have h1 : ∀ w1 w2 : V, H.Adj w1 w2 → (col w1).1 = s → (col w2).1 = y → w1 = b ∧ w2 = y := by
          intro w1 w2 hw hc1 hc2
          have hw2y : w2 = y := by
            dsimp [col] at hc2; split_ifs at hc2 with h; exact hc2; exact False.elim (hys hc2.symm)
          rw [hw2y] at hw
          by_cases hw1 : w1 ≠ a ∧ w1 ≠ b
          · dsimp [col] at hc1; rw [dif_pos hw1] at hc1; dsimp at hc1
            exact False.elim (hnot_sy (hc1 ▸ hw))
          · have : w1 = a ∨ w1 = b := by tauto
            rcases this with hwa | hwb
            · rw [hwa] at hw
              rcases (ha_nbrs y).1 hw with h | h | h
              · exact False.elim (hys h)
              · exact False.elim (hyb h)
              · exact False.elim (hxy h.symm)
            · exact ⟨hwb, hw2y⟩
        rcases hpair with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rcases h1 u1 u2 hu hc1 hc2 with ⟨rfl, rfl⟩; rfl
        · rcases h1 u2 u1 hu.symm hc2 hc1 with ⟨rfl, rfl⟩; exact Sym2.eq_swap
      rcases hpq with hH | ⟨hps, hqx | hqy⟩ | ⟨hpx | hpy, hqs⟩
      · -- `H.Adj p.1 q.1`: neither `{s, x}` nor `{s, y}`!
        refine hroute_by p.1 q.1 hH (by simp [col, p.2]) (by simp [col, q.2]) fun u1 u2 hu hm => ?_
        simp only [Sym2.eq_iff] at hm ⊢
        have hps_ne : p.1 ≠ s := fun h => by
          rcases (hs_nbrs q.1).1 (h ▸ hH) with h1 | h2
          · exact q.2.1 h1
          · exact q.2.2 h2
        have hqs_ne : q.1 ≠ s := fun h => by
          rcases (hs_nbrs p.1).1 (h ▸ hH.symm) with h1 | h2
          · exact p.2.1 h1
          · exact p.2.2 h2
        have hcol_ne_s : ∀ w : V, (col w).1 ≠ s → w = (col w).1 := by
          intro w hw; dsimp [col] at hw ⊢; split_ifs with h
          · rfl
          · simp [h] at hw
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hu1 : u1 = p.1 := (hcol_ne_s u1 (by rw [h1]; exact hps_ne)).trans (congrArg Subtype.val h1)
          have hu2 : u2 = q.1 := (hcol_ne_s u2 (by rw [h2]; exact hqs_ne)).trans (congrArg Subtype.val h2)
          exact ⟨hu1, hu2⟩
        · right
          have hu1 : u1 = q.1 := (hcol_ne_s u1 (by rw [h1]; exact hqs_ne)).trans (congrArg Subtype.val h1)
          have hu2 : u2 = p.1 := (hcol_ne_s u2 (by rw [h2]; exact hps_ne)).trans (congrArg Subtype.val h2)
          exact ⟨hu1, hu2⟩
      · refine hroute_by a x hax (Subtype.ext (by simp [col, hps])) (Subtype.ext (by simp [col, hx_in, hqx])) fun u1 u2 hu hm => ?_
        apply hpre_sx u1 u2 hu
        simp only [Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1, hps], by rw [h2, hqx]⟩
        · exact Or.inr ⟨by rw [h1, hqx], by rw [h2, hps]⟩
      · refine hroute_by b y hby (Subtype.ext (by simp [col, hps])) (Subtype.ext (by simp [col, hy_in, hqy])) fun u1 u2 hu hm => ?_
        apply hpre_sy u1 u2 hu
        simp only [Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1, hps], by rw [h2, hqy]⟩
        · exact Or.inr ⟨by rw [h1, hqy], by rw [h2, hps]⟩
      · refine hroute_by x a hax.symm (Subtype.ext (by simp [col, hx_in, hpx])) (Subtype.ext (by simp [col, hqs])) fun u1 u2 hu hm => ?_
        rw [Sym2.eq_swap (a := x) (b := a)]
        apply hpre_sx u1 u2 hu
        simp only [Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by rw [h1, hpx], by rw [h2, hqs]⟩
        · exact Or.inl ⟨by rw [h1, hqs], by rw [h2, hpx]⟩
      · refine hroute_by y b hby.symm (Subtype.ext (by simp [col, hy_in, hpy])) (Subtype.ext (by simp [col, hqs])) fun u1 u2 hu hm => ?_
        rw [Sym2.eq_swap (a := y) (b := b)]
        apply hpre_sy u1 u2 hu
        simp only [Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by rw [h1, hpy], by rw [h2, hqs]⟩
        · exact Or.inl ⟨by rw [h1, hqs], by rw [h2, hpy]⟩
    -- Degrees in `H₂`: `deg H₂ p = deg H p.1` for EVERY `p : V'`!
    have hH₂_deg : ∀ p : V', deg H₂ p = deg H p.1 := by
      intro p
      by_cases hps : p.1 = s
      · rw [hps, hs2, deg_eq_card_filter]
        have h1 : 𝒢.filter           (fun q : V' => H₂.Adj p q) = {⟨x, hx_in⟩, ⟨y, hy_in⟩} := by
          ext q
          simp only [𝒜                , 𝒞              , true_and, 𝒬                ,
            𝒥                   , H₂, hps]
          constructor
          · rintro (hH | (hqx | hqy) | ⟨h1 | h1, _⟩)
            · rcases (hs_nbrs q.1).1 hH with h1 | h2
              · exact False.elim (q.2.1 h1)
              · exact False.elim (q.2.2 h2)
            · exact Or.inl (Subtype.ext hqx)
            · exact Or.inr (Subtype.ext hqy)
            · exact False.elim (hxs h1.symm)
            · exact False.elim (hys h1.symm)
          · rintro (rfl | rfl)
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr rfl))
        rw [h1, 𝓁                (fun h => hxy (congrArg Subtype.val h))]
      · rw [deg_eq_card_filter, deg_eq_card_filter]
        by_cases hpx : p.1 = x
        · -- `x` replaces `a` with `s` (and `x` is not adjacent to `b` since `x ≠ y`!).
          have hnot_xb : ¬ H.Adj x b := fun h => by
            rcases (hb_nbrs x).1 h.symm with h1 | h2 | h3
            · exact hxs h1
            · exact hxa h2
            · exact hxy h3
          refine 𝒲               (fun (q : V') _ => if q.1 = s then a else q.1) ?_ ?_ ?_
          · intro q hq
            simp only [𝒜                , 𝒞              , true_and, H₂, hpx] at hq ⊢
            split_ifs with hqs
            · exact hax.symm
            · rcases hq with hH | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hH
              · exact False.elim (hxs h1)
              · exact False.elim (hqs h2)
          · intro q₁ _ q₂ _ heq
            split_ifs at heq with h1 h2
            · exact Subtype.ext (h1.trans h2.symm)
            · exact False.elim (q₂.2.1 heq.symm)
            · exact False.elim (q₁.2.1 heq)
            · exact Subtype.ext heq
          · intro w hw
            simp only [𝒜                , 𝒞              , true_and, hpx] at hw
            by_cases hwa : w = a
            · refine ⟨⟨s, hs_in⟩, by simp [H₂, hpx], by simp [hwa]⟩
            · have hwb : w ≠ b := fun h => hnot_xb (h ▸ hw)
              have hws : w ≠ s := fun h => hnot_sx (h ▸ hw.symm)
              refine ⟨⟨w, hwa, hwb⟩, by simp [H₂, hpx, hw], by simp [hws]⟩
        · by_cases hpy : p.1 = y
          · -- `y` replaces `b` with `s` (and `y` is not adjacent to `a`!).
            have hnot_ya : ¬ H.Adj y a := fun h => by
              rcases (ha_nbrs y).1 h.symm with h1 | h2 | h3
              · exact hys h1
              · exact hyb h2
              · exact hxy h3.symm
            refine 𝒲               (fun (q : V') _ => if q.1 = s then b else q.1) ?_ ?_ ?_
            · intro q hq
              simp only [𝒜                , 𝒞              , true_and, H₂, hpy] at hq ⊢
              split_ifs with hqs
              · exact hby.symm
              · rcases hq with hH | ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hH
                · exact False.elim (hys h1)
                · exact False.elim (hqs h2)
            · intro q₁ _ q₂ _ heq
              split_ifs at heq with h1 h2
              · exact Subtype.ext (h1.trans h2.symm)
              · exact False.elim (q₂.2.2 heq.symm)
              · exact False.elim (q₁.2.2 heq)
              · exact Subtype.ext heq
            · intro w hw
              simp only [𝒜                , 𝒞              , true_and, hpy] at hw
              by_cases hwb : w = b
              · refine ⟨⟨s, hs_in⟩, by simp [H₂, hpy], by simp [hwb]⟩
              · have hwa : w ≠ a := fun h => hnot_ya (h ▸ hw)
                have hws : w ≠ s := fun h => hnot_sy (h ▸ hw.symm)
                refine ⟨⟨w, hwa, hwb⟩, by simp [H₂, hpy, hw], by simp [hws]⟩
          · -- `p.1 ∉ {s, a, b, x, y}`: not adjacent to `a` or `b`!
            refine 𝒲               (fun (q : V') _ => q.1) ?_ ?_ ?_
            · intro q hq
              simp only [𝒜                , 𝒞              , true_and, H₂] at hq ⊢
              rcases hq with hH | ⟨h1, _⟩ | ⟨h1 | h1, _⟩
              · exact hH
              · exact False.elim (hps h1)
              · exact False.elim (hpx h1)
              · exact False.elim (hpy h1)
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro w hw
              simp only [𝒜                , 𝒞              , true_and] at hw
              have hwa : w ≠ a := fun h => by
                rw [h] at hw; rcases (ha_nbrs p.1).1 hw.symm with h1 | h2 | h3
                · exact hps h1
                · exact p.2.2 h2
                · exact hpx h3
              have hwb : w ≠ b := fun h => by
                rw [h] at hw; rcases (hb_nbrs p.1).1 hw.symm with h1 | h2 | h3
                · exact hps h1
                · exact p.2.1 h2
                · exact hpy h3
              exact ⟨⟨w, hwa, hwb⟩, by simp [H₂, hw], rfl⟩
    have hH₂_23 : IsTwoThree H₂ := fun p => by rw [hH₂_deg p]; exact hH p.1
    have hH₂_terms : (terminals H₂).card = k_pred + 1 := by
      rw [← hterm]
      refine 𝒲               (fun (p : V') _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [mem_terminals_iff, hH₂_deg] at hp
        exact (mem_terminals_iff H p.1).2 hp
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        have hw2 : deg H w = 2 := (mem_terminals_iff H w).1 hw
        have hwa : w ≠ a := fun h => by rw [h] at hw2; omega
        have hwb : w ≠ b := fun h => by rw [h] at hw2; omega
        refine ⟨⟨w, hwa, hwb⟩, ?_, rfl⟩
        rw [mem_terminals_iff, hH₂_deg]; exact hw2
    have hcardV'_lt : 𝒴            V' < n := by
      rw [← hcardV]
      have hlt : (𝒢.filter           (fun w : V => w ≠ a ∧ w ≠ b)).card < (𝒢           : Finset V).card :=
        𝓒                   (𝓌.2                            ⟨𝓓                  _, fun h => by
          have : a ∈ 𝒢.filter           (fun w : V => w ≠ a ∧ w ≠ b) := h.symm ▸ 𝒞               a
          exact (𝒜.1                 this).2.1 rfl⟩)
      simpa [V', 𝓍                   ] using hlt
    -- Apply inner strong IH (`Fintype.card V' < n`, same `k`) to `H₂`!
    rcases ih_n V' hcardV'_lt H₂ hH₂_conn hH₂_br hH₂_23 hH₂_terms with
      ⟨M₂, hM₂H₂, hM₂deg, hM₂exp, L₂, hL₂_terms⟩
    have hM₂_uniq := (deg_le_one_iff M₂).1 hM₂deg
    let s' : V' := ⟨s, hs_in⟩
    let x' : V' := ⟨x, hx_in⟩
    let y' : V' := ⟨y, hy_in⟩
    have hH₂_adj : ∀ p q : V',
        H₂.Adj p q ↔ H.Adj p.1 q.1 ∨ (p.1 = s ∧ (q.1 = x ∨ q.1 = y)) ∨ ((p.1 = x ∨ p.1 = y) ∧ q.1 = s) :=
      fun _ _ => Iff.rfl
    by_cases hMsx : M₂.Adj s' x'
    · exact thm_1_3_red2_matched k_pred V H s a b x y hs2 ha3 hb3 hsa hsb hab hax hby hxs hys hxy
        hs_in hx_in hy_in H₂ hH₂_adj hH₂_deg M₂ hM₂H₂ hM₂deg hM₂exp L₂ hL₂_terms
        a b x y (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hx_in hMsx
    · by_cases hMsy : M₂.Adj s' y'
      · exact thm_1_3_red2_matched k_pred V H s a b x y hs2 ha3 hb3 hsa hsb hab hax hby hxs hys hxy
          hs_in hx_in hy_in H₂ hH₂_adj hH₂_deg M₂ hM₂H₂ hM₂deg hM₂exp L₂ hL₂_terms
          b a y x (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hy_in hMsy
      · -- Case 3: Neither `s'-x'` nor `s'-y'` in `M₂`! Add edge `a-b` to `M₂`!
        let M : SimpleGraph V :=
          { Adj := fun p q =>
              (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
              ∃ (hp : p ≠ a ∧ p ≠ b) (hq : q ≠ a ∧ q ≠ b), M₂.Adj ⟨p, hp⟩ ⟨q, hq⟩
            symm := ⟨fun p q h => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨hq, hp, hM.symm⟩)⟩
            loopless := ⟨fun p h => by
              rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hp, _, hM⟩
              · exact hab_ne h
              · exact hab_ne h.symm
              · exact M₂.loopless.irrefl ⟨p, hp⟩ hM⟩ }
        have hMH : M ≤ H := by
          intro p q h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM⟩
          · exact hab
          · exact hab.symm
          · rcases hM₂H₂ hM with hH | ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
            · exact hH
            · exact False.elim (hMsx (by rw [show s' = ⟨p, hp⟩ from Subtype.ext h1.symm, show x' = ⟨q, hq⟩ from Subtype.ext h2.symm]; exact hM))
            · exact False.elim (hMsy (by rw [show s' = ⟨p, hp⟩ from Subtype.ext h1.symm, show y' = ⟨q, hq⟩ from Subtype.ext h2.symm]; exact hM))
            · exact False.elim (hMsx (by rw [show s' = ⟨q, hq⟩ from Subtype.ext h2.symm, show x' = ⟨p, hp⟩ from Subtype.ext h1.symm]; exact hM.symm))
            · exact False.elim (hMsy (by rw [show s' = ⟨q, hq⟩ from Subtype.ext h2.symm, show y' = ⟨p, hp⟩ from Subtype.ext h1.symm]; exact hM.symm))
        have hM_deg_eq : ∀ w : V, deg M w = if hw : w ≠ a ∧ w ≠ b then deg M₂ ⟨w, hw⟩ else 1 := by
          intro w
          split_ifs with hw
          · rw [deg_eq_card_filter, deg_eq_card_filter]
            refine 𝒲               (fun z hz => ⟨z, by
              rcases (𝒜.1                 hz).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hz', _⟩
              · exact False.elim (hw.1 h)
              · exact False.elim (hw.2 h)
              · exact hz'⟩) ?_ ?_ ?_
            · intro z hz
              rcases (𝒜.1                 hz).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hM⟩
              · exact False.elim (hw.1 h)
              · exact False.elim (hw.2 h)
              · exact 𝒜.2                 ⟨𝒞               _, hM⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro z hz
              exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, Or.inr (Or.inr ⟨hw, z.2, (𝒜.1                 hz).2⟩)⟩, Subtype.ext rfl⟩
          · have : w = a ∨ w = b := by tauto
            rw [deg_eq_card_filter]
            rcases this with hwa | hwb
            · rw [hwa]
              have hF : 𝒢.filter           (fun z : V => M.Adj a z) = {b} := by
                ext z; simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
                constructor
                · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
                  · rfl
                  · exact False.elim (hab_ne h)
                  · exact False.elim (h.1 rfl)
                · rintro rfl; simp [M]
              rw [hF, 𝒱                    ]
            · rw [hwb]
              have hF : 𝒢.filter           (fun z : V => M.Adj b z) = {a} := by
                ext z; simp only [𝒜                , 𝒞              , true_and, 𝒥                   , M]
                constructor
                · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _, _⟩)
                  · exact False.elim (hab_ne h.symm)
                  · rfl
                  · exact False.elim (h.2 rfl)
                · rintro rfl; simp [M]
              rw [hF, 𝒱                    ]
        have hM_deg : ∀ w : V, deg M w ≤ 1 := fun w => by
          rw [hM_deg_eq w]; split_ifs; exact hM₂deg _; omega
        have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
          have hEq : exposed M = (exposed M₂).image Subtype.val := by
            ext w
            simp only [mem_exposed_iff, 𝒯               , hM_deg_eq]
            split_ifs with hw
            · exact ⟨fun h => ⟨⟨w, hw⟩, h, rfl⟩, fun ⟨p, hp0, hp⟩ => by
                have : p = ⟨w, hw⟩ := Subtype.ext hp; rwa [← this]⟩
            · exact ⟨fun h => by simp at h, fun ⟨p, _, hp⟩ => False.elim (hw (hp ▸ p.2))⟩
          rw [hEq, 𝒪                              _ Subtype.val_injective, hM₂exp]
        have hsa_HM : (H \ M).Adj s a := ⟨hsa, fun h => by
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
          · exact hsa_ne h1
          · exact hsb_ne h1
          · exact h2.1 rfl⟩
        have hax_HM : (H \ M).Adj a x := ⟨hax, fun h => by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
          · exact hxb h2
          · exact hab_ne h1
          · exact h1.1 rfl⟩
        have hsb_HM : (H \ M).Adj s b := ⟨hsb, fun h => by
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
          · exact hsa_ne h1
          · exact hsb_ne h1
          · exact h2.2 rfl⟩
        have hby_HM : (H \ M).Adj b y := ⟨hby, fun h => by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _, _⟩
          · exact hab_ne h1.symm
          · exact hya h2
          · exact h1.2 rfl⟩
        have hlift : ∀ p q : V', (H₂ \ M₂).Reachable p q → (H \ M).Reachable p.1 q.1 := by
          intro p q hr
          rcases hr with ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u1 u2 c hu _ ih =>
            have hstep : (H \ M).Reachable u1.1 u2.1 := by
              rcases hu.1 with hH | ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
              · exact SimpleGraph.Adj.reachable (G := H \ M) ⟨hH, fun hM => by
                  rcases hM with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hM2⟩
                  · exact u1.2.1 h
                  · exact u1.2.2 h
                  · exact hu.2 hM2⟩
              · rw [h1, h2]; exact hsa_HM.reachable.trans hax_HM.reachable
              · rw [h1, h2]; exact hsb_HM.reachable.trans hby_HM.reachable
              · rw [h1, h2]; exact hax_HM.reachable.symm.trans hsa_HM.reachable.symm
              · rw [h1, h2]; exact hby_HM.reachable.symm.trans hsb_HM.reachable.symm
            exact hstep.trans ih
        refine ⟨M, hMH, hM_deg, hexp_card, (H \ M).connectedComponentMk s, fun w hwT => ?_⟩
        have hw2 : deg H w = 2 := (mem_terminals_iff H w).1 hwT
        have hwa : w ≠ a := fun h => by rw [h] at hw2; omega
        have hwb : w ≠ b := fun h => by rw [h] at hw2; omega
        have hwT2 : (⟨w, hwa, hwb⟩ : V') ∈ terminals H₂ := by rw [mem_terminals_iff, hH₂_deg]; exact hw2
        have hsT2 : s' ∈ terminals H₂ := by rw [mem_terminals_iff, hH₂_deg]; exact hs2
        have hr2 : (H₂ \ M₂).Reachable s' ⟨w, hwa, hwb⟩ :=
          SimpleGraph.ConnectedComponent.exact
            ((hL₂_terms s' hsT2).trans (hL₂_terms ⟨w, hwa, hwb⟩ hwT2).symm)
        exact SimpleGraph.ConnectedComponent.sound (hlift s' ⟨w, hwa, hwb⟩ hr2).symm

/-- Theorem 1.3 Reduction 3: no adjacent terminals and no triangle at any terminal. -/
private lemma thm_1_3_red3 (k_pred : ℕ) (hk3 : 3 ≤ k_pred + 1) (hk_pred_ge2 : 2 ≤ k_pred)
    (ih_k : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (H' : SimpleGraph V'), Thm13Spec k_pred V' H')
    (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hconn : H.Connected) (hbr : IsBridgeless H) (hH : IsTwoThree H)
    (hterm : (terminals H).card = k_pred + 1)
    (hadj_t : ∀ u v : V, u ∈ terminals H → v ∈ terminals H → ¬ H.Adj u v)
    (htri : ∀ s ∈ terminals H, ∀ a b : V, H.Adj s a → H.Adj s b → ¬ H.Adj a b) :
    ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
      (exposed M).card = k_pred + 1 - 2 ∧
      ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  classical
  rcases exists_matching_covering_deg3_and_terminal H hconn hbr hH (hterm ▸ hk3) with
    ⟨N, hNH, hNdeg, hNdeg3, s, hsT, hNs1⟩
  have hs2 : deg H s = 2 := (mem_terminals_iff H s).1 hsT
  rcases deg_eq_two_exists_pair H hs2 with ⟨a, b, hab_ne, hs_nbrs⟩
  have hsa : H.Adj s a := (hs_nbrs a).2 (Or.inl rfl)
  have hsb : H.Adj s b := (hs_nbrs b).2 (Or.inr rfl)
  have has_ne : a ≠ s := hsa.ne.symm
  have hbs_ne : b ≠ s := hsb.ne.symm
  have hnot_ab : ¬ H.Adj a b := htri s hsT a b hsa hsb
  have ha3 : deg H a = 3 := (hH a).resolve_left fun h2 => hadj_t s a hsT ((mem_terminals_iff H a).2 h2) hsa
  have hb3 : deg H b = 3 := (hH b).resolve_left fun h2 => hadj_t s b hsT ((mem_terminals_iff H b).2 h2) hsb
  -- Form `J` on `V' = {w : V // w ≠ s}` by suppressing `s` (adding edge `a - b`).
  let V' := {w : V // w ≠ s}
  let J : SimpleGraph V' :=
    { Adj := fun p q => H.Adj p.1 q.1 ∨ (p.1 = a ∧ q.1 = b) ∨ (p.1 = b ∧ q.1 = a)
      symm := ⟨fun p q h => by
        rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun p h => by
        rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.loopless.irrefl p.1 h1
        · exact hab_ne (h1.symm.trans h2)
        · exact hab_ne (h2.symm.trans h1)⟩ }
  let a' : V' := ⟨a, has_ne⟩
  let b' : V' := ⟨b, hbs_ne⟩
  -- Helper: any simple `H`-path between two vertices in `V'` avoiding an edge `e_forb` lifts to `J`!
  have hpath_to_J : ∀ (S_H : Set (Sym2 V)) (S_J : Set (Sym2 V')),
      (∀ p q : V', H.Adj p.1 q.1 → s(p.1, q.1) ∉ S_H → s(p, q) ∉ S_J) →
      (s(a', b') ∉ S_J) →
      ∀ {u v : V} (p : (H.deleteEdges S_H).Walk u v), p.IsPath →
        ∀ (hu : u ≠ s) (hv : v ≠ s), (J.deleteEdges S_J).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro S_H S_J hmap hab_free
    have hstrong : ∀ m : ℕ, ∀ {u v : V} (p : (H.deleteEdges S_H).Walk u v),
        p.length ≤ m → p.IsPath →
        ∀ (hu : u ≠ s) (hv : v ≠ s), (J.deleteEdges S_J).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro m
      induction m with
      | zero =>
        intro u v p hlen _ hu hv
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro u v p hlen hp hu hv
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ z _ huz p' =>
          by_cases hzs : z = s
          · cases p' with
            | nil => exact False.elim (hv hzs)
            | @cons _ z2 _ hsz2 p'' =>
              have hnd := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, 𝓈              , 𝒸            ] at hnd
              have huz2_ne : u ≠ z2 := fun h => hnd.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support p''))
              have hsz2' : (H.deleteEdges S_H).Adj s z2 := hzs ▸ hsz2
              have huz' : (H.deleteEdges S_H).Adj u s := hzs ▸ huz
              have hz2s : z2 ≠ s := fun h => (SimpleGraph.deleteEdges_adj.1 hsz2').1.ne h.symm
              have hu_ab : u = a ∨ u = b := (hs_nbrs u).1 (SimpleGraph.deleteEdges_adj.1 huz').1.symm
              have hz2_ab : z2 = a ∨ z2 = b := (hs_nbrs z2).1 (SimpleGraph.deleteEdges_adj.1 hsz2').1
              have hstep : (J.deleteEdges S_J).Adj ⟨u, hu⟩ ⟨z2, hz2s⟩ := by
                rw [SimpleGraph.deleteEdges_adj]
                rcases hu_ab with hua | hub <;> rcases hz2_ab with hz2a | hz2b
                · exact False.elim (huz2_ne (hua.trans hz2a.symm))
                · exact ⟨Or.inr (Or.inl ⟨hua, hz2b⟩), by
                    have h1 : (⟨u, hu⟩ : V') = a' := Subtype.ext hua
                    have h2 : (⟨z2, hz2s⟩ : V') = b' := Subtype.ext hz2b
                    rw [h1, h2]; exact hab_free⟩
                · exact ⟨Or.inr (Or.inr ⟨hub, hz2a⟩), by
                    have h1 : (⟨u, hu⟩ : V') = b' := Subtype.ext hub
                    have h2 : (⟨z2, hz2s⟩ : V') = a' := Subtype.ext hz2a
                    rw [h1, h2, Sym2.eq_swap]; exact hab_free⟩
                · exact False.elim (huz2_ne (hub.trans hz2b.symm))
              have hlen'' : p''.length ≤ m := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
              exact hstep.reachable.trans (ih p'' hlen'' hp.of_cons.of_cons hz2s hv)
          · have hstep : (J.deleteEdges S_J).Adj ⟨u, hu⟩ ⟨z, hzs⟩ := by
              rw [SimpleGraph.deleteEdges_adj] at huz ⊢
              exact ⟨Or.inl huz.1, hmap ⟨u, hu⟩ ⟨z, hzs⟩ huz.1 huz.2⟩
            have hlen' : p'.length ≤ m := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            exact hstep.reachable.trans (ih p' hlen' hp.of_cons hzs hv)
    intro u v p hp hu hv
    exact hstrong p.length p le_rfl hp hu hv
  have hJ_conn : J.Connected := by
    haveI : Nonempty V' := ⟨a'⟩
    refine SimpleGraph.Connected.mk fun p q => ?_
    rcases (hconn p.1 q.1).exists_isPath with ⟨w, hw⟩
    have hEq0 : H ≤ H.deleteEdges ∅ := fun _ _ h => SimpleGraph.deleteEdges_adj.2 ⟨h, by simp⟩
    have hEqJ0 : J.deleteEdges ∅ = J := by ext; simp
    have hr := hpath_to_J ∅ ∅ (by simp) (by simp) (w.mapLe hEq0) (hw.mapLe hEq0) p.2 q.2
    simpa [hEqJ0] using hr
  have hJ_br : IsBridgeless J := by
    intro p q hpq
    by_cases h_ab : (p = a' ∧ q = b') ∨ (p = b' ∧ q = a')
    · -- Route `a ↔ b` via `H.deleteEdges {s(s, a)}`: simple path from `s` to `a` must start `s → b` and never revisit `s`!
      rcases (hbr s a hsa).exists_isPath with ⟨w, hw⟩
      cases w with
      | nil => exact False.elim (has_ne.symm rfl)
      | @cons _ z0 _ hsz w' =>
        have hsz_H := SimpleGraph.deleteEdges_adj.1 hsz
        have hz_eq_b : z0 = b := by
          rcases (hs_nbrs z0).1 hsz_H.1 with hza | hzb
          · exact False.elim (hsz_H.2 (by rw [hza]; exact 𝓠                 _))
          · exact hzb
        subst z0
        have hs_not_w' : s ∉ w'.support := (𝓈.1               hw.support_nodup).1
        -- Lift `w'` directly into `J.deleteEdges {s(p, q)}` (every vertex of `w'` is `≠ s`, every edge is in `H`, hence `≠ s(a', b')` since `¬ H.Adj a b`!)!
        have hlift_w' : ∀ {x1 x2 : V} (r : (H.deleteEdges {s(s, a)}).Walk x1 x2),
            (∀ z ∈ r.support, z ≠ s) → ∀ (hx1 : x1 ≠ s) (hx2 : x2 ≠ s),
            (J.deleteEdges {s(p, q)}).Reachable ⟨x1, hx1⟩ ⟨x2, hx2⟩ := by
          intro x1 x2 r
          induction r with
          | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
          | @cons x1 z x2 hxz r' ih =>
            intro hns hx1 hx2
            have hz_ne : z ≠ s := hns z (by simp [SimpleGraph.Walk.start_mem_support])
            have hxzH : H.Adj x1 z := (SimpleGraph.deleteEdges_adj.1 hxz).1
            have hstep : (J.deleteEdges {s(p, q)}).Adj ⟨x1, hx1⟩ ⟨z, hz_ne⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨Or.inl hxzH, fun hm => ?_⟩
              simp only [𝒩                    , Sym2.eq_iff] at hm
              rcases h_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hx1a : x1 = a := congrArg Subtype.val h1
                have hzb : z = b := congrArg Subtype.val h2
                exact hnot_ab (by rw [hx1a, hzb] at hxzH; exact hxzH)
              · have hx1b : x1 = b := congrArg Subtype.val h1
                have hza : z = a := congrArg Subtype.val h2
                exact hnot_ab (by rw [hx1b, hza] at hxzH; exact hxzH.symm)
              · have hx1b : x1 = b := congrArg Subtype.val h1
                have hza : z = a := congrArg Subtype.val h2
                exact hnot_ab (by rw [hx1b, hza] at hxzH; exact hxzH.symm)
              · have hx1a : x1 = a := congrArg Subtype.val h1
                have hzb : z = b := congrArg Subtype.val h2
                exact hnot_ab (by rw [hx1a, hzb] at hxzH; exact hxzH)
            exact hstep.reachable.trans (ih (fun w hw => hns w (by simp [hw])) hz_ne hx2)
        have hr := hlift_w' w' (fun z hz hzs => hs_not_w' (hzs ▸ hz)) hbs_ne has_ne
        rcases h_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr.symm
        · exact hr
    · -- `H.Adj p.1 q.1` and `s(p, q) ≠ s(a', b')`: lift a simple path of `H.deleteEdges {s(p.1, q.1)}`!
      have hpqH : H.Adj p.1 q.1 := by
        rcases hpq with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hH
        · exact False.elim (h_ab (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact False.elim (h_ab (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
      rcases (hbr p.1 q.1 hpqH).exists_isPath with ⟨w, hw⟩
      refine hpath_to_J {s(p.1, q.1)} {s(p, q)} ?_ ?_ w hw p.2 q.2
      · intro u1 u2 _ hnot hm
        apply hnot
        simp only [𝒩                    , Sym2.eq_iff] at hm ⊢
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro hm; simp only [𝒩                    , Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h_ab (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact h_ab (Or.inr ⟨h2.symm, h1.symm⟩)
  -- Degrees in `J`: `deg J p = deg H p.1` for EVERY `p : V'`!
  have hJ_deg : ∀ p : V', deg J p = deg H p.1 := by
    intro p
    rw [deg_eq_card_filter, deg_eq_card_filter]
    by_cases hpa : p.1 = a
    · refine 𝒲               (fun (q : V') _ => if q.1 = b then s else q.1) ?_ ?_ ?_
      · intro q hq
        simp only [𝒜                , 𝒞              , true_and, J, hpa] at hq ⊢
        split_ifs with hqb
        · exact hsa.symm
        · rcases hq with hH | h2 | ⟨h1, _⟩
          · exact hH
          · exact False.elim (hqb h2)
          · exact False.elim (hab_ne h1)
      · intro q₁ _ q₂ _ heq
        split_ifs at heq with h1 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exact False.elim (q₂.2 heq.symm)
        · exact False.elim (q₁.2 heq)
        · exact Subtype.ext heq
      · intro w hw
        simp only [𝒜                , 𝒞              , true_and, hpa] at hw
        by_cases hws : w = s
        · exact ⟨b', by simp [J, hpa, b'], by simp [b', hws]⟩
        · have hwb : w ≠ b := fun h => hnot_ab (h ▸ hw)
          exact ⟨⟨w, hws⟩, by simp [J, hpa, hw], by simp [hwb]⟩
    · by_cases hpb : p.1 = b
      · refine 𝒲               (fun (q : V') _ => if q.1 = a then s else q.1) ?_ ?_ ?_
        · intro q hq
          simp only [𝒜                , 𝒞              , true_and, J, hpb] at hq ⊢
          split_ifs with hqa
          · exact hsb.symm
          · rcases hq with hH | ⟨h1, _⟩ | h2
            · exact hH
            · exact False.elim (hab_ne h1.symm)
            · exact False.elim (hqa h2)
        · intro q₁ _ q₂ _ heq
          split_ifs at heq with h1 h2
          · exact Subtype.ext (h1.trans h2.symm)
          · exact False.elim (q₂.2 heq.symm)
          · exact False.elim (q₁.2 heq)
          · exact Subtype.ext heq
        · intro w hw
          simp only [𝒜                , 𝒞              , true_and, hpb] at hw
          by_cases hws : w = s
          · exact ⟨a', by simp [J, hpb, a'], by simp [a', hws]⟩
          · have hwa : w ≠ a := fun h => hnot_ab (h ▸ hw.symm)
            exact ⟨⟨w, hws⟩, by simp [J, hpb, hw], by simp [hwa]⟩
      · refine 𝒲               (fun (q : V') _ => q.1) ?_ ?_ ?_
        · intro q hq
          simp only [𝒜                , 𝒞              , true_and, J] at hq ⊢
          rcases hq with hH | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hH
          · exact False.elim (hpa h1)
          · exact False.elim (hpb h1)
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro w hw
          simp only [𝒜                , 𝒞              , true_and] at hw
          have hws : w ≠ s := fun h => by
            rw [h] at hw; rcases (hs_nbrs p.1).1 hw.symm with h1 | h2
            · exact hpa h1
            · exact hpb h2
          exact ⟨⟨w, hws⟩, by simp [J, hw], rfl⟩
  have hJ_23 : IsTwoThree J := fun p => by rw [hJ_deg p]; exact hH p.1
  have hJ_terms : (terminals J).card = k_pred := by
    have hcard_er : ((terminals H).erase s).card = k_pred := by
      rw [𝒿                        hsT, hterm]; omega
    rw [← hcard_er]
    refine 𝒲               (fun (p : V') _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [mem_terminals_iff, hJ_deg] at hp
      exact 𝒶.2                ⟨p.2, (mem_terminals_iff H p.1).2 hp⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      rcases 𝒶.1                hw with ⟨hws, hwT⟩
      exact ⟨⟨w, hws⟩, by rw [mem_terminals_iff, hJ_deg]; exact (mem_terminals_iff H w).1 hwT, rfl⟩
  -- Apply outer IH (`k_pred`) to `J`!
  rcases ih_k V' J hJ_conn hJ_br hJ_23 hJ_terms with
    ⟨M_J, hM_JJ, hM_Jdeg, hM_Jexp, Q_J, hQ_Jterms⟩
  have hQ_Jprops := good_matching_props J M_J hJ_23 hM_JJ hM_Jdeg
    (hJ_terms ▸ hk_pred_ge2) (by rw [hJ_terms]; exact hM_Jexp) Q_J hQ_Jterms
  have hM_J_uniq := (deg_le_one_iff M_J).1 hM_Jdeg
  -- Pick a fixed terminal `t₀ ∈ terminals J` (exists since `k_pred ≥ 2`).
  have ht₀_ex : (terminals J).Nonempty := 𝒦.1               (by omega)
  rcases ht₀_ex with ⟨t₀, ht₀J⟩
  have ht₀_in_QJ : t₀ ∈ Q_J.supp := hQ_Jterms t₀ ht₀J
  -- Helper for parity completion after Lemma 3.3!
  have hfinish_parity : ∀ (M : SimpleGraph V), M ≤ H → (∀ v : V, deg M v ≤ 1) →
      (exposed M).card = k_pred + 1 - 2 →
      (∀ w : V, w ∈ terminals H → w ≠ s → (H \ M).Reachable t₀.1 w) →
      (∀ v : V, deg M v = 0 → (H \ M).Reachable t₀.1 v) →
      ∃ M' : SimpleGraph V, M' ≤ H ∧ (∀ v : V, deg M' v ≤ 1) ∧
        (exposed M').card = k_pred + 1 - 2 ∧
        ∃ L : (H \ M').ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
    intro M hMH hMdeg hMexp hterms_in hexp_in
    let Q' := (H \ M).connectedComponentMk t₀.1
    have hhand := component_handshaking H M hH hMH hMdeg Q'
    dsimp only at hhand
    set S_Q' : Finset V := 𝒢.filter           (fun v : V => v ∈ Q'.supp)
    have hz_eq : (S_Q'.filter (fun v : V => deg M v = 0)).card = k_pred + 1 - 2 := by
      rw [← hMexp]; congr 1; ext v
      simp only [S_Q', 𝒜                , 𝒞              , true_and, mem_exposed_iff,
        SimpleGraph.ConnectedComponent.mem_supp_iff, Q']
      exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.ConnectedComponent.sound (hexp_in v h).symm, h⟩⟩
    have ht_sub : S_Q'.filter (fun v : V => deg H v = 2) ⊆ terminals H := by
      intro v hv; exact (mem_terminals_iff H v).2 (𝒜.1                 hv).2
    have ht_sup : (terminals H).erase s ⊆ S_Q'.filter (fun v : V => deg H v = 2) := by
      intro v hv
      rcases 𝒶.1                hv with ⟨hvs, hvT⟩
      refine 𝒜.2                 ⟨𝒜.2                 ⟨𝒞               _, ?_⟩, (mem_terminals_iff H v).1 hvT⟩
      exact SimpleGraph.ConnectedComponent.sound (hterms_in v hvT hvs).symm
    have ht_ge : k_pred ≤ (S_Q'.filter (fun v : V => deg H v = 2)).card := by
      have := 𝓀                   ht_sup
      rw [𝒿                        hsT, hterm] at this
      omega
    have ht_le : (S_Q'.filter (fun v : V => deg H v = 2)).card ≤ k_pred + 1 := by
      rw [← hterm]; exact 𝓀                   ht_sub
    rcases hhand with ⟨_, _, heq⟩
    have ht_eq : (S_Q'.filter (fun v : V => deg H v = 2)).card = k_pred + 1 := by omega
    have hEqT : S_Q'.filter (fun v : V => deg H v = 2) = terminals H :=
      𝓑                              ht_sub (by omega)
    refine ⟨M, hMH, hMdeg, hMexp, Q', fun u hu => ?_⟩
    rw [← hEqT] at hu
    exact (𝒜.1                 (𝒜.1                 hu).1).2
  -- Check whether `a' - b'` is matched in `M_J`.
  by_cases hMJ_ab : M_J.Adj a' b'
  · -- Branch 2: `M_J.Adj a' b'`. Replace `a'-b'` by `s-a` (leaving `b` exposed) or `s-b` (if `a' ∈ Q_J`, leaving `a` exposed)!
    -- Actually notice: our helper `hfinish_branch2` handles BOTH `(a, b)` and `(b, a)` identically!
    -- Pick `a₁, b₁` such that if `b' ∈ Q_J.supp` then `b₁ = b` else `b₁ = b` (wait: we only need `a₁` matched to `s`, `b₁` exposed, and check `by_cases hb1 : b₁ ∈ Q`!).
    --Wait: if `a' ∈ Q_J.supp`, we want `a` exposed (`M` matches `s-b`, so `s-a ∈ H \ M` attaches `s` to `a ∈ Q`!)!
    -- If `b' ∈ Q_J.supp`, we want `b` exposed (`M` matches `s-a`, so `s-b ∈ H \ M` attaches `s` to `b ∈ Q`!)!
    -- If NEITHER `a', b' ∈ Q_J.supp`, we STILL match `s-a` (exposing `b`) and check `by_cases hbQ : b ∈ Q`:
    --   if `b ∈ Q`, then `s-b ∈ H \ M` puts `s ∈ Q` too -> DONE!
    --   if `b ∉ Q`, then `b` is the unique exposed vertex outside `Q` and `deg N b = 1` -> Lemma 3.3 + `hfinish_parity` -> DONE!
    -- OH!! Look! We ONLY need to swap `(a, b)` when `a' ∈ Q_J.supp` (so in all cases, replace `a₁-b₁` by `s-a₁`, exposing `b₁`!)!
    have hbranch2 : ∀ (a₁ b₁ : V) (ha₁ : a₁ ≠ s) (hb₁ : b₁ ≠ s),
        (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a) →
        M_J.Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ →
        ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
          (exposed M).card = k_pred + 1 - 2 ∧
          ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
      intro a₁ b₁ ha₁ hb₁ hsym hMJ_1
      have hsa₁ : H.Adj s a₁ := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsa; exact hsb
      have hsb₁ : H.Adj s b₁ := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsb; exact hsa
      have ha₁b₁_ne : a₁ ≠ b₁ := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab_ne; exact hab_ne.symm
      have hb₁3 : deg H b₁ = 3 := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb3; exact ha3
      let M : SimpleGraph V :=
        { Adj := fun p q =>
            (p = s ∧ q = a₁) ∨ (p = a₁ ∧ q = s) ∨
            ∃ (hp : p ≠ s) (hq : q ≠ s),
              M_J.Adj ⟨p, hp⟩ ⟨q, hq⟩ ∧ ¬ ((p = a₁ ∧ q = b₁) ∨ (p = b₁ ∧ q = a₁))
          symm := ⟨fun p q h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM, hne⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨hq, hp, hM.symm, fun h => hne (by tauto)⟩)⟩
          loopless := ⟨fun p h => by
            rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hp, _, hM, _⟩
            · exact ha₁ h.symm
            · exact ha₁ h
            · exact M_J.loopless.irrefl ⟨p, hp⟩ hM⟩ }
      have hMH : M ≤ H := by
        intro p q h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp, hq, hM, hne⟩
        · exact hsa₁
        · exact hsa₁.symm
        · rcases hM_JJ hM with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hH
          · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact False.elim (hne (Or.inl ⟨h1, h2⟩))
            · exact False.elim (hne (Or.inr ⟨h1, h2⟩))
          · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact False.elim (hne (Or.inr ⟨h1, h2⟩))
            · exact False.elim (hne (Or.inl ⟨h1, h2⟩))
      have hM_adj_s : ∀ z : V, M.Adj s z ↔ z = a₁ := fun z =>
        ⟨fun h => by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨hp, _, _, _⟩
          · exact h2
          · exact False.elim (ha₁ h1.symm)
          · exact False.elim (hp rfl),
         fun h => Or.inl ⟨rfl, h⟩⟩
      have hM_adj_a1 : ∀ z : V, M.Adj a₁ z ↔ z = s := fun z =>
        ⟨fun h => by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, hz, hM, hne⟩
          · exact False.elim (ha₁ h1)
          · exact h2
          · have hzb : (⟨z, hz⟩ : V') = ⟨b₁, hb₁⟩ := hM_J_uniq ⟨a₁, ha₁⟩ ⟨z, hz⟩ ⟨b₁, hb₁⟩ hM hMJ_1
            exact False.elim (hne (Or.inl ⟨rfl, congrArg Subtype.val hzb⟩)),
         fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
      have hM_adj_b1 : ∀ z : V, ¬ M.Adj b₁ z := fun z h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hz, hM, hne⟩
        · exact hb₁ h1
        · exact ha₁b₁_ne h1.symm
        · have hza : (⟨z, hz⟩ : V') = ⟨a₁, ha₁⟩ := hM_J_uniq ⟨b₁, hb₁⟩ ⟨z, hz⟩ ⟨a₁, ha₁⟩ hM hMJ_1.symm
          exact hne (Or.inr ⟨rfl, congrArg Subtype.val hza⟩)
      have hM_adj_other : ∀ (p : V) (hps : p ≠ s), p ≠ a₁ → p ≠ b₁ →
          ∀ z : V, M.Adj p z ↔ ∃ hz : z ≠ s, M_J.Adj ⟨p, hps⟩ ⟨z, hz⟩ := by
        intro p hps hpa1 hpb1 z
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hz, hM, _⟩)
          · exact False.elim (hps h)
          · exact False.elim (hpa1 h)
          · exact ⟨hz, hM⟩
        · rintro ⟨hz, hM⟩
          exact Or.inr (Or.inr ⟨hps, hz, hM, fun h => by
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpa1 h1; exact hpb1 h1⟩)
      have hM_deg : ∀ v : V, deg M v ≤ 1 := by
        rw [deg_le_one_iff]
        intro p q r hpq hpr
        by_cases hps : p = s
        · rw [hps] at hpq hpr; rw [(hM_adj_s q).1 hpq, (hM_adj_s r).1 hpr]
        · by_cases hpa1 : p = a₁
          · rw [hpa1] at hpq hpr; rw [(hM_adj_a1 q).1 hpq, (hM_adj_a1 r).1 hpr]
          · by_cases hpb1 : p = b₁
            · rw [hpb1] at hpq; exact False.elim (hM_adj_b1 q hpq)
            · rcases (hM_adj_other p hps hpa1 hpb1 q).1 hpq with ⟨hq, hM1⟩
              rcases (hM_adj_other p hps hpa1 hpb1 r).1 hpr with ⟨hr, hM2⟩
              exact congrArg Subtype.val (hM_J_uniq ⟨p, hps⟩ ⟨q, hq⟩ ⟨r, hr⟩ hM1 hM2)
      have hexp_iff : ∀ w : V, deg M w = 0 ↔
          w = b₁ ∨ ∃ hw : w ≠ s, deg M_J ⟨w, hw⟩ = 0 := by
        intro w
        by_cases hws : w = s
        · rw [hws]
          have hpos : 0 < deg M s := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨a₁, by simp [hM_adj_s]⟩
          exact ⟨fun h0 => by omega, fun h => by
            rcases h with h1 | ⟨h1, _⟩; exact False.elim (hb₁ h1.symm); exact False.elim (h1 rfl)⟩
        · by_cases hwa1 : w = a₁
          · rw [hwa1]
            have hpos1 : 0 < deg M a₁ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨s, by simp [hM_adj_a1]⟩
            have hpos2 : 0 < deg M_J ⟨a₁, ha₁⟩ := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨⟨b₁, hb₁⟩, by simp [hMJ_1]⟩
            exact ⟨fun h0 => by omega, fun h => by
              rcases h with h1 | ⟨_, h0⟩; exact False.elim (ha₁b₁_ne h1); omega⟩
          · by_cases hwb1 : w = b₁
            · rw [hwb1]
              have h0 : deg M b₁ = 0 := by
                rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
                intro z _ hz; exact hM_adj_b1 z hz
              exact ⟨fun _ => Or.inl rfl, fun _ => h0⟩
            · have hiff := hM_adj_other w hws hwa1 hwb1
              have hdeg_eq : deg M w = deg M_J ⟨w, hws⟩ := by
                rw [deg_eq_card_filter, deg_eq_card_filter]
                refine 𝒲               (fun z hz => ⟨z, ((hiff z).1 (𝒜.1                 hz).2).1⟩) ?_ ?_ ?_
                · intro z hz; exact 𝒜.2                 ⟨𝒞               _, ((hiff z).1 (𝒜.1                 hz).2).2⟩
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro z hz; exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, (hiff z.1).2 ⟨z.2, (𝒜.1                 hz).2⟩⟩, Subtype.ext rfl⟩
              rw [hdeg_eq]
              exact ⟨fun h => Or.inr ⟨hws, h⟩, fun h => by
                rcases h with h1 | ⟨_, h2⟩; exact False.elim (hwb1 h1); exact h2⟩
      have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
        have hEq : exposed M = insert b₁ ((exposed M_J).image Subtype.val) := by
          ext w; simp only [mem_exposed_iff, 𝒬                , 𝒯               , hexp_iff]
          constructor
          · rintro (rfl | ⟨hw, h0⟩); exact Or.inl rfl; exact Or.inr ⟨⟨w, hw⟩, h0, rfl⟩
          · rintro (rfl | ⟨p, h0, rfl⟩); exact Or.inl rfl; exact Or.inr ⟨p.2, h0⟩
        have hb1_not : b₁ ∉ (exposed M_J).image Subtype.val := by
          simp only [𝒯               , mem_exposed_iff]
          rintro ⟨p, hp0, hpb⟩
          have : p = ⟨b₁, hb₁⟩ := Subtype.ext hpb
          subst this
          have hpos : 0 < deg M_J ⟨b₁, hb₁⟩ := by
            rw [deg_eq_card_filter]; exact 𝒦.2               ⟨⟨a₁, ha₁⟩, by simp [hMJ_1.symm]⟩
          omega
        rw [hEq, 𝒷                            hb1_not,
          𝒪                              _ Subtype.val_injective, hM_Jexp]
        omega
      -- Every `(J \ M_J)`-edge stays in `H \ M` (since `a₁-b₁ ∈ M_J`)!
      have hlift : ∀ p q : V', (J \ M_J).Reachable p q → (H \ M).Reachable p.1 q.1 := by
        intro p q hr
        rcases hr with ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u1 u2 c hu _ ih =>
          have hnot_ab1 : ¬ ((u1.1 = a₁ ∧ u2.1 = b₁) ∨ (u1.1 = b₁ ∧ u2.1 = a₁)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hu.2 (by rw [show u1 = ⟨a₁, ha₁⟩ from Subtype.ext h1, show u2 = ⟨b₁, hb₁⟩ from Subtype.ext h2]; exact hMJ_1)
            · exact hu.2 (by rw [show u1 = ⟨b₁, hb₁⟩ from Subtype.ext h1, show u2 = ⟨a₁, ha₁⟩ from Subtype.ext h2]; exact hMJ_1.symm)
          have huH : H.Adj u1.1 u2.1 := by
            rcases hu.1 with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hH
            · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hnot_ab1 (Or.inl ⟨h1, h2⟩))
              · exact False.elim (hnot_ab1 (Or.inr ⟨h1, h2⟩))
            · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hnot_ab1 (Or.inr ⟨h1, h2⟩))
              · exact False.elim (hnot_ab1 (Or.inl ⟨h1, h2⟩))
          have hu_notM : ¬ M.Adj u1.1 u2.1 := by
            rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hM, _⟩)
            · exact u1.2 h
            · exact u2.2 h
            · exact hu.2 hM
          exact (SimpleGraph.Adj.reachable (G := H \ M) ⟨huH, hu_notM⟩).trans ih
      let Q := (H \ M).connectedComponentMk t₀.1
      have hQJ_sub_Q : ∀ p : V', p ∈ Q_J.supp → p.1 ∈ Q.supp := by
        intro p hp
        have hrJ : (J \ M_J).Reachable t₀ p :=
          SimpleGraph.ConnectedComponent.exact (ht₀_in_QJ.trans hp.symm)
        exact SimpleGraph.ConnectedComponent.sound (hlift t₀ p hrJ).symm
      have hterms_ne_s : ∀ w : V, w ∈ terminals H → w ≠ s → w ∈ Q.supp := by
        intro w hwT hws
        have hwTJ : (⟨w, hws⟩ : V') ∈ terminals J := by
          rw [mem_terminals_iff, hJ_deg]; exact (mem_terminals_iff H w).1 hwT
        exact hQJ_sub_Q ⟨w, hws⟩ (hQ_Jterms ⟨w, hws⟩ hwTJ)
      have hsb₁_HM : (H \ M).Adj s b₁ := by
        refine ⟨hsb₁, ?_⟩
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _, _⟩)
        · exact ha₁b₁_ne h.symm
        · exact ha₁ h.symm
        · exact h rfl
      by_cases hb1Q : b₁ ∈ Q.supp
      · -- `b₁ ∈ Q.supp` -> `s-b₁ ∈ H \ M` puts `s ∈ Q.supp` too -> ALL `k` terminals in `Q`!
        have hsQ : s ∈ Q.supp := (Q.mem_supp_congr_adj hsb₁_HM).2 hb1Q
        refine ⟨M, hMH, hM_deg, hexp_card, Q, fun w hwT => ?_⟩
        by_cases hws : w = s
        · exact hws ▸ hsQ
        · exact hterms_ne_s w hwT hws
      · -- `b₁ ∉ Q.supp`: apply Lemma 3.3 (`x = b₁`) + parity!
        have hM_exp_cond : ∀ v : V, deg M v = 0 → v = b₁ ∨ v ∈ Q.supp := by
          intro v hv0
          rcases (hexp_iff v).1 hv0 with rfl | ⟨hvs, hMJ0⟩
          · exact Or.inl rfl
          · exact Or.inr (hQJ_sub_Q ⟨v, hvs⟩ (hQ_Jprops.2.1 ⟨v, hvs⟩ hMJ0))
        have hN_exp_cond : ∀ v : V, deg N v = 0 → v ∈ Q.supp := by
          intro v hv0
          have hv2 : deg H v = 2 := (hH v).resolve_right fun h3 => by have := hNdeg3 v h3; omega
          have hvs : v ≠ s := fun h => by rw [h] at hv0; omega
          exact hterms_ne_s v ((mem_terminals_iff H v).2 hv2) hvs
        rcases alternating_path_move H M N hMH hNH hM_deg hNdeg t₀.1 b₁ hb1Q
            ((hexp_iff b₁).2 (Or.inl rfl)) (hNdeg3 b₁ hb₁3) hM_exp_cond hN_exp_cond with
          ⟨M', hM'H, hM'deg, hM'exp, hQ_stay, hM'exp_in⟩
        refine hfinish_parity M' hM'H hM'deg (hM'exp.trans hexp_card) ?_ ?_
        · intro w hwT hws; exact hQ_stay w (hterms_ne_s w hwT hws)
        · intro v hv0; exact hQ_stay v (hM'exp_in v hv0)
    exact hbranch2 a b has_ne hbs_ne (Or.inl ⟨rfl, rfl⟩) hMJ_ab
  · -- Branch 1: `¬ M_J.Adj a' b'`. Direct lift of `M_J` to `V`! `s` is exposed!
    let M : SimpleGraph V :=
      { Adj := fun p q => ∃ (hp : p ≠ s) (hq : q ≠ s), M_J.Adj ⟨p, hp⟩ ⟨q, hq⟩
        symm := ⟨fun p q ⟨hp, hq, h⟩ => ⟨hq, hp, h.symm⟩⟩
        loopless := ⟨fun p ⟨hp, _, h⟩ => M_J.loopless.irrefl ⟨p, hp⟩ h⟩ }
    have hMH : M ≤ H := by
      intro p q ⟨hp, hq, hM⟩
      rcases hM_JJ hM with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hH
      · exact False.elim (hMJ_ab (by rw [show a' = ⟨p, hp⟩ from Subtype.ext h1.symm, show b' = ⟨q, hq⟩ from Subtype.ext h2.symm]; exact hM))
      · exact False.elim (hMJ_ab (by rw [show a' = ⟨q, hq⟩ from Subtype.ext h2.symm, show b' = ⟨p, hp⟩ from Subtype.ext h1.symm]; exact hM.symm))
    have hM_deg_eq : ∀ w : V, deg M w = if hw : w = s then 0 else deg M_J ⟨w, hw⟩ := by
      intro w
      split_ifs with hws
      · subst hws
        rw [deg_eq_card_filter, 𝒽                  , 𝒳                         ]
        rintro z _ ⟨h, _, _⟩; exact h rfl
      · rw [deg_eq_card_filter, deg_eq_card_filter]
        refine 𝒲               (fun z hz => ⟨z, (𝒜.1                 hz).2.2.1⟩) ?_ ?_ ?_
        · intro z hz
          rcases (𝒜.1                 hz).2 with ⟨_, _, hM⟩
          exact 𝒜.2                 ⟨𝒞               _, hM⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro z hz
          exact ⟨z.1, 𝒜.2                 ⟨𝒞               _, hws, z.2, (𝒜.1                 hz).2⟩, Subtype.ext rfl⟩
    have hM_deg : ∀ w : V, deg M w ≤ 1 := fun w => by
      rw [hM_deg_eq w]; split_ifs; omega; exact hM_Jdeg _
    have hexp_card : (exposed M).card = k_pred + 1 - 2 := by
      have hEq : exposed M = insert s ((exposed M_J).image Subtype.val) := by
        ext w
        simp only [mem_exposed_iff, 𝒬                , 𝒯               , hM_deg_eq]
        by_cases hws : w = s
        · simp [hws]
        · simp only [hws, ↓reduceDIte, false_or]
          exact ⟨fun h => ⟨⟨w, hws⟩, h, rfl⟩, fun ⟨p, hp0, hp⟩ => by
            have : p = ⟨w, hws⟩ := Subtype.ext hp; rwa [← this]⟩
      have hs_not : s ∉ (exposed M_J).image Subtype.val := by
        simp only [𝒯               ]; rintro ⟨p, _, hp⟩; exact p.2 hp
      rw [hEq, 𝒷                            hs_not,
        𝒪                              _ Subtype.val_injective, hM_Jexp]
      omega
    have hsa_HM : (H \ M).Adj s a := ⟨hsa, fun ⟨h, _, _⟩ => h rfl⟩
    have hsb_HM : (H \ M).Adj s b := ⟨hsb, fun ⟨h, _, _⟩ => h rfl⟩
    have hlift : ∀ p q : V', (J \ M_J).Reachable p q → (H \ M).Reachable p.1 q.1 := by
      intro p q hr
      rcases hr with ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u1 u2 c hu _ ih =>
        have hstep : (H \ M).Reachable u1.1 u2.1 := by
          rcases hu.1 with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact SimpleGraph.Adj.reachable ⟨hH, fun ⟨_, _, hM⟩ => hu.2 hM⟩
          · rw [h1, h2]; exact hsa_HM.reachable.symm.trans hsb_HM.reachable
          · rw [h1, h2]; exact hsb_HM.reachable.symm.trans hsa_HM.reachable
        exact hstep.trans ih
    let Q := (H \ M).connectedComponentMk t₀.1
    have hQJ_sub_Q : ∀ p : V', p ∈ Q_J.supp → p.1 ∈ Q.supp := by
      intro p hp
      have hrJ : (J \ M_J).Reachable t₀ p :=
        SimpleGraph.ConnectedComponent.exact (ht₀_in_QJ.trans hp.symm)
      exact SimpleGraph.ConnectedComponent.sound (hlift t₀ p hrJ).symm
    have hterms_ne_s : ∀ w : V, w ∈ terminals H → w ≠ s → w ∈ Q.supp := by
      intro w hwT hws
      have hwTJ : (⟨w, hws⟩ : V') ∈ terminals J := by
        rw [mem_terminals_iff, hJ_deg]; exact (mem_terminals_iff H w).1 hwT
      exact hQJ_sub_Q ⟨w, hws⟩ (hQ_Jterms ⟨w, hws⟩ hwTJ)
    by_cases hsQ : s ∈ Q.supp
    · refine ⟨M, hMH, hM_deg, hexp_card, Q, fun w hwT => ?_⟩
      by_cases hws : w = s
      · exact hws ▸ hsQ
      · exact hterms_ne_s w hwT hws
    · -- `s ∉ Q.supp`: apply Lemma 3.3 (`x = s`) + parity!
      have hM_exp_cond : ∀ v : V, deg M v = 0 → v = s ∨ v ∈ Q.supp := by
        intro v hv0
        rw [hM_deg_eq v] at hv0
        split_ifs at hv0 with hvs
        · exact Or.inl hvs
        · exact Or.inr (hQJ_sub_Q ⟨v, hvs⟩ (hQ_Jprops.2.1 ⟨v, hvs⟩ hv0))
      have hN_exp_cond : ∀ v : V, deg N v = 0 → v ∈ Q.supp := by
        intro v hv0
        have hv2 : deg H v = 2 := (hH v).resolve_right fun h3 => by have := hNdeg3 v h3; omega
        have hvs : v ≠ s := fun h => by rw [h] at hv0; omega
        exact hterms_ne_s v ((mem_terminals_iff H v).2 hv2) hvs
      rcases alternating_path_move H M N hMH hNH hM_deg hNdeg t₀.1 s hsQ
          (by rw [hM_deg_eq s]; simp) hNs1 hM_exp_cond hN_exp_cond with
        ⟨M', hM'H, hM'deg, hM'exp, hQ_stay, hM'exp_in⟩
      refine hfinish_parity M' hM'H hM'deg (hM'exp.trans hexp_card) ?_ ?_
      · intro w hwT hws; exact hQ_stay w (hterms_ne_s w hwT hws)
      · intro v hv0; exact hQ_stay v (hM'exp_in v hv0)


/-- Theorem 1.3 (Ma, arXiv:2608.25385v3): Every finite connected bridgeless `{2, 3}`-graph `H`
with `k ≥ 2` terminals has a matching `M ≤ H` exposing exactly `k - 2` vertices such that all `k`
terminals lie in one connected component of `H \ M`. -/
private lemma thm_1_3 :
    ∀ k : ℕ, 2 ≤ k →
    ∀ n : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      𝒴            V = n → H.Connected → IsBridgeless H → IsTwoThree H →
      (terminals H).card = k →
      ∃ M : SimpleGraph V, M ≤ H ∧ (∀ v : V, deg M v ≤ 1) ∧
        (exposed M).card = k - 2 ∧
        ∃ L : (H \ M).ConnectedComponent, ∀ u ∈ terminals H, u ∈ L.supp := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k_pred ih_k =>
    intro hk
    by_cases hk2 : k_pred + 1 = 2
    · intro n V _ _ H _ hconn hbr hH hterm
      rw [hk2] at hterm ⊢
      exact thm_1_3_base_two H hconn hbr hH hterm
    · have hk3 : 3 ≤ k_pred + 1 := by omega
      have hk_pred_ge2 : 2 ≤ k_pred := by omega
      have ih_k' : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (H' : SimpleGraph V'), Thm13Spec k_pred V' H' :=
        fun V' _ _ H' => ih_k hk_pred_ge2 (𝒴            V') V' H' rfl
      intro n
      induction n using 𝓩                       with
      | h n ih_n =>
        intro V _ _ H hcardV hconn hbr hH hterm
        by_cases hadj_t : ∃ u v : V, u ∈ terminals H ∧ v ∈ terminals H ∧ H.Adj u v
        · exact thm_1_3_red1 k_pred hk_pred_ge2 ih_k' V H hconn hbr hH hterm hadj_t
        · push Not at hadj_t
          by_cases htri : ∃ s ∈ terminals H, ∃ a b : V, H.Adj s a ∧ H.Adj s b ∧ H.Adj a b
          · have ih_n' : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], 𝒴            V' < n →
                ∀ (H' : SimpleGraph V'), Thm13Spec (k_pred + 1) V' H' :=
              fun V' _ _ hlt H' => ih_n (𝒴            V') hlt V' H' rfl
            exact thm_1_3_red2 k_pred hk3 n ih_n' V H hcardV hconn hbr hH hterm hadj_t htri
          · push Not at htri
            exact thm_1_3_red3 k_pred hk3 hk_pred_ge2 ih_k' V H hconn hbr hH hterm hadj_t htri

/-- Fragile graph: removing the edges of any cycle disconnects the graph. -/
private def IsFragile {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ (G \ p.toSubgraph.spanningCoe).Connected

/-- Theorem 1.4 (Ma, arXiv:2608.25385v3): Every finite connected simple fragile subcubic graph
decomposes into a spanning tree and a matching. -/
private lemma fragile_subcubic_decomp :
    ∀ n : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      𝒴            V = n → G.Connected → (∀ v : V, deg G v ≤ 3) → IsFragile G →
      ∃ T M : SimpleGraph V, T ⊔ M = G ∧ Disjoint T M ∧ T.IsTree ∧ (∀ v : V, deg M v ≤ 1) := by
  intro n
  induction n using 𝓩                       with
  | h n ih =>
    intro V _ _ G hcardV hconn hsubc hfrag
    classical
    -- Case 1: `G` is acyclic -> `G` is already a spanning tree, `M = ⊥`!
    by_cases hacyc : G.IsAcyclic
    · refine ⟨G, ⊥, sup_bot_eq G, disjoint_bot_right, ⟨hconn, hacyc⟩, fun v => ?_⟩
      rw [deg_eq_card_filter]
      simp
    · -- Case 2: `G` has a bridge `s(u, v)` -> split into 2 smaller components and apply IH!
      by_cases hbr : IsBridgeless G
      · -- Case 3: `G` is bridgeless, connected, subcubic, and contains a cycle!
        -- First show `G` is a `{2, 3}`-graph (`deg G v ≥ 2` for all `v`).
        have hG23 : IsTwoThree G := by
          intro v
          have hle3 := hsubc v
          have hge2 : 2 ≤ deg G v := by
            by_contra hlt2
            have hcases : deg G v = 0 ∨ deg G v = 1 := by omega
            rcases hcases with h0 | h1
            · -- `deg G v = 0` and `G.Connected` -> `V = {v}` -> `G.IsAcyclic`!
              have hV1 : ({v} : Finset V) = 𝒢           :=
                eq_univ_of_closed_adj G hconn {v} ⟨v, 𝓃                         v⟩ (fun a ha b hab => by
                  rw [𝒥.1                    ha] at hab
                  have : 0 < deg G v := by rw [deg_eq_card_filter]; exact 𝒦.2               ⟨b, by simp [hab]⟩
                  omega)
              have hsub : Subsingleton V := ⟨fun x y => by
                have hx : x ∈ ({v} : Finset V) := hV1.symm ▸ 𝒞               x
                have hy : y ∈ ({v} : Finset V) := hV1.symm ▸ 𝒞               y
                rw [𝒥.1                    hx, 𝒥.1                    hy]⟩
              exact hacyc SimpleGraph.IsAcyclic.of_subsingleton
            · -- `deg G v = 1`: unique neighbor `w`, then `s(v, w)` is a bridge!
              rcases deg_eq_one_exists_unique G h1 with ⟨w, hvw, hw_uniq⟩
              rcases hbr v w hvw with ⟨p⟩
              cases p with
              | nil => exact hvw.ne rfl
              | @cons _ z _ hvz _ =>
                rw [SimpleGraph.deleteEdges_adj] at hvz
                have hzw : z = w := hw_uniq z hvz.1
                subst hzw
                exact hvz.2 (𝓠                 _)
          omega
        -- Subcase 3a: `|(terminals G)| ≤ 1` -> Borse-Waphare on `{v₀}` contradicts fragility!
        by_cases hk2 : 2 ≤ (terminals G).card
        · -- Subcase 3b: `2 ≤ k` -> apply Theorem 1.3!
          rcases thm_1_3 (terminals G).card hk2 n V G hcardV hconn hbr hG23 rfl with
            ⟨M, hMG, hMdeg, hMexp, L, hL_terms⟩
          have hprops := good_matching_props G M hG23 hMG hMdeg hk2 hMexp L hL_terms
          by_cases hallL : ∀ v : V, v ∈ L.supp
          · -- `Q = G \ M` is spanning and a tree!
            have hGM_conn : (G \ M).Connected := by
              haveI : Nonempty V := hconn.nonempty
              refine SimpleGraph.Connected.mk fun u v =>
                SimpleGraph.ConnectedComponent.exact ((hallL u).trans (hallL v).symm)
            have hGM_acyc : (G \ M).IsAcyclic := by
              intro v c hc
              let eIso : (G \ M) ≃g L.toSimpleGraph :=
                { toFun := fun w => ⟨w, hallL w⟩
                  invFun := Subtype.val
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_rel_iff' := fun {x y} => Iff.rfl }
              exact hprops.1.isAcyclic (c.map eIso.toHom) (hc.map eIso.injective)
            refine ⟨G \ M, M, ?_, disjoint_sdiff_self_left, ⟨hGM_conn, hGM_acyc⟩, hMdeg⟩
            ext u v
            simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
            exact ⟨fun h => by rcases h with ⟨hG, _⟩ | hM; exact hG; exact hMG hM,
              fun hG => by by_cases hM : M.Adj u v; exact Or.inr hM; exact Or.inl ⟨hG, hM⟩⟩
          · -- Some vertex `w₀ ∉ L.supp` exists -> Borse-Waphare on `Q = L.toSimpleGraph.spanningCoe` contradicts fragility!
            exfalso
            push Not at hallL
            rcases hallL with ⟨w₀, hw₀⟩
            let Q : SimpleGraph V :=
              { Adj := fun u v => u ∈ L.supp ∧ v ∈ L.supp ∧ (G \ M).Adj u v
                symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
                loopless := ⟨fun u ⟨_, _, h⟩ => (G \ M).loopless.irrefl u h⟩ }
            let S_Q : Finset V := 𝒢.filter           (fun v : V => v ∈ L.supp)
            have hQG : Q ≤ G := fun _ _ ⟨_, _, h⟩ => h.1
            have hQne : S_Q.Nonempty := by
              rcases L.nonempty_supp with ⟨u₀, hu₀⟩
              exact ⟨u₀, 𝒜.2                 ⟨𝒞               _, hu₀⟩⟩
            have hQconn : ∀ u ∈ S_Q, ∀ v ∈ S_Q, Q.Reachable u v := by
              intro u hu v hv
              have huL : u ∈ L.supp := (𝒜.1                 hu).2
              have hvL : v ∈ L.supp := (𝒜.1                 hv).2
              have hlift : ∀ {x y : L.supp}, L.toSimpleGraph.Walk x y → Q.Reachable x.1 y.1 := by
                intro x y w
                induction w with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x y z hxy _ ih =>
                  have hstep : Q.Adj x.1 y.1 := ⟨x.2, y.2, hxy⟩
                  exact hstep.reachable.trans ih
              rcases L.connected_toSimpleGraph ⟨u, huL⟩ ⟨v, hvL⟩ with ⟨w⟩
              exact hlift w
            have hQsupp : ∀ u v : V, Q.Adj u v → u ∈ S_Q ∧ v ∈ S_Q := by
              intro u v ⟨hu, hv, _⟩
              exact ⟨𝒜.2                 ⟨𝒞               _, hu⟩,
                𝒜.2                 ⟨𝒞               _, hv⟩⟩
            have hdeg_out : ∀ v ∉ S_Q, 3 ≤ deg G v := by
              intro v hv
              have hvL : v ∉ L.supp := fun h => hv (𝒜.2                 ⟨𝒞               _, h⟩)
              rw [(hprops.2.2 v hvL).1]
            have hGQ_cyc : ¬ (G \ Q).IsAcyclic := by
              -- Induced graph of `G \ M` on `U := {v : V // v ∉ L.supp}` is nonempty with min degree 2!
              let U := {v : V // v ∉ L.supp}
              haveI : Nonempty U := ⟨⟨w₀, hw₀⟩⟩
              let R : SimpleGraph U := (G \ M).induce {v : V | v ∉ L.supp}
              have hR_deg : ∀ u : U, 2 ≤ deg R u := by
                intro u
                have h2 : deg (G \ M) u.1 = 2 := (hprops.2.2 u.1 u.2).2
                rw [deg_eq_card_filter]
                rw [deg_eq_card_filter] at h2
                have hEq : (𝒢.filter           (fun z : U => R.Adj u z)).card =
                    (𝒢.filter           (fun z : V => (G \ M).Adj u.1 z)).card := by
                  refine 𝒲               (fun z _ => z.1) ?_ ?_ ?_
                  · intro z hz; exact 𝒜.2                 ⟨𝒞               _, (𝒜.1                 hz).2⟩
                  · intro _ _ _ _ h; exact Subtype.ext h
                  · intro z hz
                    have hadj : (G \ M).Adj u.1 z := (𝒜.1                 hz).2
                    have hz_notL : z ∉ L.supp := fun hzL => u.2 ((L.mem_supp_congr_adj hadj).2 hzL)
                    exact ⟨⟨z, hz_notL⟩, 𝒜.2                 ⟨𝒞               _, hadj⟩, rfl⟩
                omega
              have hR_not_acyc := not_isAcyclic_of_min_deg_two R hR_deg
              intro hGQ_acyc
              apply hR_not_acyc
              let fHom : R →g G \ Q :=
                { toFun := Subtype.val
                  map_rel' := fun {x y} hxy => ⟨hxy.1, fun hQ => x.2 hQ.1⟩ }
              exact hGQ_acyc.comap fHom Subtype.val_injective
            rcases borse_waphare G hconn Q hQG S_Q hQne hQconn hQsupp hdeg_out hGQ_cyc with
              ⟨v, p, hp, hGC_conn⟩
            let pG : G.Walk v v := p.mapLe sdiff_le
            have hpG : pG.IsCycle := hp.mapLe sdiff_le
            have hEqC : pG.toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
              ext x y; simp [pG, SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.adj_toSubgraph_mapLe]
            exact hfrag v pG hpG (hEqC ▸ hGC_conn)
        · -- `|(terminals G)| ≤ 1`: apply Borse-Waphare with `Q = ⊥`, `S_Q = {v₀}`!
          exfalso
          have hv₀_ex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → 3 ≤ deg G v := by
            by_cases h0 : (terminals G).card = 0
            · rcases hconn.nonempty with ⟨v₀⟩
              refine ⟨v₀, fun v _ => ?_⟩
              have hv_not2 : deg G v ≠ 2 := fun h2 => by
                have hm : v ∈ terminals G := (mem_terminals_iff G v).2 h2
                have := 𝒦.2               ⟨v, hm⟩; omega
              rw [(hG23 v).resolve_left hv_not2]
            · have h1 : (terminals G).card = 1 := by omega
              rcases 𝓔.1                  h1 with ⟨v₀, hv₀⟩
              refine ⟨v₀, fun v hne => ?_⟩
              have hv_not2 : deg G v ≠ 2 := fun h2 => by
                have hm : v ∈ ({v₀} : Finset V) := hv₀ ▸ (mem_terminals_iff G v).2 h2
                exact hne (𝒥.1                    hm)
              rw [(hG23 v).resolve_left hv_not2]
          rcases hv₀_ex with ⟨v₀, hv₀⟩
          have hGbot : G \ ⊥ = G := by ext; simp
          rcases borse_waphare G hconn ⊥ bot_le {v₀} ⟨v₀, 𝓃                         v₀⟩
              (fun u hu v hv => by rw [𝒥.1                    hu, 𝒥.1                    hv])
              (fun _ _ h => False.elim h)
              (fun v hv => hv₀ v (fun h => hv (𝒥.2                    h)))
              (by rw [hGbot]; exact hacyc) with ⟨v, p, hp, hGC_conn⟩
          let pG : G.Walk v v := p.mapLe sdiff_le
          have hpG : pG.IsCycle := hp.mapLe sdiff_le
          have hEqC : pG.toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
            ext x y; simp [pG, SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.adj_toSubgraph_mapLe]
          exact hfrag v pG hpG (hEqC ▸ hGC_conn)
      · -- `¬ IsBridgeless G`: there exists a bridge `s(u, v)`!
        unfold IsBridgeless at hbr
        push Not at hbr
        rcases hbr with ⟨u, v, huv, hnot_reach⟩
        set G' := G.deleteEdges {s(u, v)}
        let comp₁ := G'.connectedComponentMk u
        let comp₂ := G'.connectedComponentMk v
        have hcomp_ne : comp₁ ≠ comp₂ := fun h => hnot_reach (SimpleGraph.ConnectedComponent.exact h)
        -- Every vertex of `V` lies in `comp₁.supp` or `comp₂.supp`!
        have hcover : ∀ w : V, w ∈ comp₁.supp ∨ w ∈ comp₂.supp := by
          intro w
          rcases (hconn w u).exists_isPath with ⟨p, hp⟩
          by_cases hmem : s(u, v) ∈ p.edges
          · -- Take the prefix of `p` up to the first endpoint of `s(u, v)`.
            have hreach_or : ∀ {a b : V} (q : G.Walk a b),
                b ∈ comp₁.supp ∨ b ∈ comp₂.supp →
                a ∈ comp₁.supp ∨ a ∈ comp₂.supp := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a c b hac _ ih =>
                intro hb
                by_cases h_uv : s(a, c) = s(u, v)
                · rw [Sym2.eq_iff] at h_uv
                  rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · have hac' : G'.Adj a c := SimpleGraph.deleteEdges_adj.2 ⟨hac, fun hm => h_uv (𝒩.1                     hm)⟩
                  rcases ih hb with hc1 | hc2
                  · exact Or.inl ((comp₁.mem_supp_congr_adj hac').2 hc1)
                  · exact Or.inr ((comp₂.mem_supp_congr_adj hac').2 hc2)
            exact hreach_or p (Or.inl rfl)
          · rcases walk_lift_deleteEdges p (fun e he hm => hmem (by rw [𝒩.1                     hm] at he; exact he)) with ⟨q, _, _⟩
            exact Or.inl (SimpleGraph.ConnectedComponent.sound q.reachable)
        have hdisj_c : ∀ w : V, ¬ (w ∈ comp₁.supp ∧ w ∈ comp₂.supp) := fun w ⟨h1, h2⟩ =>
          hcomp_ne (SimpleGraph.ConnectedComponent.eq_of_common_vertex h1 h2)
        -- Helper: each component `compᵢ.toSimpleGraph` is connected, subcubic, fragile, and strictly smaller than `n`!
        have hpart : ∀ (c_i : G'.ConnectedComponent),
            (c_i = comp₁ ∨ c_i = comp₂) →
            ∃ T_i M_i : SimpleGraph c_i.supp,
              T_i ⊔ M_i = c_i.toSimpleGraph ∧ Disjoint T_i M_i ∧ T_i.IsTree ∧
              (∀ x : c_i.supp, deg M_i x ≤ 1) := by
          intro c_i hci
          have hlt : 𝒴            c_i.supp < n := by
            rw [← hcardV]
            have hmiss : ∃ z : V, z ∉ c_i.supp := by
              rcases hci with rfl | rfl
              · exact ⟨v, fun h => hdisj_c v ⟨h, rfl⟩⟩
              · exact ⟨u, fun h => hdisj_c u ⟨rfl, h⟩⟩
            rcases hmiss with ⟨z, hz⟩
            have hcard_lt : (𝒢.filter           (fun w : V => w ∈ c_i.supp)).card < (𝒢           : Finset V).card :=
              𝓒                   (𝓌.2                            ⟨𝓓                  _, fun h => by
                have : z ∈ 𝒢.filter           (fun w : V => w ∈ c_i.supp) := h.symm ▸ 𝒞               z
                exact hz (𝒜.1                 this).2⟩)
            simpa [𝓍                   ] using hcard_lt
          have hsubc_i : ∀ x : c_i.supp, deg c_i.toSimpleGraph x ≤ 3 := by
            intro x
            have hle : deg c_i.toSimpleGraph x ≤ deg G x.1 := by
              rw [deg_eq_card_filter, deg_eq_card_filter]
              refine 𝔊                            Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
              intro y hy
              simp only [𝔅             , 𝒜                , 𝒞              , true_and,
                SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj] at hy ⊢
              exact (SimpleGraph.deleteEdges_adj.1 hy).1
            exact le_trans hle (hsubc x.1)
          have hfrag_i : IsFragile c_i.toSimpleGraph := by
            intro x p hp hconn_rem
            let fHom : c_i.toSimpleGraph →g G :=
              { toFun := Subtype.val
                map_rel' := fun h => (SimpleGraph.deleteEdges_adj.1 h).1 }
            let pG : G.Walk x.1 x.1 := p.map fHom
            have hpG : pG.IsCycle := hp.map Subtype.val_injective
            apply hfrag x.1 pG hpG
            -- If `c_i \ p` stays connected, then `G \ pG` stays connected (other component is untouched + bridge `s(u, v)` untouched)!
            have hC_sub : ∀ a b : V, pG.toSubgraph.spanningCoe.Adj a b → a ∈ c_i.supp ∧ b ∈ c_i.supp := by
              intro a b hab
              have he : s(a, b) ∈ pG.edges := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hab
              have haux : ∀ {x1 x2 : c_i.supp} (w : c_i.toSimpleGraph.Walk x1 x2),
                  s(a, b) ∈ (w.map fHom).edges → a ∈ c_i.supp ∧ b ∈ c_i.supp := by
                intro x1 x2 w
                induction w with
                | nil => intro h; simp at h
                | @cons y1 y2 y3 hy w' ih =>
                  intro h
                  simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, 𝒸            ,
                    Sym2.eq_iff] at h
                  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
                  · exact ⟨y1.2, y2.2⟩
                  · exact ⟨y2.2, y1.2⟩
                  · exact ih h'
              exact haux p he
            have huv_notC : ¬ pG.toSubgraph.spanningCoe.Adj u v := fun h =>
              by
                rcases hC_sub u v h with ⟨hu, hv⟩
                rcases hci with rfl | rfl
                · exact hdisj_c v ⟨hv, rfl⟩
                · exact hdisj_c u ⟨rfl, hu⟩
            haveI : Nonempty V := hconn.nonempty
            refine SimpleGraph.Connected.mk fun a b => ?_
            -- Every vertex in `c_i.supp` reaches `x.1` in `G \ pG`, and every vertex in the other component reaches its bridge endpoint in `G \ pG`!
            have hci_reach : ∀ w (hw : w ∈ c_i.supp), (G \ pG.toSubgraph.spanningCoe).Reachable w x.1 := by
              have hlift : ∀ {y1 y2 : c_i.supp},
                  (c_i.toSimpleGraph \ p.toSubgraph.spanningCoe).Walk y1 y2 →
                  (G \ pG.toSubgraph.spanningCoe).Reachable y1.1 y2.1 := by
                intro y1 y2 q
                induction q with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons y1 y2 y3 hy _ ih =>
                  have hstep : (G \ pG.toSubgraph.spanningCoe).Adj y1.1 y2.1 := by
                    refine ⟨(SimpleGraph.deleteEdges_adj.1 hy.1).1, fun hC => hy.2 ?_⟩
                    have he : s(y1.1, y2.1) ∈ pG.edges := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hC
                    have haux : ∀ {z1 z2 : c_i.supp} (r : c_i.toSimpleGraph.Walk z1 z2),
                        s(y1.1, y2.1) ∈ (r.map fHom).edges → s(y1, y2) ∈ r.edges := by
                      intro z1 z2 r
                      induction r with
                      | nil => intro h; simp at h
                      | @cons a1 a2 a3 ha r' ih' =>
                        intro h
                        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, 𝒸            ,
                          Sym2.eq_iff] at h ⊢
                        rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h'
                        · exact Or.inl (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                        · exact Or.inl (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
                        · exact Or.inr (ih' h')
                    exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 (haux p he)
                  exact hstep.reachable.trans ih
              intro w hw
              rcases hconn_rem ⟨w, hw⟩ x with ⟨q⟩
              exact hlift q
            have hother_reach : ∀ (c_o : G'.ConnectedComponent), c_o ≠ c_i →
                ∀ w₁ w₂ : V, w₁ ∈ c_o.supp → w₂ ∈ c_o.supp →
                (G \ pG.toSubgraph.spanningCoe).Reachable w₁ w₂ := by
              intro c_o hne w₁ w₂ hw1 hw2
              rcases (SimpleGraph.ConnectedComponent.exact (hw1.trans hw2.symm)) with ⟨q⟩
              have hlift : ∀ {y1 y2 : V} (r : G'.Walk y1 y2), y1 ∈ c_o.supp →
                  (G \ pG.toSubgraph.spanningCoe).Reachable y1 y2 := by
                intro y1 y2 r
                induction r with
                | nil => intro _; exact SimpleGraph.Reachable.refl _
                | @cons y1 z y2 hyz _ ih =>
                  intro hy1
                  have hz : z ∈ c_o.supp := (c_o.mem_supp_congr_adj hyz).1 hy1
                  have hstep : (G \ pG.toSubgraph.spanningCoe).Adj y1 z :=
                    ⟨(SimpleGraph.deleteEdges_adj.1 hyz).1, fun hC =>
                      hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hy1 (hC_sub y1 z hC).1)⟩
                  exact hstep.reachable.trans (ih hz)
              exact hlift q hw1
            have huv_rem : (G \ pG.toSubgraph.spanningCoe).Adj u v := ⟨huv, huv_notC⟩
            have hto_x : ∀ w : V, (G \ pG.toSubgraph.spanningCoe).Reachable w x.1 := by
              intro w
              rcases hci with rfl | rfl
              · rcases hcover w with hw1 | hw2
                · exact hci_reach w hw1
                · exact (hother_reach comp₂ hcomp_ne.symm w v hw2 rfl).trans
                    (huv_rem.reachable.symm.trans (hci_reach u rfl))
              · rcases hcover w with hw1 | hw2
                · exact (hother_reach comp₁ hcomp_ne w u hw1 rfl).trans
                    (huv_rem.reachable.trans (hci_reach v rfl))
                · exact hci_reach w hw2
            exact (hto_x a).trans (hto_x b).symm
          exact ih (𝒴            c_i.supp) hlt c_i.supp c_i.toSimpleGraph rfl
            c_i.connected_toSimpleGraph hsubc_i hfrag_i
        rcases hpart comp₁ (Or.inl rfl) with ⟨T₁, M₁, hTM1, hdisj1, hTree1, hM1deg⟩
        rcases hpart comp₂ (Or.inr rfl) with ⟨T₂, M₂, hTM2, hdisj2, hTree2, hM2deg⟩
        -- Glue `T = T₁ ⊔ T₂ ⊔ edge u v` and `M = M₁ ⊔ M₂`!
        let T : SimpleGraph V :=
          { Adj := fun a b =>
              (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
              (∃ (ha : a ∈ comp₁.supp) (hb : b ∈ comp₁.supp), T₁.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
              (∃ (ha : a ∈ comp₂.supp) (hb : b ∈ comp₂.supp), T₂.Adj ⟨a, ha⟩ ⟨b, hb⟩)
            symm := ⟨fun a b h => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hT⟩ | ⟨ha, hb, hT⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hT.symm⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, hT.symm⟩))⟩
            loopless := ⟨fun a h => by
              rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨ha, _, hT⟩ | ⟨ha, _, hT⟩
              · exact huv.ne h
              · exact huv.ne h.symm
              · exact T₁.loopless.irrefl ⟨a, ha⟩ hT
              · exact T₂.loopless.irrefl ⟨a, ha⟩ hT⟩ }
        let M : SimpleGraph V :=
          { Adj := fun a b =>
              (∃ (ha : a ∈ comp₁.supp) (hb : b ∈ comp₁.supp), M₁.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
              (∃ (ha : a ∈ comp₂.supp) (hb : b ∈ comp₂.supp), M₂.Adj ⟨a, ha⟩ ⟨b, hb⟩)
            symm := ⟨fun a b h => by
              rcases h with ⟨ha, hb, hM⟩ | ⟨ha, hb, hM⟩
              · exact Or.inl ⟨hb, ha, hM.symm⟩
              · exact Or.inr ⟨hb, ha, hM.symm⟩⟩
            loopless := ⟨fun a h => by
              rcases h with ⟨ha, _, hM⟩ | ⟨ha, _, hM⟩
              · exact M₁.loopless.irrefl ⟨a, ha⟩ hM
              · exact M₂.loopless.irrefl ⟨a, ha⟩ hM⟩ }
        have hTM_eq : T ⊔ M = G := by
          ext a b
          simp only [SimpleGraph.sup_adj]
          constructor
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hT⟩ | ⟨ha, hb, hT⟩) | (⟨ha, hb, hM⟩ | ⟨ha, hb, hM⟩))
            · exact huv
            · exact huv.symm
            · have h1 : (T₁ ⊔ M₁).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Or.inl hT
              rw [hTM1] at h1; exact (SimpleGraph.deleteEdges_adj.1 h1).1
            · have h1 : (T₂ ⊔ M₂).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Or.inl hT
              rw [hTM2] at h1; exact (SimpleGraph.deleteEdges_adj.1 h1).1
            · have h1 : (T₁ ⊔ M₁).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Or.inr hM
              rw [hTM1] at h1; exact (SimpleGraph.deleteEdges_adj.1 h1).1
            · have h1 : (T₂ ⊔ M₂).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Or.inr hM
              rw [hTM2] at h1; exact (SimpleGraph.deleteEdges_adj.1 h1).1
          · intro hab
            by_cases h_uv : s(a, b) = s(u, v)
            · rw [Sym2.eq_iff] at h_uv
              rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · have hab' : G'.Adj a b := SimpleGraph.deleteEdges_adj.2 ⟨hab, fun hm => h_uv (𝒩.1                     hm)⟩
              rcases hcover a with ha1 | ha2
              · have hb1 : b ∈ comp₁.supp := (comp₁.mem_supp_congr_adj hab').1 ha1
                have h1 : (T₁ ⊔ M₁).Adj ⟨a, ha1⟩ ⟨b, hb1⟩ := by rw [hTM1]; exact hab'
                rcases h1 with hT | hM
                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hT⟩)))
                · exact Or.inr (Or.inl ⟨ha1, hb1, hM⟩)
              · have hb2 : b ∈ comp₂.supp := (comp₂.mem_supp_congr_adj hab').1 ha2
                have h1 : (T₂ ⊔ M₂).Adj ⟨a, ha2⟩ ⟨b, hb2⟩ := by rw [hTM2]; exact hab'
                rcases h1 with hT | hM
                · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨ha2, hb2, hT⟩)))
                · exact Or.inr (Or.inr ⟨ha2, hb2, hM⟩)
        have hdisjTM : Disjoint T M := by
          rw [SimpleGraph.disjoint_left]
          intro a b hT hM
          rcases hT with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hT1⟩ | ⟨ha, hb, hT2⟩
          · rw [ha, hb] at hM
            rcases hM with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
            · exact hdisj_c v ⟨hv, rfl⟩
            · exact hdisj_c u ⟨rfl, hu⟩
          · rw [ha, hb] at hM
            rcases hM with ⟨hv, _, _⟩ | ⟨_, hu, _⟩
            · exact hdisj_c v ⟨hv, rfl⟩
            · exact hdisj_c u ⟨rfl, hu⟩
          · rcases hM with ⟨_, _, hM1⟩ | ⟨ha2, _, _⟩
            · exact SimpleGraph.disjoint_left.1 hdisj1 _ _ hT1 hM1
            · exact hdisj_c a ⟨ha, ha2⟩
          · rcases hM with ⟨ha1, _, _⟩ | ⟨_, _, hM2⟩
            · exact hdisj_c a ⟨ha1, ha⟩
            · exact SimpleGraph.disjoint_left.1 hdisj2 _ _ hT2 hM2
        have hT_conn : T.Connected := by
          haveI : Nonempty V := hconn.nonempty
          refine SimpleGraph.Connected.mk fun a b => ?_
          have hlift1 : ∀ {x y : comp₁.supp}, T₁.Walk x y → T.Reachable x.1 y.1 := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              exact (SimpleGraph.Adj.reachable (G := T) (Or.inr (Or.inr (Or.inl ⟨x.2, y.2, hxy⟩)))).trans ih
          have hlift2 : ∀ {x y : comp₂.supp}, T₂.Walk x y → T.Reachable x.1 y.1 := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              exact (SimpleGraph.Adj.reachable (G := T) (Or.inr (Or.inr (Or.inr ⟨x.2, y.2, hxy⟩)))).trans ih
          have h1 : ∀ w (hw : w ∈ comp₁.supp), T.Reachable w u := fun w hw => by
            rcases hTree1.connected ⟨w, hw⟩ ⟨u, rfl⟩ with ⟨q⟩; exact hlift1 q
          have h2 : ∀ w (hw : w ∈ comp₂.supp), T.Reachable w v := fun w hw => by
            rcases hTree2.connected ⟨w, hw⟩ ⟨v, rfl⟩ with ⟨q⟩; exact hlift2 q
          have hto_u : ∀ w : V, T.Reachable w u := fun w => by
            rcases hcover w with hw1 | hw2
            · exact h1 w hw1
            · exact (h2 w hw2).trans (SimpleGraph.Adj.reachable (G := T) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          exact (hto_u a).trans (hto_u b).symm
        -- Count edges of `T`: `|E(T)| = |E(T₁)| + |E(T₂)| + 1 = |V| - 1` -> `T.IsTree`!
        have hT_tree : T.IsTree := by
          rw [← (card_edgeFinset_ge_card_sub_one T hT_conn).2]
          have hE1 := isTree_ncard_edgeSet hTree1
          have hE2 := isTree_ncard_edgeSet hTree2
          have hsumV : 𝓏        comp₁.supp + 𝓏        comp₂.supp = 𝓏        V := by
            let A1 := 𝒢.filter           (fun w : V => w ∈ comp₁.supp)
            let A2 := 𝒢.filter           (fun w : V => w ∈ comp₂.supp)
            have h1 : 𝓏        comp₁.supp = A1.card := by
              rw [𝓊                       ]; simp [A1, 𝓍                   ]
            have h2 : 𝓏        comp₂.supp = A2.card := by
              rw [𝓊                       ]; simp [A2, 𝓍                   ]
            rw [h1, h2, 𝓊                       , ← 𝒻                            ]
            · rw [← 𝓙               ]; congr 1; ext w
              simp only [A1, A2, 𝓆               , 𝒜                , 𝒞              , true_and, iff_true]
              exact hcover w
            · rw [𝒵                   ]; intro w hw1 hw2
              exact hdisj_c w ⟨(𝒜.1                 hw1).2, (𝒜.1                 hw2).2⟩
          -- Partition `T.edgeSet` into `{s(u, v)} ∪ lift(T₁.edgeSet) ∪ lift(T₂.edgeSet)`!
          let f1 : Sym2 comp₁.supp → Sym2 V := Sym2.map Subtype.val
          let f2 : Sym2 comp₂.supp → Sym2 V := Sym2.map Subtype.val
          have hf1_inj : 𝓎                  f1 := Sym2.map.injective Subtype.val_injective
          have hf2_inj : 𝓎                  f2 := Sym2.map.injective Subtype.val_injective
          have hTeq : T.edgeSet = insert s(u, v) (f1 '' T₁.edgeSet ∪ f2 '' T₂.edgeSet) := by
            ext e
            induction e using Sym2.ind with
            | _ a b =>
              simp only [SimpleGraph.mem_edgeSet, 𝓳                 , Set.mem_union,
                Set.mem_image, Sym2.eq_iff]
              constructor
              · rintro (h | h | ⟨ha, hb, hT1⟩ | ⟨ha, hb, hT2⟩)
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hT1, rfl⟩)
                · exact Or.inr (Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hT2, rfl⟩)
              · rintro ((h | h) | ⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · induction e1 using Sym2.ind with
                  | _ x y =>
                    simp only [f1, Sym2.map_mk, Sym2.eq_iff] at heq
                    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inr (Or.inl ⟨x.2, y.2, he1⟩))
                    · exact Or.inr (Or.inr (Or.inl ⟨y.2, x.2, he1.symm⟩))
                · induction e2 using Sym2.ind with
                  | _ x y =>
                    simp only [f2, Sym2.map_mk, Sym2.eq_iff] at heq
                    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inr (Or.inr ⟨x.2, y.2, he2⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨y.2, x.2, he2.symm⟩))
          have hnot_uv : s(u, v) ∉ f1 '' T₁.edgeSet ∪ f2 '' T₂.edgeSet := by
            rintro (⟨e1, _, heq⟩ | ⟨e2, _, heq⟩)
            · induction e1 using Sym2.ind with
              | _ x y =>
                simp only [f1, Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hdisj_c v ⟨h ▸ y.2, rfl⟩
                · exact hdisj_c v ⟨h ▸ x.2, rfl⟩
            · induction e2 using Sym2.ind with
              | _ x y =>
                simp only [f2, Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact hdisj_c u ⟨rfl, h ▸ x.2⟩
                · exact hdisj_c u ⟨rfl, h ▸ y.2⟩
          have hdisj_img : Disjoint (f1 '' T₁.edgeSet) (f2 '' T₂.edgeSet) := by
            rw [𝓵                ]
            rintro e ⟨e1, _, rfl⟩ ⟨e2, _, heq⟩
            induction e1 using Sym2.ind with
            | _ x1 y1 =>
              induction e2 using Sym2.ind with
              | _ x2 y2 =>
                simp only [f1, f2, Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact hdisj_c x1.1 ⟨x1.2, h ▸ x2.2⟩
                · exact hdisj_c x1.1 ⟨x1.2, h ▸ y2.2⟩
          rw [hTeq, 𝓦                          hnot_uv (𝓅            _),
            𝓲                  hdisj_img (𝓅            _) (𝓅            _),
            𝓢                            _ hf1_inj, 𝓢                            _ hf2_inj]
          omega
        have hM_deg : ∀ w : V, deg M w ≤ 1 := by
          rw [deg_le_one_iff]
          intro a b c hab hac
          rcases hab with ⟨ha1, hb1, h1⟩ | ⟨ha2, hb2, h1⟩ <;>
          rcases hac with ⟨ha1', hc1, h2⟩ | ⟨ha2', hc2, h2⟩
          · exact congrArg Subtype.val ((deg_le_one_iff M₁).1 hM1deg ⟨a, ha1⟩ ⟨b, hb1⟩ ⟨c, hc1⟩ h1 h2)
          · exact False.elim (hdisj_c a ⟨ha1, ha2'⟩)
          · exact False.elim (hdisj_c a ⟨ha1', ha2⟩)
          · exact congrArg Subtype.val ((deg_le_one_iff M₂).1 hM2deg ⟨a, ha2⟩ ⟨b, hb2⟩ ⟨c, hc2⟩ h1 h2)
        exact ⟨T, M, hTM_eq, hdisjTM, hT_tree, hM_deg⟩

end OMAProof3Decomp

theorem OMA.solution :
    type_of% @OMA.S_opg_3_decomposition_conjecture.main := by
  intro V _ G hconn hcubic
  classical
  -- Choose an inclusion-maximal 2-regular subgraph `C ≤ G` such that `G \ C` is connected.
  let GoodC (C : SimpleGraph V) : Prop :=
    C ≤ G ∧ (∀ v : V, OMAProof3Decomp.deg C v = 0 ∨ OMAProof3Decomp.deg C v = 2) ∧ (G \ C).Connected
  let P (k : ℕ) : Prop := ∃ C : SimpleGraph V, GoodC C ∧ C.edgeSet.ncard = k
  have hbot : GoodC ⊥ := by
    refine ⟨bot_le, fun v => Or.inl ?_, ?_⟩
    · rw [OMAProof3Decomp.deg_eq_card_filter]; simp
    · have : G \ ⊥ = G := by ext; simp
      rw [this]; exact hconn
  have hbot_card : (⊥ : SimpleGraph V).edgeSet.ncard = 0 := by simp
  let m := 𝓸                P G.edgeSet.ncard
  have hmP : P m := 𝓪                     (P := P) (m := 0) (Nat.zero_le _) ⟨⊥, hbot, hbot_card⟩
  have hm_max : ∀ k, m < k → k ≤ G.edgeSet.ncard → ¬ P k := fun k h1 h2 =>
    𝓣                            h1 h2
  rcases hmP with ⟨C, ⟨hCG, hC2, hK_conn⟩, hCcard⟩
  set K := G \ C
  have hK_subc : ∀ v : V, OMAProof3Decomp.deg K v ≤ 3 := fun v =>
    le_trans (OMAProof3Decomp.deg_mono sdiff_le v) (le_of_eq (hcubic v))
  -- Show `K` is fragile by maximality of `C`.
  have hK_frag : OMAProof3Decomp.IsFragile K := by
    intro v p hp hrem_conn
    set D := p.toSubgraph.spanningCoe
    have hD_le_K : D ≤ K := p.toSubgraph.spanningCoe_le
    have hD_le_G : D ≤ G := le_trans hD_le_K sdiff_le
    have hD_disj_C : Disjoint D C := by
      rw [SimpleGraph.disjoint_left]
      intro a b hD hC
      exact (hD_le_K hD).2 hC
    -- Every vertex of `D` has `deg D w = 2` (if `w ∈ p.support`) or `0` (otherwise).
    have hD_deg : ∀ w : V, OMAProof3Decomp.deg D w = if w ∈ p.support then 2 else 0 := by
      intro w
      split_ifs with hw
      · exact hp.ncard_neighborSet_toSubgraph_eq_two hw
      · rw [OMAProof3Decomp.deg_eq_card_filter, 𝒽                  , 𝒳                         ]
        intro z _ hDz
        exact hw (p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert hDz))
    -- Every vertex with `deg D w = 2` has `deg K w ≥ 2`, hence `deg C w = 0`!
    have hCD_disj_vert : ∀ w : V, w ∈ p.support → OMAProof3Decomp.deg C w = 0 := by
      intro w hw
      have hDK : OMAProof3Decomp.deg D w ≤ OMAProof3Decomp.deg K w := OMAProof3Decomp.deg_mono hD_le_K w
      have hs : OMAProof3Decomp.deg K w + OMAProof3Decomp.deg C w = OMAProof3Decomp.deg G w :=
        OMAProof3Decomp.deg_sdiff G C hCG w
      have hG3 : OMAProof3Decomp.deg G w = 3 := hcubic w
      have hD2 : OMAProof3Decomp.deg D w = 2 := by rw [hD_deg w, if_pos hw]
      rcases hC2 w with h0 | h2
      · exact h0
      · omega
    -- Therefore `C ⊔ D` is 2-regular, `≤ G`, `(G \ (C ⊔ D)) = K \ D` is connected, and has strictly more edges than `C`!
    have hCD_good : GoodC (C ⊔ D) := by
      refine ⟨sup_le hCG hD_le_G, fun w => ?_, ?_⟩
      · rw [OMAProof3Decomp.deg_sup_of_disjoint C D hD_disj_C.symm w, hD_deg w]
        split_ifs with hw
        · right; rw [hCD_disj_vert w hw]
        · rw [add_zero]; exact hC2 w
      · have hEq : G \ (C ⊔ D) = K \ D := by
          ext a b
          simp only [K, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
          tauto
        rw [hEq]; exact hrem_conn
    have hCD_edges : (C ⊔ D).edgeSet = C.edgeSet ∪ D.edgeSet := SimpleGraph.edgeSet_sup C D
    have hCD_disj_e : Disjoint C.edgeSet D.edgeSet := by
      rw [𝓵                ]
      intro e hC hD
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.disjoint_left.1 hD_disj_C a b hD hC
    have hD_pos : 0 < D.edgeSet.ncard := by
      have hne : p.edges ≠ [] := by
        cases p with
        | nil => exact False.elim (hp.ne_nil rfl)
        | cons _ _ => simp
      rcases 𝓧                         p.edges hne with ⟨e, he⟩
      have heD : e ∈ D.edgeSet := by
        induction e using Sym2.ind with
        | _ a b => exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 he
      exact Set.ncard_pos (𝓅            _) |>.2 ⟨e, heD⟩
    have hCD_card : (C ⊔ D).edgeSet.ncard = m + D.edgeSet.ncard := by
      rw [hCD_edges, 𝓲                  hCD_disj_e (𝓅            _) (𝓅            _), hCcard]
    have hCD_le : (C ⊔ D).edgeSet.ncard ≤ G.edgeSet.ncard :=
      𝓖                  (SimpleGraph.edgeSet_mono hCD_good.1) (𝓅            _)
    exact hm_max (C ⊔ D).edgeSet.ncard (by omega) hCD_le ⟨C ⊔ D, hCD_good, rfl⟩
  -- Decompose fragile subcubic `K` into spanning tree `T` + matching `M`!
  rcases OMAProof3Decomp.fragile_subcubic_decomp (𝒴            V) V K rfl hK_conn hK_subc hK_frag with
    ⟨T, M, hTM_K, hdisj_TM, hT_tree, hM_deg⟩
  have hT_le_K : T ≤ K := by rw [← hTM_K]; exact le_sup_left
  have hM_le_K : M ≤ K := by rw [← hTM_K]; exact le_sup_right
  have hdisj_TC : Disjoint T C := by
    rw [SimpleGraph.disjoint_left]; intro a b hT hC; exact (hT_le_K hT).2 hC
  have hdisj_CM : Disjoint C M := by
    rw [SimpleGraph.disjoint_left]; intro a b hC hM; exact (hM_le_K hM).2 hC
  refine ⟨T, C, M, ?_, hdisj_TC, hdisj_TM, hdisj_CM, hT_tree, hC2, hM_deg⟩
  ext a b
  simp only [SimpleGraph.sup_adj]
  constructor
  · rintro ((hT | hC) | hM)
    · exact (hT_le_K hT).1
    · exact hCG hC
    · exact (hM_le_K hM).1
  · intro hG
    by_cases hC : C.Adj a b
    · exact Or.inl (Or.inr hC)
    · have hK : (T ⊔ M).Adj a b := by rw [hTM_K]; exact ⟨hG, hC⟩
      rcases hK with hT | hM
      · exact Or.inl (Or.inl hT)
      · exact Or.inr hM

