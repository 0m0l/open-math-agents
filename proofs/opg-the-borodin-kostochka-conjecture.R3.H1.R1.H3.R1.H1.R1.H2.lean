import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

namespace BK5


private abbrev Ore {V : Type} (G : SimpleGraph V) := Classical.choose oreSpec G
private noncomputable abbrev rho {V : Type} (G : SimpleGraph V) (U : Set V) : ℤ :=
  18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
private abbrev del {V : Type} (G : SimpleGraph V) (x y : V) :=
  G \ SimpleGraph.fromEdgeSet {s(x,y)}

private theorem del_adj {V : Type} (G : SimpleGraph V) {x y a b : V} :
    (del G x y).Adj a b ↔ G.Adj a b ∧ s(a,b) ≠ s(x,y) := by
  simp only [del, sdiff_adj, fromEdgeSet_adj, mem_singleton_iff]
  exact ⟨fun ⟨h, hn⟩ => ⟨h, fun he => hn ⟨he, h.ne⟩⟩,
    fun ⟨h, hn⟩ => ⟨h, fun he => hn he.1⟩⟩

private theorem rho_image {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) (U : Set V)
    (h : ∀ a ∈ U, ∀ b ∈ U, H.Adj (f a) (f b) ↔ G.Adj a b) :
    rho H (f '' U) = rho G U := by
  let e : U ≃ ↥(f '' U) := Equiv.ofBijective
    (fun a => ⟨f a, mem_image_of_mem f a.property⟩)
    ⟨fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)), by
      rintro ⟨b, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩⟩
  let i : G.induce U ≃g H.induce (f '' U) :=
    ⟨e, fun {a b} => h a a.property b b.property⟩
  unfold rho
  rw [ncard_image_of_injective _ hf, ncard_congr' i.mapEdgeSet]

private theorem rho_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    rho G univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  let i : G.induce univ ≃g G :=
    ⟨Equiv.Set.univ V, fun {_ _} => Iff.rfl⟩
  unfold rho
  rw [ncard_univ, Nat.card_eq_fintype_card, ncard_congr' i.mapEdgeSet]

private theorem del_edges {V : Type} (G : SimpleGraph V) (x y : V) :
    (del G x y).edgeSet = G.edgeSet \ {s(x,y)} := by
  ext p
  induction p using Sym2.ind with
  | h a b => exact del_adj G

private theorem rho_del_univ {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V}
    (h : G.Adj x y) : rho (del G x y) univ = rho G univ + 8 := by
  rw [rho_univ, rho_univ, del_edges]
  have hc := ncard_sdiff_singleton_add_one (show s(x,y) ∈ G.edgeSet from h)
  omega

private theorem ore_rho18 {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) (U : Set V)
    (hn : U.Nonempty) (hp : U ≠ univ) : 18 ≤ rho G U := by
  rw [Classical.choose_spec oreBoundsSpec] at bound
  have ht := (bound V G U ho).2 hn hp
  unfold rho
  omega

private theorem ore_rho10 {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) : rho G univ = 10 := by
  rw [Classical.choose_spec oreBoundsSpec] at bound
  have ht := (bound V G univ ho).1
  rw [rho_univ]
  omega

private abbrev add {V : Type} (G : SimpleGraph V) (a b : V) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a,b)}

private abbrev internal {V : Type} (G : SimpleGraph V) (U : Set V) :=
  G.edgeSet ∩ U.sym2

private theorem internal_card {V : Type} (G : SimpleGraph V) (U : Set V) :
    (internal G U).ncard = (G.induce U).edgeSet.ncard := by
  have h : Sym2.map (Subtype.val : U → V) '' (G.induce U).edgeSet = internal G U := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      constructor
      · rintro ⟨p, hp, he⟩
        induction p using Sym2.ind with
        | h c d =>
          rw [Sym2.map_mk] at he
          rw [← he]
          exact ⟨hp, c.property, d.property⟩
      · rintro ⟨hab, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [← h, ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private theorem rho_mono {V : Type} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (U : Set V) :
    rho H U ≤ rho G U := by
  have c : (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard :=
    ncard_le_ncard (edgeSet_subset_edgeSet.mpr (fun _ _ ha => h ha))
  unfold rho
  omega

private theorem ore_induct {V : Type} (G : SimpleGraph V) (ho : Ore G)
    (P : (V : Type) → SimpleGraph V → Prop)
    (base : ∀ W (K : SimpleGraph W), (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K)
    (step : ∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      Ore A → Ore B → Ore K → P M A → P N B →
      A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
      (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
        B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K) : P V G := by
  change Classical.choose oreSpec G at ho
  rw [Classical.choose_spec oreSpec] at ho
  refine (ho (fun W K => Ore K ∧ P W K) ?_ ?_).2
  · intro W K hK
    refine ⟨?_, base W K ((Classical.choose_spec completeSpec ▸ hK).some)⟩
    change Classical.choose oreSpec K
    rw [Classical.choose_spec oreSpec]
    exact fun _ hb _ => hb W K hK
  · intro M N W A B K x y z S e ⟨oa, ha⟩ ⟨ob, hb⟩ hxy hx hy haa hbb hab
    have ok : Ore K := by
      change Classical.choose oreSpec K
      change Classical.choose oreSpec A at oa
      change Classical.choose oreSpec B at ob
      rw [Classical.choose_spec oreSpec] at oa ob ⊢
      intro Q hbase hstep
      exact hstep M N W A B K x y z S e (oa Q hbase hstep) (ob Q hbase hstep)
        hxy hx hy haa hbb hab
    exact ⟨ok, step M N W A B K x y z S e oa ob ok ha hb hxy hx hy haa hbb hab⟩

private theorem color_del_eq {V : Type} (G : SimpleGraph V) (h : ¬ G.Colorable 4) {x y : V}
    (f : (del G x y).Coloring (Fin 4)) : f x = f y := by
  by_contra hn
  apply h
  refine ⟨Coloring.mk f (fun {a b} hab => ?_)⟩
  by_cases he : s(a,b) = s(x,y)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn
    · exact fun he => hn he.symm
  · exact f.valid ((del_adj G).mpr ⟨hab, he⟩)

private theorem ore_nocolor {V : Type} (G : SimpleGraph V) (ho : Ore G) : ¬ G.Colorable 4 := by
  classical
  refine ore_induct G ho (fun _ K => ¬ K.Colorable 4) ?_ ?_
  · intro W K i ⟨f⟩
    let g : Fin 5 → Fin 4 := fun a => f (i.symm a)
    have hg : Function.Injective g := by
      intro a b he
      by_contra h
      exact f.valid (i.symm.map_rel_iff.mpr ((top_adj _ _).mpr h)) he
    have hc := Fintype.card_le_of_injective g hg
    norm_num at hc
  · intro M N W A B K x y z S e _ _ _ nA nB _ _ _ haa hbb hab ⟨f⟩
    let fa : (del A x y).Coloring (Fin 4) := Coloring.mk (fun a => f (e (.inl a)))
      (fun {a b} h => f.valid ((haa a b).mpr ((del_adj A).mp h)))
    have he := color_del_eq A nA fa
    change f (e (.inl x)) = f (e (.inl y)) at he
    let g (t : N) : Fin 4 := if ht : t = z then f (e (.inl x)) else f (e (.inr ⟨t, ht⟩))
    apply nB
    refine ⟨Coloring.mk g (fun {a b} hadj => ?_)⟩
    have center (b : N) (h : B.Adj z b) : g z ≠ g b := by
      simp only [g, dif_pos rfl, dif_neg h.ne.symm]
      by_cases hs : b ∈ S
      · exact f.valid ((hab x ⟨b, h.ne.symm⟩).mpr ⟨h, Or.inl ⟨rfl, hs⟩⟩)
      · rw [he]
        exact f.valid ((hab y ⟨b, h.ne.symm⟩).mpr ⟨h, Or.inr ⟨rfl, hs⟩⟩)
    by_cases ha : a = z
    · subst a
      exact center b hadj
    by_cases hb : b = z
    · subst b
      exact (center a hadj.symm).symm
    simp only [g, dif_neg ha, dif_neg hb]
    exact f.valid ((hbb ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj)

private theorem rho_transfer_compl {M V : Type} [Fintype M] [Fintype V]
    (A : SimpleGraph M) (K : SimpleGraph V) (a : M ↪ V) (U : Set M)
    (hi : ∀ m ∉ U, ∀ n, K.Adj (a m) (a n) ↔ A.Adj m n)
    (hr : ∀ m ∉ U, ∀ v, K.Adj (a m) v → v ∈ range a)
    (ht : rho K univ = rho A univ) :
    rho K ((a '' Uᶜ)ᶜ) = rho A U := by
  let T := (a '' Uᶜ)ᶜ
  have hmem (m : M) : a m ∈ T ↔ m ∈ U := by
    simp [T, image, a.injective.eq_iff]
  have he :
      Sym2.map a '' (A.edgeSet \ internal A U) = K.edgeSet \ internal K T := by
    ext p
    induction p using Sym2.ind with
    | h v w =>
      constructor
      · rintro ⟨q, ⟨hq, hqn⟩, he⟩
        induction q using Sym2.ind with
        | h m n =>
          have hmn : A.Adj m n := hq
          have hmu : ¬ (m ∈ U ∧ n ∈ U) := fun h => hqn ⟨hq, h⟩
          have hk : K.Adj (a m) (a n) := by
            by_cases hm : m ∈ U
            · exact ((hi n (fun hn => hmu ⟨hm, hn⟩) m).mpr hmn.symm).symm
            · exact (hi m hm n).mpr hmn
          exact he ▸ ⟨hk, fun hh => hmu ⟨(hmem m).mp hh.2.1, (hmem n).mp hh.2.2⟩⟩
      · rintro ⟨hvw, hN⟩
        have hOut : v ∉ T ∨ w ∉ T := by
          by_contra hn
          push Not at hn
          exact hN ⟨hvw, hn⟩
        have out (v w : V) (hvw : K.Adj v w) (hv : v ∉ T) :
            ∃ m n, m ∉ U ∧ a m = v ∧ a n = w := by
          have hv' : v ∈ a '' Uᶜ := by simpa [T] using hv
          obtain ⟨m, hm, rfl⟩ := hv'
          obtain ⟨n, rfl⟩ := hr m hm w hvw
          exact ⟨m, n, hm, rfl, rfl⟩
        rcases hOut with hv | hw
        · obtain ⟨m, n, hm, rfl, rfl⟩ := out v w hvw hv
          exact ⟨s(m,n), ⟨(hi m hm n).mp hvw, fun hp => hm hp.2.1⟩, rfl⟩
        · obtain ⟨n, m, hn, rfl, rfl⟩ := out w v (K.adj_symm hvw) hw
          exact ⟨s(m,n), ⟨((hi n hn m).mp (K.adj_symm hvw)).symm, fun hp => hn hp.2.2⟩, rfl⟩
  have hcount := congrArg Set.ncard he
  rw [ncard_image_of_injective _ (Sym2.map.injective a.injective)] at hcount
  have ea := ncard_sdiff_add_ncard_of_subset (show internal A U ⊆ A.edgeSet from inter_subset_left)
  have ek := ncard_sdiff_add_ncard_of_subset (show internal K T ⊆ K.edgeSet from inter_subset_left)
  rw [internal_card] at ea ek
  have ca := ncard_add_ncard_compl U
  have ck := ncard_compl_add_ncard (a '' Uᶜ)
  rw [ncard_image_of_injective _ a.injective] at ck
  rw [Nat.card_eq_fintype_card] at ca ck
  rw [rho_univ, rho_univ] at ht
  change rho K T = rho A U
  change T.ncard + Uᶜ.ncard = Fintype.card V at ck
  unfold rho
  omega


private theorem rho_sep {V : Type} [Finite V] (G : SimpleGraph V) (U T : Set V)
    (hn : ∀ a ∈ U \ T, ∀ b ∈ T \ U, ¬ G.Adj a b) :
    rho G (U ∪ T) + rho G (U ∩ T) = rho G U + rho G T := by
  have hi : internal G (U ∩ T) = internal G U ∩ internal G T := by
    ext p
    induction p using Sym2.ind with
    | h a b =>
      change (G.Adj a b ∧ (a ∈ U ∧ a ∈ T) ∧ (b ∈ U ∧ b ∈ T)) ↔ _
      change _ ↔ (G.Adj a b ∧ a ∈ U ∧ b ∈ U) ∧ (G.Adj a b ∧ a ∈ T ∧ b ∈ T)
      tauto
  have hu : internal G (U ∪ T) = internal G U ∪ internal G T := by
    ext p
    induction p using Sym2.ind with
    | h a b =>
      change (G.Adj a b ∧ (a ∈ U ∨ a ∈ T) ∧ (b ∈ U ∨ b ∈ T)) ↔ _
      change _ ↔ (G.Adj a b ∧ a ∈ U ∧ b ∈ U) ∨ (G.Adj a b ∧ a ∈ T ∧ b ∈ T)
      constructor
      · rintro ⟨hadj, ha, hb⟩
        by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U <;>
          by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
        all_goals first | tauto | exact (hn a ⟨haU, haT⟩ b ⟨hbT, hbU⟩ hadj).elim |
          exact (hn b ⟨hbU, hbT⟩ a ⟨haT, haU⟩ hadj.symm).elim
      · tauto
  have c := ncard_union_add_ncard_inter U T
  have ce := ncard_union_add_ncard_inter (internal G U) (internal G T)
  rw [← hu, ← hi, internal_card, internal_card, internal_card, internal_card] at ce
  unfold rho
  omega

private def NoCut {V : Type} (G : SimpleGraph V) (U : Set V) :=
  ∀ P : Set V,
    (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → (a ∈ P ↔ b ∈ P)) →
    ∀ a ∈ U, ∀ b ∈ U, (a ∈ P ↔ b ∈ P)

private theorem connected_nocut {V : Type} (G : SimpleGraph V) (U : Set V) :
    (G.induce U).Preconnected ↔ NoCut G U := by
  constructor
  · intro hc P h a ha b hb
    have aux (p q : U) (walk : (G.induce U).Walk p q) : (p : V) ∈ P ↔ (q : V) ∈ P := by
      induction walk with
      | nil => rfl
      | @cons p q r hadj path ih => exact (h p p.property q q.property hadj).trans ih
    obtain ⟨walk⟩ := hc ⟨a, ha⟩ ⟨b, hb⟩
    exact aux _ _ walk
  · intro h a b
    let P : Set V := {t | ∃ ht : t ∈ U, (G.induce U).Reachable a ⟨t, ht⟩}
    have hp (v : V) (hv : v ∈ U) (w : V) (hw : w ∈ U) (hvw : G.Adj v w) :
        v ∈ P ↔ w ∈ P :=
      ⟨fun ⟨_, hr⟩ => ⟨hw, hr.trans (Adj.reachable hvw : (G.induce U).Reachable ⟨v, hv⟩ ⟨w, hw⟩)⟩,
        fun ⟨_, hr⟩ => ⟨hv, hr.trans (Adj.reachable hvw.symm : (G.induce U).Reachable ⟨w, hw⟩ ⟨v, hv⟩)⟩⟩
    obtain ⟨_, hb⟩ := (h P hp a a.property b b.property).mp ⟨a.property, Reachable.rfl⟩
    exact hb

private theorem nocut_from_rho {V : Type} [Finite V] (G : SimpleGraph V) (U : Set V)
    (low : ∀ T : Set V, T.Nonempty → T ⊂ U → 18 ≤ rho G T) (h : rho G U < 36) :
    NoCut G U := by
  classical
  intro P hp a ha b hb
  have transfer (p : V) (hpU : p ∈ U) (q : V) (hqU : q ∈ U) (hPP : p ∈ P) (hPQ : q ∉ P) :
      False := by
    let L := U ∩ P
    let R := U \ P
    have hsep : ∀ a ∈ L \ R, ∀ b ∈ R \ L, ¬ G.Adj a b := by
      intro a ha b hb ha'
      exact hb.1.2 ((hp a ha.1.1 b hb.1.1 ha').mp ha.1.2)
    have hU : L ∪ R = U := by ext v; simp only [L, R, mem_union, mem_inter_iff, mem_sdiff]; tauto
    have hI : L ∩ R = ∅ := by
      ext v
      simp only [L, R, mem_inter_iff, mem_sdiff, notMem_empty, iff_false]
      tauto
    have hl := low L ⟨p, hpU, hPP⟩ (by
        by_contra hn
        have he := eq_of_subset_of_not_ssubset (show L ⊆ U from inter_subset_left) hn
        exact hPQ (show q ∈ L from he.symm ▸ hqU).2)
    have hr := low R ⟨q, hqU, hPQ⟩ (by
      by_contra hn
      have he := eq_of_subset_of_not_ssubset (show R ⊆ U from sdiff_subset) hn
      exact (show p ∈ R from he.symm ▸ hpU).2 hPP)
    have hh := rho_sep G L R hsep
    rw [hU, hI] at hh
    have h0 : rho G ∅ = 0 := by simp [rho, ← internal_card, internal]
    rw [h0] at hh
    omega
  exact ⟨fun haP => by by_contra hbP; exact transfer a ha b hb haP hbP,
    fun hbP => by by_contra haP; exact transfer b hb a ha hbP haP⟩

private theorem ore_tight_connected {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) (U : Set V)
    (hc : 2 ≤ U.ncard) (h : rho G U ≤ 18) :
    (G.induce U).Connected := by
  have hn : U.Nonempty := (ncard_pos (Set.toFinite U)).mp (by omega)
  let _ : Nonempty U := hn.to_subtype
  refine ⟨(connected_nocut G U).mpr ?_⟩
  exact nocut_from_rho G U (fun T hT hsub =>
    ore_rho18 G bound ho T hT (fun he => (ne_of_lt hsub) (he.trans (univ_subset_iff.mp (he ▸ hsub.le)).symm))) (by omega)

private theorem ore_nocut_del {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) {x y : V} (hxy : G.Adj x y) :
    NoCut (del G x y) univ := by
  refine nocut_from_rho _ _ ?_ ?_
  · intro T hn hp
    exact (ore_rho18 G bound ho T hn (ne_of_lt hp)).trans (rho_mono sdiff_le T)
  · rw [rho_del_univ G hxy, ore_rho10 G bound ho]
    norm_num

private def SmallDeletion {V : Type} (G : SimpleGraph V) (D : Set V) :=
  D = ∅ ∨ (∃ a, D = {a}) ∨ ∃ a b, G.Adj a b ∧ D = {a, b}

private theorem smallDeletion_comap {V W : Type} (G : SimpleGraph V) (K : SimpleGraph W)
    (f : V ↪ W) (D : Set W) (hd : SmallDeletion K D)
    (h : ∀ a b, K.Adj (f a) (f b) → G.Adj a b) :
    SmallDeletion G (f ⁻¹' D) := by
  classical
  rcases hd with rfl | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact Or.inl preimage_empty
  · by_cases ha : a ∈ range f
    · obtain ⟨a, rfl⟩ := ha
      exact Or.inr (Or.inl ⟨a, by simp [preimage, f.injective.eq_iff]⟩)
    · exact Or.inl (by
        ext t
        simp only [mem_preimage, mem_singleton_iff, notMem_empty, iff_false]
        exact fun he => ha ⟨t, he⟩)
  · by_cases ha : a ∈ range f <;> by_cases hb : b ∈ range f
    · obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact Or.inr (Or.inr ⟨a, b, h a b hab, by
        ext t; simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, f.injective.eq_iff]⟩)
    · obtain ⟨a, rfl⟩ := ha
      exact Or.inr (Or.inl ⟨a, by
        ext t
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, f.injective.eq_iff]
        exact or_iff_left (fun he => hb ⟨t, he⟩)⟩)
    · obtain ⟨b, rfl⟩ := hb
      exact Or.inr (Or.inl ⟨b, by
        ext t
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, f.injective.eq_iff]
        exact or_iff_right (fun he => ha ⟨t, he⟩)⟩)
    · exact Or.inl (by
        ext t
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, notMem_empty, iff_false]
        exact fun he => he.elim (fun hp => ha ⟨t, hp⟩) (fun hp => hb ⟨t, hp⟩))

private theorem ore_five {V : Type} (G : SimpleGraph V) (ho : Ore G) :
    Nonempty (Fin 5 ↪ V) := by
  refine ore_induct G ho (fun W _ => Nonempty (Fin 5 ↪ W)) ?_ ?_
  · intro W _ i
    exact ⟨i.symm.toEquiv.toEmbedding⟩
  · intro M N W _ _ _ _ _ z _ e _ _ _ ⟨f⟩ _ _ _ _ _ _ _
    exact ⟨f.trans (Function.Embedding.inl.trans e.toEmbedding)⟩

private theorem mixed_deletion {V : Type} (G : SimpleGraph V) {D : Set V}
    (hd : SmallDeletion G D) {p q : V} (hp : p ∈ D) (hq : q ∈ D) (hne : p ≠ q) :
    G.Adj p q ∧ D = {p,q} := by
  rcases hd with rfl | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact hp.elim
  · exact (hne (hp.trans hq.symm)).elim
  · rcases hp with rfl | rfl <;> rcases hq with he | he
    · exact (hne he.symm).elim
    · exact ⟨he.symm ▸ hab, he.symm ▸ rfl⟩
    · exact ⟨he.symm ▸ hab.symm, by subst q; ext t; simp [or_comm]⟩
    · exact (hne he.symm).elim

private def Robust {V : Type} (G : SimpleGraph V) :=
  ∀ [Fintype V], ∀ D : Set V, SmallDeletion G D → NoCut G Dᶜ

set_option maxHeartbeats 1000000 in
private theorem ore_robust {V : Type} (G : SimpleGraph V) (ho : Ore G)
    (bound : Classical.choose oreBoundsSpec) : Robust G := by
  classical
  refine ore_induct G ho (fun _ K => Robust K) ?_ ?_
  · intro W K i _ D _ P hp a ha b hb
    by_cases hab : a = b
    · subst b
      rfl
    · exact hp a ha b hb (i.map_rel_iff.mp ((top_adj _ _).mpr (i.injective.ne hab)))
  · intro M N W A B K x y z S e oa _ _ ia ib hxy hx hy haa hbb hab _ D hd P hp
    let I := {n : N // n ≠ z}
    let a : M ↪ W := Function.Embedding.inl.trans e.toEmbedding
    let b : I ↪ W := Function.Embedding.inr.trans e.toEmbedding
    let _ : Fintype M := Fintype.ofInjective a a.injective
    let _ : Fintype I := Fintype.ofInjective b b.injective
    let _ : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    have ab (m : M) (n : I) : a m ≠ b n := fun he => Sum.inl_ne_inr (e.injective he)
    have cover (t : W) : (∃ m, a m = t) ∨ ∃ n, b n = t := by
      cases he : e.symm t with
      | inl m => exact Or.inl ⟨m, (e.symm_apply_eq.mp he).symm⟩
      | inr n => exact Or.inr ⟨n, (e.symm_apply_eq.mp he).symm⟩
    have hnxy : ¬ K.Adj (a x) (a y) := fun he => ((haa x y).mp he).2 rfl
    have oneXY : a x ∉ D ∨ a y ∉ D := by
      by_contra h
      push Not at h
      exact hnxy (mixed_deletion K hd h.1 h.2 (a.injective.ne hxy.ne)).1
    obtain ⟨nx, hnx, hzx⟩ := hx
    obtain ⟨ny, hny, hzy⟩ := hy
    let iX : I := ⟨nx, hzx.ne.symm⟩
    let iY : I := ⟨ny, hzy.ne.symm⟩
    have crossX : K.Adj (a x) (b iX) := (hab _ _).mpr ⟨hzx, Or.inl ⟨rfl, hnx⟩⟩
    have crossY : K.Adj (a y) (b iY) := (hab _ _).mpr ⟨hzy, Or.inr ⟨rfl, hny⟩⟩
    have haD : SmallDeletion A (a ⁻¹' D) :=
      smallDeletion_comap A K a D hd (fun m n h => ((haa m n).mp h).1)
    have left_transfer (hxy' : a x ∉ D → a y ∉ D → (a x ∈ P ↔ a y ∈ P)) :
        ∀ m, a m ∉ D → ∀ n, a n ∉ D → (a m ∈ P ↔ a n ∈ P) := by
      apply ia (a ⁻¹' D) haD (a ⁻¹' P)
      intro m hm n hn hmn
      by_cases he : s(m,n) = s(x,y)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy' hm hn
        · exact (hxy' hn hm).symm
      · exact hp _ hm _ hn ((haa m n).mpr ⟨hmn, he⟩)
    have classify (l : W) (hl : l ∉ D)
        (hL : ∀ m, a m ∉ D → (a m ∈ P ↔ l ∈ P))
        (hR : ∀ n, b n ∉ D → (b n ∈ P ↔ l ∈ P)) :
        ∀ v ∈ Dᶜ, ∀ w ∈ Dᶜ, (v ∈ P ↔ w ∈ P) := by
      have all (v : W) (hv : v ∉ D) : v ∈ P ↔ l ∈ P := by
        rcases cover v with ⟨m, rfl⟩ | ⟨n, rfl⟩
        · exact hL m hv
        · exact hR n hv
      exact fun v hv w hw => (all v hv).trans (all w hw).symm
    by_cases hR : ∃ q : I, b q ∈ D
    · obtain ⟨q, hq⟩ := hR
      by_cases hL : ∃ m : M, a m ∈ D
      · obtain ⟨m, hm⟩ := hL
        obtain ⟨hc, he⟩ := mixed_deletion K hd hm hq (ab m q)
        obtain ⟨hzq, hmS⟩ := (hab m q).mp hc
        have right_transfer (p r : I) (hp' : b p ∉ D) (hr' : b r ∉ D) :
            b p ∈ P ↔ b r ∈ P := by
          let C : Set N := {z, (q : N)}
          have hC : SmallDeletion B C := Or.inr (Or.inr ⟨z, q, hzq, rfl⟩)
          let Q : Set N := {t | ∃ ht : t ≠ z, b ⟨t, ht⟩ ∈ P}
          have mapQ (t : I) : (t : N) ∈ Q ↔ b t ∈ P :=
            ⟨fun ⟨_, ht⟩ => ht, fun ht => ⟨t.property, ht⟩⟩
          have stay (t : I) (ht : b t ∉ D) : (t : N) ∈ Cᶜ := by
            intro h
            rcases h with h | h
            · exact t.property h
            · exact ht ((congrArg b (Subtype.ext h)).symm ▸ hq)
          apply (mapQ p).symm.trans ((ib C hC Q ?_ p (stay p hp') r (stay r hr')).trans (mapQ r))
          intro t ht s hs hadj
          have ht' : t ≠ z := fun h => ht (Or.inl h)
          have hs' : s ≠ z := fun h => hs (Or.inl h)
          have use (t : I) (ht : (t : N) ∈ Cᶜ) : b t ∉ D := by
            rw [he]
            rintro h
            rcases h with h | h
            · exact (ab m t) h.symm
            · exact ht (Or.inr (congrArg Subtype.val (b.injective h)))
          exact (mapQ ⟨t, ht'⟩).trans ((hp _ (use _ ht) _ (use _ hs) ((hbb _ _).mpr hadj)).trans
            (mapQ ⟨s, hs'⟩).symm)
        rcases hmS with ⟨hmx, hqs⟩ | ⟨hmy, hqs⟩
        · subst m
          have hy' : a y ∉ D := oneXY.resolve_left (not_not.mpr hm)
          have hyb : b iY ∉ D := by
            rw [he]
            rintro h
            rcases h with h | h
            · exact (ab x iY) h.symm
            · have he : (q : N) = ny := (congrArg Subtype.val (b.injective h)).symm
              exact hny (he ▸ hqs)
          exact classify (a y) hy' (fun m hm' => left_transfer (fun h _ => (h hm).elim) m hm' y hy')
            (fun n hn => (right_transfer n iY hn hyb).trans (hp _ hy' _ hyb crossY).symm)
        · subst m
          have hx' : a x ∉ D := oneXY.resolve_right (not_not.mpr hm)
          have hxb : b iX ∉ D := by
            rw [he]
            rintro h
            rcases h with h | h
            · exact (ab y iX) h.symm
            · have he : nx = (q : N) := congrArg Subtype.val (b.injective h)
              exact hqs (he ▸ hnx)
          exact classify (a x) hx' (fun m hm' => left_transfer (fun _ h => (h hm).elim) m hm' x hx')
            (fun n hn => (right_transfer n iX hn hxb).trans (hp _ hx' _ hxb crossX).symm)
      · push Not at hL
        have hl := ore_nocut_del A bound oa hxy (a ⁻¹' P) (fun m _ n _ h =>
          hp _ (hL m) _ (hL n) ((haa m n).mpr ((del_adj A).mp h)))
        let j0 (v : N) := if h : v = z then a x else b ⟨v, h⟩
        have jz : j0 z = a x := by simp [j0]
        have jr (t : I) : j0 t = b t := by simp [j0, t.property]
        have jinj : Function.Injective j0 := by
          intro p r h
          by_cases hp : p = z <;> by_cases hr : r = z
          · exact hp.trans hr.symm
          · subst p
            exact (ab x ⟨r, hr⟩ ((jz.symm.trans h).trans (jr ⟨r, hr⟩))).elim
          · subst r
            exact (ab x ⟨p, hp⟩ ((jz.symm.trans h.symm).trans (jr ⟨p, hp⟩))).elim
          · exact congrArg Subtype.val (b.injective ((jr ⟨p, hp⟩).symm.trans (h.trans (jr ⟨r, hr⟩))))
        let j : N ↪ W := ⟨j0, jinj⟩
        have hj (p r : N) (h : K.Adj (j p) (j r)) : B.Adj p r := by
          change K.Adj (j0 p) (j0 r) at h
          by_cases hp : p = z <;> by_cases hr : r = z
          · subst p; subst r; exact (K.irrefl h).elim
          · subst p; rw [jz, jr ⟨r, hr⟩] at h; exact ((hab _ _).mp h).1
          · subst r; rw [jr ⟨p, hp⟩, jz] at h; exact ((hab _ _).mp h.symm).1.symm
          · rw [jr ⟨p, hp⟩, jr ⟨r, hr⟩] at h; exact (hbb _ _).mp h
        have sb := smallDeletion_comap B K j D hd hj
        have c (t : I) (ht : b t ∉ D) : (t : N) ∈ (j ⁻¹' D)ᶜ := by
          change j0 t ∉ D
          rwa [jr]
        have center (t : I) (ht : b t ∉ D) (hz : B.Adj z t) : j0 z ∈ P ↔ j0 t ∈ P := by
          rw [jz, jr]
          by_cases hs : (t : N) ∈ S
          · exact hp _ (hL x) _ ht ((hab _ _).mpr ⟨hz, Or.inl ⟨rfl, hs⟩⟩)
          · exact (hl x (mem_univ _) y (mem_univ _)).trans
              (hp _ (hL y) _ ht ((hab _ _).mpr ⟨hz, Or.inr ⟨rfl, hs⟩⟩))
        have bpart (n : I) (hn : b n ∉ D) : b n ∈ P ↔ a x ∈ P := by
          have hB := ib (j ⁻¹' D) sb (j ⁻¹' P)
          have hpJ : ∀ p ∈ (j ⁻¹' D)ᶜ, ∀ r ∈ (j ⁻¹' D)ᶜ, B.Adj p r →
              (p ∈ j ⁻¹' P ↔ r ∈ j ⁻¹' P) := by
            intro p hp' r hr' ha'
            change j0 p ∉ D at hp'
            change j0 r ∉ D at hr'
            change j0 p ∈ P ↔ j0 r ∈ P
            by_cases hpz : p = z <;> by_cases hrz : r = z
            · subst p; subst r; rfl
            · subst p; exact center ⟨r, hrz⟩ (by rwa [jr ⟨r, hrz⟩] at hr') ha'
            · subst r; exact (center ⟨p, hpz⟩ (by rwa [jr ⟨p, hpz⟩] at hp') ha'.symm).symm
            · rw [jr ⟨p, hpz⟩] at hp'
              rw [jr ⟨r, hrz⟩] at hr'
              rw [jr ⟨p, hpz⟩, jr ⟨r, hrz⟩]
              exact @hp _ hp' _ hr' ((hbb _ _).mpr ha')
          have h := hB hpJ n (c n hn) z (by change j0 z ∉ D; rw [jz]; exact hL x)
          change j0 n ∈ P ↔ j0 z ∈ P at h
          rwa [jr, jz] at h
        exact classify (a x) (hL x) (fun m _ => hl m (mem_univ _) x (mem_univ _)) bpart
    · push Not at hR
      have right_transfer (p q : I) : b p ∈ P ↔ b q ∈ P := by
        let Q : Set N := {t | ∃ ht : t ≠ z, b ⟨t, ht⟩ ∈ P}
        have hC : SmallDeletion B ({z} : Set N) := Or.inr (Or.inl ⟨z, rfl⟩)
        have hc' := ib {z} hC Q
        have h := hc' (fun p hp' q hq' ha' => ⟨fun ⟨_, h⟩ =>
          ⟨hq', (hp _ (hR ⟨p, hp'⟩) _ (hR ⟨q, hq'⟩) ((hbb _ _).mpr ha')).mp h⟩,
          fun ⟨_, h⟩ => ⟨hp', (hp _ (hR ⟨p, hp'⟩) _ (hR ⟨q, hq'⟩) ((hbb _ _).mpr ha')).mpr h⟩⟩)
          p p.property q q.property
        exact ⟨fun hP => (h.mp ⟨p.property, hP⟩).choose_spec,
          fun hP => (h.mpr ⟨q.property, hP⟩).choose_spec⟩
      have same (hx' : a x ∉ D) (hy' : a y ∉ D) : a x ∈ P ↔ a y ∈ P :=
        (hp _ hx' _ (hR iX) crossX).trans ((right_transfer iX iY).trans (hp _ hy' _ (hR iY) crossY).symm)
      rcases oneXY with hx' | hy'
      · exact classify (a x) hx' (fun m hm => left_transfer same m hm x hx')
          (fun n _ => (right_transfer n iX).trans (hp _ hx' _ (hR iX) crossX).symm)
      · exact classify (a y) hy' (fun m hm => left_transfer same m hm y hy')
          (fun n _ => (right_transfer n iY).trans (hp _ hy' _ (hR iY) crossY).symm)

private structure Split (M N V : Type) (A : SimpleGraph M) (B : SimpleGraph N)
    (K : SimpleGraph V) (x y : M) (z : N) where
  sides : Set N
  e : M ⊕ {n : N // n ≠ z} ≃ V
  xy : A.Adj x y
  left_exists : ∃ n ∈ sides, B.Adj z n
  right_exists : ∃ n ∉ sides, B.Adj z n
  aa : ∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)
  bb : ∀ a b : {n : N // n ≠ z}, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b
  ab : ∀ a (b : {n : N // n ≠ z}), K.Adj (e (.inl a)) (e (.inr b)) ↔
    B.Adj z b ∧ (a = x ∧ ↑b ∈ sides ∨ a = y ∧ ↑b ∉ sides)

namespace Split

variable {M N V : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph V}
  {x y : M} {z : N} (s : Split M N V A B K x y z)

private def a : M ↪ V := Function.Embedding.inl.trans s.e.toEmbedding
private def b : {n : N // n ≠ z} ↪ V := Function.Embedding.inr.trans s.e.toEmbedding
private abbrev boundary : Set V := {s.a x, s.a y}
private abbrev sideA : Set V := range s.a
private abbrev sideB : Set V := s.boundary ∪ range s.b

private theorem cover (v : V) : (∃ m, s.a m = v) ∨ ∃ n, s.b n = v := by
  cases h : s.e.symm v with
  | inl m => exact Or.inl ⟨m, (s.e.symm_apply_eq.mp h).symm⟩
  | inr n => exact Or.inr ⟨n, (s.e.symm_apply_eq.mp h).symm⟩

private theorem a_ne_b (m : M) (n : {n : N // n ≠ z}) : s.a m ≠ s.b n :=
  fun h => Sum.inl_ne_inr (s.e.injective h)

private theorem a_mem_sideB (m : M) : s.a m ∈ s.sideB ↔ m = x ∨ m = y := by
  change (s.a m = s.a x ∨ s.a m = s.a y) ∨ (∃ n, s.b n = s.a m) ↔ _
  simp only [s.a.injective.eq_iff]
  exact or_iff_left (by rintro ⟨n, h⟩; exact s.a_ne_b m n h.symm)

private theorem b_not_sideA (n : {n : N // n ≠ z}) : s.b n ∉ s.sideA :=
  fun ⟨m, h⟩ => s.a_ne_b m n h

private theorem cross {v w : V} (hv : v ∈ s.sideA \ s.sideB) (hw : w ∈ s.sideB \ s.sideA) :
    ¬ K.Adj v w := by
  obtain ⟨⟨m, rfl⟩, hm⟩ := hv
  rcases hw.1 with h | ⟨n, rfl⟩
  · exact (hw.2 (h.elim (fun he => he.symm ▸ mem_range_self x) (fun he => he.symm ▸ mem_range_self y))).elim
  · exact fun h => hm ((s.a_mem_sideB m).mpr (Or.imp And.left And.left ((s.ab m n).mp h).2))

private theorem not_xy : ¬ K.Adj (s.a x) (s.a y) := fun h => ((s.aa x y).mp h).2 rfl

private theorem cover_sets : s.sideA ∪ s.sideB = univ := by
  ext v
  exact ⟨fun _ => trivial, fun _ => (s.cover v).imp id Or.inr⟩

private theorem inter_sets : s.sideA ∩ s.sideB = s.boundary := by
  ext v
  constructor
  · rintro ⟨⟨m, rfl⟩, hm⟩
    rcases (s.a_mem_sideB m).mp hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hv
    refine ⟨?_, Or.inl hv⟩
    rcases hv with h | h
    · exact ⟨x, h.symm⟩
    · exact ⟨y, h.symm⟩

private def project (v : V) : N := (s.e.symm v).elim (fun _ => z) Subtype.val

@[simp] private theorem project_a (m : M) : s.project (s.a m) = z := by simp [project, a]
@[simp] private theorem project_b (n : {n : N // n ≠ z}) : s.project (s.b n) = n := by simp [project, b]

private theorem project_adj {v w : V} (hv : v ∈ s.sideB) (hw : w ∈ s.sideB)
    (h : K.Adj v w) : B.Adj (s.project v) (s.project w) := by
  rcases s.cover v with ⟨m, rfl⟩ | ⟨n, rfl⟩ <;> rcases s.cover w with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rcases (s.a_mem_sideB m).mp hv with rfl | rfl <;>
      rcases (s.a_mem_sideB p).mp hw with rfl | rfl
    · exact (K.irrefl h).elim
    · exact (s.not_xy h).elim
    · exact (s.not_xy h.symm).elim
    · exact (K.irrefl h).elim
  · simpa only [project_a, project_b] using ((s.ab m q).mp h).1
  · simpa only [project_a, project_b] using ((s.ab p n).mp h.symm).1.symm
  · simpa only [project_b] using (s.bb n q).mp h

private theorem proj_fiber (v : V) (hv : v ∈ s.sideB) (h : s.project v = z) : v ∈ s.boundary := by
  rcases s.cover v with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · exact ((s.a_mem_sideB m).mp hv).imp (congrArg s.a) (congrArg s.a)
  · exact (n.property ((s.project_b n).symm.trans h)).elim

private theorem proj_inj {v w : V} (h : s.project v = s.project w) (hn : s.project v ≠ z) : v = w := by
  rcases s.cover v with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · exact (hn (s.project_a m)).elim
  rcases s.cover w with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact (hn (h.trans (s.project_a p))).elim
  · exact congrArg s.b (Subtype.ext ((s.project_b n).symm.trans (h.trans (s.project_b q))))

private theorem unique_attachment {v w t : V} (hv : v ∈ s.boundary) (hw : w ∈ s.boundary)
    (hvt : K.Adj v t) (hwt : K.Adj w t) (ht : s.project t ≠ z) : v = w := by
  obtain ⟨n, rfl⟩ := (s.cover t).resolve_left (by rintro ⟨m, rfl⟩; exact ht (s.project_a m))
  rcases hv with h | h <;> rcases hw with he | he
  · exact h.trans he.symm
  · rw [h] at hvt
    rw [he] at hwt
    rcases ((s.ab x n).mp hvt).2 with ⟨_, hx⟩ | ⟨h, _⟩
    · rcases ((s.ab y n).mp hwt).2 with ⟨h, _⟩ | ⟨_, hy⟩
      · exact (s.xy.ne h.symm).elim
      · exact (hy hx).elim
    · exact (s.xy.ne h).elim
  · rw [h] at hvt
    rw [he] at hwt
    rcases ((s.ab y n).mp hvt).2 with ⟨h, _⟩ | ⟨_, hy⟩
    · exact (s.xy.ne h.symm).elim
    · rcases ((s.ab x n).mp hwt).2 with ⟨_, hx⟩ | ⟨h, _⟩
      · exact (hy hx).elim
      · exact (s.xy.ne h).elim
  · exact h.trans he.symm

private theorem inject_edges {U : Set V} (hU : U ⊆ s.sideB) :
    Set.InjOn (Sym2.map s.project) (internal K U) := by
  intro p hp q hq he
  induction p using Sym2.ind with
  | h m n =>
    induction q using Sym2.ind with
    | h m' n' =>
      change (K.Adj m n ∧ m ∈ U ∧ n ∈ U) at hp
      change (K.Adj m' n' ∧ m' ∈ U ∧ n' ∈ U) at hq
      have eqpair (m n m' n' : V) (hp : K.Adj m n) (hq : K.Adj m' n')
          (hm : m ∈ s.sideB) (hn : n ∈ s.sideB) (hm' : m' ∈ s.sideB) (hn' : n' ∈ s.sideB)
          (he : s.project m = s.project m') (he' : s.project n = s.project n') :
          m = m' ∧ n = n' := by
        have hneq := (s.project_adj hm hn hp).ne
        by_cases h : s.project m = z
        · have hnz : s.project n ≠ z := fun h' => hneq (h.trans h'.symm)
          have hen := s.proj_inj he' hnz
          subst n'
          exact ⟨s.unique_attachment (s.proj_fiber m hm h) (s.proj_fiber m' hm' (he.symm.trans h))
            hp hq hnz, rfl⟩
        · have hem := s.proj_inj he h
          subst m'
          by_cases hz : s.project n = z
          · exact ⟨rfl, s.unique_attachment (s.proj_fiber n hn hz)
              (s.proj_fiber n' hn' (he'.symm.trans hz)) hp.symm hq.symm h⟩
          · exact ⟨rfl, s.proj_inj he' hz⟩
      rcases Sym2.eq_iff.mp he with ⟨he, hef⟩ | ⟨he, hef⟩
      · exact Sym2.eq_iff.mpr (Or.inl (eqpair m n m' n' hp.1 hq.1 (hU hp.2.1)
          (hU hp.2.2) (hU hq.2.1) (hU hq.2.2) he hef))
      · exact Sym2.eq_iff.mpr (Or.inr (eqpair m n n' m' hp.1 hq.1.symm (hU hp.2.1)
          (hU hp.2.2) (hU hq.2.2) (hU hq.2.1) he hef))

private theorem image_edges_subset {U : Set V} (hU : U ⊆ s.sideB) :
    Sym2.map s.project '' internal K U ⊆ internal B (s.project '' U) := by
  rintro p ⟨q, hq, rfl⟩
  induction q using Sym2.ind with
  | h m n =>
    change (K.Adj m n ∧ m ∈ U ∧ n ∈ U) at hq
    exact ⟨s.project_adj (hU hq.2.1) (hU hq.2.2) hq.1,
      mem_image_of_mem _ hq.2.1, mem_image_of_mem _ hq.2.2⟩

private theorem lift_edge {m n : N} (h : B.Adj m n) :
    ∃ v ∈ s.sideB, ∃ w ∈ s.sideB, K.Adj v w ∧ s.project v = m ∧ s.project w = n := by
  have center (n : N) (h : B.Adj z n) :
      ∃ v ∈ s.boundary, K.Adj v (s.b ⟨n, h.ne.symm⟩) := by
    by_cases hn : n ∈ s.sides
    · exact ⟨s.a x, Or.inl rfl, (s.ab _ _).mpr ⟨h, Or.inl ⟨rfl, hn⟩⟩⟩
    · exact ⟨s.a y, Or.inr rfl, (s.ab _ _).mpr ⟨h, Or.inr ⟨rfl, hn⟩⟩⟩
  by_cases hm : m = z
  · subst m
    obtain ⟨v, hv, ha⟩ := center n h
    have p : s.project v = z := by rcases hv with h | h <;> rw [h, project_a]
    exact ⟨v, Or.inl hv, s.b ⟨n, h.ne.symm⟩, Or.inr (mem_range_self _), ha, p, s.project_b _⟩
  by_cases hn : n = z
  · subst n
    obtain ⟨v, hv, ha⟩ := center m h.symm
    have p : s.project v = z := by rcases hv with h | h <;> rw [h, project_a]
    exact ⟨s.b ⟨m, hm⟩, Or.inr (mem_range_self _), v, Or.inl hv, ha.symm, s.project_b _, p⟩
  exact ⟨s.b ⟨m, hm⟩, Or.inr (mem_range_self _), s.b ⟨n, hn⟩, Or.inr (mem_range_self _),
    (s.bb _ _).mpr h, s.project_b _, s.project_b _⟩

private theorem image_edges_both {U : Set V} (hU : U ⊆ s.sideB) (hC : s.boundary ⊆ U) :
    Sym2.map s.project '' internal K U = internal B (s.project '' U) := by
  refine Subset.antisymm (s.image_edges_subset hU) ?_
  intro p hp
  induction p using Sym2.ind with
  | h m n =>
    change B.Adj m n ∧ m ∈ s.project '' U ∧ n ∈ s.project '' U at hp
    obtain ⟨v, hv, w, hw, ha, he, he'⟩ := s.lift_edge hp.1
    have inU (t : V) (ht : t ∈ s.sideB) (hp : s.project t ∈ s.project '' U) : t ∈ U := by
      by_cases he : s.project t = z
      · exact hC (s.proj_fiber t ht he)
      · obtain ⟨q, hq, hh⟩ := hp
        exact (s.proj_inj hh (hh.symm ▸ he)) ▸ hq
    exact ⟨s(v,w), ⟨ha, inU v hv (he.symm ▸ hp.2.1), inU w hw (he'.symm ▸ hp.2.2)⟩,
      by rw [Sym2.map_mk, he, he']⟩

private theorem rho_sideB_both [Finite N] [Finite V] {U : Set V}
    (hU : U ⊆ s.sideB) (hC : s.boundary ⊆ U) :
    rho K U = rho B (s.project '' U) + 18 := by
  have edges := (s.inject_edges hU).ncard_image
  rw [s.image_edges_both hU hC, internal_card, internal_card] at edges
  have verts : s.project '' (U \ {s.a y}) = s.project '' U := by
    refine Subset.antisymm (image_mono sdiff_subset) ?_
    rintro t ⟨v, hv, rfl⟩
    by_cases he : v = s.a y
    · subst v
      exact ⟨s.a x, ⟨hC (Or.inl rfl), s.a.injective.ne s.xy.ne⟩,
        (s.project_a x).trans (s.project_a y).symm⟩
    · exact ⟨v, ⟨hv, he⟩, rfl⟩
  have hinj : Set.InjOn s.project (U \ {s.a y}) := by
    intro v hv w hw he
    by_cases hz : s.project v = z
    · have h1 := s.proj_fiber v (hU hv.1) hz
      have h2 := s.proj_fiber w (hU hw.1) (he.symm.trans hz)
      exact (h1.resolve_right hv.2).trans (h2.resolve_right hw.2).symm
    · exact s.proj_inj he hz
  have hc := hinj.ncard_image
  rw [verts] at hc
  have hn := ncard_sdiff_singleton_add_one (hC (Or.inr rfl))
  unfold rho
  omega

end Split

private abbrev border {V : Type} (G : SimpleGraph V) (U : Set V) :=
  {v ∈ U | ∃ w ∉ U, G.Adj v w}

private def Standard {V : Type} (G : SimpleGraph V) (U : Set V) :=
  rho G U = 18 ∧ ∃ x y : U, x ≠ y ∧
    border G U = {(x : V), (y : V)} ∧
    (G.induce (U \ ({(x : V), (y : V)} : Set V))).Connected ∧
    ¬ (add (G.induce U) x y).Colorable 4

private noncomputable def induceImageIso {V W : Type} (G : SimpleGraph V) (K : SimpleGraph W)
    (f : V → W) (U : Set V) (hf : Set.InjOn f U)
    (h : ∀ a ∈ U, ∀ b ∈ U, K.Adj (f a) (f b) ↔ G.Adj a b) :
    G.induce U ≃g K.induce (f '' U) :=
  ⟨Equiv.ofBijective (fun a => ⟨f a, mem_image_of_mem f a.property⟩)
    ⟨fun a b he => Subtype.ext (hf a.property b.property (congrArg Subtype.val he)),
      by rintro ⟨b, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩⟩,
    fun {a b} => h a a.property b b.property⟩

private def add_map {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (f : V ↪ W) {x y : V} {p q : W}
    (hf : ∀ a b, G.Adj a b → K.Adj (f a) (f b))
    (hx : f x = p) (hy : f y = q) :
    add G x y →g add K p q :=
  ⟨f, fun {a b} h => by
    rcases h with h | ⟨h, hn⟩
    · exact Or.inl (hf _ _ h)
    · exact Or.inr ⟨by change s(f a, f b) = s(p,q); rw [← hx, ← hy, ← Sym2.map_mk, ← Sym2.map_mk, h],
        f.injective.ne hn⟩⟩

private theorem standard_map {V W : Type} (G : SimpleGraph V) (K : SimpleGraph W)
    (f : V → W) (U : Set V) (hf : Set.InjOn f U)
    (h : ∀ a ∈ U, ∀ b ∈ U, K.Adj (f a) (f b) ↔ G.Adj a b)
    (hb : ∀ a ∈ U, f a ∈ border K (f '' U) ↔ a ∈ border G U)
    (hs : Standard G U) : Standard K (f '' U) := by
  obtain ⟨hρ, x, y, hxy, hb', hc, hn⟩ := hs
  let i := induceImageIso G K f U hf h
  have he : f '' (U \ ({(x : V), (y : V)} : Set V)) =
      f '' U \ ({f x, f y} : Set W) := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hh⟩, rfl⟩
      exact ⟨mem_image_of_mem f hv, fun h => hh (h.imp (hf hv x.property) (hf hv y.property))⟩
    · rintro ⟨⟨v, hv, rfl⟩, hn⟩
      exact ⟨v, ⟨hv, fun he => hn (he.imp (congrArg f) (congrArg f))⟩, rfl⟩
  refine ⟨?_, i x, i y, i.injective.ne hxy, ?_, ?_, ?_⟩
  · unfold rho at hρ ⊢
    rw [hf.ncard_image, ← ncard_congr' i.mapEdgeSet]
    exact hρ
  · ext w
    constructor
    · intro hw
      obtain ⟨v, hv, rfl⟩ := hw.1
      have hh := (hb v hv).mp hw
      rw [hb'] at hh
      exact hh.imp (congrArg f) (congrArg f)
    · rintro (h | h)
      · change w = f x at h
        rw [h, hb x x.property, hb']
        exact Or.inl rfl
      · change w = f y at h
        rw [h, hb y y.property, hb']
        exact Or.inr rfl
  · change (K.induce (f '' U \ ({f x, f y} : Set W))).Connected
    rw [← he]
    exact (induceImageIso G K f _ (hf.mono sdiff_subset) (fun a ha b hb => h a ha.1 b hb.1)).connected_iff.mp hc
  · intro hcol
    exact hn (hcol.of_hom (add_map i.toEquiv.toEmbedding (fun a b => i.map_rel_iff.mpr) rfl rfl))

private theorem ore_border_nonadj {V : Type} [Fintype V] (G : SimpleGraph V) (ho : Ore G)
    (bound : Classical.choose oreBoundsSpec) {U : Set V} (hU : U ≠ univ)
    {u v : U} (hb : border G U = {(u : V), (v : V)})
    (hconn : (G.induce (U \ ({(u : V), (v : V)} : Set V))).Connected) :
    ¬ G.Adj u v := by
  intro h
  let C : Set V := {(u : V), (v : V)}
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b, hb'⟩ := ssubset_univ_iff_nonempty_compl.mp (ssubset_univ_iff.mpr hU)
  have hNC := ore_robust G ho bound C (Or.inr (Or.inr ⟨u, v, h, rfl⟩)) U
  have hbC : b ∈ Cᶜ := fun hm => hb' (hm.elim (fun he => he.symm ▸ u.property) (fun he => he.symm ▸ v.property))
  apply hb'
  apply (hNC ?_ a a.property.2 b hbC).mp a.property.1
  intro p hp q hq h
  exact ⟨fun hpU => by
    by_contra hh
    apply hp
    change p ∈ ({(u : V), (v : V)} : Set V)
    exact (hb ▸ (show p ∈ border G U from ⟨hpU, q, hh, h⟩)),
    fun hqU => by
      by_contra hh
      apply hq
      change q ∈ ({(u : V), (v : V)} : Set V)
      exact (hb ▸ (show q ∈ border G U from ⟨hqU, p, hh, h.symm⟩))⟩

private theorem nonempty_after_small {V : Type} [Fintype V] (G : SimpleGraph V) (ho : Ore G)
    (D : Set V) (hd : SmallDeletion G D) : (Dᶜ : Set V).Nonempty := by
  obtain ⟨i⟩ := ore_five G ho
  have hc := Fintype.card_le_of_injective i i.injective
  rw [Fintype.card_fin] at hc
  have hd' : D.ncard ≤ 2 := by
    rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ 
    · simp
    · simp
    · simpa using ncard_insert_le _ ({_} : Set V)
  refine (ncard_pos (Set.toFinite _)).mp ?_
  have h := ncard_add_ncard_compl D
  rw [Nat.card_eq_fintype_card] at h
  omega

private theorem connected_after_small {V : Type} [Fintype V] (G : SimpleGraph V) (ho : Ore G)
    (bound : Classical.choose oreBoundsSpec) (D : Set V) (hd : SmallDeletion G D) :
    (G.induce Dᶜ).Connected := by
  let _ : Nonempty ↥(Dᶜ : Set V) := (nonempty_after_small G ho D hd).to_subtype
  exact ⟨(connected_nocut G Dᶜ).mpr (ore_robust G ho bound D hd)⟩

namespace Split

variable {M N V : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph V}
  {x y : M} {z : N} (s : Split M N V A B K x y z)

private theorem left_border {U : Set M} (hU : ¬ (x ∈ U ∧ y ∈ U)) {m : M} (hm : m ∈ U) :
    s.a m ∈ border K (s.a '' U) ↔ m ∈ border A U := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, v, hv, ha⟩
    rcases s.cover v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨hm, n, fun hn => hv (mem_image_of_mem _ hn), ((s.aa m n).mp ha).1⟩
    · rcases ((s.ab m n).mp ha).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨hm, y, fun hy => hU ⟨hm, hy⟩, s.xy⟩
      · exact ⟨hm, x, fun hx => hU ⟨hx, hm⟩, s.xy.symm⟩
  · rintro ⟨_, n, hn, ha⟩
    refine ⟨mem_image_of_mem _ hm, ?_⟩
    by_cases he : s(m,n) = s(x,y)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨p, hp, hzp⟩ := s.left_exists
        exact ⟨s.b ⟨p, hzp.ne.symm⟩, by rintro ⟨m, hm, h⟩; exact s.a_ne_b m _ h,
          (s.ab _ _).mpr ⟨hzp, Or.inl ⟨rfl, hp⟩⟩⟩
      · obtain ⟨p, hp, hzp⟩ := s.right_exists
        exact ⟨s.b ⟨p, hzp.ne.symm⟩, by rintro ⟨m, hm, h⟩; exact s.a_ne_b m _ h,
          (s.ab _ _).mpr ⟨hzp, Or.inr ⟨rfl, hp⟩⟩⟩
    · exact ⟨s.a n, by rintro ⟨m, hm, he⟩; exact hn (s.a.injective he ▸ hm),
        (s.aa m n).mpr ⟨ha, he⟩⟩

private theorem lift_left {U : Set M} (hU : ¬ (x ∈ U ∧ y ∈ U)) (h : Standard A U) :
    Standard K (s.a '' U) := by
  apply standard_map A K s.a U s.a.injective.injOn ?_ (fun m hm => s.left_border hU hm) h
  intro m hm n hn
  refine (s.aa m n).trans (and_iff_left ?_)
  intro he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hU ⟨hm, hn⟩
  · exact hU ⟨hn, hm⟩

end Split

private theorem standard_lift_inv {V W : Type} (G : SimpleGraph V) (K : SimpleGraph W)
    (f : V → W) (U : Set V) (hf : Set.InjOn f U)
    (h : ∀ a ∈ U, ∀ b ∈ U, K.Adj (f a) (f b) ↔ G.Adj a b)
    (hb : ∀ a ∈ U, f a ∈ border K (f '' U) ↔ a ∈ border G U)
    (hs : Standard K (f '' U)) : Standard G U := by
  obtain ⟨a, ha⟩ := (show (f '' U).Nonempty from by
    obtain ⟨_, p, _, _, _, _, _⟩ := hs
    exact ⟨p, p.property⟩)
  obtain ⟨v, hv, _⟩ := ha
  let _ : Nonempty V := ⟨v⟩
  let g := Function.invFunOn f U
  have hImage : g '' (f '' U) = U := hf.invFunOn_image Subset.rfl
  rw [← hImage]
  apply standard_map K G g (f '' U) (Function.invFunOn_injOn_image f U) ?_ ?_ hs
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change G.Adj (Function.invFunOn f U (f a)) (Function.invFunOn f U (f b)) ↔ K.Adj (f a) (f b)
    rw [hf.leftInvOn_invFunOn ha, hf.leftInvOn_invFunOn hb]
    exact (h a ha b hb).symm
  · rintro _ ⟨a, ha, rfl⟩
    rw [hImage]
    change Function.invFunOn f U (f a) ∈ border G U ↔ f a ∈ border K (f '' U)
    rw [hf.leftInvOn_invFunOn ha]
    exact (hb a ha).symm

namespace Split

variable {M N V : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph V}
  {x y : M} {z : N} (s : Split M N V A B K x y z)

private theorem right_proj_inj {U : Set V} (hU : U ⊆ s.sideB)
    (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U)) : Set.InjOn s.project U := by
  intro v hv w hw he
  by_cases hz : s.project v = z
  · rcases s.proj_fiber v (hU hv) hz with h | h <;> rcases s.proj_fiber w (hU hw) (he.symm.trans hz) with h' | h'
    · exact h.trans h'.symm
    · exact (hn ⟨h ▸ hv, h' ▸ hw⟩).elim
    · exact (hn ⟨h' ▸ hw, h ▸ hv⟩).elim
    · exact h.trans h'.symm
  · exact s.proj_inj he hz

private theorem right_lift_exact {U : Set V} (hU : U ⊆ s.sideB)
    (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U))
    (hE : Sym2.map s.project '' internal K U = internal B (s.project '' U))
    {v w : V} (hv : v ∈ U) (hw : w ∈ U) :
    B.Adj (s.project v) (s.project w) ↔ K.Adj v w := by
  refine ⟨?_, s.project_adj (hU hv) (hU hw)⟩
  intro ha
  have hh : s(s.project v, s.project w) ∈ internal B (s.project '' U) :=
    ⟨ha, mem_image_of_mem _ hv, mem_image_of_mem _ hw⟩
  rw [← hE] at hh
  obtain ⟨q, hq, he⟩ := hh
  induction q using Sym2.ind with
  | h a b =>
    change K.Adj a b ∧ a ∈ U ∧ b ∈ U at hq
    have inj := s.right_proj_inj hU hn
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (inj hq.2.1 hv h1) ▸ (inj hq.2.2 hw h2) ▸ hq.1
    · exact (inj hq.2.1 hw h1) ▸ (inj hq.2.2 hv h2) ▸ hq.1.symm

private theorem right_lift_exact_subset {U T : Set V} (hU : U ⊆ s.sideB) (hTU : T ⊆ U)
    (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U))
    (hE : Sym2.map s.project '' internal K U = internal B (s.project '' U)) :
    Sym2.map s.project '' internal K T = internal B (s.project '' T) := by
  refine Subset.antisymm (s.image_edges_subset (hTU.trans hU)) ?_
  intro p hp
  induction p using Sym2.ind with
  | h m n =>
    obtain ⟨ha, ⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩ : B.Adj m n ∧ m ∈ s.project '' T ∧ n ∈ s.project '' T := hp
    exact ⟨s(v,w), ⟨(s.right_lift_exact hU hn hE (hTU hv) (hTU hw)).mp ha, hv, hw⟩, rfl⟩

private theorem outer_left [Fintype M] (oa : Ore A) (bound : Classical.choose oreBoundsSpec)
    (m : M) (hm : m = x ∨ m = y) : ∃ t ∉ s.sideB, K.Adj (s.a m) t := by
  have neighbor (m n : M) (ha : A.Adj m n) : ∃ t, t ≠ n ∧ A.Adj m t := by
    by_contra h
    push Not at h
    obtain ⟨t, ht⟩ := nonempty_after_small A oa ({m,n} : Set M) (Or.inr (Or.inr ⟨m,n,ha,rfl⟩))
    have hc := ore_robust A oa bound {n} (Or.inr (Or.inl ⟨n, rfl⟩)) {m}
    have hm' : m ∈ ({n} : Set M)ᶜ := ha.ne
    have ht' : t ∈ ({n} : Set M)ᶜ := fun he => ht (Or.inr he)
    have he := hc (by
      intro p hp q hq hpq
      exact ⟨fun he => by
        change p = m at he
        subst p
        exact (h q hq hpq).elim,
        fun he => by
          change q = m at he
          subst q
          exact (h p hp hpq.symm).elim⟩) m hm' t ht'
    exact ht (Or.inl (he.mp rfl))
  rcases hm with hm | hm
  all_goals subst m
  · obtain ⟨t, ht, ha⟩ := neighbor x y s.xy
    exact ⟨s.a t, fun h => ((s.a_mem_sideB t).mp h).elim ha.ne.symm ht,
      (s.aa _ _).mpr ⟨ha, fun he => (Sym2.eq_iff.mp he).elim (fun h => ht h.2) (fun h => s.xy.ne h.1)⟩⟩
  · obtain ⟨t, ht, ha⟩ := neighbor y x s.xy.symm
    exact ⟨s.a t, fun h => ((s.a_mem_sideB t).mp h).elim ht ha.ne.symm,
      (s.aa _ _).mpr ⟨ha, fun he => (Sym2.eq_iff.mp he).elim (fun h => s.xy.ne h.1.symm) (fun h => ht h.2)⟩⟩

private theorem right_border [Fintype M] (oa : Ore A) (bound : Classical.choose oreBoundsSpec)
    {U : Set V} (hU : U ⊆ s.sideB) (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U))
    (hE : Sym2.map s.project '' internal K U = internal B (s.project '' U))
    {v : V} (hv : v ∈ U) : s.project v ∈ border B (s.project '' U) ↔ v ∈ border K U := by
  by_cases hz : s.project v = z
  · have kv : v ∈ border K U := by
      have hh : ∃ m, s.a m = v := (s.proj_fiber v (hU hv) hz).elim
        (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
      obtain ⟨m, hm⟩ := hh
      rw [← hm] at hv ⊢
      obtain ⟨t, ht, ha⟩ := s.outer_left oa bound m ((s.a_mem_sideB m).mp (hU hv))
      exact ⟨hv, t, fun ht' => ht (hU ht'), ha⟩
    refine iff_of_true ?_ kv
    refine ⟨mem_image_of_mem _ hv, ?_⟩
    rcases s.proj_fiber v (hU hv) hz with h | h
    · obtain ⟨n, hnS, hzn⟩ := s.right_exists
      refine ⟨n, ?_, hz.symm ▸ hzn⟩
      rintro ⟨w, hw, hwp⟩
      have hb : K.Adj v w := (s.right_lift_exact hU hn hE hv hw).mp (by rw [hz, hwp]; exact hzn)
      have hw' : w = s.b ⟨n, hzn.ne.symm⟩ := s.proj_inj (hwp.trans (s.project_b ⟨n, hzn.ne.symm⟩).symm) (hwp.symm ▸ hzn.ne.symm)
      rw [h, hw'] at hb
      rcases ((s.ab _ _).mp hb).2 with ⟨_, hs⟩ | ⟨hc, _⟩
      · exact hnS hs
      · exact s.xy.ne hc
    · obtain ⟨n, hnS, hzn⟩ := s.left_exists
      refine ⟨n, ?_, hz.symm ▸ hzn⟩
      rintro ⟨w, hw, hwp⟩
      have hb : K.Adj v w := (s.right_lift_exact hU hn hE hv hw).mp (by rw [hz, hwp]; exact hzn)
      have hw' : w = s.b ⟨n, hzn.ne.symm⟩ := s.proj_inj (hwp.trans (s.project_b ⟨n, hzn.ne.symm⟩).symm) (hwp.symm ▸ hzn.ne.symm)
      rw [h, hw'] at hb
      rcases ((s.ab _ _).mp hb).2 with ⟨hc, _⟩ | ⟨_, hs⟩
      · exact s.xy.ne hc.symm
      · exact hs hnS
  · obtain ⟨n, rfl⟩ := (s.cover v).resolve_left (by rintro ⟨m, rfl⟩; exact hz (s.project_a m))
    have nei (t : V) (h : K.Adj (s.b n) t) : t ∈ s.sideB := by
      rcases s.cover t with ⟨m, rfl⟩ | ⟨q, rfl⟩
      · exact (s.a_mem_sideB m).mpr (Or.imp And.left And.left ((s.ab m n).mp h.symm).2)
      · exact Or.inr (mem_range_self _)
    constructor
    · rintro ⟨_, w, hw, ha⟩
      obtain ⟨v, hv', t, ht, hh, h1, h2⟩ := s.lift_edge ha
      have he := s.proj_inj h1 (h1.symm ▸ hz)
      subst v
      exact ⟨hv, t, fun h => hw ⟨t, h, h2⟩, hh⟩
    · rintro ⟨_, t, ht, ha⟩
      refine ⟨mem_image_of_mem _ hv, s.project t, ?_, s.project_adj (hU hv) (nei t ha) ha⟩
      rintro ⟨w, hw, he⟩
      have ha' := (s.right_lift_exact hU hn hE hv hw).mp
        (he.symm ▸ s.project_adj (hU hv) (nei t ha) ha)
      by_cases hz' : s.project w = z
      · have hwt := s.unique_attachment (s.proj_fiber w (hU hw) hz')
          (s.proj_fiber t (nei t ha) (he.symm.trans hz')) ha'.symm ha.symm hz
        exact ht (hwt ▸ hw)
      · exact ht (s.proj_inj he hz' ▸ hw)

private theorem lift_right [Fintype M] (oa : Ore A) (bound : Classical.choose oreBoundsSpec)
    {U : Set V} (hU : U ⊆ s.sideB) (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U))
    (hE : Sym2.map s.project '' internal K U = internal B (s.project '' U))
    {T : Set N} (hT : T ⊆ s.project '' U) (hs : Standard B T) :
    ∃ R ⊆ U, Standard K R := by
  let R := U ∩ s.project ⁻¹' T
  have hR : R ⊆ U := inter_subset_left
  have he : s.project '' R = T := by
    ext t
    exact ⟨by rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv,
      fun ht => by obtain ⟨v, hv, rfl⟩ := hT ht; exact ⟨v, ⟨hv, ht⟩, rfl⟩⟩
  refine ⟨R, hR, standard_lift_inv K B s.project R (s.right_proj_inj (hR.trans hU)
    (fun h => hn ⟨hR h.1, hR h.2⟩))
    (fun v hv w hw => s.right_lift_exact hU hn hE (hR hv) (hR hw)) ?_ (he.symm ▸ hs)⟩
  intro v hv
  exact s.right_border oa bound (hR.trans hU) (fun h => hn ⟨hR h.1, hR h.2⟩)
    (s.right_lift_exact_subset hU hR hn hE) hv

end Split

namespace Split

variable {M N V : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph V}
  {x y : M} {z : N} (s : Split M N V A B K x y z)

private theorem projected_color {U : Set V} (_hU : U ⊆ s.sideB) {p : V} (hp : p ∈ U)
    (hpz : s.project p = z)
    (other : ∀ v ∈ s.sideB, v ∉ U → s.project v = z)
    (f : U → Fin 4)
    (valid : ∀ v w : U, K.Adj v w → f v ≠ f w)
    (extend : ∀ v ∈ s.sideB, v ∉ U → ∀ w : U, K.Adj v w → f ⟨p, hp⟩ ≠ f w)
    (agree : ∀ v : U, s.project v = z → f v = f ⟨p, hp⟩) :
    B.Colorable 4 := by
  classical
  have onto (n : N) : n ∈ s.project '' U := by
    by_cases hz : n = z
    · exact ⟨p, hp, hpz.trans hz.symm⟩
    · let v := s.b ⟨n, hz⟩
      have hv : v ∈ s.sideB := Or.inr (mem_range_self _)
      have he : s.project v = n := s.project_b _
      exact ⟨v, by by_contra hn; exact hz (he.symm.trans (other v hv hn)), he⟩
  let g (n : N) : U := ⟨(onto n).choose, (onto n).choose_spec.1⟩
  have pg (n : N) : s.project (g n) = n := (onto n).choose_spec.2
  let F (n : N) : Fin 4 := if n = z then f ⟨p, hp⟩ else f (g n)
  refine ⟨Coloring.mk F (fun {m n} ha => ?_)⟩
  obtain ⟨v, hv, w, hw, hh, hmv, hnw⟩ := s.lift_edge ha
  have reg (n : N) (hn : n ≠ z) (w : V) (hw : w ∈ s.sideB) (he : s.project w = n) :
      ∃ h : w ∈ U, F n = f ⟨w, h⟩ := by
    have h : w ∈ U := by by_contra hn'; exact hn (he.symm.trans (other w hw hn'))
    have h' : g n = ⟨w,h⟩ := Subtype.ext (s.proj_inj ((pg n).trans he.symm) ((pg n).symm ▸ hn))
    exact ⟨h, by simp [F, hn, h']⟩
  have center (n : N) (hn : n ≠ z) (v w : V) (hv : v ∈ s.sideB) (hw : w ∈ s.sideB)
      (hvz : s.project v = z) (hw' : s.project w = n) (ha : K.Adj v w) :
      F z ≠ F n := by
    obtain ⟨hwU, hwF⟩ := reg n hn w hw hw'
    rw [show F z = f ⟨p,hp⟩ by simp [F], hwF]
    by_cases hvU : v ∈ U
    · rw [← agree ⟨v,hvU⟩ hvz]
      exact valid _ _ ha
    · exact extend v hv hvU ⟨w, hwU⟩ ha
  by_cases hm : m = z
  · rw [hm] at ha hmv ⊢
    exact center n ha.ne.symm v w hv hw hmv hnw hh
  by_cases hn : n = z
  · rw [hn] at ha hnw ⊢
    exact (center m ha.ne w v hw hv hnw hmv hh.symm).symm
  obtain ⟨hvU, hFv⟩ := reg m hm v hv hmv
  obtain ⟨hwU, hFw⟩ := reg n hn w hw hnw
  rw [hFv, hFw]
  exact valid ⟨v,hvU⟩ ⟨w,hwU⟩ hh

private theorem sideA_standard [Fintype M] [Fintype V] (oa : Ore A)
    (bound : Classical.choose oreBoundsSpec) : Standard K s.sideA := by
  let X : s.sideA := ⟨s.a x, mem_range_self _⟩
  let Y : s.sideA := ⟨s.a y, mem_range_self _⟩
  refine ⟨?_, X, Y, fun he => s.xy.ne (s.a.injective (congrArg Subtype.val he)), ?_, ?_, ?_⟩
  · change rho K (range s.a) = 18
    rw [← image_univ, rho_image (del A x y) K s.a s.a.injective univ
      (fun m _ n _ => (s.aa m n).trans (del_adj A).symm), rho_del_univ A s.xy, ore_rho10 A bound oa]
    norm_num
  · ext v
    constructor
    · rintro ⟨⟨m, rfl⟩, w, hw, ha⟩
      obtain ⟨n, rfl⟩ := (s.cover w).resolve_left hw
      exact Or.imp (congrArg s.a) (congrArg s.a) (Or.imp And.left And.left ((s.ab _ _).mp ha).2)
    · rintro (h | h)
      · change v = s.a x at h
        subst v
        obtain ⟨n, hn, hzn⟩ := s.left_exists
        exact ⟨mem_range_self _, s.b ⟨n,hzn.ne.symm⟩, s.b_not_sideA _,
          (s.ab _ _).mpr ⟨hzn, Or.inl ⟨rfl, hn⟩⟩⟩
      · change v = s.a y at h
        subst v
        obtain ⟨n, hn, hzn⟩ := s.right_exists
        exact ⟨mem_range_self _, s.b ⟨n,hzn.ne.symm⟩, s.b_not_sideA _,
          (s.ab _ _).mpr ⟨hzn, Or.inr ⟨rfl, hn⟩⟩⟩
  · change (K.induce (s.sideA \ s.boundary)).Connected
    have he : s.a '' ({x,y} : Set M)ᶜ = s.sideA \ s.boundary := by
      ext v
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨mem_range_self _, fun h => hm (Or.imp (fun h => s.a.injective h) (fun h => s.a.injective h) h)⟩
      · rintro ⟨⟨m, rfl⟩, hm⟩
        exact ⟨m, fun h => hm (h.imp (congrArg s.a) (congrArg s.a)), rfl⟩
    rw [← he]
    refine (induceImageIso A K s.a _ s.a.injective.injOn ?_).connected_iff.mp
      (connected_after_small A oa bound {x,y} (Or.inr (Or.inr ⟨x,y,s.xy,rfl⟩)))
    intro m hm n hn
    refine (s.aa m n).trans (and_iff_left ?_)
    intro he
    exact hm ((Sym2.eq_iff.mp he).imp And.left And.left)
  · intro hc
    apply ore_nocolor A oa
    refine hc.of_hom ⟨fun m => ⟨s.a m, mem_range_self _⟩, ?_⟩
    intro m n hm
    by_cases he : s(m,n) = s(x,y)
    · exact Or.inr ⟨by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap, fun h => hm.ne (s.a.injective (congrArg Subtype.val h))⟩
    · exact Or.inl ((s.aa _ _).mpr ⟨hm, he⟩)

private abbrev expand (U : Set M) := (s.a '' Uᶜ)ᶜ

private theorem a_mem_expand {U : Set M} (m : M) : s.a m ∈ s.expand U ↔ m ∈ U := by
  simp [expand, image, s.a.injective.eq_iff]

private theorem b_mem_expand {U : Set M} (n : {n : N // n ≠ z}) : s.b n ∈ s.expand U :=
  fun ⟨m, _, h⟩ => s.a_ne_b m n h

private theorem rho_expand [Fintype M] [Fintype V] (oa : Ore A) (ok : Ore K)
    (bound : Classical.choose oreBoundsSpec) {U : Set M} (hx : x ∈ U) (hy : y ∈ U) :
    rho K (s.expand U) = rho A U := by
  refine rho_transfer_compl A K s.a U ?_ ?_ ?_
  · intro m hm n
    refine (s.aa _ _).trans (and_iff_left ?_)
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hm hx
    · exact hm hy
  · intro m hm v ha
    rcases s.cover v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact mem_range_self _
    · rcases ((s.ab _ _).mp ha).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hm hx).elim
      · exact (hm hy).elim
  · rw [ore_rho10 K bound ok, ore_rho10 A bound oa]

private theorem expand_border {U : Set M} (hx : x ∈ U) (hy : y ∈ U) :
    border K (s.expand U) = s.a '' border A U := by
  ext v
  constructor
  · rintro ⟨hv, w, hw, ha⟩
    obtain ⟨n, rfl⟩ := (s.cover w).resolve_right (by rintro ⟨n, rfl⟩; exact hw (s.b_mem_expand n))
    have hn : n ∉ U := fun hn => hw ((s.a_mem_expand n).mpr hn)
    rcases s.cover v with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, ⟨(s.a_mem_expand m).mp hv, n, hn, ((s.aa _ _).mp ha).1⟩, rfl⟩
    · rcases ((s.ab _ _).mp ha.symm).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hn hx).elim
      · exact (hn hy).elim
  · rintro ⟨m, ⟨hm, n, hn, ha⟩, rfl⟩
    refine ⟨(s.a_mem_expand m).mpr hm, s.a n, fun ht => hn ((s.a_mem_expand n).mp ht),
      (s.aa _ _).mpr ⟨ha, ?_⟩⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hn hy
    · exact hn hx

private theorem expand_standard [Fintype M] [Fintype N] [Fintype V]
    (oa : Ore A) (ob : Ore B) (ok : Ore K) (bound : Classical.choose oreBoundsSpec)
    {U : Set M} (hp : U ≠ univ) (hx : x ∈ U) (hy : y ∈ U) (hs : Standard A U) :
    Standard K (s.expand U) := by
  obtain ⟨hρ, p, q, hpq, hb, hc, hN⟩ := hs
  let X : s.expand U := ⟨s.a p, (s.a_mem_expand p).mpr p.property⟩
  let Y : s.expand U := ⟨s.a q, (s.a_mem_expand q).mpr q.property⟩
  let J : Set M := U \ ({(p : M), (q : M)} : Set M)
  let T : Set V := s.expand U \ ({s.a p, s.a q} : Set V)
  have atJ (m : M) : s.a m ∈ T ↔ m ∈ J := by
    change s.a m ∈ s.expand U ∧ ¬ (s.a m = s.a p ∨ s.a m = s.a q) ↔ _
    rw [s.a_mem_expand, s.a.injective.eq_iff, s.a.injective.eq_iff]
    rfl
  have btT (n : {n : N // n ≠ z}) : s.b n ∈ T :=
    ⟨s.b_mem_expand n, fun h => h.elim (fun he => s.a_ne_b p n he.symm) (fun he => s.a_ne_b q n he.symm)⟩
  have keep : x ∈ J ∨ y ∈ J := by
    by_contra hn
    push Not at hn
    have hpq' := ore_border_nonadj A oa bound hp hb hc
    exact (hn.1 ⟨hx, ·⟩) (by
      by_contra h
      exact (hn.2 ⟨hy, fun h' => by
        rcases h with h | h <;> rcases h' with h' | h'
        · exact s.xy.ne (h.trans h'.symm)
        · exact hpq' (h ▸ h' ▸ s.xy)
        · exact hpq' (h ▸ h' ▸ s.xy).symm
        · exact s.xy.ne (h.trans h'.symm)⟩))
  refine ⟨(s.rho_expand oa ok bound hx hy).trans hρ, X, Y,
    fun h => hpq (Subtype.ext (s.a.injective (congrArg Subtype.val h))), ?_, ?_, ?_⟩
  · rw [s.expand_border hx hy, hb]
    simp [X,Y, Set.image_insert_eq]
  · change (K.induce T).Connected
    let _ : Nonempty T := hc.nonempty.map (fun m : J => ⟨s.a m, (atJ _).mpr m.property⟩)
    refine ⟨(connected_nocut K T).mpr ?_⟩
    intro P hP
    have sameB (m n : {n : N // n ≠ z}) : s.b m ∈ P ↔ s.b n ∈ P := by
      let Q : Set N := {t | ∃ ht : t ≠ z, s.b ⟨t,ht⟩ ∈ P}
      have C := ore_robust B ob bound {z} (Or.inr (Or.inl ⟨z,rfl⟩)) Q
      have he := C (by
        intro m hmi n hni ha
        have h := hP _ (btT ⟨m,hmi⟩) _ (btT ⟨n,hni⟩) ((s.bb _ _).mpr ha)
        exact ⟨fun ⟨_, hq⟩ => ⟨hni, h.mp hq⟩, fun ⟨_, hq⟩ => ⟨hmi, h.mpr hq⟩⟩)
        m m.property n n.property
      exact ⟨fun h => (he.mp ⟨m.property, h⟩).choose_spec,
        fun h => (he.mpr ⟨n.property, h⟩).choose_spec⟩
    obtain ⟨m, hm, hzm⟩ := s.left_exists
    obtain ⟨n, hn, hzn⟩ := s.right_exists
    let bX : {n : N // n ≠ z} := ⟨m,hzm.ne.symm⟩
    let bY : {n : N // n ≠ z} := ⟨n,hzn.ne.symm⟩
    have cX (hx : x ∈ J) : s.a x ∈ P ↔ s.b bX ∈ P :=
      hP _ ((atJ x).mpr hx) _ (btT bX) ((s.ab _ _).mpr ⟨hzm, Or.inl ⟨rfl,hm⟩⟩)
    have cY (hy : y ∈ J) : s.a y ∈ P ↔ s.b bY ∈ P :=
      hP _ ((atJ y).mpr hy) _ (btT bY) ((s.ab _ _).mpr ⟨hzn, Or.inr ⟨rfl,hn⟩⟩)
    have sameA := (connected_nocut A J).mp hc.preconnected (s.a ⁻¹' P) (by
      intro m hmi n hni ha
      by_cases he : s(m,n) = s(x,y)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (cX hmi).trans ((sameB _ _).trans (cY hni).symm)
        · exact (cY hmi).trans ((sameB _ _).trans (cX hni).symm)
      · exact hP _ ((atJ _).mpr hmi) _ ((atJ _).mpr hni) ((s.aa _ _).mpr ⟨ha, he⟩))
    have hAll (v : V) (hv : v ∈ T) : v ∈ P ↔ s.b bX ∈ P := by
      rcases s.cover v with ⟨m, rfl⟩ | ⟨n, rfl⟩
      · rcases keep with hx | hy
        · exact (sameA m ((atJ _).mp hv) x hx).trans (cX hx)
        · exact (sameA m ((atJ _).mp hv) y hy).trans ((cY hy).trans (sameB _ _))
      · exact sameB _ _
    exact fun v hv w hw => (hAll v hv).trans (hAll w hw).symm
  · rintro ⟨f⟩
    let j (m : U) : s.expand U := ⟨s.a m, (s.a_mem_expand _).mpr m.property⟩
    let Ux : U := ⟨x, hx⟩
    let Uy : U := ⟨y, hy⟩
    have hXY : f (j Ux) ≠ f (j Uy) := by
      intro hh
      have hB : s.sideB ⊆ s.expand U := by
        intro v hv
        rcases hv with h | ⟨n, rfl⟩
        · rcases h with h | h
          · exact h.symm ▸ (s.a_mem_expand _).mpr hx
          · exact h.symm ▸ (s.a_mem_expand _).mpr hy
        · exact s.b_mem_expand n
      apply ore_nocolor B ob
      exact s.projected_color Subset.rfl (Or.inl (Or.inl rfl)) (s.project_a x)
        (fun v hv hn => (hn hv).elim) (fun t => f ⟨t,hB t.property⟩)
        (fun v w h => f.valid (Or.inl h))
        (fun v hv hn => (hn hv).elim)
        (by
          intro v he
          rcases s.proj_fiber v v.property he with h | h
          · exact congrArg f (Subtype.ext h)
          · have he : f ⟨v, hB v.property⟩ = f (j Uy) := congrArg f (Subtype.ext h)
            exact he.trans hh.symm)
    apply hN
    refine ⟨Coloring.mk (f ∘ j) (fun {m n} h => ?_)⟩
    rcases h with ha | ⟨he, hn⟩
    · by_cases hh : s((m : M),(n : M)) = s(x,y)
      · rcases Sym2.eq_iff.mp hh with ⟨hm, hn⟩ | ⟨hm, hn⟩
        · exact by rw [show m = Ux from Subtype.ext hm, show n = Uy from Subtype.ext hn]; exact hXY
        · exact by rw [show m = Uy from Subtype.ext hm, show n = Ux from Subtype.ext hn]; exact hXY.symm
      · exact f.valid (Or.inl ((s.aa _ _).mpr ⟨ha, hh⟩))
    · exact f.valid (Or.inr ⟨by change s(j m, j n) = s(j p, j q); rw [← Sym2.map_mk, ← Sym2.map_mk, he],
        fun hh => hn (Subtype.ext (s.a.injective (congrArg Subtype.val hh)))⟩)

end Split

namespace Split

variable {M N V : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph V}
  {x y : M} {z : N} (s : Split M N V A B K x y z)

private theorem right_full_standard [Fintype M] [Fintype N] [Fintype V] (oa : Ore A) (ob : Ore B)
    (bound : Classical.choose oreBoundsSpec) {U : Set V} (hU : U ⊆ s.sideB)
    (hn : ¬ (s.a x ∈ U ∧ s.a y ∈ U)) (full : s.project '' U = univ)
    (hρ : rho K U = 18) : Standard K U := by
  classical
  let E := Sym2.map s.project '' internal K U
  have hE : E ⊆ B.edgeSet := (s.image_edges_subset hU).trans inter_subset_left
  have cv := (s.right_proj_inj hU hn).ncard_image
  rw [full, ncard_univ, Nat.card_eq_fintype_card] at cv
  have ce := (s.inject_edges hU).ncard_image
  change E.ncard = (internal K U).ncard at ce
  rw [internal_card] at ce
  have hD := ncard_sdiff_add_ncard_of_subset hE
  have ht := ore_rho10 B bound ob
  rw [rho_univ] at ht
  unfold rho at hρ
  have one : (B.edgeSet \ E).ncard = 1 := by omega
  have right_all (n : {n : N // n ≠ z}) : s.b n ∈ U := by
    obtain ⟨v, hv, h⟩ := show (n : N) ∈ s.project '' U from full.symm ▸ mem_univ _
    exact s.proj_inj (h.trans (s.project_b n).symm) (h.symm ▸ n.property) ▸ hv
  have atZ : (s.a x ∈ U ∧ s.a y ∉ U) ∨ (s.a y ∈ U ∧ s.a x ∉ U) := by
    obtain ⟨v, hv, he⟩ := show z ∈ s.project '' U from full.symm ▸ mem_univ _
    rcases s.proj_fiber v (hU hv) he with h | h
    · exact Or.inl ⟨h ▸ hv, fun h' => hn ⟨h ▸ hv, h'⟩⟩
    · exact Or.inr ⟨h ▸ hv, fun h' => hn ⟨h', h ▸ hv⟩⟩
  obtain ⟨p, q, hpq, hp, hq, H⟩ : ∃ p q : M, (p = x ∧ q = y ∨ p = y ∧ q = x) ∧
      s.a p ∈ U ∧ s.a q ∉ U ∧ ∃ n : {n : N // n ≠ z}, K.Adj (s.a q) (s.b n) := by
    rcases atZ with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · obtain ⟨n, hn, hz⟩ := s.right_exists
      exact ⟨x,y,Or.inl ⟨rfl,rfl⟩, hx, hy, ⟨n,hz.ne.symm⟩, (s.ab _ _).mpr ⟨hz,Or.inr ⟨rfl,hn⟩⟩⟩
    · obtain ⟨n, hn, hz⟩ := s.left_exists
      exact ⟨y,x,Or.inr ⟨rfl,rfl⟩, hy, hx, ⟨n,hz.ne.symm⟩, (s.ab _ _).mpr ⟨hz,Or.inl ⟨rfl,hn⟩⟩⟩
  obtain ⟨c, hc⟩ := H
  have hP : s.a p ∈ s.boundary := hpq.elim (fun h => Or.inl (congrArg s.a h.1)) (fun h => Or.inr (congrArg s.a h.1))
  have hQ : s.a q ∈ s.boundary := hpq.elim (fun h => Or.inr (congrArg s.a h.2)) (fun h => Or.inl (congrArg s.a h.2))
  have pair : s.boundary = {s.a p, s.a q} := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · ext t; simp [or_comm]
  have outside (v : V) (hv : v ∈ s.sideB) (hv' : v ∉ U) : v = s.a q := by
    rcases hv with h | ⟨n,rfl⟩
    · rw [pair] at h
      exact h.resolve_left (fun he => hv' (he.symm ▸ hp))
    · exact (hv' (right_all n)).elim
  have missing (n : {n : N // n ≠ z}) (ha : K.Adj (s.a q) (s.b n)) :
      s(z,(n : N)) ∈ B.edgeSet \ E := by
    refine ⟨((s.ab _ _).mp ha).1, ?_⟩
    rintro ⟨r, hr, he⟩
    induction r using Sym2.ind with
    | h v w =>
      change K.Adj v w ∧ v ∈ U ∧ w ∈ U at hr
      rcases Sym2.eq_iff.mp he with ⟨hz', hn⟩ | ⟨hn, hz'⟩
      · have hw := s.proj_inj (hn.trans (s.project_b n).symm) (hn.symm ▸ n.property)
        subst w
        exact hq ((s.unique_attachment (s.proj_fiber v (hU hr.2.1) hz') hQ hr.1 ha (by rw [s.project_b]; exact n.property)) ▸ hr.2.1)
      · have hv := s.proj_inj (hn.trans (s.project_b n).symm) (hn.symm ▸ n.property)
        subst v
        exact hq ((s.unique_attachment (s.proj_fiber w (hU hr.2.2) hz') hQ hr.1.symm ha (by rw [s.project_b]; exact n.property)) ▸ hr.2.2)
  have unique (n : {n : N // n ≠ z}) (ha : K.Adj (s.a q) (s.b n)) : n = c := by
    obtain ⟨r, hr⟩ := ncard_eq_one.mp one
    have he := missing n ha
    have hc' := missing c hc
    rw [hr] at he hc'
    have hh : s(z,(n : N)) = s(z,(c : N)) := he.trans hc'.symm
    rcases Sym2.eq_iff.mp hh with ⟨_, hn⟩ | ⟨h, _⟩
    · exact Subtype.ext hn
    · exact (c.property h.symm).elim
  have nei (n : {n : N // n ≠ z}) (t : V) (h : K.Adj (s.b n) t) : t ∈ s.sideB := by
    rcases s.cover t with ⟨m,rfl⟩ | ⟨r,rfl⟩
    · exact (s.a_mem_sideB m).mpr (Or.imp And.left And.left ((s.ab _ _).mp h.symm).2)
    · exact Or.inr (mem_range_self _)
  let P : U := ⟨s.a p, hp⟩
  let C : U := ⟨s.b c, right_all c⟩
  refine ⟨hρ, P, C, fun h => s.a_ne_b p c (congrArg Subtype.val h), ?_, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨hv, w, hw, ha⟩
      rcases s.cover v with ⟨m,rfl⟩ | ⟨n,rfl⟩
      · have h : s.a m ∈ ({s.a p, s.a q} : Set V) := pair ▸ s.proj_fiber _ (hU hv) (s.project_a m)
        exact Or.inl (h.resolve_right (fun he => hq (he ▸ hv)))
      · have he := outside w (nei n w ha) hw
        rw [he] at ha
        exact Or.inr (congrArg s.b (unique n ha.symm))
    · rintro (he | he)
      · change v = s.a p at he
        rw [he]
        obtain ⟨t, ht, ha⟩ := s.outer_left oa bound p (hpq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        exact ⟨hp,t,fun ht' => ht (hU ht'),ha⟩
      · change v = s.b c at he
        exact he.symm ▸ ⟨right_all c, s.a q, hq, hc.symm⟩
  · let T := U \ ({s.a p, s.b c} : Set V)
    have he : s.project '' T = ({z,(c : N)} : Set N)ᶜ := by
      ext t
      constructor
      · rintro ⟨v, ⟨hv, hn⟩, rfl⟩ (h | h)
        · have h' : v ∈ ({s.a p,s.a q} : Set V) := pair ▸ s.proj_fiber v (hU hv) h
          exact hn (Or.inl (h'.resolve_right (fun h => hq (h ▸ hv))))
        · exact hn (Or.inr (s.proj_inj (h.trans (s.project_b c).symm) (h.symm ▸ c.property)))
      · intro ht
        let t' : {n : N // n ≠ z} := ⟨t, fun h => ht (Or.inl h)⟩
        exact ⟨s.b t', ⟨right_all t', fun h => h.elim (fun h => s.a_ne_b p t' h.symm)
          (fun h => ht (Or.inr (congrArg Subtype.val (s.b.injective h))))⟩, s.project_b t'⟩
    have hAdj (v : V) (hv : v ∈ T) (w : V) (hw : w ∈ T) :
        B.Adj (s.project v) (s.project w) ↔ K.Adj v w := by
      have inR (v : V) (hv : v ∈ T) : ∃ n, s.b n = v := by
        apply (s.cover v).resolve_left
        rintro ⟨m,rfl⟩
        have h := mem_image_of_mem s.project hv
        rw [he,s.project_a] at h
        exact h (Or.inl rfl)
      obtain ⟨m,rfl⟩ := inR v hv
      obtain ⟨n,rfl⟩ := inR w hw
      rw [s.project_b, s.project_b]
      exact (s.bb _ _).symm
    have i := induceImageIso K B s.project T ((s.right_proj_inj hU hn).mono sdiff_subset) hAdj
    apply i.connected_iff.mpr
    rw [he]
    exact connected_after_small B ob bound {z,(c : N)}
      (Or.inr (Or.inr ⟨z,c,((s.ab _ _).mp hc).1,rfl⟩))
  · rintro ⟨f⟩
    apply ore_nocolor B ob
    refine s.projected_color hU hp (s.project_a p)
      (fun v hv hn => (outside v hv hn).symm ▸ s.project_a q)
      f (fun v w h => f.valid (Or.inl h)) ?_ ?_
    · intro v hv hv' w ha
      have he := outside v hv hv'
      rw [he] at ha
      rcases s.cover w with ⟨m,hm⟩ | ⟨n,hm⟩
      · have h : (w : V) ∈ ({s.a p, s.a q} : Set V) := pair ▸
          s.proj_fiber w (hU w.property) (hm ▸ s.project_a m)
        rcases h with h | h
        · exact (s.not_xy (by
            rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact (h ▸ ha).symm
            · exact h ▸ ha)).elim
        · exact (hq (h ▸ w.property)).elim
      · have he := unique n (hm.symm ▸ ha)
        have hw : w = C := Subtype.ext (hm.symm.trans (congrArg s.b he))
        rw [hw]
        exact f.valid (Or.inr ⟨rfl, fun h => s.a_ne_b p c (congrArg Subtype.val h)⟩)
    · intro v hv
      have h : (v : V) ∈ ({s.a p,s.a q} : Set V) := pair ▸ s.proj_fiber v (hU v.property) hv
      exact congrArg f (Subtype.ext (h.resolve_right (fun he => hq (he ▸ v.property))))

end Split

private theorem rho_del_induce {V : Type} [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (U : Set V) (hx : x ∈ U) (hy : y ∈ U) :
    rho (del G x y) U = rho G U + 8 := by
  have he : internal (del G x y) U = internal G U \ {s(x,y)} := by
    unfold internal
    rw [del_edges]
    ext p
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hc := ncard_sdiff_singleton_add_one (show s(x,y) ∈ internal G U from ⟨hxy,hx,hy⟩)
  rw [← he, internal_card, internal_card] at hc
  unfold rho
  omega

private theorem clique_5_no_tight {V : Type} [Fintype V] (G : SimpleGraph V)
    (i : G ≃g (⊤ : SimpleGraph (Fin 5))) (U : Set V) (hp : U ≠ univ) (hc : 2 ≤ U.ncard) :
    18 < rho G U := by
  classical
  have hcard := Fintype.card_congr i.toEquiv
  rw [Fintype.card_fin] at hcard
  have hlt := ncard_lt_ncard (ssubset_univ_iff.mpr hp)
  rw [ncard_univ, Nat.card_eq_fintype_card, hcard] at hlt
  let _ : Fintype U := Fintype.ofFinite _
  let _ : DecidableRel (G.induce U).Adj := Classical.decRel _
  have hu : Fintype.card U = U.ncard := by rw [ncard_eq_toFinset_card', Set.toFinset_card]
  have he := card_edgeFinset_le_card_choose_two (G := G.induce U)
  change (G.induce U).edgeSet.toFinset.card ≤ _ at he
  rw [← ncard_eq_toFinset_card', hu] at he
  unfold rho
  have sizes : U.ncard = 2 ∨ U.ncard = 3 ∨ U.ncard = 4 := by omega
  rcases sizes with h | h | h
  · have : (G.induce U).edgeSet.ncard ≤ 1 := he.trans_eq (by rw [h]; decide)
    omega
  · have : (G.induce U).edgeSet.ncard ≤ 3 := he.trans_eq (by rw [h]; decide)
    omega
  · have : (G.induce U).edgeSet.ncard ≤ 6 := he.trans_eq (by rw [h]; decide)
    omega

private def TightProperty {V : Type} (G : SimpleGraph V) :=
  ∀ [Fintype V], ∀ U : Set V, U ≠ univ → 2 ≤ U.ncard → rho G U ≤ 18 →
    ∃ S ⊆ U, Standard G S

set_option maxHeartbeats 1500000 in
private theorem ore_tight (bound : Classical.choose oreBoundsSpec) {V : Type}
    (G : SimpleGraph V) (ho : Ore G) : TightProperty G := by
  classical
  refine ore_induct G ho (fun _ K => TightProperty K) ?_ ?_
  · intro W K i _ U hp hc hρ
    exact (not_lt_of_ge hρ (clique_5_no_tight K i U hp hc)).elim
  · intro M N W A B K x y z S e oa ob ok indA indB hxy hx hy haa hbb hab _ U hUp hUc hUρ
    let s : Split M N W A B K x y z := ⟨S,e,hxy,hx,hy,haa,hbb,hab⟩
    let _ : Fintype M := Fintype.ofInjective s.a s.a.injective
    let _ : Fintype {n : N // n ≠ z} := Fintype.ofInjective s.b s.b.injective
    let _ : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    let C : Set (Set W) := {R | R ⊆ U ∧ 2 ≤ R.ncard ∧ rho K R ≤ 18}
    obtain ⟨R, ⟨hRU, hRc, hRρ⟩, hMin⟩ := C.toFinite.exists_minimal ⟨U, Subset.rfl, hUc, hUρ⟩
    have hRp : R ≠ univ := fun he => hUp (univ_subset_iff.mp (he ▸ hRU))
    have hRn : R.Nonempty := (ncard_pos (Set.toFinite _)).mp (by omega)
    have hRρ' := le_antisymm hRρ (ore_rho18 K bound ok R hRn hRp)
    have lower (T : Set W) (hT : T ⊆ R) (hn : T.Nonempty) : 18 ≤ rho K T :=
      ore_rho18 K bound ok T hn (fun he => hRp (univ_subset_iff.mp (he ▸ hT)))
    let L := s.a ⁻¹' R
    let RA := R ∩ s.sideA
    let RB := R ∩ s.sideB
    have RAeq : RA = s.a '' L := by
      ext t
      exact ⟨by rintro ⟨ht, m, rfl⟩; exact ⟨m,ht,rfl⟩,
        by rintro ⟨m,hm,rfl⟩; exact ⟨hm,mem_range_self _⟩⟩
    have RAρ (hn : ¬ (x ∈ L ∧ y ∈ L)) : rho K RA = rho A L := by
      rw [RAeq]
      apply rho_image A K s.a s.a.injective L
      intro m hm n hn'
      refine (s.aa _ _).trans (and_iff_left ?_)
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hn ⟨hm,hn'⟩
      · exact hn ⟨hn',hm⟩
    have RAρ' (hx : x ∈ L) (hy : y ∈ L) : rho K RA = rho A L + 8 := by
      rw [RAeq, rho_image (del A x y) K s.a s.a.injective L (fun m _ n _ => (s.aa m n).trans (del_adj A).symm),
        rho_del_induce A hxy L hx hy]
    have finishA (hL : L = univ) : ∃ T ⊆ U, Standard K T := by
      refine ⟨s.sideA, ?_, s.sideA_standard oa bound⟩
      rintro _ ⟨m,rfl⟩
      exact hRU (show m ∈ L from hL.symm ▸ mem_univ _)
    have smallLeft (h : ¬ (x ∈ L ∧ y ∈ L)) (hc : 2 ≤ L.ncard) (hρ : rho A L ≤ 18) :
        ∃ T ⊆ U, Standard K T := by
      have hp : L ≠ univ := fun he => h ⟨he.symm ▸ mem_univ _, he.symm ▸ mem_univ _⟩
      obtain ⟨T, hT, hs⟩ := indA L hp hc hρ
      refine ⟨s.a '' T, ?_, s.lift_left (fun hh => h ⟨hT hh.1,hT hh.2⟩) hs⟩
      rintro _ ⟨m,hm,rfl⟩
      exact hRU (hT hm)
    have sizeA : RA.ncard = L.ncard := by rw [RAeq, ncard_image_of_injective _ s.a.injective]
    have decomp : RA ∪ RB = R := by
      change (R ∩ s.sideA) ∪ (R ∩ s.sideB) = R
      rw [← inter_union_distrib_left, s.cover_sets, inter_univ]
    have overlap : RA ∩ RB = R ∩ s.boundary := by
      change (R ∩ s.sideA) ∩ (R ∩ s.sideB) = R ∩ s.boundary
      rw [← s.inter_sets]
      ext v
      simp only [mem_inter_iff]
      tauto
    have separator : rho K R + rho K (RA ∩ RB) = rho K RA + rho K RB := by
      rw [← decomp]
      apply rho_sep
      intro a ha b hb
      exact s.cross ⟨ha.1.2, fun h => ha.2 ⟨ha.1.1,h⟩⟩ ⟨hb.1.2,fun h => hb.2 ⟨hb.1.1,h⟩⟩
    have boundary_empty (T : Set W) (hT : T ⊆ s.boundary) : (K.induce T).edgeSet = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p
      induction p using Sym2.ind with
      | h v w =>
        intro ha
        have h : K.Adj v w := ha
        rcases hT v.property with hv | hv <;> rcases hT w.property with hw | hw <;> rw [hv,hw] at h
        · exact K.irrefl h
        · exact s.not_xy h
        · exact s.not_xy h.symm
        · exact K.irrefl h
    by_cases ha : R ⊆ s.sideA
    · have hR : RA = R := inter_eq_left.mpr ha
      by_cases hb : x ∈ L ∧ y ∈ L
      · have ht : rho A L = 10 := by have h := RAρ' hb.1 hb.2; rw [hR,hRρ'] at h; omega
        apply finishA
        by_contra hp
        have hh := ore_rho18 A bound oa L ⟨x,hb.1⟩ hp
        omega
      · exact smallLeft hb (by rwa [← sizeA,hR]) (by rwa [← RAρ hb,hR])
    by_cases hb : R ⊆ s.sideB
    · by_cases hc : s.a x ∈ R ∧ s.a y ∈ R
      · have hh := s.rho_sideB_both hb (by intro t h; exact h.elim (fun he => he.symm ▸ hc.1) (fun he => he.symm ▸ hc.2))
        have hrho : rho B (s.project '' R) = 0 := by omega
        by_cases he : s.project '' R = univ
        · rw [he, ore_rho10 B bound ob] at hrho
          omega
        · have hh := ore_rho18 B bound ob _ (hRn.image _) he
          omega
      · by_cases he : s.project '' R = univ
        · exact ⟨R,hRU,s.right_full_standard oa ob bound hb hc he hRρ'⟩
        · have hbρ := ore_rho18 B bound ob _ (hRn.image _) he
          have cv := (s.right_proj_inj hb hc).ncard_image
          have ce := (s.inject_edges hb).ncard_image
          have le := s.image_edges_subset hb
          have hc' := ncard_le_ncard le
          have eq : (Sym2.map s.project '' internal K R).ncard = (internal B (s.project '' R)).ncard := by
            rw [internal_card] at ce hc'
            rw [internal_card]
            unfold rho at hbρ hRρ'
            omega
          have hExact := eq_of_subset_of_ncard_le le eq.ge
          obtain ⟨T,hT,hs⟩ := indB _ he (by rwa [cv]) (by
            have hE := ce.symm.trans eq
            rw [internal_card,internal_card] at hE
            unfold rho at hRρ' ⊢
            omega)
          obtain ⟨T',hT',hs'⟩ := s.lift_right oa bound hb hc hExact hT hs
          exact ⟨T',hT'.trans hRU,hs'⟩
    have hRa : RA ⊂ R := ssubset_of_subset_of_ne inter_subset_left (fun he =>
      ha (fun v hv => (show v ∈ RA from he.symm ▸ hv).2))
    have hRb : RB ⊂ R := ssubset_of_subset_of_ne inter_subset_left (fun he =>
      hb (fun v hv => (show v ∈ RB from he.symm ▸ hv).2))
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hb
    obtain ⟨q,hq,hq'⟩ := not_subset.mp ha
    have pA : p ∈ RA := ⟨hp,(s.cover p).resolve_right (fun h => hp' (Or.inr h))⟩
    have qB : q ∈ RB := ⟨hq,Or.inr ((s.cover q).resolve_left hq')⟩
    have loA := lower RA inter_subset_left ⟨p,pA⟩
    have loB := lower RB inter_subset_left ⟨q,qB⟩
    have both : s.a x ∈ R ∧ s.a y ∈ R := by
      by_contra hn
      have hI : RA ∩ RB ⊆ s.boundary := overlap ▸ inter_subset_right
      have hIc : (RA ∩ RB).ncard ≤ 1 := by
        rw [overlap]
        by_cases hx : s.a x ∈ R
        · exact (ncard_le_ncard (show R ∩ s.boundary ⊆ {s.a x} from fun v ⟨hv,h⟩ =>
            h.resolve_right (fun he => hn ⟨hx,he ▸ hv⟩))).trans (by simp)
        · exact (ncard_le_ncard (show R ∩ s.boundary ⊆ {s.a y} from fun v ⟨hv,h⟩ =>
            h.resolve_left (fun he => hx (he ▸ hv)))).trans (by simp)
      have hIρ : rho K (RA ∩ RB) ≤ 18 := by unfold rho; omega
      have hRAρ : rho K RA ≤ 18 := by omega
      have hIpositive : (RA ∩ RB).Nonempty := by
        apply (ncard_pos (Set.toFinite _)).mp
        have hIlo : 18 ≤ rho K (RA ∩ RB) := by omega
        unfold rho at hIlo
        omega
      obtain ⟨r,hr⟩ := hIpositive
      have hc : 2 ≤ RA.ncard := by
        have hpr : p ≠ r := fun he => hp' (he.symm ▸ hr.2.2)
        have hh := ncard_le_ncard (show ({p,r} : Set W) ⊆ RA from fun v h =>
          h.elim (fun he => he.symm ▸ pA) (fun he => he.symm ▸ hr.1))
        simpa [hpr] using hh
      exact hRa.ne (le_antisymm hRa.le (hMin ⟨hRa.le.trans hRU,hc,hRAρ⟩ hRa.le))
    by_cases hfullA : L = univ
    · exact finishA hfullA
    have RBρ := s.rho_sideB_both (show RB ⊆ s.sideB from inter_subset_right)
      (by intro v hv; exact ⟨hv.elim (fun he => he.symm ▸ both.1) (fun he => he.symm ▸ both.2),Or.inl hv⟩)
    have hI : RA ∩ RB = s.boundary := by
      rw [overlap]
      exact inter_eq_right.mpr (fun v h => h.elim (fun he => he.symm ▸ both.1) (fun he => he.symm ▸ both.2))
    have hIρ : rho K (RA ∩ RB) = 36 := by
      have hcard : (RA ∩ RB).ncard = 2 := by rw [hI]; simp [Split.boundary, s.a.injective.ne hxy.ne]
      unfold rho
      rw [boundary_empty _ (hI ▸ Subset.rfl), hcard]
      norm_num
    have hLa := RAρ' both.1 both.2
    have hProj : s.project '' RB = univ := by
      by_contra he
      have h1 := ore_rho18 A bound oa L ⟨x,both.1⟩ hfullA
      have h2 := ore_rho18 B bound ob _ (Nonempty.image _ ⟨q,qB⟩) he
      omega
    have RB_n (n : {n : N // n ≠ z}) : s.b n ∈ R := by
      obtain ⟨v,hv,he⟩ := show (n : N) ∈ s.project '' RB from hProj.symm ▸ mem_univ _
      exact (s.proj_inj (he.trans (s.project_b n).symm) (he.symm ▸ n.property)) ▸ hv.1
    have Rexp : R = s.expand L := by
      ext v
      rcases s.cover v with ⟨m,rfl⟩ | ⟨n,rfl⟩
      · exact (s.a_mem_expand (U := L) m).symm
      · exact iff_of_true (RB_n n) (s.b_mem_expand n)
    have hLc : 2 ≤ L.ncard := by
      have hc := ncard_le_ncard (show ({x,y} : Set M) ⊆ L from fun v h => h.elim
        (fun he => he.symm ▸ both.1) (fun he => he.symm ▸ both.2))
      simpa [hxy.ne] using hc
    have he : rho A L = 18 := by
      rw [Rexp, s.rho_expand oa ok bound both.1 both.2] at hRρ'
      exact hRρ'
    obtain ⟨T,hT,hs⟩ := indA L hfullA hLc he.le
    by_cases hxT : x ∈ T ∧ y ∈ T
    · have hTp : T ≠ univ := fun he => hfullA (univ_subset_iff.mp (he ▸ hT))
      refine ⟨s.expand T, ?_, s.expand_standard oa ob ok bound hTp hxT.1 hxT.2 hs⟩
      have he : s.expand T ⊆ s.expand L := compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr hT))
      rw [← Rexp] at he
      exact he.trans hRU
    · refine ⟨s.a '' T, ?_, s.lift_left hxT hs⟩
      rintro _ ⟨m,hm,rfl⟩
      exact hRU (hT hm)

end BK5

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1.H2
  rw [Classical.choose_spec tightSubsetsSpec]
  intro bound _ V _ G ho U hp hc hρ
  rw [Classical.choose_spec rhoSpec] at hρ
  refine ⟨BK5.ore_tight_connected G bound ho U hc hρ, ?_⟩
  obtain ⟨T,hT,hs⟩ := BK5.ore_tight bound G ho U hp hc hρ
  refine ⟨T,hT,?_⟩
  rw [Classical.choose_spec standardSpec]
  simp only [Classical.choose_spec rhoSpec, Classical.choose_spec borderSpec, Classical.choose_spec addSpec]
  exact hs
