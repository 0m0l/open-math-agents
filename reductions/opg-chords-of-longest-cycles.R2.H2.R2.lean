import OMAReductions.R_opg_chords_of_longest_cycles_R2
import Mathlib

-- Reduction opg-chords-of-longest-cycles.R2.H2.R2 of step opg-chords-of-longest-cycles.R2.H2
-- Credit: @NotAnonymous33


/-!
# Chords via disjoint triples of attachments

Use the components of the graph induced by the complement of the cycle.
Every component has at least three neighbours on the cycle. Unless a chord
is already visible, their sets of neighbours cover the cycle.

A Hall matching to three slots per selected component permits thinning to
a subgraph whose cycle vertices are leaves, with at least three cycle
vertices in every component meeting the cycle. Otherwise choose a minimal
cover, then a minimal Hall obstruction inside it. The deficit is one or
two, and it controls both the private attachments and the overlaps.

The leaf case is designed for the independent transversal and rotation
arguments in the LTS cubic proof. Only the degrees at the cycle in the
selected attachment graph are needed to keep the lifted paths off the rim.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R2_H2_R2
open OMA.S_opg_chords_of_longest_cycles

-- Cycle incidence and minimum degree from @LAPRAI and @dogaozden.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L22-L24 (via LTS Wiki)
private lemma walk_start_mem {V : Type} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    a ∈ w.support := by
  cases w <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L26-L30 (via LTS Wiki)
private lemma walk_end_mem {V : Type} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    b ∈ w.support := by
  induction w with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L32-L44 (via LTS Wiki)
private lemma not_mem_edges_of_not_mem_support {V : Type} {G : SimpleGraph V}
    {a b x : V} (w : G.Walk a b) (hx : x ∉ w.support) (y : V) :
    s(x, y) ∉ w.edges := by
  induction w with
  | nil => simp
  | @cons a₁ v b₁ _ p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ih hx.2⟩
      rw [Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hx.1 rfl
      · exact hx.2 (walk_start_mem p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L46-L60 (via LTS Wiki)
private lemma start_incident_le_one {V : Type} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.support.Nodup) :
    ∃ z : V, ∀ y : V, s(a, y) ∈ w.edges → y = z := by
  cases w with
  | nil => exact ⟨a, fun y hy => by simp at hy⟩
  | @cons _ v _ hav p =>
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      refine ⟨v, fun y hy => ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
      rcases hy with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hav_eq, rfl⟩
        · rfl
        · exact False.elim (hav.ne hav_eq)
      · exact False.elim (not_mem_edges_of_not_mem_support p hw.1 y hmem)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L62-L90 (via LTS Wiki)
private lemma end_incident_le_one {V : Type} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.support.Nodup) :
    ∃ z : V, ∀ y : V, s(b, y) ∈ w.edges → y = z := by
  induction w with
  | nil => exact ⟨a, fun y hy => by simp at hy⟩
  | @cons a₁ v b₁ _ p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      have hba : b₁ ≠ a₁ := fun h => hw.1 (h ▸ walk_end_mem p)
      cases p with
      | nil =>
          refine ⟨a₁, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_singleton, Sym2.eq_iff] at hy
          rcases hy with ⟨hb, _⟩ | ⟨_, rfl⟩
          · exact False.elim (hba hb)
          · rfl
      | @cons _ w₂ _ _ q =>
          have hbv : b₁ ≠ v := by
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
            exact fun h => hw.2.1 (h ▸ walk_end_mem q)
          obtain ⟨z, hz⟩ := ih hw.2
          refine ⟨z, fun y hy => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hb₁, _⟩ | ⟨hb₂, _⟩
            · exact False.elim (hba hb₁)
            · exact False.elim (hbv hb₂)
          · exact hz y hmem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L92-L123 (via LTS Wiki)
private lemma nodup_walk_incident_le_two {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (hw : w.support.Nodup) (x : V) :
    ∃ z₁ z₂ : V, ∀ y : V, s(x, y) ∈ w.edges → y = z₁ ∨ y = z₂ := by
  induction w with
  | nil => exact ⟨x, x, fun y hy => by simp at hy⟩
  | @cons a₁ v b₁ hav p ih =>
      have hnodup_all : (SimpleGraph.Walk.cons hav p).support.Nodup := hw
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      by_cases hxa : x = a₁
      · subst hxa
        obtain ⟨z, hz⟩ := start_incident_le_one (SimpleGraph.Walk.cons hav p) hnodup_all
        exact ⟨z, z, fun y hy => Or.inl (hz y hy)⟩
      · by_cases hxv : x = v
        · subst hxv
          obtain ⟨z, hz⟩ := start_incident_le_one p hw.2
          refine ⟨a₁, z, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxa', _⟩ | ⟨_, rfl⟩
            · exact False.elim (hxa hxa')
            · exact Or.inl rfl
          · exact Or.inr (hz y hmem)
        · obtain ⟨z₁, z₂, hz⟩ := ih hw.2
          refine ⟨z₁, z₂, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxa', _⟩ | ⟨hxv', _⟩
            · exact False.elim (hxa hxa')
            · exact False.elim (hxv hxv')
          · exact hz y hmem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L125-L165 (via LTS Wiki)
private lemma cycle_incident_le_two {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (x : V) :
    ∃ z₁ z₂ : V, ∀ y : V, s(x, y) ∈ c.edges → y = z₁ ∨ y = z₂ := by
  have hne_nil : c ≠ .nil := hc.ne_nil
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  cases c with
  | nil => exact False.elim (hne_nil rfl)
  | @cons _ v _ huv p =>
      have hp_nodup : p.support.Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using htail_nodup
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨z, hz⟩ := end_incident_le_one p hp_nodup
        refine ⟨v, z, fun y hy => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
        rcases hy with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨huv_eq, _⟩
          · exact Or.inl rfl
          · exact False.elim (huv.ne huv_eq)
        · exact Or.inr (hz y hmem)
      · by_cases hxv : x = v
        · subst hxv
          obtain ⟨z, hz⟩ := start_incident_le_one p hp_nodup
          refine ⟨u, z, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxu', _⟩ | ⟨_, rfl⟩
            · exact False.elim (hxu hxu')
            · exact Or.inl rfl
          · exact Or.inr (hz y hmem)
        · obtain ⟨z₁, z₂, hz⟩ := nodup_walk_incident_le_two p hp_nodup x
          refine ⟨z₁, z₂, fun y hy => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hxu', _⟩ | ⟨hxv', _⟩
            · exact False.elim (hxu hxu')
            · exact False.elim (hxv hxv')
          · exact hz y hmem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L167-L197 (via LTS Wiki)
private lemma three_le_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hk : IsKConnected G 3) (x : V) :
    3 ≤ (Finset.univ.filter (fun y : V => G.Adj x y)).card := by
  let S : Finset V := Finset.univ.filter (fun y : V => G.Adj x y)
  change 3 ≤ S.card
  by_contra hlt
  have hlt3 : S.card < 3 := Nat.lt_of_not_ge hlt
  have hxS : x ∉ S := fun hx => G.loopless.irrefl x (Finset.mem_filter.mp hx).2
  have hins_le : (insert x S).card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hxS]
    omega
  have hlt_univ : (insert x S).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt hins_le hk.1
  have hex_z : ∃ z : V, z ∉ insert x S := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ insert x S := fun z _ => hall z
    exact (not_le_of_gt hlt_univ) (Finset.card_le_card hsub)
  obtain ⟨z, hz_not⟩ := hex_z
  have hzx : z ≠ x := fun h => hz_not (h ▸ Finset.mem_insert_self x S)
  have hzS : z ∉ S := fun h => hz_not (Finset.mem_insert_of_mem h)
  have hconn := hk.2 S hlt3
  have hx_compl : x ∈ ((S : Set V))ᶜ := fun hx_mem => hxS (Finset.mem_coe.mp hx_mem)
  have hz_compl : z ∈ ((S : Set V))ᶜ := fun hz_mem => hzS (Finset.mem_coe.mp hz_mem)
  obtain ⟨w_ind⟩ := hconn.preconnected ⟨x, hx_compl⟩ ⟨z, hz_compl⟩
  cases w_ind with
  | nil => exact hzx rfl
  | @cons _ b _ hab _ =>
      have hxb : G.Adj x b.1 := hab
      exact b.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hxb⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.lean#L199-L220 (via LTS Wiki)
private lemma internal_vertex_hasChord {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hk : IsKConnected G 3) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    {x : V} (hx_mem : x ∈ c.support) (hx_int : ∀ y : V, G.Adj x y → y ∈ c.support) :
    HasChord c := by
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  let Nx : Finset V := Finset.univ.filter (fun y : V => G.Adj x y)
  have h3 : 3 ≤ Nx.card := three_le_neighbors G hk x
  obtain ⟨z₁, z₂, hz12⟩ := cycle_incident_le_two c hc x
  have hex_y : ∃ y ∈ Nx, y ∉ ({z₁, z₂} : Finset V) := by
    by_contra hall
    push Not at hall
    have hsub : Nx ⊆ ({z₁, z₂} : Finset V) := hall
    have hle := Finset.card_le_card hsub
    have hle2 : ({z₁, z₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨y, hyNx, hy_not⟩ := hex_y
  have hxy : G.Adj x y := (Finset.mem_filter.mp hyNx).2
  refine ⟨x, y, hxy, hx_mem, hx_int y hxy, ?_⟩
  intro hedge
  rcases hz12 y hedge with rfl | rfl
  · exact hy_not (Finset.mem_insert_self _ _)
  · exact hy_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

open SimpleGraph Finset
open scoped Classical
section Cover
variable {V ι : Type} [DecidableEq V] [DecidableEq ι]

/-- Apply Hall to three labelled slots for each selected set. -/
theorem triple_matching (T : ι → Finset V) (I : Finset ι)
    (hh : ∀ J ⊆ I, 3 * J.card ≤ (J.biUnion T).card) :
    ∃ g : I × Fin 3 → V, Function.Injective g ∧ ∀ p, g p ∈ T p.1.val := by
  let slots (p : I × Fin 3) := T p.1.val
  refine (all_card_le_biUnion_card_iff_existsInjective' slots).mp ?_
  intro S
  let J := S.image fun p => p.1.val
  have hji : J ⊆ I := by
    intro i hi
    obtain ⟨p, _, rfl⟩ := mem_image.mp hi
    exact p.1.property
  let proj (p : I × Fin 3) : ι × Fin 3 := (p.1.val,p.2)
  have hp : Function.Injective proj := by
    intro p q he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : ι × Fin 3 => z.2) he)
  have hin : S.image proj ⊆ J ×ˢ (univ : Finset (Fin 3)) := by
    intro z hz
    obtain ⟨p, h, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨p,h,rfl⟩, mem_univ _⟩
  have hsize := card_le_card hin
  rw [card_image_of_injective _ hp, card_product, card_univ, Fintype.card_fin,
    Nat.mul_comm] at hsize
  refine hsize.trans ((hh J hji).trans (card_le_card ?_))
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
  obtain ⟨p, h, rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨p,h,hx⟩

/-- Extend the reserved triples by assigning every remaining element to
an arbitrary covering set. All used classes have size at least three. -/
theorem partition_of_hall (R : Finset V) (T : ι → Finset V) (I : Finset ι)
    (hsub : ∀ i, T i ⊆ R) (hc : R ⊆ I.biUnion T)
    (hh : ∀ J ⊆ I, 3 * J.card ≤ (J.biUnion T).card) :
    ∃ f : R → ι, ∀ x, x.val ∈ T (f x) ∧
      3 ≤ (univ.filter fun y : R => f y = f x).card := by
  obtain ⟨g, hg, ht⟩ := triple_matching T I hh
  have hchoose (x : R) : ∃ i : I, x.val ∈ T i.val := by
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (hc x.property)
    exact ⟨⟨i,hi⟩,hx⟩
  let f (x : R) : I :=
    if h : ∃ p, g p = x.val then h.choose.1 else (hchoose x).choose
  have hmem (x : R) : x.val ∈ T (f x).val := by
    dsimp only [f]
    split_ifs with h
    · exact (congrArg (fun v => v ∈ T h.choose.1.val) h.choose_spec).mp (ht h.choose)
    · exact (hchoose x).choose_spec
  let pick (p : I × Fin 3) : R := ⟨g p, hsub _ (ht p)⟩
  have hinv (p : I × Fin 3) : f (pick p) = p.1 := by
    have hex : ∃ q, g q = (pick p).val := ⟨p,rfl⟩
    exact (dif_pos hex).trans (congrArg Prod.fst (hg (show g hex.choose = g p from hex.choose_spec)))
  refine ⟨fun x => (f x).val, fun x => ⟨hmem x, ?_⟩⟩
  let h (j : Fin 3) := pick (f x, j)
  have hi : Function.Injective h := by
    intro i j he
    exact congrArg Prod.snd (hg (show g (f x, i) = g (f x, j) from congrArg Subtype.val he))
  have hsub' : univ.image h ⊆ univ.filter (fun y : R => (f y).val = (f x).val) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (hinv (f x,j))⟩
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using card_le_card hsub'



theorem private_cover [Finite ι] (R : Finset V) (T : ι → Finset V)
    (hc : ∀ x ∈ R, ∃ i, x ∈ T i) :
    ∃ I : Finset ι, R ⊆ I.biUnion T ∧
      ∀ i ∈ I, ∃ x ∈ T i, x ∉ (I.erase i).biUnion T := by
  let _ := Fintype.ofFinite ι
  let good := (univ : Finset ι).powerset.filter fun I => R ⊆ I.biUnion T
  have hex : good.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩⟩
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  obtain ⟨I, hi, hmin⟩ := exists_min_image good card hex
  have hcov := (mem_filter.mp hi).2
  refine ⟨I, hcov, ?_⟩
  intro i hii
  by_contra! hn
  have hsm : I.erase i ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp (hcov hx)
    by_cases he : j = i
    · exact hn x (he ▸ hxj)
    · exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨he,hj⟩,hxj⟩
  exact (card_lt_card (erase_ssubset hii)).not_ge (hmin _ hsm)

theorem minimal_failure (T : ι → Finset V) (I : Finset ι)
    (hh : ¬ ∀ J ⊆ I, 3 * J.card ≤ (J.biUnion T).card) :
    ∃ B ⊆ I, (B.biUnion T).card < 3 * B.card ∧
      ∀ J ⊂ B, 3 * J.card ≤ (J.biUnion T).card := by
  let bad := I.powerset.filter fun J => (J.biUnion T).card < 3 * J.card
  push Not at hh
  obtain ⟨S, hs, hs'⟩ := hh
  have hex : bad.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hs,hs'⟩⟩
  obtain ⟨B, hb, hmin⟩ := exists_min_image bad card hex
  obtain ⟨hb, hlt⟩ := mem_filter.mp hb
  have hbi := mem_powerset.mp hb
  refine ⟨B,hbi,hlt,?_⟩
  intro J hj
  by_contra! h
  exact (card_lt_card hj).not_ge (hmin J
    (mem_filter.mpr ⟨mem_powerset.mpr (hj.1.trans hbi), h⟩))

theorem overlap {T : ι → Finset V} {B : Finset ι} {d : ℕ}
    (hd : (B.biUnion T).card + d = 3 * B.card)
    (hmin : ∀ J ⊂ B, 3 * J.card ≤ (J.biUnion T).card)
    (J : Finset ι) (hj : J ⊂ B) (hn : J.Nonempty) :
    d ≤ (J.biUnion T ∩ (B \ J).biUnion T).card := by
  have hs : B \ J ⊂ B := by
    refine ⟨sdiff_subset, ?_⟩
    obtain ⟨i, hi⟩ := hn
    exact fun h => (mem_sdiff.mp (h (hj.1 hi))).2 hi
  have he : J.biUnion T ∪ (B \ J).biUnion T = B.biUnion T := by
    rw [← union_biUnion, union_sdiff_of_subset hj.1]
  have hcard := card_union_add_card_inter (J.biUnion T) ((B \ J).biUnion T)
  rw [he] at hcard
  have hh := card_sdiff_add_card_eq_card hj.1
  have h1 := hmin J hj
  have h2 := hmin _ hs
  omega




theorem quota_or_obstruction [Finite ι] (R : Finset V) (T : ι → Finset V)
    (hsub : ∀ i, T i ⊆ R) (hc : ∀ x ∈ R, ∃ i, x ∈ T i)
    (hthree : ∀ i, 3 ≤ (T i).card) :
    (∃ f : R → ι, ∀ x, x.val ∈ T (f x) ∧
      3 ≤ (univ.filter fun y : R => f y = f x).card) ∨
    (∃ (B : Finset ι) (d : ℕ), 2 ≤ B.card ∧ 1 ≤ d ∧ d ≤ 2 ∧
      (B.biUnion T).card + d = 3 * B.card ∧
      (∀ i ∈ B, 1 ≤ (T i \ (B.erase i).biUnion T).card ∧
        (T i \ (B.erase i).biUnion T).card + d ≤ 3) ∧
      ∀ J ⊂ B, J.Nonempty →
        d ≤ (J.biUnion T ∩ (B \ J).biUnion T).card ∧
        ∃ g : J × Fin 3 → V, Function.Injective g ∧ ∀ p, g p ∈ T p.1.val) := by
  obtain ⟨I,hcov,hpriv⟩ := private_cover R T hc
  by_cases hh : ∀ J ⊆ I, 3 * J.card ≤ (J.biUnion T).card
  · exact Or.inl (partition_of_hall R T I hsub hcov hh)
  right
  obtain ⟨B,hbi,hlt,hmin⟩ := minimal_failure T I hh
  let d := 3 * B.card - (B.biUnion T).card
  have hd : (B.biUnion T).card + d = 3 * B.card := by omega
  have hn : B.Nonempty := card_pos.mp (by omega)
  have hpr (i : ι) (hi : i ∈ B) :
      1 ≤ (T i \ (B.erase i).biUnion T).card ∧
      (T i \ (B.erase i).biUnion T).card + d ≤ 3 := by
    obtain ⟨x,hx,hout⟩ := hpriv i (hbi hi)
    have hsub' : B.erase i ⊆ I.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1,hbi (mem_erase.mp hj).2⟩
    have hpx : x ∈ T i \ (B.erase i).biUnion T :=
      mem_sdiff.mpr ⟨hx,fun h => hout (biUnion_subset_biUnion_of_subset_left T hsub' h)⟩
    refine ⟨card_pos.mpr ⟨x,hpx⟩, ?_⟩
    have hc' := card_sdiff_add_card (T i) ((B.erase i).biUnion T)
    have he : T i ∪ (B.erase i).biUnion T = B.biUnion T := by
      rw [← biUnion_insert, insert_erase hi]
    rw [he] at hc'
    have hrest := hmin _ (erase_ssubset hi)
    rw [card_erase_of_mem hi] at hrest
    omega
  obtain ⟨i,hi⟩ := hn
  have h1 := hpr i hi
  have hcard : 2 ≤ B.card := by
    have hinc : T i ⊆ B.biUnion T := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
    have hge := (hthree i).trans (card_le_card hinc)
    omega
  refine ⟨B,d,hcard,by omega,by omega,hd,hpr,?_⟩
  intro J hj hne
  refine ⟨overlap hd hmin J hj hne, triple_matching T J ?_⟩
  intro S hs
  exact hmin S ⟨hs.trans hj.1, fun h => hj.2 (h.trans hs)⟩


end Cover

section Exterior
variable {V : Type} [Fintype V] [DecidableEq V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.lean#L168-L176 (via LTS Wiki)
private theorem rim_card {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have he : c.support.tail.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← c.cons_tail_support, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  rw [← he, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  omega

-- Adapt the vertex deletion proof to the induced exterior components.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.lean#L207-L235 (via LTS Wiki)
/-- Each component of the induced graph outside the cycle has three
distinct neighbours on the cycle. Delete all of them and follow a path
from that component to the remaining part of the cycle. -/
theorem outside_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hk : IsKConnected G 3) (R : Finset V) (hR : 3 ≤ R.card) :
    let W := (R : Set V)ᶜ
    let H := G.induce W
    ∀ i : H.ConnectedComponent, 3 ≤ (R.filter fun x =>
      ∃ y : W, H.connectedComponentMk y = i ∧ G.Adj x y.val).card := by
  intro W H
  rw [SimpleGraph.ConnectedComponent.forall]
  intro a
  let C := H.connectedComponentMk a
  let T := R.filter fun x => ∃ y : W, H.connectedComponentMk y = C ∧ G.Adj x y.val
  change 3 ≤ T.card
  by_contra! hT
  obtain ⟨z, hzR, hzT⟩ : ∃ z ∈ R, z ∉ T := by
    by_contra! hall
    have hle : R.card ≤ T.card := card_le_card hall
    omega
  have ha : a.val ∉ T := fun h => a.property (mem_filter.mp h).1
  let U := (T : Set V)ᶜ
  obtain ⟨walk⟩ := (hk.2 T hT).preconnected (⟨a.val,ha⟩ : U) (⟨z,hzT⟩ : U)
  have hstay {v w : U} (q : (G.induce U).Walk v w)
      (hv : ∃ h : v.val ∈ W, H.connectedComponentMk ⟨v.val,h⟩ = C) :
      ∃ h : w.val ∈ W, H.connectedComponentMk ⟨w.val,h⟩ = C := by
    induction q with
    | nil => exact hv
    | @cons v y w hvy _ ih =>
      obtain ⟨h,hc⟩ := hv
      have e : G.Adj v.val y.val := hvy
      have hy : y.val ∈ W := by
        intro hyr
        exact y.property (mem_filter.mpr ⟨hyr, ⟨v.val,h⟩, hc, e.symm⟩)
      have he : H.Adj ⟨v.val,h⟩ ⟨y.val,hy⟩ := e
      exact ih ⟨hy,(SimpleGraph.ConnectedComponent.sound he.symm.reachable).trans hc⟩
  obtain ⟨h, _⟩ := hstay walk ⟨a.property, rfl⟩
  exact h hzR

/-- Keep the exterior edges and exactly one selected edge at each rim vertex.
Vertices assigned to the same component remain connected in K. -/
theorem thin {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (R : Finset V) :
    let W := (R : Set V)ᶜ
    let H := G.induce W
    let T := fun i : H.ConnectedComponent => R.filter fun x =>
      ∃ y : W, H.connectedComponentMk y = i ∧ G.Adj x y.val
    (∃ f : R → H.ConnectedComponent, ∀ x, x.val ∈ T (f x) ∧
      3 ≤ (univ.filter fun y : R => f y = f x).card) →
    ∃ K : SimpleGraph V,
      (∀ ⦃x y : V⦄, K.Adj x y → G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)) ∧
      (∀ x ∈ R, (K.neighborSet x).ncard ≤ 1) ∧
      (∀ x ∈ R, 3 ≤ (R.filter fun y => K.Reachable x y).card) := by
  intro W H T ha
  obtain ⟨f, hf⟩ := ha
  have hp (x : R) : ∃ y : W, H.connectedComponentMk y = f x ∧ G.Adj x.val y.val :=
    (mem_filter.mp (hf x).1).2
  choose p hcls hed using hp
  let K : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ (∀ h : x ∈ R, y = (p ⟨x,h⟩).val) ∧
      (∀ h : y ∈ R, x = (p ⟨y,h⟩).val)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hjoin (x : R) : K.Adj x.val (p x).val :=
    ⟨hed x, fun _ => rfl, fun h => ((p x).property h).elim⟩
  let inc : H →g K := {
    toFun := Subtype.val
    map_rel' := fun {a b} h => ⟨h, fun hx => (a.property hx).elim,
      fun hy => (b.property hy).elim⟩ }
  have hreach (x y : R) (he : f y = f x) : K.Reachable x.val y.val := by
    have heq : H.connectedComponentMk (p x) = H.connectedComponentMk (p y) :=
      (hcls x).trans (he.symm.trans (hcls y).symm)
    have hr := (SimpleGraph.ConnectedComponent.exact heq).map inc
    exact (hjoin x).reachable.trans (hr.trans (hjoin y).symm.reachable)
  refine ⟨K, ?_, ?_, ?_⟩
  · intro x y h
    refine ⟨h.1, fun hxy => ?_⟩
    exact (p ⟨x,hxy.1⟩).property ((h.2.1 hxy.1) ▸ hxy.2)
  · intro x hx
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro a b ha hb
    exact (show K.Adj x a from ha).2.1 hx |>.trans
      ((show K.Adj x b from hb).2.1 hx).symm
  · intro x hx
    apply le_trans (hf ⟨x,hx⟩).2
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro y hy
    letI : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
    exact mem_filter.mpr ⟨y.property, hreach ⟨x,hx⟩ y (mem_filter.mp hy).2⟩

end Exterior

/-- It suffices that some selected attachment graph has leaf attachments
and meets each used component in three or more cycle sites. The exterior
degrees of G and of the selected graph are unrestricted. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u : V) (c : G.Walk u u),
    IsLongestCycle c → ∀ K : SimpleGraph V,
    (∀ ⦃x y : V⦄, K.Adj x y → G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)) →
    (∀ x ∈ c.support, (K.neighborSet x).ncard ≤ 1) →
    (∀ x ∈ c.support, 3 ≤ (c.support.toFinset.filter fun y => K.Reachable x y).card) →
    HasChord c

/-- The remaining overlapping components have a precise deficit. Every
proper subfamily has disjoint triples of cycle vertices. Every split shares
at least d cycle vertices, and each member has between 1 and 3-d private
vertices relative to this family. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ¬ G.IsHamiltonian → ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
    let R := c.support.toFinset
    let W := (R : Set V)ᶜ
    let H := G.induce W
    let T := fun i : H.ConnectedComponent => R.filter fun x =>
      ∃ y : W, H.connectedComponentMk y = i ∧ G.Adj x y.val
    (∃ (B : Finset H.ConnectedComponent) (d : ℕ), 2 ≤ B.card ∧ 1 ≤ d ∧ d ≤ 2 ∧
      (B.biUnion T).card + d = 3 * B.card ∧
      (∀ i ∈ B, 1 ≤ (T i \ (B.erase i).biUnion T).card ∧
        (T i \ (B.erase i).biUnion T).card + d ≤ 3) ∧
      ∀ J ⊂ B, J.Nonempty →
        d ≤ (J.biUnion T ∩ (B \ J).biUnion T).card ∧
        ∃ g : J × Fin 3 → V, Function.Injective g ∧ ∀ p, g p ∈ T p.1.val) →
    HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R2.H2 := by
  intro hleaf hover V _ _ G hk hn u c hc
  by_contra hnone
  let R := c.support.toFinset
  let W := (R : Set V)ᶜ
  let H := G.induce W
  let T := fun i : H.ConnectedComponent => R.filter fun x =>
    ∃ y : W, H.connectedComponentMk y = i ∧ G.Adj x y.val
  have hcov : ∀ x ∈ R, ∃ i, x ∈ T i := by
    intro x hx
    by_contra! hno
    apply hnone
    apply internal_vertex_hasChord G hk c hc.1 (List.mem_toFinset.mp hx)
    intro y hy
    by_contra hym
    have h : y ∈ W := fun h => hym (List.mem_toFinset.mp h)
    exact hno (H.connectedComponentMk ⟨y,h⟩) (mem_filter.mpr ⟨hx,⟨y,h⟩,rfl,hy⟩)
  have hsize : 3 ≤ R.card := by
    change 3 ≤ c.support.toFinset.card
    rw [rim_card hc.1]
    exact hc.1.three_le_length
  rcases quota_or_obstruction R T (fun _ => filter_subset _ _) hcov
      (outside_three hk R hsize) with hall | hbad
  · obtain ⟨K,hsub,hdeg,hclass⟩ := thin (G := G) R hall
    exact hnone (hleaf V G u c hc K hsub
      (fun x hx => hdeg x (List.mem_toFinset.mpr hx))
      (fun x hx => hclass x (List.mem_toFinset.mpr hx)))
  · exact hnone (hover V G hk hn u c hc hbad)

end OMA.R_opg_chords_of_longest_cycles_R2_H2_R2
