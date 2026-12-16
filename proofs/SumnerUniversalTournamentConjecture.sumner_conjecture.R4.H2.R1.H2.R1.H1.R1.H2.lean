import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

-- Credit: @longvvy
/-!
# End stars through order fourteen

Adapted from @longvvy's R4.H1.R1.H1 (tree pruning, degree counts,
matching and gluing), including work from R4.H2.R1.H2.R2 by @asternberg,
R4.H2.R2 by @AlfredMelson, the R4 forest lemma of @Stefano299
(originally @iskamag), and the pendant reserve idea of @kaijin7.
The common-predecessor argument in W14 credits
proofs/Erdos902.erdos_902.variants.szekeres_f_three.lean (Szekeres and Szekeres).

We keep a set of possible centres. After a greedy choice only its
predecessors remain to be covered. A centre of outdegree at least n-1
can find its outward leaves after induction, among all unused vertices.
-/

namespace EndStar
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

lemma embeds_of_pendant_reservoir {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (P : Finset W) (hP : 0 < P.card) (hPn : P.card + 2 ≤ n)
    (p r : W) (hp : p ∉ P) (hr : r ∈ P)
    (hgate : ∀ x ∉ P, ∀ y ∈ P,
      (D.Adj x y → x = p ∧ y = r) ∧ (D.Adj y x → x = p ∧ y = r))
    (Z : Finset V) (hZ : Z.card = 2 * P.card)
    (hres : ∀ x ∉ Z, ∀ Y : Finset V, Z ⊆ Y → #Yᶜ ≤ n - #P → ∃ g : P → Y, Function.Injective g ∧
      (∀ a b : P, D.Adj a.1 b.1 → G.Adj (g a).1 (g b).1) ∧
      (D.Adj p r → G.Adj x (g ⟨r, hr⟩).1) ∧
      (D.Adj r p → G.Adj (g ⟨r, hr⟩).1 x)) : Embeds D G := by
  classical
  let A : Finset W := Pᶜ
  let U : Finset V := Zᶜ
  have hAcard : A.card = n - P.card := by simp only [A, card_compl, hW]
  have hUcard : U.card = 2 * n - 2 - 2 * P.card := by simp only [U, card_compl, hV, hZ]
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := U) (by omega) (by omega)
  let xp : V := (f ⟨p, mem_compl.mpr hp⟩).1
  have hxp : xp ∉ Z := mem_compl.mp (f ⟨p, mem_compl.mpr hp⟩).2
  let B := univ.image (fun w : A => (f w).val)
  have hB (w : A) : (f w).val ∈ B := mem_image_of_mem _ (mem_univ w)
  have hsub : Z ⊆ Bᶜ := by
    intro v hv
    apply mem_compl.mpr
    rintro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact mem_compl.mp (f w).property hv
  have hsize : #(Bᶜ)ᶜ ≤ n - #P := by
    rw [compl_compl]
    exact card_image_le.trans (by rw [card_univ, Fintype.card_coe, hAcard])
  obtain ⟨g, hg, hgAdj, hpg, hgp⟩ := hres xp hxp _ hsub hsize
  let φ : W → V := fun w => if hw : w ∈ P then (g ⟨w, hw⟩).1 else (f ⟨w, mem_compl.mpr hw⟩).1
  have hφP : ∀ w (hw : w ∈ P), φ w = (g ⟨w, hw⟩).1 := by
    intro w hw; simp only [φ, dif_pos hw]
  have hφA : ∀ w (hw : w ∉ P), φ w = (f ⟨w, mem_compl.mpr hw⟩).1 := by
    intro w hw; simp only [φ, dif_neg hw]
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · rw [hφP x hx, hφP y hy]
      exact hgAdj ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · obtain ⟨hyEq, hxEq⟩ := (hgate y hy x hx).2 hxy
      subst y; subst x
      rw [hφP r hr, hφA p hp]
      exact hgp hxy
    · obtain ⟨hxEq, hyEq⟩ := (hgate x hx y hy).1 hxy
      subst x; subst y
      rw [hφA p hp, hφP r hr]
      exact hpg hxy
    · rw [hφA x hx, hφA y hy]
      exact f.map_adj' (u := ⟨x, mem_compl.mpr hx⟩) (v := ⟨y, mem_compl.mpr hy⟩) hxy
  · intro x y heq
    change φ x = φ y at heq
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · rw [hφP x hx, hφP y hy] at heq
      exact congrArg (fun q : P => q.val) (hg (Subtype.ext heq))
    · rw [hφP x hx, hφA y hy] at heq
      exfalso
      exact mem_compl.mp (g ⟨x,hx⟩).2 (heq.symm ▸ hB ⟨y,mem_compl.mpr hy⟩)
    · rw [hφA x hx, hφP y hy] at heq
      exfalso
      exact mem_compl.mp (g ⟨y,hy⟩).2 (heq ▸ hB ⟨x,mem_compl.mpr hx⟩)
    · rw [hφA x hx, hφA y hy] at heq
      exact congrArg (fun q : A => q.val) (hf (Subtype.ext heq))

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

private theorem degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

theorem unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

theorem core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩


variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj]

/-- Add exactly the missing number of neighbours of one sign. -/
private lemma extra (S : Finset V) (p : V → Prop) [DecidablePred p] (a : ℕ)
    (ha : a ≤ #(univ.filter p)) :
    ∃ E : Finset V, #E ≤ a - #(S.filter p) ∧ a ≤ #((S ∪ E).filter p) := by
  have hle : a - #(S.filter p) ≤ #((univ.filter p) \ (S.filter p)) := by
    rw [card_sdiff_of_subset (filter_subset_filter _ (subset_univ S))]
    omega
  obtain ⟨E, hE, hc⟩ := exists_subset_card_eq hle
  refine ⟨E, hc.le, ?_⟩
  have hd : Disjoint (S.filter p) E :=
    disjoint_left.mpr fun _ hx he => (mem_sdiff.mp (hE he)).2 hx
  have hsub : S.filter p ∪ E ⊆ (S ∪ E).filter p := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨mem_union_right _ h, (mem_filter.mp (mem_sdiff.mp (hE h)).1).2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, hc] at this
  omega

/-- The three possible root images need at most one extra vertex for
one leaf, and at most three extra vertices for two leaves. -/
private lemma enlarge (hG : G.IsTournament) (lo : 6 ≤ Fintype.card V)
    (hdeg : ∀ v, 2 ≤ #(univ.filter (G.Adj v)) ∧ 2 ≤ #(univ.filter fun w => G.Adj w v))
    (S : Finset V) (hs : #S = 3) (a b : ℕ) (ht : 1 ≤ a+b) (hu : a+b ≤ 2) :
    ∃ Z : Finset V, S ⊆ Z ∧ #Z = 2 * (a+b+1) ∧
      ∀ v ∈ S, a ≤ #(Z.filter (G.Adj v)) ∧ b ≤ #(Z.filter fun w => G.Adj w v) := by
  let d (v : V) := a - #(S.filter (G.Adj v)) + (b - #(S.filter fun w => G.Adj w v))
  have bound : (∑ v ∈ S, d v) + 3 ≤ 2 * (a+b+1) := by
    obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hs
    have h1 := degree_sum_finset hG S x (by simp [he])
    have h2 := degree_sum_finset hG S y (by simp [he])
    have h3 := degree_sum_finset hG S z (by simp [he])
    have h4 := two_mul_sum_inDeg_finset hG S
    rw [hs] at h1 h2 h3 h4
    have ev (f : V → ℕ) : (∑ v ∈ S, f v) = f x + (f y + f z) := by
      simp [he, hxy, hxz, hyz]
    rw [ev] at h4 ⊢
    unfold d
    omega
  have add (v : V) : ∃ E : Finset V, #E ≤ d v ∧
      a ≤ #((S ∪ E).filter (G.Adj v)) ∧ b ≤ #((S ∪ E).filter fun w => G.Adj w v) := by
    obtain ⟨X,hX,hx⟩ := extra S (G.Adj v) a ((show a ≤ 2 by omega).trans (hdeg v).1)
    obtain ⟨Y,hY,hy⟩ := extra S (fun w => G.Adj w v) b ((show b ≤ 2 by omega).trans (hdeg v).2)
    refine ⟨X ∪ Y, (card_union_le _ _).trans (Nat.add_le_add hX hY), ?_, ?_⟩
    · exact hx.trans (card_le_card (filter_subset_filter _ (union_subset_union (by rfl) subset_union_left)))
    · exact hy.trans (card_le_card (filter_subset_filter _ (union_subset_union (by rfl) subset_union_right)))
  choose E hE using add
  have hsize : #(S ∪ S.biUnion E) ≤ 2 * (a+b+1) := by
    have h1 := card_union_le S (S.biUnion E)
    have h2 := card_biUnion_le (s := S) (t := E)
    have h3 : (∑ v ∈ S, #(E v)) ≤ ∑ v ∈ S, d v := sum_le_sum fun v _ => (hE v).1
    omega
  obtain ⟨Z, sub, hz⟩ := exists_superset_card_eq hsize (by omega)
  refine ⟨Z, subset_union_left.trans sub, hz, fun v hv => ?_⟩
  have hsub : S ∪ E v ⊆ Z :=
    (union_subset_union (by rfl) (subset_biUnion_of_mem E hv)).trans sub
  exact ⟨(hE v).2.1.trans (card_le_card (filter_subset_filter _ hsub)),
    (hE v).2.2.trans (card_le_card (filter_subset_filter _ hsub))⟩

/-- Pick the lighter of two ends of the induced tree on non-leaves. -/
private lemma branch (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hw : Fintype.card W ≤ 14)
    (hcore : 5 ≤ Fintype.card W - #(univ.filter fun w => T.degree w = 1)) :
    ∃ (r p : W) (L : Finset W), 1 ≤ #L ∧ #L ≤ 4 ∧ r ∉ L ∧ p ∉ insert r L ∧
      T.Adj r p ∧ (∀ y ∈ L, T.Adj r y ∧ ∀ x, T.Adj y x → x = r) ∧
      ∀ x, T.Adj r x → x = p ∨ x ∈ L := by
  let C := {w : W | T.degree w ≠ 1}
  let H := T.induce C
  let B := univ.filter fun w => T.degree w = 1
  have hc : 5 ≤ Fintype.card C := by
    change 5 ≤ Fintype.card {w : W // T.degree w ≠ 1}
    rw [Fintype.card_subtype_compl]
    simpa [Fintype.card_subtype] using hcore
  let : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ht : H.IsTree := core_isTree T hT inferInstance
  obtain ⟨u,v,huv,hu,hv⟩ := ht.exists_ne_and_degree_eq_one
  let leaves (w : C) := B.filter fun z => T.Adj w.val z
  have hd : Disjoint (leaves u) (leaves v) := by
    refine disjoint_left.mpr fun z h1 h2 => huv (Subtype.ext ?_)
    exact unique_neighbor T (mem_filter.mp (mem_filter.mp h1).1).2
      (mem_filter.mp h1).2.symm (mem_filter.mp h2).2.symm
  have hsum : #(leaves u) + #(leaves v) ≤ #B := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hb : #B ≤ 9 := by unfold B; omega
  obtain ⟨r,hr,hle⟩ : ∃ r : C, H.degree r = 1 ∧ #(leaves r) ≤ 4 := by
    by_cases h : #(leaves u) ≤ 4
    · exact ⟨u,hu,h⟩
    · exact ⟨v,hv,by omega⟩
  obtain ⟨p,hp⟩ := (H.degree_pos_iff_exists_adj r).mp (by omega)
  have hgate (x : W) (hx : T.Adj r.val x) : x = p.val ∨ x ∈ leaves r := by
    by_cases h : T.degree x = 1
    · exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hx⟩)
    · exact .inl (congrArg Subtype.val (unique_neighbor H hr (b := ⟨x,h⟩) hx hp))
  have hadj : T.Adj r.val p.val := hp
  refine ⟨r.val, p.val, leaves r, ?_, hle, ?_, ?_, hadj, ?_, hgate⟩
  · by_contra! h
    apply r.property
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_eq_one.mpr
    refine ⟨p.val, eq_singleton_iff_unique_mem.mpr ⟨by simpa using hadj, ?_⟩⟩
    intro x hx
    exact (hgate x (by simpa using hx)).resolve_right
      (fun he => h.not_ge (one_le_card.mpr ⟨x,he⟩))
  · exact fun h => r.property (mem_filter.mp (mem_filter.mp h).1).2
  · intro h
    rcases mem_insert.mp h with h | h
    · exact hadj.ne h.symm
    · exact p.property (mem_filter.mp (mem_filter.mp h).1).2
  · intro y hy
    obtain ⟨hyB, h⟩ := mem_filter.mp hy
    exact ⟨h, fun _ hx => unique_neighbor T (mem_filter.mp hyB).2 hx h.symm⟩

omit [Fintype V] [Fintype W] in
/-- Match the leaves of either sign inside the reserve. The two
neighbourhoods of the root image are disjoint. -/
private lemma putStar (D : Digraph W) [DecidableRel D.Adj]
    {T : SimpleGraph W} (ho : D.IsOrientation T)
    (r : W) (L : Finset W) (hr : r ∉ L)
    (hl : ∀ y ∈ L, T.Adj r y ∧ ∀ x, T.Adj y x → x = r)
    (hG : G.IsTournament) (Z : Finset V) (v : V) (hv : v ∈ Z)
    (ha : #(L.filter (D.Adj r)) ≤ #(Z.filter (G.Adj v)))
    (hb : #(L.filter fun y => ¬ D.Adj r y) ≤ #(Z.filter fun w => G.Adj w v)) :
    ∃ g : ↥(insert r L) → Z, Function.Injective g ∧
      (∀ x y, D.Adj x.val y.val → G.Adj (g x).val (g y).val) ∧
      (g ⟨r, mem_insert_self _ _⟩).val = v := by
  classical
  let t (y : L) := if D.Adj r y.val then Z.filter (G.Adj v) else Z.filter fun w => G.Adj w v
  have hall : ∀ s : Finset L, #s ≤ #(s.biUnion t) := by
    intro s
    let A := s.filter fun y => D.Adj r y.val
    let B := s.filter fun y => ¬ D.Adj r y.val
    have hA : #A ≤ #(Z.filter (G.Adj v)) := by
      apply le_trans _ ha
      rw [← card_image_of_injective A (Subtype.val_injective : Function.Injective (@Subtype.val W (· ∈ L)))]
      apply card_le_card
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
    have hB : #B ≤ #(Z.filter fun w => G.Adj w v) := by
      apply le_trans _ hb
      rw [← card_image_of_injective B (Subtype.val_injective : Function.Injective (@Subtype.val W (· ∈ L)))]
      apply card_le_card
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
    have hsum : #A + #B = #s := card_filter_add_card_filter_not (s := s) (fun y => D.Adj r y.val)
    have h1 : #A ≤ #((s.biUnion t).filter (G.Adj v)) := by
      rcases A.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · simp [h]
      refine hA.trans (card_le_card fun z hz => mem_filter.mpr ⟨?_,(mem_filter.mp hz).2⟩)
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,by simpa [t,(mem_filter.mp hx).2] using hz⟩
    have h2 : #B ≤ #((s.biUnion t).filter fun w => ¬ G.Adj v w) := by
      rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · simp [h]
      refine hB.trans (card_le_card fun z hz => mem_filter.mpr ⟨?_,not_adj_rev_tourn hG (mem_filter.mp hz).2⟩)
      exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,by simpa [t,(mem_filter.mp hx).2] using hz⟩
    rw [← hsum, ← card_filter_add_card_filter_not (s := s.biUnion t) (G.Adj v)]
    exact Nat.add_le_add h1 h2
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hmem (y : L) : f y ∈ Z ∧ (D.Adj r y.val → G.Adj v (f y)) ∧
      (D.Adj y.val r → G.Adj (f y) v) ∧ f y ≠ v := by
    have h := ht y
    by_cases e : D.Adj r y.val
    · unfold t at h
      rw [if_pos e] at h
      obtain ⟨hz,he⟩ := mem_filter.mp h
      exact ⟨hz, fun _ => he, fun k => ((ho.2 _ _ (ho.1 _ _ e)).mp e k).elim,
        (ne_of_adj_tourn hG he).symm⟩
    · unfold t at h
      rw [if_neg e] at h
      obtain ⟨hz,he⟩ := mem_filter.mp h
      exact ⟨hz, fun k => (e k).elim, fun _ => he, ne_of_adj_tourn hG he⟩
  let g (x : ↥(insert r L)) : Z :=
    if h : x.val ∈ L then ⟨f ⟨x.val,h⟩,(hmem ⟨x.val,h⟩).1⟩ else ⟨v,hv⟩
  have er (x : ↥(insert r L)) (h : x.val ∉ L) : x.val = r :=
    (mem_insert.mp x.property).resolve_right h
  refine ⟨g, ?_, ?_, by simp [g,hr]⟩
  · intro x y he
    have hh := congrArg Subtype.val he
    apply Subtype.ext
    by_cases hx : x.val ∈ L <;> by_cases hy : y.val ∈ L <;> simp only [g,hx,hy,↓reduceDIte] at hh
    · exact congrArg (fun z : L => z.val) (hf hh)
    · exact ((hmem ⟨_,hx⟩).2.2.2 hh).elim
    · exact ((hmem ⟨_,hy⟩).2.2.2 hh.symm).elim
    · exact (er x hx).trans (er y hy).symm
  · intro x y h
    by_cases hx : x.val ∈ L <;> by_cases hy : y.val ∈ L <;> simp only [g,hx,hy,↓reduceDIte]
    · exact (hr ((hl _ hx).2 _ (ho.1 _ _ h) ▸ hy)).elim
    · rw [er y hy] at h
      exact (hmem ⟨_,hx⟩).2.2.1 h
    · rw [er x hx] at h
      exact (hmem ⟨_,hy⟩).2.1 h
    · rw [er x hx, er y hy] at h
      exact ((ho.1 _ _ h).ne rfl).elim

private lemma semi (hG : G.IsTournament) (hv : 6 ≤ Fintype.card V)
    (ht : ∀ S : Finset V, S.card ≤ 1 → ∀ X : Finset V, Disjoint S X → X.Nonempty →
      (S ∪ X) ≠ Finset.univ → ∃ u ∈ X, ∃ v, v ∉ S ∧ v ∉ X ∧ G.Adj v u)
    (x : V) : 2 ≤ #(univ.filter (G.Adj x)) ∧ 2 ≤ #(univ.filter fun w => G.Adj w x) := by
  constructor
  · by_contra! h
    let S := univ.filter (G.Adj x)
    have hs : #S ≤ 1 := Nat.le_of_lt_succ h
    let X := (insert x S)ᶜ
    have hd : Disjoint S X := disjoint_left.mpr fun y hy h' =>
      mem_compl.mp h' (mem_insert_of_mem hy)
    have hn : X.Nonempty := by
      rw [← card_pos, show X = (insert x S)ᶜ from rfl, card_compl]
      have := card_insert_le x S
      omega
    have he : S ∪ X ≠ univ := by
      intro e
      have hx : x ∈ S ∪ X := e.symm ▸ mem_univ _
      exact (mem_union.mp hx).elim (fun h => hG.1 x (mem_filter.mp h).2)
        (fun h => mem_compl.mp h (mem_insert_self _ _))
    obtain ⟨u,hu,v,hvS,hvX,hvu⟩ := ht S hs X hd hn he
    have eq := (mem_insert.mp (not_not.mp (fun h => hvX (mem_compl.mpr h)) :
      v ∈ insert x S)).resolve_right hvS
    subst v
    exact mem_compl.mp hu (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hvu⟩))
  · by_contra! h
    let S := univ.filter fun w => G.Adj w x
    have hs : #S ≤ 1 := Nat.le_of_lt_succ h
    have hd : Disjoint S {x} := by simp [S,hG.1 x]
    have he : S ∪ {x} ≠ univ := by
      intro e
      have k := card_union_le S {x}
      rw [e, card_univ, card_singleton] at k
      omega
    obtain ⟨u,hu,v,hvS,_,hvu⟩ := ht S hs {x} hd (singleton_nonempty _) he
    rw [mem_singleton.mp hu] at hvu
    exact hvS (mem_filter.mpr ⟨mem_univ _, hvu⟩)


private abbrev predS (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :=
  U.filter fun w => G.Adj w v

omit [Fintype V] in
private lemma greedy (hG : G.IsTournament) (U : Finset V) (hp : 0 < #U) :
    ∃ v ∈ U, 2 * #(predS G U v) < #U := by
  by_contra! h
  have he := two_mul_sum_inDeg_finset hG U
  have hh := sum_le_sum (s := U) h
  rw [sum_const, smul_eq_mul, ← mul_sum] at hh
  unfold predS at hh
  rw [he] at hh
  have := Nat.le_of_mul_le_mul_left hh hp
  omega

/-- S contains previous choices and U is the remaining set to cover.
The reserve has size at most k and contains at least l members of U. -/
private def Plan (G : Digraph V) [DecidableRel G.Adj] (n a b : ℕ)
    (S U : Finset V) (l k : ℕ) : Prop :=
  ∃ Z : Finset V, S ⊆ Z ∧ l ≤ #(Z ∩ U) ∧ #Z ≤ k ∧
    ∀ w ∈ U, w ∉ Z → ∃ v ∈ Z, G.Adj v w ∧
      (a ≤ #(Z.filter (G.Adj v)) ∨ n - 1 ≤ #(univ.filter (G.Adj v))) ∧
      b ≤ #(predS G Z v)

variable {n a b l k : ℕ} {S U : Finset V} {v : V}

private lemma stopPlan (hl : l ≤ #U) (hk : #S + #U ≤ k) :
    Plan G n a b S U l k := by
  refine ⟨S ∪ U, subset_union_left, hl.trans (card_le_card ?_),
    (card_union_le _ _).trans hk, fun w hw hn => (hn (mem_union_right _ hw)).elim⟩
  exact subset_inter subset_union_right (by rfl)

/-- Each later centre beats all earlier ones. The recursive reserve supplies
at least j predecessors of v, so only the two shortfalls need padding. -/
private lemma stepPlan (hG : G.IsTournament) (hv : v ∈ U)
    (hs : ∀ y ∈ S, G.Adj v y)
    (ha : a ≤ #(univ.filter (G.Adj v))) (hb : b ≤ #(predS G univ v))
    {i j c : ℕ} (hi : i ≤ #S ∨ n - 1 ≤ #(univ.filter (G.Adj v)) ∧ i = a)
    (hl : l ≤ j + 1) (hk : c + (a-i) + (b-j) ≤ k)
    (next : Plan G n a b (insert v S) (predS G U v) j c) :
    Plan G n a b S U l k := by
  obtain ⟨Z,hZ,hj,hc,dom⟩ := next
  have vz := hZ (mem_insert_self _ _)
  have hj' := hj.trans (card_le_card (show Z ∩ predS G U v ⊆ predS G Z v from
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩))
  obtain ⟨X,hX,hx⟩ : ∃ X : Finset V, #X ≤ a-i ∧
      (a ≤ #((Z ∪ X).filter (G.Adj v)) ∨ n-1 ≤ #(univ.filter (G.Adj v))) := by
    rcases hi with hi | ⟨hi,_⟩
    · have hh := hi.trans (card_le_card (show S ⊆ Z.filter (G.Adj v) from
        fun y hy => mem_filter.mpr ⟨hZ (mem_insert_of_mem hy),hs y hy⟩))
      obtain ⟨X,hX,hx⟩ := extra Z (G.Adj v) a ha
      exact ⟨X,by omega,.inl hx⟩
    · exact ⟨∅,by simp,.inr hi⟩
  obtain ⟨Y,hY,hy⟩ := extra Z (fun w => G.Adj w v) b hb
  let R := Z ∪ X ∪ Y
  have sub : Z ⊆ R := subset_union_left.trans subset_union_left
  refine ⟨R, (subset_insert _ _).trans (hZ.trans sub), ?_, ?_, ?_⟩
  · have hnot : v ∉ Z ∩ predS G U v := fun h =>
      hG.1 v (mem_filter.mp (mem_inter.mp h).2).2
    have inc : insert v (Z ∩ predS G U v) ⊆ R ∩ U := by
      refine insert_subset (mem_inter.mpr ⟨sub vz,hv⟩) ?_
      intro w hw
      exact mem_inter.mpr ⟨sub (mem_inter.mp hw).1,(mem_filter.mp (mem_inter.mp hw).2).1⟩
    have := card_le_card inc
    rw [card_insert_of_notMem hnot] at this
    omega
  · have := card_union_le Z X
    have := card_union_le (Z ∪ X) Y
    unfold R
    unfold predS at hj'
    omega
  · intro w hw hn
    by_cases e : G.Adj v w
    · refine ⟨v,sub vz,e,hx.imp_left (fun h => h.trans
        (card_le_card (filter_subset_filter _ subset_union_left))),hy.trans
        (card_le_card (filter_subset_filter _ (union_subset_union subset_union_left (by rfl))))⟩
    have wv := (hG.2 w v (fun h => hn (h.symm ▸ sub vz))).mpr e
    obtain ⟨u,hu,he,ho,hi⟩ := dom w (mem_filter.mpr ⟨hw,wv⟩) (fun h => hn (sub h))
    exact ⟨u,sub hu,he,ho.imp_left (fun h => h.trans (card_le_card (filter_subset_filter _ sub))),
      hi.trans (card_le_card (filter_subset_filter _ sub))⟩

private lemma wins
    (hs : ∀ y ∈ S, G.Adj v y) (hd : Disjoint S U) :
    #S + #(U.filter (G.Adj v)) ≤ #(univ.filter (G.Adj v)) := by
  rw [← card_union_of_disjoint (hd.mono_right (filter_subset _ _))]
  exact card_le_card (union_subset (fun y hy => mem_filter.mpr ⟨mem_univ _,hs y hy⟩)
    (filter_subset_filter _ (subset_univ _)))


/-- Without a dominating triple every triple has a common predecessor.
Use this to cover the last two exceptions and give z an incoming edge. -/
private lemma oneLeaf (hG : G.IsTournament) (hn : 10 ≤ n) (hn' : n ≤ 14)
    (hV : Fintype.card V = 2*n-2)
    (hd : ∀ v, 2 ≤ #(univ.filter (G.Adj v)) ∧ 2 ≤ #(predS G univ v))
    (hab : a+b = 1) : Plan G n a b ∅ univ 0 4 := by
  by_cases dom : ∃ S : Finset V, #S = 3 ∧ ∀ w ∉ S, ∃ v ∈ S, G.Adj v w
  · obtain ⟨S,hs,hdom⟩ := dom
    obtain ⟨Z,sub,hz,cap⟩ := enlarge hG (by omega) hd S hs a b (by omega) (by omega)
    refine ⟨Z, empty_subset _, by omega, by omega, fun w _ hw => ?_⟩
    obtain ⟨v,hv,he⟩ := hdom w (fun h => hw (sub h))
    exact ⟨v,sub hv,he,.inl (cap v hv).1,(cap v hv).2⟩
  have common (A : Finset V) (ha : #A ≤ 3) : ∃ u, ∀ v ∈ A, G.Adj u v := by
    obtain ⟨B,sub,hb⟩ := exists_superset_card_eq ha (by omega)
    have h : ¬ ∀ w ∉ B, ∃ v ∈ B, G.Adj v w := fun e => dom ⟨B,hb,e⟩
    push Not at h
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,fun v hv => (hG.2 w v (fun eq => hw (eq.symm ▸ sub hv))).mpr (e v (sub hv))⟩
  obtain ⟨x,_,hx⟩ := greedy hG univ (by rw [card_univ]; omega)
  let U := predS G univ x
  obtain ⟨y,hy,hy'⟩ := greedy hG U (by have := (hd x).2; unfold U; omega)
  have yx := (mem_filter.mp hy).2
  let T := predS G U y
  have ht : T.Nonempty := by
    obtain ⟨v,hv⟩ := common {x,y} (by have := card_le_two (a := x) (b := y); omega)
    exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv x (by simp)⟩,hv y (by simp)⟩⟩
  obtain ⟨z,hz,hz'⟩ := greedy hG T (card_pos.mpr ht)
  obtain ⟨zu,zy⟩ := mem_filter.mp hz
  have zx := (mem_filter.mp zu).2
  let B := predS G T z
  have hB : #B ≤ 2 := by
    rw [card_univ] at hx
    change 2 * #U < _ at hx
    change 2 * #T < _ at hy'
    change 2 * #B < _ at hz'
    omega
  obtain ⟨w,hw⟩ := common (insert z B) ((card_insert_le _ _).trans (by omega))
  have wz := hw z (mem_insert_self _ _)
  have hw' : G.Adj x w ∨ G.Adj y w := by
    by_contra! h
    have wx := (hG.2 w x (fun e => not_adj_rev_tourn hG zx (e ▸ wz))).mpr h.1
    have wy := (hG.2 w y (fun e => not_adj_rev_tourn hG zy (e ▸ wz))).mpr h.2
    exact hG.1 w (hw w (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wx⟩,wy⟩,wz⟩)))
  let Z : Finset V := {w,z,y,x}
  have outx := degree_sum_finset hG univ x (mem_univ _)
  rw [card_univ] at outx hx
  unfold predS at hx
  have one (v u : V) (h : u ∈ Z) (e : G.Adj u v) : b ≤ #(predS G Z v) :=
    le_trans (by omega : b ≤ 1) (one_le_card.mpr ⟨u,mem_filter.mpr ⟨h,e⟩⟩)
  have out (v u : V) (h : u ∈ Z) (e : G.Adj v u) : a ≤ #(Z.filter (G.Adj v)) :=
    le_trans (by omega : a ≤ 1) (one_le_card.mpr ⟨u,mem_filter.mpr ⟨h,e⟩⟩)
  refine ⟨Z,empty_subset _,by omega,(card_insert_le _ _).trans
    (Nat.succ_le_succ card_le_three),fun t _ ht => ?_⟩
  have rev (v : V) (hv : v ∈ Z) (h : ¬ G.Adj v t) :=
    (hG.2 t v (fun e => ht (e.symm ▸ hv))).mpr h
  by_cases ex : G.Adj x t
  · exact ⟨x,by simp [Z],ex,.inr (by omega),one _ y (by simp [Z]) yx⟩
  by_cases ey : G.Adj y t
  · exact ⟨y,by simp [Z],ey,.inl (out _ x (by simp [Z]) yx),one _ z (by simp [Z]) zy⟩
  by_cases ez : G.Adj z t
  · exact ⟨z,by simp [Z],ez,.inl (out _ y (by simp [Z]) zy),one _ w (by simp [Z]) wz⟩
  have tb : t ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,rev x (by simp [Z]) ex⟩,rev y (by simp [Z]) ey⟩,rev z (by simp [Z]) ez⟩
  exact ⟨w,by simp [Z],hw t (mem_insert_of_mem tb),.inl (out _ z (by simp [Z]) wz),
    hw'.elim (one _ x (by simp [Z])) (one _ y (by simp [Z]))⟩


private lemma fewIn (hG : G.IsTournament) (hn : 10 ≤ n) (hn' : n ≤ 14)
    (hV : Fintype.card V = 2*n-2)
    (hd : ∀ v, 2 ≤ #(univ.filter (G.Adj v)) ∧ 2 ≤ #(predS G univ v))
    (hb : b ≤ 2) (lo : 2 ≤ a+b) (hi : a+b ≤ 4) :
    Plan G n a b ∅ univ 0 (2*(a+b)+2) := by
  obtain ⟨x,hx,gx⟩ := greedy hG univ (by rw [card_univ]; omega)
  let U := predS G univ x
  have ex := degree_sum_finset hG univ x hx
  rw [card_univ] at gx ex
  change 2 * #U < _ at gx
  change _ + #U = _ at ex
  have hx' : n-1 ≤ #(univ.filter (G.Adj x)) := by omega
  have bu := (hd x).2
  change 2 ≤ #U at bu
  have one : #(insert x (∅ : Finset V)) = 1 := by simp
  by_cases small : #U ≤ 2*(a+b)+1
  · refine stepPlan hG hx (by simp) (by omega) (hb.trans bu) (i := a) (j := #U)
      (c := 1+#U) (.inr ⟨hx',rfl⟩) (by omega) (by omega) ?_
    exact stopPlan le_rfl (by rw [one])
  obtain ⟨y,hy,gy⟩ := greedy hG U (by omega)
  let T := predS G U y
  change 2 * #T < #U at gy
  have yx : G.Adj y x := (mem_filter.mp hy).2
  have sy : ∀ w ∈ insert x (∅ : Finset V), G.Adj y w := by simp [yx]
  have du : Disjoint (insert x (∅ : Finset V)) U := by simp [U,predS,hG.1 x]
  have wy := wins sy du
  have ey := degree_sum_finset hG U y hy
  change _ + #T = _ at ey
  have ay : a ≤ #(univ.filter (G.Adj y)) := by omega
  have two : #(insert y (insert x (∅ : Finset V))) = 2 := by simp [ne_of_adj_tourn hG yx]
  by_cases fit : 2 + #T + (a-1) + (b-#T) + (b-(#T+1)) ≤ 2*(a+b)+2
  · refine stepPlan hG hx (by simp) (by omega) (hb.trans bu) (i := a) (j := #T+1)
      (c := 2+#T+(a-1)+(b-#T)) (.inr ⟨hx',rfl⟩) (by omega) (by omega) ?_
    refine stepPlan hG hy sy ay (hb.trans (hd y).2) (i := 1) (j := #T) (c := 2+#T)
      (.inl one.ge) (by omega) (by omega) ?_
    exact stopPlan le_rfl (by rw [two])
  have range : 4 ≤ #T ∧ #T ≤ 5 := by omega
  obtain ⟨z,hz,gz⟩ := greedy hG T (by omega)
  let B := predS G T z
  change 2 * #B < #T at gz
  have zy : G.Adj z y := (mem_filter.mp hz).2
  have zx : G.Adj z x := (mem_filter.mp (mem_filter.mp hz).1).2
  have sz : ∀ w ∈ insert y (insert x (∅ : Finset V)), G.Adj z w := by simp [zy,zx]
  have dt : Disjoint (insert y (insert x (∅ : Finset V))) T := by
    simp [T,U,predS,hG.1 x,hG.1 y]
  have wz := wins sz dt
  have ez := degree_sum_finset hG T z hz
  change _ + #B = _ at ez
  have az : a ≤ #(univ.filter (G.Adj z)) := by omega
  have three : #(insert z (insert y (insert x (∅ : Finset V)))) = 3 := by
    rw [card_insert_of_notMem (by simp [ne_of_adj_tourn hG zy,ne_of_adj_tourn hG zx]),two]
  let c := 3+#B+(a-2)+(b-#B)
  let d := c+(a-1)+(b-(#B+1))
  have cost : d + (b-(#B+2)) ≤ 2*(a+b)+2 := by
    unfold d c
    omega
  refine stepPlan hG hx (by simp) (by omega) (hb.trans bu) (i := a) (j := #B+2)
    (c := d) (.inr ⟨hx',rfl⟩) (by omega) (by omega) ?_
  refine stepPlan hG hy sy ay (hb.trans (hd y).2) (i := 1) (j := #B+1) (c := c)
    (.inl one.ge) (by omega) le_rfl ?_
  refine stepPlan hG hz sz az (hb.trans (hd z).2) (i := 2) (j := #B) (c := 3+#B)
    (.inl two.ge) (by omega) le_rfl ?_
  exact stopPlan le_rfl (by rw [three])


/-- Count internal arcs among vertices of indegree below b. An entering
edge after deleting S makes the bound strict, even for a singleton S. -/
private lemma lowCount (hG : G.IsTournament) (hn : 10 ≤ n) (hV : Fintype.card V = 2*n-2)
    (ht : ∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ G.Adj y x)
    (hb : 3 ≤ b) (hb' : b ≤ 4) (hs : #S ≤ 1) (hd : Disjoint S U)
    (hU : ∀ x ∈ U, #(predS G univ x) < b ∧ ∀ y ∈ S, G.Adj y x) :
    #U + 2 * #S ≤ 2*b-2 := by
  by_cases hp : U.Nonempty
  · have bound (x : V) (hx : x ∈ U) :
        #(predS G U x) + #S ≤ b-1 := by
      obtain ⟨h,e⟩ := hU x hx
      have sub : predS G U x ∪ S ⊆ predS G univ x :=
        union_subset (filter_subset_filter _ (subset_univ _))
          (fun y hy => mem_filter.mpr ⟨mem_univ _,e y hy⟩)
      have := card_le_card sub
      rw [card_union_of_disjoint (hd.symm.mono_left (filter_subset _ _))] at this
      unfold predS at *
      omega
    have small : #U ≤ 2*b-1 := by
      obtain ⟨x,hx,h⟩ := exists_max_image U (fun x => #(predS G U x)) hp
      have le := sum_le_sum h
      rw [sum_const,smul_eq_mul] at le
      have eq := two_mul_sum_inDeg_finset hG U
      unfold predS at le
      have hh : #U * (#U - 1) ≤ #U * (2 * #(predS G U x)) := by
        unfold predS
        nlinarith
      have := Nat.le_of_mul_le_mul_left hh (card_pos.mpr hp)
      have := bound x hx
      omega
    have ne : S ∪ U ≠ univ := by
      intro e
      have := card_union_le S U
      rw [e,card_univ] at this
      omega
    obtain ⟨x,hx,y,ys,yu,e⟩ := ht S hs U hd hp ne
    have lt : #(predS G U x) + #S < b-1 := by
      have sub : insert y (predS G U x ∪ S) ⊆ predS G univ x :=
        insert_subset (mem_filter.mpr ⟨mem_univ _,e⟩)
          (union_subset (filter_subset_filter _ (subset_univ _))
            (fun z hz => mem_filter.mpr ⟨mem_univ _,(hU x hx).2 z hz⟩))
      have hy : y ∉ predS G U x ∪ S := by simp [predS,yu,ys]
      have := card_le_card sub
      rw [card_insert_of_notMem hy,card_union_of_disjoint
        (hd.symm.mono_left (filter_subset _ _))] at this
      have := (hU x hx).1
      unfold predS at *
      omega
    have hh : (∑ z ∈ U, #(predS G U z)) < ∑ _z ∈ U, (b-1-#S) :=
      sum_lt_sum (fun z hz => by have := bound z hz; omega) ⟨x,hx,by omega⟩
    rw [sum_const,smul_eq_mul] at hh
    unfold predS at hh
    have eq := two_mul_sum_inDeg_finset hG U
    have hmul : #U * (#U-1) < #U * (2*(b-1-#S)) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
    omega

private abbrev good (G : Digraph V) [DecidableRel G.Adj] (b : ℕ) (U : Finset V) :=
  U.filter fun v => b ≤ #(predS G univ v)

private lemma pickGood (hG : G.IsTournament) (U : Finset V) (b : ℕ)
    (hp : 0 < #(good G b U)) :
    ∃ v ∈ U, b ≤ #(predS G univ v) ∧
      2 * #(good G b (predS G U v)) < #(good G b U) := by
  obtain ⟨x,hx,h⟩ := greedy hG _ hp
  refine ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,?_⟩
  simpa only [predS,good,filter_filter,and_comm] using h


/-- With three or four inward leaves, choose only centres of sufficient
indegree. Each choice more than halves the remaining eligible set. -/
private lemma manyIn (hG : G.IsTournament) (hn : 10 ≤ n) (hn' : n ≤ 14)
    (hV : Fintype.card V = 2*n-2)
    (ht : ∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ G.Adj y x)
    (hb : 3 ≤ b) (hi : a+b ≤ 4) :
    Plan G n a b ∅ univ 0 (2*(a+b)+2) := by
  have hd := semi hG (by omega) ht
  have out (x : V) : a ≤ #(univ.filter (G.Adj x)) := (by omega : a ≤ 2).trans (hd x).1
  have diff (A : Finset V) : #A ≤ #(good G b A) + (2*b-2) := by
    have bound := lowCount hG hn hV ht hb (by omega) (S := ∅) (U := A \ good G b A)
      (by simp) (by simp) (fun x hx => by
        obtain ⟨h,e⟩ := mem_sdiff.mp hx
        exact ⟨lt_of_not_ge (fun hh => e (mem_filter.mpr ⟨h,hh⟩)),by simp⟩)
    rw [card_sdiff_of_subset (show good G b A ⊆ A from filter_subset _ _)] at bound
    omega
  have lose (A : Finset V) (x : V) (hx : b ≤ #(predS G univ x)) :
      #A ≤ #(good G b A) + #(predS G A x) + (2*b-4) := by
    let C := (A \ good G b A) \ predS G A x
    have all (v : V) (hv : v ∈ C) : #(predS G univ v) < b ∧ G.Adj x v := by
      obtain ⟨h,e⟩ := mem_sdiff.mp hv
      obtain ⟨ha,hg⟩ := mem_sdiff.mp h
      have l := lt_of_not_ge (fun hh => hg (mem_filter.mpr ⟨ha,hh⟩))
      exact ⟨l,(hG.2 x v (by rintro rfl; omega)).mpr
        (fun h => e (mem_filter.mpr ⟨ha,h⟩))⟩
    have bound := lowCount hG hn hV ht hb (by omega) (S := {x}) (U := C)
      (by simp) (disjoint_singleton_left.mpr (fun h => hG.1 x (all x h).2))
      (fun v hv => ⟨(all v hv).1,by simpa using (all v hv).2⟩)
    rw [card_singleton] at bound
    have le : #(A \ good G b A) ≤ #C + #(predS G A x) := by
      refine (card_le_card ?_).trans (card_union_le C (predS G A x))
      intro v hv
      by_cases h : v ∈ predS G A x
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
    rw [card_sdiff_of_subset (show good G b A ⊆ A from filter_subset _ _)] at le
    omega
  have Nv : #(univ : Finset V) = 2*n-2 := card_univ.trans hV
  obtain ⟨x,hx,bx,gx⟩ := pickGood hG univ b (by have := diff univ; omega)
  let U := predS G univ x
  change 2 * #(good G b U) < _ at gx
  change b ≤ #U at bx
  have top := show #(good G b univ) ≤ #(univ : Finset V) from card_filter_le _ _
  have one : #(insert x (∅ : Finset V)) = 1 := by simp
  by_cases first : #U ≤ 2*b+1
  · refine stepPlan hG hx (by simp) (out x) bx (i := 0) (j := #U) (c := 1+#U)
      (.inl (by simp)) (by omega) (by omega) ?_
    exact stopPlan le_rfl (by rw [one])
  obtain ⟨y,hy,by',gy⟩ := pickGood hG U b (by have := diff U; omega)
  let T := predS G U y
  change 2 * #(good G b T) < _ at gy
  have yx : G.Adj y x := (mem_filter.mp hy).2
  have sy : ∀ w ∈ insert x (∅ : Finset V), G.Adj y w := by simp [yx]
  have two : #(insert y (insert x (∅ : Finset V))) = 2 := by simp [ne_of_adj_tourn hG yx]
  have finish (l c : ℕ) (cost : c+(b-l)+(b-(l+1)) ≤ 2*b+2)
      (tail : Plan G n a b (insert y (insert x ∅)) T l c) :
      Plan G n a b ∅ univ 0 (2*(a+b)+2) := by
    refine stepPlan hG hx (by simp) (out x) bx (i := 0) (j := l+1) (c := c+(b-l))
      (.inl (by simp)) (by omega) (by omega) ?_
    exact stepPlan hG hy sy (out y) by' (i := 1) (.inl one.ge) le_rfl (by omega) tail
  by_cases second : #T ≤ 2*b
  · exact finish (#T) (2+#T) (by omega) (stopPlan le_rfl (by rw [two]))
  have dt := diff T
  have tg : #(good G b T) ≤ 5 := by omega
  obtain ⟨z,hz,bz,hz'⟩ : ∃ z ∈ T, b ≤ #(predS G univ z) ∧
      1 ≤ #(predS G T z) ∧ #(good G b (predS G T z)) ≤ 2 := by
    obtain ⟨v,hv,bv,gv⟩ := pickGood hG T b (by omega)
    by_cases pos : 1 ≤ #(predS G T v)
    · exact ⟨v,hv,bv,pos,by omega⟩
    have eq : good G b (T.erase v) = (good G b T).erase v := by
      ext; simp [good,and_assoc]
    have cc : #(good G b (T.erase v)) = #(good G b T)-1 := by
      rw [eq, card_erase_of_mem (mem_filter.mpr ⟨hv,bv⟩)]
    obtain ⟨w,hw,bw,gw⟩ := pickGood hG (T.erase v) b (by omega)
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    have vw := (hG.2 v w hne.symm).mpr (fun h => pos (one_le_card.mpr
      ⟨w,mem_filter.mpr ⟨hw,h⟩⟩))
    refine ⟨w,hw,bw,one_le_card.mpr ⟨v,mem_filter.mpr ⟨hv,vw⟩⟩,?_⟩
    have sub : good G b (predS G T w) ⊆ insert v (good G b (predS G (T.erase v) w)) := by
      intro u hu
      by_cases h : u = v
      · exact mem_insert.mpr (.inl h)
      · obtain ⟨h1,h2⟩ := mem_filter.mp hu
        obtain ⟨h3,h4⟩ := mem_filter.mp h1
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨h,h3⟩,h4⟩,h2⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  let B := predS G T z
  change 1 ≤ #B ∧ #(good G b B) ≤ 2 at hz'
  have zy : G.Adj z y := (mem_filter.mp hz).2
  have zx : G.Adj z x := (mem_filter.mp (mem_filter.mp hz).1).2
  have sz : ∀ w ∈ insert y (insert x (∅ : Finset V)), G.Adj z w := by simp [zy,zx]
  have three : #(insert z (insert y (insert x (∅ : Finset V)))) = 3 := by
    rw [card_insert_of_notMem (by simp [ne_of_adj_tourn hG zy,ne_of_adj_tourn hG zx]),two]
  have db := diff B
  by_cases third : #B ≤ 2*b-1
  · refine finish (#B+1) (3+#B+(b-#B)) (by omega) ?_
    exact stepPlan hG hz sz (out z) bz (i := 2) (c := 3+#B) (j := #B)
      (.inl two.ge) le_rfl (by omega) (stopPlan le_rfl (by rw [three]))
  obtain ⟨w,hw,bw,gw⟩ := pickGood hG B b (by omega)
  let C := predS G B w
  change 2 * #(good G b C) < _ at gw
  have dc := diff C
  have lc := lose B w bw
  change #B ≤ _ + #C + _ at lc
  have wz : G.Adj w z := (mem_filter.mp hw).2
  have wy : G.Adj w y := (mem_filter.mp (mem_filter.mp hw).1).2
  have wx : G.Adj w x := (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
  have sw : ∀ u ∈ insert z (insert y (insert x (∅ : Finset V))), G.Adj w u := by
    simp [wz,wy,wx]
  have four : #(insert w (insert z (insert y (insert x (∅ : Finset V))))) = 4 := by
    rw [card_insert_of_notMem (by simp [ne_of_adj_tourn hG wz,ne_of_adj_tourn hG wy,
      ne_of_adj_tourn hG wx]),three]
  refine finish (#C+2) (4+#C+(b-#C)+(b-(#C+1))) (by omega) ?_
  refine stepPlan hG hz sz (out z) bz (i := 2) (c := 4+#C+(b-#C)) (j := #C+1)
    (.inl two.ge) le_rfl (by omega) ?_
  exact stepPlan hG hw sw (out w) bw (i := 3) (c := 4+#C) (j := #C)
    (.inl three.ge) le_rfl (by omega) (stopPlan le_rfl (by rw [four]))

private lemma getPlan (hG : G.IsTournament) (hn : 10 ≤ n) (hn' : n ≤ 14)
    (hV : Fintype.card V = 2*n-2)
    (ht : ∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ G.Adj y x)
    (lo : 1 ≤ a+b) (hi : a+b ≤ 4) :
    Plan G n a b ∅ univ 0 (2*(a+b)+2) := by
  have hd := semi hG (by omega) ht
  by_cases h : a+b = 1
  · rw [h]
    exact oneLeaf hG hn hn' hV hd h
  by_cases h' : b ≤ 2
  · exact fewIn hG hn hn' hV hd h' (by omega) hi
  exact manyIn hG hn hn' hV ht (by omega) hi

private lemma largeCore {n : ℕ} (hn : 10 ≤ n) (hn' : n ≤ 14)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n)
    (hD : IsOrientedTree D) (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (ht : ∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ G.Adj y x)
    (hc : 5 ≤ n - #(univ.filter fun w => #(univ.filter fun z => D.Adj w z ∨ D.Adj z w) = 1)) :
    Embeds D G := by
  classical
  obtain ⟨T,hT,ho⟩ := hD
  have hdeg (w : W) : #(univ.filter fun z => D.Adj w z ∨ D.Adj z w) = T.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.elim (ho.1 _ _) (fun e => (ho.1 _ _ e).symm), adj_or_rev_orient ho⟩
  simp only [hdeg, ← hW] at hc
  obtain ⟨r,p,L,hl,hu,hr,hp,hrp,hleaf,gate⟩ := branch T hT (by omega) hc
  let P := insert r L
  have hP : #P = #L + 1 := card_insert_of_notMem hr
  have hnL : #L ≤ n - 4 := by
    have hsub : L ⊆ univ.filter fun w => T.degree w = 1 := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _, degree_eq_one_iff_existsUnique_adj.mpr
        ⟨r,(hleaf w hw).1.symm,(hleaf w hw).2⟩⟩
    have := card_le_card hsub
    omega
  have hgate (x : W) (hx : x ∉ P) (y : W) (hy : y ∈ P) (h : T.Adj x y) :
      x = p ∧ y = r := by
    rcases mem_insert.mp hy with rfl | hyl
    · exact ⟨(gate _ h.symm).resolve_right (fun h => hx (mem_insert_of_mem h)), rfl⟩
    · exact (hx (mem_insert.mpr (.inl ((hleaf _ hyl).2 _ h.symm)))).elim
  let F : Digraph V := ⟨fun v w => if D.Adj r p then G.Adj v w else G.Adj w v⟩
  have hF : F.IsTournament := by
    by_cases h : D.Adj r p
    · exact ⟨fun v => by simpa [F,h] using hG.1 v, fun u v huv => by
        simpa [F,h] using hG.2 u v huv⟩
    · exact ⟨fun v => by simpa [F,h] using hG.1 v, fun u v huv => by
        simpa [F,h] using hG.2 v u huv.symm⟩
  have htF : ∀ S : Finset V, #S ≤ 1 → ∀ X, Disjoint S X → X.Nonempty →
      S ∪ X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ S ∧ y ∉ X ∧ F.Adj y x := by
    by_cases h : D.Adj r p
    · simpa [F,h] using ht
    intro S hs X hd hx he
    let Y := (S ∪ X)ᶜ
    have hsy : Disjoint S Y := disjoint_left.mpr fun _ hu hv =>
      mem_compl.mp hv (mem_union_left _ hu)
    have hy : Y.Nonempty := by
      by_contra h
      apply he
      exact eq_univ_of_forall (fun x => by
        by_contra hh
        exact h ⟨x,mem_compl.mpr hh⟩)
    have hne : S ∪ Y ≠ univ := by
      obtain ⟨x,hx⟩ := hx
      intro e
      exact (mem_union.mp (show x ∈ S ∪ Y by rw [e]; simp)).elim
        (fun hh => disjoint_left.mp hd hh hx) (fun hh => mem_compl.mp hh (mem_union_right _ hx))
    obtain ⟨y,hy',x,xs,xy,e⟩ := ht S hs Y hsy hy hne
    have xx := (mem_union.mp (not_not.mp (fun hh => xy (mem_compl.mpr hh)) :
      x ∈ S ∪ X)).resolve_left xs
    exact ⟨x,xx,y,fun h => mem_compl.mp hy' (mem_union_left _ h),
      fun h => mem_compl.mp hy' (mem_union_right _ h),by simpa [F,h] using e⟩
  let a := #(L.filter (D.Adj r))
  let b := #(L.filter fun y => ¬ D.Adj r y)
  have hab : a + b = #L := card_filter_add_card_filter_not (D.Adj r)
  let i := if D.Adj r p then a else b
  let j := if D.Adj r p then b else a
  have hij : i+j = #L := by unfold i j; split <;> omega
  obtain ⟨R,_,_,hR,dom⟩ := getPlan hF hn hn' hV htF (a := i) (b := j) (by omega) (by omega)
  obtain ⟨Z,sub,hZ⟩ := exists_superset_card_eq (show #R ≤ 2 * #P by omega) (by omega)
  refine embeds_of_pendant_reservoir ih D hW ⟨T,hT,ho⟩ G hV hG P
    (by omega) (by omega) p r hp (mem_insert_self _ _)
    (fun x hx y hy => ⟨fun h => hgate x hx y hy (ho.1 _ _ h),
      fun h => hgate x hx y hy (ho.1 _ _ h).symm⟩) Z hZ ?_
  intro x hx Y hY hsize
  obtain ⟨v,hv,hvx,hout,hin⟩ := dom x (mem_univ _) (fun h => hx (sub h))
  have subY := sub.trans hY
  have hi : i ≤ #(Y.filter (F.Adj v)) := by
    rcases hout with e | e
    · exact e.trans (card_le_card (filter_subset_filter _ subY))
    have hh : univ.filter (F.Adj v) ⊆ Y.filter (F.Adj v) ∪ Yᶜ := by
      intro w hw
      by_cases h : w ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp hw).2⟩)
      · exact mem_union_right _ (mem_compl.mpr h)
    have := (card_le_card hh).trans (card_union_le _ _)
    omega
  have hj : j ≤ #(Y.filter fun w => F.Adj w v) :=
    hin.trans (card_le_card (filter_subset_filter _ subY))
  have cap : a ≤ #(Y.filter (G.Adj v)) ∧ b ≤ #(Y.filter fun w => G.Adj w v) := by
    by_cases h : D.Adj r p
    · simpa [i,j,F,h] using And.intro hi hj
    · simpa [i,j,F,h] using And.intro hj hi
  obtain ⟨g,hg,hadj,he⟩ := putStar D ho r L hr hleaf hG Y v (subY hv) cap.1 cap.2
  refine ⟨g,hg,hadj,?_,?_⟩
  · intro h
    have hn := (ho.2 p r hrp.symm).mp h
    rw [he]
    simpa [F,hn] using hvx
  · intro h
    rw [he]
    simpa [F,h] using hvx

end EndStar

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn ih W _ _ D _ hW hD L hL _ h3L hcore hL6 V _ _ G _ hV hG ht _ _ _
  have hsmall : n ≤ 14 := by omega
  have hLeq : L = Finset.univ.filter fun w => (Finset.univ.filter fun z => D.Adj w z ∨ D.Adj z w).card = 1 := by
    ext w; simp [hL]
  rw [hLeq] at hcore
  exact EndStar.largeCore hn hsmall ih D hW hD hV hG ht hcore
