import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1

/-!
A directed path on three vertices can be found inside the vertices of
outdegree at least k - 2. Indeed, the remaining vertices cost at most
2k - 5 colors, and a directed graph without such a path is bipartite.

This handles arbitrary outward leaf sets on a three-vertex directed
spine. Reserve one leaf at its last vertex. When placing that leaf,
both its parent and its grandparent are unavailable as outneighbors,
so the final step still has a free choice.

More generally the same argument extends a partial embedding of any
internal tree with this degree bound. The two remaining cases concern
outward trees whose internal vertices form a chain or contain a fork.
-/

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

open scoped Classical

variable {V : Type} [Fintype V] {k : ℕ}

private lemma highPath (A : V → V → Prop) (ha : ∀ x y, A x y → ¬ A y x)
    (hk : 3 ≤ k) (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ x y z, A x y ∧ A y z ∧
      k-2 ≤ (univ.filter (A x)).card ∧ k-2 ≤ (univ.filter (A y)).card ∧
      k-2 ≤ (univ.filter (A z)).card := by
  let G := fromRel A
  let high (x : V) := k-2 ≤ (univ.filter (A x)).card
  let low := univ.filter fun x => ¬ high x
  let p := 2*(k-3)+1
  have hp : 0 < p := Nat.succ_pos _
  have sparse : ∀ U ⊆ low, U.Nonempty → ∃ x ∈ U,
      (U.filter (G.Adj x)).card < (univ : Finset (Fin p)).card := by
    intro U sub ne
    by_contra! bad
    have bound (x : V) (hx : x ∈ U) : (U.filter (A x)).card ≤ k-3 := by
      have hl : ¬ high x := (mem_filter.mp (sub hx)).2
      unfold high at hl
      exact le_trans (card_le_card (filter_subset_filter (A x) (subset_univ U))) (by omega)
    have hi := card_nsmul_le_sum U (fun x => (U.filter (G.Adj x)).card) _ bad
    have lo := sum_le_sum bound
    have d := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ha U
    change ∑ x ∈ U, (U.filter (G.Adj x)).card =
      2 * ∑ x ∈ U, (U.filter (A x)).card at d
    simp only [card_univ, Fintype.card_fin, smul_eq_mul, sum_const, p] at hi lo
    nlinarith [card_pos.mpr ne]
  obtain ⟨c, -, proper⟩ := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor G hp
    (fun _ => univ) low sparse
  by_contra noPath
  let receives (x : V) := ∃ w, high w ∧ A w x
  let f (x : V) : ℕ := if high x then (if receives x then p+1 else p) else (c x).val
  have hf (x : V) : f x < p+2 := by
    unfold f
    split_ifs <;> omega
  have sep (x y : V) (h : A x y) : f x ≠ f y := by
    have hne : x ≠ y := by rintro rfl; exact ha x x h h
    by_cases hx : high x <;> by_cases hy : high y
    · have rx : ¬ receives x := by
        rintro ⟨w, hw, hwx⟩
        exact noPath ⟨w,x,y,hwx,h,hw,hx,hy⟩
      have ry : receives y := ⟨x,hx,h⟩
      simp [f,hx,hy,rx,ry]
    · simp only [f, if_pos hx, if_neg hy]
      split <;> omega
    · simp only [f, if_neg hx, if_pos hy]
      split <;> omega
    · have hc := proper x (mem_filter.mpr ⟨mem_univ _,hx⟩) y
        (mem_filter.mpr ⟨mem_univ _,hy⟩) ⟨hne,Or.inl h⟩
      simp only [f, if_neg hx, if_neg hy]
      exact fun e => hc (Fin.ext e)
  have col : G.Colorable (p+2) := by
    refine ⟨Coloring.mk (fun x => ⟨f x,hf x⟩) ?_⟩
    intro x y h e
    have hh : x ≠ y ∧ (A x y ∨ A y x) := h
    rcases hh.2 with h | h
    · exact sep x y h (congrArg Fin.val e)
    · exact sep y x h (congrArg Fin.val e.symm)
  have b := hχ.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ p+2 := by exact_mod_cast b
  unfold p at this
  omega

/-- A partial embedding with all remaining vertices pendant. Only parents
of pending leaves need a degree bound. One such parent has an incoming
arc from inside the partial embedding. -/
private def Prepared (A : V → V → Prop) (T : Digraph (Fin k)) : Prop :=
  ∃ (S : Finset (Fin k)) (g : Fin k → V) (p : Fin k → Fin k),
    Set.InjOn g (S : Set (Fin k)) ∧
    (∀ i j, T.Adj i j → i ∈ S ∧
      ((j ∈ S ∧ A (g i) (g j)) ∨ (j ∉ S ∧ p j = i))) ∧
    (∀ j ∉ S, p j ∈ S ∧ k-2 ≤ (univ.filter (A (g (p j)))).card) ∧
    ∃ y ∉ S, ∃ b ∈ S, A (g b) (g (p y))

private lemma extend (A : V → V → Prop) (ha : ∀ x y, A x y → ¬ A y x)
    (T : Digraph (Fin k)) (h : Prepared A T) : ContainsSubdigraph ⟨A⟩ T := by
  obtain ⟨S,g,p,inj,edges,par,y,hy,b,hb,hbpy⟩ := h
  let good (U : Finset (Fin k)) := S ⊆ U ∧ (y ∈ U → ∀ j, j ∈ U) ∧ ∃ f : Fin k → V,
    Set.InjOn f (U : Set (Fin k)) ∧ (∀ i ∈ S, f i = g i) ∧
    ∀ j ∈ U, j ∉ S → A (g (p j)) (f j)
  have start : good S := ⟨Subset.rfl,fun h => (hy h).elim,g,inj,fun _ _ => rfl,fun _ hj nh => (nh hj).elim⟩
  obtain ⟨U,hu,maximal⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨sub,last,f,hf,fixg,live⟩ := (mem_filter.mp hu).2
  by_cases full : ∀ j, j ∈ U
  · refine ⟨f,fun i j e => hf (full i) (full j) e,?_⟩
    intro i j hij
    obtain ⟨hi,h⟩ := edges i j hij
    change A (f i) (f j)
    rw [fixg i hi]
    rcases h with ⟨hj,h⟩ | ⟨hj,rfl⟩
    · rwa [fixg j hj]
    · exact live j (full j) hj
  push Not at full
  have choose : ∃ j ∉ U, (j = y → ∀ i, i ∈ insert j U) ∧ (j = y ∨ U.card ≤ k-2) := by
    have ny : y ∉ U := fun h => full.elim fun j hj => hj (last h j)
    by_cases h : ∃ j ∉ U, j ≠ y
    · obtain ⟨j,hj,ne⟩ := h
      have c := card_lt_univ_of_notMem (s := insert j U)
        (show y ∉ insert j U by simp [ny,ne.symm])
      rw [Fintype.card_fin, card_insert_of_notMem hj] at c
      exact ⟨j,hj,fun e => (ne e).elim,Or.inr (by omega)⟩
    · refine ⟨y,ny,fun _ i => ?_,Or.inl rfl⟩
      by_cases hi : i ∈ U
      · exact mem_insert_of_mem hi
      · exact mem_insert.mpr (Or.inl (by by_contra hn; exact h ⟨i,hi,hn⟩))
  obtain ⟨j,hj,donej,bound⟩ := choose
  have jS : j ∉ S := fun h => hj (sub h)
  obtain ⟨hp,deg⟩ := par j jS
  let N := univ.filter (A (g (p j)))
  have miss : g (p j) ∉ N := fun h => ha _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
  have used (i : Fin k) (hi : i ∈ S) : g i ∈ U.image f :=
    mem_image.mpr ⟨i,sub hi,fixg i hi⟩
  have free : ∃ v ∈ N, v ∉ U.image f := by
    by_contra! h
    have contain : insert (g (p j)) N ⊆ U.image f := insert_subset (used _ hp) h
    have cu := card_lt_univ_of_notMem hj
    rw [Fintype.card_fin] at cu
    change k-2 ≤ N.card at deg
    rcases bound with rfl | sm
    · have ne : g b ≠ g (p j) := by
        intro e
        rw [e] at hbpy
        exact ha _ _ hbpy hbpy
      have nb : g b ∉ N := fun hv => ha _ _ hbpy (mem_filter.mp hv).2
      have num := (card_le_card (insert_subset (used b hb) contain)).trans card_image_le
      rw [card_insert_of_notMem (by simp [ne,nb]),card_insert_of_notMem miss] at num
      omega
    · have num := (card_le_card contain).trans card_image_le
      rw [card_insert_of_notMem miss] at num
      omega
  obtain ⟨v,hv,fresh⟩ := free
  let F (i : Fin k) := if i = j then v else f i
  have off (i : Fin k) (hi : i ∈ U) : i ≠ j := by rintro rfl; contradiction
  have sep (i : Fin k) (hi : i ∈ U) : f i ≠ v :=
    fun e => fresh (mem_image.mpr ⟨i,hi,e⟩)
  have more : good (insert j U) := by
    refine ⟨sub.trans (subset_insert _ _),?_,F,?_,?_,?_⟩
    · intro hy'
      rcases mem_insert.mp hy' with e | hy'
      · exact donej e.symm
      · exact fun i => mem_insert_of_mem (last hy' i)
    · intro a ha' d hd e
      rcases mem_insert.mp ha' with rfl | haU <;> rcases mem_insert.mp hd with rfl | hdU
      · rfl
      · simp [F,off d hdU,(sep d hdU).symm] at e
      · simp [F,off a haU,sep a haU] at e
      · exact hf haU hdU (by simpa [F,off a haU,off d hdU] using e)
    · intro i hi
      simp [F,off i (sub hi),fixg i hi]
    · intro i hi hS
      rcases mem_insert.mp hi with rfl | hi
      · simpa [F] using (mem_filter.mp hv).2
      · simpa [F,off i hi] using live i hi hS
  have bad := maximal _ (mem_filter.mpr ⟨mem_univ _,more⟩)
  rw [card_insert_of_notMem hj] at bad
  omega

/-- All arcs lie on the three-vertex spine or go from it to leaves.
The last vertex has a designated leaf. -/
private def ThreeSpine (T : Digraph (Fin k)) : Prop :=
  ∃ (a b c y : Fin k) (p : Fin k → Fin k),
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ y ∉ ({a,b,c} : Finset _) ∧ p y = c ∧
    (∀ j, p j ∈ ({a,b,c} : Finset _)) ∧
    ∀ i j, T.Adj i j → (i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨
      (j ∉ ({a,b,c} : Finset _) ∧ p j = i)

private lemma prepareSpine (A : V → V → Prop) (ha : ∀ x y, A x y → ¬ A y x)
    (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (T : Digraph (Fin k)) (h : ThreeSpine T) : Prepared A T := by
  obtain ⟨a,b,c,y,p,ab,ac,bc,hy,py,parents,edges⟩ := h
  have hk : 3 ≤ k := by
    have hh := card_le_univ ({a,b,c} : Finset (Fin k))
    simpa [ab,ac,bc] using hh
  obtain ⟨u,v,w,uv,vw,du,dv,dw⟩ := highPath A ha hk hχ
  have ne {i j} (e : A i j) : i ≠ j := by rintro rfl; exact ha i i e e
  have uw : u ≠ w := by rintro rfl; exact ha _ _ uv vw
  let g (i : Fin k) := if i = a then u else if i = b then v else w
  have ga : g a = u := by simp [g]
  have gb : g b = v := by simp [g,ab.symm]
  have gc : g c = w := by simp [g,ac.symm,bc.symm]
  refine ⟨{a,b,c},g,p,?_,?_,?_,y,hy,b,by simp,by rwa [py,gb,gc]⟩
  · intro i hi j hj e
    simp only [mem_coe, mem_insert, mem_singleton] at hi hj
    have huv := ne uv
    have hvw := ne vw
    grind
  · intro i j hij
    rcases edges i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hj,rfl⟩
    · exact ⟨by simp,Or.inl ⟨by simp,by rwa [ga,gb]⟩⟩
    · exact ⟨by simp,Or.inl ⟨by simp,by rwa [gb,gc]⟩⟩
    · exact ⟨parents j,Or.inr ⟨hj,rfl⟩⟩
  · intro j _
    refine ⟨parents j,?_⟩
    have e := parents j
    simp only [mem_insert,mem_singleton] at e
    rcases e with e | e | e
    · rwa [e,ga]
    · rwa [e,gb]
    · rwa [e,gc]

/-- Vertices with at least one child. -/
private noncomputable def internal (T : Digraph (Fin k)) : Finset (Fin k) :=
  univ.filter (fun i => ∃ j, T.Adj i j)

/-- Two children of the same vertex both have children of their own. -/
private def Branch (T : Digraph (Fin k)) : Prop :=
  ∃ a b c, b ≠ c ∧ T.Adj a b ∧ T.Adj a c ∧ b ∈ internal T ∧ c ∈ internal T

/-- Possible images of a leaf, excluding the images already used. -/
private noncomputable def choices (A : V → V → Prop) (T : Digraph (Fin k)) (g : Fin k → V)
    (j : ↥((internal T)ᶜ : Finset (Fin k))) : Finset V :=
  univ.filter fun v => v ∉ (internal T).image g ∧ ∀ i, T.Adj i j.val → A (g i) v

/-- Embed just the internal vertices, with enough room for each set of leaves. -/
private def Expands (A : V → V → Prop) (T : Digraph (Fin k)) : Prop :=
  ∃ g : Fin k → V, Set.InjOn g (internal T : Set (Fin k)) ∧
    (∀ i j, T.Adj i j → j ∈ internal T → A (g i) (g j)) ∧
    ∀ L : Finset ↥((internal T)ᶜ : Finset (Fin k)), L.card ≤ (L.biUnion (choices A T g)).card

private lemma complete (A : V → V → Prop) (T : Digraph (Fin k)) (h : Expands A T) :
    ContainsSubdigraph ⟨A⟩ T := by
  obtain ⟨g,inj,arcs,room⟩ := h
  obtain ⟨f,hf,allowed⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (choices A T g)).mp room
  let F (j : Fin k) := if hj : j ∈ internal T then g j else f ⟨j,mem_compl.mpr hj⟩
  have sep (i : Fin k) (hi : i ∈ internal T) (j : ↥((internal T)ᶜ : Finset (Fin k))) : g i ≠ f j :=
    fun e => (mem_filter.mp (allowed j)).2.1 (mem_image.mpr ⟨i,hi,e⟩)
  refine ⟨F,?_,?_⟩
  · intro i j e
    by_cases hi : i ∈ internal T <;> by_cases hj : j ∈ internal T
    · exact inj hi hj (by simpa [F,hi,hj] using e)
    · exact (sep i hi ⟨j,mem_compl.mpr hj⟩ (by simpa [F,hi,hj] using e)).elim
    · exact (sep j hj ⟨i,mem_compl.mpr hi⟩ (by simpa [F,hi,hj] using e.symm)).elim
    · simp only [F,dif_neg hi,dif_neg hj] at e
      exact congrArg Subtype.val (hf e)
  · intro i j hij
    have hi : i ∈ internal T := mem_filter.mpr ⟨mem_univ _,j,hij⟩
    change A (F i) (F j)
    by_cases hj : j ∈ internal T
    · simpa [F,hi,hj] using arcs i j hij hj
    · simp only [F,dif_pos hi,dif_neg hj]
      exact (mem_filter.mp (allowed ⟨j,mem_compl.mpr hj⟩)).2.2 i hij

/-- The internal vertices form a directed chain. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ ThreeSpine T → ¬ Prepared A T → ¬ Branch T → Expands A T

/-- The internal vertices contain a fork. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) →
      ¬ ThreeSpine T → ¬ Prepared A T → Branch T → Expands A T

lemma outward (chain : H1) (branch : H2) (hk : 2 ≤ k) (D : Digraph V)
    (hχ : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (hr : ∃ r, ∀ v, Relation.ReflTransGen T.Adj r v) : ContainsSubdigraph D T := by
  -- Keep one direction on each edge, breaking ties by a fixed ordering.
  let e := Fintype.equivFin V
  let A (x y : V) := D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → e x < e y)
  have ha : ∀ x y, A x y → ¬ A y x := by
    intro x y xy yx
    exact (asymm (xy.2.2 yx.1)) (yx.2.2 xy.1)
  have same : fromRel A = fromRel D.Adj := by
    ext x y
    simp only [fromRel_adj,A]
    constructor
    · rintro ⟨ne,h | h⟩
      · exact ⟨ne,Or.inl h.1⟩
      · exact ⟨ne,Or.inr h.1⟩
    · rintro ⟨ne,h⟩
      refine ⟨ne,?_⟩
      by_cases xy : D.Adj x y
      · by_cases yx : D.Adj y x
        · rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | gt
          · exact Or.inl ⟨xy,ne,fun _ => lt⟩
          · exact Or.inr ⟨yx,ne.symm,fun _ => gt⟩
        · exact Or.inl ⟨xy,ne,fun r => (yx r).elim⟩
      · exact Or.inr ⟨h.resolve_left xy,ne.symm,fun r => (xy r).elim⟩
  rw [← same] at hχ
  have embedded : ContainsSubdigraph ⟨A⟩ T := by
    by_cases hp : Prepared A T
    · exact extend A ha T hp
    have hs : ¬ ThreeSpine T := fun s => hp (prepareSpine A ha hχ T s)
    apply complete
    by_cases b : Branch T
    · exact branch k hk V A ha hχ T ht hr hs hp b
    · exact chain k hk V A ha hχ T ht hr hs hp b
  obtain ⟨f,hf,h⟩ := embedded
  exact ⟨f,hf,fun x y xy => (show A (f x) (f y) from h x y xy).1⟩

private lemma reverseGraph {X : Type} (R : X → X → Prop) :
    fromRel (Function.swap R) = fromRel R := by
  ext x y
  simp [fromRel_adj,Function.swap,or_comm]

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.H1 := by
  intro chain branch k hk V _ D hχ T ht _ harb _
  rcases harb with hr | ⟨r,hr⟩
  · exact outward chain branch hk D hχ T ht hr
  · let D' : Digraph V := ⟨Function.swap D.Adj⟩
    let T' : Digraph (Fin k) := ⟨Function.swap T.Adj⟩
    have ht' : IsOrientedTree T' := by
      refine ⟨fun i j => ht.1 j i,?_⟩
      change (fromRel (Function.swap T.Adj)).IsTree
      rw [reverseGraph]
      exact ht.2
    have hr' : ∃ a, ∀ v, Relation.ReflTransGen T'.Adj a v :=
      ⟨r,fun v => Relation.ReflTransGen.swap (r := T.Adj) r v (hr v)⟩
    rw [← reverseGraph D.Adj] at hχ
    obtain ⟨f,hf,h⟩ := outward chain branch hk D' hχ T' ht' hr'
    exact ⟨f,hf,fun i j ij => h j i ij⟩

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
