import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

/-!
# Embedding an oriented tree using dominating sets of bounded chromatic number

Credit: @ordinarybob. Addario-Berry, Havet, Linhares Sales, Reed and Thomassé
proved the independent-set version in Theorem 11 of *Oriented trees in
digraphs* (Discrete Mathematics, 2013, doi:10.1016/j.disc.2013.01.011).
If the sets instead use at most q colors, every tree on r+2 vertices embeds
at chromatic number q*r+2. Starting with one arc saves a color for q=2
and gives exactly Burr's threshold.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2

open SimpleGraph OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

private theorem patch_colors {V : Type} (G : SimpleGraph V) (A B : Set V) {q t : ℕ}
    (left : (G.induce B).Colorable q) (right : (G.induce (A \ B)).Colorable t) :
    (G.induce A).Colorable (q+t) := by
  classical
  obtain ⟨c⟩ := left
  obtain ⟨d⟩ := right
  let f (x : A) : Fin q ⊕ Fin t :=
    if hb : x.val ∈ B then Sum.inl (c ⟨x.val,hb⟩) else Sum.inr (d ⟨x.val,x.property,hb⟩)
  have proper : ∀ {x y : A}, (G.induce A).Adj x y → f x ≠ f y := by
    intro x y h
    by_cases hx : x.val ∈ B <;> by_cases hy : y.val ∈ B
    · simpa only [f,dif_pos hx,dif_pos hy,ne_eq,Sum.inl.injEq] using
        (c.valid (show (G.induce B).Adj ⟨x.val,hx⟩ ⟨y.val,hy⟩ from h))
    · simp [f,hx,hy]
    · simp [f,hx,hy]
    · simpa only [f,dif_neg hx,dif_neg hy,ne_eq,Sum.inr.injEq] using
        (d.valid (show (G.induce (A \ B)).Adj ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩ from h))
  let C : (G.induce A).Coloring (Fin q ⊕ Fin t) := Coloring.mk f proper
  simpa using C.colorable

private theorem two_vertices {V W : Type} [Fintype W] (D : Digraph V) (S : Set V)
    (hc : ¬ ((fromRel D.Adj).induce S).Colorable 1)
    (T : Digraph W) (anti : ∀ i j, T.Adj i j → ¬ T.Adj j i) (hw : Fintype.card W = 2) :
    ∃ f : W → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ i j, T.Adj i j → D.Adj (f i) (f j) := by
  classical
  have someEdge : ∃ x y : S, ((fromRel D.Adj).induce S).Adj x y := by
    by_contra! no
    exact hc ⟨Coloring.mk (fun _ => (0 : Fin 1)) (fun {x y} h => (no x y h).elim)⟩
  obtain ⟨x,y,hxy⟩ := someEdge
  have arc : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ D.Adj u v := by
    obtain ⟨hne,hab | hba⟩ := (fromRel_adj D.Adj x.val y.val).mp hxy
    · exact ⟨x,x.property,y,y.property,hne,hab⟩
    · exact ⟨y,y.property,x,x.property,hne.symm,hba⟩
  obtain ⟨u,hus,v,hvs,huv,edge⟩ := arc
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne W
  have all : ∀ i : W, i = a ∨ i = b := by
    have full : ({a,b} : Finset W) = Finset.univ := Finset.eq_univ_of_card _ (by simp [hab,hw])
    intro i
    have hi : i ∈ ({a,b} : Finset W) := full.symm ▸ Finset.mem_univ i
    simpa using hi
  have place (a b : W) (ab : a ≠ b) (all : ∀ i, i = a ∨ i = b) (back : ¬ T.Adj b a) :
      ∃ f : W → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        ∀ i j, T.Adj i j → D.Adj (f i) (f j) := by
    let f := fun i : W => if i = a then u else v
    have fa : f a = u := if_pos rfl
    have fb : f b = v := if_neg ab.symm
    refine ⟨f,?_,?_,?_⟩
    · intro i j he
      rcases all i with rfl | rfl <;> rcases all j with rfl | rfl <;> simp_all
    · intro i
      rcases all i with rfl | rfl <;> simp_all
    · intro i j h
      rcases all i with rfl | rfl <;> rcases all j with rfl | rfl
      · exact (anti _ _ h h).elim
      · simpa only [fa,fb] using edge
      · exact (back h).elim
      · exact (anti _ _ h h).elim
  by_cases fwd : T.Adj a b
  · exact place a b hab all (anti a b fwd)
  · exact place b a hab.symm (fun i => (all i).symm) fwd

/-- Peel one tree leaf at a cost of q colors. The host may have loops or
oppositely directed pairs of arcs. -/
theorem embed_by_domination {V : Type} (D : Digraph V) (q : ℕ)
    (both : ∀ (d : Bool) (A : Set V), ∃ B : Set V, B ⊆ A ∧
      ((fromRel D.Adj).induce B).Colorable q ∧
      ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y) (r : ℕ) :
    ∀ (W : Type) [Fintype W] (T : Digraph W), IsOrientedTree T → Fintype.card W = r+2 →
      ∀ S : Set V, ¬ ((fromRel D.Adj).induce S).Colorable (q*r+1) →
      ∃ f : W → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        ∀ i j, T.Adj i j → D.Adj (f i) (f j) := by
  classical
  induction r with
  | zero =>
    intro W _ T ht hw S hc
    exact two_vertices D S (by simpa using hc) T ht.1 (by simpa using hw)
  | succ r ih =>
    intro W _ T ht hw S hc
    let G := fromRel T.Adj
    let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v,hv⟩ := ht.2.exists_vert_degree_one_of_nontrivial
    obtain ⟨w,hwv,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let L : Set W := ({v} : Set W)ᶜ
    let T' : Digraph L := ⟨fun i j => T.Adj i.val j.val⟩
    have underlying : fromRel T'.Adj = G.induce L := by
      ext i j
      change (i ≠ j ∧ (T.Adj i.val j.val ∨ T.Adj j.val i.val)) ↔
        (i.val ≠ j.val ∧ (T.Adj i.val j.val ∨ T.Adj j.val i.val))
      simp [Subtype.ext_iff]
    have tree' : IsOrientedTree T' := by
      refine ⟨fun a b => ht.1 a.val b.val,?_⟩
      rw [underlying]
      exact ⟨ht.2.connected.induce_compl_singleton_of_degree_eq_one hv,ht.2.isAcyclic.induce L⟩
    have size' : Fintype.card L = r+2 := by
      rw [show Fintype.card L = Fintype.card W - Fintype.card ({v} : Set W) from
        Fintype.card_compl_set ({v} : Set W)]
      simp [hw]
    obtain ⟨B,_,col,dom⟩ : ∃ B : Set V, B ⊆ S ∧ ((fromRel D.Adj).induce B).Colorable q ∧
        ∀ x ∈ S \ B, ∃ y ∈ B, (T.Adj v w → D.Adj y x) ∧ (T.Adj w v → D.Adj x y) := by
      by_cases forward : T.Adj v w
      · obtain ⟨B,sub,c,hit⟩ := both true S
        refine ⟨B,sub,c,?_⟩
        intro x hx
        obtain ⟨y,hy,hyx⟩ := hit x hx
        exact ⟨y,hy,fun _ => hyx,fun h => (ht.1 v w forward h).elim⟩
      · obtain ⟨B,sub,c,hit⟩ := both false S
        refine ⟨B,sub,c,?_⟩
        intro x hx
        obtain ⟨y,hy,hxy⟩ := hit x hx
        exact ⟨y,hy,fun h => (forward h).elim,fun _ => hxy⟩
    have remain : ¬ ((fromRel D.Adj).induce (S \ B)).Colorable (q*r+1) := by
      intro c
      apply hc
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        patch_colors (fromRel D.Adj) S B col c
    obtain ⟨f,inj,inside,pres⟩ := ih L T' tree' size' (S \ B) remain
    have wne : w ≠ v := hwv.ne.symm
    let parent : L := ⟨w,wne⟩
    obtain ⟨y,hy,toward,away⟩ := dom (f parent) (inside parent)
    let g (i : W) := if hi : i = v then y else f ⟨i,hi⟩
    have leaf : g v = y := dif_pos rfl
    have old (i : W) (hi : i ≠ v) : g i = f ⟨i,hi⟩ := dif_neg hi
    refine ⟨g,?_,?_,?_⟩
    · intro i j he
      by_cases hi : i = v <;> by_cases hj : j = v
      · exact hi.trans hj.symm
      · rw [hi,leaf,old j hj] at he
        exact ((inside ⟨j,hj⟩).2 (he ▸ hy)).elim
      · rw [hj,leaf,old i hi] at he
        exact ((inside ⟨i,hi⟩).2 (he.symm ▸ hy)).elim
      · rw [old i hi,old j hj] at he
        exact congrArg Subtype.val (inj he)
    · intro i
      by_cases hi : i = v
      · rw [hi,leaf]
        exact ‹B ⊆ S› hy
      · rw [old i hi]
        exact (inside ⟨i,hi⟩).1
    · intro i j h
      have ne : i ≠ j := fun eq => ht.1 i j h (eq ▸ h)
      by_cases hi : i = v
      · subst i
        have eq : j = w := unique j ((fromRel_adj T.Adj v j).mpr ⟨ne,.inl h⟩)
        subst j
        rw [leaf,old w wne]
        exact toward h
      by_cases hj : j = v
      · subst j
        have eq : i = w := unique i ((fromRel_adj T.Adj v i).mpr ⟨ne.symm,.inr h⟩)
        subst i
        rw [old w wne,leaf]
        exact away h
      rw [old i hi,old j hj]
      exact pres ⟨i,hi⟩ ⟨j,hj⟩ h

/-- A tree of order r+2 is present at chromatic threshold q*r+2 under the
two hereditary domination conditions. -/
theorem chromatic_embedding {V W : Type} [Fintype W] (D : Digraph V) (T : Digraph W)
    (ht : IsOrientedTree T) (q r : ℕ) (size : Fintype.card W = r+2)
    (both : ∀ (d : Bool) (A : Set V), ∃ B : Set V, B ⊆ A ∧
      ((fromRel D.Adj).induce B).Colorable q ∧
      ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y)
    (bound : ((q*r+2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have uncolorable : ¬ ((fromRel D.Adj).induce Set.univ).Colorable (q*r+1) := by
    rintro ⟨c⟩
    let full : (fromRel D.Adj).Coloring (Fin (q*r+1)) :=
      Coloring.mk (fun v => c ⟨v,Set.mem_univ v⟩) (fun {_ _} h => c.valid h)
    have upper : (fromRel D.Adj).chromaticNumber ≤ ((q*r+1 : ℕ) : ℕ∞) :=
      (show (fromRel D.Adj).Colorable (q*r+1) from ⟨full⟩).chromaticNumber_le
    have impossible := bound.trans upper
    exact (show ¬ q*r+2 ≤ q*r+1 by omega) (by exact_mod_cast impossible)
  obtain ⟨f,inj,_,arcs⟩ := embed_by_domination D q both r W T ht size Set.univ uncolorable
  exact ⟨f,inj,arcs⟩

/-- Exactly one direction has a two-colorable dominating set in every induced subdigraph. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val+1) →
      (∃ d : Bool, (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y) ∧
        ¬ (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if !d then D.Adj y x else D.Adj x y)) →
      ContainsSubdigraph D T

/-- Each direction fails on some induced subdigraph, possibly on different vertex sets. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val+1) →
      (∀ d : Bool, ¬ (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y)) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H2 := by
  intro one neither k hk V _ D bound T ht path
  classical
  let good (d : Bool) : Prop := ∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y
  by_cases out : good true
  · by_cases inn : good false
    · apply chromatic_embedding D T ht 2 (k-2)
      · simp; omega
      · intro d; cases d <;> assumption
      · simpa only [show 2*(k-2)+2 = 2*k-2 by omega] using bound
    · exact one k hk V D bound T ht path ⟨true,out,inn⟩
  · by_cases inn : good false
    · exact one k hk V D bound T ht path ⟨false,inn,out⟩
    · apply neither k hk V D bound T ht path
      intro d; cases d <;> assumption

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2
