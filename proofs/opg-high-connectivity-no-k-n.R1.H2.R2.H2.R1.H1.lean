import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H2_R2_H2_R1

/-!
A qualitative treewidth duality argument. For background on the exact
Seymour--Thomas duality see Mazoit, https://arxiv.org/abs/1309.2266.
We only need a loose threshold. Hit connected sets containing a strict
majority of the old boundary, then add a pivot for strict progress.
The induction keeps a single old bag for each connected region.
The connectivity and bramble predicates follow the parent reduction
by @zxcipo753. This file proves the bound directly.
-/

open Finset SimpleGraph
open scoped Classical
namespace LooseWidth
variable {V : Type} {G : SimpleGraph V} {b : ℕ}

def Built (w : ℕ) (F : Finset (Finset V)) : Prop :=
  ∃ (n : ℕ) (f : ℕ → Finset V), 0 < n ∧
  (∀ X, X ∈ F ↔ ∃ i < n, f i = X) ∧ (∀ i < n, (f i).card ≤ w) ∧
  ∀ i < n, 0 < i → ∃ j < i, ∀ k < i, ∀ v ∈ f i, v ∈ f k → v ∈ f j

lemma grow {B C : Finset V} {F : Finset (Finset V)}
    (h : Built b F) (sz : C.card ≤ b) (hb : B ∈ F)
    (link : ∀ X ∈ F, ∀ v ∈ C, v ∈ X → v ∈ B) : Built b (insert C F) := by
  obtain ⟨n,f,hn,ran,s,p⟩ := h
  obtain ⟨j,hj,rfl⟩ := (ran B).mp hb
  let g := fun i => if i = n then C else f i
  have old {i} (hi : i < n) : g i = f i := if_neg hi.ne
  have last : g n = C := if_pos rfl
  refine ⟨n+1,g,by omega,?_,?_,?_⟩
  · intro X
    rw [mem_insert,ran]
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨n,by omega,last⟩
      · exact ⟨i,by omega,old hi⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases e : i = n
      · exact .inl (e ▸ last : g i = C)
      · exact .inr ⟨i,by omega,(old (by omega : i < n)).symm⟩
  · intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | l
    · rwa [last]
    · rw [old l]; exact s i l
  · intro i hi pos
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | l
    · refine ⟨j,hj,?_⟩
      intro k hk
      rw [last,old hk,old hj]
      exact link _ ((ran _).mpr ⟨k,hk,rfl⟩)
    · obtain ⟨a,ha,hh⟩ := p i l pos
      refine ⟨a,ha,?_⟩
      intro k hk
      rw [old l,old (hk.trans l),old (ha.trans l)]
      exact hh k hk

theorem realize {F : Finset (Finset V)} (h : Built b F)
    (full : ∀ v, ∃ X ∈ F, v ∈ X) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset V),
    T.IsTree ∧ (∀ i, (bag i).card ≤ b) ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧ ∀ X ∈ F, ∃ i, bag i = X := by
  obtain ⟨n,f,hn,ran,s,p⟩ := h
  let bag : Fin n → Finset V := fun i => f i
  have q (i : Fin n) : ∃ j : Fin n, 0 < i.val →
      j < i ∧ ∀ k < i, ∀ v ∈ bag i, v ∈ bag k → v ∈ bag j := by
    by_cases hi : 0 < i.val
    · obtain ⟨j,hj,h⟩ := p _ i.isLt hi
      exact ⟨⟨j,hj.trans i.isLt⟩,fun _ => ⟨hj,fun k => h k⟩⟩
    · exact ⟨i,fun e => (hi e).elim⟩
  choose par hp using q
  let T : SimpleGraph (Fin n) := fromRel fun i j => 0 < i.val ∧ j = par i
  have adj (i : Fin n) (hi : 0 < i.val) : T.Adj i (par i) :=
    ⟨(hp i hi).1.ne',Or.inl ⟨hi,rfl⟩⟩
  let z : Fin n := ⟨0,hn⟩
  have conn : T.Connected := by
    have r (i : Fin n) : T.Reachable i z := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        by_cases hi : 0 < i.val
        · exact (adj i hi).reachable.trans (ih _ (hp i hi).1)
        · have e : i = z := Fin.ext (by change i.val = 0;omega)
          rw [e]
    let : Nonempty (Fin n) := ⟨z⟩
    exact ⟨fun i j => (r i).trans (r j).symm⟩
  refine ⟨n,T,bag,?_,fun i => s _ i.isLt,?_,?_⟩
  · apply isTree_iff_connected_and_card.mpr
    refine ⟨conn,le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
    let L := (univ.erase z).image (fun i => s(i,par i))
    have sub : T.edgeFinset ⊆ L := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ i j =>
        rw [mem_edgeFinset,mem_edgeSet] at he
        rcases he.2 with ⟨hi,rfl⟩ | ⟨hj,rfl⟩
        · exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun e => hi.ne (congrArg Fin.val e.symm),mem_univ _⟩,rfl⟩
        · exact mem_image.mpr ⟨j,mem_erase.mpr ⟨fun e => hj.ne (congrArg Fin.val e.symm),mem_univ _⟩,Sym2.eq_swap⟩
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_fin]
    have m := (card_le_card sub).trans (card_image_le (s:=univ.erase z) (f:=fun i => s(i,par i)))
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at m
    omega
  · intro v
    obtain ⟨X,hX,hv⟩ := full v
    obtain ⟨u,hu,rfl⟩ := (ran X).mp hX
    let S := {i | v ∈ bag i}
    have ne : Nonempty S := ⟨⟨⟨u,hu⟩,hv⟩⟩
    let a : S := Finite.exists_min (fun i : S => i.val) |>.choose
    have lo (i : S) : a.val ≤ i.val := (Finite.exists_min (fun i : S => i.val)).choose_spec i
    have r (i : S) : (T.induce S).Reachable i a := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        rcases (lo i).eq_or_lt with e | lt
        · rw [Subtype.ext e]
        have pos : 0 < i.val.val := Nat.zero_lt_of_lt lt
        let j : S := ⟨par i,(hp i pos).2 a lt v i.property a.property⟩
        have e : (T.induce S).Adj i j := adj i pos
        exact e.reachable.trans (ih j (hp i pos).1)
    change (T.induce S).Connected
    exact ⟨fun i j => (r i).trans (r j).symm⟩
  · intro X hX
    obtain ⟨u,hu,rfl⟩ := (ran X).mp hX
    exact ⟨⟨u,hu⟩,rfl⟩
end LooseWidth

open Finset SimpleGraph
open scoped Classical
namespace LooseWidth
variable {V : Type} {G : SimpleGraph V} {b : ℕ}

def Joined (G : SimpleGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∀ P : V → Prop, (∃ x ∈ X, P x) →
    (∀ x ∈ X, P x → ∀ y ∈ X, G.Adj x y → P y) → ∀ x ∈ X, P x

noncomputable def rim (G : SimpleGraph V) (B X : Finset V) :=
  B.filter fun y => ∃ x ∈ X, G.Adj x y

lemma inside (B X : Finset V) : rim G B X ⊆ B := filter_subset _ _

lemma expand {X : Finset V} (h : Joined G X) (B : Finset V) :
    Joined G (X ∪ rim G B X) := by
  refine ⟨h.1.mono subset_union_left,?_⟩
  intro P he step
  have init : ∃ x ∈ X, P x := by
    obtain ⟨y,hy,py⟩ := he
    rcases mem_union.mp hy with l|r
    · exact ⟨y,l,py⟩
    obtain ⟨x,hx,a⟩ := (mem_filter.mp r).2
    exact ⟨x,hx,step y hy py x (mem_union_left _ hx) a.symm⟩
  have z := h.2 P init (fun x hx px y hy => step x (mem_union_left _ hx) px y (mem_union_left _ hy))
  intro y hy
  rcases mem_union.mp hy with l|r
  · exact z y l
  obtain ⟨x,hx,a⟩ := (mem_filter.mp r).2
  exact step x (mem_union_left _ hx) (z x hx) y hy a

def Large (G : SimpleGraph V) (b : ℕ) : Prop :=
   ∃ B : Finset (Finset V), ((∀ X ∈ B, Joined G X) ∧
     ∀ X ∈ B, ∀ Y ∈ B, ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ G.Adj x y) ∧
     ∀ S : Finset V, (∀ X ∈ B, ∃ v ∈ S, v ∈ X) → b ≤ S.card

theorem balance [Fintype V] (small : ¬Large G b) (A : Finset V) (ha : A.card ≤ 2*b) :
    ∃ Z : Finset V, Z.card < b ∧
      ∀ X, Joined G X → Disjoint X Z → (rim G (A \ Z) X).card ≤ b := by
  let B := (univ : Finset (Finset V)).filter fun X => Joined G X ∧ b < (X ∩ A).card
  have pair : ∀ X ∈ B, ∀ Y ∈ B, ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ G.Adj x y := by
    intro X hx Y hy
    have r := (mem_filter.mp hx).2.2
    have s := (mem_filter.mp hy).2.2
    have e : ¬ Disjoint (X ∩ A) (Y ∩ A) := by
      intro hd
      have m := card_le_card (union_subset (inter_subset_right (s₁:=X) (s₂:=A)) (inter_subset_right (s₁:=Y) (s₂:=A)))
      rw [card_union_of_disjoint hd] at m
      omega
    obtain ⟨x,hx',hy'⟩ := not_disjoint_iff.mp e
    exact ⟨x,(mem_inter.mp hx').1,x,(mem_inter.mp hy').1,.inl rfl⟩
  have bad : ¬∀ S : Finset V, (∀ X ∈ B, ∃ v ∈ S, v ∈ X) → b ≤ S.card :=
    fun h => small ⟨B,⟨fun X hx => (mem_filter.mp hx).2.1,pair⟩,h⟩
  push Not at bad
  obtain ⟨Z,hZ,sz⟩ := bad
  refine ⟨Z,sz,?_⟩
  intro X hx hd
  by_contra! h
  have incl : rim G (A \ Z) X ⊆ (X ∪ rim G (A \ Z) X) ∩ A :=
    subset_inter subset_union_right (Subset.trans (inside _ _) sdiff_subset)
  obtain ⟨x,hz,hx'⟩ := hZ _ (mem_filter.mpr ⟨mem_univ _,expand hx (A \ Z),h.trans_le (card_le_card incl)⟩)
  rcases mem_union.mp hx' with l | r
  · exact disjoint_left.mp hd l hz
  · exact (mem_sdiff.mp (inside _ _ r)).2 hz
end LooseWidth

open Finset SimpleGraph
open scoped Classical
namespace LooseWidth
variable {V : Type} {G : SimpleGraph V} {b : ℕ}

structure Good (G : SimpleGraph V) (b : ℕ) (F : Finset (Finset V)) (U : Finset V) : Prop where
  built : Built (3*b) F
  sub : ∀ X ∈ F, X ⊆ U
  full : ∀ v ∈ U, ∃ X ∈ F, v ∈ X
  edge : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ X ∈ F, x ∈ X ∧ y ∈ X

lemma add {F : Finset (Finset V)} {U I B D : Finset V}
    (h : Good G b F U) (l : rim G U I ⊆ B) (hb : B ∈ F)
    (s : (rim G U I).card ≤ 2*b) (d : D ⊆ I) (sz : D.card ≤ b)
    (dis : Disjoint I U) :
    Good G b (insert (rim G U I ∪ D) F) (U ∪ D) := by
  let C := rim G U I ∪ D
  have sm : C.card ≤ 3*b := (card_union_le _ _).trans (by omega)
  have link : ∀ X ∈ F, ∀ v ∈ C, v ∈ X → v ∈ B := by
    intro X hx v hv he
    rcases mem_union.mp hv with u|w
    · exact l u
    exact (Finset.disjoint_left.mp dis (d w) (h.sub X hx he)).elim
  refine ⟨grow h.built sm hb link,?_,?_,?_⟩
  · intro X hx
    rcases mem_insert.mp hx with rfl|e
    · exact union_subset_union (inside _ _) (Subset.refl _)
    · exact Subset.trans (h.sub X e) subset_union_left
  · intro v hv
    rcases mem_union.mp hv with a|a
    · obtain ⟨X,hx,m⟩ := h.full v a
      exact ⟨X,mem_insert_of_mem hx,m⟩
    exact ⟨C,mem_insert_self _ _,mem_union_right _ a⟩
  · intro x hx y hy a
    rcases mem_union.mp hx with l₁|r₁ <;> rcases mem_union.mp hy with l₂|r₂
    · obtain ⟨X,hx,m⟩ := h.edge x l₁ y l₂ a
      exact ⟨X,mem_insert_of_mem hx,m⟩
    · exact ⟨C,mem_insert_self _ _,mem_union_left _ (mem_filter.mpr ⟨l₁,y,d r₂,a.symm⟩),mem_union_right _ r₂⟩
    · exact ⟨C,mem_insert_self _ _,mem_union_right _ r₁,mem_union_left _ (mem_filter.mpr ⟨l₂,x,d r₁,a⟩)⟩
    · exact ⟨C,mem_insert_self _ _,mem_union_right _ r₁,mem_union_right _ r₂⟩

set_option maxHeartbeats 1300000 in
theorem extend [Fintype V] (small : ¬Large G b) (I U : Finset V) (F : Finset (Finset V))
    (h : Good G b F U) (dis : Disjoint I U)
    (bound : ∀ X ⊆ I, Joined G X →
      (rim G U X).card ≤ 2*b ∧ ∃ B ∈ F, rim G U X ⊆ B) :
    ∃ F' : Finset (Finset V), F ⊆ F' ∧ Good G b F' (U ∪ I) := by
  induction I using Finset.strongInductionOn generalizing U F with
  | _ I ih =>
  by_cases ne : I.Nonempty
  · obtain ⟨v,hv⟩ := ne
    by_cases c : Joined G I
    · obtain ⟨s,B,hb,l⟩ := bound I (Subset.refl _) c
      let A := rim G U I
      obtain ⟨Z,hz,sep⟩ := balance small A s
      let D := insert v (I ∩ Z)
      have d : D ⊆ I := insert_subset hv inter_subset_left
      have sz : D.card ≤ b :=
        (card_insert_le _ _).trans (by have := card_le_card (show I ∩ Z ⊆ Z from inter_subset_right);omega)
      have lt : I \ D ⊂ I := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hv)).2 (mem_insert_self _ _)⟩
      have next := add h l hb s d sz dis
      have rest : Disjoint (I \ D) (U ∪ D) := by
        apply Finset.disjoint_left.mpr
        intro x hx he
        obtain ⟨ix,dx⟩ := mem_sdiff.mp hx
        exact (mem_union.mp he).elim (Finset.disjoint_left.mp dis ix) dx
      have bd : ∀ X ⊆ I \ D, Joined G X → (rim G (U ∪ D) X).card ≤ 2*b ∧
          ∃ T ∈ insert (A ∪ D) F, rim G (U ∪ D) X ⊆ T := by
        intro X sub j
        have avoid : Disjoint X Z := Finset.disjoint_left.mpr (by
          intro x hx z
          obtain ⟨u,n⟩ := mem_sdiff.mp (sub hx)
          exact n (mem_insert_of_mem (mem_inter.mpr ⟨u,z⟩)))
        have lim := sep X j avoid
        have incl : rim G (U ∪ D) X ⊆ rim G (A \ Z) X ∪ insert v Z := by
          intro y hy
          obtain ⟨m,x,hx,ax⟩ := mem_filter.mp hy
          by_cases yz : y ∈ Z
          · exact mem_union_right _ (mem_insert_of_mem yz)
          rcases mem_union.mp m with u|r
          · have ya : y ∈ A := mem_filter.mpr ⟨u,x,(mem_sdiff.mp (sub hx)).1,ax⟩
            exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ya,yz⟩,x,hx,ax⟩)
          rcases mem_insert.mp r with e|z
          · exact mem_union_right _ (mem_insert.mpr (.inl e))
          exact (yz (mem_inter.mp z).2).elim
        refine ⟨(card_le_card incl).trans ((card_union_le _ _).trans ?_),A ∪ D,mem_insert_self _ _,?_⟩
        · have := card_insert_le v Z
          omega
        · intro y hy
          obtain ⟨m,x,hx,ax⟩ := mem_filter.mp hy
          exact mem_union.mpr ((mem_union.mp m).imp_left fun u =>
            mem_filter.mpr ⟨u,x,(mem_sdiff.mp (sub hx)).1,ax⟩)
      obtain ⟨F',inc,g⟩ := ih _ lt _ _ next rest bd
      have eq : U ∪ D ∪ (I \ D) = U ∪ I := by
        rw [union_assoc,union_sdiff_of_subset d]
      rw [eq] at g
      exact ⟨F',Subset.trans (subset_insert _ _) inc,g⟩
    unfold Joined at c
    rw [and_iff_right (show I.Nonempty from ⟨v,hv⟩)] at c
    push Not at c
    obtain ⟨P,⟨a,ha,pa⟩,step,y,hy,ny⟩ := c
    let L := I.filter P
    let R := I.filter (fun x => ¬ P x)
    have l : L ⊂ I := ⟨filter_subset _ _,fun f => ny (mem_filter.mp (f hy)).2⟩
    have r : R ⊂ I := ⟨filter_subset _ _,fun f => (mem_filter.mp (f ha)).2 pa⟩
    obtain ⟨F₁,sub,g⟩ := ih L l U F h (dis.mono_left l.1)
      (fun X e => bound X (Subset.trans e l.1))
    have ds : Disjoint R (U ∪ L) := by
      apply Finset.disjoint_left.mpr
      intro x hx m
      exact (mem_union.mp m).elim (Finset.disjoint_left.mp dis (r.1 hx))
        (fun u => (mem_filter.mp hx).2 (mem_filter.mp u).2)
    have bd : ∀ X ⊆ R, Joined G X → (rim G (U ∪ L) X).card ≤ 2*b ∧
        ∃ T ∈ F₁, rim G (U ∪ L) X ⊆ T := by
      intro X e j
      have incl : rim G (U ∪ L) X ⊆ rim G U X := by
        intro z hz
        obtain ⟨m,x,hx,ax⟩ := mem_filter.mp hz
        rcases mem_union.mp m with u|q
        · exact mem_filter.mpr ⟨u,x,hx,ax⟩
        exact ((mem_filter.mp (e hx)).2 (step z (l.1 q) (mem_filter.mp q).2 x (r.1 (e hx)) ax.symm)).elim
      obtain ⟨sm,T,ht,it⟩ := bound X (Subset.trans e r.1) j
      exact ⟨(card_le_card incl).trans sm,T,sub ht,Subset.trans incl it⟩
    obtain ⟨F₂,s₂,g₂⟩ := ih R r _ _ g ds bd
    have eq : U ∪ L ∪ R = U ∪ I := by rw [union_assoc,filter_union_filter_not_eq]
    rw [eq] at g₂
    exact ⟨F₂,Subset.trans sub s₂,g₂⟩
  · rw [not_nonempty_iff_eq_empty.mp ne,union_empty]
    exact ⟨F,Subset.refl _,h⟩
end LooseWidth

open Finset SimpleGraph
open scoped Classical
namespace LooseWidth

theorem bound (b : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V)
    (wide : ¬ ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
       T.IsTree ∧ (∀ i, (bag i).card ≤ 3*b+1) ∧
       (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
       (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) :
    Large G b := by
  by_contra small
  have g : Good G b {∅} ∅ := by
    refine ⟨⟨1,fun _ => ∅,by decide,?_,by simp,?_⟩,by simp,by simp,by simp⟩
    · simp [eq_comm]
    · intro i hi h
      omega
  have e : ∀ X ⊆ (univ : Finset V), Joined G X →
      (rim G ∅ X).card ≤ 2*b ∧ ∃ B ∈ ({∅} : Finset (Finset V)), rim G ∅ X ⊆ B := by
    simp [rim]
  obtain ⟨F,-,p⟩ := extend small univ ∅ _ g (by simp) e
  rw [empty_union] at p
  obtain ⟨t,T,bag,tree,size,conn,all⟩ := realize p.built (fun v => p.full v (mem_univ _))
  apply wide
  refine ⟨t,T,bag,tree,fun i => (size i).trans (Nat.le_succ _),conn,?_⟩
  intro x y a
  obtain ⟨X,hx,m,n⟩ := p.edge x (mem_univ _) y (mem_univ _) a
  obtain ⟨i,rfl⟩ := all X hx
  exact ⟨i,m,n⟩
end LooseWidth

theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H2_R1.H1 := by
  intro b _
  exact ⟨3*b, LooseWidth.bound b⟩
