import OMAStatements.S_mo_389624

namespace OMA.P_mo_389624

open OMA.S_mo_389624

-- ============================================================================
-- Section 0: Core Helpers for Abelian Groups, Homomorphisms, and AbCat
-- ============================================================================

private theorem abHom_ext {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    {f g : AbHom abG abH} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [AbHom.mk.injEq]; exact funext h

private theorem natTrans_ext {A : AbCat} {F G : AddFunctor A} {α β : NatTrans F G}
    (h : ∀ X x, (α.app X).fn x = (β.app X).fn x) : α = β := by
  cases α; cases β; simp only [NatTrans.mk.injEq]
  funext X; exact abHom_ext (h X)

private theorem ab_add_zero {G : Type} (ab : AbGroupData G) (a : G) :
    ab.add a ab.zero = a := by
  rw [ab.add_comm, ab.zero_add]

private theorem ab_add_right_neg {G : Type} (ab : AbGroupData G) (a : G) :
    ab.add a (ab.neg a) = ab.zero := by
  rw [ab.add_comm, ab.add_left_neg]

private theorem ab_add_left_cancel {G : Type} (ab : AbGroupData G) {a b c : G}
    (h : ab.add a b = ab.add a c) : b = c := by
  have h1 := congrArg (ab.add (ab.neg a)) h
  rw [← ab.add_assoc, ← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.zero_add] at h1
  exact h1

private theorem ab_add_right_cancel {G : Type} (ab : AbGroupData G) {a b c : G}
    (h : ab.add a c = ab.add b c) : a = b := by
  rw [ab.add_comm a c, ab.add_comm b c] at h
  exact ab_add_left_cancel ab h

private theorem ab_eq_of_sub_eq_zero {G : Type} (ab : AbGroupData G) {a b : G}
    (h : ab.add a (ab.neg b) = ab.zero) : a = b := by
  have h1 := congrArg (fun z => ab.add z b) h
  rw [ab.add_assoc, ab.add_left_neg, ab_add_zero, ab.zero_add] at h1
  exact h1

private theorem ab_neg_unique {G : Type} (ab : AbGroupData G) {a b : G}
    (h : ab.add b a = ab.zero) : b = ab.neg a := by
  apply ab_add_right_cancel ab (c := a)
  rw [h, ab.add_left_neg]

private theorem ab_neg_zero {G : Type} (ab : AbGroupData G) :
    ab.neg ab.zero = ab.zero :=
  (ab_neg_unique ab (ab.zero_add ab.zero)).symm

private theorem ab_neg_add {G : Type} (ab : AbGroupData G) (a b : G) :
    ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
  symm
  apply ab_neg_unique ab
  rw [ab.add_assoc, ← ab.add_assoc (ab.neg b), ab.add_comm (ab.neg b) a,
      ab.add_assoc a, ab.add_left_neg, ab_add_zero, ab.add_left_neg]

private theorem ab_neg_neg {G : Type} (ab : AbGroupData G) (a : G) :
    ab.neg (ab.neg a) = a := by
  symm
  apply ab_neg_unique ab
  exact ab_add_right_neg ab a

private theorem ab_sub_cancel {G : Type} (ab : AbGroupData G) (a b : G) :
    ab.add (ab.add a (ab.neg b)) b = a := by
  rw [ab.add_assoc, ab.add_left_neg, ab_add_zero]

private theorem abHom_map_neg {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) (a : G) : f.fn (abG.neg a) = abH.neg (f.fn a) := by
  apply ab_neg_unique abH
  rw [← f.map_add, abG.add_left_neg, f.map_zero]

private theorem abHom_map_sub {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) (a b : G) :
    f.fn (abG.add a (abG.neg b)) = abH.add (f.fn a) (abH.neg (f.fn b)) := by
  rw [f.map_add, abHom_map_neg]

private theorem abCat_comp_zero_right (A : AbCat) {X Y Z : A.Obj} (g : A.Hom Y Z) :
    A.comp g (A.homAb X Y).zero = (A.homAb X Z).zero := by
  have h : (A.homAb X Z).add (A.comp g (A.homAb X Y).zero) (A.comp g (A.homAb X Y).zero) =
      (A.homAb X Z).add (A.comp g (A.homAb X Y).zero) (A.homAb X Z).zero := by
    rw [← A.comp_add_right, (A.homAb X Y).zero_add, ab_add_zero]
  exact ab_add_left_cancel (A.homAb X Z) h

private theorem abCat_comp_zero_left (A : AbCat) {X Y Z : A.Obj} (f : A.Hom X Y) :
    A.comp (A.homAb Y Z).zero f = (A.homAb X Z).zero := by
  have h : (A.homAb X Z).add (A.comp (A.homAb Y Z).zero f) (A.comp (A.homAb Y Z).zero f) =
      (A.homAb X Z).add (A.comp (A.homAb Y Z).zero f) (A.homAb X Z).zero := by
    rw [← A.comp_add_left, (A.homAb Y Z).zero_add, ab_add_zero]
  exact ab_add_left_cancel (A.homAb X Z) h

private theorem abCat_comp_neg_right (A : AbCat) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp g ((A.homAb X Y).neg f) = (A.homAb X Z).neg (A.comp g f) := by
  apply ab_neg_unique (A.homAb X Z)
  rw [← A.comp_add_right, (A.homAb X Y).add_left_neg, abCat_comp_zero_right]

private theorem abCat_comp_neg_left (A : AbCat) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp ((A.homAb Y Z).neg g) f = (A.homAb X Z).neg (A.comp g f) := by
  apply ab_neg_unique (A.homAb X Z)
  rw [← A.comp_add_left, (A.homAb Y Z).add_left_neg, abCat_comp_zero_left]

private theorem addFunctor_map_id_apply {A : AbCat} (F : AddFunctor A) (X : A.Obj) (x : F.obj X) :
    (F.map (A.id X)).fn x = x := by
  rw [F.map_id]; rfl

private theorem addFunctor_map_comp_apply {A : AbCat} (F : AddFunctor A) {X Y Z : A.Obj}
    (g : A.Hom Y Z) (f : A.Hom X Y) (x : F.obj X) :
    (F.map (A.comp g f)).fn x = (F.map g).fn ((F.map f).fn x) := by
  rw [F.map_comp]; rfl

private theorem addFunctor_map_add_apply {A : AbCat} (F : AddFunctor A) {X Y : A.Obj}
    (f g : A.Hom X Y) (x : F.obj X) :
    (F.map ((A.homAb X Y).add f g)).fn x = (F.ab Y).add ((F.map f).fn x) ((F.map g).fn x) := by
  rw [F.map_add]; rfl

private theorem addFunctor_map_zero_apply {A : AbCat} (F : AddFunctor A) {X Y : A.Obj} (x : F.obj X) :
    (F.map (A.homAb X Y).zero).fn x = (F.ab Y).zero := by
  have h : (F.ab Y).add ((F.map (A.homAb X Y).zero).fn x) ((F.map (A.homAb X Y).zero).fn x) =
      (F.ab Y).add ((F.map (A.homAb X Y).zero).fn x) (F.ab Y).zero := by
    rw [← addFunctor_map_add_apply, (A.homAb X Y).zero_add, ab_add_zero]
  exact ab_add_left_cancel (F.ab Y) h

private theorem addFunctor_map_neg_apply {A : AbCat} (F : AddFunctor A) {X Y : A.Obj}
    (f : A.Hom X Y) (x : F.obj X) :
    (F.map ((A.homAb X Y).neg f)).fn x = (F.ab Y).neg ((F.map f).fn x) := by
  apply ab_neg_unique (F.ab Y)
  rw [← addFunctor_map_add_apply, (A.homAb X Y).add_left_neg, addFunctor_map_zero_apply]

private theorem abHom_inj_of_ker_zero {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) (hker : ∀ x, f.fn x = abH.zero → x = abG.zero) :
    ∀ x₁ x₂, f.fn x₁ = f.fn x₂ → x₁ = x₂ := by
  intro x₁ x₂ h
  apply ab_eq_of_sub_eq_zero abG
  apply hker
  rw [abHom_map_sub, h, ab_add_right_neg]

-- ============================================================================
-- Section 1: Part 1 — Definable Additive Closure Properties of Ex(A, Ab)
-- ============================================================================

-- (1a) Zero exact functor
private def unitAbGroup : AbGroupData Unit where
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

private def zeroAddFunctor (A : AbCat) : AddFunctor A where
  obj := fun _ => Unit
  ab := fun _ => unitAbGroup
  map := fun _ => AbHom.id unitAbGroup
  map_id := fun _ => rfl
  map_comp := fun _ _ => abHom_ext (fun _ => rfl)
  map_add := fun _ _ => abHom_ext (fun _ => rfl)

private theorem part1a (A : AbCat) :
    ∃ Z : AddFunctor A, IsExact Z ∧
      (∀ F : AddFunctor A, ∀ α : NatTrans Z F, α = NatTrans.zero Z F) ∧
      (∀ F : AddFunctor A, ∀ α : NatTrans F Z, α = NatTrans.zero F Z) := by
  refine ⟨zeroAddFunctor A, ?_, ?_, ?_⟩
  · refine ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ => ⟨(), rfl⟩⟩, fun _ _ => ⟨(), rfl⟩⟩
  · intro F α
    apply natTrans_ext
    intro X x
    cases x
    exact (α.app X).map_zero
  · intro F α
    apply natTrans_ext
    intro X x
    rfl

-- (1b) Finite biproducts of exact functors
private def prodAbGroup {G H : Type} (abG : AbGroupData G) (abH : AbGroupData H) :
    AbGroupData (G × H) where
  zero := (abG.zero, abH.zero)
  add := fun a b => (abG.add a.1 b.1, abH.add a.2 b.2)
  neg := fun a => (abG.neg a.1, abH.neg a.2)
  add_assoc := fun a b c => Prod.ext (abG.add_assoc a.1 b.1 c.1) (abH.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (abG.add_comm a.1 b.1) (abH.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (abG.zero_add a.1) (abH.zero_add a.2)
  add_left_neg := fun a => Prod.ext (abG.add_left_neg a.1) (abH.add_left_neg a.2)

private def biprodAddFunctor {A : AbCat} (F G : AddFunctor A) : AddFunctor A where
  obj := fun X => F.obj X × G.obj X
  ab := fun X => prodAbGroup (F.ab X) (G.ab X)
  map := fun f => {
    fn := fun p => ((F.map f).fn p.1, (G.map f).fn p.2)
    map_zero := Prod.ext (F.map f).map_zero (G.map f).map_zero
    map_add := fun a b => Prod.ext ((F.map f).map_add a.1 b.1) ((G.map f).map_add a.2 b.2)
  }
  map_id := fun X => abHom_ext (fun p =>
    Prod.ext (addFunctor_map_id_apply F X p.1) (addFunctor_map_id_apply G X p.2))
  map_comp := fun g f => abHom_ext (fun p =>
    Prod.ext (addFunctor_map_comp_apply F g f p.1) (addFunctor_map_comp_apply G g f p.2))
  map_add := fun f g => abHom_ext (fun p =>
    Prod.ext (addFunctor_map_add_apply F f g p.1) (addFunctor_map_add_apply G f g p.2))

private theorem part1b (A : AbCat) (F G : AddFunctor A) (hF : IsExact F) (hG : IsExact G) :
    ∃ (P : AddFunctor A) (_hP : IsExact P)
      (i1 : NatTrans F P) (i2 : NatTrans G P)
      (p1 : NatTrans P F) (p2 : NatTrans P G),
      NatTrans.comp p1 i1 = NatTrans.id F ∧
      NatTrans.comp p2 i2 = NatTrans.id G ∧
      NatTrans.comp p1 i2 = NatTrans.zero G F ∧
      NatTrans.comp p2 i1 = NatTrans.zero F G ∧
      NatTrans.add (NatTrans.comp i1 p1) (NatTrans.comp i2 p2) = NatTrans.id P := by
  let P := biprodAddFunctor F G
  have hP : IsExact P := by
    refine ⟨fun hse => ⟨?_, ?_⟩, fun hse z => ?_⟩
    · intro a b hab
      have h1 : (F.map _).fn a.1 = (F.map _).fn b.1 := congrArg Prod.fst hab
      have h2 : (G.map _).fn a.2 = (G.map _).fn b.2 := congrArg Prod.snd hab
      exact Prod.ext ((hF.1 hse).1 a.1 b.1 h1) ((hG.1 hse).1 a.2 b.2 h2)
    · intro y hy
      have h1 : (F.map _).fn y.1 = (F.ab _).zero := congrArg Prod.fst hy
      have h2 : (G.map _).fn y.2 = (G.ab _).zero := congrArg Prod.snd hy
      rcases (hF.1 hse).2 y.1 h1 with ⟨x1, hx1⟩
      rcases (hG.1 hse).2 y.2 h2 with ⟨x2, hx2⟩
      exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
    · rcases hF.2 hse z.1 with ⟨y1, hy1⟩
      rcases hG.2 hse z.2 with ⟨y2, hy2⟩
      exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
  let i1 : NatTrans F P := {
    app := fun X => {
      fn := fun x => (x, (G.ab X).zero)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl ((G.ab X).zero_add _).symm
    }
    naturality := fun f x => Prod.ext rfl (G.map f).map_zero.symm
  }
  let i2 : NatTrans G P := {
    app := fun X => {
      fn := fun y => ((F.ab X).zero, y)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext ((F.ab X).zero_add _).symm rfl
    }
    naturality := fun f y => Prod.ext (F.map f).map_zero.symm rfl
  }
  let p1 : NatTrans P F := {
    app := fun _ => { fn := Prod.fst, map_zero := rfl, map_add := fun _ _ => rfl }
    naturality := fun _ _ => rfl
  }
  let p2 : NatTrans P G := {
    app := fun _ => { fn := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
    naturality := fun _ _ => rfl
  }
  refine ⟨P, hP, i1, i2, p1, p2, ?_, ?_, ?_, ?_, ?_⟩
  · exact natTrans_ext (fun _ _ => rfl)
  · exact natTrans_ext (fun _ _ => rfl)
  · exact natTrans_ext (fun _ _ => rfl)
  · exact natTrans_ext (fun _ _ => rfl)
  · exact natTrans_ext (fun X p => Prod.ext (ab_add_zero (F.ab X) p.1) ((G.ab X).zero_add p.2))

-- (1c) Arbitrary products in Ex(A, Ab)
private def piAbGroup {I : Type} {G : I → Type} (abG : ∀ i, AbGroupData (G i)) :
    AbGroupData (∀ i, G i) where
  zero := fun i => (abG i).zero
  add := fun a b i => (abG i).add (a i) (b i)
  neg := fun a i => (abG i).neg (a i)
  add_assoc := fun a b c => funext (fun i => (abG i).add_assoc (a i) (b i) (c i))
  add_comm := fun a b => funext (fun i => (abG i).add_comm (a i) (b i))
  zero_add := fun a => funext (fun i => (abG i).zero_add (a i))
  add_left_neg := fun a => funext (fun i => (abG i).add_left_neg (a i))

private def piAddFunctor {A : AbCat} (I : Type) (F : I → AddFunctor A) : AddFunctor A where
  obj := fun X => ∀ i, (F i).obj X
  ab := fun X => piAbGroup (fun i => (F i).ab X)
  map := fun f => {
    fn := fun x i => ((F i).map f).fn (x i)
    map_zero := funext (fun i => ((F i).map f).map_zero)
    map_add := fun a b => funext (fun i => ((F i).map f).map_add (a i) (b i))
  }
  map_id := fun X => abHom_ext (fun x => funext (fun i => addFunctor_map_id_apply (F i) X (x i)))
  map_comp := fun g f => abHom_ext (fun x =>
    funext (fun i => addFunctor_map_comp_apply (F i) g f (x i)))
  map_add := fun f g => abHom_ext (fun x =>
    funext (fun i => addFunctor_map_add_apply (F i) f g (x i)))

private theorem part1c (A : AbCat) (I : Type) (F : I → AddFunctor A) (hF : ∀ i, IsExact (F i)) :
    ∃ (P : AddFunctor A) (_hP : IsExact P) (π : ∀ i, NatTrans P (F i)),
      ∀ (L : AddFunctor A) (α : ∀ i, NatTrans L (F i)),
        ∃ u : NatTrans L P,
          (∀ i, NatTrans.comp (π i) u = α i) ∧
          (∀ u' : NatTrans L P, (∀ i, NatTrans.comp (π i) u' = α i) → u' = u) := by
  let P := piAddFunctor I F
  have hP : IsExact P := by
    refine ⟨fun hse => ⟨?_, ?_⟩, fun hse z => ?_⟩
    · intro x₁ x₂ h
      funext i
      exact ((hF i).1 hse).1 (x₁ i) (x₂ i) (congrFun h i)
    · intro y hy
      have hex : ∀ i, ∃ x, ((F i).map _).fn x = y i :=
        fun i => ((hF i).1 hse).2 (y i) (congrFun hy i)
      exact ⟨fun i => Classical.choose (hex i), funext (fun i => Classical.choose_spec (hex i))⟩
    · have hex : ∀ i, ∃ y, ((F i).map _).fn y = z i := fun i => (hF i).2 hse (z i)
      exact ⟨fun i => Classical.choose (hex i), funext (fun i => Classical.choose_spec (hex i))⟩
  let π : ∀ i, NatTrans P (F i) := fun i => {
    app := fun _ => { fn := fun x => x i, map_zero := rfl, map_add := fun _ _ => rfl }
    naturality := fun _ _ => rfl
  }
  refine ⟨P, hP, π, fun L α => ?_⟩
  let u : NatTrans L P := {
    app := fun X => {
      fn := fun x i => ((α i).app X).fn x
      map_zero := funext (fun i => ((α i).app X).map_zero)
      map_add := fun a b => funext (fun i => ((α i).app X).map_add a b)
    }
    naturality := fun f x => funext (fun i => (α i).naturality f x)
  }
  refine ⟨u, fun i => natTrans_ext (fun _ _ => rfl), fun u' hu' => ?_⟩
  apply natTrans_ext
  intro X x
  funext i
  exact congrArg (fun (τ : NatTrans L (F i)) => (τ.app X).fn x) (hu' i)

-- (1d) Directed colimits in Ex(A, Ab)
private def DirRel {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj)
    (a b : Sigma (fun i : D.I => (S.F i).obj X)) : Prop :=
  ∃ (k : D.I) (hik : D.le a.1 k) (hjk : D.le b.1 k),
    ((S.trans hik).app X).fn a.2 = ((S.trans hjk).app X).fn b.2

private theorem trans_refl_apply {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj)
    (i : D.I) (x : (S.F i).obj X) :
    ((S.trans (D.le_refl i)).app X).fn x = x := by
  rw [S.trans_refl]; rfl

private theorem trans_comp_apply {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj)
    {i j k : D.I} (hij : D.le i j) (hjk : D.le j k) (x : (S.F i).obj X) :
    ((S.trans (D.le_trans hij hjk)).app X).fn x =
      ((S.trans hjk).app X).fn (((S.trans hij).app X).fn x) := by
  rw [S.trans_comp]; rfl

private def dirSetoid {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj) :
    Setoid (Sigma (fun i : D.I => (S.F i).obj X)) where
  r := DirRel S X
  iseqv := {
    refl := fun a => ⟨a.1, D.le_refl a.1, D.le_refl a.1, rfl⟩
    symm := fun ⟨k, hik, hjk, h⟩ => ⟨k, hjk, hik, h.symm⟩
    trans := fun {a b c} ⟨k1, h1, h2, eq1⟩ ⟨k2, h3, h4, eq2⟩ => by
      rcases D.directed k1 k2 with ⟨m, hm1, hm2⟩
      refine ⟨m, D.le_trans h1 hm1, D.le_trans h4 hm2, ?_⟩
      rw [trans_comp_apply S X h1 hm1, eq1, ← trans_comp_apply S X h2 hm1]
      have hmid : D.le_trans h2 hm1 = D.le_trans h3 hm2 := rfl
      rw [hmid, trans_comp_apply S X h3 hm2, eq2, ← trans_comp_apply S X h4 hm2]
  }

private noncomputable def dirColimAdd {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj) :
    Quotient (dirSetoid S X) → Quotient (dirSetoid S X) → Quotient (dirSetoid S X) :=
  Quotient.lift₂
    (fun a b =>
      let k := Classical.choose (D.directed a.1 b.1)
      let hk := Classical.choose_spec (D.directed a.1 b.1)
      Quotient.mk (dirSetoid S X)
        ⟨k, ((S.F k).ab X).add (((S.trans hk.1).app X).fn a.2) (((S.trans hk.2).app X).fn b.2)⟩)
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      rcases ha with ⟨ka, h1a, h2a, eqa⟩
      rcases hb with ⟨kb, h1b, h2b, eqb⟩
      let k1 := Classical.choose (D.directed a1.1 b1.1)
      have hk1 := Classical.choose_spec (D.directed a1.1 b1.1)
      let k2 := Classical.choose (D.directed a2.1 b2.1)
      have hk2 := Classical.choose_spec (D.directed a2.1 b2.1)
      rcases D.directed k1 k2 with ⟨m1, hm11, hm12⟩
      rcases D.directed ka kb with ⟨m2, hm2a, hm2b⟩
      rcases D.directed m1 m2 with ⟨m, hmm1, hmm2⟩
      refine ⟨m, D.le_trans hm11 hmm1, D.le_trans hm12 hmm1, ?_⟩
      rw [((S.trans (D.le_trans hm11 hmm1)).app X).map_add,
          ((S.trans (D.le_trans hm12 hmm1)).app X).map_add,
          ← trans_comp_apply, ← trans_comp_apply, ← trans_comp_apply, ← trans_comp_apply]
      have ha' : ((S.trans (D.le_trans hk1.1 (D.le_trans hm11 hmm1))).app X).fn a1.2 =
          ((S.trans (D.le_trans hk2.1 (D.le_trans hm12 hmm1))).app X).fn a2.2 := by
        have hL : D.le_trans hk1.1 (D.le_trans hm11 hmm1) = D.le_trans h1a (D.le_trans hm2a hmm2) := rfl
        have hR : D.le_trans hk2.1 (D.le_trans hm12 hmm1) = D.le_trans h2a (D.le_trans hm2a hmm2) := rfl
        rw [hL, hR, trans_comp_apply S X h1a (D.le_trans hm2a hmm2),
            trans_comp_apply S X h2a (D.le_trans hm2a hmm2), eqa]
      have hb' : ((S.trans (D.le_trans hk1.2 (D.le_trans hm11 hmm1))).app X).fn b1.2 =
          ((S.trans (D.le_trans hk2.2 (D.le_trans hm12 hmm1))).app X).fn b2.2 := by
        have hL : D.le_trans hk1.2 (D.le_trans hm11 hmm1) = D.le_trans h1b (D.le_trans hm2b hmm2) := rfl
        have hR : D.le_trans hk2.2 (D.le_trans hm12 hmm1) = D.le_trans h2b (D.le_trans hm2b hmm2) := rfl
        rw [hL, hR, trans_comp_apply S X h1b (D.le_trans hm2b hmm2),
            trans_comp_apply S X h2b (D.le_trans hm2b hmm2), eqb]
      rw [ha', hb'])

private theorem dirColimAdd_mk {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj)
    {i j k : D.I} (hik : D.le i k) (hjk : D.le j k) (x : (S.F i).obj X) (y : (S.F j).obj X) :
    dirColimAdd S X (Quotient.mk (dirSetoid S X) ⟨i, x⟩) (Quotient.mk (dirSetoid S X) ⟨j, y⟩) =
      Quotient.mk (dirSetoid S X)
        ⟨k, ((S.F k).ab X).add (((S.trans hik).app X).fn x) (((S.trans hjk).app X).fn y)⟩ := by
  apply Quotient.sound
  let k0 := Classical.choose (D.directed i j)
  have hk0 := Classical.choose_spec (D.directed i j)
  rcases D.directed k0 k with ⟨m, hm0, hmk⟩
  refine ⟨m, hm0, hmk, ?_⟩
  rw [((S.trans hm0).app X).map_add, ((S.trans hmk).app X).map_add,
      ← trans_comp_apply, ← trans_comp_apply, ← trans_comp_apply, ← trans_comp_apply]

private def dirColimNeg {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj) :
    Quotient (dirSetoid S X) → Quotient (dirSetoid S X) :=
  Quotient.lift
    (fun a => Quotient.mk (dirSetoid S X) ⟨a.1, ((S.F a.1).ab X).neg a.2⟩)
    (fun a b ⟨k, hik, hjk, eq⟩ => by
      apply Quotient.sound
      refine ⟨k, hik, hjk, ?_⟩
      rw [abHom_map_neg, abHom_map_neg, eq])

private noncomputable def dirColimAb {A : AbCat} {D : DirPoset} (S : DirSystem A D) (X : A.Obj) :
    AbGroupData (Quotient (dirSetoid S X)) where
  zero := Quotient.mk (dirSetoid S X) ⟨D.nonempty, ((S.F D.nonempty).ab X).zero⟩
  add := dirColimAdd S X
  neg := dirColimNeg S X
  add_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z (fun a b c => by
      rcases D.directed a.1 b.1 with ⟨k1, h1a, h1b⟩
      rcases D.directed k1 c.1 with ⟨k, hk1, hkc⟩
      have ha : D.le a.1 k := D.le_trans h1a hk1
      have hb : D.le b.1 k := D.le_trans h1b hk1
      rw [dirColimAdd_mk S X ha hb, dirColimAdd_mk S X (D.le_refl k) hkc,
          dirColimAdd_mk S X hb hkc, dirColimAdd_mk S X ha (D.le_refl k)]
      simp only [trans_refl_apply]
      rw [((S.F k).ab X).add_assoc])
  add_comm := fun x y =>
    Quotient.inductionOn₂ x y (fun a b => by
      rcases D.directed a.1 b.1 with ⟨k, ha, hb⟩
      rw [dirColimAdd_mk S X ha hb, dirColimAdd_mk S X hb ha, ((S.F k).ab X).add_comm])
  zero_add := fun x =>
    Quotient.inductionOn x (fun a => by
      rcases D.directed D.nonempty a.1 with ⟨k, h0, ha⟩
      rw [dirColimAdd_mk S X h0 ha, ((S.trans h0).app X).map_zero, ((S.F k).ab X).zero_add]
      apply Quotient.sound
      exact ⟨k, D.le_refl k, ha, trans_refl_apply S X k _⟩)
  add_left_neg := fun x =>
    Quotient.inductionOn x (fun a => by
      change dirColimAdd S X (Quotient.mk (dirSetoid S X) ⟨a.1, ((S.F a.1).ab X).neg a.2⟩)
        (Quotient.mk (dirSetoid S X) a) = _
      rw [dirColimAdd_mk S X (D.le_refl a.1) (D.le_refl a.1)]
      simp only [trans_refl_apply]
      rw [((S.F a.1).ab X).add_left_neg]
      apply Quotient.sound
      rcases D.directed a.1 D.nonempty with ⟨k, ha, h0⟩
      exact ⟨k, ha, h0, by rw [((S.trans ha).app X).map_zero, ((S.trans h0).app X).map_zero]⟩)

private noncomputable def dirColimMap {A : AbCat} {D : DirPoset} (S : DirSystem A D)
    {X Y : A.Obj} (f : A.Hom X Y) :
    AbHom (dirColimAb S X) (dirColimAb S Y) where
  fn := Quotient.lift
    (fun a => Quotient.mk (dirSetoid S Y) ⟨a.1, ((S.F a.1).map f).fn a.2⟩)
    (fun a b ⟨k, hik, hjk, eq⟩ => by
      apply Quotient.sound
      refine ⟨k, hik, hjk, ?_⟩
      rw [(S.trans hik).naturality, (S.trans hjk).naturality, eq])
  map_zero := by
    change Quotient.mk (dirSetoid S Y) ⟨D.nonempty, ((S.F D.nonempty).map f).fn _⟩ =
      Quotient.mk (dirSetoid S Y) ⟨D.nonempty, ((S.F D.nonempty).ab Y).zero⟩
    rw [((S.F D.nonempty).map f).map_zero]
  map_add := fun x y =>
    Quotient.inductionOn₂ x y (fun a b => by
      rcases D.directed a.1 b.1 with ⟨k, ha, hb⟩
      change Quotient.lift _ _ (dirColimAdd S X (Quotient.mk (dirSetoid S X) a) (Quotient.mk (dirSetoid S X) b)) =
        dirColimAdd S Y (Quotient.mk (dirSetoid S Y) ⟨a.1, ((S.F a.1).map f).fn a.2⟩)
          (Quotient.mk (dirSetoid S Y) ⟨b.1, ((S.F b.1).map f).fn b.2⟩)
      rw [dirColimAdd_mk S X ha hb, dirColimAdd_mk S Y ha hb]
      change Quotient.mk (dirSetoid S Y) ⟨k, ((S.F k).map f).fn _⟩ = _
      rw [((S.F k).map f).map_add, ← (S.trans ha).naturality, ← (S.trans hb).naturality])

private noncomputable def dirColimAddFunctor {A : AbCat} {D : DirPoset} (S : DirSystem A D) :
    AddFunctor A where
  obj := fun X => Quotient (dirSetoid S X)
  ab := fun X => dirColimAb S X
  map := fun f => dirColimMap S f
  map_id := fun X => abHom_ext (fun x =>
    Quotient.inductionOn x (fun a => by
      change Quotient.mk (dirSetoid S X) ⟨a.1, ((S.F a.1).map (A.id X)).fn a.2⟩ =
        Quotient.mk (dirSetoid S X) a
      rw [addFunctor_map_id_apply]))
  map_comp := fun g f => abHom_ext (fun x =>
    Quotient.inductionOn x (fun a => by
      change Quotient.mk (dirSetoid S _) ⟨a.1, ((S.F a.1).map (A.comp g f)).fn a.2⟩ =
        Quotient.mk (dirSetoid S _) ⟨a.1, ((S.F a.1).map g).fn (((S.F a.1).map f).fn a.2)⟩
      rw [addFunctor_map_comp_apply]))
  map_add := fun {X Y} f g => abHom_ext (fun x =>
    Quotient.inductionOn x (fun a => by
      change Quotient.mk (dirSetoid S Y) ⟨a.1, ((S.F a.1).map ((A.homAb X Y).add f g)).fn a.2⟩ =
        dirColimAdd S Y (Quotient.mk (dirSetoid S Y) ⟨a.1, ((S.F a.1).map f).fn a.2⟩)
          (Quotient.mk (dirSetoid S Y) ⟨a.1, ((S.F a.1).map g).fn a.2⟩)
      rw [dirColimAdd_mk S Y (D.le_refl a.1) (D.le_refl a.1)]
      simp only [trans_refl_apply]
      rw [addFunctor_map_add_apply]))

private theorem part1d (A : AbCat) (D : DirPoset) (S : DirSystem A D) (hS : ∀ i, IsExact (S.F i)) :
    ∃ (C : AddFunctor A) (_hC : IsExact C) (ι : ∀ i, NatTrans (S.F i) C),
      (∀ {i j} (hij : D.le i j), NatTrans.comp (ι j) (S.trans hij) = ι i) ∧
      (∀ (L : AddFunctor A) (α : ∀ i, NatTrans (S.F i) L),
        (∀ {i j} (hij : D.le i j), NatTrans.comp (α j) (S.trans hij) = α i) →
        ∃ u : NatTrans C L,
          (∀ i, NatTrans.comp u (ι i) = α i) ∧
          (∀ u' : NatTrans C L, (∀ i, NatTrans.comp u' (ι i) = α i) → u' = u)) := by
  let C := dirColimAddFunctor S
  have hC : IsExact C := by
    refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse z => ?_⟩
    · intro x₁ x₂
      refine Quotient.inductionOn₂ x₁ x₂ (fun a b hab => ?_)
      rcases Quotient.exact hab with ⟨k, ha, hb, eq⟩
      apply Quotient.sound
      refine ⟨k, ha, hb, ?_⟩
      rw [(S.trans ha).naturality, (S.trans hb).naturality] at eq
      exact ((hS k).1 hse).1 _ _ eq
    · intro y
      refine Quotient.inductionOn y (fun a ha => ?_)
      rcases Quotient.exact ha with ⟨k, ha', h0, eq⟩
      rw [(S.trans ha').naturality, ((S.trans h0).app Z).map_zero] at eq
      rcases ((hS k).1 hse).2 _ eq with ⟨xk, hxk⟩
      refine ⟨Quotient.mk (dirSetoid S X) ⟨k, xk⟩, ?_⟩
      apply Quotient.sound
      exact ⟨k, D.le_refl k, ha', by rw [trans_refl_apply, hxk]⟩
    · refine Quotient.inductionOn z (fun a => ?_)
      rcases (hS a.1).2 hse a.2 with ⟨ya, hya⟩
      exact ⟨Quotient.mk (dirSetoid S Y) ⟨a.1, ya⟩, by
        change Quotient.mk (dirSetoid S Z) ⟨a.1, ((S.F a.1).map v).fn ya⟩ = _
        rw [hya]⟩
  let ι : ∀ i, NatTrans (S.F i) C := fun i => {
    app := fun X => {
      fn := fun x => Quotient.mk (dirSetoid S X) ⟨i, x⟩
      map_zero := by
        apply Quotient.sound
        rcases D.directed i D.nonempty with ⟨k, hi, h0⟩
        exact ⟨k, hi, h0, by rw [((S.trans hi).app X).map_zero, ((S.trans h0).app X).map_zero]⟩
      map_add := fun a b => by
        change Quotient.mk (dirSetoid S X) ⟨i, ((S.F i).ab X).add a b⟩ =
          dirColimAdd S X (Quotient.mk (dirSetoid S X) ⟨i, a⟩) (Quotient.mk (dirSetoid S X) ⟨i, b⟩)
        rw [dirColimAdd_mk S X (D.le_refl i) (D.le_refl i)]
        simp only [trans_refl_apply]
    }
    naturality := fun _ _ => rfl
  }
  have hι : ∀ {i j} (hij : D.le i j), NatTrans.comp (ι j) (S.trans hij) = ι i := by
    intro i j hij
    apply natTrans_ext
    intro X x
    apply Quotient.sound
    exact ⟨j, D.le_refl j, hij, trans_refl_apply S X j _⟩
  refine ⟨C, hC, ι, hι, fun L α hα => ?_⟩
  have hα_app : ∀ {i j} (hij : D.le i j) (X : A.Obj) (x : (S.F i).obj X),
      ((α j).app X).fn (((S.trans hij).app X).fn x) = ((α i).app X).fn x :=
    fun {i _} hij X x => congrArg (fun (τ : NatTrans (S.F i) L) => (τ.app X).fn x) (hα hij)
  let u : NatTrans C L := {
    app := fun X => {
      fn := Quotient.lift (fun a => ((α a.1).app X).fn a.2)
        (fun a b ⟨k, ha, hb, eq⟩ => by
          rw [← hα_app ha X a.2, ← hα_app hb X b.2, eq])
      map_zero := ((α D.nonempty).app X).map_zero
      map_add := fun x y =>
        Quotient.inductionOn₂ x y (fun a b => by
          rcases D.directed a.1 b.1 with ⟨k, ha, hb⟩
          change Quotient.lift _ _ (dirColimAdd S X (Quotient.mk (dirSetoid S X) a) (Quotient.mk (dirSetoid S X) b)) = _
          rw [dirColimAdd_mk S X ha hb]
          change ((α k).app X).fn _ = _
          rw [((α k).app X).map_add, hα_app ha, hα_app hb]; rfl)
    }
    naturality := fun f x =>
      Quotient.inductionOn x (fun a => (α a.1).naturality f a.2)
  }
  refine ⟨u, fun i => natTrans_ext (fun _ _ => rfl), fun u' hu' => ?_⟩
  apply natTrans_ext
  intro X x
  refine Quotient.inductionOn x (fun a => ?_)
  exact congrArg (fun (τ : NatTrans (S.F a.1) L) => (τ.app X).fn a.2) (hu' a.1)

-- (1e) Closure under retracts / direct summands
private theorem part1e (A : AbCat) (F G : AddFunctor A) (r : NatTrans F G) (s : NatTrans G F)
    (hF : IsExact F) (hrs : NatTrans.comp r s = NatTrans.id G) : IsExact G := by
  have hrs_app : ∀ X (x : G.obj X), (r.app X).fn ((s.app X).fn x) = x :=
    fun X x => congrArg (fun (τ : NatTrans G G) => (τ.app X).fn x) hrs
  refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse z => ?_⟩
  · intro x₁ x₂ hx
    have h1 : (F.map u).fn ((s.app X).fn x₁) = (F.map u).fn ((s.app X).fn x₂) := by
      rw [← s.naturality, ← s.naturality, hx]
    have h2 := (hF.1 hse).1 _ _ h1
    rw [← hrs_app X x₁, ← hrs_app X x₂, h2]
  · intro y hy
    have h1 : (F.map v).fn ((s.app Y).fn y) = (F.ab Z).zero := by
      rw [← s.naturality, hy, (s.app Z).map_zero]
    rcases (hF.1 hse).2 _ h1 with ⟨x', hx'⟩
    refine ⟨(r.app X).fn x', ?_⟩
    rw [← r.naturality, hx', hrs_app Y y]
  · rcases hF.2 hse ((s.app Z).fn z) with ⟨y', hy'⟩
    refine ⟨(r.app Y).fn y', ?_⟩
    rw [← r.naturality, hy', hrs_app Z z]

-- ============================================================================
-- Section 2: Part 2 — FP-Injectivity in Lex(A, Ab) and Quillen Exactness
-- ============================================================================

private def yonedaMap {A : AbCat} (X : A.Obj) (F : AddFunctor A) (x : F.obj X) :
    NatTrans (repFunctor A X) F where
  app := fun _ => {
    fn := fun f => (F.map f).fn x
    map_zero := addFunctor_map_zero_apply F x
    map_add := fun f g => addFunctor_map_add_apply F f g x
  }
  naturality := fun f g => addFunctor_map_comp_apply F f g x

private theorem part2a (A : AbCat) (X : A.Obj) :
    IsLeftExact (repFunctor A X) ∧
      ∀ (F : AddFunctor A),
        ∃ (ev : NatTrans (repFunctor A X) F → F.obj X)
          (yon : F.obj X → NatTrans (repFunctor A X) F),
          (∀ α, ev α = (α.app X).fn (A.id X)) ∧
          (∀ α, yon (ev α) = α) ∧
          (∀ x, ev (yon x) = x) ∧
          (∀ α β, ev (NatTrans.add α β) = (F.ab X).add (ev α) (ev β)) := by
  refine ⟨?_, ?_⟩
  · intro W Y Z u v hse
    exact ⟨fun g₁ g₂ h => hse.1 g₁ g₂ h, fun g hg => hse.2.2.2 g hg⟩
  · intro F
    refine ⟨fun α => (α.app X).fn (A.id X), yonedaMap X F, fun _ => rfl, ?_, ?_, fun _ _ => rfl⟩
    · intro α
      apply natTrans_ext
      intro Y (f : A.Hom X Y)
      have hnat := α.naturality f (A.id X)
      change (α.app Y).fn (A.comp f (A.id X)) = (F.map f).fn ((α.app X).fn (A.id X)) at hnat
      rw [A.comp_id] at hnat
      exact hnat.symm
    · intro x
      exact addFunctor_map_id_apply F X x

private theorem part2b (A : AbCat) (F : AddFunctor A) (hLex : IsLeftExact F) :
    IsExact F ↔
      ∀ {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z},
        ShortExact A u v →
        ∀ (α : NatTrans (repFunctor A Z) F),
          ∃ β : NatTrans (repFunctor A Y) F,
            NatTrans.comp β (repPrecomp A v) = α := by
  constructor
  · intro hEx X Y Z u v hse α
    rcases hEx.2 hse ((α.app Z).fn (A.id Z)) with ⟨y, hy⟩
    refine ⟨yonedaMap Y F y, ?_⟩
    apply natTrans_ext
    intro W (g : A.Hom Z W)
    change (F.map (A.comp g v)).fn y = (α.app W).fn g
    rw [addFunctor_map_comp_apply, hy]
    have hnat := α.naturality g (A.id Z)
    change (α.app W).fn (A.comp g (A.id Z)) = (F.map g).fn ((α.app Z).fn (A.id Z)) at hnat
    rw [A.comp_id] at hnat
    exact hnat.symm
  · intro hfp
    refine ⟨hLex, fun {X Y Z u v} hse z => ?_⟩
    rcases hfp hse (yonedaMap Z F z) with ⟨β, hβ⟩
    refine ⟨(β.app Y).fn (A.id Y), ?_⟩
    have h1 : (F.map v).fn ((β.app Y).fn (A.id Y)) = (β.app Z).fn (A.comp v (A.id Y)) :=
      (β.naturality v (A.id Y)).symm
    rw [h1, A.comp_id, ← A.id_comp v]
    have h2 := congrArg (fun (τ : NatTrans (repFunctor A Z) F) => (τ.app Z).fn (A.id Z)) hβ
    change (β.app Z).fn (A.comp (A.id Z) v) = (F.map (A.id Z)).fn z at h2
    rw [h2, addFunctor_map_id_apply]

private theorem part2c (A : AbCat) (G F H : AddFunctor A)
    (α : NatTrans G F) (β : NatTrans F H) (hpse : PointwiseShortExact α β) :
    (IsExact G → IsExact H → IsExact F) ∧ (IsExact F → (IsExact G ↔ IsExact H)) := by
  have map_vu_zero : ∀ (K : AddFunctor A) {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z},
      ShortExact A u v → ∀ x, (K.map v).fn ((K.map u).fn x) = (K.ab Z).zero := by
    intro K X Y Z u v hse x
    rw [← addFunctor_map_comp_apply, hse.2.2.1, addFunctor_map_zero_apply]
  refine ⟨?_, ?_⟩
  · -- Extension closure: IsExact G → IsExact H → IsExact F
    intro hG hH
    refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse z => ?_⟩
    · apply abHom_inj_of_ker_zero
      intro x hx
      have hβx : (H.map u).fn ((β.app X).fn x) = (H.ab Y).zero := by
        rw [← β.naturality, hx, (β.app Y).map_zero]
      have hβx0 : (β.app X).fn x = (H.ab X).zero :=
        (hH.1 hse).1 _ _ (by rw [hβx, (H.map u).map_zero])
      rcases (hpse X).2.2.2 x hβx0 with ⟨g, hg⟩
      have hαg : (α.app Y).fn ((G.map u).fn g) = (F.ab Y).zero := by
        rw [α.naturality, hg, hx]
      have hGu0 : (G.map u).fn g = (G.ab Y).zero :=
        (hpse Y).1 _ _ (by rw [hαg, (α.app Y).map_zero])
      have hg0 : g = (G.ab X).zero :=
        (hG.1 hse).1 _ _ (by rw [hGu0, (G.map u).map_zero])
      rw [← hg, hg0, (α.app X).map_zero]
    · intro y hy
      have hβy : (H.map v).fn ((β.app Y).fn y) = (H.ab Z).zero := by
        rw [← β.naturality, hy, (β.app Z).map_zero]
      rcases (hH.1 hse).2 _ hβy with ⟨hx, hhx⟩
      rcases (hpse X).2.1 hx with ⟨x1, hx1⟩
      have hβdiff : (β.app Y).fn ((F.ab Y).add y ((F.ab Y).neg ((F.map u).fn x1))) =
          (H.ab Y).zero := by
        rw [abHom_map_sub, β.naturality, hx1, hhx, ab_add_right_neg]
      rcases (hpse Y).2.2.2 _ hβdiff with ⟨g, hg⟩
      have hαGv : (α.app Z).fn ((G.map v).fn g) = (F.ab Z).zero := by
        rw [α.naturality, hg, abHom_map_sub, hy, map_vu_zero F hse, ab_neg_zero, (F.ab Z).zero_add]
      have hGv0 : (G.map v).fn g = (G.ab Z).zero :=
        (hpse Z).1 _ _ (by rw [hαGv, (α.app Z).map_zero])
      rcases (hG.1 hse).2 g hGv0 with ⟨g0, hg0⟩
      refine ⟨(F.ab X).add x1 ((α.app X).fn g0), ?_⟩
      rw [(F.map u).map_add, ← α.naturality, hg0, hg, (F.ab Y).add_comm, ab_sub_cancel]
    · rcases hH.2 hse ((β.app Z).fn z) with ⟨hy, hhy⟩
      rcases (hpse Y).2.1 hy with ⟨y1, hy1⟩
      have hβdiff : (β.app Z).fn ((F.ab Z).add z ((F.ab Z).neg ((F.map v).fn y1))) =
          (H.ab Z).zero := by
        rw [abHom_map_sub, β.naturality, hy1, hhy, ab_add_right_neg]
      rcases (hpse Z).2.2.2 _ hβdiff with ⟨g, hg⟩
      rcases hG.2 hse g with ⟨g1, hg1⟩
      refine ⟨(F.ab Y).add y1 ((α.app Y).fn g1), ?_⟩
      rw [(F.map v).map_add, ← α.naturality, hg1, hg, (F.ab Z).add_comm, ab_sub_cancel]
  · -- Snake Lemma exactness duality: IsExact F → (IsExact G ↔ IsExact H)
    intro hF
    constructor
    · intro hG
      refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse hz => ?_⟩
      · apply abHom_inj_of_ker_zero
        intro hx hhx
        rcases (hpse X).2.1 hx with ⟨x, hx_eq⟩
        have hβFu : (β.app Y).fn ((F.map u).fn x) = (H.ab Y).zero := by
          rw [β.naturality, hx_eq, hhx]
        rcases (hpse Y).2.2.2 _ hβFu with ⟨g, hg⟩
        have hαGv : (α.app Z).fn ((G.map v).fn g) = (F.ab Z).zero := by
          rw [α.naturality, hg, map_vu_zero F hse]
        have hGv0 : (G.map v).fn g = (G.ab Z).zero :=
          (hpse Z).1 _ _ (by rw [hαGv, (α.app Z).map_zero])
        rcases (hG.1 hse).2 g hGv0 with ⟨g0, hg0⟩
        have hFu_eq : (F.map u).fn x = (F.map u).fn ((α.app X).fn g0) := by
          rw [← α.naturality, hg0, hg]
        have hx_α : x = (α.app X).fn g0 := (hF.1 hse).1 _ _ hFu_eq
        rw [← hx_eq, hx_α, (hpse X).2.2.1]
      · intro hy hhy
        rcases (hpse Y).2.1 hy with ⟨y, hy_eq⟩
        have hβFv : (β.app Z).fn ((F.map v).fn y) = (H.ab Z).zero := by
          rw [β.naturality, hy_eq, hhy]
        rcases (hpse Z).2.2.2 _ hβFv with ⟨g, hg⟩
        rcases hG.2 hse g with ⟨g1, hg1⟩
        have hFv_diff : (F.map v).fn ((F.ab Y).add y ((F.ab Y).neg ((α.app Y).fn g1))) =
            (F.ab Z).zero := by
          rw [abHom_map_sub, ← α.naturality, hg1, hg, ab_add_right_neg]
        rcases (hF.1 hse).2 _ hFv_diff with ⟨x, hx⟩
        refine ⟨(β.app X).fn x, ?_⟩
        rw [← β.naturality, hx, abHom_map_sub, (hpse Y).2.2.1, ab_neg_zero, ab_add_zero, hy_eq]
      · rcases (hpse Z).2.1 hz with ⟨z, hz_eq⟩
        rcases hF.2 hse z with ⟨y, hy⟩
        refine ⟨(β.app Y).fn y, ?_⟩
        rw [← β.naturality, hy, hz_eq]
    · intro hH
      refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse gz => ?_⟩
      · intro g₁ g₂ hg
        apply (hpse X).1
        apply (hF.1 hse).1
        rw [← α.naturality, ← α.naturality, hg]
      · intro gy hgy
        have hFv : (F.map v).fn ((α.app Y).fn gy) = (F.ab Z).zero := by
          rw [← α.naturality, hgy, (α.app Z).map_zero]
        rcases (hF.1 hse).2 _ hFv with ⟨x, hx⟩
        have hHu : (H.map u).fn ((β.app X).fn x) = (H.ab Y).zero := by
          rw [← β.naturality, hx, (hpse Y).2.2.1]
        have hβx0 : (β.app X).fn x = (H.ab X).zero :=
          (hH.1 hse).1 _ _ (by rw [hHu, (H.map u).map_zero])
        rcases (hpse X).2.2.2 x hβx0 with ⟨gx, hgx⟩
        refine ⟨gx, ?_⟩
        apply (hpse Y).1
        rw [α.naturality, hgx, hx]
      · rcases hF.2 hse ((α.app Z).fn gz) with ⟨y, hy⟩
        have hHv : (H.map v).fn ((β.app Y).fn y) = (H.ab Z).zero := by
          rw [← β.naturality, hy, (hpse Z).2.2.1]
        rcases (hH.1 hse).2 _ hHv with ⟨hx, hhx⟩
        rcases (hpse X).2.1 hx with ⟨x, hx_eq⟩
        have hβdiff : (β.app Y).fn ((F.ab Y).add y ((F.ab Y).neg ((F.map u).fn x))) =
            (H.ab Y).zero := by
          rw [abHom_map_sub, β.naturality, hx_eq, hhx, ab_add_right_neg]
        rcases (hpse Y).2.2.2 _ hβdiff with ⟨gy, hgy⟩
        refine ⟨gy, ?_⟩
        apply (hpse Z).1
        rw [α.naturality, hgy, abHom_map_sub, hy, map_vu_zero F hse, ab_neg_zero, ab_add_zero]

-- ============================================================================
-- Section 3: Part 3 — Obstruction via Finite-Dimensional F_2[ε]/(ε^2)-Modules
-- ============================================================================

private def vecZero (n : Nat) : Fin n → Bool := fun _ => false

private def vecAdd {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

private theorem vecAdd_assoc {n : Nat} (u v w : Fin n → Bool) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; simp only [vecAdd]; cases u i <;> cases v i <;> cases w i <;> rfl

private theorem vecAdd_comm {n : Nat} (u v : Fin n → Bool) :
    vecAdd u v = vecAdd v u := by
  funext i; simp only [vecAdd]; cases u i <;> cases v i <;> rfl

private theorem vecAdd_zero_left {n : Nat} (u : Fin n → Bool) :
    vecAdd (vecZero n) u = u := by
  funext i; simp only [vecAdd, vecZero]; cases u i <;> rfl

private theorem vecAdd_self {n : Nat} (u : Fin n → Bool) :
    vecAdd u u = vecZero n := by
  funext i; simp only [vecAdd, vecZero]; cases u i <;> rfl

private def vecCons (b : Bool) {n : Nat} (v : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => Fin.cases b v i

private def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (vecCons false) ++ (allVecs n).map (vecCons true)

private theorem mem_allVecs : ∀ {n : Nat} (v : Fin n → Bool), v ∈ allVecs n
  | 0, v => by
    have hv : v = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
    rw [hv]; exact List.Mem.head _
  | n + 1, v => by
    let tail : Fin n → Bool := fun j => v j.succ
    have htail : tail ∈ allVecs n := mem_allVecs tail
    have hv : v = vecCons (v ⟨0, Nat.zero_lt_succ n⟩) tail := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hv]
    cases v ⟨0, Nat.zero_lt_succ n⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem htail)
    · exact List.mem_append_right _ (List.mem_map_of_mem htail)

private def vecLeft {m n : Nat} (u : Fin (m + n) → Bool) : Fin m → Bool :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

private def vecRight {m n : Nat} (u : Fin (m + n) → Bool) : Fin n → Bool :=
  fun j => u ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩

private def vecAppend {m n : Nat} (u : Fin m → Bool) (v : Fin n → Bool) : Fin (m + n) → Bool :=
  fun i => if h : i.1 < m then u ⟨i.1, h⟩ else v ⟨i.1 - m, by omega⟩

private theorem vecLeft_append {m n : Nat} (u : Fin m → Bool) (v : Fin n → Bool) :
    vecLeft (vecAppend u v) = u := by
  funext i; simp only [vecLeft, vecAppend, i.2, ↓reduceDIte]

private theorem vecRight_append {m n : Nat} (u : Fin m → Bool) (v : Fin n → Bool) :
    vecRight (vecAppend u v) = v := by
  funext j
  simp only [vecRight, vecAppend]
  have h1 : ¬ (m + j.1 < m) := by omega
  simp only [h1, ↓reduceDIte]
  have h2 : m + j.1 - m = j.1 := Nat.add_sub_cancel_left m j.1
  congr 1; exact Fin.ext h2

private theorem vecLeft_zero (m n : Nat) : vecLeft (vecZero (m + n)) = vecZero m := rfl
private theorem vecRight_zero (m n : Nat) : vecRight (vecZero (m + n)) = vecZero n := rfl

private theorem vecLeft_add {m n : Nat} (u v : Fin (m + n) → Bool) :
    vecLeft (vecAdd u v) = vecAdd (vecLeft u) (vecLeft v) := rfl

private theorem vecRight_add {m n : Nat} (u v : Fin (m + n) → Bool) :
    vecRight (vecAdd u v) = vecAdd (vecRight u) (vecRight v) := rfl

private theorem vecAppend_zero (m n : Nat) :
    vecAppend (vecZero m) (vecZero n) = vecZero (m + n) := by
  funext i; simp only [vecAppend, vecZero]; split <;> rfl

private theorem vecAppend_add {m n : Nat} (u₁ u₂ : Fin m → Bool) (v₁ v₂ : Fin n → Bool) :
    vecAppend (vecAdd u₁ u₂) (vecAdd v₁ v₂) = vecAdd (vecAppend u₁ v₁) (vecAppend u₂ v₂) := by
  funext i; simp only [vecAppend, vecAdd]; split <;> rfl

/-- Finite-dimensional `F_2[ε]/(ε^2)`-module realized as a subquotient `V / K` of `F_2^dim`. -/
private structure DualObj where
  dim : Nat
  inV : (Fin dim → Bool) → Bool
  inK : (Fin dim → Bool) → Bool
  inV_zero : inV (vecZero dim) = true
  inV_add : ∀ u v, inV u = true → inV v = true → inV (vecAdd u v) = true
  inK_zero : inK (vecZero dim) = true
  inK_add : ∀ u v, inK u = true → inK v = true → inK (vecAdd u v) = true
  inK_sub : ∀ u, inK u = true → inV u = true
  eps : (Fin dim → Bool) → (Fin dim → Bool)
  eps_zero : eps (vecZero dim) = vecZero dim
  eps_add : ∀ u v, eps (vecAdd u v) = vecAdd (eps u) (eps v)
  eps_inV : ∀ u, inV u = true → inV (eps u) = true
  eps_inK : ∀ u, inK u = true → inK (eps u) = true
  eps_sq : ∀ u, inV u = true → inK (eps (eps u)) = true

private abbrev DualSubV (X : DualObj) := { u : Fin X.dim → Bool // X.inV u = true }

private def dualSetoid (X : DualObj) : Setoid (DualSubV X) where
  r := fun a b => X.inK (vecAdd a.1 b.1) = true
  iseqv := {
    refl := fun a => by rw [vecAdd_self]; exact X.inK_zero
    symm := fun {a b} h => by rw [vecAdd_comm]; exact h
    trans := fun {a b c} h1 h2 => by
      have h : vecAdd a.1 c.1 = vecAdd (vecAdd a.1 b.1) (vecAdd b.1 c.1) := by
        rw [vecAdd_assoc, ← vecAdd_assoc b.1, vecAdd_self, vecAdd_zero_left]
      rw [h]; exact X.inK_add _ _ h1 h2
  }

private abbrev DualCarrier (X : DualObj) := Quotient (dualSetoid X)

private def dualCarrierAdd (X : DualObj) : DualCarrier X → DualCarrier X → DualCarrier X :=
  Quotient.lift₂
    (fun a b => Quotient.mk (dualSetoid X) ⟨vecAdd a.1 b.1, X.inV_add a.1 b.1 a.2 b.2⟩)
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      have h : vecAdd (vecAdd a1.1 b1.1) (vecAdd a2.1 b2.1) =
          vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1) := by
        rw [vecAdd_assoc, ← vecAdd_assoc b1.1, vecAdd_comm b1.1 a2.1, vecAdd_assoc a2.1,
            ← vecAdd_assoc]
      change X.inK (vecAdd (vecAdd a1.1 b1.1) (vecAdd a2.1 b2.1)) = true
      rw [h]; exact X.inK_add _ _ ha hb)

private def dualCarrierAb (X : DualObj) : AbGroupData (DualCarrier X) where
  zero := Quotient.mk (dualSetoid X) ⟨vecZero X.dim, X.inV_zero⟩
  add := dualCarrierAdd X
  neg := fun x => x
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd (vecAdd a.1 b.1) c.1) (vecAdd a.1 (vecAdd b.1 c.1))) = true
    rw [vecAdd_assoc a.1 b.1 c.1, vecAdd_self]; exact X.inK_zero)
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd a.1 b.1) (vecAdd b.1 a.1)) = true
    rw [vecAdd_comm a.1 b.1, vecAdd_self]; exact X.inK_zero)
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd (vecZero X.dim) a.1) a.1) = true
    rw [vecAdd_zero_left, vecAdd_self]; exact X.inK_zero)
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd a.1 a.1) (vecZero X.dim)) = true
    rw [vecAdd_self, vecAdd_zero_left]; exact X.inK_zero)

private def dualEqBool (X : DualObj) : DualCarrier X → DualCarrier X → Bool :=
  Quotient.lift₂
    (fun a b => X.inK (vecAdd a.1 b.1))
    (fun a1 b1 a2 b2 ha hb => by
      have h : vecAdd a1.1 b1.1 =
          vecAdd (vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1)) (vecAdd a2.1 b2.1) := by
        funext i; simp only [vecAdd]
        cases a1.1 i <;> cases a2.1 i <;> cases b1.1 i <;> cases b2.1 i <;> rfl
      have h' : vecAdd a2.1 b2.1 =
          vecAdd (vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1)) (vecAdd a1.1 b1.1) := by
        funext i; simp only [vecAdd]
        cases a1.1 i <;> cases a2.1 i <;> cases b1.1 i <;> cases b2.1 i <;> rfl
      have hdiff : X.inK (vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1)) = true :=
        X.inK_add _ _ ha hb
      cases h1 : X.inK (vecAdd a1.1 b1.1) <;> cases h2 : X.inK (vecAdd a2.1 b2.1)
      · rfl
      · exfalso; rw [h] at h1; rw [X.inK_add _ _ hdiff h2] at h1; exact Bool.noConfusion h1
      · exfalso; rw [h'] at h2; rw [X.inK_add _ _ hdiff h1] at h2; exact Bool.noConfusion h2
      · rfl)

private theorem dualEqBool_true_iff (X : DualObj) (x y : DualCarrier X) :
    dualEqBool X x y = true ↔ x = y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  constructor
  · intro h; exact Quotient.sound h
  · intro h; exact Quotient.exact h

private def dualEps (X : DualObj) : AbHom (dualCarrierAb X) (dualCarrierAb X) where
  fn := Quotient.lift
    (fun a => Quotient.mk (dualSetoid X) ⟨X.eps a.1, X.eps_inV a.1 a.2⟩)
    (fun a b hab => by
      apply Quotient.sound
      change X.inK (vecAdd (X.eps a.1) (X.eps b.1)) = true
      rw [← X.eps_add]; exact X.eps_inK _ hab)
  map_zero := by
    apply Quotient.sound
    change X.inK (vecAdd (X.eps (vecZero X.dim)) (vecZero X.dim)) = true
    rw [X.eps_zero, vecAdd_self]; exact X.inK_zero
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change X.inK (vecAdd (X.eps (vecAdd a.1 b.1)) (vecAdd (X.eps a.1) (X.eps b.1))) = true
    rw [X.eps_add, vecAdd_self]; exact X.inK_zero)

private structure DualHom (X Y : DualObj) where
  hom : AbHom (dualCarrierAb X) (dualCarrierAb Y)
  comm_eps : ∀ x, hom.fn ((dualEps X).fn x) = (dualEps Y).fn (hom.fn x)

private theorem dualHom_ext {X Y : DualObj} {f g : DualHom X Y}
    (h : ∀ x, f.hom.fn x = g.hom.fn x) : f = g := by
  cases f; cases g; simp only [DualHom.mk.injEq]; exact abHom_ext h

private def dualHomAb (X Y : DualObj) : AbGroupData (DualHom X Y) where
  zero := {
    hom := AbHom.zero (dualCarrierAb X) (dualCarrierAb Y)
    comm_eps := fun _ => (dualEps Y).map_zero.symm
  }
  add := fun f g => {
    hom := AbHom.add f.hom g.hom
    comm_eps := fun x => by
      change (dualCarrierAb Y).add (f.hom.fn ((dualEps X).fn x)) (g.hom.fn ((dualEps X).fn x)) =
        (dualEps Y).fn ((dualCarrierAb Y).add (f.hom.fn x) (g.hom.fn x))
      rw [f.comm_eps, g.comm_eps, (dualEps Y).map_add]
  }
  neg := fun f => f
  add_assoc := fun f g h => dualHom_ext (fun x => (dualCarrierAb Y).add_assoc _ _ _)
  add_comm := fun f g => dualHom_ext (fun x => (dualCarrierAb Y).add_comm _ _)
  zero_add := fun f => dualHom_ext (fun x => (dualCarrierAb Y).zero_add _)
  add_left_neg := fun f => dualHom_ext (fun x => (dualCarrierAb Y).add_left_neg _)

private def dualId (X : DualObj) : DualHom X X where
  hom := AbHom.id (dualCarrierAb X)
  comm_eps := fun _ => rfl

private def dualComp {X Y Z : DualObj} (g : DualHom Y Z) (f : DualHom X Y) : DualHom X Z where
  hom := AbHom.comp g.hom f.hom
  comm_eps := fun x => by
    change g.hom.fn (f.hom.fn ((dualEps X).fn x)) = (dualEps Z).fn (g.hom.fn (f.hom.fn x))
    rw [f.comm_eps, g.comm_eps]

private def dualZeroObj : DualObj where
  dim := 0
  inV := fun _ => true
  inK := fun _ => true
  inV_zero := rfl
  inV_add := fun _ _ _ _ => rfl
  inK_zero := rfl
  inK_add := fun _ _ _ _ => rfl
  inK_sub := fun _ _ => rfl
  eps := fun _ => vecZero 0
  eps_zero := rfl
  eps_add := fun _ _ => rfl
  eps_inV := fun _ _ => rfl
  eps_inK := fun _ _ => rfl
  eps_sq := fun _ _ => rfl

private def dualBiprodObj (X Y : DualObj) : DualObj where
  dim := X.dim + Y.dim
  inV := fun u => X.inV (vecLeft u) && Y.inV (vecRight u)
  inK := fun u => X.inK (vecLeft u) && Y.inK (vecRight u)
  inV_zero := by simp only [vecLeft_zero, vecRight_zero, X.inV_zero, Y.inV_zero]; rfl
  inV_add := fun u v hu hv => by
    simp only [Bool.and_eq_true] at hu hv ⊢
    exact ⟨X.inV_add _ _ hu.1 hv.1, Y.inV_add _ _ hu.2 hv.2⟩
  inK_zero := by simp only [vecLeft_zero, vecRight_zero, X.inK_zero, Y.inK_zero]; rfl
  inK_add := fun u v hu hv => by
    simp only [Bool.and_eq_true] at hu hv ⊢
    exact ⟨X.inK_add _ _ hu.1 hv.1, Y.inK_add _ _ hu.2 hv.2⟩
  inK_sub := fun u hu => by
    simp only [Bool.and_eq_true] at hu ⊢
    exact ⟨X.inK_sub _ hu.1, Y.inK_sub _ hu.2⟩
  eps := fun u => vecAppend (X.eps (vecLeft u)) (Y.eps (vecRight u))
  eps_zero := by rw [vecLeft_zero, vecRight_zero, X.eps_zero, Y.eps_zero, vecAppend_zero]
  eps_add := fun u v => by
    rw [vecLeft_add, vecRight_add, X.eps_add, Y.eps_add, vecAppend_add]
  eps_inV := fun u hu => by
    simp only [Bool.and_eq_true, vecLeft_append, vecRight_append] at hu ⊢
    exact ⟨X.eps_inV _ hu.1, Y.eps_inV _ hu.2⟩
  eps_inK := fun u hu => by
    simp only [Bool.and_eq_true, vecLeft_append, vecRight_append] at hu ⊢
    exact ⟨X.eps_inK _ hu.1, Y.eps_inK _ hu.2⟩
  eps_sq := fun u hu => by
    simp only [Bool.and_eq_true, vecLeft_append, vecRight_append] at hu ⊢
    exact ⟨X.eps_sq _ hu.1, Y.eps_sq _ hu.2⟩

private def dualBiprod (X Y : DualObj) :
    BiprodData DualHom dualHomAb dualId (@dualComp) X Y where
  obj := dualBiprodObj X Y
  i1 := {
    hom := {
      fn := Quotient.lift
        (fun a => Quotient.mk (dualSetoid (dualBiprodObj X Y))
          ⟨vecAppend a.1 (vecZero Y.dim), by
            change (X.inV (vecLeft _) && Y.inV (vecRight _)) = true
            rw [vecLeft_append, vecRight_append, a.2, Y.inV_zero]; rfl⟩)
        (fun a b hab => by
          apply Quotient.sound
          change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
          dsimp only [dualBiprodObj]
          rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
              vecRight_append, vecRight_append, vecAdd_self, hab, Y.inK_zero]; rfl)
      map_zero := by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [dualBiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_append, vecRight_append, vecLeft_zero, vecRight_zero,
            vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [dualBiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
            vecLeft_append, vecRight_append, vecRight_append, vecRight_append,
            vecAdd_self, vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl)
    }
    comm_eps := fun x => Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [dualBiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append, vecLeft_append,
          vecRight_append, vecRight_append, vecRight_append, Y.eps_zero, vecAdd_self, vecAdd_self,
          X.inK_zero, Y.inK_zero]; rfl)
  }
  i2 := {
    hom := {
      fn := Quotient.lift
        (fun b => Quotient.mk (dualSetoid (dualBiprodObj X Y))
          ⟨vecAppend (vecZero X.dim) b.1, by
            change (X.inV (vecLeft _) && Y.inV (vecRight _)) = true
            rw [vecLeft_append, vecRight_append, X.inV_zero, b.2]; rfl⟩)
        (fun a b hab => by
          apply Quotient.sound
          change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
          dsimp only [dualBiprodObj]
          rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
              vecRight_append, vecRight_append, vecAdd_self, X.inK_zero, hab]; rfl)
      map_zero := by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [dualBiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_append, vecRight_append, vecLeft_zero, vecRight_zero,
            vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [dualBiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
            vecLeft_append, vecRight_append, vecRight_append, vecRight_append,
            vecAdd_self, vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl)
    }
    comm_eps := fun x => Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [dualBiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append, vecLeft_append,
          vecRight_append, vecRight_append, vecRight_append, X.eps_zero, vecAdd_self, vecAdd_self,
          X.inK_zero, Y.inK_zero]; rfl)
  }
  p1 := {
    hom := {
      fn := Quotient.lift
        (fun a => Quotient.mk (dualSetoid X)
          ⟨vecLeft a.1, (Bool.and_eq_true _ _ |>.mp a.2).1⟩)
        (fun a b hab => by
          apply Quotient.sound
          exact (Bool.and_eq_true _ _ |>.mp hab).1)
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
    }
    comm_eps := fun x => Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change X.inK (vecAdd (vecLeft (vecAppend _ _)) _) = true
      rw [vecLeft_append, vecAdd_self]; exact X.inK_zero)
  }
  p2 := {
    hom := {
      fn := Quotient.lift
        (fun a => Quotient.mk (dualSetoid Y)
          ⟨vecRight a.1, (Bool.and_eq_true _ _ |>.mp a.2).2⟩)
        (fun a b hab => by
          apply Quotient.sound
          exact (Bool.and_eq_true _ _ |>.mp hab).2)
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
    }
    comm_eps := fun x => Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change Y.inK (vecAdd (vecRight (vecAppend _ _)) _) = true
      rw [vecRight_append, vecAdd_self]; exact Y.inK_zero)
  }
  p1_i1 := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecLeft (vecAppend a.1 _)) a.1) = true
    rw [vecLeft_append, vecAdd_self]; exact X.inK_zero))
  p2_i2 := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change Y.inK (vecAdd (vecRight (vecAppend _ a.1)) a.1) = true
    rw [vecRight_append, vecAdd_self]; exact Y.inK_zero))
  p1_i2 := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecLeft (vecAppend (vecZero X.dim) a.1)) (vecZero X.dim)) = true
    rw [vecLeft_append, vecAdd_self]; exact X.inK_zero))
  p2_i1 := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change Y.inK (vecAdd (vecRight (vecAppend a.1 (vecZero Y.dim))) (vecZero Y.dim)) = true
    rw [vecRight_append, vecAdd_self]; exact Y.inK_zero))
  decomp := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
    dsimp only [dualBiprodObj]
    rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add,
        vecLeft_append, vecLeft_append, vecRight_append, vecRight_append,
        vecAdd_comm (vecLeft a.1) (vecZero X.dim), vecAdd_zero_left, vecAdd_self,
        vecAdd_zero_left, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl))

-- Kernel in DualObj
private def dualKerObj {X Y : DualObj} (f : DualHom X Y) : DualObj where
  dim := X.dim
  inV := fun u =>
    if h : X.inV u = true then
      dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) ⟨u, h⟩)) (dualCarrierAb Y).zero
    else false
  inK := X.inK
  inV_zero := by
    simp only [X.inV_zero, ↓reduceDIte]
    exact (dualEqBool_true_iff Y _ _).mpr f.hom.map_zero
  inV_add := fun u v hu hv => by
    split at hu
    · split at hv
      · rename_i huV hvV
        have huvV := X.inV_add u v huV hvV
        simp only [huvV, ↓reduceDIte]
        have hfu := (dualEqBool_true_iff Y _ _).mp hu
        have hfv := (dualEqBool_true_iff Y _ _).mp hv
        apply (dualEqBool_true_iff Y _ _).mpr
        have hsum : Quotient.mk (dualSetoid X) ⟨vecAdd u v, huvV⟩ =
            (dualCarrierAb X).add (Quotient.mk (dualSetoid X) ⟨u, huV⟩)
              (Quotient.mk (dualSetoid X) ⟨v, hvV⟩) := rfl
        rw [hsum, f.hom.map_add, hfu, hfv, (dualCarrierAb Y).zero_add]
      · exact Bool.noConfusion hv
    · exact Bool.noConfusion hu
  inK_zero := X.inK_zero
  inK_add := X.inK_add
  inK_sub := fun u hu => by
    have huV := X.inK_sub u hu
    simp only [huV, ↓reduceDIte]
    apply (dualEqBool_true_iff Y _ _).mpr
    have hz : Quotient.mk (dualSetoid X) ⟨u, huV⟩ = (dualCarrierAb X).zero := by
      apply Quotient.sound
      change X.inK (vecAdd u (vecZero X.dim)) = true
      rw [vecAdd_comm, vecAdd_zero_left]; exact hu
    rw [hz, f.hom.map_zero]
  eps := X.eps
  eps_zero := X.eps_zero
  eps_add := X.eps_add
  eps_inV := fun u hu => by
    split at hu
    · rename_i huV
      have heV := X.eps_inV u huV
      simp only [heV, ↓reduceDIte]
      have hfu := (dualEqBool_true_iff Y _ _).mp hu
      apply (dualEqBool_true_iff Y _ _).mpr
      have heps : Quotient.mk (dualSetoid X) ⟨X.eps u, heV⟩ =
          (dualEps X).fn (Quotient.mk (dualSetoid X) ⟨u, huV⟩) := rfl
      rw [heps, f.comm_eps, hfu, (dualEps Y).map_zero]
    · exact Bool.noConfusion hu
  eps_inK := X.eps_inK
  eps_sq := fun u hu => by
    split at hu
    · rename_i huV; exact X.eps_sq u huV
    · exact Bool.noConfusion hu

private theorem dualKerObj_inV_mem {X Y : DualObj} (f : DualHom X Y) (u : Fin X.dim → Bool)
    (hu : (dualKerObj f).inV u = true) :
    ∃ hV : X.inV u = true,
      f.hom.fn (Quotient.mk (dualSetoid X) ⟨u, hV⟩) = (dualCarrierAb Y).zero := by
  change (if h : X.inV u = true then
      dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) ⟨u, h⟩)) (dualCarrierAb Y).zero
    else false) = true at hu
  split at hu
  · rename_i hV; exact ⟨hV, (dualEqBool_true_iff Y _ _).mp hu⟩
  · exact Bool.noConfusion hu

private def dualKerIota {X Y : DualObj} (f : DualHom X Y) : DualHom (dualKerObj f) X where
  hom := {
    fn := Quotient.lift
      (fun a => Quotient.mk (dualSetoid X) ⟨a.1, (dualKerObj_inV_mem f a.1 a.2).1⟩)
      (fun _ _ hab => Quotient.sound hab)
    map_zero := rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
  }
  comm_eps := fun x => Quotient.inductionOn x (fun _ => rfl)

private theorem dualKerIota_inj {X Y : DualObj} (f : DualHom X Y) :
    ∀ x₁ x₂, (dualKerIota f).hom.fn x₁ = (dualKerIota f).hom.fn x₂ → x₁ = x₂ := by
  intro x₁ x₂
  refine Quotient.inductionOn₂ x₁ x₂ (fun a b h => ?_)
  change Quotient.mk (dualSetoid X) _ = Quotient.mk (dualSetoid X) _ at h
  exact Quotient.sound (Quotient.exact (s := dualSetoid X) h)

private def dualToKer {X Y : DualObj} (f : DualHom X Y) :
    DualCarrier X → DualCarrier (dualKerObj f) :=
  Quotient.lift
    (fun a =>
      if h : dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) a)) (dualCarrierAb Y).zero = true
      then Quotient.mk (dualSetoid (dualKerObj f))
        ⟨a.1, by
          change (if hV : X.inV a.1 = true then
              dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) ⟨a.1, hV⟩)) (dualCarrierAb Y).zero
            else false) = true
          simp only [a.2, ↓reduceDIte]; exact h⟩
      else (dualCarrierAb (dualKerObj f)).zero)
    (fun a b hab => by
      have heq : Quotient.mk (dualSetoid X) a = Quotient.mk (dualSetoid X) b := Quotient.sound hab
      simp only [heq]
      split
      · exact Quotient.sound hab
      · rfl)

private theorem dualKerIota_toKer {X Y : DualObj} (f : DualHom X Y) (x : DualCarrier X)
    (hx : f.hom.fn x = (dualCarrierAb Y).zero) :
    (dualKerIota f).hom.fn (dualToKer f x) = x := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hbool : dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) a)) (dualCarrierAb Y).zero = true :=
    (dualEqBool_true_iff Y _ _).mpr ha
  change (dualKerIota f).hom.fn (if h : _ then _ else _) = _
  simp only [hbool, ↓reduceDIte]
  rfl

private def dualKer {X Y : DualObj} (f : DualHom X Y) :
    KernelData DualHom dualHomAb (@dualComp) f where
  obj := dualKerObj f
  iota := dualKerIota f
  comp_zero := dualHom_ext (fun x => Quotient.inductionOn x (fun a => (dualKerObj_inV_mem f a.1 a.2).2))
  lift := fun {W} g hg =>
    have hfg : ∀ w, f.hom.fn (g.hom.fn w) = (dualCarrierAb Y).zero :=
      fun w => congrArg (fun (τ : DualHom W Y) => τ.hom.fn w) hg
    {
      hom := {
        fn := fun w => dualToKer f (g.hom.fn w)
        map_zero := by
          apply dualKerIota_inj f
          rw [dualKerIota_toKer f _ (hfg _), g.hom.map_zero, (dualKerIota f).hom.map_zero]
        map_add := fun w₁ w₂ => by
          apply dualKerIota_inj f
          rw [dualKerIota_toKer f _ (hfg _), (dualKerIota f).hom.map_add,
              dualKerIota_toKer f _ (hfg _), dualKerIota_toKer f _ (hfg _), g.hom.map_add]
      }
      comm_eps := fun w => by
        apply dualKerIota_inj f
        rw [dualKerIota_toKer f _ (hfg _), (dualKerIota f).comm_eps,
            dualKerIota_toKer f _ (hfg _), g.comm_eps]
    }
  lift_spec := fun {W} g hg => by
    apply dualHom_ext
    intro w
    exact dualKerIota_toKer f (g.hom.fn w) (congrArg (fun (τ : DualHom W Y) => τ.hom.fn w) hg)
  lift_uniq := fun {W} g hg u hu => by
    apply dualHom_ext
    intro w
    apply dualKerIota_inj f
    have h1 := congrArg (fun (τ : DualHom W X) => τ.hom.fn w) hu
    change (dualKerIota f).hom.fn (u.hom.fn w) = g.hom.fn w at h1
    rw [h1]
    exact (dualKerIota_toKer f (g.hom.fn w) (congrArg (fun (τ : DualHom W Y) => τ.hom.fn w) hg)).symm

-- Cokernel in DualObj
private def dualImPred {X Y : DualObj} (f : DualHom X Y) (v : Fin Y.dim → Bool) : Bool :=
  if hv : Y.inV v = true then
    (allVecs X.dim).any (fun u =>
      if hu : X.inV u = true then
        dualEqBool Y (f.hom.fn (Quotient.mk (dualSetoid X) ⟨u, hu⟩))
          (Quotient.mk (dualSetoid Y) ⟨v, hv⟩)
      else false)
  else false

private theorem dualImPred_true_iff {X Y : DualObj} (f : DualHom X Y) (v : Fin Y.dim → Bool)
    (hv : Y.inV v = true) :
    dualImPred f v = true ↔
      ∃ x : DualCarrier X, f.hom.fn x = Quotient.mk (dualSetoid Y) ⟨v, hv⟩ := by
  simp only [dualImPred, hv, ↓reduceDIte, List.any_eq_true]
  constructor
  · rintro ⟨u, _, h⟩
    split at h
    · rename_i hu
      exact ⟨Quotient.mk (dualSetoid X) ⟨u, hu⟩, (dualEqBool_true_iff Y _ _).mp h⟩
    · exact Bool.noConfusion h
  · rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    refine ⟨a.1, mem_allVecs a.1, ?_⟩
    simp only [a.2, ↓reduceDIte]
    exact (dualEqBool_true_iff Y _ _).mpr ha

private def dualCokerObj {X Y : DualObj} (f : DualHom X Y) : DualObj where
  dim := Y.dim
  inV := Y.inV
  inK := fun v => Y.inK v || dualImPred f v
  inV_zero := Y.inV_zero
  inV_add := Y.inV_add
  inK_zero := by rw [Y.inK_zero]; rfl
  inK_add := fun u v hu hv => by
    have huV : Y.inV u = true := by
      cases h1 : Y.inK u
      · rw [h1, Bool.false_or] at hu
        simp only [dualImPred] at hu
        split at hu
        · assumption
        · exact Bool.noConfusion hu
      · exact Y.inK_sub u h1
    have hvV : Y.inV v = true := by
      cases h1 : Y.inK v
      · rw [h1, Bool.false_or] at hv
        simp only [dualImPred] at hv
        split at hv
        · assumption
        · exact Bool.noConfusion hv
      · exact Y.inK_sub v h1
    have huvV := Y.inV_add u v huV hvV
    have hxu : ∃ x : DualCarrier X, f.hom.fn x = Quotient.mk (dualSetoid Y) ⟨u, huV⟩ := by
      cases h1 : Y.inK u
      · rw [h1, Bool.false_or] at hu; exact (dualImPred_true_iff f u huV).mp hu
      · refine ⟨(dualCarrierAb X).zero, ?_⟩
        rw [f.hom.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) u) = true
        rw [vecAdd_zero_left]; exact h1
    have hxv : ∃ x : DualCarrier X, f.hom.fn x = Quotient.mk (dualSetoid Y) ⟨v, hvV⟩ := by
      cases h1 : Y.inK v
      · rw [h1, Bool.false_or] at hv; exact (dualImPred_true_iff f v hvV).mp hv
      · refine ⟨(dualCarrierAb X).zero, ?_⟩
        rw [f.hom.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) v) = true
        rw [vecAdd_zero_left]; exact h1
    rcases hxu with ⟨x1, hx1⟩
    rcases hxv with ⟨x2, hx2⟩
    have hsum : dualImPred f (vecAdd u v) = true := by
      rw [dualImPred_true_iff f (vecAdd u v) huvV]
      refine ⟨(dualCarrierAb X).add x1 x2, ?_⟩
      rw [f.hom.map_add, hx1, hx2]; rfl
    rw [hsum, Bool.or_true]
  inK_sub := fun u hu => by
    cases h1 : Y.inK u
    · rw [h1, Bool.false_or] at hu
      simp only [dualImPred] at hu
      split at hu
      · assumption
      · exact Bool.noConfusion hu
    · exact Y.inK_sub u h1
  eps := Y.eps
  eps_zero := Y.eps_zero
  eps_add := Y.eps_add
  eps_inV := Y.eps_inV
  eps_inK := fun u hu => by
    cases h1 : Y.inK u
    · rw [h1, Bool.false_or] at hu
      have huV : Y.inV u = true := by
        simp only [dualImPred] at hu
        split at hu
        · assumption
        · exact Bool.noConfusion hu
      rcases (dualImPred_true_iff f u huV).mp hu with ⟨x, hx⟩
      have heps : dualImPred f (Y.eps u) = true := by
        rw [dualImPred_true_iff f (Y.eps u) (Y.eps_inV u huV)]
        refine ⟨(dualEps X).fn x, ?_⟩
        rw [f.comm_eps, hx]; rfl
      rw [heps, Bool.or_true]
    · rw [Y.eps_inK u h1, Bool.true_or]
  eps_sq := fun u hu => by rw [Y.eps_sq u hu, Bool.true_or]

private def dualCokerPi {X Y : DualObj} (f : DualHom X Y) : DualHom Y (dualCokerObj f) where
  hom := {
    fn := Quotient.lift
      (fun b => Quotient.mk (dualSetoid (dualCokerObj f)) b)
      (fun a b hab => by
        apply Quotient.sound
        change (Y.inK (vecAdd a.1 b.1) || dualImPred f (vecAdd a.1 b.1)) = true
        rw [hab, Bool.true_or])
    map_zero := rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
  }
  comm_eps := fun x => Quotient.inductionOn x (fun _ => rfl)

private def dualCoker {X Y : DualObj} (f : DualHom X Y) :
    CokernelData DualHom dualHomAb (@dualComp) f where
  obj := dualCokerObj f
  pi := dualCokerPi f
  comp_zero := dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    change (dualCokerPi f).hom.fn (f.hom.fn (Quotient.mk (dualSetoid X) a)) =
      (dualCarrierAb (dualCokerObj f)).zero
    generalize hy : f.hom.fn (Quotient.mk (dualSetoid X) a) = y
    refine Quotient.inductionOn y (fun b hb => ?_) hy
    apply Quotient.sound
    change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || dualImPred f (vecAdd b.1 (vecZero Y.dim))) = true
    rw [vecAdd_comm, vecAdd_zero_left]
    have him : dualImPred f b.1 = true :=
      (dualImPred_true_iff f b.1 b.2).mpr ⟨Quotient.mk (dualSetoid X) a, hb⟩
    rw [him, Bool.or_true]))
  desc := fun {W} g hg =>
    have hgf : ∀ x, g.hom.fn (f.hom.fn x) = (dualCarrierAb W).zero :=
      fun x => congrArg (fun (τ : DualHom X W) => τ.hom.fn x) hg
    {
      hom := {
        fn := Quotient.lift
          (fun b => g.hom.fn (Quotient.mk (dualSetoid Y) b))
          (fun a b hab => by
            change (Y.inK (vecAdd a.1 b.1) || dualImPred f (vecAdd a.1 b.1)) = true at hab
            cases h1 : Y.inK (vecAdd a.1 b.1)
            · rw [h1, Bool.false_or] at hab
              rcases (dualImPred_true_iff f (vecAdd a.1 b.1) (Y.inV_add a.1 b.1 a.2 b.2)).mp hab with ⟨x, hx⟩
              have hdiff : (dualCarrierAb W).add (g.hom.fn (Quotient.mk (dualSetoid Y) a))
                  (g.hom.fn (Quotient.mk (dualSetoid Y) b)) = (dualCarrierAb W).zero := by
                rw [← g.hom.map_add]
                change g.hom.fn (Quotient.mk (dualSetoid Y) ⟨vecAdd a.1 b.1, _⟩) = _
                rw [← hx, hgf x]
              exact ab_eq_of_sub_eq_zero (dualCarrierAb W) hdiff
            · exact congrArg g.hom.fn (Quotient.sound h1))
        map_zero := g.hom.map_zero
        map_add := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ (fun a b => by
          change g.hom.fn ((dualCarrierAb Y).add (Quotient.mk (dualSetoid Y) a) (Quotient.mk (dualSetoid Y) b)) = _
          exact g.hom.map_add _ _)
      }
      comm_eps := fun y => Quotient.inductionOn y (fun b => by
        change g.hom.fn ((dualEps Y).fn (Quotient.mk (dualSetoid Y) b)) = _
        exact g.comm_eps _)
    }
  desc_spec := fun {W} g _ => dualHom_ext (fun y => Quotient.inductionOn y (fun _ => rfl))
  desc_uniq := fun {W} g _ u hu => dualHom_ext (fun y => Quotient.inductionOn y (fun b => by
    exact congrArg (fun (τ : DualHom Y W) => τ.hom.fn (Quotient.mk (dualSetoid Y) b)) hu))

private theorem dual_mono_inj {X Y : DualObj} (f : DualHom X Y)
    (hmono : ∀ {W : DualObj} (g₁ g₂ : DualHom W X), dualComp f g₁ = dualComp f g₂ → g₁ = g₂) :
    ∀ x₁ x₂, f.hom.fn x₁ = f.hom.fn x₂ → x₁ = x₂ := by
  apply abHom_inj_of_ker_zero
  intro x hx
  have h1 : dualComp f (dualKer f).iota = dualComp f (dualHomAb (dualKerObj f) X).zero := by
    rw [(dualKer f).comp_zero]
    exact dualHom_ext (fun _ => f.hom.map_zero.symm)
  have h2 := hmono (dualKer f).iota (dualHomAb (dualKerObj f) X).zero h1
  have h3 := congrArg (fun (τ : DualHom (dualKerObj f) X) => τ.hom.fn (dualToKer f x)) h2
  change (dualKerIota f).hom.fn (dualToKer f x) = (dualCarrierAb X).zero at h3
  rw [dualKerIota_toKer f x hx] at h3
  exact h3

private theorem dual_epi_surj {X Y : DualObj} (f : DualHom X Y)
    (hepi : ∀ {W : DualObj} (g₁ g₂ : DualHom Y W), dualComp g₁ f = dualComp g₂ f → g₁ = g₂) :
    ∀ y, ∃ x, f.hom.fn x = y := by
  have h1 : dualComp (dualCoker f).pi f = dualComp (dualHomAb Y (dualCokerObj f)).zero f := by
    rw [(dualCoker f).comp_zero]
    exact dualHom_ext (fun _ => rfl)
  have h2 := hepi (dualCoker f).pi (dualHomAb Y (dualCokerObj f)).zero h1
  intro y
  refine Quotient.inductionOn y (fun b => ?_)
  have h3 := congrArg (fun (τ : DualHom Y (dualCokerObj f)) => τ.hom.fn (Quotient.mk (dualSetoid Y) b)) h2
  have h4 := Quotient.exact h3
  change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || dualImPred f (vecAdd b.1 (vecZero Y.dim))) = true at h4
  rw [vecAdd_comm, vecAdd_zero_left] at h4
  cases hk : Y.inK b.1
  · rw [hk, Bool.false_or] at h4
    exact (dualImPred_true_iff f b.1 b.2).mp h4
  · refine ⟨(dualCarrierAb X).zero, ?_⟩
    rw [f.hom.map_zero]
    apply Quotient.sound
    change Y.inK (vecAdd (vecZero Y.dim) b.1) = true
    rw [vecAdd_zero_left]; exact hk

private noncomputable abbrev F2DualMod : AbCat where
  Obj := DualObj
  Hom := DualHom
  homAb := dualHomAb
  id := dualId
  comp := @dualComp
  id_comp := fun _ => dualHom_ext (fun _ => rfl)
  comp_id := fun _ => dualHom_ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => dualHom_ext (fun _ => rfl)
  comp_add_left := fun _ _ _ => dualHom_ext (fun _ => rfl)
  comp_add_right := fun g f₁ f₂ => dualHom_ext (fun x => g.hom.map_add (f₁.hom.fn x) (f₂.hom.fn x))
  zeroObj := dualZeroObj
  zeroObj_from := fun X f => dualHom_ext (fun x => Quotient.inductionOn x (fun a => by
    have ha : Quotient.mk (dualSetoid dualZeroObj) a = (dualCarrierAb dualZeroObj).zero :=
      Quotient.sound rfl
    rw [ha, f.hom.map_zero]; rfl))
  zeroObj_to := fun X f => dualHom_ext (fun _ => Quotient.inductionOn (f.hom.fn _) (fun _ =>
    Quotient.sound rfl))
  biprod := dualBiprod
  ker := @dualKer
  coker := @dualCoker
  mono_is_ker := fun {X Y} f hmono {W} g hg => by
    have hinj := dual_mono_inj f hmono
    have him : ∀ w, ∃ x, f.hom.fn x = g.hom.fn w := by
      intro w
      have hw : (dualCokerPi f).hom.fn (g.hom.fn w) = (dualCarrierAb (dualCokerObj f)).zero :=
        congrArg (fun (τ : DualHom W (dualCokerObj f)) => τ.hom.fn w) hg
      generalize hy : g.hom.fn w = y
      have hwy : (dualCokerPi f).hom.fn y = (dualCarrierAb (dualCokerObj f)).zero := by
        rw [← hy]; exact hw
      refine Quotient.inductionOn y (fun b hwb hb => ?_) hwy hy
      have h4 := Quotient.exact hwb
      change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || dualImPred f (vecAdd b.1 (vecZero Y.dim))) = true at h4
      rw [vecAdd_comm, vecAdd_zero_left] at h4
      cases hk : Y.inK b.1
      · rw [hk, Bool.false_or] at h4
        rcases (dualImPred_true_iff f b.1 b.2).mp h4 with ⟨x, hx⟩
        exact ⟨x, by rw [hx, ← hb]⟩
      · refine ⟨(dualCarrierAb X).zero, ?_⟩
        rw [f.hom.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) b.1) = true
        rw [vecAdd_zero_left]; exact hk
    let ufn : DualCarrier W → DualCarrier X := fun w => Classical.choose (him w)
    have hufn : ∀ w, f.hom.fn (ufn w) = g.hom.fn w := fun w => Classical.choose_spec (him w)
    refine ⟨{
      hom := {
        fn := ufn
        map_zero := hinj _ _ (by rw [hufn, g.hom.map_zero, f.hom.map_zero])
        map_add := fun w₁ w₂ => hinj _ _ (by rw [hufn, f.hom.map_add, hufn, hufn, g.hom.map_add])
      }
      comm_eps := fun w => hinj _ _ (by rw [hufn, f.comm_eps, hufn, g.comm_eps])
    }, dualHom_ext hufn⟩
  epi_is_coker := fun {X Y} f hepi {W} g hg => by
    have hsurj := dual_epi_surj f hepi
    have hker : ∀ x, f.hom.fn x = (dualCarrierAb Y).zero → g.hom.fn x = (dualCarrierAb W).zero := by
      intro x hx
      have h1 := congrArg (fun (τ : DualHom (dualKerObj f) W) => τ.hom.fn (dualToKer f x)) hg
      change g.hom.fn ((dualKerIota f).hom.fn (dualToKer f x)) = (dualCarrierAb W).zero at h1
      rw [dualKerIota_toKer f x hx] at h1
      exact h1
    have hwd : ∀ x₁ x₂, f.hom.fn x₁ = f.hom.fn x₂ → g.hom.fn x₁ = g.hom.fn x₂ := by
      intro x₁ x₂ h
      apply ab_eq_of_sub_eq_zero (dualCarrierAb W)
      change (dualCarrierAb W).add (g.hom.fn x₁) (g.hom.fn x₂) = (dualCarrierAb W).zero
      rw [← g.hom.map_add]
      apply hker
      rw [f.hom.map_add, h]
      exact (dualCarrierAb Y).add_left_neg _
    let ufn : DualCarrier Y → DualCarrier W := fun y => g.hom.fn (Classical.choose (hsurj y))
    have hufn : ∀ x, ufn (f.hom.fn x) = g.hom.fn x :=
      fun x => hwd _ x (Classical.choose_spec (hsurj (f.hom.fn x)))
    refine ⟨{
      hom := {
        fn := ufn
        map_zero := by
          have h := hufn (dualCarrierAb X).zero
          rw [f.hom.map_zero, g.hom.map_zero] at h
          exact h
        map_add := fun y₁ y₂ => by
          rcases hsurj y₁ with ⟨x₁, rfl⟩
          rcases hsurj y₂ with ⟨x₂, rfl⟩
          rw [← f.hom.map_add, hufn, hufn, hufn, g.hom.map_add]
      }
      comm_eps := fun y => by
        rcases hsurj y with ⟨x, rfl⟩
        change ufn ((dualEps Y).fn (f.hom.fn x)) = (dualEps W).fn (ufn (f.hom.fn x))
        rw [← f.comm_eps, hufn, hufn, g.comm_eps]
    }, dualHom_ext hufn⟩

private noncomputable def dualForget : AddFunctor F2DualMod where
  obj := DualCarrier
  ab := dualCarrierAb
  map := fun f => f.hom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl

private theorem dualForget_exact : IsExact dualForget := by
  refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse z => ?_⟩
  · exact dual_mono_inj u hse.1
  · intro y hy
    rcases hse.2.2.2 (dualKer v).iota (dualKer v).comp_zero with ⟨h, hh⟩
    refine ⟨h.hom.fn (dualToKer v y), ?_⟩
    have h1 := congrArg (fun (τ : DualHom (dualKerObj v) Y) => τ.hom.fn (dualToKer v y)) hh
    change u.hom.fn (h.hom.fn (dualToKer v y)) = (dualKerIota v).hom.fn (dualToKer v y) at h1
    change u.hom.fn (h.hom.fn (dualToKer v y)) = y
    rw [h1, dualKerIota_toKer v y hy]
  · exact dual_epi_surj v hse.2.1 z

private noncomputable def dualEta : NatTrans dualForget dualForget where
  app := dualEps
  naturality := fun f x => (f.comm_eps x).symm

private def dualEpsEndo (X : DualObj) : DualHom X X where
  hom := dualEps X
  comm_eps := fun _ => rfl

private def dualObjR : DualObj where
  dim := 2
  inV := fun _ => true
  inK := fun u => !(u ⟨0, Nat.zero_lt_succ _⟩) && !(u ⟨1, Nat.lt_succ_self 1⟩)
  inV_zero := rfl
  inV_add := fun _ _ _ _ => rfl
  inK_zero := rfl
  inK_add := fun u v hu hv => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu hv ⊢
    simp only [vecAdd, hu.1, hu.2, hv.1, hv.2]; exact ⟨rfl, rfl⟩
  inK_sub := fun _ _ => rfl
  eps := fun u i => if i.1 = 0 then false else u ⟨0, Nat.zero_lt_succ _⟩
  eps_zero := by funext i; dsimp [vecZero]; split <;> rfl
  eps_add := fun u v => by funext i; dsimp [vecAdd]; split <;> rfl
  eps_inV := fun _ _ => rfl
  eps_inK := fun u hu => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
    simp only [hu.1]; exact ⟨rfl, rfl⟩
  eps_sq := fun _ _ => rfl

private def dualObjS : DualObj where
  dim := 1
  inV := fun _ => true
  inK := fun u => !(u ⟨0, Nat.zero_lt_succ _⟩)
  inV_zero := rfl
  inV_add := fun _ _ _ _ => rfl
  inK_zero := rfl
  inK_add := fun u v hu hv => by
    simp only [Bool.not_eq_true'] at hu hv ⊢
    simp only [vecAdd, hu, hv]; rfl
  inK_sub := fun _ _ => rfl
  eps := fun _ => vecZero 1
  eps_zero := rfl
  eps_add := fun _ _ => rfl
  eps_inV := fun _ _ => rfl
  eps_inK := fun _ _ => rfl
  eps_sq := fun _ _ => rfl

private def dualIotaSR : DualHom dualObjS dualObjR where
  hom := {
    fn := Quotient.lift
      (fun a => Quotient.mk (dualSetoid dualObjR)
        ⟨fun i => if i.1 = 0 then false else a.1 ⟨0, Nat.zero_lt_succ _⟩, rfl⟩)
      (fun a b hab => by
        apply Quotient.sound
        change (!(xor false false) && !(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (b.1 ⟨0, Nat.zero_lt_succ _⟩))) = true
        exact hab)
    map_zero := by
      apply Quotient.sound
      change !(xor false false) && !(xor false false) = true
      rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
      apply Quotient.sound
      change (!(xor false false) &&
        !(xor (xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (b.1 ⟨0, Nat.zero_lt_succ _⟩))
              (xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (b.1 ⟨0, Nat.zero_lt_succ _⟩)))) = true
      cases a.1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases b.1 ⟨0, Nat.zero_lt_succ _⟩ <;> rfl)
  }
  comm_eps := fun x => Quotient.inductionOn x (fun _ => by
    apply Quotient.sound
    change !(xor false false) && !(xor false false) = true
    rfl)

private def dualPiRS : DualHom dualObjR dualObjS where
  hom := {
    fn := Quotient.lift
      (fun a => Quotient.mk (dualSetoid dualObjS) ⟨fun _ => a.1 ⟨0, Nat.zero_lt_succ _⟩, rfl⟩)
      (fun a b hab => by
        apply Quotient.sound
        exact (Bool.and_eq_true _ _ |>.mp hab).1)
    map_zero := rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
  }
  comm_eps := fun x => Quotient.inductionOn x (fun _ => by
    apply Quotient.sound
    change !(xor false false) = true
    rfl)

private theorem part3 :
    ∃ (A : AbCat) (F : AddFunctor A) (_hF : IsExact F) (η : NatTrans F F),
      NatTrans.comp η η = NatTrans.zero F F ∧
      η ≠ NatTrans.zero F F ∧
      ¬ HasKernelInEx A η := by
  refine ⟨F2DualMod, dualForget, dualForget_exact, dualEta, ?_, ?_, ?_⟩
  · -- η ∘ η = 0
    apply natTrans_ext
    intro X x
    refine Quotient.inductionOn x (fun a => ?_)
    apply Quotient.sound
    change X.inK (vecAdd (X.eps (X.eps a.1)) (vecZero X.dim)) = true
    rw [vecAdd_comm, vecAdd_zero_left]
    exact X.eps_sq a.1 a.2
  · -- η ≠ 0
    intro h0
    let e0 : DualCarrier dualObjR :=
      Quotient.mk (dualSetoid dualObjR) ⟨fun i => if i.1 = 0 then true else false, rfl⟩
    have h1 := congrArg (fun (τ : NatTrans dualForget dualForget) => (τ.app dualObjR).fn e0) h0
    have h2 := Quotient.exact h1
    exact Bool.noConfusion h2
  · -- ¬ HasKernelInEx F2DualMod dualEta
    rintro ⟨K, hK, κ, hηκ, huniv⟩
    -- Define epsK : K → K by (epsK.app X) = K.map (dualEpsEndo X)
    let epsK : NatTrans K K := {
      app := fun X => K.map (dualEpsEndo X)
      naturality := fun {X Y} f x => by
        rw [← addFunctor_map_comp_apply, ← addFunctor_map_comp_apply]
        have hcomm : dualComp (dualEpsEndo Y) f = dualComp f (dualEpsEndo X) :=
          dualHom_ext (fun z => (f.comm_eps z).symm)
        change (K.map (dualComp (dualEpsEndo Y) f)).fn x = (K.map (dualComp f (dualEpsEndo X))).fn x
        rw [hcomm]
    }
    have hκ_epsK : NatTrans.comp κ epsK = NatTrans.zero K dualForget := by
      apply natTrans_ext
      intro X x
      change (κ.app X).fn ((K.map (dualEpsEndo X)).fn x) = (dualCarrierAb X).zero
      rw [κ.naturality]
      exact congrArg (fun (τ : NatTrans K dualForget) => (τ.app X).fn x) hηκ
    have hη_zero : NatTrans.comp dualEta (NatTrans.zero K dualForget) = NatTrans.zero K dualForget := by
      apply natTrans_ext
      intro X _
      exact (dualEps X).map_zero
    rcases huniv K hK (NatTrans.zero K dualForget) hη_zero with ⟨u0, _, hu0_uniq⟩
    have h_epsK_eq : epsK = NatTrans.zero K K := by
      have h1 := hu0_uniq epsK hκ_epsK
      have h2 := hu0_uniq (NatTrans.zero K K) (natTrans_ext (fun X _ => (κ.app X).map_zero))
      rw [h1, ← h2]
    have hK_eps_zero : ∀ (X : DualObj) (x : K.obj X), (K.map (dualEpsEndo X)).fn x = (K.ab X).zero :=
      fun X x => congrArg (fun (τ : NatTrans K K) => (τ.app X).fn x) h_epsK_eq
    -- Short exact sequence 0 → S →[dualIotaSR] R →[dualPiRS] S → 0
    have hse_SR : ShortExact F2DualMod dualIotaSR dualPiRS := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro W g₁ g₂ hg
        apply dualHom_ext
        intro w
        have hw : dualIotaSR.hom.fn (g₁.hom.fn w) = dualIotaSR.hom.fn (g₂.hom.fn w) :=
          congrArg (fun (τ : DualHom W dualObjR) => τ.hom.fn w) hg
        refine Quotient.inductionOn₂ (g₁.hom.fn w) (g₂.hom.fn w) (fun a b hab => ?_) hw
        change Quotient.mk (dualSetoid dualObjR) _ = Quotient.mk (dualSetoid dualObjR) _ at hab
        apply Quotient.sound
        have h : (!(xor false false) && !(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (b.1 ⟨0, Nat.zero_lt_succ _⟩))) = true :=
          Quotient.exact (s := dualSetoid dualObjR) hab
        exact (Bool.and_eq_true _ _ |>.mp h).2
      · intro W g₁ g₂ hg
        apply dualHom_ext
        intro s
        refine Quotient.inductionOn s (fun a => ?_)
        let r : DualCarrier dualObjR :=
          Quotient.mk (dualSetoid dualObjR) ⟨fun i => if i.1 = 0 then a.1 ⟨0, Nat.zero_lt_succ _⟩ else false, rfl⟩
        have hpr : dualPiRS.hom.fn r = Quotient.mk (dualSetoid dualObjS) a := by
          apply Quotient.sound
          change (!(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (a.1 ⟨0, Nat.zero_lt_succ _⟩))) = true
          cases a.1 ⟨0, Nat.zero_lt_succ _⟩ <;> rfl
        rw [← hpr]
        exact congrArg (fun (τ : DualHom dualObjR W) => τ.hom.fn r) hg
      · apply dualHom_ext
        intro s
        refine Quotient.inductionOn s (fun _ => rfl)
      · intro W g hg
        have hcomp : ∀ w, dualPiRS.hom.fn (g.hom.fn w) = (dualCarrierAb dualObjS).zero :=
          fun w => congrArg (fun (τ : DualHom W dualObjS) => τ.hom.fn w) hg
        let liftFn : DualCarrier dualObjR → DualCarrier dualObjS :=
          Quotient.lift
            (fun b => Quotient.mk (dualSetoid dualObjS) ⟨fun _ => b.1 ⟨1, Nat.lt_succ_self 1⟩, rfl⟩)
            (fun a b hab => Quotient.sound (Bool.and_eq_true _ _ |>.mp hab).2)
        have h_iota_lift : ∀ r : DualCarrier dualObjR,
            dualPiRS.hom.fn r = (dualCarrierAb dualObjS).zero →
            dualIotaSR.hom.fn (liftFn r) = r := by
          intro r hr
          refine Quotient.inductionOn r (fun b hb => ?_) hr
          have hb0 : (!(xor (b.1 ⟨0, Nat.zero_lt_succ _⟩) false)) = true := Quotient.exact (s := dualSetoid dualObjS) hb
          have hb0' : b.1 ⟨0, Nat.zero_lt_succ _⟩ = false := by
            cases h : b.1 ⟨0, Nat.zero_lt_succ _⟩
            · rfl
            · rw [h] at hb0; exact Bool.noConfusion hb0
          apply Quotient.sound
          change (!(xor false (b.1 ⟨0, Nat.zero_lt_succ _⟩)) &&
            !(xor (b.1 ⟨1, Nat.lt_succ_self 1⟩) (b.1 ⟨1, Nat.lt_succ_self 1⟩))) = true
          rw [hb0']
          cases b.1 ⟨1, Nat.lt_succ_self 1⟩ <;> rfl
        refine ⟨{
          hom := {
            fn := fun w => liftFn (g.hom.fn w)
            map_zero := by rw [g.hom.map_zero]; rfl
            map_add := fun w₁ w₂ => by
              rw [g.hom.map_add]
              refine Quotient.inductionOn₂ (g.hom.fn w₁) (g.hom.fn w₂) (fun a b => ?_)
              rfl
          }
          comm_eps := fun w => by
            change liftFn (g.hom.fn ((dualEps W).fn w)) = (dualEps dualObjS).fn (liftFn (g.hom.fn w))
            rw [g.comm_eps]
            have hw := hcomp w
            refine Quotient.inductionOn (g.hom.fn w) (fun b hb => ?_) hw
            have hb0 : (!(xor (b.1 ⟨0, Nat.zero_lt_succ _⟩) false)) = true := Quotient.exact (s := dualSetoid dualObjS) hb
            have hb0' : b.1 ⟨0, Nat.zero_lt_succ _⟩ = false := by
              cases h : b.1 ⟨0, Nat.zero_lt_succ _⟩
              · rfl
              · rw [h] at hb0; exact Bool.noConfusion hb0
            apply Quotient.sound
            change (!(xor (b.1 ⟨0, Nat.zero_lt_succ _⟩) false)) = true
            rw [hb0']; rfl
        }, dualHom_ext (fun w => h_iota_lift (g.hom.fn w) (hcomp w))⟩
    -- dualIotaSR ∘ dualPiRS = dualEpsEndo dualObjR
    have h_factor : dualComp dualIotaSR dualPiRS = dualEpsEndo dualObjR :=
      dualHom_ext (fun r => Quotient.inductionOn r (fun a => by
        apply Quotient.sound
        change (!(xor false false) && !(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (a.1 ⟨0, Nat.zero_lt_succ _⟩))) = true
        cases a.1 ⟨0, Nat.zero_lt_succ _⟩ <;> rfl))
    -- K(S) = 0
    have hKS_zero : ∀ s : K.obj dualObjS, s = (K.ab dualObjS).zero := by
      intro s
      rcases hK.2 hse_SR s with ⟨r, hr⟩
      apply (hK.1 hse_SR).1
      rw [(K.map dualIotaSR).map_zero, ← hr, ← addFunctor_map_comp_apply]
      change (K.map (dualComp dualIotaSR dualPiRS)).fn r = (K.ab dualObjR).zero
      rw [h_factor]
      exact hK_eps_zero dualObjR r
    -- K(R) = 0
    have hKR_zero : ∀ r : K.obj dualObjR, r = (K.ab dualObjR).zero := by
      intro r
      have hpr : (K.map dualPiRS).fn r = (K.ab dualObjS).zero := hKS_zero _
      rcases (hK.1 hse_SR).2 r hpr with ⟨s, hs⟩
      rw [← hs, hKS_zero s, (K.map dualIotaSR).map_zero]
    -- Lift η through K (since η ∘ η = 0)
    have hηη : NatTrans.comp dualEta dualEta = NatTrans.zero dualForget dualForget := by
      apply natTrans_ext
      intro X x
      refine Quotient.inductionOn x (fun a => ?_)
      apply Quotient.sound
      change X.inK (vecAdd (X.eps (X.eps a.1)) (vecZero X.dim)) = true
      rw [vecAdd_comm, vecAdd_zero_left]
      exact X.eps_sq a.1 a.2
    rcases huniv dualForget dualForget_exact dualEta hηη with ⟨u, hu, _⟩
    let e0 : DualCarrier dualObjR :=
      Quotient.mk (dualSetoid dualObjR) ⟨fun i => if i.1 = 0 then true else false, rfl⟩
    have h1 := congrArg (fun (τ : NatTrans dualForget dualForget) => (τ.app dualObjR).fn e0) hu
    change (κ.app dualObjR).fn ((u.app dualObjR).fn e0) = (dualEps dualObjR).fn e0 at h1
    rw [hKR_zero ((u.app dualObjR).fn e0), (κ.app dualObjR).map_zero] at h1
    have h2 := Quotient.exact h1.symm
    exact Bool.noConfusion h2

-- ============================================================================
-- Section 4: Part 4 — Sufficient Condition (SplitShortExact) & F_2-Space Witness
-- ============================================================================

-- (4a) SplitShortExact A implies every additive functor is exact, and Ex(A, Ab) has ker & coker
private theorem splitShortExact_allExact (A : AbCat) (hSplit : SplitShortExact A)
    (F : AddFunctor A) : IsExact F := by
  refine ⟨fun {X Y Z u v} hse => ⟨?_, ?_⟩, fun {X Y Z u v} hse z => ?_⟩
  · rcases hSplit hse with ⟨s, hs⟩
    let e : A.Hom Y Y := (A.homAb Y Y).add (A.id Y) ((A.homAb Y Y).neg (A.comp s v))
    have hve : A.comp v e = (A.homAb Y Z).zero := by
      rw [A.comp_add_right, A.comp_id, abCat_comp_neg_right, ← A.comp_assoc, hs, A.id_comp,
          ab_add_right_neg]
    rcases hse.2.2.2 e hve with ⟨r, hr⟩
    have hru : A.comp r u = A.id X := by
      apply hse.1
      rw [← A.comp_assoc, hr, A.comp_add_left, A.id_comp, abCat_comp_neg_left,
          A.comp_assoc, hse.2.2.1, abCat_comp_zero_right, ab_neg_zero, ab_add_zero, A.comp_id]
    intro x₁ x₂ hx
    have h1 := congrArg (F.map r).fn hx
    rw [← addFunctor_map_comp_apply, ← addFunctor_map_comp_apply, hru,
        addFunctor_map_id_apply, addFunctor_map_id_apply] at h1
    exact h1
  · rcases hSplit hse with ⟨s, hs⟩
    let e : A.Hom Y Y := (A.homAb Y Y).add (A.id Y) ((A.homAb Y Y).neg (A.comp s v))
    have hve : A.comp v e = (A.homAb Y Z).zero := by
      rw [A.comp_add_right, A.comp_id, abCat_comp_neg_right, ← A.comp_assoc, hs, A.id_comp,
          ab_add_right_neg]
    rcases hse.2.2.2 e hve with ⟨r, hr⟩
    intro y hy
    refine ⟨(F.map r).fn y, ?_⟩
    rw [← addFunctor_map_comp_apply, hr, addFunctor_map_add_apply, addFunctor_map_id_apply,
        addFunctor_map_neg_apply, addFunctor_map_comp_apply, hy, (F.map s).map_zero,
        ab_neg_zero, ab_add_zero]
  · rcases hSplit hse with ⟨s, hs⟩
    refine ⟨(F.map s).fn z, ?_⟩
    rw [← addFunctor_map_comp_apply, hs, addFunctor_map_id_apply]

private def ptKerAb {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) : AbGroupData { x : G // f.fn x = abH.zero } where
  zero := ⟨abG.zero, f.map_zero⟩
  add := fun a b => ⟨abG.add a.1 b.1, by rw [f.map_add, a.2, b.2, abH.zero_add]⟩
  neg := fun a => ⟨abG.neg a.1, by rw [abHom_map_neg, a.2, ab_neg_zero]⟩
  add_assoc := fun a b c => Subtype.ext (abG.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (abG.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (abG.zero_add a.1)
  add_left_neg := fun a => Subtype.ext (abG.add_left_neg a.1)

private def ptKerAddFunctor {A : AbCat} {F G : AddFunctor A} (η : NatTrans F G) : AddFunctor A where
  obj := fun X => { x : F.obj X // (η.app X).fn x = (G.ab X).zero }
  ab := fun X => ptKerAb (η.app X)
  map := fun {X Y} f => {
    fn := fun x => ⟨(F.map f).fn x.1, by rw [η.naturality, x.2, (G.map f).map_zero]⟩
    map_zero := Subtype.ext (F.map f).map_zero
    map_add := fun a b => Subtype.ext ((F.map f).map_add a.1 b.1)
  }
  map_id := fun X => abHom_ext (fun x => Subtype.ext (addFunctor_map_id_apply F X x.1))
  map_comp := fun g f => abHom_ext (fun x => Subtype.ext (addFunctor_map_comp_apply F g f x.1))
  map_add := fun f g => abHom_ext (fun x => Subtype.ext (addFunctor_map_add_apply F f g x.1))

private def ptCokerSetoid {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) : Setoid H where
  r := fun y₁ y₂ => ∃ x : G, f.fn x = abH.add y₁ (abH.neg y₂)
  iseqv := {
    refl := fun y => ⟨abG.zero, by rw [f.map_zero, ab_add_right_neg]⟩
    symm := fun {y₁ y₂} ⟨x, hx⟩ => ⟨abG.neg x, by
      rw [abHom_map_neg, hx, ab_neg_add, ab_neg_neg, abH.add_comm]⟩
    trans := fun {y₁ y₂ y₃} ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨abG.add x₁ x₂, by
      rw [f.map_add, h1, h2, abH.add_assoc, ← abH.add_assoc (abH.neg y₂), abH.add_left_neg,
          abH.zero_add]⟩
  }

private def ptCokerAb {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) : AbGroupData (Quotient (ptCokerSetoid f)) where
  zero := Quotient.mk (ptCokerSetoid f) abH.zero
  add := Quotient.lift₂
    (fun a b => Quotient.mk (ptCokerSetoid f) (abH.add a b))
    (fun a1 b1 a2 b2 ⟨x1, hx1⟩ ⟨x2, hx2⟩ => by
      apply Quotient.sound
      refine ⟨abG.add x1 x2, ?_⟩
      rw [f.map_add, hx1, hx2, ab_neg_add, abH.add_assoc, ← abH.add_assoc (abH.neg a2),
          abH.add_comm (abH.neg a2) b1, abH.add_assoc b1, ← abH.add_assoc])
  neg := Quotient.lift
    (fun a => Quotient.mk (ptCokerSetoid f) (abH.neg a))
    (fun a b ⟨x, hx⟩ => by
      apply Quotient.sound
      refine ⟨abG.neg x, ?_⟩
      rw [abHom_map_neg, hx, ab_neg_add])
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [abH.add_assoc])
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [abH.add_comm])
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    change Quotient.mk _ _ = _; rw [abH.zero_add])
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    change Quotient.mk _ _ = _; rw [abH.add_left_neg])

private def ptCokerAddFunctor {A : AbCat} {F G : AddFunctor A} (η : NatTrans F G) : AddFunctor A where
  obj := fun X => Quotient (ptCokerSetoid (η.app X))
  ab := fun X => ptCokerAb (η.app X)
  map := fun {X Y} f => {
    fn := Quotient.lift
      (fun y => Quotient.mk (ptCokerSetoid (η.app Y)) ((G.map f).fn y))
      (fun y₁ y₂ ⟨x, hx⟩ => by
        apply Quotient.sound
        refine ⟨(F.map f).fn x, ?_⟩
        rw [η.naturality, hx, abHom_map_sub])
    map_zero := by
      change Quotient.mk (ptCokerSetoid (η.app Y)) ((G.map f).fn (G.ab X).zero) =
        Quotient.mk (ptCokerSetoid (η.app Y)) (G.ab Y).zero
      rw [(G.map f).map_zero]
    map_add := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ (fun a b => by
      change Quotient.mk _ _ = Quotient.mk _ _; rw [(G.map f).map_add])
  }
  map_id := fun X => abHom_ext (fun y => Quotient.inductionOn y (fun a => by
    change Quotient.mk (ptCokerSetoid (η.app X)) ((G.map (A.id X)).fn a) =
      Quotient.mk (ptCokerSetoid (η.app X)) a
    rw [addFunctor_map_id_apply]))
  map_comp := fun {X Y Z} g f => abHom_ext (fun y => Quotient.inductionOn y (fun a => by
    change Quotient.mk (ptCokerSetoid (η.app Z)) ((G.map (A.comp g f)).fn a) =
      Quotient.mk (ptCokerSetoid (η.app Z)) ((G.map g).fn ((G.map f).fn a))
    rw [addFunctor_map_comp_apply]))
  map_add := fun f g => abHom_ext (fun y => Quotient.inductionOn y (fun a => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [addFunctor_map_add_apply]))

private theorem part4a (A : AbCat) (hSplit : SplitShortExact A) :
    (∀ F : AddFunctor A, IsExact F) ∧
      (∀ {F G : AddFunctor A} (η : NatTrans F G),
        HasKernelInEx A η ∧ HasCokernelInEx A η) := by
  refine ⟨splitShortExact_allExact A hSplit, fun {F G} η => ⟨?_, ?_⟩⟩
  · -- HasKernelInEx A η
    let K := ptKerAddFunctor η
    let κ : NatTrans K F := {
      app := fun _ => { fn := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl }
      naturality := fun _ _ => rfl
    }
    refine ⟨K, splitShortExact_allExact A hSplit K, κ,
      natTrans_ext (fun _ x => x.2), fun L _ α hα => ?_⟩
    have hα_app : ∀ X x, (η.app X).fn ((α.app X).fn x) = (G.ab X).zero :=
      fun X x => congrArg (fun (τ : NatTrans L G) => (τ.app X).fn x) hα
    let u : NatTrans L K := {
      app := fun X => {
        fn := fun x => ⟨(α.app X).fn x, hα_app X x⟩
        map_zero := Subtype.ext (α.app X).map_zero
        map_add := fun a b => Subtype.ext ((α.app X).map_add a b)
      }
      naturality := fun f x => Subtype.ext (α.naturality f x)
    }
    refine ⟨u, natTrans_ext (fun _ _ => rfl), fun u' hu' => ?_⟩
    apply natTrans_ext
    intro X x
    apply Subtype.ext
    exact congrArg (fun (τ : NatTrans L F) => (τ.app X).fn x) hu'
  · -- HasCokernelInEx A η
    let Q := ptCokerAddFunctor η
    let π : NatTrans G Q := {
      app := fun X => {
        fn := Quotient.mk (ptCokerSetoid (η.app X))
        map_zero := rfl
        map_add := fun _ _ => rfl
      }
      naturality := fun _ _ => rfl
    }
    refine ⟨Q, splitShortExact_allExact A hSplit Q, π, ?_, fun L _ α hα => ?_⟩
    · apply natTrans_ext
      intro X x
      apply Quotient.sound
      exact ⟨x, by rw [ab_neg_zero, ab_add_zero]⟩
    · have hα_app : ∀ X x, (α.app X).fn ((η.app X).fn x) = (L.ab X).zero :=
        fun X x => congrArg (fun (τ : NatTrans F L) => (τ.app X).fn x) hα
      let u : NatTrans Q L := {
        app := fun X => {
          fn := Quotient.lift (fun y => (α.app X).fn y) (fun y₁ y₂ ⟨x, hx⟩ => by
            apply ab_eq_of_sub_eq_zero (L.ab X)
            rw [← abHom_map_sub, ← hx, hα_app X x])
          map_zero := (α.app X).map_zero
          map_add := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ (fun a b => (α.app X).map_add a b)
        }
        naturality := fun f y => Quotient.inductionOn y (fun a => α.naturality f a)
      }
      refine ⟨u, natTrans_ext (fun _ _ => rfl), fun u' hu' => ?_⟩
      apply natTrans_ext
      intro X y
      refine Quotient.inductionOn y (fun a => ?_)
      exact congrArg (fun (τ : NatTrans G L) => (τ.app X).fn a) hu'

-- (4b) Semisimple witness: finite-dimensional F_2-vector spaces
-- Reuse DualObj with zero eps? Even cleaner: define F2Obj directly!

private structure F2Obj where
  dim : Nat
  inV : (Fin dim → Bool) → Bool
  inK : (Fin dim → Bool) → Bool
  inV_zero : inV (vecZero dim) = true
  inV_add : ∀ u v, inV u = true → inV v = true → inV (vecAdd u v) = true
  inK_zero : inK (vecZero dim) = true
  inK_add : ∀ u v, inK u = true → inK v = true → inK (vecAdd u v) = true
  inK_sub : ∀ u, inK u = true → inV u = true

private abbrev F2SubV (X : F2Obj) := { u : Fin X.dim → Bool // X.inV u = true }

private def f2Setoid (X : F2Obj) : Setoid (F2SubV X) where
  r := fun a b => X.inK (vecAdd a.1 b.1) = true
  iseqv := {
    refl := fun a => by rw [vecAdd_self]; exact X.inK_zero
    symm := fun {a b} h => by rw [vecAdd_comm]; exact h
    trans := fun {a b c} h1 h2 => by
      have h : vecAdd a.1 c.1 = vecAdd (vecAdd a.1 b.1) (vecAdd b.1 c.1) := by
        rw [vecAdd_assoc, ← vecAdd_assoc b.1, vecAdd_self, vecAdd_zero_left]
      rw [h]; exact X.inK_add _ _ h1 h2
  }

private abbrev F2Carrier (X : F2Obj) := Quotient (f2Setoid X)

private def f2CarrierAb (X : F2Obj) : AbGroupData (F2Carrier X) where
  zero := Quotient.mk (f2Setoid X) ⟨vecZero X.dim, X.inV_zero⟩
  add := Quotient.lift₂
    (fun a b => Quotient.mk (f2Setoid X) ⟨vecAdd a.1 b.1, X.inV_add a.1 b.1 a.2 b.2⟩)
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      have h : vecAdd (vecAdd a1.1 b1.1) (vecAdd a2.1 b2.1) =
          vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1) := by
        rw [vecAdd_assoc, ← vecAdd_assoc b1.1, vecAdd_comm b1.1 a2.1, vecAdd_assoc a2.1,
            ← vecAdd_assoc]
      change X.inK (vecAdd (vecAdd a1.1 b1.1) (vecAdd a2.1 b2.1)) = true
      rw [h]; exact X.inK_add _ _ ha hb)
  neg := fun x => x
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd (vecAdd a.1 b.1) c.1) (vecAdd a.1 (vecAdd b.1 c.1))) = true
    rw [vecAdd_assoc a.1 b.1 c.1, vecAdd_self]; exact X.inK_zero)
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd a.1 b.1) (vecAdd b.1 a.1)) = true
    rw [vecAdd_comm a.1 b.1, vecAdd_self]; exact X.inK_zero)
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd (vecZero X.dim) a.1) a.1) = true
    rw [vecAdd_zero_left, vecAdd_self]; exact X.inK_zero)
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecAdd a.1 a.1) (vecZero X.dim)) = true
    rw [vecAdd_self, vecAdd_zero_left]; exact X.inK_zero)

private def f2EqBool (X : F2Obj) : F2Carrier X → F2Carrier X → Bool :=
  Quotient.lift₂
    (fun a b => X.inK (vecAdd a.1 b.1))
    (fun a1 b1 a2 b2 ha hb => by
      have h : vecAdd a1.1 b1.1 =
          vecAdd (vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1)) (vecAdd a2.1 b2.1) := by
        funext i; simp only [vecAdd]
        cases a1.1 i <;> cases a2.1 i <;> cases b1.1 i <;> cases b2.1 i <;> rfl
      have h' : vecAdd a2.1 b2.1 =
          vecAdd (vecAdd (vecAdd a1.1 a2.1) (vecAdd b1.1 b2.1)) (vecAdd a1.1 b1.1) := by
        funext i; simp only [vecAdd]
        cases a1.1 i <;> cases a2.1 i <;> cases b1.1 i <;> cases b2.1 i <;> rfl
      have hdiff := X.inK_add _ _ ha hb
      cases h1 : X.inK (vecAdd a1.1 b1.1) <;> cases h2 : X.inK (vecAdd a2.1 b2.1)
      · rfl
      · exfalso; rw [h] at h1; rw [X.inK_add _ _ hdiff h2] at h1; exact Bool.noConfusion h1
      · exfalso; rw [h'] at h2; rw [X.inK_add _ _ hdiff h1] at h2; exact Bool.noConfusion h2
      · rfl)

private theorem f2EqBool_true_iff (X : F2Obj) (x y : F2Carrier X) :
    f2EqBool X x y = true ↔ x = y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

private abbrev F2Hom (X Y : F2Obj) := AbHom (f2CarrierAb X) (f2CarrierAb Y)

private def f2Comp {X Y Z : F2Obj} (g : F2Hom Y Z) (f : F2Hom X Y) : F2Hom X Z :=
  AbHom.comp g f

private def f2HomAb (X Y : F2Obj) : AbGroupData (F2Hom X Y) where
  zero := AbHom.zero (f2CarrierAb X) (f2CarrierAb Y)
  add := AbHom.add
  neg := fun f => f
  add_assoc := fun _ _ _ => abHom_ext (fun _ => (f2CarrierAb Y).add_assoc _ _ _)
  add_comm := fun _ _ => abHom_ext (fun _ => (f2CarrierAb Y).add_comm _ _)
  zero_add := fun _ => abHom_ext (fun _ => (f2CarrierAb Y).zero_add _)
  add_left_neg := fun _ => abHom_ext (fun _ => (f2CarrierAb Y).add_left_neg _)

private def f2ZeroObj : F2Obj where
  dim := 0
  inV := fun _ => true
  inK := fun _ => true
  inV_zero := rfl
  inV_add := fun _ _ _ _ => rfl
  inK_zero := rfl
  inK_add := fun _ _ _ _ => rfl
  inK_sub := fun _ _ => rfl

private def f2BiprodObj (X Y : F2Obj) : F2Obj where
  dim := X.dim + Y.dim
  inV := fun u => X.inV (vecLeft u) && Y.inV (vecRight u)
  inK := fun u => X.inK (vecLeft u) && Y.inK (vecRight u)
  inV_zero := by simp only [vecLeft_zero, vecRight_zero, X.inV_zero, Y.inV_zero]; rfl
  inV_add := fun u v hu hv => by
    simp only [Bool.and_eq_true] at hu hv ⊢
    exact ⟨X.inV_add _ _ hu.1 hv.1, Y.inV_add _ _ hu.2 hv.2⟩
  inK_zero := by simp only [vecLeft_zero, vecRight_zero, X.inK_zero, Y.inK_zero]; rfl
  inK_add := fun u v hu hv => by
    simp only [Bool.and_eq_true] at hu hv ⊢
    exact ⟨X.inK_add _ _ hu.1 hv.1, Y.inK_add _ _ hu.2 hv.2⟩
  inK_sub := fun u hu => by
    simp only [Bool.and_eq_true] at hu ⊢
    exact ⟨X.inK_sub _ hu.1, Y.inK_sub _ hu.2⟩

private def f2Biprod (X Y : F2Obj) :
    BiprodData F2Hom f2HomAb (fun A => AbHom.id (f2CarrierAb A)) (@f2Comp) X Y where
  obj := f2BiprodObj X Y
  i1 := {
    fn := Quotient.lift
      (fun a => Quotient.mk (f2Setoid (f2BiprodObj X Y))
        ⟨vecAppend a.1 (vecZero Y.dim), by
          change (X.inV (vecLeft _) && Y.inV (vecRight _)) = true
          rw [vecLeft_append, vecRight_append, a.2, Y.inV_zero]; rfl⟩)
      (fun a b hab => by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [f2BiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
            vecRight_append, vecRight_append, vecAdd_self, hab, Y.inK_zero]; rfl)
    map_zero := by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [f2BiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_append, vecRight_append, vecLeft_zero, vecRight_zero,
          vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [f2BiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
          vecLeft_append, vecRight_append, vecRight_append, vecRight_append,
          vecAdd_self, vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl)
  }
  i2 := {
    fn := Quotient.lift
      (fun b => Quotient.mk (f2Setoid (f2BiprodObj X Y))
        ⟨vecAppend (vecZero X.dim) b.1, by
          change (X.inV (vecLeft _) && Y.inV (vecRight _)) = true
          rw [vecLeft_append, vecRight_append, X.inV_zero, b.2]; rfl⟩)
      (fun a b hab => by
        apply Quotient.sound
        change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
        dsimp only [f2BiprodObj]
        rw [vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
            vecRight_append, vecRight_append, vecAdd_self, X.inK_zero, hab]; rfl)
    map_zero := by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [f2BiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_append, vecRight_append, vecLeft_zero, vecRight_zero,
          vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
      apply Quotient.sound
      change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
      dsimp only [f2BiprodObj]
      rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add, vecLeft_append, vecLeft_append,
          vecLeft_append, vecRight_append, vecRight_append, vecRight_append,
          vecAdd_self, vecAdd_self, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl)
  }
  p1 := {
    fn := Quotient.lift
      (fun a => Quotient.mk (f2Setoid X) ⟨vecLeft a.1, (Bool.and_eq_true _ _ |>.mp a.2).1⟩)
      (fun _ _ hab => Quotient.sound (Bool.and_eq_true _ _ |>.mp hab).1)
    map_zero := rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
  }
  p2 := {
    fn := Quotient.lift
      (fun a => Quotient.mk (f2Setoid Y) ⟨vecRight a.1, (Bool.and_eq_true _ _ |>.mp a.2).2⟩)
      (fun _ _ hab => Quotient.sound (Bool.and_eq_true _ _ |>.mp hab).2)
    map_zero := rfl
    map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
  }
  p1_i1 := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecLeft (vecAppend a.1 _)) a.1) = true
    rw [vecLeft_append, vecAdd_self]; exact X.inK_zero))
  p2_i2 := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change Y.inK (vecAdd (vecRight (vecAppend _ a.1)) a.1) = true
    rw [vecRight_append, vecAdd_self]; exact Y.inK_zero))
  p1_i2 := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change X.inK (vecAdd (vecLeft (vecAppend (vecZero X.dim) a.1)) (vecZero X.dim)) = true
    rw [vecLeft_append, vecAdd_self]; exact X.inK_zero))
  p2_i1 := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change Y.inK (vecAdd (vecRight (vecAppend a.1 (vecZero Y.dim))) (vecZero Y.dim)) = true
    rw [vecRight_append, vecAdd_self]; exact Y.inK_zero))
  decomp := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change (X.inK (vecLeft _) && Y.inK (vecRight _)) = true
    dsimp only [f2BiprodObj]
    rw [vecLeft_add, vecRight_add, vecLeft_add, vecRight_add,
        vecLeft_append, vecLeft_append, vecRight_append, vecRight_append,
        vecAdd_comm (vecLeft a.1) (vecZero X.dim), vecAdd_zero_left, vecAdd_self,
        vecAdd_zero_left, vecAdd_self, X.inK_zero, Y.inK_zero]; rfl))

private def f2KerObj {X Y : F2Obj} (f : F2Hom X Y) : F2Obj where
  dim := X.dim
  inV := fun u =>
    if h : X.inV u = true then
      f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) ⟨u, h⟩)) (f2CarrierAb Y).zero
    else false
  inK := X.inK
  inV_zero := by
    simp only [X.inV_zero, ↓reduceDIte]
    exact (f2EqBool_true_iff Y _ _).mpr f.map_zero
  inV_add := fun u v hu hv => by
    split at hu
    · split at hv
      · rename_i huV hvV
        have huvV := X.inV_add u v huV hvV
        simp only [huvV, ↓reduceDIte]
        have hfu := (f2EqBool_true_iff Y _ _).mp hu
        have hfv := (f2EqBool_true_iff Y _ _).mp hv
        apply (f2EqBool_true_iff Y _ _).mpr
        have hsum : Quotient.mk (f2Setoid X) ⟨vecAdd u v, huvV⟩ =
            (f2CarrierAb X).add (Quotient.mk (f2Setoid X) ⟨u, huV⟩)
              (Quotient.mk (f2Setoid X) ⟨v, hvV⟩) := rfl
        rw [hsum, f.map_add, hfu, hfv, (f2CarrierAb Y).zero_add]
      · exact Bool.noConfusion hv
    · exact Bool.noConfusion hu
  inK_zero := X.inK_zero
  inK_add := X.inK_add
  inK_sub := fun u hu => by
    have huV := X.inK_sub u hu
    simp only [huV, ↓reduceDIte]
    apply (f2EqBool_true_iff Y _ _).mpr
    have hz : Quotient.mk (f2Setoid X) ⟨u, huV⟩ = (f2CarrierAb X).zero := by
      apply Quotient.sound
      change X.inK (vecAdd u (vecZero X.dim)) = true
      rw [vecAdd_comm, vecAdd_zero_left]; exact hu
    rw [hz, f.map_zero]

private theorem f2KerObj_inV_mem {X Y : F2Obj} (f : F2Hom X Y) (u : Fin X.dim → Bool)
    (hu : (f2KerObj f).inV u = true) :
    ∃ hV : X.inV u = true,
      f.fn (Quotient.mk (f2Setoid X) ⟨u, hV⟩) = (f2CarrierAb Y).zero := by
  change (if h : X.inV u = true then
      f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) ⟨u, h⟩)) (f2CarrierAb Y).zero
    else false) = true at hu
  split at hu
  · rename_i hV; exact ⟨hV, (f2EqBool_true_iff Y _ _).mp hu⟩
  · exact Bool.noConfusion hu

private def f2KerIota {X Y : F2Obj} (f : F2Hom X Y) : F2Hom (f2KerObj f) X where
  fn := Quotient.lift
    (fun a => Quotient.mk (f2Setoid X) ⟨a.1, (f2KerObj_inV_mem f a.1 a.2).1⟩)
    (fun _ _ hab => Quotient.sound hab)
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)

private theorem f2KerIota_inj {X Y : F2Obj} (f : F2Hom X Y) :
    ∀ x₁ x₂, (f2KerIota f).fn x₁ = (f2KerIota f).fn x₂ → x₁ = x₂ := by
  intro x₁ x₂
  refine Quotient.inductionOn₂ x₁ x₂ (fun _ _ h => by
    change Quotient.mk (f2Setoid X) _ = Quotient.mk (f2Setoid X) _ at h
    exact Quotient.sound (Quotient.exact (s := f2Setoid X) h))

private def f2ToKer {X Y : F2Obj} (f : F2Hom X Y) : F2Carrier X → F2Carrier (f2KerObj f) :=
  Quotient.lift
    (fun a =>
      if h : f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) a)) (f2CarrierAb Y).zero = true
      then Quotient.mk (f2Setoid (f2KerObj f))
        ⟨a.1, by
          change (if hV : X.inV a.1 = true then
              f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) ⟨a.1, hV⟩)) (f2CarrierAb Y).zero
            else false) = true
          simp only [a.2, ↓reduceDIte]; exact h⟩
      else (f2CarrierAb (f2KerObj f)).zero)
    (fun a b hab => by
      have heq : Quotient.mk (f2Setoid X) a = Quotient.mk (f2Setoid X) b := Quotient.sound hab
      simp only [heq]
      split
      · exact Quotient.sound hab
      · rfl)

private theorem f2KerIota_toKer {X Y : F2Obj} (f : F2Hom X Y) (x : F2Carrier X)
    (hx : f.fn x = (f2CarrierAb Y).zero) :
    (f2KerIota f).fn (f2ToKer f x) = x := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hbool : f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) a)) (f2CarrierAb Y).zero = true :=
    (f2EqBool_true_iff Y _ _).mpr ha
  change (f2KerIota f).fn (if h : _ then _ else _) = _
  simp only [hbool, ↓reduceDIte]
  rfl

private def f2Ker {X Y : F2Obj} (f : F2Hom X Y) :
    KernelData F2Hom f2HomAb (@f2Comp) f where
  obj := f2KerObj f
  iota := f2KerIota f
  comp_zero := abHom_ext (fun x => Quotient.inductionOn x (fun a => (f2KerObj_inV_mem f a.1 a.2).2))
  lift := fun {W} g hg =>
    have hfg : ∀ w, f.fn (g.fn w) = (f2CarrierAb Y).zero :=
      fun w => congrArg (fun (τ : F2Hom W Y) => τ.fn w) hg
    {
      fn := fun w => f2ToKer f (g.fn w)
      map_zero := by
        apply f2KerIota_inj f
        rw [f2KerIota_toKer f _ (hfg _), g.map_zero, (f2KerIota f).map_zero]
      map_add := fun w₁ w₂ => by
        apply f2KerIota_inj f
        rw [f2KerIota_toKer f _ (hfg _), (f2KerIota f).map_add,
            f2KerIota_toKer f _ (hfg _), f2KerIota_toKer f _ (hfg _), g.map_add]
    }
  lift_spec := fun {W} g hg => abHom_ext (fun w =>
    f2KerIota_toKer f (g.fn w) (congrArg (fun (τ : F2Hom W Y) => τ.fn w) hg))
  lift_uniq := fun {W} g hg u hu => abHom_ext (fun w => by
    apply f2KerIota_inj f
    have h1 := congrArg (fun (τ : F2Hom W X) => τ.fn w) hu
    change (f2KerIota f).fn (u.fn w) = g.fn w at h1
    rw [h1]
    exact (f2KerIota_toKer f (g.fn w) (congrArg (fun (τ : F2Hom W Y) => τ.fn w) hg)).symm)

private def f2ImPred {X Y : F2Obj} (f : F2Hom X Y) (v : Fin Y.dim → Bool) : Bool :=
  if hv : Y.inV v = true then
    (allVecs X.dim).any (fun u =>
      if hu : X.inV u = true then
        f2EqBool Y (f.fn (Quotient.mk (f2Setoid X) ⟨u, hu⟩))
          (Quotient.mk (f2Setoid Y) ⟨v, hv⟩)
      else false)
  else false

private theorem f2ImPred_true_iff {X Y : F2Obj} (f : F2Hom X Y) (v : Fin Y.dim → Bool)
    (hv : Y.inV v = true) :
    f2ImPred f v = true ↔
      ∃ x : F2Carrier X, f.fn x = Quotient.mk (f2Setoid Y) ⟨v, hv⟩ := by
  simp only [f2ImPred, hv, ↓reduceDIte, List.any_eq_true]
  constructor
  · rintro ⟨u, _, h⟩
    split at h
    · rename_i hu
      exact ⟨Quotient.mk (f2Setoid X) ⟨u, hu⟩, (f2EqBool_true_iff Y _ _).mp h⟩
    · exact Bool.noConfusion h
  · rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    refine ⟨a.1, mem_allVecs a.1, ?_⟩
    simp only [a.2, ↓reduceDIte]
    exact (f2EqBool_true_iff Y _ _).mpr ha

private def f2CokerObj {X Y : F2Obj} (f : F2Hom X Y) : F2Obj where
  dim := Y.dim
  inV := Y.inV
  inK := fun v => Y.inK v || f2ImPred f v
  inV_zero := Y.inV_zero
  inV_add := Y.inV_add
  inK_zero := by rw [Y.inK_zero]; rfl
  inK_add := fun u v hu hv => by
    have huV : Y.inV u = true := by
      cases h1 : Y.inK u
      · rw [h1, Bool.false_or] at hu
        simp only [f2ImPred] at hu
        split at hu
        · assumption
        · exact Bool.noConfusion hu
      · exact Y.inK_sub u h1
    have hvV : Y.inV v = true := by
      cases h1 : Y.inK v
      · rw [h1, Bool.false_or] at hv
        simp only [f2ImPred] at hv
        split at hv
        · assumption
        · exact Bool.noConfusion hv
      · exact Y.inK_sub v h1
    have huvV := Y.inV_add u v huV hvV
    have hxu : ∃ x : F2Carrier X, f.fn x = Quotient.mk (f2Setoid Y) ⟨u, huV⟩ := by
      cases h1 : Y.inK u
      · rw [h1, Bool.false_or] at hu; exact (f2ImPred_true_iff f u huV).mp hu
      · refine ⟨(f2CarrierAb X).zero, ?_⟩
        rw [f.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) u) = true
        rw [vecAdd_zero_left]; exact h1
    have hxv : ∃ x : F2Carrier X, f.fn x = Quotient.mk (f2Setoid Y) ⟨v, hvV⟩ := by
      cases h1 : Y.inK v
      · rw [h1, Bool.false_or] at hv; exact (f2ImPred_true_iff f v hvV).mp hv
      · refine ⟨(f2CarrierAb X).zero, ?_⟩
        rw [f.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) v) = true
        rw [vecAdd_zero_left]; exact h1
    rcases hxu with ⟨x1, hx1⟩
    rcases hxv with ⟨x2, hx2⟩
    have hsum : f2ImPred f (vecAdd u v) = true := by
      rw [f2ImPred_true_iff f (vecAdd u v) huvV]
      refine ⟨(f2CarrierAb X).add x1 x2, ?_⟩
      rw [f.map_add, hx1, hx2]; rfl
    rw [hsum, Bool.or_true]
  inK_sub := fun u hu => by
    cases h1 : Y.inK u
    · rw [h1, Bool.false_or] at hu
      simp only [f2ImPred] at hu
      split at hu
      · assumption
      · exact Bool.noConfusion hu
    · exact Y.inK_sub u h1

private def f2CokerPi {X Y : F2Obj} (f : F2Hom X Y) : F2Hom Y (f2CokerObj f) where
  fn := Quotient.lift
    (fun b => Quotient.mk (f2Setoid (f2CokerObj f)) b)
    (fun a b hab => by
      apply Quotient.sound
      change (Y.inK (vecAdd a.1 b.1) || f2ImPred f (vecAdd a.1 b.1)) = true
      rw [hab, Bool.true_or])
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)

private def f2Coker {X Y : F2Obj} (f : F2Hom X Y) :
    CokernelData F2Hom f2HomAb (@f2Comp) f where
  obj := f2CokerObj f
  pi := f2CokerPi f
  comp_zero := abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    change (f2CokerPi f).fn (f.fn (Quotient.mk (f2Setoid X) a)) =
      (f2CarrierAb (f2CokerObj f)).zero
    generalize hy : f.fn (Quotient.mk (f2Setoid X) a) = y
    refine Quotient.inductionOn y (fun b hb => ?_) hy
    apply Quotient.sound
    change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || f2ImPred f (vecAdd b.1 (vecZero Y.dim))) = true
    rw [vecAdd_comm, vecAdd_zero_left]
    have him : f2ImPred f b.1 = true :=
      (f2ImPred_true_iff f b.1 b.2).mpr ⟨Quotient.mk (f2Setoid X) a, hb⟩
    rw [him, Bool.or_true]))
  desc := fun {W} g hg =>
    have hgf : ∀ x, g.fn (f.fn x) = (f2CarrierAb W).zero :=
      fun x => congrArg (fun (τ : F2Hom X W) => τ.fn x) hg
    {
      fn := Quotient.lift
        (fun b => g.fn (Quotient.mk (f2Setoid Y) b))
        (fun a b hab => by
          change (Y.inK (vecAdd a.1 b.1) || f2ImPred f (vecAdd a.1 b.1)) = true at hab
          cases h1 : Y.inK (vecAdd a.1 b.1)
          · rw [h1, Bool.false_or] at hab
            rcases (f2ImPred_true_iff f (vecAdd a.1 b.1) (Y.inV_add a.1 b.1 a.2 b.2)).mp hab with ⟨x, hx⟩
            have hdiff : (f2CarrierAb W).add (g.fn (Quotient.mk (f2Setoid Y) a))
                (g.fn (Quotient.mk (f2Setoid Y) b)) = (f2CarrierAb W).zero := by
              rw [← g.map_add]
              change g.fn (Quotient.mk (f2Setoid Y) ⟨vecAdd a.1 b.1, _⟩) = _
              rw [← hx, hgf x]
            exact ab_eq_of_sub_eq_zero (f2CarrierAb W) hdiff
          · exact congrArg g.fn (Quotient.sound h1))
      map_zero := g.map_zero
      map_add := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ (fun a b => by
        change g.fn ((f2CarrierAb Y).add (Quotient.mk (f2Setoid Y) a) (Quotient.mk (f2Setoid Y) b)) = _
        exact g.map_add _ _)
    }
  desc_spec := fun {W} _ _ => abHom_ext (fun y => Quotient.inductionOn y (fun _ => rfl))
  desc_uniq := fun {W} _ _ u hu => abHom_ext (fun y => Quotient.inductionOn y (fun b =>
    congrArg (fun (τ : F2Hom Y W) => τ.fn (Quotient.mk (f2Setoid Y) b)) hu))

private theorem f2_mono_inj {X Y : F2Obj} (f : F2Hom X Y)
    (hmono : ∀ {W : F2Obj} (g₁ g₂ : F2Hom W X), f2Comp f g₁ = f2Comp f g₂ → g₁ = g₂) :
    ∀ x₁ x₂, f.fn x₁ = f.fn x₂ → x₁ = x₂ := by
  apply abHom_inj_of_ker_zero
  intro x hx
  have h1 : f2Comp f (f2Ker f).iota = f2Comp f (f2HomAb (f2KerObj f) X).zero := by
    rw [(f2Ker f).comp_zero]
    exact abHom_ext (fun _ => f.map_zero.symm)
  have h2 := hmono (f2Ker f).iota (f2HomAb (f2KerObj f) X).zero h1
  have h3 := congrArg (fun (τ : F2Hom (f2KerObj f) X) => τ.fn (f2ToKer f x)) h2
  change (f2KerIota f).fn (f2ToKer f x) = (f2CarrierAb X).zero at h3
  rw [f2KerIota_toKer f x hx] at h3
  exact h3

private theorem f2_epi_surj {X Y : F2Obj} (f : F2Hom X Y)
    (hepi : ∀ {W : F2Obj} (g₁ g₂ : F2Hom Y W), f2Comp g₁ f = f2Comp g₂ f → g₁ = g₂) :
    ∀ y, ∃ x, f.fn x = y := by
  have h1 : f2Comp (f2Coker f).pi f = f2Comp (f2HomAb Y (f2CokerObj f)).zero f := by
    rw [(f2Coker f).comp_zero]
    exact abHom_ext (fun _ => rfl)
  have h2 := hepi (f2Coker f).pi (f2HomAb Y (f2CokerObj f)).zero h1
  intro y
  refine Quotient.inductionOn y (fun b => ?_)
  have h3 := congrArg (fun (τ : F2Hom Y (f2CokerObj f)) => τ.fn (Quotient.mk (f2Setoid Y) b)) h2
  have h4 := Quotient.exact h3
  change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || f2ImPred f (vecAdd b.1 (vecZero Y.dim))) = true at h4
  rw [vecAdd_comm, vecAdd_zero_left] at h4
  cases hk : Y.inK b.1
  · rw [hk, Bool.false_or] at h4
    exact (f2ImPred_true_iff f b.1 b.2).mp h4
  · refine ⟨(f2CarrierAb X).zero, ?_⟩
    rw [f.map_zero]
    apply Quotient.sound
    change Y.inK (vecAdd (vecZero Y.dim) b.1) = true
    rw [vecAdd_zero_left]; exact hk

private noncomputable abbrev F2Space : AbCat where
  Obj := F2Obj
  Hom := F2Hom
  homAb := f2HomAb
  id := fun X => AbHom.id (f2CarrierAb X)
  comp := @f2Comp
  id_comp := fun _ => abHom_ext (fun _ => rfl)
  comp_id := fun _ => abHom_ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => abHom_ext (fun _ => rfl)
  comp_add_left := fun _ _ _ => abHom_ext (fun _ => rfl)
  comp_add_right := fun g f₁ f₂ => abHom_ext (fun x => g.map_add (f₁.fn x) (f₂.fn x))
  zeroObj := f2ZeroObj
  zeroObj_from := fun X f => abHom_ext (fun x => Quotient.inductionOn x (fun a => by
    have ha : Quotient.mk (f2Setoid f2ZeroObj) a = (f2CarrierAb f2ZeroObj).zero :=
      Quotient.sound rfl
    rw [ha, f.map_zero]; rfl))
  zeroObj_to := fun X f => abHom_ext (fun _ => Quotient.inductionOn (f.fn _) (fun _ =>
    Quotient.sound rfl))
  biprod := f2Biprod
  ker := @f2Ker
  coker := @f2Coker
  mono_is_ker := fun {X Y} f hmono {W} g hg => by
    have hinj := f2_mono_inj f hmono
    have him : ∀ w, ∃ x, f.fn x = g.fn w := by
      intro w
      have hw : (f2CokerPi f).fn (g.fn w) = (f2CarrierAb (f2CokerObj f)).zero :=
        congrArg (fun (τ : F2Hom W (f2CokerObj f)) => τ.fn w) hg
      generalize hy : g.fn w = y
      have hwy : (f2CokerPi f).fn y = (f2CarrierAb (f2CokerObj f)).zero := by
        rw [← hy]; exact hw
      refine Quotient.inductionOn y (fun b hwb hb => ?_) hwy hy
      have h4 := Quotient.exact hwb
      change (Y.inK (vecAdd b.1 (vecZero Y.dim)) || f2ImPred f (vecAdd b.1 (vecZero Y.dim))) = true at h4
      rw [vecAdd_comm, vecAdd_zero_left] at h4
      cases hk : Y.inK b.1
      · rw [hk, Bool.false_or] at h4
        rcases (f2ImPred_true_iff f b.1 b.2).mp h4 with ⟨x, hx⟩
        exact ⟨x, by rw [hx, ← hb]⟩
      · refine ⟨(f2CarrierAb X).zero, ?_⟩
        rw [f.map_zero]
        apply Quotient.sound
        change Y.inK (vecAdd (vecZero Y.dim) b.1) = true
        rw [vecAdd_zero_left]; exact hk
    let ufn : F2Carrier W → F2Carrier X := fun w => Classical.choose (him w)
    have hufn : ∀ w, f.fn (ufn w) = g.fn w := fun w => Classical.choose_spec (him w)
    refine ⟨{
      fn := ufn
      map_zero := hinj _ _ (by rw [hufn, g.map_zero, f.map_zero])
      map_add := fun w₁ w₂ => hinj _ _ (by rw [hufn, f.map_add, hufn, hufn, g.map_add])
    }, abHom_ext hufn⟩
  epi_is_coker := fun {X Y} f hepi {W} g hg => by
    have hsurj := f2_epi_surj f hepi
    have hker : ∀ x, f.fn x = (f2CarrierAb Y).zero → g.fn x = (f2CarrierAb W).zero := by
      intro x hx
      have h1 := congrArg (fun (τ : F2Hom (f2KerObj f) W) => τ.fn (f2ToKer f x)) hg
      change g.fn ((f2KerIota f).fn (f2ToKer f x)) = (f2CarrierAb W).zero at h1
      rw [f2KerIota_toKer f x hx] at h1
      exact h1
    have hwd : ∀ x₁ x₂, f.fn x₁ = f.fn x₂ → g.fn x₁ = g.fn x₂ := by
      intro x₁ x₂ h
      apply ab_eq_of_sub_eq_zero (f2CarrierAb W)
      change (f2CarrierAb W).add (g.fn x₁) (g.fn x₂) = (f2CarrierAb W).zero
      rw [← g.map_add]
      apply hker
      rw [f.map_add, h]
      exact (f2CarrierAb Y).add_left_neg _
    let ufn : F2Carrier Y → F2Carrier W := fun y => g.fn (Classical.choose (hsurj y))
    have hufn : ∀ x, ufn (f.fn x) = g.fn x :=
      fun x => hwd _ x (Classical.choose_spec (hsurj (f.fn x)))
    refine ⟨{
      fn := ufn
      map_zero := by
        have h := hufn (f2CarrierAb X).zero
        rw [f.map_zero, g.map_zero] at h
        exact h
      map_add := fun y₁ y₂ => by
        rcases hsurj y₁ with ⟨x₁, rfl⟩
        rcases hsurj y₂ with ⟨x₂, rfl⟩
        rw [← f.map_add, hufn, hufn, hufn, g.map_add]
    }, abHom_ext hufn⟩

-- Finite basis extraction & linear extension over F_2
private def f2Span {V : Type} (abV : AbGroupData V) : List V → V → Prop
  | [], x => x = abV.zero
  | b :: bs, x => f2Span abV bs x ∨ f2Span abV bs (abV.add x b)

private def f2Indep {V : Type} (abV : AbGroupData V) : List V → Prop
  | [] => True
  | b :: bs => ¬ f2Span abV bs b ∧ f2Indep abV bs

private theorem f2Span_zero {V : Type} (abV : AbGroupData V) :
    ∀ B, f2Span abV B abV.zero
  | [] => rfl
  | _ :: bs => Or.inl (f2Span_zero abV bs)

private theorem f2Span_add {V : Type} (abV : AbGroupData V)
    (htor : ∀ x, abV.add x x = abV.zero) :
    ∀ B x y, f2Span abV B x → f2Span abV B y → f2Span abV B (abV.add x y)
  | [], x, y, hx, hy => by change abV.add x y = abV.zero; rw [hx, hy, abV.zero_add]
  | b :: bs, x, y, hx, hy => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (f2Span_add abV htor bs x y hx hy)
    · right
      rw [abV.add_assoc]
      exact f2Span_add abV htor bs x (abV.add y b) hx hy
    · right
      have h : abV.add (abV.add x y) b = abV.add (abV.add x b) y := by
        rw [abV.add_assoc, abV.add_comm y b, ← abV.add_assoc]
      rw [h]
      exact f2Span_add abV htor bs (abV.add x b) y hx hy
    · left
      have h : abV.add x y = abV.add (abV.add x b) (abV.add y b) := by
        rw [abV.add_assoc, ← abV.add_assoc b y b, abV.add_comm b y, abV.add_assoc y b b,
            htor b, ab_add_zero]
      rw [h]
      exact f2Span_add abV htor bs (abV.add x b) (abV.add y b) hx hy

private theorem f2Span_self {V : Type} (abV : AbGroupData V) (htor : ∀ x, abV.add x x = abV.zero)
    (b : V) (bs : List V) : f2Span abV (b :: bs) b :=
  Or.inr (by rw [htor b]; exact f2Span_zero abV bs)

open Classical in
private noncomputable def f2ExtendBasis {V : Type} (abV : AbGroupData V) :
    List V → List V → List V
  | B, [] => B
  | B, a :: rest =>
    if _ : f2Span abV B a then f2ExtendBasis abV B rest
    else f2ExtendBasis abV (a :: B) rest

private theorem f2ExtendBasis_spec {V : Type} (abV : AbGroupData V)
    (htor : ∀ x, abV.add x x = abV.zero) :
    ∀ (L B : List V), f2Indep abV B →
      f2Indep abV (f2ExtendBasis abV B L) ∧
      (∀ x, f2Span abV B x → f2Span abV (f2ExtendBasis abV B L) x) ∧
      (∀ x ∈ L, f2Span abV (f2ExtendBasis abV B L) x)
  | [], B, hB => ⟨hB, fun _ h => h, fun _ h => nomatch h⟩
  | a :: rest, B, hB => by
    simp only [f2ExtendBasis]
    split
    · rename_i ha
      rcases f2ExtendBasis_spec abV htor rest B hB with ⟨hind, hsub, hmem⟩
      refine ⟨hind, hsub, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hsub x ha
      · exact hmem x hx'
    · rename_i ha
      have hB' : f2Indep abV (a :: B) := ⟨ha, hB⟩
      rcases f2ExtendBasis_spec abV htor rest (a :: B) hB' with ⟨hind, hsub, hmem⟩
      refine ⟨hind, fun x hx => hsub x (Or.inl hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hsub x (f2Span_self abV htor x B)
      · exact hmem x hx'

open Classical in
private noncomputable def f2LinOnSpan {V H : Type} (abV : AbGroupData V) (abH : AbGroupData H)
    (val : V → H) : List V → V → H
  | [], _ => abH.zero
  | b :: bs, x =>
    if _ : f2Span abV bs x then f2LinOnSpan abV abH val bs x
    else abH.add (val b) (f2LinOnSpan abV abH val bs (abV.add x b))

private theorem f2LinOnSpan_zero {V H : Type} (abV : AbGroupData V) (abH : AbGroupData H)
    (val : V → H) : ∀ B, f2LinOnSpan abV abH val B abV.zero = abH.zero
  | [] => rfl
  | b :: bs => by
    simp only [f2LinOnSpan, f2Span_zero abV bs, ↓reduceDIte]
    exact f2LinOnSpan_zero abV abH val bs

private theorem f2LinOnSpan_add {V H : Type} (abV : AbGroupData V) (abH : AbGroupData H)
    (htorV : ∀ x, abV.add x x = abV.zero) (htorH : ∀ y, abH.add y y = abH.zero)
    (val : V → H) :
    ∀ B, f2Indep abV B →
      ∀ x y, f2Span abV B x → f2Span abV B y →
        f2LinOnSpan abV abH val B (abV.add x y) =
          abH.add (f2LinOnSpan abV abH val B x) (f2LinOnSpan abV abH val B y)
  | [], _, _, _, _, _ => (abH.zero_add abH.zero).symm
  | b :: bs, ⟨hb_not, hbs⟩, x, y, hx, hy => by
    have hnot_both : ∀ z, f2Span abV bs z → ¬ f2Span abV bs (abV.add z b) := by
      intro z hz hzb
      have h : b = abV.add z (abV.add z b) := by
        rw [← abV.add_assoc, htorV z, abV.zero_add]
      rw [h] at hb_not
      exact hb_not (f2Span_add abV htorV bs z (abV.add z b) hz hzb)
    simp only [f2LinOnSpan]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hxy : f2Span abV bs (abV.add x y) := f2Span_add abV htorV bs x y hx hy
      simp only [hx, hy, hxy, ↓reduceDIte]
      exact f2LinOnSpan_add abV abH htorV htorH val bs hbs x y hx hy
    · have hny : ¬ f2Span abV bs y := fun h => hnot_both y h hy
      have hxyb : f2Span abV bs (abV.add (abV.add x y) b) := by
        rw [abV.add_assoc]; exact f2Span_add abV htorV bs x (abV.add y b) hx hy
      have hnxy : ¬ f2Span abV bs (abV.add x y) := fun h => hnot_both (abV.add x y) h hxyb
      simp only [hx, hny, hnxy, ↓reduceDIte]
      rw [abV.add_assoc, f2LinOnSpan_add abV abH htorV htorH val bs hbs x (abV.add y b) hx hy,
          abH.add_comm (val b), abH.add_assoc, abH.add_comm (f2LinOnSpan abV abH val bs (abV.add y b))]
    · have hnx : ¬ f2Span abV bs x := fun h => hnot_both x h hx
      have hxyb : f2Span abV bs (abV.add (abV.add x y) b) := by
        have h : abV.add (abV.add x y) b = abV.add (abV.add x b) y := by
          rw [abV.add_assoc, abV.add_comm y b, ← abV.add_assoc]
        rw [h]; exact f2Span_add abV htorV bs (abV.add x b) y hx hy
      have hnxy : ¬ f2Span abV bs (abV.add x y) := fun h => hnot_both (abV.add x y) h hxyb
      simp only [hnx, hy, hnxy, ↓reduceDIte]
      have h : abV.add (abV.add x y) b = abV.add (abV.add x b) y := by
        rw [abV.add_assoc, abV.add_comm y b, ← abV.add_assoc]
      rw [h, f2LinOnSpan_add abV abH htorV htorH val bs hbs (abV.add x b) y hx hy, abH.add_assoc]
    · have hnx : ¬ f2Span abV bs x := fun h => hnot_both x h hx
      have hny : ¬ f2Span abV bs y := fun h => hnot_both y h hy
      have hxy_eq : abV.add x y = abV.add (abV.add x b) (abV.add y b) := by
        rw [abV.add_assoc, ← abV.add_assoc b y b, abV.add_comm b y, abV.add_assoc y b b,
            htorV b, ab_add_zero]
      have hxy : f2Span abV bs (abV.add x y) := by
        rw [hxy_eq]; exact f2Span_add abV htorV bs (abV.add x b) (abV.add y b) hx hy
      simp only [hnx, hny, hxy, ↓reduceDIte]
      rw [hxy_eq, f2LinOnSpan_add abV abH htorV htorH val bs hbs (abV.add x b) (abV.add y b) hx hy]
      let fx := f2LinOnSpan abV abH val bs (abV.add x b)
      let fy := f2LinOnSpan abV abH val bs (abV.add y b)
      change abH.add fx fy = abH.add (abH.add (val b) fx) (abH.add (val b) fy)
      rw [abH.add_assoc, ← abH.add_assoc fx (val b) fy, abH.add_comm fx (val b),
          abH.add_assoc (val b) fx fy, ← abH.add_assoc (val b) (val b), htorH (val b),
          abH.zero_add]

private theorem f2LinOnSpan_mem {V H : Type} (abV : AbGroupData V) (abH : AbGroupData H)
    (htorV : ∀ x, abV.add x x = abV.zero) (val : V → H) :
    ∀ B, f2Indep abV B → ∀ b ∈ B, f2LinOnSpan abV abH val B b = val b
  | [], _, _, hb => nomatch hb
  | c :: bs, ⟨hc_not, hbs⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp only [f2LinOnSpan, hc_not, ↓reduceDIte, htorV b, f2LinOnSpan_zero, ab_add_zero]
    · have hspan : f2Span abV bs b := by
        clear hc_not hbs hb
        induction bs with
        | nil => exact nomatch hb'
        | cons d ds ih =>
          rcases List.mem_cons.mp hb' with rfl | h'
          · exact f2Span_self abV htorV b ds
          · exact Or.inl (ih h')
      simp only [f2LinOnSpan, hspan, ↓reduceDIte]
      exact f2LinOnSpan_mem abV abH htorV val bs hbs b hb'

private theorem f2Hom_eq_of_eq_on_basis {V H : Type} {abV : AbGroupData V} {abH : AbGroupData H}
    (htorV : ∀ x, abV.add x x = abV.zero)
    (f g : AbHom abV abH) :
    ∀ B, (∀ b ∈ B, f.fn b = g.fn b) → ∀ x, f2Span abV B x → f.fn x = g.fn x
  | [], _, x, hx => by rw [hx, f.map_zero, g.map_zero]
  | b :: bs, hB, x, hx => by
    have hbs : ∀ c ∈ bs, f.fn c = g.fn c := fun c hc => hB c (List.Mem.tail _ hc)
    rcases hx with hx | hx
    · exact f2Hom_eq_of_eq_on_basis htorV f g bs hbs x hx
    · have h1 := f2Hom_eq_of_eq_on_basis htorV f g bs hbs (abV.add x b) hx
      have hx_eq : x = abV.add (abV.add x b) b := by
        rw [abV.add_assoc, htorV b, ab_add_zero]
      rw [hx_eq, f.map_add, g.map_add, h1, hB b (List.Mem.head _)]

private def f2AllCarriers (X : F2Obj) : List (F2Carrier X) :=
  (allVecs X.dim).map (fun u =>
    if h : X.inV u = true then Quotient.mk (f2Setoid X) ⟨u, h⟩ else (f2CarrierAb X).zero)

private theorem mem_f2AllCarriers (X : F2Obj) (x : F2Carrier X) : x ∈ f2AllCarriers X := by
  refine Quotient.inductionOn x (fun a => ?_)
  have hm : a.1 ∈ allVecs X.dim := mem_allVecs a.1
  have hmap := List.mem_map_of_mem (f := fun u =>
    if h : X.inV u = true then Quotient.mk (f2Setoid X) ⟨u, h⟩ else (f2CarrierAb X).zero) hm
  simp only [a.2, ↓reduceDIte] at hmap
  exact hmap

private noncomputable def f2Basis (X : F2Obj) : List (F2Carrier X) :=
  f2ExtendBasis (f2CarrierAb X) [] (f2AllCarriers X)

private theorem f2Basis_spec (X : F2Obj) :
    f2Indep (f2CarrierAb X) (f2Basis X) ∧ ∀ x : F2Carrier X, f2Span (f2CarrierAb X) (f2Basis X) x := by
  have htor : ∀ x : F2Carrier X, (f2CarrierAb X).add x x = (f2CarrierAb X).zero :=
    fun x => (f2CarrierAb X).add_left_neg x
  rcases f2ExtendBasis_spec (f2CarrierAb X) htor (f2AllCarriers X) [] trivial with ⟨hind, _, hmem⟩
  exact ⟨hind, fun x => hmem x (mem_f2AllCarriers X x)⟩

private theorem f2Space_splitShortExact : SplitShortExact F2Space := by
  intro X Y Z u v hse
  have hsurj : ∀ z : F2Carrier Z, ∃ y : F2Carrier Y, v.fn y = z := f2_epi_surj v hse.2.1
  have htorZ : ∀ z : F2Carrier Z, (f2CarrierAb Z).add z z = (f2CarrierAb Z).zero :=
    fun z => (f2CarrierAb Z).add_left_neg z
  have htorY : ∀ y : F2Carrier Y, (f2CarrierAb Y).add y y = (f2CarrierAb Y).zero :=
    fun y => (f2CarrierAb Y).add_left_neg y
  let val : F2Carrier Z → F2Carrier Y := fun z => Classical.choose (hsurj z)
  have hval : ∀ z, v.fn (val z) = z := fun z => Classical.choose_spec (hsurj z)
  rcases f2Basis_spec Z with ⟨hind, hspan⟩
  let s : F2Hom Z Y := {
    fn := f2LinOnSpan (f2CarrierAb Z) (f2CarrierAb Y) val (f2Basis Z)
    map_zero := f2LinOnSpan_zero (f2CarrierAb Z) (f2CarrierAb Y) val (f2Basis Z)
    map_add := fun z₁ z₂ =>
      f2LinOnSpan_add (f2CarrierAb Z) (f2CarrierAb Y) htorZ htorY val (f2Basis Z) hind
        z₁ z₂ (hspan z₁) (hspan z₂)
  }
  refine ⟨s, abHom_ext (fun z => ?_)⟩
  exact f2Hom_eq_of_eq_on_basis htorZ (AbHom.comp v s) (AbHom.id (f2CarrierAb Z)) (f2Basis Z)
    (fun b hb => by
      change v.fn (f2LinOnSpan (f2CarrierAb Z) (f2CarrierAb Y) val (f2Basis Z) b) = b
      rw [f2LinOnSpan_mem (f2CarrierAb Z) (f2CarrierAb Y) htorZ val (f2Basis Z) hind b hb, hval b])
    z (hspan z)

-- 1-dimensional generator E of F2Space
private def f2ObjE : F2Obj where
  dim := 1
  inV := fun _ => true
  inK := fun u => !(u ⟨0, Nat.zero_lt_succ _⟩)
  inV_zero := rfl
  inV_add := fun _ _ _ _ => rfl
  inK_zero := rfl
  inK_add := fun u v hu hv => by
    simp only [Bool.not_eq_true'] at hu hv ⊢
    simp only [vecAdd, hu, hv]; rfl
  inK_sub := fun _ _ => rfl

private def f2E_one : F2Carrier f2ObjE :=
  Quotient.mk (f2Setoid f2ObjE) ⟨fun _ => true, rfl⟩

private def f2E_toBool : F2Carrier f2ObjE → Bool :=
  Quotient.lift (fun a => a.1 ⟨0, Nat.zero_lt_succ _⟩)
    (fun a b hab => by
      change (!(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) (b.1 ⟨0, Nat.zero_lt_succ _⟩))) = true at hab
      cases h1 : a.1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases h2 : b.1 ⟨0, Nat.zero_lt_succ _⟩
      · rfl
      · rw [h1, h2] at hab; exact Bool.noConfusion hab
      · rw [h1, h2] at hab; exact Bool.noConfusion hab
      · rfl)

private theorem f2E_cases (e : F2Carrier f2ObjE) :
    e = (f2CarrierAb f2ObjE).zero ∨ e = f2E_one := by
  refine Quotient.inductionOn e (fun a => ?_)
  cases h : a.1 ⟨0, Nat.zero_lt_succ _⟩
  · left
    apply Quotient.sound
    change (!(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) false)) = true
    rw [h]; rfl
  · right
    apply Quotient.sound
    change (!(xor (a.1 ⟨0, Nat.zero_lt_succ _⟩) true)) = true
    rw [h]; rfl

private theorem f2E_toBool_add (e₁ e₂ : F2Carrier f2ObjE) :
    f2E_toBool ((f2CarrierAb f2ObjE).add e₁ e₂) = xor (f2E_toBool e₁) (f2E_toBool e₂) := by
  refine Quotient.inductionOn₂ e₁ e₂ (fun _ _ => rfl)

private theorem f2E_end_cases (c : F2Hom f2ObjE f2ObjE) :
    c = (f2HomAb f2ObjE f2ObjE).zero ∨ c = AbHom.id (f2CarrierAb f2ObjE) := by
  rcases f2E_cases (c.fn f2E_one) with h0 | h1
  · left
    apply abHom_ext
    intro e
    rcases f2E_cases e with rfl | rfl
    · exact c.map_zero
    · exact h0
  · right
    apply abHom_ext
    intro e
    rcases f2E_cases e with rfl | rfl
    · exact c.map_zero
    · exact h1

-- Essential surjectivity: F_G(X) = AbHom (F2Hom X E) G
private def abHomGroup {G H : Type} (abG : AbGroupData G) (abH : AbGroupData H) :
    AbGroupData (AbHom abG abH) where
  zero := AbHom.zero abG abH
  add := AbHom.add
  neg := fun f => {
    fn := fun x => abH.neg (f.fn x)
    map_zero := by rw [f.map_zero, ab_neg_zero]
    map_add := fun a b => by rw [f.map_add, ab_neg_add]
  }
  add_assoc := fun _ _ _ => abHom_ext (fun _ => abH.add_assoc _ _ _)
  add_comm := fun _ _ => abHom_ext (fun _ => abH.add_comm _ _)
  zero_add := fun _ => abHom_ext (fun _ => abH.zero_add _)
  add_left_neg := fun _ => abHom_ext (fun _ => abH.add_left_neg _)

private noncomputable def doubleDualFunctor (G : Type) (abG : AbGroupData G) :
    AddFunctor F2Space where
  obj := fun X => AbHom (f2HomAb X f2ObjE) abG
  ab := fun X => abHomGroup (f2HomAb X f2ObjE) abG
  map := fun {X Y} f => {
    fn := fun ψ => {
      fn := fun φ => ψ.fn (AbHom.comp φ f)
      map_zero := by
        have h : AbHom.comp (f2HomAb Y f2ObjE).zero f = (f2HomAb X f2ObjE).zero :=
          abHom_ext (fun _ => rfl)
        rw [h, ψ.map_zero]
      map_add := fun φ₁ φ₂ => by
        have h : AbHom.comp ((f2HomAb Y f2ObjE).add φ₁ φ₂) f =
            (f2HomAb X f2ObjE).add (AbHom.comp φ₁ f) (AbHom.comp φ₂ f) :=
          abHom_ext (fun _ => rfl)
        rw [h, ψ.map_add]
    }
    map_zero := abHom_ext (fun _ => rfl)
    map_add := fun _ _ => abHom_ext (fun _ => rfl)
  }
  map_id := fun _ => abHom_ext (fun ψ => abHom_ext (fun φ => by
    change ψ.fn (AbHom.comp φ (AbHom.id _)) = ψ.fn φ
    have h : AbHom.comp φ (AbHom.id _) = φ := abHom_ext (fun _ => rfl)
    rw [h]))
  map_comp := fun _ _ => abHom_ext (fun _ => abHom_ext (fun _ => rfl))
  map_add := fun f₁ f₂ => abHom_ext (fun ψ => abHom_ext (fun φ => by
    change ψ.fn (AbHom.comp φ (AbHom.add f₁ f₂)) =
      abG.add (ψ.fn (AbHom.comp φ f₁)) (ψ.fn (AbHom.comp φ f₂))
    have h : AbHom.comp φ (AbHom.add f₁ f₂) =
        (f2HomAb _ f2ObjE).add (AbHom.comp φ f₁) (AbHom.comp φ f₂) :=
      abHom_ext (fun x => φ.map_add (f₁.fn x) (f₂.fn x))
    rw [h, ψ.map_add]))

-- Sum of list in an AbGroupData
private def abListSum {G : Type} (abG : AbGroupData G) : List G → G
  | [] => abG.zero
  | a :: rest => abG.add a (abListSum abG rest)

private theorem abHom_map_listSum {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f : AbHom abG abH) : ∀ (L : List G), f.fn (abListSum abG L) = abListSum abH (L.map f.fn)
  | [] => f.map_zero
  | a :: rest => by
    simp only [abListSum, List.map_cons, f.map_add, abHom_map_listSum f rest]

private theorem addFunctor_map_listSum {A : AbCat} (F : AddFunctor A) {X Y : A.Obj}
    (x : F.obj X) :
    ∀ (L : List (A.Hom X Y)),
      (F.map (abListSum (A.homAb X Y) L)).fn x =
        abListSum (F.ab Y) (L.map (fun h => (F.map h).fn x))
  | [] => addFunctor_map_zero_apply F x
  | h :: rest => by
    simp only [abListSum, List.map_cons, addFunctor_map_add_apply, addFunctor_map_listSum F x rest]

private theorem abListSum_add {G : Type} (abG : AbGroupData G) :
    ∀ {α : Type} (L : List α) (f g : α → G),
      abListSum abG (L.map (fun a => abG.add (f a) (g a))) =
        abG.add (abListSum abG (L.map f)) (abListSum abG (L.map g))
  | _, [], _, _ => (abG.zero_add abG.zero).symm
  | _, a :: rest, f, g => by
    simp only [List.map_cons, abListSum]
    rw [abListSum_add abG rest f g]
    rw [abG.add_assoc, ← abG.add_assoc (g a), abG.add_comm (g a) (abListSum abG (rest.map f)),
        abG.add_assoc (abListSum abG (rest.map f)), ← abG.add_assoc]

private theorem abListSum_zero {G : Type} (abG : AbGroupData G) :
    ∀ {α : Type} (L : List α),
      abListSum abG (L.map (fun _ => abG.zero)) = abG.zero
  | _, [] => rfl
  | _, _ :: rest => by simp only [List.map_cons, abListSum, abG.zero_add, abListSum_zero abG rest]

private theorem abListSum_swap {G : Type} (abG : AbGroupData G) {α β : Type} :
    ∀ (L₁ : List α) (L₂ : List β) (f : α → β → G),
      abListSum abG (L₁.map (fun a => abListSum abG (L₂.map (fun b => f a b)))) =
        abListSum abG (L₂.map (fun b => abListSum abG (L₁.map (fun a => f a b))))
  | [], L₂, _ => (abListSum_zero abG L₂).symm
  | a :: rest, L₂, f => by
    simp only [List.map_cons, abListSum]
    rw [abListSum_swap abG rest L₂ f, ← abListSum_add abG L₂]

-- Coordinate decomposition of any X : F2Obj along f2Basis X
private def f2Incl (X : F2Obj) (b : F2Carrier X) : F2Hom f2ObjE X where
  fn := fun e => if f2E_toBool e then b else (f2CarrierAb X).zero
  map_zero := rfl
  map_add := fun e₁ e₂ => by
    rw [f2E_toBool_add]
    cases f2E_toBool e₁ <;> cases f2E_toBool e₂
    · exact ((f2CarrierAb X).zero_add _).symm
    · exact ((f2CarrierAb X).zero_add b).symm
    · exact (ab_add_zero (f2CarrierAb X) b).symm
    · exact ((f2CarrierAb X).add_left_neg b).symm

private noncomputable def f2Coord (X : F2Obj) (b : F2Carrier X) : F2Hom X f2ObjE where
  fn := f2LinOnSpan (f2CarrierAb X) (f2CarrierAb f2ObjE)
    (fun c => if f2EqBool X c b then f2E_one else (f2CarrierAb f2ObjE).zero) (f2Basis X)
  map_zero := f2LinOnSpan_zero _ _ _ _
  map_add := fun x₁ x₂ => by
    rcases f2Basis_spec X with ⟨hind, hspan⟩
    exact f2LinOnSpan_add (f2CarrierAb X) (f2CarrierAb f2ObjE)
      (fun x => (f2CarrierAb X).add_left_neg x)
      (fun e => (f2CarrierAb f2ObjE).add_left_neg e)
      _ (f2Basis X) hind x₁ x₂ (hspan x₁) (hspan x₂)

private theorem f2Coord_mem (X : F2Obj) {b c : F2Carrier X}
    (hc : c ∈ f2Basis X) :
    (f2Coord X b).fn c = if f2EqBool X c b then f2E_one else (f2CarrierAb f2ObjE).zero := by
  rcases f2Basis_spec X with ⟨hind, _⟩
  exact f2LinOnSpan_mem (f2CarrierAb X) (f2CarrierAb f2ObjE)
    (fun x => (f2CarrierAb X).add_left_neg x) _ (f2Basis X) hind c hc

private theorem f2Indep_nodup {V : Type} (abV : AbGroupData V) (htor : ∀ x, abV.add x x = abV.zero) :
    ∀ B, f2Indep abV B → ∀ b, b ∈ B →
      ∀ (f : V → V), (∀ c ∈ B, c ≠ b → f c = abV.zero) →
        abListSum abV (B.map f) = f b
  | [], _, _, hb, _, _ => nomatch hb
  | a :: rest, ⟨ha_not, hrest⟩, b, hb, f, hf => by
    simp only [List.map_cons, abListSum]
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hrest0 : ∀ c ∈ rest, f c = abV.zero := fun c hc => by
        apply hf c (List.Mem.tail _ hc)
        intro hca
        subst hca
        have hspan : f2Span abV rest c := by
          clear ha_not hrest hf hb
          induction rest with
          | nil => exact nomatch hc
          | cons d ds ih =>
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact f2Span_self abV htor c ds
            · exact Or.inl (ih hc')
        exact ha_not hspan
      have hsum0 : abListSum abV (rest.map f) = abV.zero := by
        clear ha_not hrest hf hb
        induction rest with
        | nil => rfl
        | cons d ds ih =>
          simp only [List.map_cons, abListSum, hrest0 d (List.Mem.head _), abV.zero_add]
          exact ih (fun c hc => hrest0 c (List.Mem.tail _ hc))
      rw [hsum0, ab_add_zero]
    · have hne : a ≠ b := by
        intro hab
        subst hab
        have hspan : f2Span abV rest a := by
          clear ha_not hrest hf hb
          induction rest with
          | nil => exact nomatch hb'
          | cons d ds ih =>
            rcases List.mem_cons.mp hb' with rfl | hb''
            · exact f2Span_self abV htor a ds
            · exact Or.inl (ih hb'')
        exact ha_not hspan
      rw [hf a (List.Mem.head _) hne, abV.zero_add]
      exact f2Indep_nodup abV htor rest hrest b hb' f (fun c hc => hf c (List.Mem.tail _ hc))

private theorem f2Basis_decomp (X : F2Obj) :
    abListSum (f2HomAb X X) ((f2Basis X).map (fun b => AbHom.comp (f2Incl X b) (f2Coord X b))) =
      AbHom.id (f2CarrierAb X) := by
  rcases f2Basis_spec X with ⟨hind, hspan⟩
  have htor : ∀ x : F2Carrier X, (f2CarrierAb X).add x x = (f2CarrierAb X).zero :=
    fun x => (f2CarrierAb X).add_left_neg x
  apply abHom_ext
  intro x
  refine f2Hom_eq_of_eq_on_basis htor
    (abListSum (f2HomAb X X) ((f2Basis X).map (fun b => AbHom.comp (f2Incl X b) (f2Coord X b))))
    (AbHom.id (f2CarrierAb X)) (f2Basis X) ?_ x (hspan x)
  intro c hc
  have heval : ∀ (L : List (F2Hom X X)),
      (abListSum (f2HomAb X X) L).fn c = abListSum (f2CarrierAb X) (L.map (fun h => h.fn c)) := by
    intro L
    induction L with
    | nil => rfl
    | cons h rest ih => simp only [abListSum, List.map_cons]; exact congrArg ((f2CarrierAb X).add (h.fn c)) ih
  rw [heval, List.map_map]
  have hcomp_eq : ((fun h => h.fn c) ∘ fun b => AbHom.comp (f2Incl X b) (f2Coord X b)) =
      (fun b => (AbHom.comp (f2Incl X b) (f2Coord X b)).fn c) := rfl
  rw [hcomp_eq]
  have hterm : ∀ b ∈ f2Basis X, b ≠ c →
      ((fun b => (AbHom.comp (f2Incl X b) (f2Coord X b)).fn c) b) = (f2CarrierAb X).zero := by
    intro b _ hne
    change (f2Incl X b).fn ((f2Coord X b).fn c) = (f2CarrierAb X).zero
    rw [f2Coord_mem X hc]
    have hfalse : f2EqBool X c b = false := by
      cases h : f2EqBool X c b
      · rfl
      · exfalso; exact hne ((f2EqBool_true_iff X c b).mp h).symm
    rw [hfalse]; rfl
  rw [f2Indep_nodup (f2CarrierAb X) htor (f2Basis X) hind c hc _ hterm]
  change (f2Incl X c).fn ((f2Coord X c).fn c) = c
  rw [f2Coord_mem X hc]
  have htrue : f2EqBool X c c = true := (f2EqBool_true_iff X c c).mpr rfl
  rw [htrue]; rfl

private theorem part4b :
    ∃ (A : AbCat) (E : A.Obj),
      SplitShortExact A ∧
      A.id E ≠ (A.homAb E E).zero ∧
      (∀ (G : Type) (abG : AbGroupData G), (∀ x, abG.add x x = abG.zero) →
        ∃ (F : AddFunctor A) (_hF : IsExact F)
          (e : AbHom (F.ab E) abG) (eInv : AbHom abG (F.ab E)),
          AbHom.comp e eInv = AbHom.id abG ∧
          AbHom.comp eInv e = AbHom.id (F.ab E)) ∧
      (∀ (F G : AddFunctor A), IsExact F → IsExact G →
        (∀ (α β : NatTrans F G), α.app E = β.app E → α = β) ∧
        (∀ (f : AbHom (F.ab E) (G.ab E)), ∃ α : NatTrans F G, α.app E = f)) := by
  refine ⟨F2Space, f2ObjE, f2Space_splitShortExact, ?_, ?_, ?_⟩
  · -- A.id E ≠ 0
    intro h0
    have h1 := congrArg (fun (τ : F2Hom f2ObjE f2ObjE) => τ.fn f2E_one) h0
    have h2 := Quotient.exact h1
    exact Bool.noConfusion h2
  · -- Essential surjectivity onto 2-torsion abelian groups
    intro G abG htorG
    let F := doubleDualFunctor G abG
    have hF : IsExact F := splitShortExact_allExact F2Space f2Space_splitShortExact F
    let e : AbHom (F.ab f2ObjE) abG := {
      fn := fun ψ => ψ.fn (AbHom.id (f2CarrierAb f2ObjE))
      map_zero := rfl
      map_add := fun _ _ => rfl
    }
    let eInv : AbHom abG (F.ab f2ObjE) := {
      fn := fun g => {
        fn := fun φ => if f2E_toBool (φ.fn f2E_one) then g else abG.zero
        map_zero := rfl
        map_add := fun φ₁ φ₂ => by
          change (if f2E_toBool ((f2CarrierAb f2ObjE).add (φ₁.fn f2E_one) (φ₂.fn f2E_one))
            then g else abG.zero) = _
          rw [f2E_toBool_add]
          cases f2E_toBool (φ₁.fn f2E_one) <;> cases f2E_toBool (φ₂.fn f2E_one)
          · exact (abG.zero_add abG.zero).symm
          · exact (abG.zero_add g).symm
          · exact (ab_add_zero abG g).symm
          · exact (htorG g).symm
      }
      map_zero := abHom_ext (fun φ => by
        change (if f2E_toBool (φ.fn f2E_one) then abG.zero else abG.zero) = abG.zero
        split <;> rfl)
      map_add := fun g₁ g₂ => abHom_ext (fun φ => by
        change (if f2E_toBool (φ.fn f2E_one) then abG.add g₁ g₂ else abG.zero) =
          abG.add (if f2E_toBool (φ.fn f2E_one) then g₁ else abG.zero)
            (if f2E_toBool (φ.fn f2E_one) then g₂ else abG.zero)
        cases f2E_toBool (φ.fn f2E_one)
        · exact (abG.zero_add abG.zero).symm
        · rfl)
    }
    refine ⟨F, hF, e, eInv, ?_, ?_⟩
    · exact abHom_ext (fun _ => rfl)
    · apply abHom_ext
      intro ψ
      apply abHom_ext
      intro φ
      rcases f2E_end_cases φ with rfl | rfl
      · change abG.zero = ψ.fn (f2HomAb f2ObjE f2ObjE).zero
        exact ψ.map_zero.symm
      · rfl
  · -- Fullness and faithfulness of evaluation at E
    intro F G _ _
    have h_decomp_apply : ∀ (H : AddFunctor F2Space) (X : F2Obj) (x : H.obj X),
        x = abListSum (H.ab X) ((f2Basis X).map (fun b =>
          (H.map (f2Incl X b)).fn ((H.map (f2Coord X b)).fn x))) := by
      intro H X x
      have h1 := congrArg (fun (τ : F2Hom X X) => (H.map τ).fn x) (f2Basis_decomp X)
      rw [addFunctor_map_id_apply, addFunctor_map_listSum, List.map_map] at h1
      refine h1.symm.trans (congrArg (abListSum (H.ab X)) ?_)
      apply List.map_congr_left
      intro b _
      exact addFunctor_map_comp_apply H (f2Incl X b) (f2Coord X b) x
    refine ⟨?_, ?_⟩
    · -- Faithfulness
      intro α β hE
      apply natTrans_ext
      intro X x
      rw [h_decomp_apply F X x, abHom_map_listSum, abHom_map_listSum, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro b _
      change (α.app X).fn ((F.map (f2Incl X b)).fn ((F.map (f2Coord X b)).fn x)) =
        (β.app X).fn ((F.map (f2Incl X b)).fn ((F.map (f2Coord X b)).fn x))
      rw [α.naturality, β.naturality, hE]
    · -- Fullness
      intro f
      have hf_comm : ∀ (c : F2Hom f2ObjE f2ObjE) (e : F.obj f2ObjE),
          f.fn ((F.map c).fn e) = (G.map c).fn (f.fn e) := by
        intro c e
        rcases f2E_end_cases c with rfl | rfl
        · rw [addFunctor_map_zero_apply, f.map_zero, addFunctor_map_zero_apply]
        · rw [addFunctor_map_id_apply, addFunctor_map_id_apply]
      let α : NatTrans F G := {
        app := fun X => {
          fn := fun x =>
            abListSum (G.ab X) ((f2Basis X).map (fun b =>
              (G.map (f2Incl X b)).fn (f.fn ((F.map (f2Coord X b)).fn x))))
          map_zero := by
            have h : (f2Basis X).map (fun b =>
                (G.map (f2Incl X b)).fn (f.fn ((F.map (f2Coord X b)).fn (F.ab X).zero))) =
                (f2Basis X).map (fun _ => (G.ab X).zero) := by
              apply List.map_congr_left
              intro b _
              rw [(F.map (f2Coord X b)).map_zero, f.map_zero, (G.map (f2Incl X b)).map_zero]
            rw [h, abListSum_zero]
          map_add := fun x₁ x₂ => by
            have h : (f2Basis X).map (fun b =>
                (G.map (f2Incl X b)).fn (f.fn ((F.map (f2Coord X b)).fn ((F.ab X).add x₁ x₂)))) =
                (f2Basis X).map (fun b => (G.ab X).add
                  ((G.map (f2Incl X b)).fn (f.fn ((F.map (f2Coord X b)).fn x₁)))
                  ((G.map (f2Incl X b)).fn (f.fn ((F.map (f2Coord X b)).fn x₂)))) := by
              apply List.map_congr_left
              intro b _
              rw [(F.map (f2Coord X b)).map_add, f.map_add, (G.map (f2Incl X b)).map_add]
            rw [h, abListSum_add]
        }
        naturality := fun {X Y} h x => by
          change abListSum (G.ab Y) ((f2Basis Y).map (fun b =>
              (G.map (f2Incl Y b)).fn (f.fn ((F.map (f2Coord Y b)).fn ((F.map h).fn x))))) =
            (G.map h).fn (abListSum (G.ab X) ((f2Basis X).map (fun a =>
              (G.map (f2Incl X a)).fn (f.fn ((F.map (f2Coord X a)).fn x)))))
          -- Expand x along f2Basis X on the LHS
          have hL : (f2Basis Y).map (fun b =>
              (G.map (f2Incl Y b)).fn (f.fn ((F.map (f2Coord Y b)).fn ((F.map h).fn x)))) =
              (f2Basis Y).map (fun b =>
                abListSum (G.ab Y) ((f2Basis X).map (fun a =>
                  (G.map (f2Incl Y b)).fn ((G.map (f2Coord Y b)).fn
                    ((G.map h).fn ((G.map (f2Incl X a)).fn (f.fn ((F.map (f2Coord X a)).fn x)))))))) := by
            apply List.map_congr_left
            intro b _
            have hx := congrArg (fun z =>
              (G.map (f2Incl Y b)).fn (f.fn ((F.map (f2Coord Y b)).fn ((F.map h).fn z))))
              (h_decomp_apply F X x)
            refine hx.trans ?_
            rw [abHom_map_listSum, abHom_map_listSum, abHom_map_listSum, abHom_map_listSum,
                List.map_map, List.map_map, List.map_map, List.map_map]
            congr 1
            apply List.map_congr_left
            intro a _
            change (G.map (f2Incl Y b)).fn (f.fn ((F.map (f2Coord Y b)).fn
              ((F.map h).fn ((F.map (f2Incl X a)).fn ((F.map (f2Coord X a)).fn x))))) = _
            have hcompF : (F.map (f2Coord Y b)).fn ((F.map h).fn ((F.map (f2Incl X a)).fn
                ((F.map (f2Coord X a)).fn x))) =
                (F.map (f2Comp (f2Coord Y b) (f2Comp h (f2Incl X a)))).fn
                  ((F.map (f2Coord X a)).fn x) := by
              rw [addFunctor_map_comp_apply, addFunctor_map_comp_apply]
            rw [hcompF, hf_comm, addFunctor_map_comp_apply, addFunctor_map_comp_apply]
          rw [hL, abListSum_swap (G.ab Y) (f2Basis Y) (f2Basis X), abHom_map_listSum, List.map_map]
          congr 1
          apply List.map_congr_left
          intro a _
          exact (h_decomp_apply G Y ((G.map h).fn ((G.map (f2Incl X a)).fn
            (f.fn ((F.map (f2Coord X a)).fn x))))).symm
      }
      refine ⟨α, abHom_ext (fun e => ?_)⟩
      change abListSum (G.ab f2ObjE) ((f2Basis f2ObjE).map (fun b =>
          (G.map (f2Incl f2ObjE b)).fn (f.fn ((F.map (f2Coord f2ObjE b)).fn e)))) = f.fn e
      have hmap : (f2Basis f2ObjE).map (fun b =>
          (G.map (f2Incl f2ObjE b)).fn (f.fn ((F.map (f2Coord f2ObjE b)).fn e))) =
          (f2Basis f2ObjE).map (fun b =>
            (G.map (f2Incl f2ObjE b)).fn ((G.map (f2Coord f2ObjE b)).fn (f.fn e))) := by
        apply List.map_congr_left
        intro b _
        rw [hf_comm (f2Coord f2ObjE b) e]
      rw [hmap]
      exact (h_decomp_apply G f2ObjE (f.fn e)).symm

end OMA.P_mo_389624

theorem OMA.solution : type_of% @OMA.S_mo_389624.main := by
  refine ⟨?_, ?_, OMA.P_mo_389624.part3, ?_⟩
  · intro A
    exact ⟨OMA.P_mo_389624.part1a A, OMA.P_mo_389624.part1b A, OMA.P_mo_389624.part1c A,
      OMA.P_mo_389624.part1d A, OMA.P_mo_389624.part1e A⟩
  · intro A
    exact ⟨OMA.P_mo_389624.part2a A, OMA.P_mo_389624.part2b A, OMA.P_mo_389624.part2c A⟩
  · exact ⟨OMA.P_mo_389624.part4a, OMA.P_mo_389624.part4b⟩
