import OMAStatements.S_mo_275138

open CategoryTheory CategoryTheory.Limits SSet SSet.modelCategoryQuillen
open OMA.S_mo_275138 Simplicial Opposite
noncomputable section
namespace OMA_Helpers
abbrev V := (Δ[0] : SSet.{0})
abbrev D : SSet.{0} := (Functor.const _).obj Prop
abbrev T : Pt := Under.mk (𝟙 (⊤_ SSet.{0}))
abbrev Idx (m : SimplexCategoryᵒᵖ) := Fin (m.unop.len+1)
abbrev pts (X : SSet.{0}) := X _⦋0⦌
def v {X : SSet.{0}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) (i : Idx m) : pts X :=
  X.map (SimplexCategory.const ⦋0⦌ m.unop i).op x
lemma vm {X : SSet.{0}} {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : X.obj m) (i : Idx n) :
    v (X.map f x) i = v x (f.unop.toOrderHom i) := by
  unfold v
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl
lemma vn {X Y : SSet.{0}} (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (i : Idx m) :
    v (f.app m x) i = f.app _ (v x i) :=
  (ConcreteCategory.congr_hom (f.naturality _) x).symm
lemma vz {X : SSet.{0}} (x : pts X) (i : Fin 1) : v x i = x := by
  unfold v
  have hh : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
  rw [hh, op_id, X.map_id]; rfl
def color (P : Prop) (X : SSet.{0}) : X ⟶ D where
  app _ := ↾fun _ => P
  naturality _ _ _ := rfl
lemma cn {X Y : SSet.{0}} (f : X ⟶ Y) (P : Prop) : f ≫ color P _ = color P _ := rfl
def good (X : Pt) := ∀ a : X.right ⟶ D, X.hom ≫ a = color True _ → a = color True _
lemma cv {X : SSet.{0}} (a : X ⟶ D) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (i : Idx m) :
    a.app _ (v x i) = a.app m x := ConcreteCategory.congr_hom (a.naturality _) x
lemma allVal {X : SSet.{0}} {a : X ⟶ D} {P : Prop}
    (h : ∀ x : pts X, a.app _ x = P) : a = color P _ := by
  ext m x
  exact (cv a x 0).symm.trans (h _)
def Stable {X : SSet.{0}} (P : pts X → Prop) :=
  ∀ (x : X _⦋1⦌) (i j : Fin 2), P (v x i) → P (v x j)
lemma same {X : SSet.{0}} {P : pts X → Prop} (h : Stable P)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) (i j : Idx m) : P (v x i) = P (v x j) := by
  have aux (a b : Idx m) (e : a ≤ b) : P (v x a) = P (v x b) := by
    let y := X.map (SimplexCategory.mkOfLe a b e).op x
    have hh := propext (Iff.intro (h y 0 1) (h y 1 0))
    unfold y at hh
    rw [vm,vm] at hh
    exact hh
  rcases le_total i j with l|l
  · exact aux i j l
  · exact (aux j i l).symm
def paint {X : SSet.{0}} (P : pts X → Prop) (h : Stable P) : X ⟶ D where
  app _ := ↾fun x => P (v x 0)
  naturality m n u := by
    ext x
    change P (v (X.map u x) 0) = P (v x 0)
    rw [vm, same h x _ 0]
lemma pv {X : SSet.{0}} (P : pts X → Prop) (h : Stable P) (x : pts X) :
    (paint P h).app _ x = P x := congrArg P (vz x 0)
lemma apex {n : ℕ} (i j : Fin (n+2)) (h : j ≠ i) :
    ∃ k : Fin (n+1), j.succAbove k = i := Fin.exists_succAbove_eq h.symm
lemma hfval {n : ℕ} {i j : Fin (n+2)} (h : j ≠ i) (k : Fin (n+1)) :
    stdSimplex.obj₀Equiv (v (horn.face.{0} i j h) k).val = j.succAbove k := rfl
lemma hfext {n : ℕ} {i j k : Fin (n+2)} (hj : j ≠ i) (hk : k ≠ i) (a b : Fin (n+1))
    (h : j.succAbove a = k.succAbove b) :
    v (horn.face.{0} i j hj) a = v (horn.face i k hk) b :=
  Subtype.ext (stdSimplex.obj₀Equiv.injective h)
lemma hc {n : ℕ} (i : Fin (n+2)) (a : (Λ[n+1,i] : SSet.{0}) ⟶ D) : ∃ P, a = color P _ := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨x,hx⟩ := apex i j hj
  refine ⟨a.app _ (v (horn.face i j hj) x), ?_⟩
  apply horn.hom_ext
  intro k hk
  obtain ⟨y,hy⟩ := apex i k hk
  rw [← cv a _ y, hfext hk hj y x (hy.trans hx.symm)]
  rfl
open MorphismProperty
lemma dkan : J.rlp (terminal.from D) := by
  intro X Y f h
  simp only [J, iSup_iff] at h
  obtain ⟨n,⟨i⟩⟩ := h
  constructor
  intro a b sq
  obtain ⟨P,rfl⟩ := hc i a
  exact ⟨⟨⟨color P _, rfl, Subsingleton.elim _ _⟩⟩⟩
lemma dpt : J.rlp (color True (⊤_ SSet.{0})) := by
  intro X Y f h
  simp only [J, iSup_iff] at h
  obtain ⟨n,⟨i⟩⟩ := h
  constructor
  intro a b sq
  obtain ⟨j,hj⟩ := exists_ne i
  have he : b = color True _ := by
    apply SSet.yonedaEquiv.injective
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌)) (horn.face i j hj)
    change True = b.app _ (horn.face i j hj).val at e
    have z := ConcreteCategory.congr_hom (b.naturality (SimplexCategory.δ j).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋n+1⦌))
    exact (show b.app _ (horn.face i j hj).val = SSet.yonedaEquiv b from z).symm.trans e.symm
  subst b
  exact ⟨⟨⟨terminal.from _, Subsingleton.elim _ _, rfl⟩⟩⟩
lemma ag {X Y : Pt} (i : X ⟶ Y) (hi : J.rlp.llp i.right) : good X ↔ good Y := by
  constructor
  · intro hx a ha
    have d := hi _ dpt
    have sq : CommSq (terminal.from _) i.right (color True (⊤_ SSet)) a :=
      ⟨(hx (i.right ≫ a) (by rw [← Category.assoc, CategoryTheory.Under.w, ha])).symm⟩
    exact sq.fac_right.symm
  · intro hy a ha
    have d := hi _ dkan
    have sq : CommSq a i.right (terminal.from D) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
    have hl := hy sq.lift (by rw [← CategoryTheory.Under.w i, Category.assoc, sq.fac_left, ha])
    rw [← sq.fac_left, hl, cn]
lemma colGood {A : Type} [SmallCategory A] (F : A ⥤ Pt) (h : ∀ d, good (F.obj d)) : good (colimit F) := by
  intro a ha
  let W : Pt := CategoryTheory.Under.mk (color True (⊤_ SSet))
  have e : (CategoryTheory.Under.homMk a ha : colimit F ⟶ W) =
      CategoryTheory.Under.homMk (color True _) (by rfl) := by
    apply colimit.hom_ext
    intro d
    apply CategoryTheory.Under.UnderMorphism.ext
    exact h d ((colimit.ι F d).right ≫ a) (by rw [← Category.assoc, CategoryTheory.Under.w, ha])
  exact congrArg (fun u => u.right) e
def constV {X : SSet.{0}} (Y : SSet.{0}) (x : pts X) : Y ⟶ X :=
  stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm x
lemma constVz {X Y : SSet.{0}} (x : pts X) (y : pts Y) : (constV Y x).app _ y = x := by
  have e : (stdSimplex.isTerminalObj₀.from Y).app _ y = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
    stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega)
  rw [constV,NatTrans.comp_app,ConcreteCategory.comp_apply,e]
  exact SSet.yonedaEquiv.apply_symm_apply x
lemma liftFace {X Y : SSet.{0}} (p : X ⟶ Y) (hp : J.rlp p)
    (e : Y _⦋1⦌) (k : Fin 2) (x : pts X) (hx : p.app _ x = v e k) :
    ∃ b : X _⦋1⦌, v b k = x ∧ p.app _ b = e := by
  haveI := hp _ (horn_ι_mem_J 1 k)
  let a := constV (Λ[1,k] : SSet) x
  have sq : CommSq a (horn 1 k).ι p (SSet.yonedaEquiv.symm e) := by
    constructor
    apply horn.hom_ext
    intro j hj
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, show a = _ from rfl, constVz, hx]
    obtain ⟨l,hl⟩ := apex k j hj
    have ek : (horn.face.{0} k j hj).val = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := by
      apply stdSimplex.obj₀Equiv.injective
      rw [show l = 0 by omega] at hl
      exact hl
    change _ = (SSet.yonedaEquiv.symm e).app _ (horn.face k j hj).val
    rw [ek]
    rfl
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, by rw [← SSet.yonedaEquiv_comp,sq.fac_right,Equiv.apply_symm_apply]⟩
  let z : (Λ[1,k] : SSet.{0}) _⦋0⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k),by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j,hj⟩ := exists_ne k
    exact ⟨j,hj,fun ⟨_,h⟩ => hj h.symm⟩⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) z
  have eq' := ConcreteCategory.congr_hom (sq.lift.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  exact eq'.symm.trans (eq.trans (constVz x z))
lemma extGood {E B : Pt} (p : E ⟶ B) (hp : J.rlp p.right) (hb : good B)
    (hf : good (pullback p (initial.to B))) : good E := by
  intro a ha
  let P : pts B.right → Prop := fun y => ∀ x : pts E.right, p.right.app _ x = y → a.app _ x
  have hh : Stable P := by
    intro e j k h x hx
    obtain ⟨b,hb',he⟩ := liftFace p.right hp e k x hx
    rw [← hb', cv a b k, ← cv a b j]
    exact h _ (by rw [← vn, he])
  have g : B.hom ≫ paint P hh = color True _ := by
    apply allVal
    intro y
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, pv]
    apply eq_true
    intro x hx
    let q := initial.to B
    have pb := (IsPullback.of_hasPullback p q).map (CategoryTheory.Under.forget _)
    let z := SSet.yonedaEquiv.symm y
    let u := SSet.yonedaEquiv.symm x
    have hq : u ≫ p.right = (z ≫ (⊥_ Pt).hom) ≫ q.right := by
      rw [Category.assoc, CategoryTheory.Under.w]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp]
      unfold u z
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,hx]
    let t : V ⟶ (pullback p q).right := pb.lift u (z ≫ (⊥_ Pt).hom) hq
    have ht : t ≫ (pullback.fst p q).right = u := pb.lift_fst _ _ _
    have ht' := hf ((pullback.fst p q).right ≫ a) (by rw [← Category.assoc, CategoryTheory.Under.w, ha])
    have e : u ≫ a = color True _ := by rw [← ht,Category.assoc,ht',cn]
    have r := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_comp,show SSet.yonedaEquiv u = x from Equiv.apply_symm_apply _ _] at r
    rw [r]
    exact True.intro
  apply allVal
  intro x
  apply eq_true
  have h : (paint P hh).app _ (p.right.app _ x) := by rw [hb _ g]; exact True.intro
  rw [pv] at h
  exact h x rfl
abbrev Two : SSet.{0} := (Functor.const _).obj (Fin 2)
def inc : Two ⟶ Δ[1] where
  app m := ↾fun j => stdSimplex.objMk (OrderHom.const _ j)
  naturality _ _ _ := rfl
instance : Mono inc := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro i j h
  exact congrArg (fun z : (Δ[1] : SSet.{0}).obj m => z.down.toOrderHom 0) h
def pair {X : SSet.{0}} (f : Fin 2 → pts X) : Two ⟶ X where
  app m := ↾fun j => ((constV Two (f j)).app m j)
  naturality m n u := by
    ext j
    exact ConcreteCategory.congr_hom ((constV Two (f j)).naturality u) j
lemma tg {X Y : Pt} (p : X ⟶ Y) (hp : I.rlp p.right) : good X ↔ good Y := by
  rw [← rlp_monomorphisms] at hp
  have hm : Mono Y.hom := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  have hs := hp Y.hom hm
  have sq : CommSq X.hom Y.hom p.right (𝟙 _) := ⟨by rw [CategoryTheory.Under.w, Category.comp_id]⟩
  constructor
  · intro hx a ha
    have e := hx (p.right ≫ a) (by rw [← Category.assoc, CategoryTheory.Under.w, ha])
    rw [← Category.id_comp a, ← sq.fac_right, Category.assoc, e, cn]
  · intro hy a ha
    have e := hy (sq.lift ≫ a) (by rw [← Category.assoc, sq.fac_left, ha])
    apply allVal
    intro x
    let y := p.right.app _ x
    let f : Fin 2 → pts X.right := fun j => if j = 0 then x else sq.lift.app _ y
    have ef (j : Fin 2) : p.right.app _ (f j) = y := by
      unfold f
      split
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right _) y
    have hi := hp inc (show Mono inc by infer_instance)
    have s : CommSq (pair f) inc p.right (constV _ y) := by
      constructor
      have aux (j : Fin 2) : constV Two (f j) ≫ p.right = inc ≫ constV _ y := by
        unfold constV
        rw [Category.assoc, ← Category.assoc inc, show inc ≫ stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from Two from stdSimplex.isTerminalObj₀.hom_ext _ _]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,Equiv.apply_symm_apply,ef]
      ext m j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (aux j) m) j
    have hj (j : Fin 2) : a.app _ (f j) = SSet.yonedaEquiv (s.lift ≫ a) := by
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_left (op ⦋0⦌)) j
      have hz : s.lift.app _ (inc.app (op ⦋0⦌) j) = f j := eq.trans (constVz (Y := Two) (f j) j)
      rw [← hz]
      exact ConcreteCategory.congr_hom ((s.lift ≫ a).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    exact ((hj 0).trans (hj 1).symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app e _) y)
lemma closed : StronglyClosed {X | good X} := by
  refine ⟨?_, fun _ _ _ _ h => colGood _ h, fun _ _ p hp => extGood p hp⟩
  rintro X Y f ⟨Z,i,p,_,hi,hp⟩
  exact (ag i hi).trans (tg p hp)
open MorphismProperty
abbrev Lab : SSet.{0} where
  obj m := Idx m → Prop
  map f := ↾fun c i => c (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev RelS (m : SimplexCategoryᵒᵖ) :=
  {r : Idx m → Idx m → Prop // ∀ x y z, r x y = (r x z = r y z)}
abbrev Base : SSet.{0} where
  obj m := RelS m
  map f := ↾fun r => ⟨fun i j => r.val (f.unop.toOrderHom i) (f.unop.toOrderHom j),
    fun _ _ _ => r.property _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl
lemma flipEq (x y z : Prop) : (x = y) = ((x = z) = (y = z)) := by
  simp only [eq_iff_iff]
  tauto
def cover : Lab ⟶ Base where
  app _ := ↾fun c => ⟨fun i j => c i = c j, fun _ _ _ => flipEq _ _ _⟩
  naturality _ _ _ := rfl
def label {X : SSet.{0}} (f : pts X → Prop) : X ⟶ Lab where
  app _ := ↾fun x i => f (v x i)
  naturality m n u := by
    ext x i
    exact (congrArg f (vm u x i)).to_iff
lemma lv {X : SSet.{0}} (a : X ⟶ Lab) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (i : Idx m) :
    a.app _ (v x i) 0 = a.app _ x i :=
  congrFun (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const ⦋0⦌ m.unop i).op) x) 0
lemma labExt {X : SSet.{0}} {a b : X ⟶ Lab}
    (h : ∀ x : pts X, a.app _ x 0 = b.app _ x 0) : a = b := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  rw [← lv a x, ← lv b x, h]
lemma labTriv : I.rlp (terminal.from Lab) := by
  classical
  rw [← rlp_monomorphisms]
  intro X Y f hf
  change Mono f at hf
  have inj := (mono_iff_injective (f.app (op ⦋0⦌))).mp inferInstance
  constructor
  intro a b sq
  refine ⟨⟨⟨label (Function.extend (f.app (op ⦋0⦌)) (fun x => a.app _ x 0) (fun _ => True)), ?_, Subsingleton.elim _ _⟩⟩⟩
  apply labExt
  intro x
  change Function.extend (f.app (op ⦋0⦌)) (fun x => a.app _ x 0) (fun _ => True) (v (f.app _ x) 0) = _
  rw [vz, inj.extend_apply]
lemma coverKan : J.rlp cover := by
  intro X Y f h
  simp only [J, iSup_iff] at h
  obtain ⟨n,⟨i⟩⟩ := h
  constructor
  intro a b sq
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨x,hx⟩ := apex i j hj
  let t := a.app _ (horn.face i j hj) x
  let r := SSet.yonedaEquiv b
  let c : Lab _⦋n+1⦌ := fun k => r.val k i = t
  let l := (SSet.yonedaEquiv (X := Lab)).symm c
  have e : l ≫ cover = b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,show SSet.yonedaEquiv l = c from Equiv.apply_symm_apply _ _]
    apply Subtype.ext
    funext u w
    exact (flipEq _ _ t).symm.trans (r.property u w i).symm
  refine ⟨⟨⟨l,?_,e⟩⟩⟩
  have q : ((horn _ i).ι ≫ l) ≫ cover = a ≫ cover := by rw [Category.assoc,e,sq.w]
  apply horn.hom_ext
  intro k hk
  obtain ⟨y,hy⟩ := apex i k hk
  let z := horn.face.{0} i k hk
  have ht : a.app _ z y = t := by
    rw [← lv, show z = horn.face i k hk from rfl, hfext hk hj y x (hy.trans hx.symm), lv]
  have hl : ((horn _ i).ι ≫ l).app _ z y = t := by
    change (r.val (k.succAbove y) i = t) = t
    rw [hy,r.property i i i]
    simp
  funext u
  have eq := congrFun (congrFun (congrArg Subtype.val
    (ConcreteCategory.congr_hom (NatTrans.congr_app q _) z)) u) y
  change (((horn _ i).ι ≫ l).app _ z u = ((horn _ i).ι ≫ l).app _ z y) =
    (a.app _ z u = a.app _ z y) at eq
  rw [hl, ht] at eq
  exact propext (by simp only [eq_iff_iff] at eq; change (((horn _ i).ι ≫ l).app _ z u ↔ a.app _ z u); tauto)
lemma relcompat {n : ℕ} {i j k : Fin (n+2)} (a : (Λ[n+1,i] : SSet.{0}) ⟶ Base)
    (hj : j ≠ i) (hk : k ≠ i) (u w s t : Fin (n+1))
    (hu : j.succAbove u = k.succAbove s) (hw : j.succAbove w = k.succAbove t)
    (h : u ≤ w) :
    (a.app _ (horn.face i j hj)).val u w = (a.app _ (horn.face i k hk)).val s t := by
  have h' : s ≤ t := (Fin.strictMono_succAbove k).le_iff_le.mp (by
    rw [← hu, ← hw]; exact (Fin.strictMono_succAbove j).monotone h)
  let f := (SimplexCategory.mkOfLe u w h).op
  let g := (SimplexCategory.mkOfLe s t h').op
  have eq : (Λ[n+1,i] : SSet.{0}).map f (horn.face i j hj) =
      (Λ[n+1,i] : SSet.{0}).map g (horn.face i k hk) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro l
    fin_cases l
    · exact hu
    · exact hw
  have q := ConcreteCategory.congr_hom (a.naturality f) (horn.face i j hj)
  have r := ConcreteCategory.congr_hom (a.naturality g) (horn.face i k hk)
  have eq' := q.symm.trans ((congrArg (fun z => a.app _ z) eq).trans r)
  exact congrFun (congrFun (congrArg Subtype.val eq') 0) 1
lemma rsymm {m : SimplexCategoryᵒᵖ} (r : RelS m) (x y : Idx m) : r.val x y = r.val y x :=
  (r.property x y x).trans ((eq_comm (a := r.val x x) (b := r.val y x)).eq.trans (r.property y x x).symm)
lemma baseKan : J.rlp (terminal.from Base) := by
  classical
  intro X Y f h
  simp only [J, iSup_iff] at h
  obtain ⟨n,⟨i⟩⟩ := h
  constructor
  intro a b sq
  let c : Lab _⦋n+1⦌ := fun l => ∃ (j : Fin (n+2)) (hj : j ≠ i) (x y : Fin (n+1)),
    j.succAbove x = l ∧ j.succAbove y = i ∧ (a.app _ (horn.face i j hj)).val x y
  let l := (SSet.yonedaEquiv (X := Lab)).symm c
  refine ⟨⟨⟨l ≫ cover,?_,Subsingleton.elim _ _⟩⟩⟩
  apply horn.hom_ext
  intro k hk
  obtain ⟨t,ht⟩ := apex i k hk
  let r := a.app _ (horn.face i k hk)
  have hc' (s : Fin (n+1)) : c (k.succAbove s) = r.val s t := by
    apply propext
    constructor
    · rintro ⟨j,hj,u,w,hu,hw,huw⟩
      have hw' := hw.trans ht.symm
      rcases le_total u w with h|h
      · exact (relcompat a hj hk u w s t hu hw' h).mp huw
      · exact (rsymm r t s).mp ((relcompat a hj hk w u t s hw' hu h).mp
          ((rsymm (a.app _ (horn.face i j hj)) u w).mp huw))
    · exact fun hs => ⟨k,hk,s,t,rfl,ht,hs⟩
  apply Subtype.ext
  funext x y
  change (c (k.succAbove x) = c (k.succAbove y)) = r.val x y
  rw [hc',hc',← r.property]
lemma wiso {X Y : Pt} (f : X ⟶ Y) [IsIso f] : Weak f := by
  haveI : IsIso f.right := (CategoryTheory.Under.forget _).map_isIso f
  refine ⟨X, 𝟙 X, f, Category.id_comp _, ?_, MorphismProperty.of_isIso _ _⟩
  change J.rlp.llp (𝟙 X.right)
  exact MorphismProperty.of_isIso _ _
def termT : IsTerminal T :=
  IsTerminal.ofUniqueHom (fun X => CategoryTheory.Under.homMk (terminal.from _) (terminalIsTerminal.hom_ext _ _))
    (fun X f => by apply CategoryTheory.Under.UnderMorphism.ext; exact terminalIsTerminal.hom_ext _ _)
def initT : IsInitial T :=
  IsInitial.ofUniqueHom (fun X => CategoryTheory.Under.homMk X.hom (Category.id_comp _))
    (fun X f => by apply CategoryTheory.Under.UnderMorphism.ext; exact (Category.id_comp _).symm.trans (CategoryTheory.Under.w f))
instance : IsIso (terminal.from T) := by
  rw [show terminal.from T = (termT.uniqueUpToIso terminalIsTerminal).hom from Subsingleton.elim _ _]
  infer_instance
abbrev R := pullback (𝟙 T) (initial.to T)
lemma idfib {A : Pt} (j : A ⟶ T) [IsIso j] : Fiber (CategoryTheory.Arrow.mk (𝟙 A)) R := by
  haveI : IsIso (terminal.from T).right := (CategoryTheory.Under.forget _).map_isIso _
  refine ⟨T,T,j,j,𝟙 _,wiso _,wiso _,by simp, MorphismProperty.of_isIso _ _,?_,rfl⟩
  change J.rlp (𝟙 T.right)
  exact MorphismProperty.of_isIso _ _
def W : Pt := CategoryTheory.Under.mk (color True (⊤_ SSet))
def g : T ⟶ W := CategoryTheory.Under.homMk (color True _) (by simp [T,W])
instance : Mono g := ⟨fun _ _ _ => termT.hom_ext _ _⟩
abbrev U := pullback g (initial.to W)
lemma gfib : Fiber (CategoryTheory.Arrow.mk g) U := by
  refine ⟨T,W,𝟙 _,𝟙 _,g,wiso _,wiso _,by simp,?_,dpt,rfl⟩
  haveI : IsIso (terminal.from T).right := (CategoryTheory.Under.forget _).map_isIso _
  rw [show terminal.from W = termT.from W ≫ terminal.from T from Subsingleton.elim _ _]
  apply MorphismProperty.comp_mem _ _ _ _ (MorphismProperty.of_isIso J.rlp (terminal.from T).right)
  exact dkan
lemma reduction (sg : Arrow Pt) (SY : Pt) (hs : Suspends (CategoryTheory.Arrow.mk g) sg)
    (hf : Fiber sg SY) (hn : ¬good SY) : ¬ (type_of% @OMA.S_mo_275138.main) := by
  intro H
  let A := pushout (𝟙 T) (terminal.from T)
  let sf := CategoryTheory.Arrow.mk (𝟙 A)
  have ss : Suspends (CategoryTheory.Arrow.mk (𝟙 T)) sf := by
    refine ⟨T,T,𝟙 _,𝟙 _,𝟙 _,by simp,?_,?_,wiso _,wiso _,?_⟩
    · change Mono (𝟙 T.right); infer_instance
    · change Mono (𝟙 T.right); infer_instance
    apply congrArg CategoryTheory.Arrow.mk
    apply pushout.hom_ext <;> simp [A]
  haveI : IsIso (pullback.snd g (initial.to W)) := by
    rw [show initial.to W = initial.to T ≫ g from Subsingleton.elim _ _]
    exact pullback_snd_iso_of_right_factors_mono (initial.to T) g
  have b : Below R U := by
    intro C hc' hr
    apply (hc'.1 _ (wiso (pullback.snd g (initial.to W)))).mpr
    exact (hc'.1 _ (wiso (pullback.snd (𝟙 T) (initial.to T)))).mp hr
  apply hn
  apply H _ _ _ _ _ _ _ _ ss hs (idfib (𝟙 T)) gfib (idfib (inv (pushout.inl (𝟙 T) (terminal.from T)))) hf b _ closed
  apply (closed.1 _ (wiso (pullback.snd (𝟙 T) (initial.to T)))).mpr
  intro a ha
  have eq : (CategoryTheory.Under.homMk a ha : (⊥_ Pt) ⟶ W) = CategoryTheory.Under.homMk (color True _) (by rfl) := Subsingleton.elim _ _
  exact congrArg (fun u => u.right) eq
lemma factorPt {X Y : Pt} (f : X ⟶ Y) :
    ∃ (Z : Pt) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ J.rlp.llp i.right ∧ J.rlp p.right := by
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f.right
  let Z : Pt := CategoryTheory.Under.mk (X.hom ≫ d.i)
  let i : X ⟶ Z := CategoryTheory.Under.homMk d.i rfl
  let p : Z ⟶ Y := CategoryTheory.Under.homMk d.p (by
    change (X.hom ≫ d.i) ≫ d.p = Y.hom
    rw [Category.assoc,d.fac,CategoryTheory.Under.w])
  exact ⟨Z,i,p,CategoryTheory.Under.UnderMorphism.ext d.fac,d.hi,d.hp⟩
lemma wa {X Y : Pt} (f : X ⟶ Y) (h : J.rlp.llp f.right) : Weak f := by
  refine ⟨Y,f,𝟙 _,Category.comp_id _,h,?_⟩
  change I.rlp (𝟙 Y.right)
  exact MorphismProperty.of_isIso _ _
abbrev pt0 : pts (⊤_ SSet.{0}) := SSet.yonedaEquiv (terminal.from V)
def solid (X : SSet.{0}) : X ⟶ Lab where
  app _ := ↾fun _ _ => True
  naturality _ _ _ := rfl
lemma detects {E B : Pt} (p : E ⟶ B) (hp : J.rlp p.right)
    (q : B.right ⟶ Base) (hq0 : B.hom ≫ q = solid _ ≫ cover) (u : E.right ⟶ Lab) (hu : E.hom ≫ u = solid _)
    (comm : u ≫ cover = p.right ≫ q)
    (e : B.right _⦋1⦌) (he : ∀ i, v e i = B.hom.app _ pt0)
    (hn : ¬ (q.app _ e).val 0 1) : ¬ good (pullback p (initial.to B)) := by
  intro h
  let F := pullback p (initial.to B)
  let a := (pullback.fst p (initial.to B)).right ≫ u
  have ha : F.hom ≫ a = solid _ := by
    unfold F a
    rw [← Category.assoc,CategoryTheory.Under.w,hu]
  let P : pts F.right → Prop := fun x => a.app _ x 0
  have st : Stable P := by
    intro x i j
    have hc : a ≫ cover = (pullback.snd p (initial.to B) ≫ initial.to B).right ≫ q := by
      unfold a
      rw [Category.assoc,comm,← Category.assoc, ← pullback.condition]
      rfl
    have ev := ConcreteCategory.congr_hom (NatTrans.congr_app hc _) x
    have eq : (initial.to B).right ≫ q = (initial.to T).right ≫ solid _ ≫ cover := by
      rw [show initial.to B = initial.to T ≫ initT.to B from Subsingleton.elim _ _]
      change ((initial.to T).right ≫ B.hom) ≫ q = _
      rw [Category.assoc,hq0]
      rfl
    change _ = ((((pullback.snd p (initial.to B)).right ≫ (initial.to B).right) ≫ q).app _) x at ev
    rw [Category.assoc _ (initial.to B).right q,eq] at ev
    have ht : a.app _ x i = a.app _ x j :=
      (congrFun (congrFun (congrArg Subtype.val ev) i) j).mpr rfl
    unfold P
    rw [lv,lv,ht]
    exact id
  have hv : a = solid _ := by
    apply labExt
    intro x
    have hpt : F.hom ≫ paint P st = color True _ := by
      apply allVal
      intro y
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,pv]
      exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app ha _) y) 0
    exact (pv P st x).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (h _ hpt) _) x)
  obtain ⟨b,hb,hb'⟩ := liftFace p.right hp e 0 (E.hom.app _ pt0) (by
    rw [he]; exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Under.w p) _) pt0)
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app comm _) b
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hb'] at hc
  apply hn
  rw [← hc]
  change u.app _ b 0 = u.app _ b 1
  rw [← lv u b 0, ← lv u b 1,hb]
  have h0 : u.app _ (E.hom.app _ pt0) 0 = True :=
    congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hu _) pt0) 0
  rw [h0]
  let z := SSet.yonedaEquiv.symm (v b 1)
  let w := terminal.from V ≫ (⊥_ Pt).hom
  have hq : z ≫ p.right = w ≫ (initial.to B).right := by
    unfold w z
    rw [Category.assoc, CategoryTheory.Under.w]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,← vn,hb',he]
  have pb := (IsPullback.of_hasPullback p (initial.to B)).map (CategoryTheory.Under.forget _)
  let t : V ⟶ F.right := pb.lift z w hq
  have ht : t ≫ (pullback.fst p (initial.to B)).right = z := pb.lift_fst _ _ _
  have hx : z ≫ u = t ≫ solid _ := by rw [← ht,Category.assoc,← hv]
  have hy := congrArg SSet.yonedaEquiv hx
  rw [SSet.yonedaEquiv_comp,show SSet.yonedaEquiv z = v b 1 from Equiv.apply_symm_apply _ _] at hy
  exact congrFun hy.symm 0
lemma obstruction {A S : Pt} (s : A ⟶ S) (hs : Suspends (CategoryTheory.Arrow.mk g) (CategoryTheory.Arrow.mk s))
    (d : A ⟶ T) [IsIso d] (r : S.right ⟶ Base) (hr : S.hom ≫ r = solid _ ≫ cover)
    (e : S.right _⦋1⦌) (he : ∀ i, v e i = S.hom.app _ pt0)
    (hn : ¬ (r.app _ e).val 0 1) : ¬ (type_of% @OMA.S_mo_275138.main) := by
  obtain ⟨B,j,t,_,hj,ht⟩ := factorPt (terminal.from S)
  obtain ⟨E,i,p,fac,hi,hp⟩ := factorPt (s ≫ j)
  have ht' : J.rlp (terminal.from B).right := by
    rw [show terminal.from B = t from Subsingleton.elim _ _]
    exact ht
  apply reduction (CategoryTheory.Arrow.mk s) (pullback p (initial.to B)) hs
    ⟨E,B,i,j,p,wa i hi,wa j hj,fac,ht',hp,rfl⟩
  haveI := hj _ baseKan
  have sq : CommSq r j.right (terminal.from Base) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  let q := sq.lift
  have hq : j.right ≫ q = r := sq.fac_left
  have hq0 : B.hom ≫ q = solid _ ≫ cover := by
    rw [← CategoryTheory.Under.w j,Category.assoc,hq,hr]
  haveI := hi _ coverKan
  have sq' : CommSq (solid A.right) i.right cover (p.right ≫ q) := by
    constructor
    have eq : i ≫ p = d ≫ initT.to B := by
      rw [← cancel_epi (inv d)]
      exact initT.hom_ext _ _
    have ef : i.right ≫ p.right = d.right ≫ B.hom := congrArg (fun f => f.right) eq
    rw [← Category.assoc,ef,Category.assoc,hq0]
    rfl
  have hu : E.hom ≫ sq'.lift = solid _ := by
    rw [← CategoryTheory.Under.w i,Category.assoc,sq'.fac_left]
    rfl
  apply detects p hp q hq0 sq'.lift hu sq'.fac_right (j.right.app _ e)
  · intro l
    rw [vn,he]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Under.w j) _) pt0
  · rw [← hq] at hn
    exact hn
def diagD : D ⟶ Lab where
  app _ := ↾fun p _ => p
  naturality _ _ _ := rfl
def ConeP : Pt := CategoryTheory.Under.mk (solid (⊤_ SSet))
def intoCone : W ⟶ ConeP := CategoryTheory.Under.homMk diagD rfl
def BaseP : Pt := CategoryTheory.Under.mk (solid (⊤_ SSet) ≫ cover)
def proj : ConeP ⟶ BaseP := CategoryTheory.Under.homMk cover rfl
lemma monoCone : Mono intoCone.right := by
  change Mono diagD
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  exact congrFun h 0
lemma weakCone : Weak (terminal.from ConeP) := by
  refine ⟨ConeP,𝟙 _,terminal.from _,Category.id_comp _,?_,?_⟩
  · change J.rlp.llp (𝟙 ConeP.right)
    exact MorphismProperty.of_isIso _ _
  haveI : IsIso (terminal.from T).right := (CategoryTheory.Under.forget _).map_isIso _
  rw [show terminal.from ConeP = termT.from ConeP ≫ terminal.from T from Subsingleton.elim _ _]
  apply MorphismProperty.comp_mem _ _ _ _ (MorphismProperty.of_isIso I.rlp (terminal.from T).right)
  exact labTriv
abbrev S := pushout intoCone (terminal.from W)
abbrev incS := pushout.inl intoCone (terminal.from W)
def classMap : S ⟶ BaseP := by
  refine pushout.desc proj (termT.from _ ≫ initT.to BaseP) ?_
  apply CategoryTheory.Under.UnderMorphism.ext
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  funext x y
  change (z = z) = (True = True)
  simp
lemma collapse (P : Prop) : incS.right.app (op ⦋0⦌) (fun _ => P) = S.hom.app _ pt0 := by
  have eq : intoCone ≫ incS = termT.from W ≫ initT.to S := by
    unfold incS
    rw [pushout.condition]
    refine (congrArg (fun t : W ⟶ ⊤_ Pt => t ≫ pushout.inr intoCone (terminal.from W))
      (show terminal.from W = termT.from W ≫ terminal.from T from Subsingleton.elim _ _)).trans ?_
    rw [Category.assoc]
    congr 1
    exact initT.hom_ext _ _
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f => f.right) eq) (op ⦋0⦌)) P
  have hh : (termT.from W).right.app (op ⦋0⦌) P = pt0 := by
    apply SSet.yonedaEquiv.symm.injective
    exact terminalIsTerminal.hom_ext _ _
  exact e.trans (congrArg (fun x => S.hom.app _ x) hh)
lemma result : ¬ (type_of% @OMA.S_mo_275138.main) := by
  let s := pushout.map (𝟙 T) (terminal.from T) intoCone (terminal.from W)
    (g ≫ intoCone) (𝟙 _) g (Category.id_comp _) (Subsingleton.elim _ _)
  have hs : Suspends (CategoryTheory.Arrow.mk g) (CategoryTheory.Arrow.mk s) := by
    refine ⟨T,ConeP,𝟙 T,intoCone,g ≫ intoCone,Category.id_comp _,?_,monoCone,wiso _,weakCone,rfl⟩
    change Mono (𝟙 T.right)
    infer_instance
  let z : Lab _⦋1⦌ := fun i => i = 0
  apply obstruction s hs (inv (pushout.inl (𝟙 T) (terminal.from T))) classMap.right
    (CategoryTheory.Under.w classMap) (incS.right.app _ z)
  · intro i
    exact (vn incS.right z i).trans (collapse (i = 0))
  · have eq : incS ≫ classMap = proj := pushout.inl_desc _ _ _
    have ef : incS.right ≫ classMap.right = cover := congrArg (fun f => f.right) eq
    change ¬ ((incS.right ≫ classMap.right).app (op ⦋1⦌) z).val 0 1
    rw [ef]
    change ¬ ((0 : Fin 2) = 0) = ((1 : Fin 2) = 0)
    simp
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275138.main) := by
  exact OMA_Helpers.result
