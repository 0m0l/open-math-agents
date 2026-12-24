import OMAStatements.S_mo_386759
open CategoryTheory OMA.S_mo_386759
namespace OMA_Helpers

open ConnectedComponents in
theorem cc (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Nonempty (ConnectedComponents (X × Y) ≃ ConnectedComponents X × ConnectedComponents Y) := by
  have h (a b : X × Y) : mk a = mk b ↔ (mk a.1, mk a.2) = (mk b.1, mk b.2) := by
    rcases a with ⟨x,y⟩
    rcases b with ⟨u,v⟩
    simp only [Prod.mk.injEq, coe_eq_coe', connectedComponent_prod, Set.mem_prod]
  let f : ConnectedComponents (X × Y) → ConnectedComponents X × ConnectedComponents Y :=
    _root_.Quotient.lift (fun a : X × Y => (mk a.1, mk a.2))
      (fun a b e => (h a b).mp (_root_.Quotient.sound e))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro a b
    obtain ⟨a,rfl⟩ := surjective_coe a
    obtain ⟨b,rfl⟩ := surjective_coe b
    exact (h a b).mpr
  · rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := surjective_coe a
    obtain ⟨b,rfl⟩ := surjective_coe b
    exact ⟨mk (a,b), rfl⟩

theorem glue {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f g : C(X ⊕ Y, Z))
    (l : ContinuousMap.Homotopic (f.comp ⟨Sum.inl, continuous_inl⟩)
      (g.comp ⟨Sum.inl, continuous_inl⟩))
    (r : ContinuousMap.Homotopic (f.comp ⟨Sum.inr, continuous_inr⟩)
      (g.comp ⟨Sum.inr, continuous_inr⟩)) : ContinuousMap.Homotopic f g := by
  obtain ⟨L⟩ := l
  obtain ⟨R⟩ := r
  exact ⟨{
    toFun := Sum.elim L R ∘ Homeomorph.prodSumDistrib
    continuous_toFun := (continuous_sumElim.mpr ⟨L.continuous, R.continuous⟩).comp
      Homeomorph.prodSumDistrib.continuous
    map_zero_left := by rintro (x|y); exact L.map_zero_left x; exact R.map_zero_left y
    map_one_left := by rintro (x|y); exact L.map_one_left x; exact R.map_one_left y }⟩

abbrev p := Quotient.functor natIsoRel
abbrev q := Quotient.functor htpyRel

abbrev M := Multiplicative ℤ
abbrev S := Grpd.of (SingleObj M)
abbrev T := Grpd.of (SingleObj PUnit.{1})
abbrev D := Grpd.of (SingleObj (Equiv.Perm ℤ))
abbrev base : T ⟶ S :=
  (MonoidHom.mk' (fun _ => (1 : M)) (fun _ _ => rfl)).toFunctor
abbrev circle := Under.mk (p.map base)
def rev : S ⟶ S := (invMonoidHom : M →* M).toFunctor
def tr : M →* Equiv.Perm ℤ :=
  MonoidHom.mk' (fun x : M => Equiv.addLeft x.toAdd) (by
    intro x y
    ext z
    exact add_assoc x.toAdd y.toAdd z)
def act : S ⟶ D := tr.toFunctor

theorem flipAct : p.map rev ≫ p.map act = p.map act := by
  apply CategoryTheory.Quotient.sound natIsoRel (f₁ := rev ≫ act) (f₂ := act)
  change Nonempty ((rev ⋙ act) ≅ act)
  let n : (SingleObj.star (Equiv.Perm ℤ)) ≅ SingleObj.star (Equiv.Perm ℤ) :=
    ⟨Equiv.neg ℤ, Equiv.neg ℤ, Equiv.ext (fun z : ℤ => neg_neg z), Equiv.ext (fun z : ℤ => neg_neg z)⟩
  refine ⟨NatIso.ofComponents (fun _ => n) ?_⟩
  intro x y f
  change (Equiv.neg ℤ) * tr ((f : M)⁻¹) = tr (f : M) * (Equiv.neg ℤ)
  ext z
  let m : ℤ := Multiplicative.toAdd (f : M)
  change -(-m + z) = m + -z
  omega

def valD {x y : D} (f : x ⟶ y) : Equiv.Perm ℤ := f
def val {x y : S} (f : x ⟶ y) : M := f

variable [Congruence natIsoRel]

theorem same {X : Grpd.{0,0}} {F G : X ⟶ S} (e : p.map F = p.map G)
    {x : X} (a : x ⟶ x) : (F.map a : M) = G.map a := by
  obtain ⟨i⟩ := (Quotient.functor_map_eq_iff natIsoRel F G).mp e
  have h := i.hom.naturality a
  change val (i.hom.app x) * val (F.map a) = val (G.map a) * val (i.hom.app x) at h
  rw [mul_comm] at h
  have e' := mul_right_cancel h
  exact e'

theorem detect {X : Grpd.{0,0}} {F G : X ⟶ S}
    (e : p.map F ≫ p.map act = p.map G ≫ p.map act)
    {x y : X} (a b : x ⟶ y) (h : F.map a = F.map b) : G.map a = G.map b := by
  obtain ⟨i⟩ := (Quotient.functor_map_eq_iff natIsoRel (F ≫ act) (G ≫ act)).mp e
  have k : (G ≫ act).map a = (G ≫ act).map b := by
    rw [← cancel_epi (i.hom.app x), ← i.hom.naturality, ← i.hom.naturality]
    exact congrArg (fun m => valD (i.hom.app y) * tr m) (congrArg val h)
  have w := DFunLike.congr_fun (show tr (G.map a) = tr (G.map b) from k) 0
  change (val (G.map a)).toAdd + 0 = (val (G.map b)).toAdd + 0 at w
  have e' := add_right_cancel w
  exact e'

theorem noCoprod : ¬ ∃ (W : Under (p.obj T)) (i j : circle ⟶ W),
    ∀ (Z : Under (p.obj T)) (f g : circle ⟶ Z),
      ∃! u : W ⟶ Z, i ≫ u = f ∧ j ≫ u = g := by
  rintro ⟨W,i,j,h⟩
  let r : circle ⟶ circle := Under.homMk (p.map rev) (by rfl)
  let d : circle ⟶ Under.mk (p.map base ≫ p.map act) := Under.homMk (p.map act) rfl
  obtain ⟨f,⟨fi,fj⟩,_⟩ := h circle (𝟙 _) (𝟙 _)
  obtain ⟨g,⟨gi,gj⟩,_⟩ := h circle (𝟙 _) r
  have eq : f ≫ d = g ≫ d := by
    have rd : r ≫ d = d := by ext; exact flipAct
    apply (h _ d d).unique
    · simp [← Category.assoc, fi, fj]
    · simp [← Category.assoc, gi, gj, rd]
  let X := W.right.as
  obtain ⟨I,hi⟩ := p.map_surjective (X := S) (Y := X) i.right
  obtain ⟨J,hj⟩ := p.map_surjective (X := S) (Y := X) j.right
  obtain ⟨F,hf⟩ := p.map_surjective (X := X) (Y := S) f.right
  obtain ⟨G,hg⟩ := p.map_surjective (X := X) (Y := S) g.right
  have path : p.map base ≫ p.map I = p.map base ≫ p.map J := by
    rw [hi,hj]
    exact (Under.w i).trans (Under.w j).symm
  obtain ⟨u⟩ := (Quotient.functor_map_eq_iff natIsoRel (base ≫ I) (base ≫ J)).mp path
  let s := SingleObj.star M
  let t : I.obj s ⟶ J.obj s := u.hom.app (SingleObj.star PUnit.{1})
  let a : s ⟶ s := Multiplicative.ofAdd (1 : ℤ)
  have e1 : p.map (I ≫ F) = p.map (𝟙 S) := by
    rw [p.map_comp, hi, hf, p.map_id]
    exact congrArg (fun z => z.right) fi
  have e2 : p.map (J ≫ F) = p.map (𝟙 S) := by
    rw [p.map_comp, hj, hf, p.map_id]
    exact congrArg (fun z => z.right) fj
  have e3 : p.map (I ≫ G) = p.map (𝟙 S) := by
    rw [p.map_comp, hi, hg, p.map_id]
    exact congrArg (fun z => z.right) gi
  have e4 : p.map (J ≫ G) = p.map rev := by
    rw [p.map_comp, hj, hg]
    exact congrArg (fun z => z.right) gj
  have e : p.map F ≫ p.map act = p.map G ≫ p.map act := by
    rw [hf,hg]
    exact congrArg (fun z => z.right) eq
  have w : F.map (I.map a ≫ t) = F.map (t ≫ J.map a) := by
    rw [F.map_comp,F.map_comp]
    change val (F.map t) * val ((I ≫ F).map a) = val ((J ≫ F).map a) * val (F.map t)
    rw [show val ((I ≫ F).map a) = a from same e1 a,
      show val ((J ≫ F).map a) = a from same e2 a, mul_comm]
  have z := detect e _ _ w
  rw [G.map_comp,G.map_comp] at z
  change val (G.map t) * val ((I ≫ G).map a) = val ((J ≫ G).map a) * val (G.map t) at z
  rw [show val ((I ≫ G).map a) = a from same e3 a,
    show val ((J ≫ G).map a) = rev.map a from same e4 a, mul_comm] at z
  have bad := mul_right_cancel z
  exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ≠ Multiplicative.ofAdd (-1)) bad

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_386759.main := by
  refine ⟨cc, ⟨⟨⟨ConnectedComponents.mk PUnit.unit⟩, ?_⟩⟩, ?_, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  · intro inst
    constructor
    · rintro ⟨Z⟩
      let f : TopCat.of PEmpty ⟶ Z := TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩
      refine ⟨⟨⟨q.map f⟩, ?_⟩⟩
      rintro ⟨g⟩
      change q.map g = q.map f
      congr 1
      ext x
      exact x.elim
    · rintro X Y ⟨Z⟩ ⟨f⟩ ⟨g⟩
      let u : TopCat.of (X ⊕ Y) ⟶ Z := TopCat.ofHom
        ⟨Sum.elim f.hom g.hom, continuous_sumElim.mpr ⟨f.hom.continuous,g.hom.continuous⟩⟩
      refine ⟨q.map u, ⟨rfl,rfl⟩, ?_⟩
      rintro ⟨v⟩ ⟨h,k⟩
      apply CategoryTheory.Quotient.sound htpyRel (f₁ := v) (f₂ := u)
      exact glue v.hom u.hom
        ((Quotient.functor_map_eq_iff htpyRel (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩ ≫ v) f).mp h)
        ((Quotient.functor_map_eq_iff htpyRel (TopCat.ofHom ⟨Sum.inr, continuous_inr⟩ ≫ v) g).mp k)
  · intro inst
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨Z⟩
      let f : Discrete PEmpty.{1} ⥤ Z := Discrete.functor PEmpty.elim
      refine ⟨⟨⟨p.map (X := Grpd.of (Discrete PEmpty.{1})) (Y := Z) f⟩, ?_⟩⟩
      rintro ⟨g⟩
      apply CategoryTheory.Quotient.sound natIsoRel (f₁ := g) (f₂ := f)
      exact ⟨NatIso.ofComponents (fun x => x.as.elim) (by intro x; exact x.as.elim)⟩
    · rintro X Y ⟨Z⟩ ⟨f⟩ ⟨g⟩
      let _ := sumGroupoid X Y
      let u : Grpd.of (X ⊕ Y) ⟶ Z := Functor.sum' (A := X) (B := Y) (C := Z) f g
      refine ⟨p.map u, ⟨rfl,rfl⟩, ?_⟩
      rintro ⟨v⟩ ⟨h,k⟩
      let l : X ⟶ Grpd.of (X ⊕ Y) := Sum.inl_ X Y
      let r : Y ⟶ Grpd.of (X ⊕ Y) := Sum.inr_ X Y
      obtain ⟨L⟩ := (Quotient.functor_map_eq_iff natIsoRel (l ≫ v) (l ≫ u)).mp h
      obtain ⟨R⟩ := (Quotient.functor_map_eq_iff natIsoRel (r ≫ v) (r ≫ u)).mp k
      apply CategoryTheory.Quotient.sound natIsoRel (f₁ := v) (f₂ := u)
      exact ⟨Functor.sumIsoExt (A := X) (B := Y) (C := Z) (F := v) (G := u) L R⟩
    · exact noCoprod
