import OMAStatements.S_mo_394072
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
universe u v
namespace OMA
abbrev RR := ULift.{u} ℝ
abbrev CC := ULift.{u} ℂ
noncomputable instance : Algebra RR.{u} CC.{u} := ULift.algebra' ℝ CC.{u}
noncomputable abbrev S := Spec.toLocallyRingedSpace.obj (op (CommRingCat.of CC.{u}))
noncomputable abbrev K := Spec.toLocallyRingedSpace.obj (op (CommRingCat.of RR.{u}))
noncomputable abbrev f : S.{u} ⟶ K.{u} := Spec.toLocallyRingedSpace.map (CommRingCat.ofHom (algebraMap RR CC)).op

def DT : TopCat.{u} := @TopCat.of (ULift.{u} Bool) ⊤
lemma top_or_bot (U : Opens DT.{u}) : U = ⊤ ∨ U = ⊥ := by
  rcases (TopologicalSpace.isOpen_top_iff U.1).mp U.2 with h | h
  · exact Or.inr (SetLike.coe_injective h)
  · exact Or.inl (SetLike.coe_injective h)
noncomputable def coord {T : TopCat.{u}} (b : T → Bool) : T ⟶ DT.{u} :=
  ConcreteCategory.ofHom (C := TopCat) (X := T) (Y := DT) ⟨fun t => ULift.up (b t), by
    change @Continuous T (ULift.{u} Bool) T.str ⊤ _
    exact continuous_top⟩
noncomputable def z : S.{u}.toTopCat ⟶ DT.{u} := coord fun _ => false
lemma germ_iso_top {T : TopCat.{u}} (F : T.Presheaf CommRingCat.{u}) (x : T)
    (h : ∀ (U : Opens T), x ∈ U → U = ⊤) : IsIso (F.Γgerm x) := by
  change IsIso (colimit.ι ((OpenNhds.inclusion x).op ⋙ F) (op (⟨⊤, trivial⟩ : OpenNhds x)))
  apply isIso_ι_of_isTerminal
  refine IsTerminal.ofUniqueHom (fun U => ?_) (fun _ _ => Subsingleton.elim _ _)
  have e : unop U = (⟨⊤, trivial⟩ : OpenNhds x) := Subtype.ext (h _ (unop U).2)
  exact eqToHom (congrArg op e)
noncomputable abbrev dSheaf : DT.{u}.Sheaf CommRingCat.{u} :=
  (TopCat.Sheaf.pushforward _ z).obj S.{u}.sheaf
noncomputable abbrev dPS : DT.{u}.Presheaf CommRingCat.{u} := dSheaf.obj
noncomputable def sGlobal : CommRingCat.of CC.{u} ≅ S.{u}.presheaf.obj (op ⊤) :=
  (asIso (ΓSpec.locallyRingedSpaceAdjunction.counit.app (op (CommRingCat.of CC.{u})))).unop
noncomputable def dStalk (b : DT.{u}) : CommRingCat.of CC.{u} ≅ dPS.{u}.stalk b := by
  have h := germ_iso_top dPS b (fun U h => (top_or_bot U).resolve_right (fun e => by rw [e] at h; exact h))
  exact sGlobal ≪≫ @asIso CommRingCat _ _ _ (dPS.Γgerm b) h
noncomputable abbrev D : LocallyRingedSpace.{u} where
  carrier := DT
  presheaf := dPS
  IsSheaf := dSheaf.property
  isLocalRing b := (dStalk b).commRingCatIsoToRingEquiv.isLocalRing
lemma local_of_iso {A B : CommRingCat.{u}} (e : CommRingCat.of CC.{u} ≅ A) [Nontrivial B] (g : A ⟶ B) : IsLocalHom g.hom := by
  constructor
  intro a ha
  obtain ⟨x, rfl⟩ := e.commRingCatIsoToRingEquiv.surjective a
  by_cases hx : x = 0
  · exfalso
    change IsUnit (g (e.hom x)) at ha
    simp [hx] at ha
  · change IsUnit (e.hom x)
    exact (isUnit_iff_ne_zero.mpr hx).map e.hom.hom
lemma opens_agree {T : TopCat.{u}} (a b : T ⟶ DT.{u}) : Opens.map a = Opens.map b := by
  refine CategoryTheory.Functor.ext (fun U => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  rcases top_or_bot U with rfl | rfl <;> rfl
noncomputable abbrev sEquiv (W : LocallyRingedSpace.{u}) :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv W (op (CommRingCat.of CC.{u}))
noncomputable def p : D.{u} ⟶ S.{u} := sEquiv D sGlobal.hom.op
lemma lift_opens {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) :
    (Opens.map z).op ⋙ (Opens.map g.base).op = (Opens.map (coord b)).op := by
  let k : W.toTopCat ⟶ S.toTopCat := g.base
  change (Opens.map z ⋙ Opens.map k).op = _
  apply congrArg CategoryTheory.Functor.op
  have h : Opens.map z ⋙ Opens.map k = Opens.map (k ≫ z) := by
    apply CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  exact h.trans (opens_agree _ _)
noncomputable def dLift {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) : W ⟶ D.{u} := by
  refine ⟨⟨coord b, Functor.whiskerLeft (Opens.map z).op g.c ≫
      Functor.whiskerRight (eqToHom (lift_opens g b)) W.presheaf⟩, ?_⟩
  intro x
  apply local_of_iso (dStalk (coord b x))
@[simp] lemma lift_base {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) (w : W) :
    (dLift g b).base w = ULift.up (b w) := rfl
lemma lift_c {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) (U : (Opens DT.{u})ᵒᵖ) :
    (dLift g b).c.app U = g.c.app ((Opens.map z).op.obj U) ≫ eqToHom (by
      exact congrArg (fun F : (Opens DT)ᵒᵖ ⥤ (Opens W.toTopCat)ᵒᵖ => W.presheaf.obj (F.obj U)) (lift_opens g b)) := by
  change g.c.app ((Opens.map z).op.obj U) ≫ W.presheaf.map ((eqToHom (lift_opens g b)).app U) = _
  rw [eqToHom_app, eqToHom_map]
  rfl
lemma ext_c {X Y : LocallyRingedSpace.{u}} {a b : X ⟶ Y} (h : a.base = b.base)
    (hc : ∀ U : (Opens Y.toTopCat)ᵒᵖ, a.c.app U ≫ eqToHom (by rw [h]) = b.c.app U) : a = b := by
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.ext _ _ h
  apply NatTrans.ext
  funext U
  simpa [eqToHom_map] using hc U
lemma equiv_apply_ring {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) :
    ((sEquiv W).symm g).unop = sGlobal.hom ≫ LocallyRingedSpace.Γ.map g.op := by
  rw [Adjunction.homEquiv_counit, unop_comp]
  rfl
lemma lift_gamma {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) :
    LocallyRingedSpace.Γ.map (dLift g b).op = LocallyRingedSpace.Γ.map g.op := by
  change (dLift g b).c.app (op ⊤) = g.c.app (op ⊤)
  rw [lift_c]
  change g.c.app (op ⊤) ≫ 𝟙 _ = _
  exact Category.comp_id _
lemma p_gamma : sGlobal.hom ≫ LocallyRingedSpace.Γ.map p.{u}.op = sGlobal.hom := by
  rw [← equiv_apply_ring]
  exact congrArg Quiver.Hom.unop ((sEquiv D).symm_apply_apply sGlobal.hom.op)
lemma equiv_apply_after_p {W : LocallyRingedSpace.{u}} (g : W ⟶ D.{u}) :
    ((sEquiv W).symm (g ≫ p)).unop = sGlobal.hom ≫ LocallyRingedSpace.Γ.map g.op := by
  rw [equiv_apply_ring, op_comp, CategoryTheory.Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ LocallyRingedSpace.Γ.map g.op) p_gamma)
@[simp] lemma lift_p {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (b : W → Bool) : dLift g b ≫ p = g := by
  apply (sEquiv W).symm.injective
  apply Quiver.Hom.unop_inj
  rw [equiv_apply_after_p, equiv_apply_ring, lift_gamma]
lemma double_ext {W : LocallyRingedSpace.{u}} {a b : W ⟶ D.{u}} (h : ∀ x : W, a.base x = b.base x)
    (hp : a ≫ p = b ≫ p) : a = b := by
  have hg : LocallyRingedSpace.Γ.map a.op = LocallyRingedSpace.Γ.map b.op := by
    have e := congrArg (fun k : W ⟶ S => ((sEquiv W).symm k).unop) hp
    rw [equiv_apply_after_p, equiv_apply_after_p] at e
    exact (cancel_epi sGlobal.hom).mp e
  apply ext_c (TopCat.ext h)
  intro U
  rcases top_or_bot U.unop with hU | hU
  · have e : U = op ⊤ := congrArg op hU
    subst U
    change LocallyRingedSpace.Γ.map a.op ≫ 𝟙 _ = LocallyRingedSpace.Γ.map b.op
    exact (Category.comp_id _).trans hg
  · have e : U = op ⊥ := congrArg op hU
    subst U
    exact W.sheaf.isTerminalOfEmpty.hom_ext _ _

noncomputable def evHom {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (x : W) :
    CC.{u} →+* IsLocalRing.ResidueField (W.presheaf.stalk x) :=
  (IsLocalRing.residue _).comp ((sGlobal.hom ≫ LocallyRingedSpace.Γ.map g.op ≫ W.presheaf.Γgerm x).hom)
lemma ev_comp {Z W : LocallyRingedSpace.{u}} (k : Z ⟶ W) (g : W ⟶ S.{u}) (x : Z) (i : CC.{u}) :
    evHom (k ≫ g) x i = IsLocalRing.ResidueField.map (k.stalkMap x).hom (evHom g (k.base x) i) := by
  simp only [evHom, RingHom.comp_apply, IsLocalRing.ResidueField.map_residue, op_comp,
    CategoryTheory.Functor.map_comp]
  congr 1
  symm
  exact LocallyRingedSpace.stalkMap_germ_apply k ⊤ x trivial _
noncomputable def ii : CC.{u} := ⟨Complex.I⟩
noncomputable def tag {W : LocallyRingedSpace.{u}} (g h : W ⟶ S.{u}) (x : W) : Bool := by
  classical
  exact if evHom g x ii = evHom h x ii then false else true
@[simp] lemma tag_self {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (x : W) : tag g g x = false := by
  simp [tag]
lemma tag_comp {Z W : LocallyRingedSpace.{u}} (k : Z ⟶ W) (g h : W ⟶ S.{u}) (x : Z) :
    tag (k ≫ g) (k ≫ h) x = tag g h (k.base x) := by
  classical
  simp only [tag, ev_comp, (IsLocalRing.ResidueField.map (k.stalkMap x).hom).injective.eq_iff]
lemma ev_sq {W : LocallyRingedSpace.{u}} (g : W ⟶ S.{u}) (x : W) : evHom g x ii ^ 2 = -1 := by
  rw [← map_pow]
  have hi : ii.{u} ^ 2 = -1 := ULift.ext _ _ Complex.I_sq
  rw [hi, map_neg, map_one]
lemma eq_or_neg_of_sq {F : Type u} [Field F] {a b : F} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have e : (a-b)*(a+b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
lemma tag_three {W : LocallyRingedSpace.{u}} (g h k : W ⟶ S.{u}) (x : W) :
    (tag g h x ^^ tag h k x) = tag g k x := by
  classical
  have e₁ := eq_or_neg_of_sq ((ev_sq g x).trans (ev_sq h x).symm)
  have e₂ := eq_or_neg_of_sq ((ev_sq k x).trans (ev_sq h x).symm)
  by_cases h₁ : evHom g x ii = evHom h x ii
  · simp [tag, h₁]
  by_cases h₂ : evHom k x ii = evHom h x ii
  · simp [tag, h₁, h₂]
  have h₃ := (e₁.resolve_left h₁).trans (e₂.resolve_left h₂).symm
  have h₄ : evHom h x ii ≠ evHom k x ii := fun e => h₂ e.symm
  simpa [tag, h₄, h₃] using h₂

noncomputable def σ : CC.{u} →ₐ[RR.{u}] CC.{u} := Complex.conjAe.toAlgHom.ulift
noncomputable def sc : S.{u} ⟶ S.{u} := Spec.toLocallyRingedSpace.map (CommRingCat.ofHom σ.toRingHom).op
lemma sc_f : sc.{u} ≫ f = f := by
  unfold sc
  rw [← CategoryTheory.Functor.map_comp, ← op_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact σ.commutes x
lemma sc_gamma : sGlobal.hom ≫ LocallyRingedSpace.Γ.map sc.{u}.op = CommRingCat.ofHom σ.toRingHom ≫ sGlobal.hom := by
  exact congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.counit.naturality (CommRingCat.ofHom σ.toRingHom).op)
lemma tag_sc (x : S.{u}) : tag (𝟙 S) sc x = true := by
  classical
  have e : evHom sc x ii = evHom (𝟙 S) x (σ ii) := by
    unfold evHom
    simp only [op_id, CategoryTheory.Functor.map_id, RingHom.comp_apply]
    erw [← Category.assoc, sc_gamma, Category.assoc]
    rfl
  have h : ii.{u} ≠ σ ii := by
    intro e
    have t : Complex.I.im = (-Complex.I).im := by
      have := congrArg (fun y : CC.{u} => y.down.im) e
      simpa [ii, σ] using this
    norm_num at t
  simp [tag, e, (evHom (𝟙 S) x).injective.eq_iff, h]

section Cat
variable {C : Type u} [Category.{v} C] {S₀ K₀ D₀ : C} (f₀ : S₀ ⟶ K₀) [HasPullbacksAlong f₀] (p₀ : D₀ ⟶ S₀)
noncomputable abbrev T := (Over.mapPullbackAdj f₀).toMonad
noncomputable abbrev A : Over S₀ := Over.mk p₀
noncomputable abbrev B : Over S₀ := (T f₀).obj (A p₀)
noncomputable abbrev P := pullback (p₀ ≫ f₀) f₀
noncomputable abbrev p₁ : P f₀ p₀ ⟶ D₀ := pullback.fst (p₀ ≫ f₀) f₀
noncomputable abbrev p₂ : P f₀ p₀ ⟶ S₀ := pullback.snd (p₀ ≫ f₀) f₀
noncomputable abbrev Q := pullback (p₂ f₀ p₀ ≫ f₀) f₀
noncomputable abbrev q₁ : Q f₀ p₀ ⟶ P f₀ p₀ := pullback.fst (p₂ f₀ p₀ ≫ f₀) f₀
noncomputable abbrev q₂ : Q f₀ p₀ ⟶ S₀ := pullback.snd (p₂ f₀ p₀ ≫ f₀) f₀
noncomputable abbrev act (a : P f₀ p₀ ⟶ D₀) (w : a ≫ p₀ = p₂ f₀ p₀) : B f₀ p₀ ⟶ A p₀ := Over.homMk a w
lemma wmul (a : P f₀ p₀ ⟶ D₀) (w : a ≫ p₀ = p₂ f₀ p₀) : (q₁ f₀ p₀ ≫ a) ≫ (p₀ ≫ f₀) = q₂ f₀ p₀ ≫ f₀ := by
  rw [Category.assoc (q₁ f₀ p₀), ← Category.assoc a p₀ f₀, w]
  exact pullback.condition (f := p₂ f₀ p₀ ≫ f₀) (g := f₀)
lemma wmul' : (q₁ f₀ p₀ ≫ p₁ f₀ p₀) ≫ (p₀ ≫ f₀) = q₂ f₀ p₀ ≫ f₀ := by
  rw [Category.assoc (q₁ f₀ p₀), pullback.condition (f := p₀ ≫ f₀) (g := f₀)]
  exact pullback.condition (f := p₂ f₀ p₀ ≫ f₀) (g := f₀)
lemma unit_left : ((T f₀).η.app (A p₀)).left = pullback.lift (𝟙 D₀) p₀ (by simp) := by
  exact congrArg CommaMorphism.left (Over.mapPullbackAdj_unit_app f₀ (A p₀))
lemma map_left (a : P f₀ p₀ ⟶ D₀) (w : a ≫ p₀ = p₂ f₀ p₀) :
    ((T f₀).map (act f₀ p₀ a w)).left = pullback.lift (q₁ f₀ p₀ ≫ a) (q₂ f₀ p₀) (wmul f₀ p₀ a w) := by
  exact Over.pullback_map_left f₀ _
lemma pbmap_fst {X Y : Over K₀} (g : X ⟶ Y) :
    ((Over.pullback f₀).map g).left ≫ pullback.fst Y.hom f₀ = pullback.fst X.hom f₀ ≫ g.left := by
  have h := Over.pullback_map_left f₀ X (k := g)
  exact (congrArg (fun t : pullback X.hom f₀ ⟶ pullback Y.hom f₀ => t ≫ pullback.fst Y.hom f₀) h).trans (pullback.lift_fst _ _ _)
lemma pbmap_snd {X Y : Over K₀} (g : X ⟶ Y) :
    ((Over.pullback f₀).map g).left ≫ pullback.snd Y.hom f₀ = pullback.snd X.hom f₀ := by
  exact Over.w ((Over.pullback f₀).map g)
lemma counit_left (Y : Over K₀) : ((Over.mapPullbackAdj f₀).counit.app Y).left = pullback.fst Y.hom f₀ := by
  exact congrArg CommaMorphism.left (Over.mapPullbackAdj_counit_app f₀ Y)
lemma mul_left : ((T f₀).μ.app (A p₀)).left = pullback.lift (q₁ f₀ p₀ ≫ p₁ f₀ p₀) (q₂ f₀ p₀) (wmul' f₀ p₀) := by
  let Y := (Over.map f₀).obj (A p₀)
  let g := (Over.mapPullbackAdj f₀).counit.app Y
  change ((Over.pullback f₀).map g).left = _
  apply pullback.hom_ext
  · exact (pbmap_fst f₀ g).trans ((congrArg (fun t : P f₀ p₀ ⟶ D₀ => q₁ f₀ p₀ ≫ t) (counit_left f₀ Y)).trans (pullback.lift_fst _ _ _).symm)
  · exact (pbmap_snd f₀ g).trans (pullback.lift_snd _ _ _).symm
noncomputable def alg (a : P f₀ p₀ ⟶ D₀) (w : a ≫ p₀ = p₂ f₀ p₀)
    (hu : pullback.lift (𝟙 D₀) p₀ (by simp) ≫ a = 𝟙 D₀)
    (hm : pullback.lift (q₁ f₀ p₀ ≫ a) (q₂ f₀ p₀) (wmul f₀ p₀ a w) ≫ a =
      pullback.lift (q₁ f₀ p₀ ≫ p₁ f₀ p₀) (q₂ f₀ p₀) (wmul' f₀ p₀) ≫ a) :
    (T f₀).Algebra where
  A := A p₀
  a := act f₀ p₀ a w
  unit := by
    apply Over.OverMorphism.ext
    change ((T f₀).η.app (A p₀)).left ≫ a = 𝟙 D₀
    erw [unit_left]
    exact hu
  assoc := by
    apply Over.OverMorphism.ext
    change ((T f₀).μ.app (A p₀)).left ≫ a = ((T f₀).map (act f₀ p₀ a w)).left ≫ a
    exact (congrArg (fun t : Q f₀ p₀ ⟶ P f₀ p₀ => t ≫ a) (mul_left f₀ p₀)).trans
      (hm.symm.trans (congrArg (fun t : Q f₀ p₀ ⟶ P f₀ p₀ => t ≫ a) (map_left f₀ p₀ a w)).symm)
lemma canonical_fst (Y : Over K₀) :
    ((Monad.comparison (Over.mapPullbackAdj f₀)).obj Y).a.left ≫ pullback.fst Y.hom f₀ =
      pullback.fst (pullback.snd Y.hom f₀ ≫ f₀) f₀ ≫ pullback.fst Y.hom f₀ := by
  exact (pbmap_fst f₀ ((Over.mapPullbackAdj f₀).counit.app Y)).trans
    (congrArg (fun t : pullback Y.hom f₀ ⟶ Y.left => pullback.fst (pullback.snd Y.hom f₀ ≫ f₀) f₀ ≫ t) (counit_left f₀ Y))
set_option maxHeartbeats 1000000 in
lemma algebra_equalizes (E : (T f₀).Algebra) (Y : Over K₀)
    (e : E ⟶ (Monad.comparison (Over.mapPullbackAdj f₀)).obj Y) :
    E.a.left ≫ e.f.left ≫ pullback.fst Y.hom f₀ =
      pullback.fst (E.A.hom ≫ f₀) f₀ ≫ e.f.left ≫ pullback.fst Y.hom f₀ := by
  let U := pullback (E.A.hom ≫ f₀) f₀
  let V := pullback (pullback.snd Y.hom f₀ ≫ f₀) f₀
  let W := pullback Y.hom f₀
  let m : U ⟶ V := ((T f₀).map e.f).left
  let n : V ⟶ W := ((Monad.comparison (Over.mapPullbackAdj f₀)).obj Y).a.left
  let k : E.A.left ⟶ W := e.f.left
  let a : U ⟶ E.A.left := E.a.left
  let pY : W ⟶ Y.left := pullback.fst Y.hom f₀
  let pV : V ⟶ W := pullback.fst (pullback.snd Y.hom f₀ ≫ f₀) f₀
  let pU : U ⟶ E.A.left := pullback.fst (E.A.hom ≫ f₀) f₀
  change a ≫ k ≫ pY = pU ≫ k ≫ pY
  have hn : m ≫ n = a ≫ k := congrArg CommaMorphism.left e.h
  have h₁ : n ≫ pY = pV ≫ pY := canonical_fst f₀ Y
  have h₂ : m ≫ pV = pU ≫ k := pbmap_fst f₀ ((Over.map f₀).map e.f)
  rw [← Category.assoc a, ← hn, Category.assoc, h₁, ← Category.assoc m, h₂, Category.assoc]
end Cat

lemma base_comp {X Y Z : LocallyRingedSpace.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : X) : (a ≫ b).base x = b.base (a.base x) := rfl
noncomputable abbrev label {X : LocallyRingedSpace.{u}} (r : X ⟶ D.{u}) (x : X) : Bool :=
  ULift.down (r.base x)
section
variable [HasPullbacksAlong f.{u}]
noncomputable def action : P f.{u} p ⟶ D.{u} :=
  dLift (p₂ f p) fun x => label (p₁ f p) x ^^ tag (p₁ f p ≫ p) (p₂ f p) x
@[simp] lemma action_over : action.{u} ≫ p = p₂ f p := lift_p _ _
lemma action_lift {W : LocallyRingedSpace.{u}} (r : W ⟶ D.{u}) (s : W ⟶ S.{u})
    (h : r ≫ (p ≫ f) = s ≫ f) :
    pullback.lift r s h ≫ action = dLift s (fun x => label r x ^^ tag (r ≫ p) s x) := by
  let k := pullback.lift r s h
  have h₁ : k ≫ p₁ f p = r := pullback.lift_fst _ _ _
  have h₂ : k ≫ p₂ f p = s := pullback.lift_snd _ _ _
  apply double_ext
  · intro x
    change (k ≫ action).base x = _
    rw [base_comp, action, lift_base, lift_base]
    have hb : label (p₁ f p) (k.base x) = label r x := congrArg (fun t : W ⟶ D => label t x) h₁
    rw [← tag_comp k, ← Category.assoc k, h₁, h₂, hb]
  · change (k ≫ action) ≫ p = _
    rw [Category.assoc, action_over, h₂, lift_p]
lemma act_unit : pullback.lift (𝟙 D.{u}) p (by simp) ≫ action = 𝟙 D := by
  rw [action_lift]
  apply double_ext
  · intro x
    simp only [Category.id_comp, tag_self, Bool.xor_false]
    rfl
  · rw [lift_p, Category.id_comp]
lemma act_assoc :
    pullback.lift (q₁ f p ≫ action.{u}) (q₂ f p) (wmul f p action action_over) ≫ action =
      pullback.lift (q₁ f p ≫ p₁ f p) (q₂ f p) (wmul' f p) ≫ action := by
  rw [action_lift, action_lift]
  apply congrArg (dLift (q₂ f p))
  funext x
  change (label action ((q₁ f p).base x) ^^ tag ((q₁ f p ≫ action) ≫ p) (q₂ f p) x) = _
  rw [Category.assoc, action_over]
  have e : label action ((q₁ f p).base x) = (label (q₁ f p ≫ p₁ f p) x ^^ tag ((q₁ f p ≫ p₁ f p) ≫ p) (q₁ f p ≫ p₂ f p) x) := by
    rw [Category.assoc, tag_comp]
    rfl
  rw [e, Bool.xor_assoc, tag_three]
noncomputable def datum : (T f.{u}).Algebra := alg f p action action_over act_unit act_assoc
end

noncomputable def j (b : Bool) : S.{u} ⟶ D.{u} := dLift (𝟙 S) fun _ => b
lemma j_distinct : j.{u} false ≠ j true := by
  intro h
  have e := congrArg (fun k : S.{u} ⟶ D.{u} => label k (IsLocalRing.closedPoint CC.{u})) h
  exact Bool.noConfusion e
set_option maxHeartbeats 2000000 in
lemma j_comp_eq {Y : LocallyRingedSpace.{u}} (k : D.{u} ⟶ Y)
    (h : (j false ≫ k).base = (j true ≫ k).base) : j false ≫ k = j true ≫ k := by
  apply ext_c h
  intro U
  let V : (Opens DT.{u})ᵒᵖ := op ((Opens.map k.base).obj U.unop)
  change (k.c.app U ≫ (dLift (𝟙 S) (fun _ => false)).c.app V) ≫ _ = k.c.app U ≫ (dLift (𝟙 S) (fun _ => true)).c.app V
  have e₀ := lift_c (𝟙 S) (fun _ => false) V
  have e₁ := lift_c (𝟙 S) (fun _ => true) V
  erw [e₀, e₁, Category.assoc, Category.assoc, eqToHom_trans]
  · rfl
  · exact congrArg (fun F : (Opens DT)ᵒᵖ ⥤ (Opens S.toTopCat)ᵒᵖ => S.presheaf.obj (F.obj V)) (lift_opens (𝟙 S) (fun _ => true))

set_option maxHeartbeats 3000000 in
lemma not_ess [HasPullbacksAlong f.{u}] : ¬ (Monad.comparison (Over.mapPullbackAdj f.{u})).EssSurj := by
  intro hc
  obtain ⟨Y, ⟨e⟩⟩ := hc.mem_essImage datum
  let m : D.{u} ⟶ pullback Y.hom f := e.inv.f.left
  let k : D.{u} ⟶ Y.left := m ≫ pullback.fst Y.hom f
  have hk : action ≫ k = p₁ f p ≫ k := algebra_equalizes f datum Y e.inv
  have hm : m ≫ pullback.snd Y.hom f = p := Over.w e.inv.f
  have h0 : j false ≫ p = 𝟙 S := lift_p _ _
  have h1 : j true ≫ p = 𝟙 S := lift_p _ _
  have hw : j false ≫ (p ≫ f) = sc ≫ f := by rw [← Category.assoc, h0, Category.id_comp, sc_f]
  let l := pullback.lift (j false) sc hw
  have hla : l ≫ action = sc ≫ j true := by
    change pullback.lift (j false) sc hw ≫ action = _
    rw [action_lift, h0]
    apply double_ext
    · intro x
      change (ULift.up (false ^^ tag (𝟙 S) sc x) : ULift.{u} Bool) = ULift.up true
      simp [tag_sc]
    · rw [lift_p, Category.assoc, h1, Category.comp_id]
  have hf : l ≫ p₁ f p = j false := pullback.lift_fst _ _ _
  have hh : j false ≫ k = sc ≫ j true ≫ k := by
    calc
      j false ≫ k = (l ≫ p₁ f p) ≫ k := congrArg (fun t : S ⟶ D => t ≫ k) hf.symm
      _ = l ≫ p₁ f p ≫ k := Category.assoc _ _ _
      _ = l ≫ action ≫ k := congrArg (fun t => l ≫ t) hk.symm
      _ = sc ≫ j true ≫ k := (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t : S ⟶ D => t ≫ k) hla).trans (Category.assoc _ _ _))
  have hb : (j false ≫ k).base = (j true ≫ k).base := by
    have hs : Subsingleton S.{u} := inferInstanceAs (Subsingleton (PrimeSpectrum CC.{u}))
    apply TopCat.ext
    intro x
    rw [hh]
    have hx : sc.base x = x := @Subsingleton.elim S hs (sc.base x) x
    have ht := congrArg (fun y : S => (j true ≫ k).base y) hx
    exact ht
  have he : j false ≫ m = j true ≫ m := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using j_comp_eq k hb
    · simp only [Category.assoc, hm, h0, h1]
  have hmi : Mono m := by
    let i := (T f).forget.mapIso e.symm
    let i' := (Over.forget S).mapIso i
    exact (show Mono i'.hom from inferInstance)
  exact j_distinct ((cancel_mono m).mp he)
lemma trial (h : OMA.S_mo_394072.FieldExtensionEffectiveDescent.{u}) : False := by
  obtain ⟨hp, he⟩ := h RR.{u} CC.{u}
  let : HasPullbacksAlong f.{u} := hp
  let : (Monad.comparison (Over.mapPullbackAdj f.{u})).IsEquivalence := he
  exact not_ess inferInstance
end OMA
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394072.main) := by
  exact OMA.trial
