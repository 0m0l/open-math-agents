import OMAStatements.S_mo_389628

namespace OMA.H389628
open CategoryTheory OMA.S_mo_389628
universe u v w

lemma hi {A B : Cat.{v,u}} (φ : A ⟶ B) [IsIso φ] : φ.toFunctor ⋙ (inv φ).toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id φ)
lemma ih {A B : Cat.{v,u}} (φ : A ⟶ B) [IsIso φ] : (inv φ).toFunctor ⋙ φ.toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id φ)
lemma cancel {A B : Cat.{v,u}} (φ : A ⟶ B) (hφ : IsIso φ) {P : Cat.{v,u}} (f g : P ⥤ A)
    (h : f ⋙ φ.toFunctor = g ⋙ φ.toFunctor) : f = g := by
  have := congrArg (· ⋙ (inv φ).toFunctor) h
  simpa only [Functor.assoc, hi, Functor.comp_id] using this
lemma key {A B : Cat.{v,u}} (φ : A ⟶ B) (hφ : IsIso φ) {P E : Cat.{v,u}} (ψ : E ⥤ B) (f : P ⥤ E) :
    (f ⋙ ψ ⋙ (inv φ).toFunctor) ⋙ φ.toFunctor = f ⋙ ψ := by
  simp only [Functor.assoc, ih, Functor.comp_id]
lemma cpre {X : Type w} (M : Two.{u,v,w} X) {x y z : X} (s : M.H x y)
    (hs : IsIso (pre M (z := z) s).toCatHom) {P : Cat.{v,u}} (f g : P ⥤ M.H y z)
    (h : m M (K s) f = m M (K s) g) : f = g := cancel _ hs f g h
lemma cpost {X : Type w} (M : Two.{u,v,w} X) {x y z : X} (s : M.H y z)
    (hs : IsIso (post M (x := x) s).toCatHom) {P : Cat.{v,u}} (f g : P ⥤ M.H x y)
    (h : m M f (K s) = m M g (K s)) : f = g := cancel _ hs f g h
noncomputable def eIso {A B C : Cat.{v,u}} (φ : A ⟶ B) (hφ : IsIso φ) (ψ : C ⟶ B)
    (hψ : IsIso ψ) : A ≅ C :=
  @asIso _ _ _ _ φ hφ ≪≫ (@asIso _ _ _ _ ψ hψ).symm

end OMA.H389628

open CategoryTheory OMA.S_mo_389628 OMA.H389628 in
theorem OMA.solution : type_of% @OMA.S_mo_389628.main := by
  intro X M q hL hE C D L R a b hpre hpost
  let Fm : ∀ c c' : C, M.H c.val c'.val ⥤ M.H (L c).val (L c').val := fun c c' =>
    post M (a c') ⋙ (inv (pre M (z := (L c').val) (a c)).toCatHom).toFunctor
  have hF : ∀ (P : Cat) (c c' : C) (f : P ⥤ M.H c.val c'.val),
      m M (K (a c)) (f ⋙ Fm c c') = m M f (K (a c')) := fun P c c' f =>
    key (pre M (z := (L c').val) (a c)).toCatHom (hpre c (L c')) _ f
  let Gm : ∀ d d' : D, M.H d.val d'.val ⥤ M.H (R d).val (R d').val := fun d d' =>
    pre M (b d) ⋙ (inv (post M (x := (R d).val) (b d')).toCatHom).toFunctor
  have hG : ∀ (P : Cat) (d d' : D) (g : P ⥤ M.H d.val d'.val),
      m M (g ⋙ Gm d d') (K (b d')) = m M (K (b d)) g := fun P d d' g =>
    key (post M (x := (R d).val) (b d')).toCatHom (hpost (R d) d') _ g
  let e : ∀ (c : C) (d : D), M.H (L c).val d.val ≅ M.H c.val (R d).val := fun c d =>
    eIso (pre M (a c)).toCatHom (hpre c d) (post M (x := c.val) (b d)).toCatHom (hpost c d)
  have hE' : ∀ (P : Cat) (c : C) (d : D) (h : P ⥤ M.H (L c).val d.val),
      m M (h ⋙ (e c d).hom.toFunctor) (K (b d)) = m M (K (a c)) h := fun P c d h =>
    key (post M (x := c.val) (b d)).toCatHom (hpost c d) _ h
  let FA : Act M Subtype.val Subtype.val L :=
    { map := Fm
      ids := by
        intro P c
        apply cpre M (a c) (hpre c (L c))
        conv_lhs => rw [hF, hL.l]
        rw [hL.r]
      cmp := by
        intro P c1 c2 c3 f g
        apply cpre M (a c1) (hpre c1 (L c3))
        conv_lhs => rw [hF]
        conv_rhs => rw [← hL.assoc, hF, hL.assoc, hF]
        exact hL.assoc _ _ _ }
  let GA : Act M Subtype.val Subtype.val R :=
    { map := Gm
      ids := by
        intro P d
        apply cpost M (b d) (hpost (R d) d)
        conv_lhs => rw [hG, hL.r]
        rw [hL.l]
      cmp := by
        intro P d1 d2 d3 f g
        apply cpost M (b d3) (hpost (R d1) d3)
        conv_lhs => rw [hG]
        conv_rhs => rw [hL.assoc, hG, ← hL.assoc, hG]
        exact (hL.assoc _ _ _).symm }
  refine ⟨{ F := FA, G := GA, e := e, left := ?_, right := ?_ }⟩
  · intro P c1 c2 d f h
    apply cpost M (b d) (hpost c1 d)
    conv_lhs => rw [hE', ← hL.assoc, hF]
    conv_rhs => rw [hL.assoc, hE']
    exact hL.assoc _ _ _
  · intro P c d d' h g
    apply cpost M (b d') (hpost c d')
    conv_lhs => rw [hE']
    conv_rhs => rw [hL.assoc, hG, ← hL.assoc, hE']
    exact (hL.assoc _ _ _).symm
