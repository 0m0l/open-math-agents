import OMAStatements.S_mo_356829

namespace OMA.S_mo_356829

-- ============================================================================
-- Section 1: Strict Monoidal Category Helpers & Street Hopf Monoid Equivalence
-- ============================================================================

private lemma castHom_trans {C : StrictMonCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hx1 : X₁ = X₂) (hx2 : X₂ = X₃) (hy1 : Y₁ = Y₂) (hy2 : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    castHom hx2 hy2 (castHom hx1 hy1 f) = castHom (hx1.trans hx2) (hy1.trans hy2) f := by
  subst hx1; subst hx2; subst hy1; subst hy2; rfl

private lemma castHom_comp {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (hz : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (castHom hy hz g) (castHom hx hy f) = castHom hx hz (C.comp g f) := by
  subst hx; subst hy; subst hz; rfl

private lemma comp_castHom_id_right {C : StrictMonCat} {X Y Z : C.Obj}
    (h : Y = X) (f : C.Hom Y Z) :
    C.comp f (castHom h rfl (C.id Y)) = castHom h rfl f := by
  subst h; exact C.comp_id f

private lemma comp_castHom_id_left {C : StrictMonCat} {X Y Z : C.Obj}
    (h : Y = Z) (f : C.Hom X Y) :
    C.comp (castHom rfl h (C.id Y)) f = castHom rfl h f := by
  subst h; exact C.id_comp f

private lemma comp_castHom_id_left' {C : StrictMonCat} {X Y Z : C.Obj}
    (h : Y = Z) (f : C.Hom X Y) :
    C.comp (castHom h.symm rfl (C.id Z)) f = castHom rfl h f := by
  subst h; exact C.id_comp f

private lemma comp_castHom_id_right' {C : StrictMonCat} {X Y Z : C.Obj}
    (h : X = Y) (f : C.Hom Y Z) :
    C.comp f (castHom rfl h (C.id X)) = castHom h.symm rfl f := by
  subst h; exact C.comp_id f

private lemma castHom_id_symm {C : StrictMonCat} {X Y : C.Obj} (h : X = Y) :
    castHom h rfl (C.id X) = castHom rfl h.symm (C.id Y) := by
  subst h; rfl

private lemma castHom_id_cancel_left {C : StrictMonCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (castHom h rfl (C.id X)) (castHom rfl h (C.id X)) = C.id X := by
  subst h; exact C.id_comp (C.id X)

private lemma castHom_id_cancel_right {C : StrictMonCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (castHom rfl h (C.id X)) (castHom h rfl (C.id X)) = C.id Y := by
  subst h; exact C.id_comp (C.id X)

private lemma castHom_eq_of_eq {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f g : C.Hom X₁ Y₁} (h : f = g) :
    castHom hx hy f = castHom hx hy g := by
  subst h; rfl

private lemma castHom_inj {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) {f g : C.Hom X₁ Y₁}
    (h : castHom hx hy f = castHom hx hy g) : f = g := by
  subst hx; subst hy; exact h

private lemma tensorMor_castHom {C : StrictMonCat}
    {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : C.Obj}
    (hx1 : X₁ = X₁') (hy1 : Y₁ = Y₁') (hx2 : X₂ = X₂') (hy2 : Y₂ = Y₂')
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    C.tensorMor (castHom hx1 hy1 f₁) (castHom hx2 hy2 f₂) =
      castHom (congrArg₂ C.tensorObj hx1 hx2) (congrArg₂ C.tensorObj hy1 hy2) (C.tensorMor f₁ f₂) := by
  subst hx1; subst hy1; subst hx2; subst hy2; rfl

private lemma tensorMor_id_castHom_right {C : StrictMonCat}
    {X X₂ X₂' Y₂ Y₂' : C.Obj} (hx2 : X₂ = X₂') (hy2 : Y₂ = Y₂') (f₂ : C.Hom X₂ Y₂) :
    C.tensorMor (C.id X) (castHom hx2 hy2 f₂) =
      castHom (congrArg₂ C.tensorObj rfl hx2) (congrArg₂ C.tensorObj rfl hy2) (C.tensorMor (C.id X) f₂) :=
  tensorMor_castHom rfl rfl hx2 hy2 (C.id X) f₂

private lemma tensorMor_castHom_id_left {C : StrictMonCat}
    {X₁ X₁' Y₁ Y₁' X : C.Obj} (hx1 : X₁ = X₁') (hy1 : Y₁ = Y₁') (f₁ : C.Hom X₁ Y₁) :
    C.tensorMor (castHom hx1 hy1 f₁) (C.id X) =
      castHom (congrArg₂ C.tensorObj hx1 rfl) (congrArg₂ C.tensorObj hy1 rfl) (C.tensorMor f₁ (C.id X)) :=
  tensorMor_castHom hx1 hy1 rfl rfl f₁ (C.id X)

private lemma castHom_id_eq {C : StrictMonCat} {U V A B : C.Obj}
    (h1 : U = A) (h2 : U = B) (h3 : V = A) (h4 : V = B) :
    castHom h1 h2 (C.id U) = castHom h3 h4 (C.id V) := by
  subst h1; subst h2; subst h3; rfl

private lemma castHom_eq_rec {C : StrictMonCat} {X X' Y Y' : C.Obj}
    (hx : X = X') (hy : Y = Y') (f : C.Hom X Y) :
    castHom hx hy f = hx ▸ hy ▸ f := by
  subst hx; subst hy; rfl

private lemma tensorMor_unit_left_cast {C : StrictMonCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom (C.tensorObj_unit_left X) (C.tensorObj_unit_left Y) (C.tensorMor (C.id C.unitObj) f) = f := by
  rw [castHom_eq_rec]; exact C.tensorMor_unit_left f

private lemma tensorMor_unit_right_cast {C : StrictMonCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom (C.tensorObj_unit_right X) (C.tensorObj_unit_right Y) (C.tensorMor f (C.id C.unitObj)) = f := by
  rw [castHom_eq_rec]; exact C.tensorMor_unit_right f

private lemma tensorMor_assoc_cast {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom (C.tensorObj_assoc X₁ X₂ X₃) (C.tensorObj_assoc Y₁ Y₂ Y₃)
      (C.tensorMor (C.tensorMor f₁ f₂) f₃) = C.tensorMor f₁ (C.tensorMor f₂ f₃) := by
  rw [castHom_eq_rec]; exact C.tensorMor_assoc f₁ f₂ f₃

private lemma tensorMor_assoc_cast_symm {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom (C.tensorObj_assoc X₁ X₂ X₃).symm (C.tensorObj_assoc Y₁ Y₂ Y₃).symm
      (C.tensorMor f₁ (C.tensorMor f₂ f₃)) = C.tensorMor (C.tensorMor f₁ f₂) f₃ := by
  rw [← tensorMor_assoc_cast f₁ f₂ f₃, castHom_trans]; rfl

private lemma tensorMor_interchange_left {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ : C.Obj} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    C.comp (C.tensorMor f₁ (C.id Y₂)) (C.tensorMor (C.id X₁) f₂) = C.tensorMor f₁ f₂ := by
  rw [C.tensorMor_comp, C.comp_id, C.id_comp]

private lemma tensorMor_interchange_right {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ : C.Obj} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    C.comp (C.tensorMor (C.id Y₁) f₂) (C.tensorMor f₁ (C.id X₂)) = C.tensorMor f₁ f₂ := by
  rw [C.tensorMor_comp, C.id_comp, C.comp_id]

-- Shorthand for associator and unitors
private def α {C : StrictMonCat} (X Y Z : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj X Y) Z) (C.tensorObj X (C.tensorObj Y Z)) :=
  castHom rfl (C.tensorObj_assoc X Y Z) (C.id (C.tensorObj (C.tensorObj X Y) Z))

private def αi {C : StrictMonCat} (X Y Z : C.Obj) :
    C.Hom (C.tensorObj X (C.tensorObj Y Z)) (C.tensorObj (C.tensorObj X Y) Z) :=
  castHom (C.tensorObj_assoc X Y Z) rfl (C.id (C.tensorObj (C.tensorObj X Y) Z))

private lemma α_nat {C : StrictMonCat} {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    C.comp (α Y₁ Y₂ Y₃) (C.tensorMor (C.tensorMor f₁ f₂) f₃) =
      C.comp (C.tensorMor f₁ (C.tensorMor f₂ f₃)) (α X₁ X₂ X₃) := by
  unfold α
  rw [comp_castHom_id_left, ← tensorMor_assoc_cast f₁ f₂ f₃,
    comp_castHom_id_right', castHom_trans]

private lemma αi_nat {C : StrictMonCat} {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    C.comp (αi Y₁ Y₂ Y₃) (C.tensorMor f₁ (C.tensorMor f₂ f₃)) =
      C.comp (C.tensorMor (C.tensorMor f₁ f₂) f₃) (αi X₁ X₂ X₃) := by
  unfold αi
  rw [← tensorMor_assoc_cast f₁ f₂ f₃, castHom_id_symm, comp_castHom_id_left,
    comp_castHom_id_right, castHom_trans]

private lemma α_αi {C : StrictMonCat} (X Y Z : C.Obj) :
    C.comp (α X Y Z) (αi X Y Z) = C.id (C.tensorObj X (C.tensorObj Y Z)) :=
  castHom_id_cancel_right (C.tensorObj_assoc X Y Z)

private lemma αi_α {C : StrictMonCat} (X Y Z : C.Obj) :
    C.comp (αi X Y Z) (α X Y Z) = C.id (C.tensorObj (C.tensorObj X Y) Z) :=
  castHom_id_cancel_left (C.tensorObj_assoc X Y Z)

-- Convolution product in a bimonoid: f * g := m ∘ (f ⊗ g) ∘ Δ
private def conv {C : StrictMonCat} (H : Bimonoid C) (f g : C.Hom H.X H.X) : C.Hom H.X H.X :=
  C.comp H.mul (C.comp (C.tensorMor f g) H.comul)

private lemma conv_unit_left {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    conv H (C.comp H.unit H.counit) f = f := by
  unfold conv
  have h1 : C.tensorMor (C.comp H.unit H.counit) f =
      C.comp (C.tensorMor H.unit (C.id H.X)) (C.comp (C.tensorMor (C.id C.unitObj) f) (C.tensorMor H.counit (C.id H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.id_comp]
  rw [h1, C.assoc, ← C.assoc H.mul, H.mul_unit_left, C.assoc, H.comul_counit_left]
  rw [comp_castHom_id_left', comp_castHom_id_right', castHom_trans]
  · exact tensorMor_unit_left_cast f
  · exact C.tensorObj_unit_left H.X

private lemma conv_unit_right {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    conv H f (C.comp H.unit H.counit) = f := by
  unfold conv
  have h1 : C.tensorMor f (C.comp H.unit H.counit) =
      C.comp (C.tensorMor (C.id H.X) H.unit) (C.comp (C.tensorMor f (C.id C.unitObj)) (C.tensorMor (C.id H.X) H.counit)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.comp_id, C.id_comp, C.id_comp]
  rw [h1, C.assoc, ← C.assoc H.mul, H.mul_unit_right, C.assoc, H.comul_counit_right]
  rw [comp_castHom_id_left', comp_castHom_id_right', castHom_trans]
  · exact tensorMor_unit_right_cast f
  · exact C.tensorObj_unit_right H.X

private lemma conv_assoc {C : StrictMonCat} (H : Bimonoid C) (f g h : C.Hom H.X H.X) :
    conv H (conv H f g) h = conv H f (conv H g h) := by
  unfold conv
  have hL : C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) h =
      C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (C.tensorMor (C.tensorMor f g) h) (C.tensorMor H.comul (C.id H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id]
  have hR : C.tensorMor f (C.comp H.mul (C.comp (C.tensorMor g h) H.comul)) =
      C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (C.tensorMor f (C.tensorMor g h)) (C.tensorMor (C.id H.X) H.comul)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id]
  rw [hL, hR]
  simp only [C.assoc]
  rw [← C.assoc H.mul (C.tensorMor H.mul (C.id H.X)), H.mul_assoc]
  simp only [C.assoc]
  rw [H.comul_coassoc]
  have hmid : C.comp (α H.X H.X H.X) (C.comp (C.tensorMor (C.tensorMor f g) h) (αi H.X H.X H.X)) =
      C.tensorMor f (C.tensorMor g h) := by
    rw [← C.assoc, α_nat, C.assoc, α_αi, C.comp_id]
  unfold α αi at hmid
  rw [← C.assoc (C.tensorMor (C.tensorMor f g) h) (castHom (C.tensorObj_assoc H.X H.X H.X) rfl (C.id _)),
    ← C.assoc (castHom rfl (C.tensorObj_assoc H.X H.X H.X) (C.id _)), hmid]

-- Generalized left shear action: `shL f := (m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ ((f ⊗ id) ∘ Δ))`
private def shL {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor H.mul (C.id H.X))
    (C.comp (αi H.X H.X H.X)
      (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul)))

private lemma shL_id {C : StrictMonCat} (H : Bimonoid C) : shL H (C.id H.X) = shearLeft H := by
  unfold shL shearLeft αi
  rw [C.tensorMor_id, C.id_comp]

private lemma shL_unit {C : StrictMonCat} (H : Bimonoid C) :
    shL H (C.comp H.unit H.counit) = C.id (C.tensorObj H.X H.X) := by
  unfold shL
  have h1 : C.comp (C.tensorMor (C.comp H.unit H.counit) (C.id H.X)) H.comul =
      C.comp (C.tensorMor H.unit (C.id H.X)) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) := by
    have ht : C.tensorMor (C.comp H.unit H.counit) (C.id H.X) =
        C.comp (C.tensorMor H.unit (C.id H.X)) (C.tensorMor H.counit (C.id H.X)) := by
      rw [C.tensorMor_comp, C.id_comp]
    rw [ht, C.assoc, H.comul_counit_left]
  rw [h1]
  have h2 : C.tensorMor (C.id H.X)
      (C.comp (C.tensorMor H.unit (C.id H.X)) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))) =
      C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.unit (C.id H.X)))
        (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [h2, ← C.assoc (αi H.X H.X H.X), αi_nat, C.assoc, ← C.assoc (C.tensorMor H.mul (C.id H.X)), C.tensorMor_comp, C.comp_id, H.mul_unit_right]
  unfold αi
  rw [tensorMor_castHom_id_left, tensorMor_id_castHom_right, C.tensorMor_id]
  rw [comp_castHom_id_left', comp_castHom_id_left', castHom_trans, castHom_trans]
  · exact castHom_id_eq _ _ rfl rfl
  · exact (C.tensorObj_assoc _ _ _).symm
  · exact congrArg (C.tensorObj · H.X) (C.tensorObj_unit_right H.X)

private lemma shL_comp {C : StrictMonCat} (H : Bimonoid C) (f g : C.Hom H.X H.X) :
    C.comp (shL H g) (shL H f) = shL H (conv H f g) := by
  unfold shL conv
  -- Factor `tensorMor (id X) ((g ⊗ id) ∘ Δ) ∘ (m ⊗ id)` using interchange
  have h_inter : C.comp (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
      (C.tensorMor H.mul (C.id H.X)) =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X)))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  -- Move `(m ⊗ id)` left past `αi`
  have h_m_αi : C.comp (αi H.X H.X H.X) (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X))) =
      C.comp (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X))
        (αi (C.tensorObj H.X H.X) H.X H.X) := by
    rw [← C.tensorMor_id H.X H.X, αi_nat]
  -- Simplify `(m ⊗ id) ∘ ((m ⊗ id) ⊗ id)` using `mul_assoc`
  have h_massoc : C.comp (C.tensorMor H.mul (C.id H.X))
      (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X)) =
      C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X))
          (C.tensorMor (α H.X H.X H.X) (C.id H.X))) := by
    rw [C.tensorMor_comp, C.comp_id, H.mul_assoc, C.tensorMor_comp, C.tensorMor_comp,
      C.id_comp, C.id_comp]; rfl
  -- Now pull `αi (X⊗X) X X` through `id ⊗ ((g⊗id)∘Δ)` and `αi X X X`
  -- Both sides are equalities of 4-fold tensor diagrams, so we prove the middle 3-fold identity
  -- directly on `X ⊗ X`:
  have h3 : C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X))
      (C.comp (C.tensorMor (α H.X H.X H.X) (C.id H.X))
        (C.comp (αi (C.tensorObj H.X H.X) H.X H.X)
          (C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
            (C.comp (αi H.X H.X H.X)
              (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul)))))) =
      C.comp (αi H.X H.X H.X)
        (C.tensorMor (C.id H.X) (C.comp (C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) (C.id H.X)) H.comul)) := by
    -- Move `αi (X⊗X) X X` and `α X X X ⊗ id` together:
    -- First, `(id ⊗ id) ⊗ ((g⊗id)∘Δ)` past `αi X X X`:
    have h_step1 : C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
        (αi H.X H.X H.X) =
        C.comp (αi H.X H.X (C.tensorObj H.X H.X))
          (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul))) := by
      rw [← C.tensorMor_id H.X H.X, αi_nat]
    -- Second, `αi (X⊗X) X X ∘ αi X X (X⊗X)` equals `(αi X X X ⊗ id) ∘ αi X (X⊗X) X ∘ (id ⊗ αi X X X)` (Mac Lane pentagon, trivial in strict monoidal cat!)
    have h_pent : C.comp (C.tensorMor (α H.X H.X H.X) (C.id H.X))
        (C.comp (αi (C.tensorObj H.X H.X) H.X H.X) (αi H.X H.X (C.tensorObj H.X H.X))) =
        C.comp (αi H.X (C.tensorObj H.X H.X) H.X) (C.tensorMor (C.id H.X) (αi H.X H.X H.X)) := by
      unfold α αi
      rw [tensorMor_castHom_id_left, tensorMor_id_castHom_right, C.tensorMor_id, C.tensorMor_id]
      rw [comp_castHom_id_left', comp_castHom_id_left', comp_castHom_id_left,
        castHom_trans, castHom_trans, castHom_trans]
      · exact castHom_id_eq _ _ _ _
      · exact (C.tensorObj_assoc _ _ _).symm
      · exact (C.tensorObj_assoc _ _ _).symm
    rw [← C.assoc (C.tensorMor (C.id (C.tensorObj H.X H.X)) _), h_step1]
    rw [C.assoc (αi H.X H.X (C.tensorObj H.X H.X)), ← C.assoc (αi (C.tensorObj H.X H.X) H.X H.X) (αi H.X H.X (C.tensorObj H.X H.X)), ← C.assoc (C.tensorMor (α H.X H.X H.X) (C.id H.X)), h_pent]
    -- Now move `((id ⊗ m) ⊗ id)` past `αi X (X⊗X) X`
    have h_m2 : C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X))
        (αi H.X (C.tensorObj H.X H.X) H.X) =
        C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X))) := by
      rw [αi_nat]
    rw [C.assoc (αi H.X (C.tensorObj H.X H.X) H.X), ← C.assoc (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X)) (αi H.X (C.tensorObj H.X H.X) H.X), h_m2, C.assoc]
    congr 1
    have ht : ∀ {A B D : C.Obj} (u : C.Hom B D) (v : C.Hom A B),
        C.comp (C.tensorMor (C.id H.X) u) (C.tensorMor (C.id H.X) v) = C.tensorMor (C.id H.X) (C.comp u v) :=
      fun u v => by rw [C.tensorMor_comp, C.id_comp]
    rw [ht, ht, ht]
    congr 1
    -- Now we are purely on `X → X ⊗ X`!
    -- LHS: `(m ⊗ id) ∘ αi ∘ (id ⊗ ((g ⊗ id) ∘ Δ)) ∘ (f ⊗ id) ∘ Δ`
    -- RHS: `((m ∘ (f ⊗ g) ∘ Δ) ⊗ id) ∘ Δ`
    have h_fg : C.comp (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
        (C.tensorMor f (C.id H.X)) =
        C.comp (C.tensorMor f (C.tensorMor g (C.id H.X))) (C.tensorMor (C.id H.X) H.comul) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id]
    have h_rhs : C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) (C.id H.X) =
        C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (C.tensorMor (C.tensorMor f g) (C.id H.X)) (C.tensorMor H.comul (C.id H.X))) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [← C.assoc (C.tensorMor (C.id H.X) _), h_fg]
    rw [C.assoc (C.tensorMor f _), ← C.assoc (αi _ _ _), αi_nat, C.assoc]
    rw [h_rhs, C.assoc, C.assoc]; unfold αi; rw [← H.comul_coassoc]
  calc C.comp (C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul))))
        (C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul))))
      = C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (αi H.X H.X H.X)
            (C.comp (C.comp (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul)) (C.tensorMor H.mul (C.id H.X)))
              (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul))))) := by
        simp only [C.assoc]
    _ = C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (C.comp (αi H.X H.X H.X) (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X))))
            (C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
              (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul))))) := by
        rw [h_inter]; simp only [C.assoc]
    _ = C.comp (C.comp (C.tensorMor H.mul (C.id H.X)) (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X)))
          (C.comp (αi (C.tensorObj H.X H.X) H.X H.X)
            (C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
              (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul))))) := by
        rw [h_m_αi]; simp only [C.assoc]
    _ = C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X))
            (C.comp (C.tensorMor (α H.X H.X H.X) (C.id H.X))
              (C.comp (αi (C.tensorObj H.X H.X) H.X H.X)
                (C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
                  (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.comp (C.tensorMor f (C.id H.X)) H.comul))))))) := by
        rw [h_massoc]; simp only [C.assoc]
    _ = C.comp (C.tensorMor H.mul (C.id H.X))
          (C.comp (αi H.X H.X H.X)
            (C.tensorMor (C.id H.X) (C.comp (C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) (C.id H.X)) H.comul))) := by
        rw [h3]

-- Symmetrically, generalized right shear action: `shR f := (id ⊗ m) ∘ α ∘ (((id ⊗ f) ∘ Δ) ⊗ id)`
private def shR {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor (C.id H.X) H.mul)
    (C.comp (α H.X H.X H.X)
      (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X)))

private lemma shR_id {C : StrictMonCat} (H : Bimonoid C) : shR H (C.id H.X) = shearRight H := by
  unfold shR shearRight α
  rw [C.tensorMor_id, C.id_comp]

private lemma shR_unit {C : StrictMonCat} (H : Bimonoid C) :
    shR H (C.comp H.unit H.counit) = C.id (C.tensorObj H.X H.X) := by
  unfold shR
  have h1 : C.comp (C.tensorMor (C.id H.X) (C.comp H.unit H.counit)) H.comul =
      C.comp (C.tensorMor (C.id H.X) H.unit) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) := by
    have ht : C.tensorMor (C.id H.X) (C.comp H.unit H.counit) =
        C.comp (C.tensorMor (C.id H.X) H.unit) (C.tensorMor (C.id H.X) H.counit) := by
      rw [C.tensorMor_comp, C.id_comp]
    rw [ht, C.assoc, H.comul_counit_right]
  rw [h1]
  have h2 : C.tensorMor
      (C.comp (C.tensorMor (C.id H.X) H.unit) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))) (C.id H.X) =
      C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.unit) (C.id H.X))
        (C.tensorMor (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) (C.id H.X)) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [h2, ← C.assoc (α H.X H.X H.X), α_nat, C.assoc, ← C.assoc (C.tensorMor (C.id H.X) H.mul), C.tensorMor_comp, C.comp_id, H.mul_unit_left]
  unfold α
  rw [tensorMor_id_castHom_right, tensorMor_castHom_id_left, C.tensorMor_id]
  rw [castHom_id_symm, comp_castHom_id_left, comp_castHom_id_left, castHom_trans, castHom_trans]
  exact castHom_id_eq _ _ rfl rfl

private lemma shR_comp {C : StrictMonCat} (H : Bimonoid C) (f g : C.Hom H.X H.X) :
    C.comp (shR H g) (shR H f) = shR H (conv H g f) := by
  unfold shR conv
  have h_inter : C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X))
      (C.tensorMor (C.id H.X) H.mul) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul)
        (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  have h_m_α : C.comp (α H.X H.X H.X) (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul) =
      C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul))
        (α H.X H.X (C.tensorObj H.X H.X)) := by
    rw [← C.tensorMor_id H.X H.X, α_nat]
  have h_massoc : C.comp (C.tensorMor (C.id H.X) H.mul)
      (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul)) =
      C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X)))
          (C.tensorMor (C.id H.X) (αi H.X H.X H.X))) := by
    have hma : C.comp H.mul (C.tensorMor (C.id H.X) H.mul) =
        C.comp H.mul (C.comp (C.tensorMor H.mul (C.id H.X)) (αi H.X H.X H.X)) := by
      have hα := α_αi H.X H.X H.X; unfold α at hα
      rw [← C.assoc H.mul, H.mul_assoc, C.assoc, C.assoc, hα, C.comp_id]
    rw [C.tensorMor_comp, C.comp_id, hma, C.tensorMor_comp, C.tensorMor_comp,
      C.id_comp, C.id_comp]
  have h3 : C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X)))
      (C.comp (C.tensorMor (C.id H.X) (αi H.X H.X H.X))
        (C.comp (α H.X H.X (C.tensorObj H.X H.X))
          (C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X)))
            (C.comp (α H.X H.X H.X)
              (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X)))))) =
      C.comp (α H.X H.X H.X)
        (C.tensorMor (C.comp (C.tensorMor (C.id H.X) (C.comp H.mul (C.comp (C.tensorMor g f) H.comul))) H.comul) (C.id H.X)) := by
    have h_step1 : C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X)))
        (α H.X H.X H.X) =
        C.comp (α (C.tensorObj H.X H.X) H.X H.X)
          (C.tensorMor (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X)) (C.id H.X)) := by
      rw [← C.tensorMor_id H.X H.X, α_nat]
    have h_pent : C.comp (C.tensorMor (C.id H.X) (αi H.X H.X H.X))
        (C.comp (α H.X H.X (C.tensorObj H.X H.X)) (α (C.tensorObj H.X H.X) H.X H.X)) =
        C.comp (α H.X (C.tensorObj H.X H.X) H.X) (C.tensorMor (α H.X H.X H.X) (C.id H.X)) := by
      unfold α αi
      rw [tensorMor_id_castHom_right, tensorMor_castHom_id_left, C.tensorMor_id, C.tensorMor_id]
      rw [castHom_id_symm, comp_castHom_id_left, comp_castHom_id_left, comp_castHom_id_left,
        castHom_trans, castHom_trans, castHom_trans]
    rw [← C.assoc (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) _), h_step1]
    rw [C.assoc (α (C.tensorObj H.X H.X) H.X H.X), ← C.assoc (α H.X H.X (C.tensorObj H.X H.X)) (α (C.tensorObj H.X H.X) H.X H.X), ← C.assoc (C.tensorMor (C.id H.X) (αi H.X H.X H.X)), h_pent]
    have h_m2 : C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X)))
        (α H.X (C.tensorObj H.X H.X) H.X) =
        C.comp (α H.X H.X H.X) (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X)) := by
      rw [α_nat]
    rw [C.assoc (α H.X (C.tensorObj H.X H.X) H.X), ← C.assoc (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X))) (α H.X (C.tensorObj H.X H.X) H.X), h_m2, C.assoc]
    congr 1
    have ht : ∀ {A B D : C.Obj} (u : C.Hom B D) (v : C.Hom A B),
        C.comp (C.tensorMor u (C.id H.X)) (C.tensorMor v (C.id H.X)) = C.tensorMor (C.comp u v) (C.id H.X) :=
      fun u v => by rw [C.tensorMor_comp, C.id_comp]
    rw [ht, ht, ht]
    congr 1
    have h_gf : C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X))
        (C.tensorMor (C.id H.X) f) =
        C.comp (C.tensorMor (C.tensorMor (C.id H.X) g) f) (C.tensorMor H.comul (C.id H.X)) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id]
    have h_rhs : C.tensorMor (C.id H.X) (C.comp H.mul (C.comp (C.tensorMor g f) H.comul)) =
        C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor g f)) (C.tensorMor (C.id H.X) H.comul)) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [← C.assoc (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X)), h_gf]
    rw [C.assoc (C.tensorMor (C.tensorMor (C.id H.X) g) f), ← C.assoc (α H.X H.X H.X), α_nat, C.assoc]
    rw [h_rhs, C.assoc, C.assoc]
    have hco : C.comp (α H.X H.X H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul) =
        C.comp (C.tensorMor (C.id H.X) H.comul) H.comul := by
      have hα := α_αi H.X H.X H.X; unfold αi at hα
      rw [H.comul_coassoc, ← C.assoc, hα, C.id_comp]
    rw [hco]
  calc C.comp (C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X))))
        (C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X))))
      = C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (α H.X H.X H.X)
            (C.comp (C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X)) (C.tensorMor (C.id H.X) H.mul))
              (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X))))) := by
        simp only [C.assoc]
    _ = C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (C.comp (α H.X H.X H.X) (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul))
            (C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X)))
              (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X))))) := by
        rw [h_inter]; simp only [C.assoc]
    _ = C.comp (C.comp (C.tensorMor (C.id H.X) H.mul) (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul)))
          (C.comp (α H.X H.X (C.tensorObj H.X H.X))
            (C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X)))
              (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X))))) := by
        rw [h_m_α]; simp only [C.assoc]
    _ = C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X)))
            (C.comp (C.tensorMor (C.id H.X) (αi H.X H.X H.X))
              (C.comp (α H.X H.X (C.tensorObj H.X H.X))
                (C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X)))
                  (C.comp (α H.X H.X H.X) (C.tensorMor (C.comp (C.tensorMor (C.id H.X) f) H.comul) (C.id H.X))))))) := by
        rw [h_massoc]; simp only [C.assoc]
    _ = C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.comp (α H.X H.X H.X)
            (C.tensorMor (C.comp (C.tensorMor (C.id H.X) (C.comp H.mul (C.comp (C.tensorMor g f) H.comul))) H.comul) (C.id H.X))) := by
        rw [h3]

-- Right comodule property of `shearLeft H`
private lemma shearLeft_comod {C : StrictMonCat} (H : Bimonoid C) :
    C.comp (C.tensorMor (C.id H.X) H.comul) (shearLeft H) =
      C.comp (α H.X H.X H.X)
        (C.comp (C.tensorMor (shearLeft H) (C.id H.X))
          (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) := by
  unfold shearLeft
  have h1 : C.comp (C.tensorMor (C.id H.X) H.comul) (C.tensorMor H.mul (C.id H.X)) =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X)))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.comul) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  have h2 : C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.comul) (αi H.X H.X H.X) =
      C.comp (αi H.X H.X (C.tensorObj H.X H.X))
        (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.comul)) := by
    rw [← C.tensorMor_id H.X H.X, αi_nat]
  have h3 : C.comp (α H.X H.X H.X) (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X)) =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X))) (α (C.tensorObj H.X H.X) H.X H.X) := by
    rw [← C.tensorMor_id H.X H.X, α_nat]
  have h_pent : C.comp (α (C.tensorObj H.X H.X) H.X H.X)
      (C.comp (C.tensorMor (αi H.X H.X H.X) (C.id H.X)) (αi H.X (C.tensorObj H.X H.X) H.X)) =
      C.comp (αi H.X H.X (C.tensorObj H.X H.X)) (C.tensorMor (C.id H.X) (α H.X H.X H.X)) := by
    unfold α αi
    rw [tensorMor_castHom_id_left, tensorMor_id_castHom_right, C.tensorMor_id, C.tensorMor_id]
    rw [comp_castHom_id_left', comp_castHom_id_left', comp_castHom_id_left,
      castHom_trans, castHom_trans, castHom_trans]
    · exact castHom_id_eq _ _ _ _
    · exact (C.tensorObj_assoc _ _ _).symm
    · exact congrArg (C.tensorObj · H.X) (C.tensorObj_assoc _ _ _).symm
  have h4 : C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X)) (αi H.X H.X H.X) =
      C.comp (αi H.X (C.tensorObj H.X H.X) H.X) (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X))) := by
    rw [αi_nat]
  have hco : C.comp (α H.X H.X H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul) =
      C.comp (C.tensorMor (C.id H.X) H.comul) H.comul := by
    have hα := α_αi H.X H.X H.X; unfold αi at hα
    rw [H.comul_coassoc, ← C.assoc, hα, C.id_comp]
  have h2' := h2; unfold αi at h2'
  rw [← C.assoc, h1, C.assoc, ← C.assoc (C.tensorMor (C.id _) _), h2', C.assoc, C.tensorMor_comp, C.id_comp]
  have ht : ∀ {A B D : C.Obj} (f : C.Hom B D) (g : C.Hom A B),
      C.tensorMor (C.id H.X) (C.comp f g) = C.comp (C.tensorMor (C.id H.X) f) (C.tensorMor (C.id H.X) g) :=
    fun f g => by rw [C.tensorMor_comp, C.id_comp]
  rw [← hco, ht]
  -- Match with RHS
  have hrhs : C.comp (α H.X H.X H.X)
      (C.comp (C.tensorMor (C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) (C.id H.X))
        (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X)))
        (C.comp (αi H.X H.X (C.tensorObj H.X H.X))
          (C.comp (C.tensorMor (C.id H.X) (α H.X H.X H.X))
            (C.tensorMor (C.id H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul)))) := by
    have hsplit : C.tensorMor (C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) (C.id H.X) =
        C.comp (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X))
          (C.comp (C.tensorMor (αi H.X H.X H.X) (C.id H.X))
            (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X))) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [hsplit, C.assoc (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X)), ← C.assoc (α H.X H.X H.X), h3, C.assoc]
    rw [C.assoc (C.tensorMor (αi H.X H.X H.X) (C.id H.X)), ← C.assoc (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X)), h4]
    rw [C.assoc (αi H.X (C.tensorObj H.X H.X) H.X), ← C.assoc (C.tensorMor (αi H.X H.X H.X) (C.id H.X)), ← C.assoc (α (C.tensorObj H.X H.X) H.X H.X), h_pent]
    rw [C.assoc, ht]
  exact hrhs.symm

-- Left comodule property of `shearRight H`
private lemma shearRight_comod {C : StrictMonCat} (H : Bimonoid C) :
    C.comp (C.tensorMor H.comul (C.id H.X)) (shearRight H) =
      C.comp (αi H.X H.X H.X)
        (C.comp (C.tensorMor (C.id H.X) (shearRight H))
          (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) := by
  unfold shearRight
  have h1 : C.comp (C.tensorMor H.comul (C.id H.X)) (C.tensorMor (C.id H.X) H.mul) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul)
        (C.tensorMor H.comul (C.id (C.tensorObj H.X H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  have h2 : C.comp (C.tensorMor H.comul (C.id (C.tensorObj H.X H.X))) (α H.X H.X H.X) =
      C.comp (α (C.tensorObj H.X H.X) H.X H.X)
        (C.tensorMor (C.tensorMor H.comul (C.id H.X)) (C.id H.X)) := by
    rw [← C.tensorMor_id H.X H.X, α_nat]
  have h3 : C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul)) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul) (αi H.X H.X (C.tensorObj H.X H.X)) := by
    rw [← C.tensorMor_id H.X H.X, αi_nat]
  have h_pent : C.comp (αi H.X H.X (C.tensorObj H.X H.X))
      (C.comp (C.tensorMor (C.id H.X) (α H.X H.X H.X)) (α H.X (C.tensorObj H.X H.X) H.X)) =
      C.comp (α (C.tensorObj H.X H.X) H.X H.X) (C.tensorMor (αi H.X H.X H.X) (C.id H.X)) := by
    unfold α αi
    have htm1 : C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_assoc H.X H.X H.X) (C.id (C.tensorObj (C.tensorObj H.X H.X) H.X))) =
        castHom rfl (congrArg₂ C.tensorObj rfl (C.tensorObj_assoc H.X H.X H.X)) (C.id (C.tensorObj H.X (C.tensorObj (C.tensorObj H.X H.X) H.X))) := by
      rw [← C.tensorMor_id H.X (C.tensorObj (C.tensorObj H.X H.X) H.X)]
      exact tensorMor_castHom rfl rfl rfl (C.tensorObj_assoc H.X H.X H.X) (C.id H.X) (C.id _)
    have htm2 : C.tensorMor (castHom (C.tensorObj_assoc H.X H.X H.X) rfl (C.id (C.tensorObj (C.tensorObj H.X H.X) H.X))) (C.id H.X) =
        castHom (congrArg₂ C.tensorObj (C.tensorObj_assoc H.X H.X H.X) rfl) rfl (C.id (C.tensorObj (C.tensorObj (C.tensorObj H.X H.X) H.X) H.X)) := by
      rw [← C.tensorMor_id (C.tensorObj (C.tensorObj H.X H.X) H.X) H.X]
      exact tensorMor_castHom (C.tensorObj_assoc H.X H.X H.X) rfl rfl rfl (C.id _) (C.id H.X)
    rw [htm1, htm2]
    rw [comp_castHom_id_left, castHom_id_symm, comp_castHom_id_left, comp_castHom_id_left,
      castHom_trans, castHom_trans, castHom_trans]
    have hid_eq : ∀ {U V A B : C.Obj} (h1 : U = A) (h2 : U = B) (h3 : V = A) (h4 : V = B),
        castHom h1 h2 (C.id U) = castHom h3 h4 (C.id V) := by
      intro U V A B h1 h2 h3 h4; subst h1; subst h2; subst h3; rfl
    exact hid_eq _ _ _ _
  have h4 : C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X))) (α H.X H.X H.X) =
      C.comp (α H.X (C.tensorObj H.X H.X) H.X) (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X)) := by
    rw [α_nat]
  have h2' := h2; unfold α at h2'
  rw [← C.assoc, h1, C.assoc, ← C.assoc (C.tensorMor _ (C.id _)), h2', C.assoc, C.tensorMor_comp, C.id_comp]
  have ht : ∀ {A B D : C.Obj} (f : C.Hom B D) (g : C.Hom A B),
      C.tensorMor (C.comp f g) (C.id H.X) = C.comp (C.tensorMor f (C.id H.X)) (C.tensorMor g (C.id H.X)) :=
    fun f g => by rw [C.tensorMor_comp, C.id_comp]
  rw [H.comul_coassoc, ht]
  have hrhs : C.comp (αi H.X H.X H.X)
      (C.comp (C.tensorMor (C.id H.X) (C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))))
        (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul)
        (C.comp (α (C.tensorObj H.X H.X) H.X H.X)
          (C.comp (C.tensorMor (αi H.X H.X H.X) (C.id H.X))
            (C.tensorMor (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul) (C.id H.X)))) := by
    have hsplit : C.tensorMor (C.id H.X) (C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) =
        C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul))
          (C.comp (C.tensorMor (C.id H.X) (α H.X H.X H.X))
            (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X)))) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [hsplit, C.assoc (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul)), ← C.assoc (αi H.X H.X H.X), h3, C.assoc]
    rw [C.assoc (C.tensorMor (C.id H.X) (α H.X H.X H.X)), ← C.assoc (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X))), h4]
    rw [C.assoc (α H.X (C.tensorObj H.X H.X) H.X), ← C.assoc (C.tensorMor (C.id H.X) (α H.X H.X H.X)), ← C.assoc (αi H.X H.X (C.tensorObj H.X H.X)), h_pent]
    rw [C.assoc, ht]
  exact hrhs.symm

private lemma street_equiv (C : StrictMonCat) (H : Bimonoid C) :
    HasAntipode H ↔ (IsIso C (shearLeft H) ∧ IsIso C (shearRight H)) := by
  constructor
  · rintro ⟨S, hSL, hSR⟩
    constructor
    · refine ⟨shL H S, ?_, ?_⟩
      · rw [← shL_id, shL_comp]; unfold conv; rw [hSR, shL_unit]
      · rw [← shL_id, shL_comp]; unfold conv; rw [hSL, shL_unit]
    · refine ⟨shR H S, ?_, ?_⟩
      · rw [← shR_id, shR_comp]; unfold conv; rw [hSL, shR_unit]
      · rw [← shR_id, shR_comp]; unfold conv; rw [hSR, shR_unit]
  · rintro ⟨⟨gL, hgLl, hgLr⟩, ⟨gR, hgRl, hgRr⟩⟩
    -- 1. Extract left antipode SL from gL
    let ηL : C.Hom H.X (C.tensorObj H.X H.X) :=
      C.comp (C.tensorMor H.unit (C.id H.X)) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))
    let εR : C.Hom (C.tensorObj H.X H.X) H.X :=
      C.comp (castHom (C.tensorObj_unit_right H.X).symm rfl (C.id H.X)) (C.tensorMor (C.id H.X) H.counit)
    let SL : C.Hom H.X H.X := C.comp εR (C.comp gL ηL)
    -- gL is a right comodule morphism
    have hgL_comod : C.comp (C.tensorMor (C.id H.X) H.comul) gL =
        C.comp (α H.X H.X H.X)
          (C.comp (C.tensorMor gL (C.id H.X))
            (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) := by
      have h1 := congrArg (fun k => C.comp (α H.X H.X H.X)
        (C.comp (C.tensorMor gL (C.id H.X)) (C.comp (αi H.X H.X H.X) (C.comp k gL)))) (shearLeft_comod H)
      -- LHS of h1: α ∘ (gL ⊗ id) ∘ αi ∘ (id ⊗ Δ) ∘ (shL ∘ gL) = α ∘ (gL ⊗ id) ∘ αi ∘ (id ⊗ Δ)
      -- RHS of h1: α ∘ (gL ⊗ id) ∘ αi ∘ α ∘ (shL ⊗ id) ∘ αi ∘ (id ⊗ Δ) ∘ gL = (id ⊗ Δ) ∘ gL
      have hLHS : C.comp (α H.X H.X H.X)
          (C.comp (C.tensorMor gL (C.id H.X))
            (C.comp (αi H.X H.X H.X) (C.comp (C.comp (C.tensorMor (C.id H.X) H.comul) (shearLeft H)) gL))) =
          C.comp (α H.X H.X H.X)
            (C.comp (C.tensorMor gL (C.id H.X))
              (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul))) := by
        rw [C.assoc (C.tensorMor (C.id H.X) H.comul), hgLr, C.comp_id]
      have hRHS : C.comp (α H.X H.X H.X)
          (C.comp (C.tensorMor gL (C.id H.X))
            (C.comp (αi H.X H.X H.X)
              (C.comp (C.comp (α H.X H.X H.X)
                (C.comp (C.tensorMor (shearLeft H) (C.id H.X))
                  (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul)))) gL))) =
          C.comp (C.tensorMor (C.id H.X) H.comul) gL := by
        rw [← C.assoc (αi _ _ _), ← C.assoc (αi _ _ _), αi_α, C.id_comp,
          ← C.assoc (C.tensorMor gL _), ← C.assoc (C.tensorMor gL _),
          C.tensorMor_comp, hgLl, C.id_comp, C.tensorMor_id, C.id_comp,
          ← C.assoc (α _ _ _), ← C.assoc (α _ _ _), α_αi, C.id_comp]
      rw [hLHS, hRHS] at h1
      exact h1.symm
    -- Deduce `gL ∘ ηL = (SL ⊗ id) ∘ Δ`
    have hgL_ηL : C.comp gL ηL = C.comp (C.tensorMor SL (C.id H.X)) H.comul := by
      have h1 := congrArg (fun k => C.comp (C.tensorMor εR (C.id H.X))
        (C.comp (αi H.X H.X H.X) (C.comp k ηL))) hgL_comod
      -- LHS: (εR ⊗ id) ∘ αi ∘ (id ⊗ Δ) ∘ gL ∘ ηL = gL ∘ ηL
      have hLHS : C.comp (C.tensorMor εR (C.id H.X))
          (C.comp (αi H.X H.X H.X) (C.comp (C.comp (C.tensorMor (C.id H.X) H.comul) gL) ηL)) =
          C.comp gL ηL := by
        have hid : C.comp (C.tensorMor εR (C.id H.X))
            (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul)) =
            C.id (C.tensorObj H.X H.X) := by
          unfold εR
          have hsp : C.tensorMor (C.comp (castHom (C.tensorObj_unit_right H.X).symm rfl (C.id H.X))
              (C.tensorMor (C.id H.X) H.counit)) (C.id H.X) =
              C.comp (C.tensorMor (castHom (C.tensorObj_unit_right H.X).symm rfl (C.id H.X)) (C.id H.X))
                (C.tensorMor (C.tensorMor (C.id H.X) H.counit) (C.id H.X)) := by
            rw [C.tensorMor_comp, C.id_comp]
          rw [hsp, C.assoc, ← C.assoc (C.tensorMor (C.tensorMor _ _) _), ← αi_nat,
            C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_left]
          have htm1 : C.tensorMor (castHom (C.tensorObj_unit_right H.X).symm rfl (C.id H.X)) (C.id H.X) =
              castHom (congrArg₂ C.tensorObj (C.tensorObj_unit_right H.X).symm rfl) rfl (C.id (C.tensorObj H.X H.X)) := by
            rw [← C.tensorMor_id H.X H.X]
            exact tensorMor_castHom (C.tensorObj_unit_right H.X).symm rfl rfl rfl (C.id H.X) (C.id H.X)
          have htm2 : C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) =
              castHom rfl (congrArg₂ C.tensorObj rfl (C.tensorObj_unit_left H.X).symm) (C.id (C.tensorObj H.X H.X)) := by
            rw [← C.tensorMor_id H.X H.X]
            exact tensorMor_castHom rfl rfl rfl (C.tensorObj_unit_left H.X).symm (C.id H.X) (C.id H.X)
          unfold αi
          rw [htm1, htm2, castHom_id_symm, comp_castHom_id_left, castHom_id_symm,
            comp_castHom_id_left, castHom_trans, castHom_trans]
          rfl
        rw [C.assoc (C.tensorMor (C.id H.X) H.comul), ← C.assoc (αi _ _ _),
          ← C.assoc (C.tensorMor εR _), hid, C.id_comp]
      -- RHS: (εR ⊗ id) ∘ αi ∘ α ∘ (gL ⊗ id) ∘ αi ∘ (id ⊗ Δ) ∘ ηL = (SL ⊗ id) ∘ Δ
      have hRHS : C.comp (C.tensorMor εR (C.id H.X))
          (C.comp (αi H.X H.X H.X)
            (C.comp (C.comp (α H.X H.X H.X)
              (C.comp (C.tensorMor gL (C.id H.X))
                (C.comp (αi H.X H.X H.X) (C.tensorMor (C.id H.X) H.comul)))) ηL)) =
          C.comp (C.tensorMor SL (C.id H.X)) H.comul := by
        rw [← C.assoc (αi _ _ _), ← C.assoc (αi _ _ _), αi_α, C.id_comp]
        have hη : C.comp (αi H.X H.X H.X) (C.comp (C.tensorMor (C.id H.X) H.comul) ηL) =
            C.comp (C.tensorMor ηL (C.id H.X)) H.comul := by
          unfold ηL
          rw [← C.assoc (C.tensorMor (C.id H.X) H.comul), C.tensorMor_comp, C.id_comp, C.comp_id]
          have hsp : C.tensorMor H.unit H.comul =
              C.comp (C.tensorMor H.unit (C.id (C.tensorObj H.X H.X)))
                (C.tensorMor (C.id C.unitObj) H.comul) := by
            rw [C.tensorMor_comp, C.comp_id, C.id_comp]
          rw [hsp, ← C.assoc, ← C.assoc, ← C.tensorMor_id H.X H.X, αi_nat, C.assoc]
          have hsp2 : C.tensorMor (C.comp (C.tensorMor H.unit (C.id H.X))
              (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))) (C.id H.X) =
              C.comp (C.tensorMor (C.tensorMor H.unit (C.id H.X)) (C.id H.X))
                (C.tensorMor (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) (C.id H.X)) := by
            rw [C.tensorMor_comp, C.id_comp]
          rw [hsp2, C.assoc]
          have hmid : C.comp (αi C.unitObj H.X H.X)
              (C.comp (C.tensorMor (C.id C.unitObj) H.comul)
                (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))) =
              C.comp (C.tensorMor (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) (C.id H.X)) H.comul := by
            unfold αi
            have htm : C.tensorMor (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) (C.id H.X) =
                castHom rfl (congrArg₂ C.tensorObj (C.tensorObj_unit_left H.X).symm rfl) (C.id (C.tensorObj H.X H.X)) := by
              rw [← C.tensorMor_id H.X H.X]
              exact tensorMor_castHom rfl (C.tensorObj_unit_left H.X).symm rfl rfl (C.id H.X) (C.id H.X)
            rw [htm, comp_castHom_id_left' (C.tensorObj_assoc C.unitObj H.X H.X).symm,
              comp_castHom_id_left, comp_castHom_id_right', castHom_trans]
            exact (castHom_trans (C.tensorObj_unit_left H.X) rfl
              (C.tensorObj_unit_left (C.tensorObj H.X H.X)) (congrArg₂ C.tensorObj (C.tensorObj_unit_left H.X).symm rfl)
              (C.tensorMor (C.id C.unitObj) H.comul)).symm.trans
              (castHom_eq_of_eq rfl _ (tensorMor_unit_left_cast H.comul))
          rw [C.assoc, hmid]
        rw [C.assoc (C.tensorMor gL _), C.assoc (αi _ _ _), hη]
        rw [← C.assoc (C.tensorMor gL _), ← C.assoc (C.tensorMor εR _),
          C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
      rw [hLHS, hRHS] at h1
      exact h1
    -- Now `conv H SL (id X) = η ∘ ε`!
    have hSL_antipode : conv H SL (C.id H.X) = C.comp H.unit H.counit := by
      unfold conv
      rw [← hgL_ηL]
      -- Compute `εR ∘ shearLeft H = H.mul`!
      have hεR_shL : C.comp εR (shearLeft H) = H.mul := by
        unfold εR shearLeft
        rw [C.assoc, ← C.assoc (C.tensorMor (C.id H.X) H.counit), C.tensorMor_comp, C.id_comp, C.comp_id]
        have hsp : C.tensorMor H.mul H.counit =
            C.comp (C.tensorMor H.mul (C.id C.unitObj)) (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.counit) := by
          rw [C.tensorMor_comp, C.comp_id, C.id_comp]
        have hαi := (αi_nat (C.id H.X) (C.id H.X) H.counit).symm
        unfold αi at hαi
        rw [hsp, C.assoc, ← C.assoc (C.tensorMor (C.id _) H.counit), ← C.tensorMor_id H.X H.X,
          hαi, C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_right]
        have htm : C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) =
            castHom rfl (congrArg₂ C.tensorObj rfl (C.tensorObj_unit_right H.X).symm) (C.id (C.tensorObj H.X H.X)) := by
          rw [← C.tensorMor_id H.X H.X]
          exact tensorMor_castHom rfl rfl rfl (C.tensorObj_unit_right H.X).symm (C.id H.X) (C.id H.X)
        rw [htm, comp_castHom_id_left' (C.tensorObj_unit_right H.X),
          comp_castHom_id_left' (C.tensorObj_assoc H.X H.X C.unitObj).symm, castHom_trans,
          comp_castHom_id_right', castHom_trans]
        exact tensorMor_unit_right_cast H.mul
      rw [← hεR_shL, C.assoc, ← C.assoc (shearLeft H), hgLr, C.id_comp]
      unfold εR ηL
      rw [C.assoc, ← C.assoc (C.tensorMor (C.id H.X) H.counit), C.tensorMor_comp, C.id_comp, C.comp_id]
      have hsp : C.tensorMor H.unit H.counit =
          C.comp (C.tensorMor H.unit (C.id C.unitObj)) (C.tensorMor (C.id C.unitObj) H.counit) := by
        rw [C.tensorMor_comp, C.comp_id, C.id_comp]
      rw [hsp, comp_castHom_id_left' (C.tensorObj_unit_right H.X), comp_castHom_id_right', castHom_trans]
      rw [← castHom_comp (C.tensorObj_unit_left H.X) (C.tensorObj_unit_left C.unitObj) (C.tensorObj_unit_right H.X)]
      exact congrArg₂ C.comp (tensorMor_unit_right_cast H.unit) (tensorMor_unit_left_cast H.counit)
    -- 2. Symmetrically, extract right antipode SR from gR
    let ηR : C.Hom H.X (C.tensorObj H.X H.X) :=
      C.comp (C.tensorMor (C.id H.X) H.unit) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))
    let εL : C.Hom (C.tensorObj H.X H.X) H.X :=
      C.comp (castHom (C.tensorObj_unit_left H.X).symm rfl (C.id H.X)) (C.tensorMor H.counit (C.id H.X))
    let SR : C.Hom H.X H.X := C.comp εL (C.comp gR ηR)
    have hgR_comod : C.comp (C.tensorMor H.comul (C.id H.X)) gR =
        C.comp (αi H.X H.X H.X)
          (C.comp (C.tensorMor (C.id H.X) gR)
            (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) := by
      have h1 := congrArg (fun k => C.comp (αi H.X H.X H.X)
        (C.comp (C.tensorMor (C.id H.X) gR) (C.comp (α H.X H.X H.X) (C.comp k gR)))) (shearRight_comod H)
      have hLHS : C.comp (αi H.X H.X H.X)
          (C.comp (C.tensorMor (C.id H.X) gR)
            (C.comp (α H.X H.X H.X) (C.comp (C.comp (C.tensorMor H.comul (C.id H.X)) (shearRight H)) gR))) =
          C.comp (αi H.X H.X H.X)
            (C.comp (C.tensorMor (C.id H.X) gR)
              (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) := by
        rw [C.assoc (C.tensorMor H.comul (C.id H.X)), hgRr, C.comp_id]
      have hRHS : C.comp (αi H.X H.X H.X)
          (C.comp (C.tensorMor (C.id H.X) gR)
            (C.comp (α H.X H.X H.X)
              (C.comp (C.comp (αi H.X H.X H.X)
                (C.comp (C.tensorMor (C.id H.X) (shearRight H))
                  (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X))))) gR))) =
          C.comp (C.tensorMor H.comul (C.id H.X)) gR := by
        rw [← C.assoc (α _ _ _), ← C.assoc (α _ _ _), α_αi, C.id_comp,
          ← C.assoc (C.tensorMor (C.id H.X) gR), ← C.assoc (C.tensorMor (C.id H.X) gR),
          C.tensorMor_comp, hgRl, C.id_comp, C.tensorMor_id, C.id_comp,
          ← C.assoc (αi _ _ _), ← C.assoc (αi _ _ _), αi_α, C.id_comp]
      rw [hLHS, hRHS] at h1
      exact h1.symm
    have hgR_ηR : C.comp gR ηR = C.comp (C.tensorMor (C.id H.X) SR) H.comul := by
      have h1 := congrArg (fun k => C.comp (C.tensorMor (C.id H.X) εL)
        (C.comp (α H.X H.X H.X) (C.comp k ηR))) hgR_comod
      have hLHS : C.comp (C.tensorMor (C.id H.X) εL)
          (C.comp (α H.X H.X H.X) (C.comp (C.comp (C.tensorMor H.comul (C.id H.X)) gR) ηR)) =
          C.comp gR ηR := by
        have hid : C.comp (C.tensorMor (C.id H.X) εL)
            (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X))) =
            C.id (C.tensorObj H.X H.X) := by
          unfold εL
          have hsp : C.tensorMor (C.id H.X) (C.comp (castHom (C.tensorObj_unit_left H.X).symm rfl (C.id H.X))
              (C.tensorMor H.counit (C.id H.X))) =
              C.comp (C.tensorMor (C.id H.X) (castHom (C.tensorObj_unit_left H.X).symm rfl (C.id H.X)))
                (C.tensorMor (C.id H.X) (C.tensorMor H.counit (C.id H.X))) := by
            rw [C.tensorMor_comp, C.id_comp]
          rw [hsp, C.assoc, ← C.assoc (C.tensorMor (C.id H.X) (C.tensorMor _ _)), ← α_nat,
            C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_right]
          have htm1 : C.tensorMor (C.id H.X) (castHom (C.tensorObj_unit_left H.X).symm rfl (C.id H.X)) =
              castHom (congrArg₂ C.tensorObj rfl (C.tensorObj_unit_left H.X).symm) rfl (C.id (C.tensorObj H.X H.X)) := by
            rw [← C.tensorMor_id H.X H.X]
            exact tensorMor_castHom rfl rfl (C.tensorObj_unit_left H.X).symm rfl (C.id H.X) (C.id H.X)
          have htm2 : C.tensorMor (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) (C.id H.X) =
              castHom rfl (congrArg₂ C.tensorObj (C.tensorObj_unit_right H.X).symm rfl) (C.id (C.tensorObj H.X H.X)) := by
            rw [← C.tensorMor_id H.X H.X]
            exact tensorMor_castHom rfl (C.tensorObj_unit_right H.X).symm rfl rfl (C.id H.X) (C.id H.X)
          unfold α
          rw [htm1, htm2, comp_castHom_id_left, castHom_trans, castHom_comp, C.id_comp]
          have huL := C.tensorObj_unit_left H.X
          have huR := C.tensorObj_unit_right H.X
          have ha := C.tensorObj_assoc H.X C.unitObj H.X
          generalize C.tensorObj C.unitObj H.X = U1 at huL ha ⊢
          generalize C.tensorObj H.X C.unitObj = U2 at huR ha ⊢
          subst huL; subst huR; rfl
        rw [C.assoc (C.tensorMor H.comul (C.id H.X)), ← C.assoc (α _ _ _),
          ← C.assoc (C.tensorMor (C.id H.X) εL), hid, C.id_comp]
      have hRHS : C.comp (C.tensorMor (C.id H.X) εL)
          (C.comp (α H.X H.X H.X)
            (C.comp (C.comp (αi H.X H.X H.X)
              (C.comp (C.tensorMor (C.id H.X) gR)
                (C.comp (α H.X H.X H.X) (C.tensorMor H.comul (C.id H.X))))) ηR)) =
          C.comp (C.tensorMor (C.id H.X) SR) H.comul := by
        rw [← C.assoc (α _ _ _), ← C.assoc (α _ _ _), α_αi, C.id_comp]
        have hη : C.comp (α H.X H.X H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) ηR) =
            C.comp (C.tensorMor (C.id H.X) ηR) H.comul := by
          unfold ηR
          rw [← C.assoc (C.tensorMor H.comul (C.id H.X)), C.tensorMor_comp, C.id_comp, C.comp_id]
          have hsp : C.tensorMor H.comul H.unit =
              C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.unit)
                (C.tensorMor H.comul (C.id C.unitObj)) := by
            rw [C.tensorMor_comp, C.comp_id, C.id_comp]
          rw [hsp, ← C.assoc, ← C.assoc, ← C.tensorMor_id H.X H.X, α_nat, C.assoc]
          have hsp2 : C.tensorMor (C.id H.X) (C.comp (C.tensorMor (C.id H.X) H.unit)
              (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))) =
              C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.unit))
                (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))) := by
            rw [C.tensorMor_comp, C.id_comp]
          rw [hsp2, C.assoc]
          have hmid : C.comp (α H.X H.X C.unitObj)
              (C.comp (C.tensorMor H.comul (C.id C.unitObj))
                (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))) =
              C.comp (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X))) H.comul := by
            unfold α
            have htm : C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) =
                castHom rfl (congrArg₂ C.tensorObj rfl (C.tensorObj_unit_right H.X).symm) (C.id (C.tensorObj H.X H.X)) := by
              rw [← C.tensorMor_id H.X H.X]
              exact tensorMor_castHom rfl rfl rfl (C.tensorObj_unit_right H.X).symm (C.id H.X) (C.id H.X)
            rw [htm, comp_castHom_id_left, comp_castHom_id_left, comp_castHom_id_right', castHom_trans]
            exact (castHom_trans (C.tensorObj_unit_right H.X) rfl
              (C.tensorObj_unit_right (C.tensorObj H.X H.X)) (congrArg₂ C.tensorObj rfl (C.tensorObj_unit_right H.X).symm)
              (C.tensorMor H.comul (C.id C.unitObj))).symm.trans
              (castHom_eq_of_eq rfl _ (tensorMor_unit_right_cast H.comul))
          rw [C.assoc, hmid]
        rw [C.assoc (C.tensorMor (C.id H.X) gR), C.assoc (α _ _ _), hη]
        rw [← C.assoc (C.tensorMor (C.id H.X) gR), ← C.assoc (C.tensorMor (C.id H.X) εL),
          C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
      rw [hLHS, hRHS] at h1
      exact h1
    have hSR_antipode : conv H (C.id H.X) SR = C.comp H.unit H.counit := by
      unfold conv
      rw [← hgR_ηR]
      have hεL_shR : C.comp εL (shearRight H) = H.mul := by
        unfold εL shearRight
        rw [C.assoc, ← C.assoc (C.tensorMor H.counit (C.id H.X)), C.tensorMor_comp, C.id_comp, C.comp_id]
        have hsp : C.tensorMor H.counit H.mul =
            C.comp (C.tensorMor (C.id C.unitObj) H.mul) (C.tensorMor H.counit (C.id (C.tensorObj H.X H.X))) := by
          rw [C.tensorMor_comp, C.comp_id, C.id_comp]
        have hα := (α_nat H.counit (C.id H.X) (C.id H.X)).symm
        unfold α at hα
        rw [hsp, C.assoc, ← C.assoc (C.tensorMor H.counit _), ← C.tensorMor_id H.X H.X,
          hα, C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_left]
        have htm : C.tensorMor (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X)) (C.id H.X) =
            castHom rfl (congrArg₂ C.tensorObj (C.tensorObj_unit_left H.X).symm rfl) (C.id (C.tensorObj H.X H.X)) := by
          rw [← C.tensorMor_id H.X H.X]
          exact tensorMor_castHom rfl (C.tensorObj_unit_left H.X).symm rfl rfl (C.id H.X) (C.id H.X)
        rw [htm, comp_castHom_id_left' (C.tensorObj_unit_left H.X), comp_castHom_id_left, castHom_trans,
          comp_castHom_id_right', castHom_trans]
        exact tensorMor_unit_left_cast H.mul
      rw [← hεL_shR, C.assoc, ← C.assoc (shearRight H), hgRr, C.id_comp]
      unfold εL ηR
      rw [C.assoc, ← C.assoc (C.tensorMor H.counit (C.id H.X)), C.tensorMor_comp, C.id_comp, C.comp_id]
      have hsp : C.tensorMor H.counit H.unit =
          C.comp (C.tensorMor (C.id C.unitObj) H.unit) (C.tensorMor H.counit (C.id C.unitObj)) := by
        rw [C.tensorMor_comp, C.comp_id, C.id_comp]
      rw [hsp, comp_castHom_id_left' (C.tensorObj_unit_left H.X), comp_castHom_id_right', castHom_trans]
      rw [← castHom_comp (C.tensorObj_unit_right H.X) (C.tensorObj_unit_left C.unitObj) (C.tensorObj_unit_left H.X)]
      exact congrArg₂ C.comp (tensorMor_unit_left_cast H.unit) (tensorMor_unit_right_cast H.counit)
    -- 3. Deduce SL = SR
    have hSL_eq_SR : SL = SR := by
      calc SL = conv H SL (C.comp H.unit H.counit) := (conv_unit_right H SL).symm
        _ = conv H SL (conv H (C.id H.X) SR) := by rw [hSR_antipode]
        _ = conv H (conv H SL (C.id H.X)) SR := (conv_assoc H SL (C.id H.X) SR).symm
        _ = conv H (C.comp H.unit H.counit) SR := by rw [hSL_antipode]
        _ = SR := conv_unit_left H SR
    exact ⟨SL, hSL_antipode, hSL_eq_SR ▸ hSR_antipode⟩

-- ============================================================================
-- Section 2: Universal Zerosumfree Obstruction for T_R(x)
-- ============================================================================

private lemma zerosumfree_obstruction (R : CommSemiringData)
    (hzsf : IsZeroSumFree R) (hne : R.one ≠ R.zero) :
    (¬ ∃ S : Nat → Nat → R.Carrier, IsTensorAntipode R S) ∧
    (¬ ∃ T : (Nat × Nat) → (Nat × Nat) → R.Carrier, IsTensorShearLeftInv R T) := by
  constructor
  · rintro ⟨S, hS⟩
    have h00 := (hS 0 0).1
    have h11 := (hS 1 1).1
    simp only [tensorLeftConv, tensorUnitCounit, sumRange, binom, ofNatR, Nat.sub_zero,
      Nat.sub_self, Nat.le_refl, Nat.zero_le, ↓reduceIte, and_self, Nat.one_ne_zero] at h00 h11
    rw [R.zero_add, R.zero_add, R.one_mul] at h00
    rw [R.zero_add, R.zero_add, R.one_mul, R.one_mul] at h11
    have h0 := (hzsf _ _ h11).1
    exact hne (h00.symm.trans h0)
  · rintro ⟨T, _, hST, _⟩
    have h10 := hST (0, 1) (1, 0)
    have h01 := hST (0, 1) (0, 1)
    simp only [pairMatComp, tensorShearLeft, pairKronecker, sumRange, binom, ofNatR] at h10 h01
    -- Simplify h10: T (0,1) (0,1) + T (0,1) (1,0) = 0
    simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.le_refl, Nat.zero_le,
      Nat.not_le.mpr (Nat.zero_lt_one), false_and, ↓reduceIte,
      R.zero_add, R.add_zero, R.mul_zero, R.mul_one, Prod.mk.injEq,
      Nat.zero_ne_one, and_false, and_self] at h10 h01
    have h0 := (hzsf _ _ h10).1
    exact hne (h01.symm.trans h0)

-- ============================================================================
-- Section 3: Concrete Nat vs Int Separation on T_R(x)
-- ============================================================================

private lemma ofNatR_int (n : Nat) : ofNatR intSemiring n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.add (ofNatR intSemiring k) (1 : Int) = ((k + 1 : Nat) : Int)
    rw [ih]; exact (Int.natCast_add k 1).symm

private lemma sumRange_int_congr (n : Nat) (f g : Nat → Int) (h : ∀ k < n, f k = g k) :
    sumRange intSemiring n f = sumRange intSemiring n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.add (sumRange intSemiring k f) (f k) = Int.add (sumRange intSemiring k g) (g k)
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma sumRange_int_trunc (m n : Nat) (h : m ≤ n) (f : Nat → Int)
    (hf : ∀ k, m ≤ k → k < n → f k = 0) :
    sumRange intSemiring n f = sumRange intSemiring m f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ r ih =>
    by_cases hmr : m = r + 1
    · rw [hmr]
    · change Int.add (sumRange intSemiring r f) (f r) = _
      rw [hf r (by omega) (Nat.lt_succ_self r)]
      exact (Int.add_zero (sumRange intSemiring r f)).trans (ih (by omega) (fun k hk1 hk2 => hf k hk1 (Nat.lt_succ_of_lt hk2)))

private lemma sumRange_int_zero (n : Nat) (f : Nat → Int) (hf : ∀ k < n, f k = 0) :
    sumRange intSemiring n f = (0 : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.add (sumRange intSemiring k f) (f k) = (0 : Int)
    rw [ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf k (Nat.lt_succ_self k)]
    rfl

private lemma sumRange_int_add (n : Nat) (f g : Nat → Int) :
    sumRange intSemiring n (fun k => f k + g k) =
      Int.add (sumRange intSemiring n f) (sumRange intSemiring n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.add (sumRange intSemiring k (fun j => f j + g j)) (f k + g k) =
      Int.add (Int.add (sumRange intSemiring k f) (f k)) (Int.add (sumRange intSemiring k g) (g k))
    rw [ih]
    have h4 : ∀ A B C D : Int, Int.add (Int.add A B) (Int.add C D) = Int.add (Int.add A C) (Int.add B D) := by
      intro A B C D; change (A + B) + (C + D) = (A + C) + (B + D); omega
    exact h4 (sumRange intSemiring k f) (sumRange intSemiring k g) (f k) (g k)

private lemma sumRange_int_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange intSemiring n (fun k => c * f k) = Int.mul c (sumRange intSemiring n f) := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ k ih =>
    change Int.add (sumRange intSemiring k (fun j => c * f j)) (c * f k) =
      Int.mul c (Int.add (sumRange intSemiring k f) (f k))
    rw [ih]
    exact (Int.mul_add c (sumRange intSemiring k f) (f k)).symm

private lemma sumRange_int_single (n j : Nat) (hj : j < n) (f : Nat → Int)
    (hf : ∀ k < n, k ≠ j → f k = 0) :
    sumRange intSemiring n f = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    change Int.add (sumRange intSemiring k f) (f k) = f j
    by_cases hjk : j = k
    · subst hjk
      rw [sumRange_int_zero j f (fun i hi => hf i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
      exact Int.zero_add (f j)
    · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
      rw [ih hjlt (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
        hf k (Nat.lt_succ_self k) (Ne.symm hjk)]
      exact Int.add_zero (f j)

private lemma sumRange_int_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange intSemiring (n + 1) f = Int.add (f 0) (sumRange intSemiring n (fun k => f (k + 1))) := by
  induction n with
  | zero =>
    change Int.add (0 : Int) (f 0) = Int.add (f 0) (0 : Int)
    exact (Int.zero_add (f 0)).trans (Int.add_zero (f 0)).symm
  | succ k ih =>
    change Int.add (sumRange intSemiring (k + 1) f) (f (k + 1)) =
      Int.add (f 0) (Int.add (sumRange intSemiring k (fun j => f (j + 1))) (f (k + 1)))
    rw [ih]
    exact Int.add_assoc (f 0) (sumRange intSemiring k (fun j => f (j + 1))) (f (k + 1))

private lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h0 : binom k (k + 1) = 0 := by
      clear ih
      induction k with
      | zero => rfl
      | succ m ihm =>
        change binom m (m + 1) + binom m (m + 2) = 0
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ x ihx =>
            intro b hb
            cases b with
            | zero => omega
            | succ y =>
              change binom x y + binom x (y + 1) = 0
              rw [ihx y (by omega), ihx (y + 1) (by omega)]
        rw [hgt m (m + 1) (by omega), hgt m (m + 2) (by omega)]
    change binom k k + binom k (k + 1) = 1
    rw [ih, h0]

private lemma binom_eq_zero_of_lt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      change binom m j + binom m (j + 1) = 0
      rw [ih j (by omega), ih (j + 1) (by omega)]

private lemma alt_binom_sum (n : Nat) :
    sumRange intSemiring (n + 1) (fun k => (binom n k : Int) * (-1 : Int) ^ k) =
      if n = 0 then (1 : Int) else (0 : Int) := by
  cases n with
  | zero => simp [sumRange, intSemiring, binom]
  | succ m =>
    refine (sumRange_int_succ_shift (m + 1) (fun k => (binom (m + 1) k : Int) * (-1 : Int) ^ k)).trans ?_
    have hsplit : sumRange intSemiring (m + 1) (fun k => (binom (m + 1) (k + 1) : Int) * (-1 : Int) ^ (k + 1)) =
        Int.add (sumRange intSemiring (m + 1) (fun k => -((binom m k : Int) * (-1 : Int) ^ k)))
                (sumRange intSemiring (m + 1) (fun k => -((binom m (k + 1) : Int) * (-1 : Int) ^ k))) := by
      refine (sumRange_int_congr (m + 1) _ (fun k => -((binom m k : Int) * (-1 : Int) ^ k) + -((binom m (k + 1) : Int) * (-1 : Int) ^ k)) (fun k _ => ?_)).trans (sumRange_int_add (m + 1) _ _)
      rw [binom, Int.natCast_add, Int.pow_succ, Int.add_mul]
      have h1 : ∀ a b : Int, a * (b * -1) = -(a * b) := fun a b => by
        rw [← Int.mul_assoc, Int.mul_neg, Int.mul_one]
      rw [h1, h1]
    rw [hsplit]
    have hneg : ∀ f : Nat → Int, sumRange intSemiring (m + 1) (fun k => -(f k)) =
        Int.neg (sumRange intSemiring (m + 1) f) := by
      intro f
      have h1 : sumRange intSemiring (m + 1) (fun k => -(f k)) =
          Int.mul (-1 : Int) (sumRange intSemiring (m + 1) f) :=
        (sumRange_int_congr (m + 1) _ _ (fun k _ => by rw [Int.neg_mul, Int.one_mul])).trans
          (sumRange_int_mul_left (m + 1) (-1) f)
      exact h1.trans (by
        have h2 : ∀ z : Int, Int.mul (-1 : Int) z = Int.neg z := fun z => by
          change (-1 : Int) * z = -z; rw [Int.neg_mul, Int.one_mul]
        exact h2 (sumRange intSemiring (m + 1) f))
    rw [hneg, hneg]
    have hshift : sumRange intSemiring (m + 1) (fun k => (binom m k : Int) * (-1 : Int) ^ k) =
        Int.add (1 : Int) (sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ (k + 1))) := by
      simpa [binom] using sumRange_int_succ_shift m (fun k => (binom m k : Int) * (-1 : Int) ^ k)
    have htail : sumRange intSemiring (m + 1) (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k) =
        sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k) := by
      change Int.add (sumRange intSemiring m _) ((binom m (m + 1) : Int) * (-1 : Int) ^ m) = _
      rw [binom_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m), Int.natCast_zero, Int.zero_mul]
      exact Int.add_zero _
    have htail_neg : sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ (k + 1)) =
        Int.neg (sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k)) := by
      have h1 : sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ (k + 1)) =
          Int.mul (-1 : Int) (sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k)) :=
        (sumRange_int_congr m _ _ (fun k _ => by
          rw [Int.pow_succ, Int.mul_comm (-1 : Int), Int.mul_assoc])).trans
          (sumRange_int_mul_left m (-1) (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k))
      exact h1.trans (by
        have h2 : ∀ z : Int, Int.mul (-1 : Int) z = Int.neg z := fun z => by
          change (-1 : Int) * z = -z; rw [Int.neg_mul, Int.one_mul]
        exact h2 _)
    rw [hshift, htail, htail_neg]
    have hfin : ∀ z : Int, Int.add ((binom (m + 1) 0 : Int) * (-1 : Int) ^ 0)
        (Int.add (Int.neg (Int.add (1 : Int) (Int.neg z))) (Int.neg z)) = 0 := by
      intro z
      change (1 : Int) + (-(1 + (-z)) + (-z)) = 0
      omega
    exact (hfin (sumRange intSemiring m (fun k => (binom m (k + 1) : Int) * (-1 : Int) ^ k))).trans (by simp)

private lemma binom_symm_mul (b j d : Nat) (hdj : d ≤ j) (hjb : j ≤ b) :
    binom b j * binom j d = binom b d * binom (b - d) (j - d) := by
  induction b generalizing j d with
  | zero =>
    have hj : j = 0 := by omega
    have hd : d = 0 := by omega
    subst hj; subst hd; rfl
  | succ m ih =>
    cases d with
    | zero =>
      simp only [binom, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
    | succ d' =>
      cases j with
      | zero => omega
      | succ j' =>
        by_cases hjm : j' = m
        · subst hjm
          rw [binom_self, Nat.one_mul, Nat.succ_sub_succ, binom_self, Nat.mul_one]
        · by_cases hjd : j' = d'
          · subst hjd
            rw [binom_self, Nat.mul_one, Nat.sub_self, binom, Nat.mul_one]
          · have h1 := ih j' d' (by omega) (by omega)
            have h2 := ih j' (d' + 1) (by omega) (by omega)
            have h3 := ih (j' + 1) (d' + 1) (by omega) (by omega)
            have hsub1 : m - d' = (m - (d' + 1)) + 1 := by omega
            have hsub2 : j' - d' = (j' - (d' + 1)) + 1 := by omega
            have hsub3 : j' + 1 - (d' + 1) = j' - d' := by omega
            have hpas : binom (m - d') (j' - d') =
                binom (m - (d' + 1)) (j' - (d' + 1)) + binom (m - (d' + 1)) (j' - d') := by
              have h := congrArg₂ binom hsub1 hsub2
              rw [h]
              change binom (m - (d' + 1)) (j' - (d' + 1)) + binom (m - (d' + 1)) (j' - (d' + 1) + 1) = _
              rw [← hsub2]
            rw [hsub3] at h3
            have hL : binom (m + 1) (j' + 1) * binom (j' + 1) (d' + 1) =
                binom m j' * binom j' d' + binom m j' * binom j' (d' + 1) +
                binom m (j' + 1) * binom (j' + 1) (d' + 1) := by
              change (binom m j' + binom m (j' + 1)) * binom (j' + 1) (d' + 1) = _
              rw [Nat.add_mul]
              congr 1
              exact Nat.mul_add (binom m j') (binom j' d') (binom j' (d' + 1))
            rw [hL, h1, h2, h3, Nat.add_assoc, ← Nat.mul_add, ← hpas, ← Nat.add_mul,
              Nat.succ_sub_succ, Nat.succ_sub_succ]
            rfl

private lemma int_tensor_antipode : ∃ S : Nat → Nat → Int, IsTensorAntipode intSemiring S := by
  refine ⟨fun n m => if n = m then (-1 : Int) ^ n else 0, fun n m => ⟨?_, ?_⟩⟩
  · unfold tensorLeftConv tensorUnitCounit
    by_cases hnm : n = m
    · subst hnm
      refine (sumRange_int_congr (n + 1) _ (fun k => (binom n k : Int) * (-1 : Int) ^ k) (fun k hk => by
        have h1 : n - k ≤ n := by omega
        have h2 : k = n - (n - k) := by omega
        change (if n - k ≤ n then Int.mul (ofNatR intSemiring (binom n k))
          (if k = n - (n - k) then (-1 : Int) ^ k else (0 : Int)) else (0 : Int)) = _
        rw [if_pos h1, if_pos h2, ofNatR_int]; rfl)).trans ?_
      rw [alt_binom_sum]
      by_cases hn0 : n = 0
      · subst hn0; rfl
      · simp only [hn0, false_and, ↓reduceIte]; rfl
    · have hne : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => hnm (h1.trans h2.symm)
      simp only [hne, ↓reduceIte, intSemiring]
      exact sumRange_int_zero (n + 1) _ (fun k hk => by
        by_cases h1 : n - k ≤ m
        · rw [if_pos h1]
          have h2 : ¬ k = m - (n - k) := by omega
          rw [if_neg h2]
          exact Int.mul_zero _
        · rw [if_neg h1])
  · unfold tensorRightConv tensorUnitCounit
    by_cases hnm : n = m
    · subst hnm
      have hpow : ∀ k ≤ n, (binom n k : Int) * (-1 : Int) ^ (n - k) =
          (-1 : Int) ^ n * ((binom n k : Int) * (-1 : Int) ^ k) := by
        intro k hk
        have h1 : (-1 : Int) ^ (n - k) = (-1 : Int) ^ n * (-1 : Int) ^ k := by
          have h2 : (-1 : Int) ^ (n - k) * (-1 : Int) ^ k = (-1 : Int) ^ n := by
            rw [← Int.pow_add, Nat.sub_add_cancel hk]
          have h3 : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
            clear hk h2
            induction k with
            | zero => rfl
            | succ j ihj =>
              rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm (-1 : Int) ((-1 : Int) ^ j * -1),
                Int.mul_assoc, show (-1 : Int) * -1 = 1 by rfl, Int.mul_one, ihj]
          calc (-1 : Int) ^ (n - k) = (-1 : Int) ^ (n - k) * ((-1 : Int) ^ k * (-1 : Int) ^ k) := by
                rw [h3, Int.mul_one]
            _ = ((-1 : Int) ^ (n - k) * (-1 : Int) ^ k) * (-1 : Int) ^ k := (Int.mul_assoc _ _ _).symm
            _ = (-1 : Int) ^ n * (-1 : Int) ^ k := by rw [h2]
        rw [h1, ← Int.mul_assoc, Int.mul_comm (binom n k : Int), Int.mul_assoc]
      refine (sumRange_int_congr (n + 1) _ (fun k => (-1 : Int) ^ n * ((binom n k : Int) * (-1 : Int) ^ k)) (fun k hk => by
        have h1 : k ≤ n := Nat.lt_succ_iff.mp hk
        change (if k ≤ n then Int.mul (ofNatR intSemiring (binom n k))
          (if n - k = n - k then (-1 : Int) ^ (n - k) else (0 : Int)) else (0 : Int)) = _
        rw [if_pos h1, if_pos rfl, ofNatR_int]
        exact hpow k h1)).trans ?_
      refine (sumRange_int_mul_left (n + 1) ((-1 : Int) ^ n) (fun k => (binom n k : Int) * (-1 : Int) ^ k)).trans ?_
      rw [alt_binom_sum]
      by_cases hn0 : n = 0
      · subst hn0; rfl
      · simp only [hn0, false_and, ↓reduceIte]; exact Int.mul_zero _
    · have hne : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => hnm (h1.trans h2.symm)
      simp only [hne, ↓reduceIte, intSemiring]
      exact sumRange_int_zero (n + 1) _ (fun k hk => by
        by_cases h1 : k ≤ m
        · rw [if_pos h1]
          have h2 : ¬ n - k = m - k := by omega
          rw [if_neg h2]
          exact Int.mul_zero _
        · rw [if_neg h1])

private lemma int_tensor_shear_inv :
    ∃ T : (Nat × Nat) → (Nat × Nat) → Int, IsTensorShearLeftInv intSemiring T := by
  let T : (Nat × Nat) → (Nat × Nat) → Int := fun p q =>
    if q.2 ≤ p.2 ∧ p.1 + (p.2 - q.2) = q.1 then (-1 : Int) ^ (p.2 - q.2) * (binom p.2 q.2 : Int) else 0
  have hcomp_helper : ∀ (sgnA sgnB c0 : Nat → Int) (_hc0 : c0 0 = 1)
      (hsgn : ∀ b j d, d ≤ j → j ≤ b → sgnA (b - j) * sgnB (j - d) = c0 (b - d) * (-1 : Int) ^ (j - d))
      (p q : Nat × Nat),
      pairMatComp intSemiring
        (fun x y => if y.2 ≤ x.2 ∧ x.1 + (x.2 - y.2) = y.1 then sgnB (x.2 - y.2) * (binom x.2 y.2 : Int) else (0 : Int))
        (fun x y => if y.2 ≤ x.2 ∧ x.1 + (x.2 - y.2) = y.1 then sgnA (x.2 - y.2) * (binom x.2 y.2 : Int) else (0 : Int))
        p q = pairKronecker intSemiring p q := by
    intro sgnA sgnB c0 hc0 hsgn ⟨a, b⟩ ⟨c, d⟩
    unfold pairMatComp pairKronecker
    dsimp only
    -- Only `s = a + b` can be nonzero!
    refine (sumRange_int_single (a + b + 1) (a + b) (Nat.lt_succ_self (a + b)) _ ?_).trans ?_
    · intro s _ hne
      exact sumRange_int_zero (s + 1) _ (fun x _ => by
        by_cases h1 : s - x ≤ b ∧ a + (b - (s - x)) = x
        · have h2 : ¬ (d ≤ s - x ∧ x + (s - x - d) = c) := by omega
          simp only [h1, h2, ↓reduceIte, intSemiring]; exact Int.mul_zero _
        · simp only [h1, ↓reduceIte, intSemiring]; exact Int.zero_mul _)
    · by_cases hcd : c + d = a + b ∧ d ≤ b
      · rcases hcd with ⟨hsum_eq, hdb⟩
        -- Sum over `x ∈ [0, a + b]` where `x = a + b - j`, `j ∈ [d, b]`
        -- Equivalently, let `k = j - d ∈ [0, b - d]`, so `x = c - k`!
        -- Actually we can sum over `x` directly by reindexing `sumRange`!
        have hsum_eq' : sumRange intSemiring (a + b + 1) (fun x =>
            intSemiring.mul
              (if a + b - x ≤ b ∧ a + (b - (a + b - x)) = x then
                sgnA (b - (a + b - x)) * (binom b (a + b - x) : Int) else (0 : Int))
              (if d ≤ a + b - x ∧ x + (a + b - x - d) = c then
                sgnB (a + b - x - d) * (binom (a + b - x) d : Int) else (0 : Int))) =
            sumRange intSemiring (b - d + 1) (fun k =>
              sgnA (b - (d + k)) * sgnB k * ((binom b d : Int) * (binom (b - d) k : Int))) := by
          have hlhs_split : ∀ n, sumRange intSemiring n (fun x =>
              if a ≤ x ∧ x ≤ c then
                sgnA (x - a) * sgnB (c - x) * ((binom b d : Int) * (binom (b - d) (c - x) : Int))
              else (0 : Int)) =
              sumRange intSemiring n (fun x =>
                intSemiring.mul
                  (if a + b - x ≤ b ∧ a + (b - (a + b - x)) = x then
                    sgnA (b - (a + b - x)) * (binom b (a + b - x) : Int) else (0 : Int))
                  (if d ≤ a + b - x ∧ x + (a + b - x - d) = c then
                    sgnB (a + b - x - d) * (binom (a + b - x) d : Int) else (0 : Int))) := by
            intro n
            induction n with
            | zero => rfl
            | succ r ih =>
              rw [sumRange, sumRange, ih]
              congr 1
              by_cases hax : a ≤ r ∧ r ≤ c
              · have h1 : a + b - r ≤ b ∧ a + (b - (a + b - r)) = r := by omega
                have h2 : d ≤ a + b - r ∧ r + (a + b - r - d) = c := by omega
                change (if a ≤ r ∧ r ≤ c then
                    sgnA (r - a) * sgnB (c - r) * ((binom b d : Int) * (binom (b - d) (c - r) : Int)) else (0 : Int)) =
                  (if a + b - r ≤ b ∧ a + (b - (a + b - r)) = r then
                    sgnA (b - (a + b - r)) * (binom b (a + b - r) : Int) else (0 : Int)) *
                  (if d ≤ a + b - r ∧ r + (a + b - r - d) = c then
                    sgnB (a + b - r - d) * (binom (a + b - r) d : Int) else (0 : Int))
                rw [if_pos hax, if_pos h1, if_pos h2]
                have hb1 : b - (a + b - r) = r - a := by omega
                have hb2 : a + b - r - d = c - r := by omega
                have hbm := binom_symm_mul b (a + b - r) d (by omega) (by omega)
                rw [hb1, hb2]
                have hmul : (sgnA (r - a) * (binom b (a + b - r) : Int)) *
                    (sgnB (c - r) * (binom (a + b - r) d : Int)) =
                    sgnA (r - a) * sgnB (c - r) * ((binom b (a + b - r) * binom (a + b - r) d : Nat) : Int) := by
                  rw [Int.natCast_mul]
                  calc (sgnA (r - a) * (binom b (a + b - r) : Int)) * (sgnB (c - r) * (binom (a + b - r) d : Int))
                      = sgnA (r - a) * ((binom b (a + b - r) : Int) * (sgnB (c - r) * (binom (a + b - r) d : Int))) := Int.mul_assoc _ _ _
                    _ = sgnA (r - a) * (sgnB (c - r) * ((binom b (a + b - r) : Int) * (binom (a + b - r) d : Int))) := by
                        congr 1; rw [← Int.mul_assoc, Int.mul_comm (binom b (a + b - r) : Int), Int.mul_assoc]
                    _ = sgnA (r - a) * sgnB (c - r) * ((binom b (a + b - r) : Int) * (binom (a + b - r) d : Int)) := (Int.mul_assoc _ _ _).symm
                rw [hmul, hbm, hb2, Int.natCast_mul]
              · simp only [hax, ↓reduceIte, intSemiring]
                by_cases h1 : a + b - r ≤ b ∧ a + (b - (a + b - r)) = r
                · rw [if_pos h1]
                  have h2 : ¬ (d ≤ a + b - r ∧ r + (a + b - r - d) = c) := by omega
                  rw [if_neg h2]
                  exact (Int.mul_zero _).symm
                · rw [if_neg h1]
                  exact (Int.zero_mul _).symm
          rw [← hlhs_split (a + b + 1)]
          -- Now relate `∑_{x=0}^{a+b} (if a ≤ x ≤ c then f (c - x) else 0)` to `∑_{k=0}^{c-a} f k`
          have hreindex : ∀ m (g : Nat → Int), m ≤ c →
              sumRange intSemiring (a + m + 1) (fun x => if a ≤ x ∧ x ≤ a + m then g (a + m - x) else (0 : Int)) =
              sumRange intSemiring (m + 1) g := by
            intro m
            induction m with
            | zero =>
              intro g _
              refine (sumRange_int_single (a + 1) a (Nat.lt_succ_self a) _ ?_).trans ?_
              · intro k _ hne; simp [show ¬ (a ≤ k ∧ k ≤ a) by omega]
              · simp [sumRange, intSemiring]
            | succ m' ihm =>
              intro g _
              refine Eq.trans ?_ (sumRange_int_succ_shift (m' + 1) g).symm
              rw [sumRange]
              have hlast : (if a ≤ a + m' + 1 ∧ a + m' + 1 ≤ a + m' + 1 then g (a + m' + 1 - (a + m' + 1)) else (0 : Int)) = g 0 := by
                rw [if_pos ⟨by omega, Nat.le_refl _⟩, Nat.sub_self]
              change Int.add (sumRange intSemiring (a + m' + 1) _) (if a ≤ a + m' + 1 ∧ a + m' + 1 ≤ a + m' + 1 then g (a + m' + 1 - (a + m' + 1)) else (0 : Int)) = Int.add (g 0) _
              rw [hlast]
              refine (Int.add_comm (sumRange intSemiring (a + m' + 1) _) (g 0)).trans ?_
              congr 1
              have hstep := ihm (fun k => g (k + 1)) (by omega)
              have hfun : sumRange intSemiring (a + m' + 1)
                  (fun x => if a ≤ x ∧ x ≤ a + (m' + 1) then g (a + (m' + 1) - x) else (0 : Int)) =
                  sumRange intSemiring (a + m' + 1)
                  (fun x => if a ≤ x ∧ x ≤ a + m' then g (a + m' - x + 1) else (0 : Int)) := by
                exact sumRange_int_congr (a + m' + 1) _ _ (fun x hx => by
                  by_cases hax : a ≤ x
                  · have h1 : x ≤ a + (m' + 1) := by omega
                    have h2 : x ≤ a + m' := by omega
                    have h3 : a + (m' + 1) - x = a + m' - x + 1 := by omega
                    simp only [hax, h1, h2, h3, and_self, ↓reduceIte]
                  · simp only [hax, false_and, ↓reduceIte])
              exact hfun.trans hstep
          have htrunc : sumRange intSemiring (a + b + 1) (fun x =>
              if a ≤ x ∧ x ≤ c then
                sgnA (x - a) * sgnB (c - x) * ((binom b d : Int) * (binom (b - d) (c - x) : Int))
              else (0 : Int)) =
              sumRange intSemiring (c + 1) (fun x =>
                if a ≤ x ∧ x ≤ c then
                  sgnA (x - a) * sgnB (c - x) * ((binom b d : Int) * (binom (b - d) (c - x) : Int))
                else (0 : Int)) :=
            sumRange_int_trunc (c + 1) (a + b + 1) (by omega) _ (fun k hk _ => if_neg (by omega))
          rw [htrunc]
          have hc_eq : c = a + (b - d) := by omega
          refine (sumRange_int_congr (c + 1) _ (fun x => if a ≤ x ∧ x ≤ a + (b - d) then
              sgnA (b - (d + (a + (b - d) - x))) * sgnB (a + (b - d) - x) *
                ((binom b d : Int) * (binom (b - d) (a + (b - d) - x) : Int)) else (0 : Int)) (fun x _ => by
            by_cases hax : a ≤ x ∧ x ≤ c
            · have hax' : a ≤ x ∧ x ≤ a + (b - d) := by omega
              have h1 : x - a = b - (d + (a + (b - d) - x)) := by omega
              have h2 : c - x = a + (b - d) - x := by omega
              simp only [hax, hax', h1, h2]; rfl
            · have hax' : ¬ (a ≤ x ∧ x ≤ a + (b - d)) := by omega
              simp only [hax, hax', ↓reduceIte])).trans ?_
          rw [hc_eq]
          exact hreindex (b - d) (fun k => sgnA (b - (d + k)) * sgnB k * ((binom b d : Int) * (binom (b - d) k : Int))) (by omega)
        rw [hsum_eq']
        -- Now evaluate `∑_{k=0}^{b-d} sgnA(b - d - k) * sgnB(k) * C(b, d) * C(b - d, k)`
        by_cases hbd : b = d
        · subst hbd
          have hac : a = c := by omega
          subst hac
          simp only [Nat.sub_self, sumRange, intSemiring, binom_self, Nat.add_zero,
            Int.natCast_one, Int.mul_one, ↓reduceIte]
          have h := hsgn b b b (Nat.le_refl b) (Nat.le_refl b)
          simpa [Nat.sub_self, hc0] using h
        · have hne_pq : (a, b) ≠ (c, d) := fun h => hbd (congrArg Prod.snd h)
          rw [if_neg hne_pq]
          have hterm_eq : sumRange intSemiring (b - d + 1) (fun k =>
              sgnA (b - (d + k)) * sgnB k * ((binom b d : Int) * (binom (b - d) k : Int))) =
              sumRange intSemiring (b - d + 1) (fun k =>
                (c0 (b - d) * (binom b d : Int)) * ((binom (b - d) k : Int) * (-1 : Int) ^ k)) := by
            refine sumRange_int_congr (b - d + 1) _ _ (fun k hk => ?_)
            have h1 := hsgn b (d + k) d (by omega) (by omega)
            have h2 : d + k - d = k := by omega
            rw [h2] at h1
            rw [h1]
            rw [Int.mul_assoc, Int.mul_comm ((-1 : Int) ^ k), Int.mul_assoc, ← Int.mul_assoc (c0 (b - d))]
          refine hterm_eq.trans ((sumRange_int_mul_left (b - d + 1) (c0 (b - d) * (binom b d : Int))
            (fun k => (binom (b - d) k : Int) * (-1 : Int) ^ k)).trans ?_)
          rw [alt_binom_sum]
          have hbd0 : b - d ≠ 0 := by omega
          simp only [hbd0, ↓reduceIte]; exact Int.mul_zero _
      · have hne_pq : (a, b) ≠ (c, d) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hcd ⟨rfl, Nat.le_refl b⟩
        rw [if_neg hne_pq]
        exact sumRange_int_zero (a + b + 1) _ (fun x _ => by
          by_cases h1 : a + b - x ≤ b ∧ a + (b - (a + b - x)) = x
          · have h2 : ¬ (d ≤ a + b - x ∧ x + (a + b - x - d) = c) := by omega
            simp only [h1, h2, ↓reduceIte, intSemiring]; exact Int.mul_zero _
          · simp only [h1, ↓reduceIte, intSemiring]; exact Int.zero_mul _)
  have hsh_eq : tensorShearLeft intSemiring =
      fun x y => if y.2 ≤ x.2 ∧ x.1 + (x.2 - y.2) = y.1 then (1 : Int) * (binom x.2 y.2 : Int) else (0 : Int) := by
    funext x y
    simp only [tensorShearLeft, ofNatR_int, Int.one_mul]; rfl
  refine ⟨T, fun p q hgt => by
    simp only [T]
    have h : ¬ (q.2 ≤ p.2 ∧ p.1 + (p.2 - q.2) = q.1) := by omega
    rw [if_neg h]; rfl, ?_, ?_⟩
  · intro p q
    rw [hsh_eq]
    exact hcomp_helper (fun n => (-1 : Int) ^ n) (fun _ => 1) (fun n => (-1 : Int) ^ n) rfl
      (fun b j d hdj hjb => by
        rw [Int.mul_one]
        have h1 : (-1 : Int) ^ (b - j) * (-1 : Int) ^ (j - d) = (-1 : Int) ^ (b - d) := by
          rw [← Int.pow_add, show b - j + (j - d) = b - d by omega]
        have h2 : (-1 : Int) ^ (j - d) * (-1 : Int) ^ (j - d) = 1 := by
          induction (j - d) with
          | zero => rfl
          | succ k ihk =>
            rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm (-1 : Int) ((-1 : Int) ^ k * -1),
              Int.mul_assoc, show (-1 : Int) * -1 = 1 by rfl, Int.mul_one, ihk]
        calc (-1 : Int) ^ (b - j) = (-1 : Int) ^ (b - j) * ((-1 : Int) ^ (j - d) * (-1 : Int) ^ (j - d)) := by
              rw [h2, Int.mul_one]
          _ = ((-1 : Int) ^ (b - j) * (-1 : Int) ^ (j - d)) * (-1 : Int) ^ (j - d) := (Int.mul_assoc _ _ _).symm
          _ = (-1 : Int) ^ (b - d) * (-1 : Int) ^ (j - d) := by rw [h1]) p q
  · intro p q
    rw [hsh_eq]
    exact hcomp_helper (fun _ => 1) (fun n => (-1 : Int) ^ n) (fun _ => 1) rfl
      (fun _ _ _ _ _ => by rw [Int.one_mul]) p q

-- ============================================================================
-- Section 4: Concrete Nat[Z/2Z] Contrast
-- ============================================================================

private lemma nat_z2_contrast :
    (∃ S : Bool → Bool → Nat, IsZ2Antipode natSemiring S) ∧
    (∃ T : (Bool × Bool) → (Bool × Bool) → Nat, IsZ2ShearLeftInv natSemiring T) := by
  constructor
  · refine ⟨fun g h => if g = h then 1 else 0, fun g h => ?_⟩
    cases g <;> cases h <;> exact ⟨rfl, rfl⟩
  · refine ⟨z2ShearLeft natSemiring, fun p q => ?_, fun p q => ?_⟩
    · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl
    · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl

end OMA.S_mo_356829

-- ============================================================================
-- Main Theorem
-- ============================================================================

open OMA.S_mo_356829 in
theorem OMA.solution : type_of% @OMA.S_mo_356829.main := by
  have hnat_zsf : IsZeroSumFree natSemiring := fun a b h => Nat.eq_zero_of_add_eq_zero h
  have hnat_ne : natSemiring.one ≠ natSemiring.zero := Nat.one_ne_zero
  have hint_nzsf : ¬ IsZeroSumFree intSemiring := fun h => by
    have h1 := (h (1 : Int) (-1 : Int) rfl).1
    exact absurd h1 (show (1 : Int) ≠ 0 by decide)
  exact ⟨street_equiv,
    zerosumfree_obstruction,
    ⟨hnat_zsf, hnat_ne, (zerosumfree_obstruction natSemiring hnat_zsf hnat_ne).1,
     (zerosumfree_obstruction natSemiring hnat_zsf hnat_ne).2,
     hint_nzsf, int_tensor_antipode, int_tensor_shear_inv⟩,
    nat_z2_contrast⟩
