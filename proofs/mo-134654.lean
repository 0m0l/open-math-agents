import OMAStatements.S_mo_134654
import Mathlib



universe v

open CategoryTheory OMA.S_mo_134654 in
theorem h12 : ∀ (E : TopCat.{v}ᵒᵖ ⥤ AddCommGrpCat.{v}) (X : TopCat.{v}) (x : X),
    (∃ e : E.obj (.op X) ≃+ (res E X x).ker × E.obj (.op pt), ∀ a, (e a).2 = res E X x a) ∧
    Subsingleton (res E pt PUnit.unit).ker := by
  intro E X x
  let c : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  have h1 : incl X x ≫ c = 𝟙 pt := by ext <;> rfl
  have h2 : incl pt PUnit.unit = 𝟙 pt := by ext <;> rfl
  let s := (E.map c.op).hom
  have hrs : ∀ y, res E X x (s y) = y := by
    intro y
    show (E.map (incl X x).op).hom ((E.map c.op).hom y) = y
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, h1, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hk : ∀ a, a - s (res E X x a) ∈ (res E X x).ker := by
    intro a
    rw [AddMonoidHom.mem_ker, map_sub, hrs, sub_self]
  let e : E.obj (.op X) ≃+ (res E X x).ker × E.obj (.op pt) :=
    { toFun := fun a => (⟨a - s (res E X x a), hk a⟩, res E X x a)
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun a => by simp
      right_inv := fun p => by
        obtain ⟨⟨k, hk'⟩, y⟩ := p
        rw [AddMonoidHom.mem_ker] at hk'
        ext
        · simp [hk', hrs]
        · simp [hk', hrs]
      map_add' := fun a b => by
        ext
        · simp only [map_add, AddSubgroup.coe_add, Prod.fst_add]
          abel
        · simp }
  refine ⟨⟨e, fun a => rfl⟩, ?_⟩
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [AddMonoidHom.mem_ker] at ha hb
  have hid : ∀ z, res E pt PUnit.unit z = z := by
    intro z
    show (E.map (incl pt PUnit.unit).op).hom z = z
    rw [h2, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hid] at ha hb
  subst ha hb
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_134654.main := h12
