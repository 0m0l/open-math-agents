import OMAStatements.S_mo_64490
import Mathlib

open CategoryTheory Opposite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64490.main) := by
  intro h
  let G := Multiplicative (ZMod 2)
  let x : SingleObj G := SingleObj.star G
  let g : x ⟶ x := (Multiplicative.ofAdd (1 : ZMod 2) : G)
  have hcomm : ∀ u v : x ⟶ x, u ≫ v = v ≫ u := by
    intro u v
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    exact mul_comm (G := G) _ _
  have hpb : ∀ (S : Sieve x) (y : x ⟶ x), S.pullback y = S := by
    intro S y
    ext Z u
    rcases Z with ⟨⟩
    rw [Sieve.pullback_apply]
    constructor
    · intro hu
      let w : x ⟶ x := ((y : G)⁻¹ : G)
      have h2 : S.arrows (w ≫ u ≫ y) := S.downward_closed hu w
      have e : w ≫ u ≫ y = u := by
        have hwy : w ≫ y = 𝟙 x := by
          rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
          exact @mul_inv_cancel G _ y
        rw [hcomm u y, ← Category.assoc, hwy]
        exact Category.id_comp u
      rwa [e] at h2
    · intro hu
      have h2 := S.downward_closed hu y
      rwa [hcomm] at h2
  have hne : (𝟙 (yoneda.obj x)) ≠ yoneda.map g := by
    intro he
    have := congrArg (fun t => t.app (op x) (𝟙 x)) he
    simp at this
    rw [SingleObj.id_as_one] at this
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) this
  obtain ⟨s, hs⟩ := h (SingleObj G) (yoneda.obj x) (yoneda.obj x) (𝟙 _) (yoneda.map g) hne
  apply hs
  have key : ∀ y : x ⟶ x, s.app (op x) y = s.app (op x) (𝟙 x) := by
    intro y
    have e1 := NatTrans.naturality_apply s y.op (𝟙 x)
    have e2 : (ConcreteCategory.hom ((yoneda.obj x).map y.op)) (𝟙 x) = y :=
      show y ≫ 𝟙 x = y from Category.comp_id y
    rw [e2] at e1
    rw [e1]
    exact hpb _ y
  ext Z y
  rcases Z with ⟨⟨⟩⟩
  change (ConcreteCategory.hom ((𝟙 (yoneda.obj x) ≫ s).app (op x))) y =
    (ConcreteCategory.hom ((yoneda.map g ≫ s).app (op x))) y
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, key]
  exact (key _).symm
