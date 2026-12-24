import OMAStatements.S_mo_424624
import Mathlib.Algebra.Group.Action.End
import Mathlib.Tactic.Group

open OMA.S_mo_424624

theorem OMA.solution : type_of% @OMA.S_mo_424624.main := by
  intro N A _ _ T hN hcomm
  let conjugate (x : N) : T →* T :=
    { toFun := fun t =>
        ⟨x⁻¹ * t.val * x, by simpa only [inv_inv] using hN.conj_mem t.val t.property x⁻¹⟩
      map_one' := by
        apply Subtype.ext
        change x⁻¹ * 1 * x = 1
        simp
      map_mul' := by
        intro u v
        apply Subtype.ext
        change x⁻¹ * (u.val * v.val) * x = (x⁻¹ * u.val * x) * (x⁻¹ * v.val * x)
        group }
  let act : N →* Function.End (T →* A) :=
    { toFun := fun x ξ => ξ.comp (conjugate x)
      map_one' := by
        funext ξ
        apply MonoidHom.ext
        intro t
        change ξ (conjugate 1 t) = ξ t
        congr 1
        apply Subtype.ext
        change (1 : N)⁻¹ * t.val * 1 = t.val
        simp
      map_mul' := by
        intro x y
        funext ξ
        apply MonoidHom.ext
        intro t
        change ξ (conjugate (x * y) t) = ξ (conjugate y (conjugate x t))
        congr 1
        apply Subtype.ext
        change (x * y)⁻¹ * t.val * (x * y) = y⁻¹ * (x⁻¹ * t.val * x) * y
        group }
  have hker : T ≤ act.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    funext ξ
    apply MonoidHom.ext
    intro t
    change ξ (conjugate x t) = ξ t
    congr 1
    apply Subtype.ext
    change x⁻¹ * t.val * x = t.val
    have hc : t.val * x = x * t.val :=
      congrArg Subtype.val (hcomm t ⟨x, hx⟩)
    rw [mul_assoc, hc]
    simp
  refine ⟨MulAction.ofEndHom (QuotientGroup.lift T act hker), ?_⟩
  intro x ξ t
  rfl
