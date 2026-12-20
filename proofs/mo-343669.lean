import OMAStatements.S_mo_343669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343669.main := by
  intro R _ A _ _ L g _ _
  have hlie : ∀ x y : A 0, L.d 0 x = 0 → L.d 0 y = 0 → L.d 0 ⁅x, y⁆ = 0 := by
    intro x y hx hy
    have hb : ⁅x, y⁆ = L.bracket 0 0 x y := (L.bracket_zero x y).symm
    have hl := L.leibniz 0 0 x y
    change @id (A 1) (L.d 0 (L.bracket 0 0 x y)) =
      @id (A 1) (L.bracket 1 0 (L.d 0 x) y) +
        OMA.S_mo_343669.koszul R 0 1 • @id (A 1) (L.bracket 0 1 x (L.d 0 y)) at hl
    rw [hx, hy, map_zero, LinearMap.zero_apply, map_zero] at hl
    simp only [id, smul_zero, add_zero] at hl
    rw [hb]
    exact hl
  let Z : LieSubalgebra R (A 0) :=
    { LinearMap.ker (L.d 0) with
      lie_mem' := fun {x y} hx hy => hlie x y hx hy }
  have hZ : ∀ x : A 0, x ∈ Z ↔ L.d 0 x = 0 := fun x => Iff.rfl
  refine ⟨Z, hZ, ?_⟩
  refine ⟨{ toFun := fun f =>
              { toFun := fun x => (⟨f.val x, f.2 x⟩ : Z)
                map_add' := fun a b => Subtype.ext (map_add f.val a b)
                map_smul' := fun c a => Subtype.ext (map_smul f.val c a)
                map_lie' := fun {a b} => Subtype.ext (LieHom.map_lie f.val a b) }
            invFun := fun φ => ⟨Z.incl.comp φ, fun x => (φ x).2⟩
            left_inv := fun f => by ext x; rfl
            right_inv := fun φ => by ext x; rfl }, ?_⟩
  intro f x
  rfl
