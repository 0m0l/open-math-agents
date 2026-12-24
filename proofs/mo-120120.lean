import OMAStatements.S_mo_120120
import Mathlib
open Function OMA.S_mo_120120
theorem OMA.solution : type_of% @OMA.S_mo_120120.main := by
  intro X G _ _ _ _ _ φ
  have sep (z : X → G) (hz : ∀ χ : PontryaginDual (X → G), χ z = 1) : z = 1 := by
    funext i; by_contra hi
    obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := Additive.ofMul (z i))).2 hi
    exact hψ (congrArg Subtype.val (hz ⟨⟨⟨fun z => ⟨ψ (.ofMul (z i)), mem_sphere_zero_iff_norm.2 (ψ.norm_apply _)⟩, Subtype.ext ψ.map_zero_eq_one⟩, fun _ _ => Subtype.ext (ψ.map_add_eq_mul _ _)⟩, (continuous_of_discreteTopology (f := fun g : G => (⟨ψ (.ofMul g), mem_sphere_zero_iff_norm.2 (ψ.norm_apply _)⟩ : Circle))).comp (continuous_apply i)⟩))
  constructor
  · intro h x hx hχ
    exact h hx (by simp) (by simpa using sep (φ x) fun ψ => hχ _ ⟨ψ, rfl⟩)
  · intro h x hx y hy hxy
    exact div_eq_one.1 (h _ ((hx.union hy).subset (mulSupport_div x y)) (by rintro _ ⟨ψ, rfl⟩; simp [hxy]))
