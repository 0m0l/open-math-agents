import OMAStatements.S_mo_482400
import Mathlib.LinearAlgebra.Projection

open OMA.S_mo_482400

theorem OMA.solution : type_of% @OMA.S_mo_482400.main := by
  intro V _ _ _ _ c hc W W' hcompl hswap hswap' π hπW hπW' V_R
  have hker (x : V) (hx : π x = 0) : x ∈ W := by
    obtain ⟨a, b, hab, _⟩ := Submodule.existsUnique_add_of_isCompl hcompl x
    have hb : b = 0 := by
      calc
        b = π ((a : V) + (b : V)) := by rw [map_add, hπW a a.property, hπW' b, zero_add]
        _ = 0 := hab ▸ hx
    rw [← hab, hb, Submodule.coe_zero, add_zero]
    exact a.property
  let f : V_R →ₗ[ℝ] W' := π.comp V_R.subtype
  let g : W' → V_R := fun w =>
    ⟨(w : V) + c w, by
      change c ((w : V) + c w) = (w : V) + c w
      rw [map_add, hc, add_comm]⟩
  have hfg (w : W') : f (g w) = w := by
    change π ((w : V) + c w) = w
    rw [map_add, hπW' w, hπW _ (hswap' w w.property), add_zero]
  have hf : Function.Injective f := by
    intro a b hab
    have hz : π ((a : V) - (b : V)) = 0 := by
      change π (a : V) = π (b : V) at hab
      rw [map_sub, hab, sub_self]
    have hw := hker _ hz
    have ha : c (a : V) = (a : V) := a.property
    have hb : c (b : V) = (b : V) := b.property
    have hw' := hswap _ hw
    rw [map_sub, ha, hb] at hw'
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hcompl.disjoint _ hw hw'))
  let e : V_R ≃ₗ[ℝ] W' :=
    { toLinearMap := f
      invFun := g
      left_inv := fun a => hf (hfg (f a))
      right_inv := hfg }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro Λ
    exact ⟨Submodule.Quotient.equiv Λ _ (e.restrictScalars ℤ) rfl⟩
  · intro v
    let a := g (π v)
    have ha : π (a : V) = π v := hfg (π v)
    let b : W := ⟨v - (a : V), hker _ (by rw [map_sub, ha, sub_self])⟩
    have hv : v = (a : V) + (b : V) := by
      change v = (a : V) + (v - (a : V))
      abel
    refine ⟨(a, b), hv, ?_⟩
    rintro ⟨r, s⟩ hrs
    change v = (r : V) + (s : V) at hrs
    have hra : r = a := hf (by
      change π (r : V) = π (a : V)
      rw [ha, hrs, map_add, hπW s s.property, add_zero])
    subst r
    exact Prod.ext rfl (Subtype.ext (add_left_cancel (hrs.symm.trans hv)))
