import OMAStatements.S_mo_365429
import Mathlib

-- Problem: mo-365429
-- Upstream: https://mathoverflow.net/questions/365429
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_365429

open OMA.S_mo_365429

theorem lifting (A : Type) [AddCommGroup A] (h : IsWhitehead A)
    (n : ℕ) (hn : 0 < n) (f : A →+ ZMod n) :
    ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  let d := (Int.castAddHom (ZMod n)).comp (AddMonoidHom.snd A ℤ) -
    f.comp (AddMonoidHom.fst A ℤ)
  let E := d.ker
  have mem (a : A) (z : ℤ) : (a, z) ∈ E ↔ (z : ZMod n) = f a := by
    change (z : ZMod n) - f a = 0 ↔ _
    exact sub_eq_zero
  let i : ℤ →+ E :=
    { toFun := fun k => ⟨(0, (n : ℤ) * k), (mem _ _).mpr (by simp)⟩
      map_zero' := by apply Subtype.ext; change ((0 : A), (n : ℤ) * 0) = (0, 0); simp
      map_add' := by
        intro x y
        apply Subtype.ext
        change ((0 : A), (n : ℤ) * (x + y)) = (0 + 0, (n : ℤ) * x + n * y)
        simp [mul_add] }
  let p := (AddMonoidHom.fst A ℤ).comp E.subtype
  have hi : Function.Injective i := by
    intro x y e
    exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
      (congrArg (fun t : E => t.val.2) e)
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f a)
    exact ⟨⟨(a, z), (mem a z).mpr hz⟩, rfl⟩
  have he : i.range = p.ker := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rfl
    · rcases x with ⟨⟨a, z⟩, hz⟩
      change a = 0 → _
      intro ha
      subst a
      have ez := (mem 0 z).mp hz
      rw [map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at ez
      obtain ⟨k, hk⟩ := ez
      exact ⟨k, Subtype.ext (Prod.ext rfl hk.symm)⟩
  obtain ⟨s, hs⟩ := h E i p hi hp he
  refine ⟨((AddMonoidHom.snd A ℤ).comp E.subtype).comp s, fun a => ?_⟩
  have ha : (s a).val.1 = a := DFunLike.congr_fun hs a
  exact ((mem _ _).mp (s a).property).trans (congrArg f ha)

end OMA.Aux_mo_365429

theorem OMA.solution : type_of% @OMA.S_mo_365429.main := by
  refine ⟨?_, OMA.Aux_mo_365429.lifting, ?_⟩
  · intro I E _ i p _ hp _
    choose v hv using fun j : I => hp (Finsupp.single j 1)
    let b : I → ℤ →+ E := fun j =>
      { toFun := fun k => k • v j
        map_zero' := zero_zsmul _
        map_add' := fun x y => add_zsmul _ _ _ }
    refine ⟨Finsupp.liftAddHom b, Finsupp.addHom_ext fun j k => ?_⟩
    rw [AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply_single]
    change p (k • v j) = Finsupp.single j k
    rw [map_zsmul, hv]
    simp
  · intro n hn
    constructor
    · intro h
      obtain ⟨g, hg⟩ := OMA.Aux_mo_365429.lifting _ h n hn (AddMonoidHom.id _)
      have e : (n : ℤ) * g 1 = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
      have ez := (mul_eq_zero.mp e).resolve_left (by omega)
      apply ZMod.one_eq_zero_iff.mp
      simpa [ez] using (hg 1).symm
    · rintro rfl E _ i p _ _ _
      exact ⟨0, by ext x; exact Subsingleton.elim _ _⟩
