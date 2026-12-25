import OMAStatements.S_mo_368825
import Mathlib

open OMA.S_mo_368825

theorem OMA.solution : type_of% @OMA.S_mo_368825.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Obj Hom comp id A B u v hA hB
    exact ⟨hA (comp v u), hB (comp u v)⟩
  · intro k G V _ _ _ _
    let e : invSections k G V ≃ₗ[k] V :=
      { toFun := fun s => s.1 1
        invFun := fun v => ⟨fun _ => v, fun _ _ => rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨s, hs⟩ => Subtype.ext (funext fun g => by
          have := hs g 1; rw [mul_one] at this; exact this.symm)
        right_inv := fun _ => rfl }
    exact ⟨⟨e⟩, e.finrank_eq⟩
  · intro k V W _ _ _ _ _ _ _ aStar dimAlb dimPic0 h1O h0Omega hinj hV h1 h2 h3 hW
    have hdim : Module.finrank k V = Module.finrank k W := by omega
    have hbij : Function.Bijective aStar := by
      refine ⟨hinj, ?_⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker aStar
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hdim] at hrn
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)
    exact ⟨hbij, ⟨LinearEquiv.ofBijective aStar hbij⟩⟩
  · intro k V W _ _ _ _ _ _ _ aStar hlt hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker aStar
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    omega
  · intro g1 g2; exact ⟨by ring, by ring⟩
  · refine ⟨by norm_num, ?_⟩
    intro k V W _ _ _ _ _ _ _ f hV hW hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hV, hW] at hrn
    omega
