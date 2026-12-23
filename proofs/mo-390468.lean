import OMAStatements.S_mo_390468
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Proof of `OMA.S_mo_390468.main` (MathOverflow 390468).
Credit: @yhay81
-/

open OMA.S_mo_390468

theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ hZ₁ hZ₂ θ
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, h⟩
    apply Prod.ext
    · exact ((hZ₁ z.2).comm g).symm
    · exact (((Subgroup.center H).inv_mem (hZ₂ (θ z).2)).comm h).symm
  · rw [injective_iff_map_eq_one]
    intro g hg
    change QuotientGroup.mk (g, (1 : H)) = 1 at hg
    rw [QuotientGroup.eq_one_iff] at hg
    obtain ⟨z, hz⟩ := hg
    have hg_eq : g = z.1 := congrArg Prod.fst hz
    have h1_eq : (1 : H) = (θ z).1⁻¹ := congrArg Prod.snd hz
    have hθz : θ z = 1 := Subtype.ext (inv_eq_one.mp h1_eq.symm)
    have hz1 : z = 1 := θ.injective (hθz.trans (map_one θ).symm)
    rw [hg_eq, hz1]; rfl
  · rw [injective_iff_map_eq_one]
    intro h hh
    change QuotientGroup.mk ((1 : G), h) = 1 at hh
    rw [QuotientGroup.eq_one_iff] at hh
    obtain ⟨z, hz⟩ := hh
    have h1_eq : (1 : G) = z.1 := congrArg Prod.fst hz
    have hh_eq : h = (θ z).1⁻¹ := congrArg Prod.snd hz
    have hz1 : z = 1 := Subtype.ext h1_eq.symm
    rw [hh_eq, hz1, map_one]; simp
  · intro g h
    change QuotientGroup.mk (g, (1 : H)) * QuotientGroup.mk ((1 : G), h) =
      QuotientGroup.mk ((1 : G), h) * QuotientGroup.mk (g, (1 : H))
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    ext <;> simp
