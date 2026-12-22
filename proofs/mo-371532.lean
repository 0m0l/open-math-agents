import OMAStatements.S_mo_371532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  have hepi : CategoryTheory.Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
    constructor
    intro Z g h _
    ext x
    exact congrArg (fun f => f x) (RingHom.ext_rat g.hom h.hom)
  refine ⟨?_, ?_⟩
  · apply CategoryTheory.ConcreteCategory.mono_of_injective
    exact Int.cast_injective
  · rintro ⟨hr⟩
    have : CategoryTheory.StrongMono (CommRingCat.ofHom (Int.castRingHom ℚ)) :=
      CategoryTheory.RegularMono.strongMono hr
    have : CategoryTheory.IsIso (CommRingCat.ofHom (Int.castRingHom ℚ)) :=
      CategoryTheory.isIso_of_epi_of_strongMono _
    let e := CategoryTheory.asIso (CommRingCat.ofHom (Int.castRingHom ℚ))
    have h3 : e.inv.hom ((2:ℚ) * (1/2)) = e.inv.hom 1 := by norm_num
    rw [map_mul, map_one, map_ofNat] at h3
    have h4 : (2:ℤ) * (e.inv.hom (1/2 : ℚ) : ℤ) = 1 := h3
    omega
