import OMAStatements.S_mo_240379
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] (R ⧸ I) :=
    ((J.map (Ideal.Quotient.mk I)).subtype).restrictScalars R
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.mapQ I J LinearMap.id hIJ
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun r => rfl
  have hex : Function.Exact f g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hg, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      exact ⟨⟨_, (Ideal.mem_quotient_iff_mem hIJ).2 hr⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxr⟩
      have hx' : x = Ideal.Quotient.mk I r := hxr
      subst hx'
      exact (Ideal.mem_quotient_iff_mem hIJ).1 hx
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I r, rfl⟩
  have hS : (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex Subtype.val_injective hsurj
  exact ⟨fun h2 h3 => hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3,
    fun h2 h1 => hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2,
    fun h1 h3 => hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3⟩
