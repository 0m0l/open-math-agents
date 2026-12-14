import OMAStatements.S_mo_240379
import Mathlib

open CategoryTheory

universe u

theorem OMA.sesX (R : Type u) [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) :
    ∃ S : ShortComplex (ModuleCat.{u} R), S.ShortExact ∧
      S.X₁ = OMA.S_mo_240379.idealQuotient I J ∧ S.X₂ = ModuleCat.of R (R ⧸ I) ∧
      S.X₃ = ModuleCat.of R (R ⧸ J) := by
  let f : OMA.S_mo_240379.idealQuotient I J ⟶ ModuleCat.of R (R ⧸ I) :=
    ModuleCat.ofHom (((J.map (Ideal.Quotient.mk I)).subtype).restrictScalars R)
  let g : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R (R ⧸ J) :=
    ModuleCat.ofHom (Ideal.Quotient.factorₐ R hIJ).toLinearMap
  have hfg : f ≫ g = 0 := by
    ext x
    have hx : (x : R ⧸ I) ∈ RingHom.ker (Ideal.Quotient.factor hIJ) := by
      rw [Ideal.Quotient.factor_ker hIJ]; exact x.2
    exact hx
  refine ⟨ShortComplex.mk f g hfg, ?_, rfl, rfl, rfl⟩
  have hf : Function.Injective f := Subtype.val_injective
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hIJ
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective f).2 hf)
    ((ModuleCat.epi_iff_surjective g).2 hg)
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hy' : y ∈ RingHom.ker (Ideal.Quotient.factor hIJ) := hy
  rw [Ideal.Quotient.factor_ker hIJ] at hy'
  exact ⟨⟨y, hy'⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  obtain ⟨S, hS, h1, h2, h3⟩ := OMA.sesX R I J hIJ
  have e1 := hS.hasProjectiveDimensionLT_X₁ (n + 1)
  have e3 := hS.hasProjectiveDimensionLT_X₃ (n + 1)
  have e2 := hS.hasProjectiveDimensionLT_X₂ (n + 1)
  rw [h1, h2, h3] at e1 e2 e3
  exact ⟨fun a b => e1 a b, fun a b => e3 b a, fun a b => e2 a b⟩
