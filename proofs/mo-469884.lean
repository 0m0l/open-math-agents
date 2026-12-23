import OMAStatements.S_mo_469884

-- Problem: Finite dimensionality of Galois cohomology
-- Upstream: statements/mo-469884.lean (declaration OMA.S_mo_469884.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_469884
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_469884.main := by
  intro k _ G _ _ A _ n
  haveI : Module.Finite k ((Fin n → G) → A) := inferInstance
  haveI : Module.Finite k ((groupCohomology.inhomogeneousCochains A).X n) := by
    show Module.Finite k ((Fin n → G) → A)
    infer_instance
  have hfin : Module.Finite k (groupCohomology.cocycles A n) :=
    Module.Finite.of_injective (groupCohomology.iCocycles A n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have hepi : Epi (groupCohomology.π A n) :=
    inferInstanceAs (Epi ((groupCohomology.inhomogeneousCochains A).homologyπ n))
  have hsurj : Function.Surjective (groupCohomology.π A n).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  exact Module.Finite.of_surjective (groupCohomology.π A n).hom hsurj
