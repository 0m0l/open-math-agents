import OMAStatements.S_mo_332743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332743.main := by
  refine ⟨inferInstance, inferInstance, fun M => ?_, ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), fun P hP _ f hf => ?_⟩⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    exact le_sSup (show Submodule.span ℤ {x} ∈ {N : Submodule ℤ M | N.FG} from
      Submodule.fg_span_singleton x) (Submodule.mem_span_singleton_self x)
  · have hs : Function.Surjective f := (ModuleCat.epi_iff_surjective f).mp hf
    have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.of_surjective f.hom hs
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
    exact (not_finite ℕ)
