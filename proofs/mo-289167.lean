import OMAStatements.S_mo_289167
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_289167.main := by
  intro R _ _ _ _ ⟨e⟩
  have : Balanced (TopModuleCat R) := e.functor.balanced_of_preserves
  let X : TopModuleCat R := TopModuleCat.of R R
  let Y : TopModuleCat R := (TopModuleCat.indiscrete R).obj (ModuleCat.of R R)
  let f : X ⟶ Y := ConcreteCategory.ofHom (C := TopModuleCat R) (X := X) (Y := Y)
    ⟨LinearMap.id, by rw [continuous_iff_coinduced_le]; exact le_top⟩
  have : Mono f := ConcreteCategory.mono_of_injective f (fun a b h => h)
  have : Epi f := ConcreteCategory.epi_of_surjective f (fun a => ⟨a, rfl⟩)
  have : IsIso f := isIso_of_mono_of_epi f
  have hg : ∀ x : R, (inv f).hom x = x := by
    intro x
    have := congrArg (fun h => TopModuleCat.Hom.hom h x) (IsIso.inv_hom_id f)
    exact this
  have hc : Continuous (fun x : Y => ((inv f).hom x : R)) := (inv f).hom.continuous
  have ho : IsOpen ((fun x : Y => ((inv f).hom x : R)) ⁻¹' {0}) := hc.isOpen_preimage _ (isOpen_discrete _)
  have he : ((fun x : Y => ((inv f).hom x : R)) ⁻¹' {0}) = ({0} : Set R) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; rw [hg x]; exact Iff.rfl
  rw [he] at ho
  change @IsOpen R ⊤ ({0} : Set R) at ho
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · exact absurd (h ▸ Set.mem_singleton (0 : R)) (Set.notMem_empty _)
  · have : (1 : R) ∈ ({0} : Set R) := h ▸ Set.mem_univ _
    exact one_ne_zero (Set.mem_singleton_iff.1 this)
