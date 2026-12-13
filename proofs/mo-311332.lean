import OMAStatements.S_mo_311332
import Mathlib

open CategoryTheory Opposite Limits SSet OMA.S_mo_311332

theorem OMA.solution : type_of% @OMA.S_mo_311332.main := by
  intro P
  let G' : SSet := ∐ (fun g : P.G => SSet.stdSimplex.obj (P.dim g))
  let L : SSet := ∐ (fun r : P.R => SSet.stdSimplex.obj (P.arity r))
  let f1 : L ⟶ G' := Sigma.desc (fun r => SSet.stdSimplex.map (P.lmap r) ≫
    Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) (P.left r))
  let f2 : L ⟶ G' := Sigma.desc (fun r => SSet.stdSimplex.map (P.rmap r) ≫
    Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) (P.right r))
  let π : G' ⟶ coequalizer f1 f2 := coequalizer.π f1 f2
  let a : Assignment P (coequalizer f1 f2) := fun g =>
    SSet.yonedaEquiv (Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) g ≫ π)
  have hcomp : ∀ r, SSet.stdSimplex.map (P.lmap r) ≫
      Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) (P.left r) ≫ π =
      SSet.stdSimplex.map (P.rmap r) ≫
      Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) (P.right r) ≫ π := by
    intro r
    have h := coequalizer.condition f1 f2
    have h' := congrArg (fun φ => Sigma.ι (fun r : P.R => SSet.stdSimplex.obj (P.arity r)) r ≫ φ) h
    simp only [f1, f2, ← Category.assoc, Sigma.ι_desc] at h'
    simpa [Category.assoc] using h'
  refine ⟨coequalizer f1 f2, a, ?_, ?_⟩
  · intro r
    simp only [a, yonedaEquiv_naturality]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    simpa [Category.assoc] using hcomp r
  · intro Y b hb
    let F : G' ⟶ Y := Sigma.desc (fun g => SSet.yonedaEquiv.symm (b g))
    have hF : f1 ≫ F = f2 ≫ F := by
      apply Sigma.hom_ext
      intro r
      simp only [f1, f2, F, ← Category.assoc, Sigma.ι_desc]
      simp only [Category.assoc, Sigma.ι_desc, yonedaEquiv_symm_naturality_left]
      rw [hb r]
    refine ⟨coequalizer.desc F hF, fun g => ?_, fun f' hf' => ?_⟩
    · show (coequalizer.desc F hF).app _ (SSet.yonedaEquiv (Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) g ≫ π)) = b g
      rw [← yonedaEquiv_comp, Category.assoc]
      simp [π, F]
    · apply coequalizer.hom_ext
      apply Sigma.hom_ext
      intro g
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, yonedaEquiv_comp, ← Category.assoc, yonedaEquiv_comp]
      show f'.app _ (a g) = (coequalizer.desc F hF).app _ (a g)
      rw [hf' g]
      show b g = (coequalizer.desc F hF).app _ (SSet.yonedaEquiv (Sigma.ι (fun g : P.G => SSet.stdSimplex.obj (P.dim g)) g ≫ π))
      rw [← yonedaEquiv_comp, Category.assoc]
      simp [π, F]
