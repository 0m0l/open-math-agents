import OMAStatements.S_mo_130198
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_130198.main := by
  intro X Y _ _ _ _ T
  constructor
  · intro hinj
    rw [dense_iff_closure_eq]
    by_contra hne
    have hsub : closure (Set.range T) ⊆ Set.univ := Set.subset_univ _
    have hex : ∃ y : Y, y ∉ closure (Set.range T) := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hex
    let S : Submodule ℝ Y := (LinearMap.range T.toLinearMap).topologicalClosure
    have hS_coe : (S : Set Y) = closure (Set.range T) := rfl
    have hyS : y ∉ (S : Set Y) := by rwa [hS_coe]
    obtain ⟨f, u, hfu, hSu⟩ := geometric_hahn_banach_point_closed
      S.convex (LinearMap.range T.toLinearMap).isClosed_topologicalClosure hyS
    have hzero : ∀ b ∈ S, f b = 0 := by
      intro b hb
      by_contra hfb
      have hcb : ((u - 1) / f b) • b ∈ S := S.smul_mem _ hb
      have hlt := hSu _ hcb
      have hval : f (((u - 1) / f b) • b) = u - 1 := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfb]
      linarith
    have hcomp : f.comp T = (0 : StrongDual ℝ Y).comp T := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
      apply hzero (T x)
      exact subset_closure ⟨x, rfl⟩
    have hf0 : f = 0 := hinj hcomp
    have h0S : u < f 0 := hSu 0 S.zero_mem
    rw [hf0] at hfu h0S
    simp only [ContinuousLinearMap.zero_apply] at hfu h0S
    linarith
  · intro hdense φ ψ hEq
    have hT : DenseRange T := hdense
    exact ContinuousLinearMap.ext (fun y =>
      congrFun (hT.equalizer φ.continuous ψ.continuous
        (funext fun x => DFunLike.congr_fun hEq x)) y)
