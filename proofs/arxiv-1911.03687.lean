import OMAStatements.S_arxiv_1911_03687
import Mathlib

open OMA.S_arxiv_1911_03687 Filter Topology
private def exampleNet : Network 1 2 where
  input := fun _ _ => 1
  output := fun i _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := by simp
  changes := by intro i h; have e := congrFun h 0; fin_cases i <;> norm_num at e
private lemma zeroField (x : State 1) : field exampleNet x = 0 := by
  ext j
  norm_num [field, Fin.sum_univ_two, flux, change, exampleNet, Pi.smul_apply]
private lemma stableNet (a : State 1) : IsStable exampleNet a := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro T hT u hu _ h t ht
  have hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivWithinAt u 0 (Set.Icc 0 T) s := fun s hs => zeroField (u s) ▸ (hu s hs).2
  have hf : ∀ s ∈ Set.Icc (0:ℝ) T, HasFDerivWithinAt u (0 : ℝ →L[ℝ] State 1) (Set.Icc 0 T) s := fun s hs => by simpa using (hd s hs).hasFDerivWithinAt
  have b := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf (C := 0) (by simp) (convex_Icc 0 T) (show 0 ∈ Set.Icc (0:ℝ) T from ⟨le_rfl,hT⟩) ht
  have e : u t = u 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using b) (norm_nonneg _)))
  rwa [e]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro H
  let a : State 1 := fun _ => 1
  obtain ⟨_, _, _, _, _, d, hd, ha⟩ := H 1 2 (by decide) (by decide) exampleNet a (by intro j; norm_num [a]) (zeroField a) (stableNet a)
  let x : State 1 := fun _ => 1 + d/2
  have diff : x - a = (d/2) • change exampleNet 0 := by ext j; norm_num [x,a,change,exampleNet]
  have hc : x ∈ positiveClass exampleNet a := ⟨by intro j; dsimp [x]; linarith, diff ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)⟩
  have hn : ‖x-a‖ < d := by
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ d/2 by linarith)).2 ?_) (by linarith)
    intro j; simp [x,a,Real.norm_eq_abs,abs_of_pos hd]
  have hf : IsForwardSolution exampleNet x (fun _ => x) := ⟨rfl, fun t _ => ⟨hc.1, by rw [zeroField]; exact hasDerivWithinAt_const _ _ _⟩⟩
  have e := tendsto_nhds_unique tendsto_const_nhds ((ha x hc hn).2 _ hf)
  have := congrFun e 0
  dsimp [x,a] at this
  linarith
