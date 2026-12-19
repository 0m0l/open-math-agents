import OMAStatements.S_mo_50156

open scoped BigOperators

namespace OMA.S_mo_50156

private def sumLin : Vec →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private lemma finrank_ker_sumLin : Module.finrank ℝ (LinearMap.ker sumLin) = 2 := by
  have hsurj : Function.Surjective sumLin := fun r =>
    ⟨fun i => if i = 0 then r else 0, by simp [sumLin]⟩
  have hrange : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

private lemma isCompact_testBall (W : Submodule ℝ Vec) : IsCompact (testBall W) := by
  have hclosed_W : IsClosed (W : Set Vec) := Submodule.closed_of_finiteDimensional W
  have hclosed_ball : IsClosed {y : Vec | ∑ j, |y j| ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed : IsClosed (testBall W) := hclosed_W.inter hclosed_ball
  have hsub : testBall W ⊆ Metric.closedBall (0 : Vec) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : |y i| ≤ ∑ j, |y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
    exact (Real.norm_eq_abs (y i)).symm ▸ hi.trans hy.2
  exact (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset hclosed hsub

end OMA.S_mo_50156

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro hmain
  obtain ⟨W, hW, hnorm⟩ := hmain (LinearMap.ker OMA.S_mo_50156.sumLin) OMA.S_mo_50156.finrank_ker_sumLin
  have hnotall : ∃ j : Fin 3, Pi.single j (1 : ℝ) ∉ W := by
    by_contra! hall
    have htop : (⊤ : Submodule ℝ OMA.S_mo_50156.Vec) ≤ W := by
      intro v _
      have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) + v 2 • Pi.single 2 (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hv]
      exact W.add_mem (W.add_mem (W.smul_mem _ (hall 0)) (W.smul_mem _ (hall 1)))
        (W.smul_mem _ (hall 2))
    have hWtop : W = ⊤ := top_unique htop
    rw [hWtop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  obtain ⟨j, hjW⟩ := hnotall
  let x : OMA.S_mo_50156.Vec := fun i => if i = j then 2 else -1
  have hxV : x ∈ LinearMap.ker OMA.S_mo_50156.sumLin := by
    fin_cases j <;> simp [OMA.S_mo_50156.sumLin, x] <;> norm_num
  have hxnorm : ‖x‖ = 2 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases j <;> fin_cases i <;> simp [x]
    · have hxj : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
      have hxj2 : ‖x j‖ = 2 := by simp [x]
      linarith
  have hne : (OMA.S_mo_50156.testBall W).Nonempty :=
    ⟨0, W.zero_mem, by simp⟩
  have hcont : Continuous (OMA.S_mo_50156.pairing x) := by
    unfold OMA.S_mo_50156.pairing
    fun_prop
  obtain ⟨y, hyW, hymax⟩ :=
    (OMA.S_mo_50156.isCompact_testBall W).exists_isMaxOn hne hcont.continuousOn
  have hsup : sSup (OMA.S_mo_50156.pairing x '' OMA.S_mo_50156.testBall W) =
      OMA.S_mo_50156.pairing x y := by
    refine IsGreatest.csSup_eq ⟨⟨y, hyW, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hymax hz
  have heq := hnorm x hxV
  rw [hxnorm, hsup] at heq
  have hy_eq : y = Pi.single j (1 : ℝ) := by
    have hsum : ∑ i, |y i| ≤ 1 := hyW.2
    have hpair : OMA.S_mo_50156.pairing x y = 2 := heq.symm
    fin_cases j <;>
      simp [OMA.S_mo_50156.pairing, Fin.sum_univ_three, x] at hpair hsum <;>
      ext i <;> fin_cases i <;> simp <;>
      linarith [le_abs_self (y 0), neg_le_abs (y 0),
                le_abs_self (y 1), neg_le_abs (y 1),
                le_abs_self (y 2), neg_le_abs (y 2)]
  exact hjW (hy_eq ▸ hyW.1)
