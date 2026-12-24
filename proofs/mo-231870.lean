import OMAStatements.S_mo_231870
open Filter OMA.S_mo_231870
open scoped Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_231870.main := by
  intro I E H _ _ _ j D dense skew
  constructor
  · intro x
    rw [inner_sub_left, sum_inner, real_inner_self_eq_norm_sq]
    simp_rw [fun i => skew i (D i x) x, real_inner_self_eq_norm_sq]
    rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  · intro x v hv
    have weak (u : I → H) (hu : LimitGraph j D x u) (i : I) (y : E) :
        ⟪u i,j y⟫ = -⟪x,j (D i y)⟫ := by
      obtain ⟨f,hf,hd⟩ := hu
      have left := (hd i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := j y))
      have right := (hf.inner (𝕜 := ℝ) (tendsto_const_nhds (x := j (D i y)))).neg
      exact tendsto_nhds_unique left
        (right.congr' (Eventually.of_forall fun n => (skew i (f n) y).symm))
    refine ⟨weak v hv, ?_⟩
    intro w hw
    funext i
    have h : (fun y : H => ⟪v i,y⟫) = (fun y : H => ⟪w i,y⟫) :=
      dense.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
        (funext fun y => (weak v hv i y).trans (weak w hw i y).symm)
    have z := congrFun h (v i-w i)
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_left, z, sub_self]))
