-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2010_14600

-- 当前只读环境未提供 Lean 编译核验工具。

namespace OMA.Work

open OMA.S_arxiv_2010_14600

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem hessian_pair (K : E →L[ℝ] E) (β : ℝ) (x y : E) :
    inner ℝ (hessian K β x) y =
      inner ℝ (K x) (K y) + β * inner ℝ x y := by
  simp only [hessian, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]

theorem hessian_surjective (K : E →L[ℝ] E) (β : ℝ)
    (hβ : 0 < β) : Function.Surjective (hessian K β) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ).comp (hessian K β)
  have hB (x y : E) :
      B x y = inner ℝ (hessian K β x) y := by
    rfl
  have hc : IsCoercive B := by
    refine ⟨β, hβ, ?_⟩
    intro x
    rw [hB, hessian_pair, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖K x‖]
  let T : E ≃L[ℝ] E := hc.continuousLinearEquivOfBilin
  have hT (x : E) : T x = hessian K β x := by
    apply ext_inner_right ℝ
    intro y
    exact (hc.continuousLinearEquivOfBilin_apply x y).trans (hB x y)
  intro b
  obtain ⟨x, hx⟩ := T.surjective b
  exact ⟨x, (hT x).symm.trans hx⟩

theorem cost_add_of_equation (K : E →L[ℝ] E) (u : E) (β : ℝ)
    {z : E} (hz : hessian K β z = ContinuousLinearMap.adjoint K u)
    (v : E) :
    cost K u β (z + v) =
      cost K u β z + (‖K v‖ ^ 2 + β * ‖v‖ ^ 2) / 2 := by
  have hc :
      inner ℝ (K z - u) (K v) + β * inner ℝ z v = 0 := by
    have heq := congrArg (fun x : E => inner ℝ x v) hz
    rw [hessian_pair, ContinuousLinearMap.adjoint_inner_left] at heq
    rw [inner_sub_left]
    linarith only [heq]
  have hKv : K (z + v) - u = (K z - u) + K v := by
    rw [map_add]
    abel
  unfold cost
  rw [hKv, norm_add_sq_real (K z - u) (K v),
    norm_add_sq_real z v]
  linear_combination hc

theorem cost_gap (K : E →L[ℝ] E) (u : E) (β : ℝ)
    {z : E} (hz : hessian K β z = ContinuousLinearMap.adjoint K u)
    (w : E) :
    cost K u β w =
      cost K u β z +
        (‖K (w - z)‖ ^ 2 + β * ‖w - z‖ ^ 2) / 2 := by
  have h := cost_add_of_equation K u β hz (w - z)
  have hw : z + (w - z) = w := by
    abel
  rw [hw] at h
  exact h

theorem minimum_of_equation (K : E →L[ℝ] E) (u : E) (β : ℝ)
    (hβ : 0 < β) {z : E}
    (hz : hessian K β z = ContinuousLinearMap.adjoint K u) :
    ∀ w, cost K u β z ≤ cost K u β w := by
  intro w
  rw [cost_gap K u β hz w]
  have hs :
      0 ≤ ‖K (w - z)‖ ^ 2 + β * ‖w - z‖ ^ 2 :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg hβ.le (sq_nonneg _))
  linarith only [hs]

theorem eq_of_minimum (K : E →L[ℝ] E) (u : E) (β : ℝ)
    (hβ : 0 < β) {z w : E}
    (hz : hessian K β z = ContinuousLinearMap.adjoint K u)
    (hw : ∀ v, cost K u β w ≤ cost K u β v) :
    w = z := by
  classical
  have h := hw z
  rw [cost_gap K u β hz w] at h
  apply sub_eq_zero.mp
  by_contra hne
  have hn : 0 < ‖w - z‖ := norm_pos_iff.mpr hne
  have hq : 0 < β * ‖w - z‖ ^ 2 :=
    mul_pos hβ (pow_pos hn 2)
  have hk : 0 ≤ ‖K (w - z)‖ ^ 2 := sq_nonneg _
  linarith only [h, hq, hk]

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600.main := by
  intro E _ _ _ K u β hβ
  obtain ⟨z, hz⟩ :=
    OMA.Work.hessian_surjective K β hβ (ContinuousLinearMap.adjoint K u)
  have hmin := OMA.Work.minimum_of_equation K u β hβ hz
  refine ⟨⟨z, hmin, ?_⟩, ?_⟩
  · intro w hw
    exact OMA.Work.eq_of_minimum K u β hβ hz hw
  · intro w
    constructor
    · intro hw
      have he := OMA.Work.eq_of_minimum K u β hβ hz hw
      simpa only [he] using hz
    · intro hw
      exact OMA.Work.minimum_of_equation K u β hβ hw
