import OMAStatements.S_arxiv_2207_10072
import Mathlib

-- Credit: @pankajarm
open scoped Gradient InnerProductSpace ContDiff

theorem OMA.S_arxiv_2207_10072.fderiv_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x w : E) :
    fderiv ℝ f x w = ⟪∇ f x, w⟫_ℝ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072.main := by
  intro E _ _ _ f x₀ U hU hx₀ hf _ hne hli
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨ε / 2, by positivity, hsub, ?_⟩
  set g : E → E := fun x => ∇ f x with hgdef
  have hg : ContDiffOn ℝ ∞ g U := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn h1
  set S := {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀}
  have hSU : S ⊆ U := fun x hx => hsub hx.1
  refine ⟨fun x => (x - x₀) - (⟪x - x₀, g x⟫_ℝ / ⟪g x, g x⟫_ℝ) • g x, ?_, ?_⟩
  · have hgS := hg.mono hSU
    have hd : ContDiffOn ℝ ∞ (fun x : E => x - x₀) S := contDiffOn_id.sub contDiffOn_const
    refine hd.sub (ContDiffOn.smul ?_ hgS)
    refine (hd.inner ℝ hgS).div (hgS.inner ℝ hgS) ?_
    intro x hx
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (hne x (hSU hx) hx.2.2))
  · intro x hx hfx hxx
    have hgx : g x ≠ 0 := hne x (hsub hx) hxx
    have hgg : ⟪g x, g x⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hgx)
    set c := ⟪x - x₀, g x⟫_ℝ / ⟪g x, g x⟫_ℝ with hc
    set v := (x - x₀) - c • g x with hv
    have hgv : ⟪g x, v⟫_ℝ = 0 := by
      rw [hv, inner_sub_right, inner_smul_right, hc, real_inner_comm (g x) (x - x₀)]
      field_simp
      ring
    have hv0 : v ≠ 0 := by
      intro h0
      have : (1 : ℝ) • (x - x₀) = c • g x := by rw [one_smul]; exact sub_eq_zero.1 h0
      have := (hli x (hsub hx) hfx hxx).eq_zero_of_pair' this
      norm_num at this
    refine ⟨?_, ?_, ?_⟩
    · show fderiv ℝ f x v = 0
      rw [OMA.S_arxiv_2207_10072.fderiv_eq_inner]; exact hgv
    · have : x - x₀ = v + c • g x := by rw [hv]; abel
      show 0 < ⟪x - x₀, v⟫_ℝ
      rw [this, inner_add_left, inner_smul_left, real_inner_comm, hgv, mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hv0) 2
    · intro w hw1 hw2
      show ⟪v, w⟫_ℝ = 0
      rw [OMA.S_arxiv_2207_10072.fderiv_eq_inner] at hw1
      rw [inner_sub_left, inner_smul_left, hw2, hw1]
      simp
