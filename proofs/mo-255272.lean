import OMAStatements.S_mo_255272
import Mathlib
-- Credit: @pankajarm

theorem OMA.x204w5_range_orth (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (Q : U →L[ℝ] U) (hQ : ∀ x y : U, inner ℝ (Q x) y = inner ℝ x (Q y)) :
    (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap := by
  ext z
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 : inner ℝ (Q z) (Q z) = (0 : ℝ) := by
      rw [hQ]
      have := h (Q (Q z)) ⟨Q z, rfl⟩
      rw [real_inner_comm]
      exact this
    exact inner_self_eq_zero.mp h1
  · intro h u hu
    obtain ⟨w, rfl⟩ := hu
    show inner ℝ (Q w) z = 0
    rw [hQ]
    have : Q z = 0 := h
    rw [this, inner_zero_right]

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  have hR := OMA.x204w5_range_orth U Q hQ
  refine ⟨hR, ?_, ?_⟩
  · intro x _
    rw [← hR, Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only at hxy
    have hk : x - y ∈ LinearMap.ker Q.toLinearMap := by
      rw [LinearMap.mem_ker]
      simp [hxy]
    have ho : x - y ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ hx hy
    have : x - y = 0 := by
      have := Submodule.inf_orthogonal_eq_bot (LinearMap.ker Q.toLinearMap)
      rw [Submodule.eq_bot_iff] at this
      exact this _ ⟨hk, ho⟩
    exact Subtype.ext (sub_eq_zero.mp this)
