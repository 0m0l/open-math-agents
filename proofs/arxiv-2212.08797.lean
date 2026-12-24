import OMAStatements.S_arxiv_2212_08797
import Mathlib
theorem hq2aux_2212_pinv {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (v : E) :
    OMA.S_arxiv_2212_08797.pseudoinverse A (A v) = (LinearMap.ker A)ᗮ.starProjection v := by
  unfold OMA.S_arxiv_2212_08797.pseudoinverse
  rw [(Submodule.starProjection_eq_self_iff).2 (LinearMap.mem_range_self A v)]
  set K := LinearMap.ker A with hK
  have hAP : A ((Kᗮ).starProjection v) = A v := by
    have h1 : v - Kᗮ.starProjection v ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal v
    rw [Submodule.orthogonal_orthogonal, hK, LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hex : ∃ z : Kᗮ, (fun z : Kᗮ => A z) z = A v :=
    ⟨⟨Kᗮ.starProjection v, Submodule.starProjection_apply_mem _ _⟩, hAP⟩
  have h := Function.invFun_eq hex
  set z' := Function.invFun (fun z : Kᗮ => A (z : E)) (A v) with hz'
  have hd : (z' : E) - Kᗮ.starProjection v ∈ K ⊓ Kᗮ := by
    refine ⟨LinearMap.mem_ker.2 ?_, Kᗮ.sub_mem z'.2 (Submodule.starProjection_apply_mem _ _)⟩
    rw [map_sub, h, hAP, sub_self]
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hd
  exact hd

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  intro E F _ _ _ _ _ _ A b x sol hsol
  have e1 : b - A x = A (-(x - sol)) := by rw [← hsol, map_neg, map_sub]; abel
  rw [e1, hq2aux_2212_pinv, hq2aux_2212_pinv, map_neg]
  set K := LinearMap.ker A
  set w := x - sol
  have e2 : x + -Kᗮ.starProjection w - sol = w - Kᗮ.starProjection w := by
    simp only [w]; abel
  rw [e2, ← Submodule.starProjection_orthogonal_val]
  have hp := Submodule.norm_sq_eq_add_norm_sq_projection w Kᗮ
  simp only [← Submodule.starProjection_apply, Submodule.coe_norm] at hp
  rw [hp]
  ring
