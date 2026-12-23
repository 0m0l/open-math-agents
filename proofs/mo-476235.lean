import OMAStatements.S_mo_476235
import Mathlib

open scoped InnerProductSpace
open Filter Topology

namespace P476235

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem core {ι : Type} (F : Filter (Finset ι)) (u : ι → H) (c : ι → StrongDual ℂ H)
    (P : Finset ι → H →L[ℂ] H) (hP : ∀ A x, P A x = ∑ i ∈ A, c i x • u i) (C : ℝ)
    (hb : ∀ᶠ A in F, ‖P A‖ ≤ C) (ht : ∀ x, Tendsto (fun A => P A x) F (𝓝 x))
    (x y : ℕ → H) (hs : Summable (fun k => ‖x k‖ * ‖y k‖)) (T : H →L[ℂ] H)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) :
    Tendsto (fun A => ∑ i ∈ A, c i (T (u i))) F (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  have step1 : ∀ A : Finset ι, ∑ i ∈ A, c i (T (u i)) = ∑' k, ⟪y k, P A (x k)⟫_ℂ := by
    intro A
    have h1 : ∀ i ∈ A, HasSum (fun k => ⟪y k, u i⟫_ℂ * c i (x k)) (c i (T (u i))) := by
      intro i _
      have := (c i).hasSum (hT (u i))
      simpa only [map_smul, smul_eq_mul] using this
    have h2 := hasSum_sum h1
    refine (HasSum.tsum_eq ?_).symm
    convert h2 using 1
    funext k
    rw [hP, inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_smul_right, mul_comm]
  simp_rw [step1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (‖x k‖ * ‖y k‖))
    (hs.mul_left C) ?_ ?_
  · intro k
    exact Filter.Tendsto.inner tendsto_const_nhds (ht (x k))
  · filter_upwards [hb] with A hA k
    calc ‖⟪y k, P A (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖P A (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (C * ‖x k‖) := by
          gcongr
          exact ((P A).le_opNorm (x k)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      _ = C * (‖x k‖ * ‖y k‖) := by ring

end P476235

open P476235 in
theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hT
  obtain ⟨x, y, hs, hTv⟩ := hT
  have uncond : ∀ b : UnconditionalSchauderBasis ℕ ℂ H,
      HasSum (fun n : ℕ => b.coord n (T (b n))) (∑' k, ⟪y k, x k⟫_ℂ) := by
    intro b
    obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
    have := core atTop (fun i => b i) b.coord b.proj (fun A x => b.proj_apply A x) C
      (Eventually.of_forall hC) (fun x => by simpa using GeneralSchauderBasis.tendsto_proj b x)
      x y hs T hTv
    exact this
  have htr : OMA.S_mo_476235.hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    have := uncond e.toUnconditionalSchauderBasis
    simp only [HilbertBasis.toUnconditionalSchauderBasis_coord,
      HilbertBasis.toUnconditionalSchauderBasis_basis, innerSL_apply_apply] at this
    exact this.tsum_eq
  rw [htr]
  refine ⟨fun b => ?_, uncond⟩
  obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
  have := core (Filter.map Finset.range atTop) (fun i => b i) b.coord
    (GeneralSchauderBasis.proj b) (fun A x => GeneralSchauderBasis.proj_apply b A x) C
    (by rw [Filter.eventually_map]; exact Eventually.of_forall hC)
    (fun x => by
      rw [Filter.tendsto_map'_iff]
      exact SchauderBasis.tendsto_proj b x)
    x y hs T hTv
  rw [Filter.tendsto_map'_iff] at this
  exact this
