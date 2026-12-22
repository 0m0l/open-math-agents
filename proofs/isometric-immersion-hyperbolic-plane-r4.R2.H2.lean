import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R2

-- Step isometric-immersion-hyperbolic-plane-r4.R2.H2
-- Credit: @Deldor14
-- Local smooth completeness for the compact-box exhaustion of @zxcipo753.

open OMA.S_isometric_immersion_hyperbolic_plane_r4 Set Filter Topology
open scoped ContDiff

namespace BoxLimits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def Decay (F : ℕ → ℝ × ℝ → E) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ U,
    ‖iteratedFDeriv ℝ m (fun y => F (k+1) y - F k y) x‖ ≤ C * (1/2 : ℝ)^k

private noncomputable def total (F : ℕ → ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  (∑' k : ℕ, (F (k + 1) x - F k x)) + F 0 x

variable {U : Set (ℝ × ℝ)} {F : ℕ → ℝ × ℝ → E}

private theorem uniform (h : Decay F U) : TendstoUniformlyOn F (total F) atTop U := by
  obtain ⟨C, hC⟩ := h 0
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left C
  have ht := tendstoUniformlyOn_tsum (f := fun k x => F (k+1) x - F k x)
    (s := U) hs (fun k x hx => by simpa only [norm_iteratedFDeriv_zero] using hC k x hx)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε he
  filter_upwards [tendsto_finset_range.eventually (ht ε he)] with n hn
  intro x hx
  have hh := hn x hx
  change dist _ (∑ k ∈ Finset.range n, (F (k + 1) x - F k x)) < ε at hh
  rw [Finset.sum_range_sub (fun k => F k x)] at hh
  unfold total
  rw [dist_eq_norm] at hh ⊢
  rw [show (∑' k : ℕ, (F (k+1) x - F k x)) + F 0 x - F n x =
      (∑' k : ℕ, (F (k+1) x - F k x)) - (F n x - F 0 x) by abel]
  exact hh

omit [CompleteSpace E] in
private theorem next_decay (ho : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (F k) U)
    (h : Decay F U) : Decay (fun k => fderiv ℝ (F k)) U := by
  intro m
  obtain ⟨C, hC⟩ := h (m+1)
  refine ⟨C, fun k x hx => ?_⟩
  have eq : (fun y => fderiv ℝ (F (k+1)) y - fderiv ℝ (F k) y) =ᶠ[𝓝 x]
      fderiv ℝ (fun y => F (k+1) y - F k y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have d (j : ℕ) := ((hf j).differentiableOn (by simp) y hy).differentiableAt (ho.mem_nhds hy)
    exact ((d (k+1)).hasFDerivAt.sub (d k).hasFDerivAt).fderiv.symm
  rw [(eq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, norm_iteratedFDeriv_fderiv]
  exact hC k x hx

private theorem has_deriv (ho : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (F k) U)
    (h : Decay F U) (x : ℝ × ℝ) (hx : x ∈ U) :
    HasFDerivAt (total F) (total (fun k => fderiv ℝ (F k)) x) x := by
  refine hasFDerivAt_of_tendstoUniformlyOn (f := F) ho
    (uniform (next_decay ho hf h)) ?_ (fun _ hy => (uniform h).tendsto_at hy) hx
  intro k y hy
  exact (((hf k).differentiableOn (by simp) y hy).differentiableAt (ho.mem_nhds hy)).hasFDerivAt

private theorem smooth (n : ℕ) (ho : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (F k) U)
    (h : Decay F U) : ContDiffOn ℝ n (total F) U := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (has_deriv ho hf h x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (has_deriv ho hf h x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have d := ih (F := fun k => fderiv ℝ (F k))
      (fun k => ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (hf k)).2) (next_decay ho hf h)
    exact d.congr fun x hx => (has_deriv ho hf h x hx).fderiv

end BoxLimits

open BoxLimits

theorem OMA.solution : OMA.R_isometric_immersion_hyperbolic_plane_r4_R2.H2 := by
  intro F hf h
  have boxes (p : ℝ × ℝ) (hp : p ∈ upperHalfPlane) :
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ upperHalfPlane ∧ Decay F U := by
    change 0 < p.2 at hp
    obtain ⟨r, hr⟩ := exists_nat_gt (|p.1| + p.2 + 1 / p.2)
    have hpos : 0 < 1 / p.2 := by positivity
    have hnon := abs_nonneg p.1
    let U : Set (ℝ × ℝ) := {q | |q.1| < (r:ℝ) + 1 ∧ 1 / ((r:ℝ) + 2) < q.2 ∧ q.2 < (r:ℝ) + 2}
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_fst.abs continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    · refine ⟨by linarith, ?_, by linarith⟩
      rw [div_lt_iff₀ (by positivity : 0 < (r:ℝ) + 2), mul_comm]
      exact (div_lt_iff₀ hp).mp (by linarith : 1 / p.2 < (r:ℝ) + 2)
    · exact fun q hq => lt_trans (by positivity : 0 < 1 / ((r:ℝ) + 2)) hq.2.1
    · intro m
      obtain ⟨C,hC⟩ := h m r
      exact ⟨C, fun k q hq => hC k q (lt_trans (by positivity : 0 < 1 / ((r:ℝ) + 2))
        hq.2.1) hq.1.le hq.2.1.le hq.2.2.le⟩
  refine ⟨total F, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro p hp
    obtain ⟨U, ho, hu, hs, hd⟩ := boxes p hp
    exact ⟨U, ho, hu, (contDiffOn_infty.mpr (fun n =>
      smooth n ho (fun k => (hf k).mono hs) hd)).mono inter_subset_right⟩
  · intro p hp v
    obtain ⟨U, ho, hu, hs, hd⟩ := boxes p hp
    have hf' := fun k => (hf k).mono hs
    rw [(has_deriv ho hf' hd p hu).fderiv]
    have ht := (uniform (next_decay ho hf' hd)).tendsto_at hu
    have he : Continuous (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) := by
      fun_prop
    exact ((he.tendsto _ |>.comp ht).norm.pow 2)
