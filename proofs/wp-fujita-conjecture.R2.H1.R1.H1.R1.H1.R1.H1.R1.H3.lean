import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1

/- The residue functional for local principal parts of order at most two. -/
namespace FujitaResidues

open OMA.S_wp_fujita_conjecture Complex Metric Set Filter
open scoped Manifold ContDiff Topology BigOperators Real

/-- Circle integration of a polar part against a holomorphic test coefficient
gives its pairing with the value and first derivative. -/
lemma local_pairing {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall z₀ r)) (d : ℕ)
    (c : Fin (min d 2) → ℂ) :
    (∮ z in C(z₀,r), (∑ j, c j / (z-z₀)^(j.val+1)) * f z) =
      (2 * Real.pi * I) * ∑ j, c j * (if j.val = 0 then f z₀ else deriv f z₀) := by
  classical
  let term (j : Fin (min d 2)) (z : ℂ) := c j * ((1 / (z-z₀)^(j.val+1)) * f z)
  have he (z : ℂ) : (∑ j, c j / (z-z₀)^(j.val+1)) * f z = ∑ j, term j z := by
    rw [Finset.sum_mul]
    simp [term,div_eq_mul_inv,mul_assoc]
  simp_rw [he]
  have hci (j : Fin (min d 2)) : CircleIntegrable (term j) z₀ r := by
    apply ContinuousOn.circleIntegrable hr.le
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ (hf.continuousOn.mono sphere_subset_closedBall)
    apply continuousOn_const.div
    · exact (continuousOn_id.sub continuousOn_const).pow _
    · intro z hz
      exact pow_ne_zero _ (sub_ne_zero.mpr (by
        intro heq
        have := Metric.mem_sphere.mp hz
        simp [heq] at this
        linarith))
  rw [circleIntegral.integral_fun_sum (fun j _ => hci j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [circleIntegral.integral_const_mul]
  have hj : j.val < 2 := lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)
  rcases Nat.eq_zero_or_pos j.val with h | h
  · have hc := hf.circleIntegral_one_div_sub_center_pow_smul hr 0
    simp [h,smul_eq_mul] at hc ⊢
    rw [hc]
    ring
  · have h' : j.val = 1 := by omega
    have hc := hf.deriv_eq_smul_circleIntegral hr
    simp [h',smul_eq_mul] at hc ⊢
    rw [hc]
    ring

/-- Every sufficiently small circle lies in a single bundle frame and computes
the intrinsic first jet used by the desk statement. -/
lemma local_section_pairing {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (s : GlobalSection L g)
    (p : M) (d : ℕ) (c : Fin (min d 2) → ℂ) :
    let z₀ := (L.chart p p) 0
    ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
      (∮ z in C(z₀,r), (∑ j, c j / (z-z₀)^(j.val+1)) * s.val p (fun _ => z)) =
        (2 * Real.pi * I) * ∑ j, c j *
          (if j.val = 0 then s.val p (L.chart p p)
           else fderiv ℂ (s.val p) (L.chart p p) (fun _ => 1)) := by
  intro z₀
  let e : Coordinates 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have he : e.symm z₀ = L.chart p p := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have ht := (L.chart p).open_target.preimage e.symm.continuous
  have hz : z₀ ∈ e.symm ⁻¹' (L.chart p).target := by
    change e.symm z₀ ∈ (L.chart p).target
    rw [he]
    exact (L.chart p).map_source (L.mem_source p)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds hz)
  refine ⟨R/2, by positivity, ?_⟩
  intro r hr hrR
  let F : ℂ → ℂ := fun z => s.val p (e.symm z)
  have hf : DifferentiableOn ℂ F (closedBall z₀ r) := by
    intro z hzr
    have hz' := hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hzr) (by linarith)))
    exact (((s.property.1 p) _ hz').differentiableAt.comp z e.symm.differentiableAt).differentiableWithinAt
  have hdiff := ((s.property.1 p) _ ((L.chart p).map_source (L.mem_source p))).differentiableAt
  have heq : deriv F z₀ = fderiv ℂ (s.val p) (L.chart p p) (fun _ => 1) := by
    have hd := hdiff.hasFDerivAt
    rw [←he] at hd
    have hh := (hd.comp z₀ e.symm.hasFDerivAt).hasDerivAt.deriv
    change deriv F z₀ = fderiv ℂ (s.val p) (e.symm z₀) (e.symm (1 : ℂ)) at hh
    rw [he] at hh
    exact hh
  have h := local_pairing hr hf d c
  rw [heq] at h
  have h0 : F z₀ = s.val p (L.chart p p) := congrArg (s.val p) he
  rw [h0] at h
  exact h

end FujitaResidues

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro M _ _ L g s p d c
  exact FujitaResidues.local_section_pairing L g s p d c
