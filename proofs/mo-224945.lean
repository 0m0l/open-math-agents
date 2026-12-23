import OMAStatements.S_mo_224945

open OMA.S_mo_224945 MeasureTheory Set Filter
open scoped Topology

namespace OMA.P_mo_224945

abbrev Smooth (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f

lemma sd {f : ℝ → ℝ} (hf : Smooth f) : Smooth (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

lemma hd {f : ℝ → ℝ} (hf : Smooth f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt

lemma hcIter {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma form (a u : ℝ → ℝ) (ha : Smooth a) (hu : Smooth u) (hs : HasCompactSupport u)
    (h : ℝ) :
    (∫ x, u x * weylQuadratic h a u x) =
      -(h ^ 2 / 2) * ∫ x, a x * (u x * deriv (deriv u) x - deriv u x * deriv u x) := by
  let L : ℝ → ℝ := fun x => u x * (a x * deriv (deriv u) x + deriv a x * deriv u x +
    deriv (deriv a) x * u x / 4)
  let P : ℝ → ℝ := fun x => a x * (u x * deriv (deriv u) x - deriv u x * deriv u x) / 2
  let F : ℝ → ℝ := fun x => u x * (a x * deriv u x / 2 + deriv a x * u x / 4)
  have ca := ha.continuous
  have ca' := (sd ha).continuous
  have ca'' := (sd (sd ha)).continuous
  have cu := hu.continuous
  have cu' := (sd hu).continuous
  have cu'' := (sd (sd hu)).continuous
  have iL : Integrable L :=
    (show Continuous L by dsimp [L]; fun_prop).integrable_of_hasCompactSupport hs.mul_right
  have iP : Integrable P := by
    apply Continuous.integrable_of_hasCompactSupport (show Continuous P by dsimp [P]; fun_prop)
    have H : HasCompactSupport (fun x => u x * deriv (deriv u) x - deriv u x * deriv u x) :=
      hs.mul_right.sub hs.deriv.mul_right
    have H' : HasCompactSupport (fun x => a x * (u x * deriv (deriv u) x -
      deriv u x * deriv u x)) := H.mul_left
    exact H'.comp_left (g := fun y => y / 2) (by norm_num)
  have iF : Integrable F :=
    (show Continuous F by dsimp [F]; fun_prop).integrable_of_hasCompactSupport hs.mul_right
  have dF (x : ℝ) : HasDerivAt F (L x - P x) x := by
    refine ((hd hu x).mul ((((hd ha x).mul (hd (sd hu) x)).div_const 2).add
      (((hd (sd ha) x).mul (hd hu x)).div_const 4))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, L, P]
    ring
  have E := integral_eq_zero_of_hasDerivAt_of_integrable dF (iL.sub iP) iF
  have E' : (∫ x, L x) = ∫ x, P x := by
    rw [integral_sub iL iP] at E
    linarith
  calc
    _ = ∫ x, -(h^2) * L x := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [L, weylQuadratic]; ring
    _ = -(h^2) * ∫ x, L x := integral_const_mul _ _
    _ = _ := by
      rw [E']
      have H : (∫ x, P x) = (2 : ℝ)⁻¹ *
          ∫ x, a x * (u x * deriv (deriv u) x - deriv u x * deriv u x) := by
        simp only [P, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), integral_const_mul]
      rw [H]
      ring

lemma test : ∃ u : ℝ → ℝ, Smooth u ∧ HasCompactSupport u ∧
    0 < u 0 * deriv (deriv u) 0 - deriv u 0 * deriv u 0 := by
  let g : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let p : ℝ → ℝ := fun x => 1 + x ^ 2
  let u : ℝ → ℝ := fun x => g x * p x
  refine ⟨u, g.contDiff.mul (by dsimp [p]; fun_prop), g.hasCompactSupport.mul_right, ?_⟩
  have eq : u =ᶠ[𝓝 (0 : ℝ)] p := by
    filter_upwards [g.eventuallyEq_one] with x hx
    simp [u, hx]
  have d : deriv p = fun x => 2 * x := by
    funext x
    dsimp [p]
    rw [deriv_const_add, deriv_pow_field]
    norm_num
  rw [eq.eq_of_nhds, eq.deriv_eq, eq.deriv.deriv_eq, d, deriv_const_mul_field]
  simp [p, deriv_id'']

end OMA.P_mo_224945

open OMA.P_mo_224945

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_224945.main := by
  obtain ⟨u, hu, hsu, hp⟩ := test
  let q : ℝ → ℝ := fun x => u x * deriv (deriv u) x - deriv u x * deriv u x
  have cq : Continuous q := (hu.continuous.mul (sd (sd hu)).continuous).sub
    ((sd hu).continuous.mul (sd hu).continuous)
  have sq : HasCompactSupport q := hsu.mul_right.sub hsu.deriv.mul_right
  have iq := cq.integrable_of_hasCompactSupport sq (μ := volume)
  have hp' : 0 < q 0 := hp
  obtain ⟨r, hr, hrq⟩ := Metric.mem_nhds_iff.mp (cq.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds hp'))
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  have sb : HasCompactSupport (fun x => b x * q x) := b.hasCompactSupport.mul_right
  have cb := b.continuous.mul cq
  have pos : 0 < ∫ x, b x * q x := by
    apply cb.integral_pos_of_hasCompactSupport_nonneg_nonzero sb (x := 0)
    · intro x
      by_cases hx : x ∈ Metric.ball (0 : ℝ) r
      · exact mul_nonneg b.nonneg (le_of_lt (hrq hx))
      · change 0 ≤ b x * q x
        rw [b.zero_of_le_dist (le_of_not_gt hx), zero_mul]
    · exact (mul_pos (b.pos_of_mem_ball (Metric.mem_ball_self hr)) hp').ne'
  let C := (|∫ x, q x| + 1) / (∫ x, b x * q x)
  have hC : 0 < C := div_pos (by positivity) pos
  let a : ℝ → ℝ := fun x => 1 + C * b x
  have hb : Smooth (fun x => C * b x) := contDiff_const.mul b.contDiff
  have ha : Smooth a := contDiff_const.add hb
  have hbS : HasCompactSupport (fun x => C * b x) := b.hasCompactSupport.mul_left
  have ha1 (x : ℝ) : 1 ≤ a x := by
    dsimp [a]; linarith [mul_nonneg hC.le (b.nonneg' x)]
  have haInt : 0 < ∫ x, a x * q x := by
    have H : (fun x => a x * q x) = fun x => q x + C * (b x * q x) := by
      funext x; dsimp [a]; ring
    have iB : Integrable (fun x => b x * q x) := cb.integrable_of_hasCompactSupport sb
    rw [H, integral_add iq (iB.const_mul C), integral_const_mul]
    dsimp [C]
    rw [div_mul_cancel₀ _ pos.ne']
    linarith [neg_abs_le (∫ x, q x)]
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [a] using hbS
  · intro k
    cases k with
    | zero =>
      refine ⟨1+C, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp only [iteratedDeriv_zero, abs_of_nonneg (le_trans zero_le_one (ha1 x)), a]
      linarith [mul_le_mul_of_nonneg_left (b.le_one (x := x)) hC.le]
    | succ k =>
      simp_rw [a, iteratedDeriv_const_add (Nat.succ_pos k)]
      exact ((hb.continuous_iteratedDeriv (k+1) (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k+1))).abs).bddAbove_range_of_hasCompactSupport
        (hcIter hbS (k+1)).abs
  · intro x ξ
    have hx : 0 < a x := lt_of_lt_of_le zero_lt_one (ha1 x)
    exact ⟨mul_nonneg hx.le (sq_nonneg ξ), by simp [symbol, hx.ne']⟩
  · intro x ξ hx
    have hξ : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
    unfold symbol
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha1 x)) (sq_nonneg ξ)]
  · intro h hh
    refine ⟨u, hu, hsu, ?_⟩
    rw [form a u ha hu hsu h]
    have hn : -(h^2 / 2) < 0 := neg_lt_zero.mpr (by positivity)
    exact mul_neg_of_neg_of_pos hn haInt
