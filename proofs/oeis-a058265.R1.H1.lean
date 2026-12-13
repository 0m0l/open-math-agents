import OMAReductions.R_oeis_a058265_R1
import Mathlib

/-! Jacobi's complementary-parameter identity. With `X0, X1, X2` the eighth powers of the
Weber functions built from the Dedekind eta function, `D = X0 - X1 - X2` is (up to a cube
root of unity) invariant under `T` and `S`, holomorphic on the upper half plane and tends to
`0` at the cusp, so `D ^ 3` is a level one modular form of weight `0` vanishing at infinity,
hence `D = 0`. On the imaginary axis `X1 / X0 = A(q)^(-8)`, and `S` swaps `X1` and `X2`. -/

open Complex MatrixGroups ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace OMA.Th8

noncomputable def e8 (z : ℂ) : ℂ := ModularForm.eta z ^ 8

noncomputable def ω : ℂ := cexp (2 * π * I / 3)

theorem ω_cube : ω ^ 3 = 1 := by
  unfold ω; rw [← Complex.exp_nat_mul]; push_cast
  rw [show (3 : ℂ) * (2 * π * I / 3) = 2 * π * I by ring]; exact Complex.exp_two_pi_mul_I

theorem ω_ne : ω ≠ 0 := Complex.exp_ne_zero _

theorem eta_add_one (z : ℂ) : ModularForm.eta (z + 1) = cexp (2 * π * I / 24) * ModularForm.eta z := by
  unfold ModularForm.eta
  have h1 : ∀ n, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
    intro n
    simp only [ModularForm.eta_q, Function.Periodic.qParam]
    congr 1
    rw [show 2 * ↑π * I * (z + 1) / ((1 : ℝ) : ℂ) = 2 * π * I * z / ((1 : ℝ) : ℂ) + 2 * π * I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [h1]
  rw [← mul_assoc]; congr 1
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e8_add_one (z : ℂ) : e8 (z + 1) = ω * e8 z := by
  unfold e8; rw [eta_add_one, mul_pow, ← Complex.exp_nat_mul]; unfold ω; congr 2; push_cast; ring

theorem e8_sub_one (z : ℂ) : e8 (z - 1) = ω ^ 2 * e8 z := by
  have := e8_add_one (z - 1)
  rw [sub_add_cancel] at this
  rw [this, ← mul_assoc, ← pow_succ, ω_cube, one_mul]

theorem csqrt_pow_eight {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 8 = z ^ 4 := by
  rw [sqrt_eq_exp hz, ← exp_nat_mul]
  ring_nf
  rw [show (log z * 4) = (4 : ℕ) * log z by push_cast; ring, exp_nat_mul, exp_log hz]

theorem e8_S {z : ℂ} (hz : 0 < z.im) : e8 (-1 / z) = z ^ 4 * e8 z := by
  have he : ModularForm.eta (-1 / z) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv hz
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  unfold e8
  rw [he, mul_pow, mul_pow, inv_pow, csqrt_pow_eight I_ne_zero, csqrt_pow_eight hz0, I_pow_four,
    inv_one, one_mul]


theorem eta_ne {z : ℂ} (hz : 0 < z.im) : e8 z ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero hz)

noncomputable def X0 (z : ℂ) : ℂ := -ω * e8 ((z + 1) / 2) / e8 z
noncomputable def X1 (z : ℂ) : ℂ := e8 (z / 2) / e8 z
noncomputable def X2 (z : ℂ) : ℂ := 16 * e8 (2 * z) / e8 z
noncomputable def D (z : ℂ) : ℂ := X0 z - X1 z - X2 z

theorem D_T (z : ℂ) (hz : 0 < z.im) : D (z + 1) = ω * D z := by
  have h0 := eta_ne hz
  have hw := ω_cube
  unfold D X0 X1 X2
  rw [show (z + 1 + 1) / 2 = z / 2 + 1 by ring, show 2 * (z + 1) = 2 * z + 1 + 1 by ring,
    e8_add_one, e8_add_one, e8_add_one, e8_add_one]
  field_simp
  rw [div_eq_iff ω_ne]
  linear_combination e8 ((z + 1) / 2) * hw

theorem X0_S {z : ℂ} (hz : 0 < z.im) : e8 ((-1 / z + 1) / 2) = z ^ 4 * e8 ((z + 1) / 2) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hwim : 0 < ((z - 1) / 2).im := by
    have : ((z - 1) / 2).im = z.im / 2 := by simp
    rw [this]; linarith
  have hw0 : (z - 1) / 2 ≠ 0 := by intro h; rw [h] at hwim; simp at hwim
  have hinvim : 0 < (-1 / ((z - 1) / 2)).im := by
    have := UpperHalfPlane.im_inv_neg_coe_pos ⟨(z - 1) / 2, hwim⟩
    simpa [neg_div, neg_inv] using this
  have huim : 0 < (-1 / ((z - 1) / 2) - 1 - 1).im := by
    simp only [Complex.sub_im, Complex.one_im]; linarith
  have hu0 : -1 / ((z - 1) / 2) - 1 - 1 ≠ 0 := by intro h; rw [h] at huim; simp at huim
  have hz1 : z - 1 ≠ 0 := by intro h; apply hw0; rw [h]; simp
  have e1 : (-1 / z + 1) / 2 = -1 / (-1 / ((z - 1) / 2) - 1 - 1) := by
    rw [eq_div_iff hu0]; field_simp; ring
  have e2 : (-1 / ((z - 1) / 2) - 1 - 1) ^ 4 * ((z - 1) / 2) ^ 4 = z ^ 4 := by
    have : (-1 / ((z - 1) / 2) - 1 - 1) * ((z - 1) / 2) = -z := by field_simp; ring
    rw [← mul_pow, this]; ring
  rw [e1, e8_S huim, e8_sub_one, e8_sub_one, e8_S hwim,
    show (z - 1) / 2 = (z + 1) / 2 - 1 by ring, e8_sub_one]
  rw [show (z - 1) / 2 = (z + 1) / 2 - 1 by ring] at e2
  rw [← e2]
  have hw := ω_cube
  generalize (-1 / ((z + 1) / 2 - 1) - 1 - 1) = U at *
  generalize ((z + 1) / 2 - 1) = W at *
  generalize e8 ((z + 1) / 2) = E
  linear_combination U ^ 4 * W ^ 4 * E * (ω ^ 3 + 1) * hw

theorem D_S {z : ℂ} (hz : 0 < z.im) : D (-1 / z) = D z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz4 : z ^ 4 ≠ 0 := pow_ne_zero _ hz0
  have h0 := eta_ne hz
  have h2 : 0 < (z / 2).im := by simp; linarith
  have h3 : 0 < (2 * z).im := by simp; linarith
  unfold D X0 X1 X2
  rw [X0_S hz, e8_S hz, show -1 / z / 2 = -1 / (2 * z) by field_simp,
    show 2 * (-1 / z) = -1 / (z / 2) by field_simp, e8_S h2, e8_S h3]
  field_simp
  ring


theorem e8_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ e8 z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8

theorem D_diff : DifferentiableOn ℂ D {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  have h1 : 0 < (z / 2).im := by simp; linarith
  have h2 : 0 < (2 * z).im := by simp; linarith
  have h3 : 0 < ((z + 1) / 2).im := by simp; linarith
  apply DifferentiableAt.differentiableWithinAt
  unfold D X0 X1 X2
  have d1 : DifferentiableAt ℂ (fun z : ℂ => e8 (z / 2)) z :=
    DifferentiableAt.comp (f := fun z : ℂ => z / 2) z (e8_diff h1) (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => e8 (2 * z)) z :=
    DifferentiableAt.comp (f := fun z : ℂ => 2 * z) z (e8_diff h2) (by fun_prop)
  have d3 : DifferentiableAt ℂ (fun z : ℂ => e8 ((z + 1) / 2)) z :=
    DifferentiableAt.comp (f := fun z : ℂ => (z + 1) / 2) z (e8_diff h3) (by fun_prop)
  have d0 := e8_diff hz'
  have h0 := eta_ne hz'
  exact (((d3.const_mul (-ω)).div d0 h0).sub (d1.div d0 h0)).sub ((d2.const_mul 16).div d0 h0)

noncomputable def F (τ : ℍ) : ℂ := D τ ^ 3

theorem F_S : F ∣[(0 : ℤ)] ModularGroup.S = F := by
  ext τ
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
  simp only [F, zpow_zero, mul_one, neg_zero]
  have := D_S τ.2
  rw [show (-1 : ℂ) / τ = (-(τ : ℂ))⁻¹ by rw [inv_neg, neg_div, one_div]] at this
  rw [this]

theorem F_T : F ∣[(0 : ℤ)] ModularGroup.T = F := by
  ext τ
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  simp only [F, neg_zero, zpow_zero, mul_one]
  rw [UpperHalfPlane.coe_vadd, add_comm]
  push_cast
  rw [D_T _ τ.2, mul_pow, ω_cube, one_mul]


noncomputable def P (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

theorem eta_P (w : ℂ) : ModularForm.eta w = Function.Periodic.qParam 24 w * P (Function.Periodic.qParam 1 w) := rfl

theorem qexp (w : ℂ) (h : ℝ) : Function.Periodic.qParam h w = cexp (2 * π * I * w / h) := rfl

noncomputable def Eq6 (z : ℂ) : ℂ := cexp (π * I * z / 3)

theorem P_ne {z : ℂ} (hz : 0 < z.im) : P (Function.Periodic.qParam 1 z) ≠ 0 := by
  intro h
  apply ModularForm.eta_ne_zero hz
  rw [eta_P, h, mul_zero]

theorem q1 (z : ℂ) : Function.Periodic.qParam 1 z = Eq6 z ^ 6 := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem q2 (z : ℂ) : Function.Periodic.qParam 1 (z / 2) = Eq6 z ^ 3 := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem q3 (z : ℂ) : Function.Periodic.qParam 1 (2 * z) = Eq6 z ^ 12 := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem q4 (z : ℂ) : Function.Periodic.qParam 1 ((z + 1) / 2) = -(Eq6 z ^ 3) := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul]
  rw [show 2 * ↑π * I * ((z + 1) / 2) / ((1 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) * (π * I * z / 3) + π * I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem r1 (z : ℂ) : Function.Periodic.qParam 24 z ^ 8 = Eq6 z ^ 2 := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem r2 (z : ℂ) : Function.Periodic.qParam 24 (z / 2) ^ 8 = Eq6 z := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem r3 (z : ℂ) : Function.Periodic.qParam 24 (2 * z) ^ 8 = Eq6 z ^ 4 := by
  rw [qexp, Eq6, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem r4 (z : ℂ) : -ω * Function.Periodic.qParam 24 ((z + 1) / 2) ^ 8 = Eq6 z := by
  rw [qexp, Eq6, ω, ← Complex.exp_nat_mul, neg_mul, ← Complex.exp_add,
    show 2 * ↑π * I / 3 + ((8 : ℕ) : ℂ) * (2 * ↑π * I * ((z + 1) / 2) / ((24 : ℝ) : ℂ)) =
      π * I * z / 3 + π * I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem D_q {z : ℂ} (hz : 0 < z.im) :
    D z = Eq6 z ^ 2 * ((P (-(Eq6 z ^ 3)) ^ 8 - P (Eq6 z ^ 3) ^ 8) / Eq6 z ^ 3
      - 16 * P (Eq6 z ^ 12) ^ 8) / P (Eq6 z ^ 6) ^ 8 := by
  have hE : Eq6 z ≠ 0 := Complex.exp_ne_zero _
  have hq1 := q1 z; have hq2 := q2 z; have hq3 := q3 z; have hq4 := q4 z
  have hr1 := r1 z; have hr2 := r2 z; have hr3 := r3 z; have hr4 := r4 z
  have hPz := P_ne hz
  rw [hq1] at hPz
  have hP6 : P (Eq6 z ^ 6) ^ 8 ≠ 0 := pow_ne_zero _ hPz
  unfold D X0 X1 X2 e8
  simp only [eta_P, mul_pow]
  rw [hq1, hq2, hq3, hq4, hr1, hr2, hr3, ← mul_assoc, ← mul_assoc, hr4]
  field_simp

open Filter Topology

theorem P_zero : P 0 = 1 := by simp [P]

theorem P_cont : ContinuousAt P 0 :=
  (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))).continuousAt

theorem P_diff : DifferentiableAt ℂ P 0 :=
  ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))

theorem D_tendsto : Tendsto (fun τ : ℍ => D τ) atImInfty (𝓝 0) := by
  have hE : Tendsto (fun τ : ℍ => Eq6 τ) atImInfty (𝓝 0) := by
    have := UpperHalfPlane.qParam_tendsto_atImInfty (h := 6) (by norm_num)
    refine this.congr fun τ => ?_
    rw [qexp, Eq6]; congr 1; push_cast; ring
  set g : ℂ → ℂ := fun s => P (-s) ^ 8 - P s ^ 8
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : DifferentiableAt ℂ g 0 := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => P (-s)) 0 := by
      have : DifferentiableAt ℂ P (-0) := by simpa using P_diff
      exact this.comp 0 (differentiableAt_id.neg)
    exact (h1.pow 8).sub (P_diff.pow 8)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hgd.hasDerivAt
  have hs : Tendsto (fun τ : ℍ => Eq6 τ ^ 3) atImInfty (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hE.pow 3, Eventually.of_forall fun τ => ?_⟩
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have h1 : Tendsto (fun τ : ℍ => (P (-(Eq6 τ ^ 3)) ^ 8 - P (Eq6 τ ^ 3) ^ 8) / Eq6 τ ^ 3)
      atImInfty (𝓝 (deriv g 0)) := by
    refine (hslope.comp hs).congr fun τ => ?_
    simp only [Function.comp, slope_def_field, hg0, sub_zero, g]
  have hPc : ∀ k : ℕ, 0 < k → Tendsto (fun τ : ℍ => P (Eq6 τ ^ k) ^ 8) atImInfty (𝓝 1) := by
    intro k hk
    have : Tendsto (fun τ : ℍ => Eq6 τ ^ k) atImInfty (𝓝 0) := by
      simpa [zero_pow hk.ne'] using hE.pow k
    have := ((P_cont.tendsto.comp this).pow 8)
    simpa [P_zero] using this
  have key := ((hE.pow 2).mul (h1.sub ((hPc 12 (by norm_num)).const_mul 16))).div
    (hPc 6 (by norm_num)) one_ne_zero
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div] at key
  refine key.congr fun τ => ?_
  rw [D_q τ.2]; rfl

theorem F_zero : IsZeroAtImInfty F := by
  have := D_tendsto.pow 3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

noncomputable def MF : ModularForm 𝒮ℒ 0 where
  toFun := F
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z F_S F_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine .congr (fun z hz => (D_diff z hz).pow 3) fun z hz => ?_
    simp [F, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z F_S F_T γ]
    exact F_zero.boundedAtFilter

theorem D_eq_zero {z : ℂ} (hz : 0 < z.im) : D z = 0 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const MF
  have hF : ∀ τ : ℍ, F τ = c := fun τ => congrFun hc τ
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun τ : ℍ => F τ) atImInfty (𝓝 c) := by
      simp only [hF]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 F_zero
  have := hF ⟨z, hz⟩
  rw [hc0] at this
  exact pow_eq_zero_iff (by norm_num) |>.mp this

theorem X_ratio {z : ℂ} (hz : 0 < z.im) :
    X1 z / X0 z = (P (Eq6 z ^ 3) / P (-(Eq6 z ^ 3))) ^ 8 ∧ X0 z ≠ 0 := by
  have hE : Eq6 z ≠ 0 := Complex.exp_ne_zero _
  have h2 : 0 < ((z + 1) / 2).im := by simp; linarith
  have hPa := P_ne hz
  have hPb := P_ne h2
  rw [q1 z] at hPa; rw [q4 z] at hPb
  have hX0 : X0 z = Eq6 z * P (-(Eq6 z ^ 3)) ^ 8 / (Eq6 z ^ 2 * P (Eq6 z ^ 6) ^ 8) := by
    unfold X0 e8; simp only [eta_P, mul_pow]
    rw [q4 z, q1 z, r1 z, ← mul_assoc, r4 z]
  have hX1 : X1 z = Eq6 z * P (Eq6 z ^ 3) ^ 8 / (Eq6 z ^ 2 * P (Eq6 z ^ 6) ^ 8) := by
    unfold X1 e8; simp only [eta_P, mul_pow]
    rw [q2 z, q1 z, r1 z, r2 z]
  have hX0ne : X0 z ≠ 0 := by
    rw [hX0]; exact div_ne_zero (mul_ne_zero hE (pow_ne_zero _ hPb))
      (mul_ne_zero (pow_ne_zero _ hE) (pow_ne_zero _ hPa))
  refine ⟨?_, hX0ne⟩
  rw [hX0, hX1, div_pow]
  field_simp

theorem X1_S {z : ℂ} (hz : 0 < z.im) : X1 (-1 / z) = X2 z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h0 := eta_ne hz
  have h3 : 0 < (2 * z).im := by simp; linarith
  unfold X1 X2
  rw [e8_S hz, show -1 / z / 2 = -1 / (2 * z) by field_simp, e8_S h3]
  field_simp; ring

theorem X0_S' {z : ℂ} (hz : 0 < z.im) : X0 (-1 / z) = X0 z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h0 := eta_ne hz
  unfold X0
  rw [X0_S hz, e8_S hz]
  field_simp

theorem A_mult (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Multipliable (fun n : ℕ => (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * n + 1))) := by
  have hy (n : ℕ) : x ^ (2 * n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1.le (by omega)
  have hyq (n : ℕ) : x ^ (2 * n + 1) ≤ x := by
    simpa using pow_le_pow_of_le_one hx0 hx1.le (show 1 ≤ 2 * n + 1 by omega)
  have hd (n : ℕ) : 0 < 1 - x ^ (2 * n + 1) := by linarith [hyq n]
  have hsum : Summable (fun n : ℕ => 2 * x ^ (2 * n + 1) / (1 - x ^ (2 * n + 1))) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (by positivity) (hd n).le) (fun n => ?_)
      ((summable_geometric_of_lt_one hx0 hx1).mul_left (2 / (1 - x)))
    calc 2 * x ^ (2 * n + 1) / (1 - x ^ (2 * n + 1)) ≤ 2 * x ^ (2 * n + 1) / (1 - x) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [hyq n])
      _ ≤ 2 * x ^ n / (1 - x) := div_le_div_of_nonneg_right (by linarith [hy n]) (by linarith)
      _ = 2 / (1 - x) * x ^ n := by ring
  refine (Real.multipliable_one_add_of_summable hsum).congr fun n => ?_
  have := (hd n).ne'
  field_simp; ring

theorem A_ofReal (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hP : P (x : ℂ) ≠ 0) :
    ((OMA.S_oeis_a058265.A x : ℝ) : ℂ) = P (-(x : ℂ)) / P (x : ℂ) := by
  have hn : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hn' : ‖(-(x : ℂ))‖ < 1 := by rw [norm_neg]; exact hn
  have hprod := (ModularForm.multipliable_one_sub_pow hn').hasProd.div₀
    (ModularForm.multipliable_one_sub_pow hn).hasProd hP
  have hmap := (A_mult x hx0 hx1).map_tprod Complex.ofRealHom Complex.continuous_ofReal
  unfold OMA.S_oeis_a058265.A
  change Complex.ofRealHom _ = _
  rw [hmap, P, P, ← hprod.tprod_eq]
  have hne (n : ℕ) : (1 : ℂ) - (x : ℂ) ^ (n + 1) ≠ 0 := by
    intro h
    have : (x : ℂ) ^ (n + 1) = 1 := by linear_combination -h
    have h2 : x ^ (n + 1) = 1 := by exact_mod_cast this
    have : x ^ (n + 1) < 1 := pow_lt_one₀ hx0 hx1 (by omega)
    linarith
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hsupp : Function.mulSupport (fun n : ℕ => (1 - (-(x : ℂ)) ^ (n + 1)) / (1 - (x : ℂ) ^ (n + 1)))
      ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro n hn
    simp only [Function.mem_mulSupport] at hn
    simp only [Set.mem_range]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso; apply hn
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Even.neg_pow ⟨k + 1, by ring⟩]
      exact div_self (by simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] using hne (2 * k + 1))
  rw [← hinj.tprod_eq hsupp]
  congr 1; funext k
  simp only [Complex.ofRealHom_eq_coe]
  push_cast
  rw [Odd.neg_pow ⟨k, rfl⟩]
  ring

theorem side {z : ℂ} (hz : 0 < z.im) (x : ℝ) (hx : Eq6 z ^ 3 = (x : ℂ)) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    X1 z / X0 z = (1 / ((OMA.S_oeis_a058265.A x : ℝ) : ℂ)) ^ 8 ∧
      (OMA.S_oeis_a058265.A x : ℝ) ≠ 0 := by
  have h2 : 0 < (z / 2).im := by simp; linarith
  have h3 : 0 < ((z + 1) / 2).im := by simp; linarith
  have hPa := P_ne h2
  have hPb := P_ne h3
  rw [q2 z, hx] at hPa
  rw [q4 z, hx] at hPb
  have hA := A_ofReal x hx0 hx1 hPa
  obtain ⟨hr, _⟩ := X_ratio hz
  refine ⟨?_, ?_⟩
  · rw [hr, hA, hx]; congr 1; field_simp
  · intro h0
    have : ((OMA.S_oeis_a058265.A x : ℝ) : ℂ) = 0 := by rw [h0]; simp
    rw [hA] at this
    exact div_ne_zero hPb hPa this

theorem final : OMA.R_oeis_a058265_R1.H1 := by
  intro t ht
  dsimp only
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = I * t := ⟨_, rfl⟩
  have hz : 0 < z.im := by rw [hzdef]; simp [ht]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hinv : -1 / z = I / t := by
    rw [hzdef, div_eq_div_iff (mul_ne_zero I_ne_zero ht0) ht0]
    linear_combination (-(t : ℂ)) * I_sq
  have hz' : 0 < (-1 / z).im := by
    rw [hinv, Complex.div_ofReal_im]; simp; positivity
  have ex : Eq6 z ^ 3 = ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [Eq6, ← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1
    rw [hzdef]; push_cast; linear_combination (↑π * ↑t) * I_sq
  have ey : Eq6 (-1 / z) ^ 3 = ((Real.exp (-(π / t)) : ℝ) : ℂ) := by
    rw [Eq6, ← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1
    rw [hinv]; push_cast
    field_simp
    linear_combination I_sq
  have hx1 : Real.exp (-(π * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hy1 : Real.exp (-(π / t)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < π / t := div_pos Real.pi_pos ht
    linarith)
  obtain ⟨ha, ha0⟩ := side hz _ ex (Real.exp_pos _).le hx1
  obtain ⟨hb, hb0⟩ := side hz' _ ey (Real.exp_pos _).le hy1
  rw [X1_S hz, X0_S' hz] at hb
  have hD := D_eq_zero hz
  have hX0 := (X_ratio hz).2
  unfold D at hD
  have key : (1 / ((OMA.S_oeis_a058265.A (Real.exp (-(π * t))) : ℝ) : ℂ)) ^ 8 +
      (1 / ((OMA.S_oeis_a058265.A (Real.exp (-(π / t))) : ℝ) : ℂ)) ^ 8 = 1 := by
    rw [← ha, ← hb, ← add_div, div_eq_one_iff_eq hX0]
    linear_combination -hD
  have keyR : (1 / OMA.S_oeis_a058265.A (Real.exp (-(π * t)))) ^ 8 +
      (1 / OMA.S_oeis_a058265.A (Real.exp (-(π / t)))) ^ 8 = 1 := by
    exact_mod_cast key
  field_simp at keyR
  linear_combination keyR

end OMA.Th8

theorem OMA.solution : OMA.R_oeis_a058265_R1.H1 := OMA.Th8.final
