import OMAStatements.S_mo_422745
import Mathlib

namespace OMA.W240

noncomputable def gC (z : ℂ) : ℂ := Complex.exp (-(1 - z)⁻¹) / (1 + z) ^ 2

noncomputable def cf (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n gC 0

noncomputable def a (n : ℕ) : ℝ := (cf n).re

noncomputable def F (x : ℝ) : ℝ := expNegInvGlue (1 - x) / (1 + x) ^ 2

noncomputable def F0 (x : ℝ) : ℝ := Real.exp (-(1 - x)⁻¹) / (1 + x) ^ 2

theorem gC_diff : DifferentiableOn ℂ gC (Metric.ball 0 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hz' : ‖z‖ < 1 := by simpa using hz
  have h1 : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz'; simp at hz'
  have h2 : (1 + z) ^ 2 ≠ 0 := by
    intro h
    have h' : 1 + z = 0 := by simpa using h
    have : z = -1 := by linear_combination h'
    rw [this] at hz'; simp at hz'
  unfold gC
  exact DifferentiableAt.div
    (DifferentiableAt.cexp (((differentiableAt_const _).sub differentiableAt_id).inv h1).neg)
    (by fun_prop) h2

theorem hsC (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun n => cf n * z ^ n) (gC z) := by
  have h := Complex.hasSum_taylorSeries_on_ball (f := gC) (c := 0) (r := 1) (z := z) gC_diff
    (by simpa using hz)
  have e : (fun n : ℕ => cf n * z ^ n)
      = (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n gC 0) := by
    funext n
    simp only [cf, sub_zero, smul_eq_mul]
    ring
  rw [e]
  exact h

theorem hsR (x : ℝ) (hx : |x| < 1) : HasSum (fun n => a n * x ^ n) (F0 x) := by
  have h := Complex.hasSum_re (hsC (x : ℂ) (by simpa using hx))
  have e1 : (gC (x : ℂ)).re = F0 x := by
    have : gC (x : ℂ) = ((F0 x : ℝ) : ℂ) := by
      simp only [gC, F0]
      push_cast
      rfl
    rw [this, Complex.ofReal_re]
  rw [e1] at h
  convert h using 2 with n
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rfl

theorem abs_summable (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ => |a n| * r ^ n) := by
  have h := (hsC (r : ℂ) (by simpa [abs_of_nonneg h0] using h1)).summable
  have h' := summable_norm_iff.mpr h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h'
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)

theorem unbdd (M : ℝ) : ¬ ∀ n, |a n| ≤ M := by
  intro hM
  set M' : ℝ := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  have hMM : ∀ n, |a n| ≤ M' := fun n => (hM n).trans (le_max_left _ _)
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := by
    simp
  set δ : ℝ := Real.exp (-1) / (2 * M') with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith
  have hx : |(-1 + δ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hs := hsR (-1 + δ) hx
  have hg : HasSum (fun n : ℕ => M' * (1 - δ) ^ n) (M' * (1 - (1 - δ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left M'
  have hb := hs.norm_le_of_bounded hg (fun n => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    have : |(-1 + δ)| = 1 - δ := by
      rw [abs_of_neg (by linarith)]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hMM n) (by have : 0 ≤ 1 - δ := by linarith
                                                 positivity))
  have hF : Real.exp (-1) / δ ^ 2 ≤ F0 (-1 + δ) := by
    unfold F0
    have e1 : (1 + (-1 + δ)) = δ := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h2 : (1 : ℝ) ≤ 1 - (-1 + δ) := by linarith
    have := inv_le_one_of_one_le₀ h2
    linarith
  rw [Real.norm_eq_abs] at hb
  have hb' := (le_abs_self _).trans hb
  have e2 : M' * (1 - (1 - δ))⁻¹ = M' / δ := by
    rw [sub_sub_cancel]; rfl
  rw [e2] at hb'
  have h3 := hF.trans hb'
  rw [div_le_div_iff₀ (by positivity) hδ0] at h3
  have h4 : Real.exp (-1) ≤ M' * δ := by
    have : Real.exp (-1) * δ ≤ (M' * δ) * δ := by nlinarith
    exact le_of_mul_le_mul_right this hδ0
  have h5 : M' * δ = Real.exp (-1) / 2 := by
    rw [hδ]; field_simp
  linarith

theorem F_eq (x : ℝ) (hx : x < 1) : F x = F0 x := by
  unfold F F0
  have : ¬ (1 - x ≤ 0) := by linarith
  simp [expNegInvGlue, this]

theorem F_cd (k : ℕ) (x : ℝ) (hx : 0 ≤ x) : ContDiffAt ℝ k F x := by
  unfold F
  have h1 : ContDiffAt ℝ k (fun x : ℝ => expNegInvGlue (1 - x)) x :=
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun x : ℝ => (1 + x) ^ 2) x := by fun_prop
  exact h1.div h2 (by positivity)

theorem F_flat (k : ℕ) : iteratedDerivWithin k F (Set.Icc 0 1) 1 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (F_cd k 1 (by norm_num))
    (by norm_num)]
  rw [← iteratedDerivWithin_eq_iteratedDeriv (s := Set.Icc 1 2) (uniqueDiffOn_Icc (by norm_num))
    (F_cd k 1 (by norm_num)) (by norm_num)]
  have he : Set.EqOn F (fun _ => (0 : ℝ)) (Set.Icc 1 2) := by
    intro x hx
    have : 1 - x ≤ 0 := by linarith [hx.1]
    simp [F, expNegInvGlue.zero_of_nonpos this]
  rw [iteratedDerivWithin_congr he (by norm_num)]
  simp

end OMA.W240


theorem OMA.solution : type_of% @OMA.S_mo_422745.main := by
  intro h
  have key := h OMA.W240.a OMA.W240.F OMA.W240.abs_summable ?_ ?_ ?_ OMA.W240.F_flat
  · obtain ⟨L, hL⟩ := key
    have hb := Metric.isBounded_range_of_tendsto _ hL
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    apply OMA.W240.unbdd (2 * C)
    intro n
    have h1 := hC _ ⟨n + 1, rfl⟩
    have h2 := hC _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at h1 h2
    have : OMA.W240.a n = (∑ i ∈ Finset.range (n + 1), OMA.W240.a i)
        - ∑ i ∈ Finset.range n, OMA.W240.a i := by
      rw [Finset.sum_range_succ]; ring
    rw [this]
    have := abs_sub (∑ i ∈ Finset.range (n + 1), OMA.W240.a i) (∑ i ∈ Finset.range n, OMA.W240.a i)
    linarith
  · intro r hr hs
    apply OMA.W240.unbdd (∑' n : ℕ, |OMA.W240.a n| * r ^ n)
    intro n
    have h1 : |OMA.W240.a n| ≤ |OMA.W240.a n| * r ^ n :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr.le)
    exact h1.trans (hs.le_tsum n (fun j _ => by positivity))
  · intro x hx
    rw [OMA.W240.F_eq x hx.2]
    exact OMA.W240.hsR x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  · intro k x hx
    exact (OMA.W240.F_cd k x hx.1).contDiffWithinAt
