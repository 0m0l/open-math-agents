import OMAStatements.S_mo_112295
import Mathlib

-- Problem: mo-112295
-- Upstream: https://mathoverflow.net/questions/112295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux112295

open Complex Real OMA.S_mo_112295

noncomputable def qf (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (π * I * τ * ((p.1 : ℂ) ^ 2 + p.1 * p.2 + (p.2 : ℂ) ^ 2))

lemma summable_qf {τ : ℂ} (hτ : 0 < τ.im) : Summable (qf τ) := by
  have h0 : Summable (fun n : ℤ => ‖jacobiTheta₂_term n 0 (τ / 2)‖) :=
    ((summable_jacobiTheta₂_term_iff 0 (τ / 2)).mpr (by simpa using hτ)).norm
  have h := h0.mul_of_nonneg h0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded h ?_
  rintro ⟨a, b⟩
  simp only [qf, norm_jacobiTheta₂_term, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (π * I * τ * ((a : ℂ) ^ 2 + a * b + (b : ℂ) ^ 2)).re
      = -π * τ.im * ((a : ℝ) ^ 2 + a * b + b ^ 2) := by
    have : ((a : ℂ) ^ 2 + a * b + (b : ℂ) ^ 2) = (((a : ℝ) ^ 2 + a * b + b ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : ∀ r : ℝ, (π * I * τ * (r : ℂ)).re = -π * τ.im * r := by
      intro r; simp [mul_re, mul_im]
    rw [this, e2]
  rw [e]
  have h2 : (τ / 2).im = τ.im / 2 := by simp
  rw [h2]; simp only [zero_im]
  have := mul_nonneg (mul_pos Real.pi_pos hτ).le (sq_nonneg ((a : ℝ) + b))
  nlinarith

lemma inner_sum (z τ : ℂ) : ∑' n : ℤ, jacobiTheta₂_term n z τ =
    1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * z ^ 2 / τ) *
      ∑' n : ℤ, jacobiTheta₂_term n (z / τ) (-1 / τ) :=
  jacobiTheta₂_functional_equation z τ

lemma im_pos_aux {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < normSq τ := normSq_pos.mpr (by rintro rfl; simp at hτ)
  have : (-1 / τ).im = τ.im / normSq τ := by rw [div_im]; simp; ring
  rw [this]; positivity

lemma T_transform {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' p, qf τ p = 1 / (-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * (3 * τ / 4)) ^ (1 / 2 : ℂ)) *
      ∑' p, qf (-4 / (3 * τ)) p := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hσ' : 0 < (-1 / τ).im := im_pos_aux hτ
  have h34 : 0 < (3 * τ / 4).im := by
    have : (3 * τ / 4).im = 3 * τ.im / 4 := by simp
    rw [this]; positivity
  have hσ : 0 < (-4 / (3 * τ)).im := by
    have : (-4 / (3 * τ)) = -1 / (3 * τ / 4) := by field_simp
    rw [this]; exact im_pos_aux h34
  set C1 := 1 / (-I * τ) ^ (1 / 2 : ℂ)
  set C2 := 1 / (-I * (3 * τ / 4)) ^ (1 / 2 : ℂ)
  set σ := -4 / (3 * τ)
  -- Step A
  have hA : ∀ x : ℤ, ∑' y : ℤ, qf τ (x, y) =
      C1 * ∑' m : ℤ, jacobiTheta₂_term x 0 (3 * τ / 4) * jacobiTheta₂_term m (x / 2) (-1 / τ) := by
    intro x
    have h1 : ∀ y : ℤ, qf τ (x, y) = cexp (π * I * τ * x ^ 2) * jacobiTheta₂_term y (τ * x / 2) τ := by
      intro y; simp only [qf, jacobiTheta₂_term]; rw [← Complex.exp_add]; congr 1; ring
    rw [tsum_congr h1, tsum_mul_left, inner_sum, tsum_mul_left]
    have h2 : τ * x / 2 / τ = x / 2 := by field_simp
    have h3 : jacobiTheta₂_term x 0 (3 * τ / 4) =
        cexp (π * I * τ * x ^ 2) * cexp (-π * I * (τ * x / 2) ^ 2 / τ) := by
      rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; field_simp; ring
    rw [h2, h3]; ring
  -- Step B
  have hB : ∀ m : ℤ, ∑' x : ℤ, jacobiTheta₂_term x 0 (3 * τ / 4) * jacobiTheta₂_term m (x / 2) (-1 / τ)
      = C2 * ∑' k : ℤ, qf σ (m, k) := by
    intro m
    have h1 : ∀ x : ℤ, jacobiTheta₂_term x 0 (3 * τ / 4) * jacobiTheta₂_term m (x / 2) (-1 / τ)
        = cexp (-π * I * m ^ 2 / τ) * jacobiTheta₂_term x (m / 2) (3 * τ / 4) := by
      intro x; simp only [jacobiTheta₂_term]; rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp; ring
    rw [tsum_congr h1, tsum_mul_left, inner_sum, ← (Equiv.neg ℤ).tsum_eq (fun k => qf σ (m, k))]
    have h2 : ∀ k : ℤ, qf σ (m, (Equiv.neg ℤ) k) =
        cexp (-π * I * m ^ 2 / τ) * cexp (-π * I * ((m : ℂ) / 2) ^ 2 / (3 * τ / 4)) *
          jacobiTheta₂_term k (m / 2 / (3 * τ / 4)) (-1 / (3 * τ / 4)) := by
      intro k
      simp only [qf, jacobiTheta₂_term, σ, Equiv.neg_apply]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp; ring
    rw [tsum_congr h2, tsum_mul_left]; ring
  -- summability for the swap
  have hS : Summable (Function.uncurry fun (x m : ℤ) =>
      jacobiTheta₂_term x 0 (3 * τ / 4) * jacobiTheta₂_term m (x / 2) (-1 / τ)) := by
    have s1 := ((summable_jacobiTheta₂_term_iff 0 (3 * τ / 4)).mpr h34).norm
    have s2 := ((summable_jacobiTheta₂_term_iff 0 (-1 / τ)).mpr hσ').norm
    have h := s1.mul_of_nonneg s2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine Summable.of_norm_bounded h ?_
    rintro ⟨x, m⟩
    simp only [Function.uncurry, norm_mul]
    apply le_of_eq; congr 1
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]; simp
  rw [(summable_qf hτ).tsum_prod, tsum_congr hA, tsum_mul_left, ← hS.tsum_comm, tsum_congr hB,
    tsum_mul_left, (summable_qf hσ).tsum_prod]
  ring

lemma qf_sub_two (τ : ℂ) (p : ℤ × ℤ) : qf (τ - 2) p = qf τ p := by
  obtain ⟨a, b⟩ := p
  simp only [qf]
  have : π * I * (τ - 2) * ((a : ℂ) ^ 2 + a * b + (b : ℂ) ^ 2) =
      π * I * τ * ((a : ℂ) ^ 2 + a * b + (b : ℂ) ^ 2) +
        ((-(a ^ 2 + a * b + b ^ 2) : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [this, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma T_zero : ∑' p, qf (1 + I * (((√3)⁻¹ : ℝ) : ℂ)) p = 0 := by
  set s : ℝ := (√3)⁻¹ with hsdef
  have hs : s ^ 2 = 1 / 3 := by
    rw [hsdef, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs' : (s : ℂ) ^ 2 = 1 / 3 := by rw [← ofReal_pow, hs]; norm_num
  set τ : ℂ := 1 + I * (s : ℂ) with hτdef
  have hsp : 0 < s := by positivity
  have hτ : 0 < τ.im := by simp [hτdef, hsp]
  have hτ0 : τ ≠ 0 := by rintro h; rw [h] at hτ; simp at hτ
  have hσ : -4 / (3 * τ) = τ - 2 := by
    rw [div_eq_iff (by simpa using hτ0)]
    rw [hτdef]
    linear_combination 3 * hs' - 3 * (s : ℂ) ^ 2 * I_sq
  have key := T_transform hτ
  rw [hσ, tsum_congr (qf_sub_two τ)] at key
  by_contra hS
  set A := (-I * τ) ^ (1 / 2 : ℂ) with hA
  set B := (-I * (3 * τ / 4)) ^ (1 / 2 : ℂ) with hB
  have hc : 1 / A * (1 / B) = 1 := mul_right_cancel₀ hS (by rw [one_mul]; exact key.symm)
  have hA2 : A ^ 2 = -I * τ := by
    have := cpow_nat_inv_pow (-I * τ) two_ne_zero
    simp [hA]
  have hB2 : B ^ 2 = -I * (3 * τ / 4) := by
    have := cpow_nat_inv_pow (-I * (3 * τ / 4)) two_ne_zero
    simp [hB]
  have hAB : A * B = 1 := by
    have h0 : A * B ≠ 0 := by
      intro h0
      rw [one_div_mul_one_div, h0] at hc; simp at hc
    rw [one_div_mul_one_div] at hc
    rw [div_eq_iff h0, one_mul] at hc
    exact hc.symm
  have E : (-I * τ) * (-I * (3 * τ / 4)) = 1 := by
    rw [← hA2, ← hB2, ← mul_pow, hAB, one_pow]
  have τsq : τ ^ 2 = 2 / 3 + 2 * I * s := by
    rw [hτdef]; linear_combination (s : ℂ) ^ 2 * I_sq - hs'
  have E2 : (-I * τ) * (-I * (3 * τ / 4)) = I ^ 2 * (3 / 4) * τ ^ 2 := by ring
  rw [E2, I_sq, τsq] at E
  have := congrArg Complex.re E
  simp at this
  norm_num at this

noncomputable def vec (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + b • (!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))

lemma vec_0 (a b : ℤ) : vec a b 0 = a + b / 2 := by simp [vec]; ring
lemma vec_1 (a b : ℤ) : vec a b 1 = b * √3 / 2 := by simp [vec]; ring

lemma norm_vec (a b : ℤ) : ‖vec a b‖ ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, vec_0, vec_1]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination ((b : ℝ) ^ 2 / 4) * this

lemma mem_hex (x : EuclideanSpace ℝ (Fin 2)) : x ∈ hexLattice ↔ ∃ a b : ℤ, vec a b = x := by
  simp [hexLattice, Submodule.mem_span_pair, vec]

lemma vec_inj {a b c d : ℤ} (h : vec a b = vec c d) : a = c ∧ b = d := by
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) h) 1
  simp only [vec_0, vec_1] at h0 h1
  have h3 : (0 : ℝ) < √3 := by positivity
  have hbd : (b : ℝ) = d := by
    have : ((b : ℝ) - d) * √3 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hac : (a : ℝ) = c := by rw [hbd] at h0; linarith
  exact ⟨by exact_mod_cast hac, by exact_mod_cast hbd⟩

noncomputable def E : ℤ × ℤ ≃ hexLattice :=
  Equiv.ofBijective (fun p => (⟨vec p.1 p.2, (mem_hex _).2 ⟨p.1, p.2, rfl⟩⟩ : hexLattice))
    ⟨fun p q h => by
      have := vec_inj (Subtype.ext_iff.mp h)
      exact Prod.ext this.1 this.2,
     fun ⟨x, hx⟩ => by
      obtain ⟨a, b, rfl⟩ := (mem_hex x).1 hx
      exact ⟨(a, b), rfl⟩⟩

lemma E_apply (p : ℤ × ℤ) : ((E p : hexLattice) : EuclideanSpace ℝ (Fin 2)) = vec p.1 p.2 := rfl

lemma theta_eq (τ : ℂ) : theta hexLattice τ = ∑' p, qf τ p := by
  rw [theta, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [E_apply, norm_vec, qf]
  push_cast; rfl

lemma part1 : ¬ ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ w ≠ 0 ∧ inner ℝ v w = 0 ∧
    hexLattice = (Submodule.span ℤ {v, w}).toAddSubgroup := by
  rintro ⟨v, w, -, -, hvw, h⟩
  have hv : v ∈ hexLattice := by
    rw [h]; exact Submodule.subset_span (by simp)
  have hw : w ∈ hexLattice := by
    rw [h]; exact Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := (mem_hex v).1 hv
  obtain ⟨c, d, hcd⟩ := (mem_hex w).1 hw
  have nv : inner ℝ v v = ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [real_inner_self_eq_norm_sq, ← hab, norm_vec]; push_cast; ring
  have nw : inner ℝ w w = ((c ^ 2 + c * d + d ^ 2 : ℤ) : ℝ) := by
    rw [real_inner_self_eq_norm_sq, ← hcd, norm_vec]; push_cast; ring
  have m1 : vec 1 0 ∈ hexLattice := (mem_hex _).2 ⟨1, 0, rfl⟩
  have m2 : vec 0 1 ∈ hexLattice := (mem_hex _).2 ⟨0, 1, rfl⟩
  rw [h] at m1 m2
  obtain ⟨α, β, h1⟩ := Submodule.mem_span_pair.1 m1
  obtain ⟨γ, δ, h2⟩ := Submodule.mem_span_pair.1 m2
  have hin : inner ℝ (vec 1 0) (vec 0 1) = 1 / 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, vec_0, vec_1]
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  rw [← h1, ← h2, ← Int.cast_smul_eq_zsmul ℝ α, ← Int.cast_smul_eq_zsmul ℝ β,
    ← Int.cast_smul_eq_zsmul ℝ γ, ← Int.cast_smul_eq_zsmul ℝ δ] at hin
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvw, hwv, nv, nw,
    conj_trivial] at hin
  have : (1 : ℝ) = ((2 * (α * γ * (a ^ 2 + a * b + b ^ 2) + β * δ * (c ^ 2 + c * d + d ^ 2)) : ℤ) : ℝ) := by
    push_cast; push_cast at hin; linarith
  have : (1 : ℤ) = 2 * (α * γ * (a ^ 2 + a * b + b ^ 2) + β * δ * (c ^ 2 + c * d + d ^ 2)) := by
    exact_mod_cast this
  omega

end OMA.Aux112295

theorem OMA.solution : type_of% @OMA.S_mo_112295.main := by
  refine ⟨OMA.Aux112295.part1, 1 + Complex.I * (((√3)⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · simp
  · rw [OMA.Aux112295.theta_eq]; exact OMA.Aux112295.T_zero
