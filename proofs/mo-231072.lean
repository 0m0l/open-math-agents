import OMAStatements.S_mo_231072

/-!
Proof of `OMA.S_mo_231072.main`: complete C*-algebraic classification of the quantized
2-sphere relations via ladder operators, continuous functional calculus (`cfc`), and matrix units.
-/

namespace OMA.S_mo_231072.Proof

open Complex
open scoped Matrix

section AlgebraicAndSpectral

variable {A : Type} [CStarAlgebra A]

private lemma rel_cyclic {R : ℝ} {x₁ x₂ x₃ : A}
    (h : FuzzySphereRelations R x₁ x₂ x₃) :
    FuzzySphereRelations R x₂ x₃ x₁ := by
  rcases h with ⟨h1, h2, h3, h12, h23, h31, hsq⟩
  refine ⟨h2, h3, h1, h23, h31, h12, ?_⟩
  calc
    x₂ ^ 2 + x₃ ^ 2 + x₁ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
      rw [add_comm (x₂ ^ 2 + x₃ ^ 2) (x₁ ^ 2), add_assoc]
    _ = ((R ^ 2 - 1 : ℝ) : ℂ) • (1 : A) := hsq

private lemma algebraMap_real_eq_smul (r : ℝ) :
    algebraMap ℝ A r = (r : ℂ) • (1 : A) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A r]
  simp [Algebra.smul_def]

private lemma x3_mul_e {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃) :
    let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
    x₃ * e = e * (x₃ + (2 : ℂ) • (1 : A)) := by
  rcases h with ⟨_, _, _, _, h23, h31, _⟩
  intro e
  have h1 : x₃ * x₁ = x₁ * x₃ + ((2 : ℂ) * Complex.I) • x₂ :=
    eq_add_of_sub_eq' h31
  have h2 : x₃ * x₂ = x₂ * x₃ - ((2 : ℂ) * Complex.I) • x₁ := by
    have h23' : x₃ * x₂ - x₂ * x₃ = -(((2 : ℂ) * Complex.I) • x₁) := by
      rw [← neg_sub, h23]
    rw [sub_eq_add_neg] at h23' ⊢
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg] using h23')
  dsimp [e]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1, h2, smul_add,
    smul_sub, smul_smul]
  have hI2 : (1 / 2 : ℂ) * Complex.I * ((2 : ℂ) * Complex.I) = (-1 : ℂ) := by
    calc (1 / 2 : ℂ) * Complex.I * ((2 : ℂ) * Complex.I) = Complex.I * Complex.I := by ring
    _ = -1 := Complex.I_mul_I
  rw [hI2]
  module

private lemma four_f_mul_e {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃) :
    let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
    let f : A := (1 / 2 : ℂ) • (x₁ - Complex.I • x₂)
    (4 : ℂ) • (f * e) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ + 1) ^ 2 := by
  rcases h with ⟨_, _, _, h12, _, _, hsq⟩
  intro e f
  have hfe : (4 : ℂ) • (f * e) = (x₁ - Complex.I • x₂) * (x₁ + Complex.I • x₂) := by
    dsimp [e, f]
    rw [smul_mul_smul_comm, smul_smul]
    norm_num
  rw [hfe]
  have hexp : (x₁ - Complex.I • x₂) * (x₁ + Complex.I • x₂) =
      x₁ ^ 2 + x₂ ^ 2 + Complex.I • (x₁ * x₂ - x₂ * x₁) := by
    rw [sub_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, pow_two]
    module
  rw [hexp, h12]
  have hxy : x₁ ^ 2 + x₂ ^ 2 = ((R ^ 2 - 1 : ℝ) : ℂ) • (1 : A) - x₃ ^ 2 :=
    eq_sub_of_add_eq hsq
  rw [hxy]
  simp only [smul_smul]
  have hI : Complex.I * ((2 : ℂ) * Complex.I) = (-2 : ℂ) := by
    calc Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
    _ = -2 := by rw [Complex.I_mul_I]; ring
  rw [hI]
  have hsq3 : (x₃ + 1) ^ 2 = x₃ ^ 2 + (2 : ℂ) • x₃ + (1 : A) := by
    calc
      (x₃ + 1) ^ 2 = (x₃ + 1) * (x₃ + 1) := pow_two _
      _ = x₃ * x₃ + (x₃ + x₃) + 1 := by simp only [add_mul, mul_add, one_mul, mul_one]; abel
      _ = x₃ ^ 2 + (2 : ℂ) • x₃ + (1 : A) := by rw [← pow_two, ← two_smul ℂ x₃]
  rw [hsq3]
  push_cast
  module

private lemma four_e_mul_f {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃) :
    let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
    let f : A := (1 / 2 : ℂ) • (x₁ - Complex.I • x₂)
    (4 : ℂ) • (e * f) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ - 1) ^ 2 := by
  rcases h with ⟨_, _, _, h12, _, _, hsq⟩
  intro e f
  have hef : (4 : ℂ) • (e * f) = (x₁ + Complex.I • x₂) * (x₁ - Complex.I • x₂) := by
    dsimp [e, f]
    rw [smul_mul_smul_comm, smul_smul]
    norm_num
  rw [hef]
  have hexp : (x₁ + Complex.I • x₂) * (x₁ - Complex.I • x₂) =
      x₁ ^ 2 + x₂ ^ 2 - Complex.I • (x₁ * x₂ - x₂ * x₁) := by
    rw [add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, pow_two]
    module
  rw [hexp, h12]
  have hxy : x₁ ^ 2 + x₂ ^ 2 = ((R ^ 2 - 1 : ℝ) : ℂ) • (1 : A) - x₃ ^ 2 :=
    eq_sub_of_add_eq hsq
  rw [hxy]
  simp only [smul_smul]
  have hI : Complex.I * ((2 : ℂ) * Complex.I) = (-2 : ℂ) := by
    calc Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
    _ = -2 := by rw [Complex.I_mul_I]; ring
  rw [hI]
  have hsq3 : (x₃ - 1) ^ 2 = x₃ ^ 2 - (2 : ℂ) • x₃ + (1 : A) := by
    calc
      (x₃ - 1) ^ 2 = (x₃ - 1) * (x₃ - 1) := pow_two _
      _ = x₃ * x₃ - (x₃ + x₃) + 1 := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      _ = x₃ ^ 2 - (2 : ℂ) • x₃ + (1 : A) := by rw [← pow_two, ← two_smul ℂ x₃]
  rw [hsq3]
  push_cast
  module

private lemma star_e_eq_f {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃) :
    star ((1 / 2 : ℂ) • (x₁ + Complex.I • x₂)) = (1 / 2 : ℂ) • (x₁ - Complex.I • x₂) := by
  rcases h with ⟨h1, h2, _, _⟩
  rw [star_smul, star_add, star_smul, h1.star_eq, h2.star_eq]
  simp [sub_eq_add_neg]

private lemma abs_le_norm_cfc {a : A} (ha : IsSelfAdjoint a) {f : ℝ → ℝ}
    (hf : Continuous f) {r : ℝ} (hr : r ∈ spectrum ℝ a) :
    |f r| ≤ ‖cfc f a‖ := by
  rw [cfc_apply f a ha hf.continuousOn]
  let F : C(↑(spectrum ℝ a), ℝ) := ⟨(spectrum ℝ a).domRestrict f, hf.continuousOn.domRestrict⟩
  change |f r| ≤ ‖(cfcHom ha) F‖
  rw [norm_cfcHom a F ha]
  simpa [F] using ContinuousMap.norm_coe_le_norm F ⟨r, hr⟩

private lemma spec_eval_eq_zero {a : A} (ha : IsSelfAdjoint a) (r : ℝ)
    (hr : r ∈ spectrum ℝ a) (p : ℝ → ℝ) (hp : Continuous p) (C₀ : ℝ) (hC₀pos : 0 ≤ C₀)
    (hC₀ : ∀ v : A, ‖cfc p a * v‖ ≤ C₀ * ‖(a - algebraMap ℝ A r) * v‖) :
    p r = 0 := by
  have hbound : ∀ n : ℕ, 1 ≤ n → |p r| ≤ C₀ / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let g : ℝ → ℝ := fun t => max 0 (1 - (n : ℝ) * |t - r|)
    have hg : Continuous g := by fun_prop
    have hgr : g r = 1 := by simp [g]
    let v : A := cfc g a
    have hmul_p : cfc p a * v = cfc (fun t => p t * g t) a := by
      dsimp [v]
      rw [← cfc_mul p g a hp.continuousOn hg.continuousOn]
    have hmul_q : (a - algebraMap ℝ A r) * v = cfc (fun t => (t - r) * g t) a := by
      have hq : cfc (fun t : ℝ => t - r) a = a - algebraMap ℝ A r := by
        rw [show (fun t : ℝ => t - r) = (fun t : ℝ => id t - (fun _ : ℝ => r) t) from rfl,
          cfc_sub id (fun _ : ℝ => r) a continuous_id.continuousOn continuous_const.continuousOn,
          cfc_id ℝ a ha, cfc_const r a ha]
      rw [← hq]
      dsimp [v]
      rw [← cfc_mul (fun t : ℝ => t - r) g a (by fun_prop) hg.continuousOn]
    have hlow : |p r| ≤ ‖cfc (fun t => p t * g t) a‖ := by
      have := abs_le_norm_cfc ha (hp.mul hg) hr
      change |p r * g r| ≤ ‖cfc (fun t => p t * g t) a‖ at this
      simpa [hgr] using this
    have hhigh : ‖cfc (fun t => (t - r) * g t) a‖ ≤ 1 / (n : ℝ) := by
      apply norm_cfc_le (by positivity)
      intro t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ g t from le_max_left 0 _)]
      by_cases hle : 1 - (n : ℝ) * |t - r| ≤ 0
      · simp [g, hle]
      · push Not at hle
        have h1 : |t - r| ≤ 1 / (n : ℝ) := by
          rw [le_div_iff₀' hn_pos]
          linarith
        have h2 : g t ≤ 1 := by
          apply max_le zero_le_one
          have : 0 ≤ (n : ℝ) * |t - r| := by positivity
          linarith
        calc
          |t - r| * g t ≤ (1 / (n : ℝ)) * 1 :=
            mul_le_mul h1 h2 (le_max_left 0 _) (by positivity)
          _ = 1 / (n : ℝ) := mul_one _
    calc
      |p r| ≤ ‖cfc p a * v‖ := by rw [hmul_p]; exact hlow
      _ ≤ C₀ * ‖(a - algebraMap ℝ A r) * v‖ := hC₀ v
      _ = C₀ * ‖cfc (fun t => (t - r) * g t) a‖ := by rw [hmul_q]
      _ ≤ C₀ * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hhigh hC₀pos
      _ = C₀ / (n : ℝ) := by ring
  have hzero : |p r| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / max C₀ 1 by positivity)
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hCmax : C₀ ≤ max C₀ 1 := le_max_left _ _
    have hCmax_pos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbn := hbound (n + 1) h1
    apply le_of_lt
    calc
      |p r| ≤ C₀ / ((n + 1 : ℕ) : ℝ) := hbn
      _ ≤ max C₀ 1 * (1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]
        push_cast
        exact mul_le_mul_of_nonneg_right hCmax (by positivity)
      _ < max C₀ 1 * (ε / max C₀ 1) := by
        apply mul_lt_mul_of_pos_left _ hCmax_pos
        simpa using hn
      _ = ε := mul_div_cancel₀ ε hCmax_pos.ne'
      _ = 0 + ε := (zero_add ε).symm
  exact abs_nonpos_iff.mp hzero

private lemma spec_step_up_not_mem {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃)
    {r : ℝ} (hr : r ∈ spectrum ℝ x₃) (hr2 : r + 2 ∉ spectrum ℝ x₃) :
    (r + 1) ^ 2 = R ^ 2 := by
  have hx3 : IsSelfAdjoint x₃ := h.2.2.1
  let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
  let f : A := (1 / 2 : ℂ) • (x₁ - Complex.I • x₂)
  have hu : IsUnit (algebraMap ℝ A (r + 2) - x₃) := by
    rw [spectrum.mem_iff] at hr2
    exact not_not.mp hr2
  obtain ⟨u, hu_eq⟩ := hu
  let b : A := -((u⁻¹ : Aˣ) : A)
  have hb : b * (x₃ - algebraMap ℝ A (r + 2)) = 1 := by
    have hsub : x₃ - algebraMap ℝ A (r + 2) = -(u : A) := by
      rw [hu_eq]
      abel
    rw [hsub]
    dsimp [b]
    simp
  have hcomm : (x₃ - algebraMap ℝ A (r + 2)) * e = e * (x₃ - algebraMap ℝ A r) := by
    rw [algebraMap_real_eq_smul, algebraMap_real_eq_smul]
    have hxe : x₃ * e = e * (x₃ + (2 : ℂ) • (1 : A)) := x3_mul_e h
    change (x₃ - ((r + 2 : ℝ) : ℂ) • (1 : A)) * e = e * (x₃ - (r : ℂ) • (1 : A))
    rw [sub_mul, mul_sub, hxe, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  have he_fac : e = b * e * (x₃ - algebraMap ℝ A r) := by
    calc
      e = (b * (x₃ - algebraMap ℝ A (r + 2))) * e := by rw [hb, one_mul]
      _ = b * ((x₃ - algebraMap ℝ A (r + 2)) * e) := by rw [mul_assoc]
      _ = b * (e * (x₃ - algebraMap ℝ A r)) := by rw [hcomm]
      _ = b * e * (x₃ - algebraMap ℝ A r) := by rw [← mul_assoc]
  let p : ℝ → ℝ := fun t => R ^ 2 - (t + 1) ^ 2
  have hp_cfc : cfc p x₃ = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ + 1) ^ 2 := by
    have hadd : cfc (fun t : ℝ => t + 1) x₃ = x₃ + 1 := by
      rw [show (fun t : ℝ => t + 1) = (fun t : ℝ => id t + (fun _ : ℝ => (1 : ℝ)) t) from rfl,
        cfc_add x₃ id (fun _ : ℝ => (1 : ℝ)) continuous_id.continuousOn continuous_const.continuousOn,
        cfc_id ℝ x₃ hx3, cfc_const (1 : ℝ) x₃ hx3, algebraMap_real_eq_smul]
      simp
    have hsq : cfc (fun t : ℝ => (t + 1) ^ 2) x₃ = (x₃ + 1) ^ 2 := by
      rw [show (fun t : ℝ => (t + 1) ^ 2) = fun t : ℝ => (t + 1) * (t + 1) by ext t; ring,
        cfc_mul (fun t : ℝ => t + 1) (fun t : ℝ => t + 1) x₃ (by fun_prop) (by fun_prop),
        hadd, pow_two]
    dsimp [p]
    rw [show (fun t : ℝ => R ^ 2 - (t + 1) ^ 2) =
        (fun t : ℝ => (fun _ : ℝ => R ^ 2) t - (fun t : ℝ => (t + 1) ^ 2) t) from rfl,
      cfc_sub (fun _ : ℝ => R ^ 2) (fun t : ℝ => (t + 1) ^ 2) x₃ continuous_const.continuousOn
        (by fun_prop),
      cfc_const (R ^ 2) x₃ hx3, algebraMap_real_eq_smul, hsq]
    rw [Complex.coe_smul (R ^ 2) (1 : A)]
  have h4fe : (4 : ℂ) • (f * e) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ + 1) ^ 2 :=
    four_f_mul_e h
  let c : A := (4 : ℂ) • (f * b * e)
  have hC : ∀ v : A, ‖cfc p x₃ * v‖ ≤ ‖c‖ * ‖(x₃ - algebraMap ℝ A r) * v‖ := by
    intro v
    have hfactor : cfc p x₃ = c * (x₃ - algebraMap ℝ A r) := by
      rw [hp_cfc, ← h4fe]
      dsimp only [c]
      calc
        (4 : ℂ) • (f * e) = (4 : ℂ) • (f * (b * e * (x₃ - algebraMap ℝ A r))) := by
          conv_lhs => rw [he_fac]
        _ = (4 : ℂ) • (f * b * e) * (x₃ - algebraMap ℝ A r) := by
          simp only [mul_assoc, smul_mul_assoc]
    rw [hfactor, mul_assoc]
    exact norm_mul_le c _
  have hp0 := spec_eval_eq_zero hx3 r hr p (by fun_prop) ‖c‖ (norm_nonneg c) hC
  dsimp [p] at hp0
  linarith

private lemma spec_step_down_not_mem {R : ℝ} {x₁ x₂ x₃ : A} (h : FuzzySphereRelations R x₁ x₂ x₃)
    {r : ℝ} (hr : r ∈ spectrum ℝ x₃) (hr2 : r - 2 ∉ spectrum ℝ x₃) :
    (r - 1) ^ 2 = R ^ 2 := by
  have hx3 : IsSelfAdjoint x₃ := h.2.2.1
  let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
  let f : A := (1 / 2 : ℂ) • (x₁ - Complex.I • x₂)
  have hu : IsUnit (algebraMap ℝ A (r - 2) - x₃) := by
    rw [spectrum.mem_iff] at hr2
    exact not_not.mp hr2
  obtain ⟨u, hu_eq⟩ := hu
  let c₀ : A := -((u⁻¹ : Aˣ) : A)
  have hc₀ : c₀ * (x₃ - algebraMap ℝ A (r - 2)) = 1 := by
    have hsub : x₃ - algebraMap ℝ A (r - 2) = -(u : A) := by
      rw [hu_eq]
      abel
    rw [hsub]
    dsimp [c₀]
    simp
  have hxe : x₃ * e = e * (x₃ + (2 : ℂ) • (1 : A)) := x3_mul_e h
  have hfx : (x₃ - algebraMap ℝ A (r - 2)) * f = f * (x₃ - algebraMap ℝ A r) := by
    have hxf' : f * x₃ = (x₃ + (2 : ℂ) • (1 : A)) * f := by
      have hs := congrArg star hxe
      have hsf : star e = f := star_e_eq_f h
      rw [star_mul, star_mul, hx3.star_eq, hsf, star_add, hx3.star_eq, star_smul, star_one] at hs
      simpa [add_comm] using hs
    have hfx' : x₃ * f = f * (x₃ - (2 : ℂ) • (1 : A)) := by
      have : f * x₃ - (2 : ℂ) • f = x₃ * f := by
        rw [hxf', add_mul]
        simp
      rw [← this, mul_sub]
      simp
    rw [algebraMap_real_eq_smul, algebraMap_real_eq_smul]
    change (x₃ - ((r - 2 : ℝ) : ℂ) • (1 : A)) * f = f * (x₃ - (r : ℂ) • (1 : A))
    rw [sub_mul, mul_sub, hfx', mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  have hf_fac : f = c₀ * f * (x₃ - algebraMap ℝ A r) := by
    calc
      f = (c₀ * (x₃ - algebraMap ℝ A (r - 2))) * f := by rw [hc₀, one_mul]
      _ = c₀ * ((x₃ - algebraMap ℝ A (r - 2)) * f) := by rw [mul_assoc]
      _ = c₀ * (f * (x₃ - algebraMap ℝ A r)) := by rw [hfx]
      _ = c₀ * f * (x₃ - algebraMap ℝ A r) := by rw [← mul_assoc]
  let p : ℝ → ℝ := fun t => R ^ 2 - (t - 1) ^ 2
  have hp_cfc : cfc p x₃ = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ - 1) ^ 2 := by
    have hsub : cfc (fun t : ℝ => t - 1) x₃ = x₃ - 1 := by
      rw [show (fun t : ℝ => t - 1) = (fun t : ℝ => id t - (fun _ : ℝ => (1 : ℝ)) t) from rfl,
        cfc_sub id (fun _ : ℝ => (1 : ℝ)) x₃ continuous_id.continuousOn continuous_const.continuousOn,
        cfc_id ℝ x₃ hx3, cfc_const (1 : ℝ) x₃ hx3, algebraMap_real_eq_smul]
      simp
    have hsq : cfc (fun t : ℝ => (t - 1) ^ 2) x₃ = (x₃ - 1) ^ 2 := by
      rw [show (fun t : ℝ => (t - 1) ^ 2) = fun t : ℝ => (t - 1) * (t - 1) by ext t; ring,
        cfc_mul (fun t : ℝ => t - 1) (fun t : ℝ => t - 1) x₃ (by fun_prop) (by fun_prop),
        hsub, pow_two]
    dsimp [p]
    rw [show (fun t : ℝ => R ^ 2 - (t - 1) ^ 2) =
        (fun t : ℝ => (fun _ : ℝ => R ^ 2) t - (fun t : ℝ => (t - 1) ^ 2) t) from rfl,
      cfc_sub (fun _ : ℝ => R ^ 2) (fun t : ℝ => (t - 1) ^ 2) x₃ continuous_const.continuousOn
        (by fun_prop),
      cfc_const (R ^ 2) x₃ hx3, algebraMap_real_eq_smul, hsq]
    rw [Complex.coe_smul (R ^ 2) (1 : A)]
  have h4ef : (4 : ℂ) • (e * f) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ - 1) ^ 2 :=
    four_e_mul_f h
  let c : A := (4 : ℂ) • (e * c₀ * f)
  have hC : ∀ v : A, ‖cfc p x₃ * v‖ ≤ ‖c‖ * ‖(x₃ - algebraMap ℝ A r) * v‖ := by
    intro v
    have hfactor : cfc p x₃ = c * (x₃ - algebraMap ℝ A r) := by
      rw [hp_cfc, ← h4ef]
      dsimp only [c]
      calc
        (4 : ℂ) • (e * f) = (4 : ℂ) • (e * (c₀ * f * (x₃ - algebraMap ℝ A r))) := by
          conv_lhs => rw [hf_fac]
        _ = (4 : ℂ) • (e * c₀ * f) * (x₃ - algebraMap ℝ A r) := by
          simp only [mul_assoc, smul_mul_assoc]
    rw [hfactor, mul_assoc]
    exact norm_mul_le c _
  have hp0 := spec_eval_eq_zero hx3 r hr p (by fun_prop) ‖c‖ (norm_nonneg c) hC
  dsimp [p] at hp0
  linarith

private lemma spec_classification [Nontrivial A] {R : ℝ} {x₁ x₂ x₃ : A}
    (h : FuzzySphereRelations R x₁ x₂ x₃) :
    ∃ n : ℕ, 1 ≤ n ∧ |R| = (n : ℝ) ∧
      spectrum ℝ x₃ = Set.range (fun k : Fin n => (n - 1 : ℝ) - 2 * (k : ℝ)) := by
  have hx3 : IsSelfAdjoint x₃ := h.2.2.1
  let S : Set ℝ := spectrum ℝ x₃
  have hS_ne : S.Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty x₃ hx3
  have hS_comp : IsCompact S := spectrum.isCompact x₃
  have hS_bdd_above : BddAbove S := hS_comp.bddAbove
  have hS_bdd_below : BddBelow S := hS_comp.bddBelow
  let μ : ℝ := sSup S
  let ν : ℝ := sInf S
  have hμ_mem : μ ∈ S := hS_comp.sSup_mem hS_ne
  have hν_mem : ν ∈ S := hS_comp.sInf_mem hS_ne
  have hν_le_μ : ν ≤ μ := csInf_le hS_bdd_below hμ_mem
  have hμ2 : μ + 2 ∉ S := fun hmem => by linarith [le_csSup hS_bdd_above hmem]
  have hν2 : ν - 2 ∉ S := fun hmem => by linarith [csInf_le hS_bdd_below hmem]
  have hμ_sq : (μ + 1) ^ 2 = |R| ^ 2 := by
    simpa [sq_abs] using spec_step_up_not_mem h hμ_mem hμ2
  have hν_sq : (ν - 1) ^ 2 = |R| ^ 2 := by
    simpa [sq_abs] using spec_step_down_not_mem h hν_mem hν2
  have hμ_cases : μ + 1 = |R| ∨ μ + 1 = -|R| := sq_eq_sq_iff_eq_or_eq_neg.mp hμ_sq
  have hν_cases : ν - 1 = |R| ∨ ν - 1 = -|R| := sq_eq_sq_iff_eq_or_eq_neg.mp hν_sq
  have hR_nn : 0 ≤ |R| := abs_nonneg R
  have hμ_eq : μ = |R| - 1 ∧ ν = 1 - |R| := by
    rcases hμ_cases with hμ1 | hμ1 <;> rcases hν_cases with hν1 | hν1
    · exfalso; linarith
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
    · exfalso; linarith
  have hR_ge1 : 1 ≤ |R| := by linarith [hμ_eq.1, hμ_eq.2, hν_le_μ]
  have hwalk : ∀ k : ℕ, (∀ j < k, |R| - 1 - 2 * (j : ℝ) ≠ 1 - |R|) →
      |R| - 1 - 2 * (k : ℝ) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [hμ_eq.1] using hμ_mem
    | succ k ih =>
      intro hk
      have hk_mem : |R| - 1 - 2 * (k : ℝ) ∈ S :=
        ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
      have hk_ne : |R| - 1 - 2 * (k : ℝ) ≠ 1 - |R| := hk k (Nat.lt_succ_self k)
      by_contra hnot
      have hnot' : (|R| - 1 - 2 * (k : ℝ)) - 2 ∉ S := by
        convert hnot using 2
        push_cast
        ring
      have hsq : ((|R| - 1 - 2 * (k : ℝ)) - 1) ^ 2 = |R| ^ 2 := by
        simpa [sq_abs] using spec_step_down_not_mem h hk_mem hnot'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have : |R| - 1 - 2 * (k : ℝ) ≤ |R| - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      · exact hk_ne (by linarith)
  have hex_hit : ∃ k : ℕ, |R| - 1 - 2 * (k : ℝ) = 1 - |R| := by
    by_contra hnone
    push Not at hnone
    obtain ⟨M, hM⟩ := exists_nat_gt |R|
    have hM_mem := hwalk M (fun j _ => hnone j)
    have hle : sInf S ≤ |R| - 1 - 2 * (M : ℝ) := csInf_le hS_bdd_below hM_mem
    change ν ≤ _ at hle
    rw [hμ_eq.2] at hle
    linarith
  obtain ⟨k, hk⟩ := hex_hit
  let n := k + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
  have hRn : |R| = (n : ℝ) := by
    have : 2 * |R| = 2 * (k : ℝ) + 2 := by linarith
    push_cast [n]
    linarith
  refine ⟨n, hn1, hRn, ?_⟩
  ext r
  constructor
  · intro hr
    have hup_exists : ∃ m : ℕ, r + 2 * (m : ℝ) ∈ S ∧ r + 2 * ((m + 1 : ℕ) : ℝ) ∉ S := by
      by_contra hnone
      push Not at hnone
      have hstep : ∀ m : ℕ, r + 2 * (m : ℝ) ∈ S := by
        intro m
        induction m with
        | zero => simpa using hr
        | succ m ih => exact hnone m ih
      obtain ⟨M, hM⟩ := exists_nat_gt (|R| - r)
      have hle : r + 2 * (M : ℝ) ≤ sSup S := le_csSup hS_bdd_above (hstep M)
      change _ ≤ μ at hle
      rw [hμ_eq.1] at hle
      linarith
    obtain ⟨m, hm_in, hm_out⟩ := hup_exists
    have hm_out' : (r + 2 * (m : ℝ)) + 2 ∉ S := by
      convert hm_out using 1
      push_cast; ring
    have hsq : (r + 2 * (m : ℝ) + 1) ^ 2 = |R| ^ 2 := by
      simpa [sq_abs] using spec_step_up_not_mem h hm_in hm_out'
    have hmin : 1 - |R| ≤ r + 2 * (m : ℝ) := by
      rw [← hμ_eq.2]
      exact csInf_le hS_bdd_below hm_in
    have hm_top : r + 2 * (m : ℝ) = (n : ℝ) - 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · linarith
      · exfalso; linarith
    have hm_le : m < n := by
      have hr_ge : 1 - (n : ℝ) ≤ r := by
        have := csInf_le hS_bdd_below hr
        linarith [hμ_eq.2, hRn]
      have : 2 * (m : ℝ) ≤ 2 * (n : ℝ) - 2 := by linarith
      have : (m : ℝ) < (n : ℝ) := by linarith
      exact Nat.cast_lt.mp this
    refine ⟨⟨m, hm_le⟩, ?_⟩
    linarith
  · rintro ⟨⟨m, hm⟩, rfl⟩
    have hm_le_k : m ≤ k := Nat.lt_succ_iff.mp hm
    have hforall : ∀ j < m, |R| - 1 - 2 * (j : ℝ) ≠ 1 - |R| := by
      intro j hjm hj
      have hj' : (j : ℝ) = (k : ℝ) := by linarith
      have hj_eq : j = k := Nat.cast_injective hj'
      omega
    have := hwalk m hforall
    simpa [hRn] using this

private lemma norm_x3_eq [Nontrivial A] {R : ℝ} {x₁ x₂ x₃ : A}
    (h : FuzzySphereRelations R x₁ x₂ x₃) : ‖x₃‖ = |R| - 1 := by
  obtain ⟨n, hn1, hRn, hspec⟩ := spec_classification h
  have hx3 : IsSelfAdjoint x₃ := h.2.2.1
  have hle : ‖x₃‖ ≤ |R| - 1 := by
    rw [← cfc_id ℝ x₃ hx3]
    apply norm_cfc_le (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1, hRn])
    intro t ht
    rw [hspec] at ht
    rcases ht with ⟨⟨k, hk⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_le, hRn]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    dsimp
    constructor <;> linarith
  have hge : |R| - 1 ≤ ‖x₃‖ := by
    have h0mem : (n - 1 : ℝ) ∈ spectrum ℝ x₃ := by
      rw [hspec]
      refine ⟨⟨0, hn1⟩, ?_⟩
      simp
    have := abs_le_norm_cfc hx3 continuous_id h0mem
    rw [cfc_id ℝ x₃ hx3] at this
    dsimp at this
    rw [← hRn] at this
    have hn_ge1 : (0 : ℝ) ≤ |R| - 1 := by
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1, hRn]
    simpa [abs_of_nonneg hn_ge1] using this
  linarith

private lemma norm_bound_general {R : ℝ} {x₁ x₂ x₃ : A}
    (h : FuzzySphereRelations R x₁ x₂ x₃) :
    ‖x₁‖ ≤ max 0 (|R| - 1) ∧ ‖x₂‖ ≤ max 0 (|R| - 1) ∧ ‖x₃‖ ≤ max 0 (|R| - 1) := by
  by_cases hnt : Nontrivial A
  · have h3 := norm_x3_eq h
    have h1 := norm_x3_eq (rel_cyclic h)
    have h2 := norm_x3_eq (rel_cyclic (rel_cyclic h))
    exact ⟨le_trans (le_of_eq h1) (le_max_right _ _),
      le_trans (le_of_eq h2) (le_max_right _ _),
      le_trans (le_of_eq h3) (le_max_right _ _)⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hz : ∀ x : A, ‖x‖ = 0 := fun x => by
      rw [Subsingleton.elim x 0, norm_zero]
    simp [hz]

end AlgebraicAndSpectral

section MatrixRealization

private noncomputable def cCoeff (n k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((n : ℝ) - k))

private noncomputable def eMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.1 + 1 = j.1 then (cCoeff n j.1 : ℂ) else 0

private noncomputable def fMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (eMat n)ᴴ

private noncomputable def x3Mat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => (((n : ℝ) - 1 - 2 * (i : ℝ)) : ℂ))

private lemma fMat_apply (n : ℕ) (i j : Fin n) :
    fMat n i j = if j.1 + 1 = i.1 then (cCoeff n i.1 : ℂ) else 0 := by
  simp [fMat, eMat, Matrix.conjTranspose_apply]
  split_ifs <;> simp

private lemma x3Mat_mul_eMat (n : ℕ) :
    x3Mat n * eMat n - eMat n * x3Mat n = (2 : ℂ) • eMat n := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hs1 : ∑ k : Fin n, x3Mat n i k * eMat n k j = x3Mat n i i * eMat n i j := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      simp [x3Mat, hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hs2 : ∑ k : Fin n, eMat n i k * x3Mat n k j = eMat n i j * x3Mat n j j := by
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      simp [x3Mat, hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ _))
  rw [hs1, hs2]
  dsimp [x3Mat, eMat]
  simp only [Matrix.diagonal_apply, ↓reduceIte]
  split_ifs with hij
  · have hj : (j.1 : ℂ) = (i.1 : ℂ) + 1 := by exact_mod_cast hij.symm
    rw [hj]
    ring
  · ring

private lemma eMat_mul_fMat (n : ℕ) :
    eMat n * fMat n = Matrix.diagonal (fun i : Fin n =>
      (((i.1 : ℝ) + 1) * ((n : ℝ) - ((i.1 : ℝ) + 1)) : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hlt : i.1 + 1 < n
    · let k : Fin n := ⟨i.1 + 1, hlt⟩
      rw [Finset.sum_eq_single k]
      · simp only [eMat, fMat_apply, k, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ ((i.1 : ℝ) + 1) * ((n : ℝ) - ((i.1 : ℝ) + 1)) := by
          have : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast hlt.le
          exact mul_nonneg (by positivity) (by linarith)
        dsimp [cCoeff]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by push_cast; exact hnn),
          Real.sqrt_mul_self (by push_cast; exact hnn)]
        push_cast; ring
      · intro b _ hbk
        have hne : i.1 + 1 ≠ b.1 := fun h => hbk (Fin.ext h.symm)
        simp [eMat, hne]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · have heq0 : ∑ b : Fin n, eMat n i b * fMat n b i = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        have hne : i.1 + 1 ≠ b.1 := fun h => hlt (h ▸ b.isLt)
        simp [eMat, hne]
      rw [heq0]
      have hlast : i.1 + 1 = n := by omega
      have hzero : ((n : ℂ) - ((i.1 : ℂ) + 1)) = 0 := by
        have hr : (n : ℝ) - ((i.1 : ℝ) + 1) = 0 := by
          have : (i.1 : ℝ) + 1 = n := by exact_mod_cast hlast
          linarith
        exact_mod_cast hr
      push_cast
      rw [hzero, mul_zero]
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h1 : i.1 + 1 = b.1
    · have h2 : j.1 + 1 ≠ b.1 := fun h => hij (Fin.ext (by omega))
      simp [fMat_apply, h2]
    · simp [eMat, h1]

private lemma fMat_mul_eMat (n : ℕ) :
    fMat n * eMat n = Matrix.diagonal (fun i : Fin n =>
      ((i.1 : ℝ) * ((n : ℝ) - (i.1 : ℝ)) : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hpos : 0 < i.1
    · let k : Fin n := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k]
      · have hk1 : k.1 + 1 = i.1 := by dsimp [k]; omega
        simp only [fMat_apply, eMat, hk1, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ (i.1 : ℝ) * ((n : ℝ) - (i.1 : ℝ)) := by
          have : (i.1 : ℝ) ≤ n := by exact_mod_cast i.isLt.le
          exact mul_nonneg (by positivity) (by linarith)
        dsimp [cCoeff]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
        push_cast; ring
      · intro b _ hbk
        have hne : b.1 + 1 ≠ i.1 := fun h => hbk (Fin.ext (by dsimp [k]; omega))
        simp [fMat_apply, hne]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · have hi0 : i.1 = 0 := by omega
      have heq0 : ∑ b : Fin n, fMat n i b * eMat n b i = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        have hne : b.1 + 1 ≠ i.1 := by omega
        simp [fMat_apply, hne]
      rw [heq0, hi0]
      simp
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h1 : b.1 + 1 = i.1
    · have h2 : b.1 + 1 ≠ j.1 := fun h => hij (Fin.ext (by omega))
      simp [eMat, h2]
    · simp [fMat_apply, h1]

private noncomputable def matToCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun M := (Matrix.toLpLin 2 2 M).toContinuousLinearMap
  invFun T := Matrix.of (fun i j => ((T (EuclideanSpace.basisFun (Fin n) ℂ j)) : Fin n → ℂ) i)
  left_inv M := by
    ext i j
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  right_inv T := by
    ext v i
    have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.basisFun (Fin n) ℂ j := by
      ext k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp [hbk.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    conv_rhs => rw [hv]
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun_apply]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  map_mul' M N := by
    ext v i
    change ((Matrix.toLpLin 2 2 (M * N)) v).ofLp i =
      ((Matrix.toLpLin 2 2 M) ((Matrix.toLpLin 2 2 N) v)).ofLp i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  map_add' M N := by
    ext v i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  map_smul' c M := by
    ext v i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  map_star' M := by
    change _ = ContinuousLinearMap.adjoint _
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change inner ℂ (WithLp.toLp 2 ((star M).mulVec x.ofLp)) y =
      inner ℂ x (WithLp.toLp 2 (M.mulVec y.ofLp))
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, starRingEnd_apply,
      star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private lemma exists_nontrivial_of_nat {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hRn : |R| = (n : ℝ)) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : Nontrivial A) (x₁ x₂ x₃ : A),
      FuzzySphereRelations R x₁ x₂ x₃ := by
  let A := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)
  have hnt : Nontrivial A := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have h0 := congrArg (fun T : A => T (EuclideanSpace.basisFun (Fin n) ℂ ⟨0, hn⟩)) h10
    simp at h0
  let φ := matToCLM n
  let X₁ : Matrix (Fin n) (Fin n) ℂ := eMat n + fMat n
  let X₂ : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • (eMat n - fMat n)
  let X₃ : Matrix (Fin n) (Fin n) ℂ := x3Mat n
  have hX1_sa : IsSelfAdjoint X₁ := by
    change X₁ᴴ = X₁
    simp [X₁, fMat, add_comm]
  have hX2_sa : IsSelfAdjoint X₂ := by
    change X₂ᴴ = X₂
    ext i j
    simp [X₂, Matrix.conjTranspose_apply, fMat_apply, eMat]
    by_cases h1 : j.1 + 1 = i.1 <;> by_cases h2 : i.1 + 1 = j.1
    · omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hX3_sa : IsSelfAdjoint X₃ := by
    change X₃ᴴ = X₃
    ext i j
    simp only [X₃, x3Mat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, eq_comm]
  have hfx3 : x3Mat n * fMat n - fMat n * x3Mat n = -(2 : ℂ) • fMat n := by
    have hs := congrArg Matrix.conjTranspose (x3Mat_mul_eMat n)
    have h3sa : (x3Mat n)ᴴ = x3Mat n := hX3_sa
    have hfdef : (eMat n)ᴴ = fMat n := rfl
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, h3sa,
      hfdef, star_ofNat] at hs
    calc
      x3Mat n * fMat n - fMat n * x3Mat n = -(fMat n * x3Mat n - x3Mat n * fMat n) := by
        noncomm_ring
      _ = -((2 : ℂ) • fMat n) := by rw [hs]
      _ = -(2 : ℂ) • fMat n := by simp
  have hef_comm : eMat n * fMat n - fMat n * eMat n = x3Mat n := by
    rw [eMat_mul_fMat, fMat_mul_eMat]
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, x3Mat]
    split_ifs with hij
    · push_cast; ring
    · ring
  have h12 : X₁ * X₂ - X₂ * X₁ = ((2 : ℂ) * Complex.I) • X₃ := by
    dsimp [X₁, X₂, X₃]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have halg : (eMat n + fMat n) * (eMat n - fMat n) - (eMat n - fMat n) * (eMat n + fMat n) =
        (-2 : ℂ) • (eMat n * fMat n - fMat n * eMat n) := by
      calc
        (eMat n + fMat n) * (eMat n - fMat n) - (eMat n - fMat n) * (eMat n + fMat n) =
            (2 : ℂ) • (fMat n * eMat n) - (2 : ℂ) • (eMat n * fMat n) := by
          simp only [add_mul, mul_add, mul_sub, sub_mul, two_smul]
          abel
        _ = (-2 : ℂ) • (eMat n * fMat n - fMat n * eMat n) := by
          module
    rw [halg, hef_comm, smul_smul]
    congr 1
    ring
  have h23 : X₂ * X₃ - X₃ * X₂ = ((2 : ℂ) * Complex.I) • X₁ := by
    dsimp [X₁, X₂, X₃]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have halg : (eMat n - fMat n) * x3Mat n - x3Mat n * (eMat n - fMat n) =
        (-2 : ℂ) • (eMat n + fMat n) := by
      have h1 : eMat n * x3Mat n - x3Mat n * eMat n = (-2 : ℂ) • eMat n := by
        rw [← neg_sub (x3Mat n * eMat n), x3Mat_mul_eMat, ← neg_smul]
      have h2 : fMat n * x3Mat n - x3Mat n * fMat n = (2 : ℂ) • fMat n := by
        rw [← neg_sub (x3Mat n * fMat n), hfx3, neg_smul, neg_neg]
      calc
        (eMat n - fMat n) * x3Mat n - x3Mat n * (eMat n - fMat n) =
            (eMat n * x3Mat n - x3Mat n * eMat n) - (fMat n * x3Mat n - x3Mat n * fMat n) := by
          noncomm_ring
        _ = (-2 : ℂ) • eMat n - (2 : ℂ) • fMat n := by rw [h1, h2]
        _ = (-2 : ℂ) • (eMat n + fMat n) := by module
    rw [halg, smul_smul]
    congr 1
    ring
  have h31 : X₃ * X₁ - X₁ * X₃ = ((2 : ℂ) * Complex.I) • X₂ := by
    dsimp [X₁, X₂, X₃]
    have halg : x3Mat n * (eMat n + fMat n) - (eMat n + fMat n) * x3Mat n =
        (2 : ℂ) • (eMat n - fMat n) := by
      calc
        x3Mat n * (eMat n + fMat n) - (eMat n + fMat n) * x3Mat n =
            (x3Mat n * eMat n - eMat n * x3Mat n) + (x3Mat n * fMat n - fMat n * x3Mat n) := by
          noncomm_ring
        _ = (2 : ℂ) • eMat n + -(2 : ℂ) • fMat n := by rw [x3Mat_mul_eMat, hfx3]
        _ = (2 : ℂ) • (eMat n - fMat n) := by simp [neg_smul, sub_eq_add_neg]
    rw [halg, smul_smul]
    congr 1
    calc
      (2 : ℂ) = -(2 * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]; ring
      _ = (2 : ℂ) * Complex.I * (-Complex.I) := by ring
  have hsq_mat : X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 = ((R ^ 2 - 1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h12_sq : X₁ ^ 2 + X₂ ^ 2 = (2 : ℂ) • (eMat n * fMat n + fMat n * eMat n) := by
      dsimp [X₁, X₂]
      rw [pow_two, pow_two, smul_mul_smul_comm]
      have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
        calc (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
      rw [hI, neg_one_smul]
      simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]
      abel
    rw [h12_sq]
    dsimp [X₃]
    rw [eMat_mul_fMat, fMat_mul_eMat, pow_two]
    dsimp [x3Mat]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    have hR2 : R ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs R, hRn]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs with hij
    · try rw [Complex.real_smul]
      try simp only [Algebra.smul_def, Algebra.id.map_eq_id, RingHom.id_apply]
      rw [hR2]
      push_cast
      ring
    · try simp only [smul_zero]
      ring
  refine ⟨A, inferInstance, hnt, φ X₁, φ X₂, φ X₃, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hX1_sa.map φ
  · exact hX2_sa.map φ
  · exact hX3_sa.map φ
  · rw [← map_mul, ← map_mul, ← map_sub, h12, map_smul]
  · rw [← map_mul, ← map_mul, ← map_sub, h23, map_smul]
  · rw [← map_mul, ← map_mul, ← map_sub, h31, map_smul]
  · rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, hsq_mat, map_smul, map_one]

end MatrixRealization

section UniquenessIso

variable {A : Type} [CStarAlgebra A] [Nontrivial A]

private noncomputable def lagrangeFn (n : ℕ) (k : Fin n) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase k,
    (t - ((n : ℝ) - 1 - 2 * (j : ℝ))) /
      (((n : ℝ) - 1 - 2 * (k : ℝ)) - ((n : ℝ) - 1 - 2 * (j : ℝ)))

private lemma lagrangeFn_cont (n : ℕ) (k : Fin n) : Continuous (lagrangeFn n k) := by
  unfold lagrangeFn
  fun_prop

private lemma lagrangeFn_eval (n : ℕ) (k m : Fin n) :
    lagrangeFn n k ((n : ℝ) - 1 - 2 * (m : ℝ)) = if m = k then 1 else 0 := by
  unfold lagrangeFn
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro j hj
    have hjk : j ≠ m := Finset.ne_of_mem_erase hj
    have hdiff : ((n : ℝ) - 1 - 2 * (m : ℝ)) - ((n : ℝ) - 1 - 2 * (j : ℝ)) ≠ 0 := by
      intro h0
      have : (m : ℝ) = (j : ℝ) := by linarith
      exact hjk (Fin.ext (Nat.cast_injective this)).symm
    exact div_self hdiff
  · simp only [hmk, ↓reduceIte]
    apply Finset.prod_eq_zero (i := m) (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩)
    simp

private lemma uniqueness_iso (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hRn : |R| = (n : ℝ))
    (x₁ x₂ x₃ : A) (hrel : FuzzySphereRelations R x₁ x₂ x₃)
    (hgen : (StarAlgebra.adjoin ℂ ({x₁, x₂, x₃} : Set A)).topologicalClosure = ⊤) :
    Nonempty (A ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  obtain ⟨m, _, hRm, hspec_m⟩ := spec_classification hrel
  have hmn : n = m := by
    have : (n : ℝ) = (m : ℝ) := by rw [← hRn, hRm]
    exact Nat.cast_injective this
  subst hmn
  have hx3 : IsSelfAdjoint x₃ := hrel.2.2.1
  let lam : Fin n → ℝ := fun k => (n : ℝ) - 1 - 2 * (k : ℝ)
  have hspec : spectrum ℝ x₃ = Set.range lam := hspec_m
  let P : Fin n → A := fun k => cfc (lagrangeFn n k) x₃
  have hP_sa : ∀ k, IsSelfAdjoint (P k) := fun k => by
    dsimp [P]
    exact IsSelfAdjoint.cfc
  have cfc_eq_zero_of_eval : ∀ (f : ℝ → ℝ), Continuous f →
      (∀ k : Fin n, f (lam k) = 0) → cfc f x₃ = 0 := by
    intro f hf hfk
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    apply norm_cfc_le le_rfl
    intro t ht
    rw [hspec] at ht
    rcases ht with ⟨k, rfl⟩
    simp [hfk k]
  have hP_mul : ∀ j k : Fin n, P j * P k = if j = k then P j else 0 := by
    intro j k
    dsimp [P]
    rw [← cfc_mul (lagrangeFn n j) (lagrangeFn n k) x₃
      (lagrangeFn_cont n j).continuousOn (lagrangeFn_cont n k).continuousOn]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [← sub_eq_zero,
        ← cfc_sub (fun t => lagrangeFn n j t * lagrangeFn n j t) (lagrangeFn n j) x₃
          ((lagrangeFn_cont n j).mul (lagrangeFn_cont n j)).continuousOn
          (lagrangeFn_cont n j).continuousOn]
      apply cfc_eq_zero_of_eval _ ((lagrangeFn_cont n j).mul (lagrangeFn_cont n j) |>.sub (lagrangeFn_cont n j))
      intro r
      dsimp [lam]
      rw [lagrangeFn_eval]
      split_ifs <;> ring
    · simp only [hjk, ↓reduceIte]
      apply cfc_eq_zero_of_eval _ ((lagrangeFn_cont n j).mul (lagrangeFn_cont n k))
      intro r
      dsimp [lam]
      rw [lagrangeFn_eval, lagrangeFn_eval]
      split_ifs with h1 h2
      · exact False.elim (hjk (h1.symm.trans h2))
      · ring
      · ring
      · ring
  have hP_sum : ∑ k : Fin n, P k = 1 := by
    dsimp [P]
    have hsum_cfc : ∑ k : Fin n, cfc (lagrangeFn n k) x₃ =
        cfc (fun t => ∑ k : Fin n, lagrangeFn n k t) x₃ := by
      have hfun : (∑ k : Fin n, lagrangeFn n k) = fun t => ∑ k : Fin n, lagrangeFn n k t := by
        ext t; simp only [Finset.sum_apply]
      rw [← hfun]
      exact (cfc_sum (lagrangeFn n) x₃ Finset.univ
        (fun k _ => (lagrangeFn_cont n k).continuousOn)).symm
    have h1 : (1 : A) = cfc (fun _ : ℝ => (1 : ℝ)) x₃ := by
      rw [cfc_const (1 : ℝ) x₃ hx3, map_one]
    rw [hsum_cfc, h1, ← sub_eq_zero,
      ← cfc_sub (fun t => ∑ k : Fin n, lagrangeFn n k t) (fun _ : ℝ => (1 : ℝ)) x₃
        (continuous_finsetSum Finset.univ (fun k _ => lagrangeFn_cont n k)).continuousOn
        continuous_const.continuousOn]
    apply cfc_eq_zero_of_eval _
      ((continuous_finsetSum Finset.univ (fun k _ => lagrangeFn_cont n k)).sub continuous_const)
    intro r
    dsimp [lam]
    simp only [lagrangeFn_eval]
    simp
  have hx3_decomp : x₃ = ∑ k : Fin n, ((lam k : ℝ) : ℂ) • P k := by
    have hrhs : ∑ k : Fin n, ((lam k : ℝ) : ℂ) • P k =
        cfc (fun t => ∑ k : Fin n, lam k * lagrangeFn n k t) x₃ := by
      have h1 : ∀ k : Fin n, ((lam k : ℝ) : ℂ) • P k =
          cfc (fun t => lam k * lagrangeFn n k t) x₃ := fun k => by
        dsimp [P]
        have hsc : (lam k : ℝ) • cfc (lagrangeFn n k) x₃ =
            cfc (fun t => lam k * lagrangeFn n k t) x₃ :=
          (cfc_smul (lam k) (lagrangeFn n k) x₃ (lagrangeFn_cont n k).continuousOn).symm
        simpa [Complex.coe_smul] using hsc
      simp_rw [h1]
      have hfun : (∑ k : Fin n, fun t => lam k * lagrangeFn n k t) =
          fun t => ∑ k : Fin n, lam k * lagrangeFn n k t := by
        ext t; simp only [Finset.sum_apply]
      rw [← hfun]
      exact (cfc_sum (fun k t => lam k * lagrangeFn n k t) x₃ Finset.univ
        (fun k _ => (continuous_const.mul (lagrangeFn_cont n k)).continuousOn)).symm
    rw [hrhs]
    nth_rw 1 [← cfc_id ℝ x₃ hx3]
    rw [← sub_eq_zero,
      ← cfc_sub id (fun t => ∑ k : Fin n, lam k * lagrangeFn n k t) x₃
        continuous_id.continuousOn
        (continuous_finsetSum Finset.univ (fun k _ => continuous_const.mul (lagrangeFn_cont n k))).continuousOn]
    apply cfc_eq_zero_of_eval _
      (continuous_id.sub (continuous_finsetSum Finset.univ (fun k _ => continuous_const.mul (lagrangeFn_cont n k))))
    intro r
    simp only [Pi.sub_apply, id_eq, sub_eq_zero]
    rw [Finset.sum_eq_single r]
    · dsimp [lam]
      rw [lagrangeFn_eval, if_pos rfl, mul_one]
    · intro k _ hkr
      dsimp [lam]
      rw [lagrangeFn_eval, if_neg (Ne.symm hkr), mul_zero]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have hx3_mul_P : ∀ k : Fin n, x₃ * P k = ((lam k : ℝ) : ℂ) • P k := by
    intro k
    rw [hx3_decomp, Finset.sum_mul]
    rw [Finset.sum_eq_single k]
    · rw [smul_mul_assoc, hP_mul k k, if_pos rfl]
    · intro j _ hjk
      rw [smul_mul_assoc, hP_mul j k, if_neg hjk, smul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  have hP_mul_x3 : ∀ k : Fin n, P k * x₃ = ((lam k : ℝ) : ℂ) • P k := by
    intro k
    have hs := congrArg star (hx3_mul_P k)
    rw [star_mul, (hP_sa k).star_eq, hx3.star_eq, star_smul, Complex.star_def, Complex.conj_ofReal,
      (hP_sa k).star_eq] at hs
    exact hs
  have hP_ne0 : ∀ k : Fin n, P k ≠ 0 := by
    intro k hk0
    have hmem : lam k ∈ spectrum ℝ x₃ := by rw [hspec]; exact ⟨k, rfl⟩
    have h1 := abs_le_norm_cfc hx3 (lagrangeFn_cont n k) hmem
    change |lagrangeFn n k (lam k)| ≤ ‖P k‖ at h1
    rw [hk0, norm_zero] at h1
    dsimp [lam] at h1
    rw [lagrangeFn_eval, if_pos rfl, abs_one] at h1
    linarith
  let e : A := (1 / 2 : ℂ) • (x₁ + Complex.I • x₂)
  let f : A := (1 / 2 : ℂ) • (x₁ - Complex.I • x₂)
  have hsf : star e = f := star_e_eq_f hrel
  have hse : star f = e := by rw [← hsf, star_star]
  have he_shift : ∀ j k : Fin n, j.1 + 1 ≠ k.1 → P j * e * P k = 0 := by
    intro j k hjk
    have hdiff : ((lam j - (lam k + 2) : ℝ) : ℂ) • (P j * e * P k) = 0 := by
      have h1 : x₃ * (P j * e * P k) = ((lam j : ℝ) : ℂ) • (P j * e * P k) := by
        rw [← mul_assoc, ← mul_assoc, hx3_mul_P j, smul_mul_assoc, smul_mul_assoc, mul_assoc]
      have h2 : x₃ * (P j * e * P k) = ((lam k + 2 : ℝ) : ℂ) • (P j * e * P k) := by
        have hxe : x₃ * e = e * (x₃ + (2 : ℂ) • (1 : A)) := x3_mul_e hrel
        calc
          x₃ * (P j * e * P k) = (x₃ * P j) * e * P k := by simp only [mul_assoc]
          _ = (P j * x₃) * e * P k := by rw [hx3_mul_P j, hP_mul_x3 j]
          _ = P j * (x₃ * e) * P k := by simp only [mul_assoc]
          _ = P j * (e * (x₃ + (2 : ℂ) • (1 : A))) * P k := by rw [hxe]
          _ = P j * e * ((x₃ + (2 : ℂ) • (1 : A)) * P k) := by simp only [mul_assoc]
          _ = P j * e * (x₃ * P k + (2 : ℂ) • P k) := by rw [add_mul, smul_mul_assoc, one_mul]
          _ = P j * e * (((lam k : ℝ) : ℂ) • P k + (2 : ℂ) • P k) := by rw [hx3_mul_P k]
          _ = ((lam k + 2 : ℝ) : ℂ) • (P j * e * P k) := by
            push_cast
            rw [← add_smul, mul_smul_comm]
      have hsub := sub_eq_zero.mpr (h1.symm.trans h2)
      push_cast at hsub ⊢
      rw [sub_smul]
      exact hsub
    rcases smul_eq_zero.mp hdiff with hc | hz
    · exfalso
      have hre : lam j = lam k + 2 := by
        have := congrArg Complex.re hc
        simp only [Complex.ofReal_re, Complex.zero_re] at this
        linarith
      dsimp [lam] at hre
      have hjk' : (j.1 : ℝ) + 1 = (k.1 : ℝ) := by linarith
      have : j.1 + 1 = k.1 := by exact_mod_cast hjk'
      exact hjk this
    · exact hz
  have he_P0 : e * P ⟨0, hn⟩ = 0 := by
    rw [← one_mul e, ← hP_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    exact he_shift j ⟨0, hn⟩ (Nat.succ_ne_zero _)
  have hP_last_e : P ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * e = 0 := by
    rw [← mul_one (P ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * e), ← hP_sum, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    apply he_shift ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ k
    intro heq
    have : k.1 = n := by dsimp at heq; omega
    exact absurd this k.isLt.ne
  have he_step : ∀ (k : ℕ) (hk : k + 1 < n),
      e * P ⟨k + 1, hk⟩ = P ⟨k, Nat.lt_of_succ_lt hk⟩ * e := by
    intro k hk
    have hL : e * P ⟨k + 1, hk⟩ = P ⟨k, Nat.lt_of_succ_lt hk⟩ * e * P ⟨k + 1, hk⟩ := by
      nth_rw 1 [← one_mul e, ← hP_sum, Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_eq_single ⟨k, Nat.lt_of_succ_lt hk⟩]
      · intro j _ hj
        have hj' : j.1 + 1 ≠ (⟨k + 1, hk⟩ : Fin n).1 := by
          intro h
          apply hj
          exact Fin.ext (by dsimp at h ⊢; omega)
        exact he_shift j ⟨k + 1, hk⟩ hj'
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hR : P ⟨k, Nat.lt_of_succ_lt hk⟩ * e = P ⟨k, Nat.lt_of_succ_lt hk⟩ * e * P ⟨k + 1, hk⟩ := by
      nth_rw 1 [← mul_one (P ⟨k, Nat.lt_of_succ_lt hk⟩ * e), ← hP_sum, Finset.mul_sum]
      rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
      · intro j _ hj
        have hj' : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).1 + 1 ≠ j.1 := by
          intro h
          apply hj
          exact Fin.ext (by dsimp at h ⊢; omega)
        exact he_shift ⟨k, Nat.lt_of_succ_lt hk⟩ j hj'
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    exact hL.trans hR.symm
  have hf_step : ∀ (k : ℕ) (hk : k + 1 < n),
      P ⟨k + 1, hk⟩ * f = f * P ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro k hk
    have hs := congrArg star (he_step k hk)
    rw [star_mul, star_mul, (hP_sa _).star_eq, (hP_sa _).star_eq, hsf] at hs
    exact hs
  let w : ℕ → A := fun k => Nat.rec (P ⟨0, hn⟩)
    (fun m wm => if h : m + 1 < n then ((1 / cCoeff n (m + 1) : ℝ) : ℂ) • (f * wm) else 0) k
  have hc_pos : ∀ (k : ℕ) (hk : k + 1 < n), 0 < cCoeff n (k + 1) := by
    intro k hk
    dsimp [cCoeff]
    apply Real.sqrt_pos.mpr
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) - ((k : ℝ) + 1) := by
      have : (k : ℝ) + 1 < n := by exact_mod_cast hk
      linarith
    push_cast
    exact mul_pos h1 h2
  have hw_left : ∀ (k : ℕ) (hk : k < n), P ⟨k, hk⟩ * w k = w k := by
    intro k
    induction k with
    | zero =>
      intro hk
      change P ⟨0, hk⟩ * P ⟨0, hn⟩ = P ⟨0, hn⟩
      exact hP_mul ⟨0, hn⟩ ⟨0, hn⟩ |>.trans (if_pos rfl)
    | succ k ih =>
      intro hk
      change P ⟨k + 1, hk⟩ * (if h : k + 1 < n then ((1 / cCoeff n (k + 1) : ℝ) : ℂ) • (f * w k) else 0) =
        if h : k + 1 < n then ((1 / cCoeff n (k + 1) : ℝ) : ℂ) • (f * w k) else 0
      rw [dif_pos hk, mul_smul_comm, ← mul_assoc, hf_step k hk, mul_assoc,
        ih (Nat.lt_of_succ_lt hk)]
  have hw_star_mul_self : ∀ (k : ℕ) (hk : k < n), star (w k) * w k = P ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      change star (P ⟨0, hn⟩) * P ⟨0, hn⟩ = P ⟨0, hn⟩
      rw [(hP_sa _).star_eq, hP_mul ⟨0, hn⟩ ⟨0, hn⟩, if_pos rfl]
    | succ k ih =>
      intro hk
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hwk : w (k + 1) = ((1 / cCoeff n (k + 1) : ℝ) : ℂ) • (f * w k) := by
        change (if h : k + 1 < n then _ else 0) = _
        exact dif_pos hk
      rw [hwk, star_smul, star_mul, hse, Complex.star_def, Complex.conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      have hef_wk : (4 : ℂ) • ((e * f) * w k) =
          ((4 * (cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • w k := by
        have h4 := four_e_mul_f hrel
        dsimp at h4
        change (4 : ℂ) • (e * f) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ - 1) ^ 2 at h4
        have hx3wk : x₃ * w k = ((lam ⟨k, hk0⟩ : ℝ) : ℂ) • w k := by
          rw [← hw_left k hk0, ← mul_assoc, hx3_mul_P ⟨k, hk0⟩, smul_mul_assoc]
        have hx3m1 : (x₃ - 1) ^ 2 * w k = (((lam ⟨k, hk0⟩ - 1) ^ 2 : ℝ) : ℂ) • w k := by
          have hstep : (x₃ - 1) * w k = ((lam ⟨k, hk0⟩ - 1 : ℝ) : ℂ) • w k := by
            rw [sub_mul, one_mul, hx3wk]
            push_cast
            module
          calc
            (x₃ - 1) ^ 2 * w k = (x₃ - 1) * ((x₃ - 1) * w k) := by rw [pow_two, mul_assoc]
            _ = (x₃ - 1) * (((lam ⟨k, hk0⟩ - 1 : ℝ) : ℂ) • w k) := by rw [hstep]
            _ = ((lam ⟨k, hk0⟩ - 1 : ℝ) : ℂ) • ((x₃ - 1) * w k) := mul_smul_comm _ _ _
            _ = (((lam ⟨k, hk0⟩ - 1) ^ 2 : ℝ) : ℂ) • w k := by
              rw [hstep, smul_smul]; push_cast; ring_nf
        calc
          (4 : ℂ) • ((e * f) * w k) = ((4 : ℂ) • (e * f)) * w k := (smul_mul_assoc _ _ _).symm
          _ = (((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ - 1) ^ 2) * w k := by rw [h4]
          _ = ((R ^ 2 : ℝ) : ℂ) • w k - (x₃ - 1) ^ 2 * w k := by
            rw [sub_mul, smul_mul_assoc, one_mul]
          _ = ((R ^ 2 : ℝ) : ℂ) • w k - (((lam ⟨k, hk0⟩ - 1) ^ 2 : ℝ) : ℂ) • w k := by rw [hx3m1]
          _ = ((4 * (cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • w k := by
            rw [← sub_smul]
            congr 1
            have hR2 : R ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs R, hRn]
            have hcsq : (cCoeff n (k + 1)) ^ 2 = ((k + 1 : ℕ) : ℝ) * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
              dsimp [cCoeff]
              apply Real.sq_sqrt
              have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.le
              push_cast
              exact mul_nonneg (by positivity) (by linarith)
            norm_cast
            rw [hR2, hcsq]
            dsimp [lam]
            push_cast
            ring
      have h_ef_wk' : (e * f) * w k = (((cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • w k := by
        have := congrArg (fun z : A => (1 / 4 : ℂ) • z) hef_wk
        simpa [smul_smul, mul_assoc] using this
      have hcne : cCoeff n (k + 1) ≠ 0 := (hc_pos k hk).ne'
      have hassoc : star (w k) * e * (f * w k) = star (w k) * ((e * f) * w k) := by
        simp only [mul_assoc]
      rw [hassoc, h_ef_wk', mul_smul_comm, smul_smul]
      have h1c : ((1 / cCoeff n (k + 1) : ℝ) : ℂ) * ((1 / cCoeff n (k + 1) : ℝ) : ℂ) *
          (((cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) = 1 := by
        norm_cast
        field_simp [hcne]
      rw [h1c, one_smul]
      exact ih hk0
  have hw_mul_star_self : ∀ (k : ℕ) (hk : k < n), w k * star (w k) = P ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      change P ⟨0, hn⟩ * star (P ⟨0, hn⟩) = P ⟨0, hk⟩
      rw [(hP_sa _).star_eq, hP_mul ⟨0, hn⟩ ⟨0, hn⟩, if_pos rfl]
    | succ k ih =>
      intro hk
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hwk : w (k + 1) = ((1 / cCoeff n (k + 1) : ℝ) : ℂ) • (f * w k) := by
        change (if h : k + 1 < n then _ else 0) = _
        exact dif_pos hk
      rw [hwk, star_smul, star_mul, hse, Complex.star_def, Complex.conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      have hP_fe : (4 : ℂ) • (P ⟨k + 1, hk⟩ * (f * e)) =
          ((4 * (cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
        have h4 := four_f_mul_e hrel
        dsimp at h4
        change (4 : ℂ) • (f * e) = ((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ + 1) ^ 2 at h4
        have hpx : P ⟨k + 1, hk⟩ * (x₃ + 1) ^ 2 =
            (((lam ⟨k + 1, hk⟩ + 1) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
          have hstep : P ⟨k + 1, hk⟩ * (x₃ + 1) = ((lam ⟨k + 1, hk⟩ + 1 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
            rw [mul_add, mul_one, hP_mul_x3 ⟨k + 1, hk⟩]
            push_cast
            module
          calc
            P ⟨k + 1, hk⟩ * (x₃ + 1) ^ 2 = (P ⟨k + 1, hk⟩ * (x₃ + 1)) * (x₃ + 1) := by
              rw [pow_two, mul_assoc]
            _ = (((lam ⟨k + 1, hk⟩ + 1 : ℝ) : ℂ) • P ⟨k + 1, hk⟩) * (x₃ + 1) := by rw [hstep]
            _ = ((lam ⟨k + 1, hk⟩ + 1 : ℝ) : ℂ) • (P ⟨k + 1, hk⟩ * (x₃ + 1)) := smul_mul_assoc _ _ _
            _ = (((lam ⟨k + 1, hk⟩ + 1) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
              rw [hstep, smul_smul]; push_cast; ring_nf
        calc
          (4 : ℂ) • (P ⟨k + 1, hk⟩ * (f * e)) = P ⟨k + 1, hk⟩ * ((4 : ℂ) • (f * e)) :=
            (mul_smul_comm _ _ _).symm
          _ = P ⟨k + 1, hk⟩ * (((R ^ 2 : ℝ) : ℂ) • (1 : A) - (x₃ + 1) ^ 2) := by rw [h4]
          _ = ((R ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ - P ⟨k + 1, hk⟩ * (x₃ + 1) ^ 2 := by
            rw [mul_sub, mul_smul_comm, mul_one]
          _ = ((R ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ -
              (((lam ⟨k + 1, hk⟩ + 1) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by rw [hpx]
          _ = ((4 * (cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
            rw [← sub_smul]
            congr 1
            have hR2 : R ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs R, hRn]
            have hcsq : (cCoeff n (k + 1)) ^ 2 = ((k + 1 : ℕ) : ℝ) * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
              dsimp [cCoeff]
              apply Real.sq_sqrt
              have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.le
              push_cast
              exact mul_nonneg (by positivity) (by linarith)
            norm_cast
            rw [hR2, hcsq]
            dsimp [lam]
            push_cast
            ring
      have hP_fe' : P ⟨k + 1, hk⟩ * (f * e) = (((cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) • P ⟨k + 1, hk⟩ := by
        have := congrArg (fun z : A => (1 / 4 : ℂ) • z) hP_fe
        simpa [smul_smul, mul_assoc] using this
      have hcne : cCoeff n (k + 1) ≠ 0 := (hc_pos k hk).ne'
      have hstep_mid : (f * w k) * (star (w k) * e) = P ⟨k + 1, hk⟩ * (f * e) := by
        calc
          (f * w k) * (star (w k) * e) = f * (w k * star (w k)) * e := by simp only [mul_assoc]
          _ = f * P ⟨k, hk0⟩ * e := by rw [ih hk0]
          _ = P ⟨k + 1, hk⟩ * (f * e) := by rw [← hf_step k hk, mul_assoc]
      rw [hstep_mid, hP_fe', smul_smul]
      have h1c : ((1 / cCoeff n (k + 1) : ℝ) : ℂ) * ((1 / cCoeff n (k + 1) : ℝ) : ℂ) *
          (((cCoeff n (k + 1)) ^ 2 : ℝ) : ℂ) = 1 := by
        norm_cast
        field_simp [hcne]
      rw [h1c, one_smul]
  let E : Fin n → Fin n → A := fun i j => w i.1 * star (w j.1)
  have hE_orth : ∀ i j : Fin n, star (w i.1) * w j.1 = if i = j then P ⟨0, hn⟩ else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact hw_star_mul_self i.1 i.isLt
    · rw [if_neg hij]
      have hi := hw_left i.1 i.isLt
      have hj := hw_left j.1 j.isLt
      have hs := congrArg star hi
      rw [star_mul, (hP_sa i).star_eq] at hs
      calc
        star (w i.1) * w j.1 = (star (w i.1) * P i) * (P j * w j.1) := by
          nth_rw 1 [← hs, ← hj]
        _ = star (w i.1) * (P i * P j) * w j.1 := by simp only [mul_assoc]
        _ = 0 := by rw [hP_mul i j, if_neg hij, mul_zero, zero_mul]
  have hE_mul : ∀ i j r s : Fin n, E i j * E r s = if j = r then E i s else 0 := by
    intro i j r s
    dsimp [E]
    calc
      (w i.1 * star (w j.1)) * (w r.1 * star (w s.1)) =
          w i.1 * (star (w j.1) * w r.1) * star (w s.1) := by simp only [mul_assoc]
      _ = w i.1 * (if j = r then P ⟨0, hn⟩ else 0) * star (w s.1) := by rw [hE_orth j r]
      _ = if j = r then w i.1 * star (w s.1) else 0 := by
        split_ifs with hjr
        · have hwi0 : w i.1 * P ⟨0, hn⟩ = w i.1 := by
            calc
              w i.1 * P ⟨0, hn⟩ = w i.1 * (star (w i.1) * w i.1) := by
                rw [hw_star_mul_self i.1 i.isLt]
              _ = (w i.1 * star (w i.1)) * w i.1 := by rw [mul_assoc]
              _ = P i * w i.1 := by rw [hw_mul_star_self i.1 i.isLt]
              _ = w i.1 := hw_left i.1 i.isLt
          rw [hwi0]
        · simp
  have hE_star : ∀ i j : Fin n, star (E i j) = E j i := by
    intro i j
    dsimp [E]
    rw [star_mul, star_star]
  have hE_diag : ∀ i : Fin n, E i i = P i := fun i => hw_mul_star_self i.1 i.isLt
  have hE_sum : ∑ i : Fin n, E i i = 1 := by
    simp_rw [hE_diag]
    exact hP_sum
  have he_E : e = ∑ i : Fin n,
      if hi : i.1 + 1 < n then (cCoeff n (i.1 + 1) : ℂ) • E i ⟨i.1 + 1, hi⟩ else 0 := by
    calc
      e = (∑ i : Fin n, P i) * e := by rw [hP_sum, one_mul]
      _ = ∑ i : Fin n, P i * e := Finset.sum_mul _ _ _
      _ = ∑ i : Fin n,
          if hi : i.1 + 1 < n then (cCoeff n (i.1 + 1) : ℂ) • E i ⟨i.1 + 1, hi⟩ else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i.1 + 1 < n
        · rw [dif_pos hi]
          have hw1 : w (i.1 + 1) = ((1 / cCoeff n (i.1 + 1) : ℝ) : ℂ) • (f * w i.1) := by
            change (if h : i.1 + 1 < n then _ else 0) = _
            exact dif_pos hi
          have hsw1 : star (w (i.1 + 1)) =
              ((1 / cCoeff n (i.1 + 1) : ℝ) : ℂ) • (star (w i.1) * e) := by
            rw [hw1, star_smul, star_mul, hse, Complex.star_def, Complex.conj_ofReal]
          have hcne : cCoeff n (i.1 + 1) ≠ 0 := (hc_pos i.1 hi).ne'
          dsimp only [E]
          change P i * e = (cCoeff n (i.1 + 1) : ℂ) • (w i.1 * star (w (i.1 + 1)))
          conv_rhs => rw [hsw1, mul_smul_comm, smul_smul]
          have h1 : (cCoeff n (i.1 + 1) : ℂ) * ((1 / cCoeff n (i.1 + 1) : ℝ) : ℂ) = 1 := by
            norm_cast
            field_simp [hcne]
          rw [h1, one_smul, ← mul_assoc, hw_mul_star_self i.1 i.isLt]
        · rw [dif_neg hi]
          have hilast : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by
            have := i.isLt
            dsimp
            omega)
          rw [hilast]
          exact hP_last_e
  let Φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] A :=
    { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n, M i j • E i j
      map_one' := by
        simp only [Matrix.one_apply]
        calc
          ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℂ) else 0) • E i j =
              ∑ i : Fin n, E i i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact False.elim (hi (Finset.mem_univ _))
          _ = 1 := hE_sum
      map_mul' := fun M N => by
        have hstep : ∀ i j : Fin n,
            (M i j • E i j) * (∑ r : Fin n, ∑ s : Fin n, N r s • E r s) =
              ∑ s : Fin n, (M i j * N j s) • E i s := by
          intro i j
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [smul_mul_smul_comm, hE_mul i j j s, if_pos rfl]
          · intro r _ hrj
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero (fun s _ => by
              rw [smul_mul_smul_comm, hE_mul i j r s, if_neg hrj.symm, smul_zero])
          · intro hj; exact False.elim (hj (Finset.mem_univ _))
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul, hstep]
        simp only [Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      map_zero' := by simp
      map_add' := fun M N => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        calc
          ∑ i : Fin n, ∑ j : Fin n, (c * (if i = j then (1 : ℂ) else 0)) • E i j =
              ∑ i : Fin n, c • E i i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact False.elim (hi (Finset.mem_univ _))
          _ = c • ∑ i : Fin n, E i i := by rw [← Finset.smul_sum]
          _ = c • 1 := by rw [hE_sum]
      map_star' := fun M => by
        rw [Matrix.star_eq_conjTranspose, star_sum]
        simp_rw [star_sum, star_smul, hE_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        have hM : (Mᴴ) i j = star (M j i) := by
          simp [Matrix.conjTranspose_apply]
        rw [hM] }
  have he_mem : e ∈ Φ.range := by
    refine ⟨eMat n, ?_⟩
    dsimp [Φ, eMat]
    rw [he_E]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.1 + 1 < n
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hne
        have hne' : i.1 + 1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [dif_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i.1 + 1 ≠ j.1 := fun h => hi (h ▸ j.isLt)
      simp [hne]
  have hf_mem : f ∈ Φ.range := by
    rw [← hsf]
    exact star_mem he_mem
  have hx1_mem : x₁ ∈ Φ.range := by
    have hx1 : x₁ = e + f := by
      dsimp [e, f]
      rw [← smul_add]
      have : x₁ + Complex.I • x₂ + (x₁ - Complex.I • x₂) = (2 : ℂ) • x₁ := by
        rw [two_smul]; abel
      rw [this, smul_smul]
      norm_num
    rw [hx1]
    exact Φ.range.add_mem he_mem hf_mem
  have hx2_mem : x₂ ∈ Φ.range := by
    have hx2 : x₂ = (-Complex.I) • (e - f) := by
      dsimp [e, f]
      rw [← smul_sub, smul_smul]
      have : x₁ + Complex.I • x₂ - (x₁ - Complex.I • x₂) = ((2 : ℂ) * Complex.I) • x₂ := by
        calc x₁ + Complex.I • x₂ - (x₁ - Complex.I • x₂) =
            Complex.I • x₂ + Complex.I • x₂ := by abel
        _ = (2 : ℂ) • (Complex.I • x₂) := (two_smul ℂ _).symm
        _ = ((2 : ℂ) * Complex.I) • x₂ := smul_smul _ _ _
      rw [this, smul_smul]
      have hc : (-Complex.I) * (1 / 2 : ℂ) * (2 * Complex.I) = 1 := by
        calc (-Complex.I) * (1 / 2 : ℂ) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; ring
      rw [hc, one_smul]
    rw [hx2]
    exact Φ.range.smul_mem (Φ.range.sub_mem he_mem hf_mem) _
  have hx3_mem : x₃ ∈ Φ.range := by
    refine ⟨x3Mat n, ?_⟩
    dsimp [Φ, x3Mat]
    rw [hx3_decomp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp [hE_diag i, lam]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsub_range : StarAlgebra.adjoin ℂ ({x₁, x₂, x₃} : Set A) ≤ Φ.range := by
    apply StarAlgebra.adjoin_le
    rintro y (rfl | rfl | rfl)
    · exact hx1_mem
    · exact hx2_mem
    · exact hx3_mem
  have hclosed_range : IsClosed (Φ.range : Set A) := by
    let Ssub : Submodule ℂ A := LinearMap.range Φ.toLinearMap
    have hfd : FiniteDimensional ℂ Ssub := inferInstance
    have hcl : IsClosed (Ssub : Set A) := Submodule.closed_of_finiteDimensional Ssub
    exact hcl
  have htop_range : Φ.range = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact StarSubalgebra.topologicalClosure_minimal hsub_range hclosed_range
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ Φ.range := htop_range.symm ▸ trivial
    exact hy
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro M hM0
    ext i j
    have h1 : E i i * Φ M * E j i = 0 := by rw [hM0, mul_zero, zero_mul]
    have h2 : E i i * Φ M * E j i = M i j • P i := by
      dsimp [Φ]
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [mul_smul_comm, smul_mul_assoc, hE_mul i i i j, if_pos rfl,
            hE_mul i j j i, if_pos rfl, hE_diag i]
        · intro s _ hsj
          rw [mul_smul_comm, smul_mul_assoc, hE_mul i i i s, if_pos rfl,
            hE_mul i s j i, if_neg hsj, smul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      · intro r _ hri
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero (fun s _ => ?_)
        rw [mul_smul_comm, smul_mul_assoc, hE_mul i i r s, if_neg hri.symm, zero_mul, smul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    rw [h2] at h1
    rcases smul_eq_zero.mp h1 with hMij | hPi
    · exact hMij
    · exact False.elim (hP_ne0 i hPi)
  exact ⟨(StarAlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm.trans (matToCLM n)⟩

end UniquenessIso

end OMA.S_mo_231072.Proof

theorem OMA.solution : type_of% @OMA.S_mo_231072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A _ x₁ x₂ x₃ h
    exact OMA.S_mo_231072.Proof.norm_bound_general h
  · intro R A _ _ x₁ x₂ x₃ h
    obtain ⟨n, hn1, hRn, _⟩ := OMA.S_mo_231072.Proof.spec_classification h
    have hR1 : (1 : ℝ) ≤ |R| := by rw [hRn]; exact_mod_cast hn1
    have h3 := OMA.S_mo_231072.Proof.norm_x3_eq h
    have h1 := OMA.S_mo_231072.Proof.norm_x3_eq (OMA.S_mo_231072.Proof.rel_cyclic h)
    have h2 := OMA.S_mo_231072.Proof.norm_x3_eq
      (OMA.S_mo_231072.Proof.rel_cyclic (OMA.S_mo_231072.Proof.rel_cyclic h))
    have hne : |R| - 1 ≠ R := by
      rcases le_total 0 R with hR | hR
      · rw [abs_of_nonneg hR]; linarith
      · rw [abs_of_nonpos hR] at hR1 ⊢; linarith
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · rw [h1]; exact hne
    · rw [h2]; exact hne
    · rw [h3]; exact hne
  · intro R
    constructor
    · rintro ⟨A, _, _, x₁, x₂, x₃, h⟩
      obtain ⟨n, hn1, hRn, _⟩ := OMA.S_mo_231072.Proof.spec_classification h
      exact ⟨n, hn1, hRn⟩
    · rintro ⟨n, hn1, hRn⟩
      exact OMA.S_mo_231072.Proof.exists_nontrivial_of_nat hn1 hRn
  · intro n hn R hRn A _ _ x₁ x₂ x₃ h hgen
    exact OMA.S_mo_231072.Proof.uniqueness_iso n hn R hRn x₁ x₂ x₃ h hgen
