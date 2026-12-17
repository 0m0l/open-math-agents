import OMAStatements.S_mo_59256
namespace W59256
open Set Filter Topology OMA.S_mo_59256

lemma part1 (b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (y : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0)
    (hy : deriv y x ≠ 0) :
    (lhs f y x = b ^ 2 ↔
      (deriv f (y x) = 0 ∧ f (y x) = b ^ 2) ∨
      (deriv f (y x) ≠ 0 ∧ 0 ≤ disc b f (y x) ∧
        (x ^ 3 * deriv y x = rootP b f (y x) ∨ x ^ 3 * deriv y x = rootM b f (y x)))) := by
  have hf2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := by exact_mod_cast hf
  have hd1 : ContDiff ℝ 1 (deriv f) := by
    have := (ContDiff.iterate_deriv' 1 1 hf2)
    simpa using this
  have hdd : DifferentiableAt ℝ (deriv f) (y x) :=
    (hd1.differentiable (by norm_num)).differentiableAt
  have hsq : deriv (fun t => deriv f t ^ 2) (y x) =
      2 * deriv f (y x) * deriv (deriv f) (y x) := by
    have h := (hdd.hasDerivAt.pow 2).deriv
    have e : (fun t => deriv f t ^ 2) = deriv f ^ 2 := rfl
    rw [e, h]
    simp
  set w := x ^ 3 * deriv y x with hw
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx) hy
  set a := f (y x) with ha
  set d := deriv f (y x) with hd
  set e := deriv (deriv f) (y x) with he
  have key : (lhs f y x - b ^ 2) * w = -(d * w ^ 2 - (a - d ^ 2 / 4 - b ^ 2) * w - d * e / 2) := by
    unfold lhs
    rw [hsq]
    field_simp
    ring
  have iff1 : lhs f y x = b ^ 2 ↔ d * w ^ 2 - (a - d ^ 2 / 4 - b ^ 2) * w - d * e / 2 = 0 := by
    constructor
    · intro h
      rw [h, sub_self, zero_mul] at key
      linarith
    · intro h
      rw [h, neg_zero] at key
      rcases mul_eq_zero.mp key with h1 | h1
      · linarith
      · exact absurd h1 hw0
  rw [iff1]
  have hQ : qCoef b f (y x) = a - d ^ 2 / 4 - b ^ 2 := rfl
  have hD : disc b f (y x) = (a - d ^ 2 / 4 - b ^ 2) ^ 2 + 2 * d ^ 2 * e := rfl
  have hP : rootP b f (y x) = ((a - d ^ 2 / 4 - b ^ 2) + Real.sqrt (disc b f (y x))) / (2 * d) := rfl
  have hM : rootM b f (y x) = ((a - d ^ 2 / 4 - b ^ 2) - Real.sqrt (disc b f (y x))) / (2 * d) := rfl
  rw [hP, hM]
  set Q := a - d ^ 2 / 4 - b ^ 2 with hQdef
  set D := disc b f (y x) with hDdef
  constructor
  · intro heq
    by_cases hd0 : d = 0
    · left
      refine ⟨hd0, ?_⟩
      rw [hd0] at heq
      have h1 : (a - 0 ^ 2 / 4 - b ^ 2) * w = 0 := by
        have : Q = a - 0 ^ 2 / 4 - b ^ 2 := by rw [hQdef, hd0]
        rw [this] at heq
        linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 hw0
    · right
      have h4 : (2 * d * w - Q) ^ 2 = D := by
        rw [hD]
        linear_combination 4 * d * heq
      have hD0 : 0 ≤ D := by rw [← h4]; exact sq_nonneg _
      refine ⟨hd0, hD0, ?_⟩
      have hs : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0
      have h5 : (2 * d * w - Q - Real.sqrt D) * (2 * d * w - Q + Real.sqrt D) = 0 := by
        linear_combination h4 - hs
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left
        field_simp
        linarith
      · right
        field_simp
        linarith
  · rintro (⟨hd0, hab⟩ | ⟨hd0, hD0, hroot⟩)
    · rw [hd0]
      have : Q = 0 := by rw [hQdef, hd0, hab]; ring
      rw [this]; ring
    · have hs : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0
      have h4 : (2 * d * w - Q) ^ 2 = D := by
        rcases hroot with h | h
        · have : 2 * d * w - Q = Real.sqrt D := by rw [h]; field_simp; ring
          rw [this, sq, hs]
        · have : 2 * d * w - Q = -Real.sqrt D := by rw [h]; field_simp; ring
          rw [this, neg_sq, sq, hs]
      rw [hD] at h4
      have h5 : 4 * d * (d * w ^ 2 - Q * w - d * e / 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd (by linarith : d = 0) hd0
      · exact h6

lemma core (b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x₀ y₀ : ℝ) (hx₀ : x₀ ≠ 0)
    (hd₀ : deriv f y₀ ≠ 0) (hD₀ : 0 < disc b f y₀) (W : ℝ → ℝ)
    (hW : W = rootP b f ∨ W = rootM b f) (hC1 : ContDiffAt ℝ 1 W y₀) (hW0 : W y₀ ≠ 0)
    (hdc : ContinuousAt (deriv f) y₀) (hDc : ContinuousAt (disc b f) y₀) :
    ∃ y : ℝ → ℝ, y x₀ = y₀ ∧ ∃ ε > 0, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε),
      DifferentiableAt ℝ y x ∧ deriv y x ≠ 0 ∧ lhs f y x = b ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  let Sx : ℝ → ℝ := fun x => -((x ^ 2)⁻¹) / 2
  have hS : ∀ x : ℝ, x ≠ 0 → HasDerivAt Sx ((x ^ 3)⁻¹) x := by
    intro x hx
    have h0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h1 : HasDerivAt (fun x : ℝ => -((x ^ 2)⁻¹) / 2) (-(-(2 * x) / (x ^ 2) ^ 2) / 2) x :=
      ((h0.inv (pow_ne_zero 2 hx)).neg.div_const 2)
    have e : (x ^ 3)⁻¹ = -(-(2 * x) / (x ^ 2) ^ 2) / 2 := by
      field_simp
    rw [e]
    exact h1
  obtain ⟨u, hu0, ε', hε', hu⟩ :=
    hC1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (Sx x₀)
  refine ⟨fun x => u (Sx x), hu0, ?_⟩
  have hScont : ContinuousAt Sx x₀ := (hS x₀ hx₀).continuousAt
  have hucont : ContinuousAt u (Sx x₀) :=
    (hu (Sx x₀) ⟨by linarith, by linarith⟩).continuousAt
  have hycont : ContinuousAt (fun x => u (Sx x)) x₀ := ContinuousAt.comp (g := u) hucont hScont
  have hy0 : (fun x => u (Sx x)) x₀ = y₀ := hu0
  have e1 : ∀ᶠ x in 𝓝 x₀, x ≠ 0 := isOpen_ne.mem_nhds hx₀
  have e2 : ∀ᶠ x in 𝓝 x₀, Sx x ∈ Ioo (Sx x₀ - ε') (Sx x₀ + ε') :=
    hScont.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have e3 : ∀ᶠ x in 𝓝 x₀, deriv f (u (Sx x)) ≠ 0 := by
    have h : ContinuousAt (fun x => deriv f (u (Sx x))) x₀ :=
      ContinuousAt.comp (g := deriv f) (by rw [hu0]; exact hdc) hycont
    exact h.eventually_ne (by show deriv f (u (Sx x₀)) ≠ 0; rw [hu0]; exact hd₀)
  have e4 : ∀ᶠ x in 𝓝 x₀, 0 < disc b f (u (Sx x)) := by
    have h : ContinuousAt (fun x => disc b f (u (Sx x))) x₀ :=
      ContinuousAt.comp (g := disc b f) (by rw [hu0]; exact hDc) hycont
    exact h.eventually (lt_mem_nhds (by show 0 < disc b f (u (Sx x₀)); rw [hu0]; exact hD₀))
  have e5 : ∀ᶠ x in 𝓝 x₀, W (u (Sx x)) ≠ 0 := by
    have h : ContinuousAt (fun x => W (u (Sx x))) x₀ :=
      ContinuousAt.comp (g := W) (by rw [hu0]; exact hC1.continuousAt) hycont
    exact h.eventually_ne (by show W (u (Sx x₀)) ≠ 0; rw [hu0]; exact hW0)
  have eall : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (fun x => u (Sx x)) x ∧
      deriv (fun x => u (Sx x)) x ≠ 0 ∧ lhs f (fun x => u (Sx x)) x = b ^ 2 := by
    filter_upwards [e1, e2, e3, e4, e5] with x h1 h2 h3 h4 h5
    have hder : HasDerivAt (fun x => u (Sx x)) (W (u (Sx x)) * (x ^ 3)⁻¹) x :=
      HasDerivAt.comp x (hu (Sx x) h2) (hS x h1)
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 h1
    have hdv : deriv (fun x => u (Sx x)) x = W (u (Sx x)) * (x ^ 3)⁻¹ := hder.deriv
    have hne : deriv (fun x => u (Sx x)) x ≠ 0 := by
      rw [hdv]; exact mul_ne_zero h5 (inv_ne_zero hx3)
    refine ⟨hder.differentiableAt, hne, ?_⟩
    rw [part1 b f hf2 (fun x => u (Sx x)) x h1 hne]
    right
    refine ⟨h3, h4.le, ?_⟩
    have hw : x ^ 3 * deriv (fun x => u (Sx x)) x = W (u (Sx x)) := by
      rw [hdv]; field_simp
    rcases hW with rfl | rfl
    · left; exact hw
    · right; exact hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp eall
  refine ⟨ε, hε, fun x hx => hball x ?_⟩
  rw [Real.ball_eq_Ioo]; exact hx

end W59256

open Set Filter Topology OMA.S_mo_59256 W59256 in
theorem OMA.solution : type_of% @OMA.S_mo_59256.main := by
  intro b
  refine ⟨fun f hf y x hx hy => part1 b f hf y x hx hy, ?_⟩
  intro f hf x₀ y₀ hx₀ hd₀ hD₀
  have hf3 : ContDiff ℝ ((1 : ℕ) + 2 : ℕ) f := by exact_mod_cast hf
  have hf3' : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) f := by exact_mod_cast hf
  have hd2 : ContDiff ℝ 2 (deriv f) := by
    have := ContDiff.iterate_deriv' 2 1 hf3'
    simpa using this
  have hd1 : ContDiff ℝ 1 (deriv f) := hd2.of_le (by norm_num)
  have hdd1 : ContDiff ℝ 1 (deriv (deriv f)) := by
    have := ContDiff.iterate_deriv' 1 2 hf3
    simpa using this
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hQ : ContDiff ℝ 1 (qCoef b f) := by
    unfold qCoef
    exact ((hf1.sub ((hd1.pow 2).div_const 4)).sub contDiff_const)
  have hDc : ContDiff ℝ 1 (disc b f) := by
    unfold disc
    exact (hQ.pow 2).add ((contDiff_const.mul (hd1.pow 2)).mul hdd1)
  have hsqrt : ContDiffAt ℝ 1 (fun t => Real.sqrt (disc b f t)) y₀ :=
    hDc.contDiffAt.sqrt hD₀.ne'
  have hden : ContDiffAt ℝ 1 (fun t => 2 * deriv f t) y₀ := (contDiff_const.mul hd1).contDiffAt
  have hden0 : 2 * deriv f y₀ ≠ 0 := mul_ne_zero two_ne_zero hd₀
  have hP : ContDiffAt ℝ 1 (rootP b f) y₀ := (hQ.contDiffAt.add hsqrt).div hden hden0
  have hM : ContDiffAt ℝ 1 (rootM b f) y₀ := (hQ.contDiffAt.sub hsqrt).div hden hden0
  have hspos : 0 < Real.sqrt (disc b f y₀) := Real.sqrt_pos.mpr hD₀
  by_cases hP0 : rootP b f y₀ = 0
  · have hM0 : rootM b f y₀ ≠ 0 := by
      intro hM0
      unfold rootP at hP0
      unfold rootM at hM0
      rw [div_eq_zero_iff] at hP0 hM0
      rcases hP0 with h1 | h1
      · rcases hM0 with h2 | h2
        · linarith
        · exact hden0 h2
      · exact hden0 h1
    exact core b f hf x₀ y₀ hx₀ hd₀ hD₀ (rootM b f) (Or.inr rfl) hM hM0
      hd1.continuous.continuousAt hDc.continuous.continuousAt
  · exact core b f hf x₀ y₀ hx₀ hd₀ hD₀ (rootP b f) (Or.inl rfl) hP hP0
      hd1.continuous.continuousAt hDc.continuous.continuousAt
