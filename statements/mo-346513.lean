import Mathlib

/-!
# Bounded holomorphic section

Source: https://mathoverflow.net/questions/346513

Question (MathOverflow 346513): Is it possible that there exists a multivalued holomorphic
function `φ ≢ 0` from `ℂℙ¹` to `ℂ^k` that has monodromies `A₁, ..., Aₙ ∈ GL_k(ℂ)` around points
`u₁, ..., uₙ` respectively such that two properties hold:
1. `A_j^3 = Id` for every `j`;
2. `φ(z) = o(1)` for `z` near any `u_j`?

Conventions:
* `ℂℙ¹` is modeled as the one-point compactification `OnePoint ℂ` (`ℂ ∪ {∞}`).
* By Möbius invariance on `ℂℙ¹`, a finite nonempty set of `n ≥ 1` distinct singularities in `ℂℙ¹`
  can be placed in the finite chart `ℂ` via an injective map `u : Fin n → ℂ` (leaving `∞` in the
  punctured sphere `U := {p : OnePoint ℂ // ∀ j, p ≠ (u j : OnePoint ℂ)}`). Regularity
  (holomorphicity, no pole or branching) at `∞` is explicitly enforced in the `w ↦ w⁻¹` chart.
* A multivalued holomorphic function `φ` on `U` with linear monodromy representation in `GL_k(ℂ)` is
  formalized via homotopy-invariant analytic continuation along continuous paths from a basepoint
  `z₀ : U`, together with a homotopy-invariant homomorphism `monodromy : Path z₀ z₀ → GL_k(ℂ)`
  acting on branches by `eval (α.trans γ) = (monodromy α).val.mulVec (eval γ)`.
* Property (1) requires that for every `j`, every sufficiently small positive circular loop `ℓ_j`
  around `u j` conjugated by any path `β` from `z₀` to `ℓ_j(0)` has monodromy `A_j` with `A_j^3 = 1`.
* Property (2) requires that for every `j`, there is a punctured disk `0 < ‖z - u j‖ < r` avoiding
  the other singularities on which every analytic continuation branch `eval (β.trans σ)` (for any
  path `σ` staying inside the punctured disk) tends to `0` as `σ(1) → u j`.
-/

namespace OMA.S_mo_346513

open scoped Topology

/-- The punctured Riemann sphere `ℂℙ¹ \ {u 0, ..., u (n - 1)}`. -/
abbrev PuncturedSphere {n : ℕ} (u : Fin n → ℂ) : Type :=
  {p : OnePoint ℂ // ∀ j : Fin n, p ≠ (u j : OnePoint ℂ)}

/-- The chart `w ↦ w⁻¹` around `∞` on `OnePoint ℂ`, sending `0` to `∞`. -/
noncomputable def invChart (w : ℂ) : OnePoint ℂ :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)

/-- Radial segment in the finite chart from `z₁` to `z` inside a disk `Metric.ball z₁ r` avoiding
`u`. -/
noncomputable def radialPath {n : ℕ} {u : Fin n → ℂ} {z₁ z : ℂ} {r : ℝ}
    (hball : ∀ w ∈ Metric.ball z₁ r, ∀ j : Fin n, w ≠ u j)
    (hz₁ : z₁ ∈ Metric.ball z₁ r) (hz : z ∈ Metric.ball z₁ r) :
    Path (⟨(z₁ : OnePoint ℂ), fun j h => hball z₁ hz₁ j (OnePoint.coe_eq_coe.mp h)⟩ : PuncturedSphere u)
         (⟨(z : OnePoint ℂ), fun j h => hball z hz j (OnePoint.coe_eq_coe.mp h)⟩ : PuncturedSphere u) where
  toFun t :=
    ⟨((z₁ + (t : ℝ) • (z - z₁) : ℂ) : OnePoint ℂ), fun j h => by
      have hmem : z₁ + (t : ℝ) • (z - z₁) ∈ Metric.ball z₁ r := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hsub : z₁ + (t : ℝ) • (z - z₁) - z₁ = (t : ℝ) • (z - z₁) := by ring
        rw [hsub, norm_smul, Real.norm_of_nonneg t.2.1]
        calc (t : ℝ) * ‖z - z₁‖ ≤ 1 * ‖z - z₁‖ :=
              mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
          _ = ‖z - z₁‖ := one_mul _
          _ < r := hz
      exact hball _ hmem j (OnePoint.coe_eq_coe.mp h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact OnePoint.continuous_coe.comp
      (continuous_const.add (continuous_subtype_val.smul continuous_const))
  source' := by ext; simp
  target' := by ext; simp

/-- Radial segment in the `w = 1/z` chart from `∞` (`w = 0`) to `invChart w` inside
`Metric.ball 0 r` where `∀ j, ‖u j‖ < r⁻¹`. -/
noncomputable def invRadialPath {n : ℕ} {u : Fin n → ℂ} {r : ℝ}
    (_hr : 0 < r) (hu : ∀ j : Fin n, ‖u j‖ < r⁻¹)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
    Path (⟨OnePoint.infty, fun j h => OnePoint.coe_ne_infty (u j) h.symm⟩ : PuncturedSphere u)
         (⟨invChart w, fun j h => by
            by_cases hw0 : w = 0
            · simp [invChart, hw0] at h
            · simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at h
              have hwlt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
              have hgt : r⁻¹ < ‖w⁻¹‖ := by
                rw [norm_inv]
                exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) hwlt
              rw [h] at hgt
              exact not_lt_of_gt (hu j) hgt⟩ : PuncturedSphere u) where
  toFun t :=
    ⟨invChart ((t : ℝ) • w), fun j h => by
      by_cases htw : (t : ℝ) • w = 0
      · simp [invChart, htw] at h
      · simp only [invChart, if_neg htw, OnePoint.coe_eq_coe] at h
        have hwlt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have htw_lt : ‖(t : ℝ) • w‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg t.2.1]
          calc (t : ℝ) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
            _ = ‖w‖ := one_mul _
            _ < r := hwlt
        have hgt : r⁻¹ < ‖((t : ℝ) • w)⁻¹‖ := by
          rw [norm_inv]
          exact inv_strictAnti₀ (norm_pos_iff.mpr htw) htw_lt
        rw [h] at hgt
        exact not_lt_of_gt (hu j) hgt⟩
  continuous_toFun := by
    have hcont_inv : Continuous invChart := by
      rw [continuous_iff_continuousAt]
      intro w₀
      by_cases hw₀ : w₀ = 0
      · subst hw₀
        rw [ContinuousAt, invChart, if_pos rfl, Filter.Tendsto, OnePoint.le_nhds_infty]
        intro K _ hK
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        let r₀ : ℝ := (max R 0 + 1)⁻¹
        have hr₀ : 0 < r₀ := inv_pos.mpr (by linarith [le_max_right R 0])
        rw [Filter.mem_map]
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
        by_cases hw0 : w = 0
        · simp [invChart, hw0, OnePoint.coe_ne_infty]
        · simp only [Set.mem_preimage, invChart, if_neg hw0]
          left
          refine ⟨w⁻¹, ?_, rfl⟩
          intro hmem
          have hle : ‖w⁻¹‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          have hwlt : ‖w‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hgt : max R 0 + 1 < ‖w‖⁻¹ := by
            rw [← inv_inv (max R 0 + 1)]
            exact inv_strictAnti₀ hwpos hwlt
          rw [norm_inv] at hle
          linarith [le_max_left R 0]
      · have hev : invChart =ᶠ[𝓝 w₀] fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ) := by
          filter_upwards [isOpen_ne.mem_nhds hw₀] with w hw
          simp [invChart, hw]
        exact (OnePoint.continuous_coe.continuousAt.comp
          (continuousAt_inv₀ hw₀)).congr hev.symm
    exact Continuous.subtype_mk
      (hcont_inv.comp (continuous_subtype_val.smul continuous_const)) _
  source' := by ext; simp [invChart]
  target' := by ext; simp

/-- Basepoint `u j + r` of the small circle around `u j` in `PuncturedSphere u`. -/
noncomputable def smallCircleBase {n : ℕ} (u : Fin n → ℂ) (j : Fin n) (r : ℝ)
    (hr : 0 < r) (hsep : ∀ i : Fin n, i ≠ j → r < ‖u i - u j‖) : PuncturedSphere u :=
  ⟨((u j + (r : ℂ) : ℂ) : OnePoint ℂ), fun i h => by
    have heq := OnePoint.coe_eq_coe.mp h
    by_cases hij : i = j
    · subst hij
      have : (r : ℂ) = 0 := by linear_combination heq
      exact hr.ne' (Complex.ofReal_eq_zero.mp this)
    · have hlt := hsep i hij
      have hnorm : ‖u i - u j‖ = r := by
        have : u i - u j = (r : ℂ) := by linear_combination -heq
        rw [this, Complex.norm_real, Real.norm_of_nonneg hr.le]
      linarith⟩

/-- Small positively oriented circular loop `t ↦ u j + r * exp(2π i t)` around `u j`. -/
noncomputable def smallCircleLoop {n : ℕ} (u : Fin n → ℂ) (j : Fin n) (r : ℝ)
    (hr : 0 < r) (hsep : ∀ i : Fin n, i ≠ j → r < ‖u i - u j‖) :
    Path (smallCircleBase u j r hr hsep) (smallCircleBase u j r hr hsep) where
  toFun t :=
    ⟨((u j + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) : ℂ) : OnePoint ℂ),
      fun i h => by
        have heq := OnePoint.coe_eq_coe.mp h
        have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
          have : 2 * Real.pi * Complex.I * (t : ℝ) = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        by_cases hij : i = j
        · subst hij
          have h0 : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = 0 := by
            linear_combination heq
          have hn := congrArg norm h0
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp_norm, mul_one,
            norm_zero] at hn
          linarith
        · have hlt := hsep i hij
          have hsub : u i - u j = (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
            linear_combination -heq
          have hn : ‖u i - u j‖ = r := by
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp_norm, mul_one]
          linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact OnePoint.continuous_coe.comp
      (continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)))))
  source' := by ext; simp [smallCircleBase]
  target' := by
    ext
    simp [smallCircleBase, Complex.exp_two_pi_mul_I]

/-- A multivalued holomorphic function `φ` on `ℂℙ¹ \ {u 0, ..., u (n - 1)}` with values in `ℂ^k`
and linear monodromy representation in `GL_k(ℂ)`. -/
structure MultivaluedHolomorphic {n : ℕ} (k : ℕ) (u : Fin n → ℂ) (z₀ : PuncturedSphere u) where
  eval : ∀ {z : PuncturedSphere u}, Path z₀ z → (Fin k → ℂ)
  homotopic_eq : ∀ {z : PuncturedSphere u} {γ₁ γ₂ : Path z₀ z},
    γ₁.Homotopic γ₂ → eval γ₁ = eval γ₂
  monodromy : Path z₀ z₀ → Matrix.GeneralLinearGroup (Fin k) ℂ
  monodromy_homotopic : ∀ {α₁ α₂ : Path z₀ z₀},
    α₁.Homotopic α₂ → monodromy α₁ = monodromy α₂
  monodromy_trans : ∀ (α₁ α₂ : Path z₀ z₀),
    monodromy (α₁.trans α₂) = monodromy α₁ * monodromy α₂
  eval_trans_loop : ∀ {z : PuncturedSphere u} (α : Path z₀ z₀) (γ : Path z₀ z),
    eval (α.trans γ) = (monodromy α).val.mulVec (eval γ)
  holomorphic_finite : ∀ (z₁ : ℂ) (r : ℝ)
    (hball : ∀ w ∈ Metric.ball z₁ r, ∀ j : Fin n, w ≠ u j)
    (hz₁ : z₁ ∈ Metric.ball z₁ r)
    (γ : Path z₀ ⟨(z₁ : OnePoint ℂ), fun j h => hball z₁ hz₁ j (OnePoint.coe_eq_coe.mp h)⟩),
    ∃ f : ℂ → (Fin k → ℂ), DifferentiableOn ℂ f (Metric.ball z₁ r) ∧
      ∀ z (hz : z ∈ Metric.ball z₁ r), f z = eval (γ.trans (radialPath hball hz₁ hz))
  holomorphic_infty : ∀ (r : ℝ) (hr : 0 < r) (hu : ∀ j : Fin n, ‖u j‖ < r⁻¹)
    (γ : Path z₀ ⟨OnePoint.infty, fun j h => OnePoint.coe_ne_infty (u j) h.symm⟩),
    ∃ f : ℂ → (Fin k → ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) ∧
      ∀ w (hw : w ∈ Metric.ball (0 : ℂ) r), f w = eval (γ.trans (invRadialPath hr hu hw))

/-- Property (1): every local monodromy `A_j` around `u j` satisfies `A_j^3 = 1`. -/
def HasOrderThreeMonodromies {n k : ℕ} {u : Fin n → ℂ} {z₀ : PuncturedSphere u}
    (φ : MultivaluedHolomorphic k u z₀) : Prop :=
  ∀ (j : Fin n) (r : ℝ) (hr : 0 < r) (hsep : ∀ i : Fin n, i ≠ j → r < ‖u i - u j‖)
    (β : Path z₀ (smallCircleBase u j r hr hsep)),
    (φ.monodromy ((β.trans (smallCircleLoop u j r hr hsep)).trans β.symm)) ^ 3 = 1

/-- Property (2): `φ(z) = o(1)` as `z → u j` on every branch in a punctured neighborhood of `u j`. -/
def VanishesNearSingularities {n k : ℕ} {u : Fin n → ℂ} {z₀ : PuncturedSphere u}
    (φ : MultivaluedHolomorphic k u z₀) : Prop :=
  ∀ j : Fin n, ∃ r : ℝ, 0 < r ∧ (∀ i : Fin n, i ≠ j → r < ‖u i - u j‖) ∧
    ∀ (z₁ : ℂ) (_ : z₁ ∈ Metric.ball (u j) r \ {u j})
      (hz₁U : ∀ i : Fin n, (z₁ : OnePoint ℂ) ≠ (u i : OnePoint ℂ))
      (β : Path z₀ (⟨(z₁ : OnePoint ℂ), hz₁U⟩ : PuncturedSphere u))
      (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
        ∀ (z : ℂ) (_ : z ∈ Metric.ball (u j) δ \ {u j})
          (hzU : ∀ i : Fin n, (z : OnePoint ℂ) ≠ (u i : OnePoint ℂ))
          (σ : Path (⟨(z₁ : OnePoint ℂ), hz₁U⟩ : PuncturedSphere u)
                    (⟨(z : OnePoint ℂ), hzU⟩ : PuncturedSphere u)),
          (∀ t, ∃ w : ℂ, (σ t).val = (w : OnePoint ℂ) ∧ w ∈ Metric.ball (u j) r \ {u j}) →
          ‖φ.eval (β.trans σ)‖ < ε

/-- Does there exist a nonzero multivalued holomorphic function `φ` on `ℂℙ¹ \ {u₁, ..., uₙ}`
(`n ≥ 1`, `k ≥ 1`) with monodromies `A_j ∈ GL_k(ℂ)` around `u_j` satisfying `A_j^3 = 1` and
`φ(z) = o(1)` as `z → u_j`? -/
theorem main :
    ∃ (k n : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ n)
      (u : Fin n → ℂ) (_ : Function.Injective u)
      (z₀ : PuncturedSphere u)
      (φ : MultivaluedHolomorphic k u z₀),
      (∃ (z : PuncturedSphere u) (γ : Path z₀ z), φ.eval γ ≠ 0) ∧
      HasOrderThreeMonodromies φ ∧
      VanishesNearSingularities φ := by
  sorry

end OMA.S_mo_346513
