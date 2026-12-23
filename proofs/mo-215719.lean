import OMAStatements.S_mo_215719

namespace OMA.P_mo_215719

open MeasureTheory Filter Topology OMA.S_mo_215719

/-- The uniform law on `Bool` (a fair Bernoulli variable). -/
noncomputable def μ : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure μ :=
  ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩

theorem integral_μ (g : Bool → ℝ) : ∫ b, g b ∂μ = (g true + g false) / 2 := by
  rw [μ, integral_add_measure ((Integrable.of_finite (μ := Measure.dirac true)).smul_measure
      (by simp)) ((Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp
  ring

/-- The function `φ(x) = 2 x²`; note `φ x / x = 2 x` for every real `x` (also at `0`). -/
noncomputable def φ (x : ℝ) : ℝ := 2 * x ^ 2

theorem admissible : Admissible φ := by
  have e : (fun x => φ x / x) = (2 * ·) := by
    ext x; rcases eq_or_ne x 0 with rfl | h <;> simp [φ] <;> field_simp
  refine ⟨(convexOn_pow 2).smul zero_le_two, fun x _ => by unfold φ; positivity, ?_, ?_⟩ <;> rw [e]
  · exact ((continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
  · exact tendsto_id.const_mul_atTop two_pos

/-- If `X true = 1` and `X false = 0`, the admissible `c` are exactly `c ≥ 1`, so `‖X‖_φ = 1`. -/
theorem norm_bool (X : Bool → ℝ) (ht : X true = 1) (hf : X false = 0) :
    orliczNorm φ μ X = 1 := by
  refine (congrArg sInf (Set.ext fun c => ?_)).trans csInf_Ici
  simp only [Set.mem_setOf_eq, integral_μ, ht, hf, φ, Set.mem_Ici, abs_one, abs_zero, zero_div]
  constructor
  · rintro ⟨hc, -, h⟩
    by_contra h'
    have : 1 < 1 / c := by rw [lt_div_iff₀ hc]; linarith
    nlinarith
  · intro h
    have : 1 / c ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨by linarith, Integrable.of_finite, ?_⟩
    nlinarith [pow_le_one₀ (n := 2) (by positivity) this]

/-- The function `f(z, y) = z y` on `{0,1}²`. -/
noncomputable def f (p : Bool × Bool) : ℝ := if p.1 && p.2 then 1 else 0

end OMA.P_mo_215719

open MeasureTheory OMA.P_mo_215719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215719.main) := by
  intro h
  have hm : (4 / 5 : ℝ) ∈ {c : ℝ | 0 < c ∧ Integrable (fun p => φ (|f p| / c)) (μ.prod μ) ∧
      ∫ p, φ (|f p| / c) ∂(μ.prod μ) ≤ 1} := by
    refine ⟨by norm_num, Integrable.of_finite, ?_⟩
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_μ, f]
    simp [φ]
    norm_num
  have key := h φ admissible Bool Bool μ μ inferInstance inferInstance f (by fun_prop) ⟨_, hm⟩
  have hz : OMA.S_mo_215719.orliczNorm φ μ (fun z => f (z, false)) = 0 := by
    refine (congrArg sInf (Set.ext fun c => ?_)).trans csInf_Ioi
    simp [f, φ]
  rw [norm_bool _ (norm_bool _ (by simp [f]) (by simp [f])) hz] at key
  linarith [key.trans (csInf_le ⟨0, fun c hc => hc.1.le⟩ hm)]
