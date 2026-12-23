import OMAStatements.S_mo_342988

namespace OMA.P_mo_342988
open MeasureTheory ProbabilityTheory OMA.S_mo_342988
open scoped ENNReal

theorem meas_sq {α : Type*} [MeasurableSpace α] {n : ℕ} {a b : α → Vec n}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun x => sqDist (a x) (b x) := by
  unfold sqDist
  exact Finset.measurable_sum _ (fun i _ =>
    (((measurable_pi_apply i).comp ha).sub ((measurable_pi_apply i).comp hb)).pow_const 2)

theorem sqDist_nonneg {n : ℕ} (a b : Vec n) : 0 ≤ sqDist a b :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem decomp {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec m) (ε : Ω → Vec n)
    (hX : Measurable X) (hε : Measurable ε)
    (hindep : IndepFun X ε μ)
    (hsecond : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcenter : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
    (f : Vec m → Vec n) (hf : Measurable f) (g : Vec m → Vec n) (hg : Measurable g) :
    (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω))) ∂μ) := by
  set A := fun ω => sqDist (g (X ω)) (f (X ω) + ε ω) with hA
  set B := fun ω => sqDist (ε ω) 0 with hB
  set Cc := fun ω => sqDist (g (X ω)) (f (X ω)) with hC
  set D : Fin n → Ω → ℝ := fun i ω => g (X ω) i - f (X ω) i with hD
  have hgX : Measurable fun ω => g (X ω) := hg.comp hX
  have hfX : Measurable fun ω => f (X ω) := hf.comp hX
  have hAm : Measurable A := meas_sq hgX (hfX.add hε)
  have hBm : Measurable B := meas_sq hε measurable_const
  have hCm : Measurable Cc := meas_sq hgX hfX
  have hDm : ∀ i, Measurable (D i) := fun i =>
    ((measurable_pi_apply i).comp hgX).sub ((measurable_pi_apply i).comp hfX)
  have hBi : Integrable B μ := by
    have : B = fun ω => ∑ i, (fun ω => ε ω i) ω ^ 2 := by
      funext ω; simp [hB, sqDist]
    rw [this]
    exact integrable_finsetSum _ (fun i _ => (hsecond i).integrable_sq)
  have hBfin : (∫⁻ ω, ENNReal.ofReal (B ω) ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => sqDist_nonneg _ _))).mp hBi.2
  have hineq : ∀ ω, Cc ω ≤ 2 * A ω + 2 * B ω := by
    intro ω
    simp only [hA, hB, hC, sqDist, Pi.add_apply, Pi.zero_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by
      nlinarith [sq_nonneg (g (X ω) i - (f (X ω) i + ε ω i) - (ε ω i - 0))])
  by_cases hCfin : (∫⁻ ω, ENNReal.ofReal (Cc ω) ∂μ) = ∞
  · rw [hCfin, add_top]
    by_contra hne
    have hlt : (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) < ∞ := lt_top_iff_ne_top.mpr hne
    have hle : (∫⁻ ω, ENNReal.ofReal (Cc ω) ∂μ) ≤
        ∫⁻ ω, (2 * ENNReal.ofReal (A ω) + 2 * ENNReal.ofReal (B ω)) ∂μ := by
      apply lintegral_mono
      intro ω
      calc ENNReal.ofReal (Cc ω) ≤ ENNReal.ofReal (2 * A ω + 2 * B ω) :=
            ENNReal.ofReal_le_ofReal (hineq ω)
        _ = 2 * ENNReal.ofReal (A ω) + 2 * ENNReal.ofReal (B ω) := by
          rw [ENNReal.ofReal_add (by have := sqDist_nonneg (g (X ω)) (f (X ω) + ε ω); positivity)
            (by have := sqDist_nonneg (ε ω) 0; positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          simp
    rw [lintegral_add_left (hAm.ennreal_ofReal.const_mul 2),
      lintegral_const_mul _ hAm.ennreal_ofReal,
      lintegral_const_mul _ hBm.ennreal_ofReal, hCfin] at hle
    have : 2 * (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) + 2 * (∫⁻ ω, ENNReal.ofReal (B ω) ∂μ) < ∞ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hlt,
        ENNReal.mul_lt_top (by norm_num) hBfin⟩
    exact (ne_of_lt this) (top_le_iff.mp hle)
  · have hCi : Integrable Cc μ :=
      ⟨hCm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ (fun ω => sqDist_nonneg _ _))).mpr (lt_top_iff_ne_top.mpr hCfin)⟩
    have hDL2 : ∀ i, MemLp (D i) 2 μ := by
      intro i
      rw [memLp_two_iff_integrable_sq (hDm i).aestronglyMeasurable]
      refine hCi.mono' ((hDm i).pow_const 2).aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [hC, hD, sqDist]
      exact Finset.single_le_sum (f := fun j => (g (X ω) j - f (X ω) j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hind : ∀ i, IndepFun (D i) (fun ω => ε ω i) μ := by
      intro i
      exact hindep.comp (φ := fun x => g x i - f x i) (ψ := fun e : Vec n => e i)
        (((measurable_pi_apply i).comp hg).sub ((measurable_pi_apply i).comp hf))
        (by exact measurable_pi_apply (X := fun _ : Fin n => ℝ) i)
    have hPi : ∀ i, Integrable (D i * fun ω => ε ω i) μ := fun i =>
      (hind i).integrable_mul ((hDL2 i).integrable one_le_two) ((hsecond i).integrable one_le_two)
    have hP0 : ∀ i, ∫ ω, (D i * fun ω => ε ω i) ω ∂μ = 0 := by
      intro i
      rw [(hind i).integral_mul_eq_mul_integral (hDm i).aestronglyMeasurable
        ((hsecond i).1), hcenter i, mul_zero]
    have hid : A = fun ω => B ω + Cc ω - 2 * ∑ i, (D i * fun ω => ε ω i) ω := by
      funext ω
      simp only [hA, hB, hC, hD, sqDist, Pi.add_apply, Pi.zero_apply, Pi.mul_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hPsum : Integrable (fun ω => ∑ i, (D i * fun ω => ε ω i) ω) μ :=
      integrable_finsetSum _ (fun i _ => hPi i)
    have hAi : Integrable A μ := by
      rw [hid]; exact (hBi.add hCi).sub (hPsum.const_mul 2)
    have hintA : ∫ ω, A ω ∂μ = ∫ ω, B ω ∂μ + ∫ ω, Cc ω ∂μ := by
      rw [hid]; beta_reduce
      rw [integral_sub (show Integrable (fun ω => B ω + Cc ω) μ from hBi.add hCi) (hPsum.const_mul 2), integral_add hBi hCi,
        integral_const_mul, integral_finsetSum _ (fun i _ => hPi i)]
      have hP0' : ∀ i, ∫ ω, D i ω * ε ω i ∂μ = 0 := hP0
      simp [hP0']
    have nn : ∀ (F : Ω → ℝ), (∀ ω, 0 ≤ F ω) → 0 ≤ᵐ[μ] F := fun F h => ae_of_all _ h
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (nn _ (fun ω => sqDist_nonneg _ _)),
      ← ofReal_integral_eq_lintegral_ofReal hBi (nn _ (fun ω => sqDist_nonneg _ _)),
      ← ofReal_integral_eq_lintegral_ofReal hCi (nn _ (fun ω => sqDist_nonneg _ _)), hintA,
      ENNReal.ofReal_add (integral_nonneg (fun ω => sqDist_nonneg _ _))
        (integral_nonneg (fun ω => sqDist_nonneg _ _))]
end OMA.P_mo_342988

open MeasureTheory in
/-- Push the risk to Ω via lintegral_map; expand the square, kill the cross term by independence and centering (L² case) or show both sides are infinite. -/
theorem OMA.solution : type_of% @OMA.S_mo_342988.main := by
  intro Ω _ m n μ _ X ε hX hε hindep hsecond hcenter f hf
  have hF : Measurable (fun ω => (X ω, f (X ω) + ε ω)) := hX.prodMk ((hf.comp hX).add hε)
  have hrisk : ∀ g : OMA.S_mo_342988.Vec m → OMA.S_mo_342988.Vec n, Measurable g →
      OMA.S_mo_342988.modelRisk (OMA.S_mo_342988.modelLaw μ X ε f) g =
        ∫⁻ ω, ENNReal.ofReal (OMA.S_mo_342988.sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ := by
    intro g hg
    unfold OMA.S_mo_342988.modelRisk OMA.S_mo_342988.modelLaw
    exact lintegral_map (f := fun z : OMA.S_mo_342988.Vec m × OMA.S_mo_342988.Vec n =>
        ENNReal.ofReal (OMA.S_mo_342988.sqDist (g z.1) z.2))
      (OMA.P_mo_342988.meas_sq (hg.comp measurable_fst) measurable_snd).ennreal_ofReal hF
  refine ⟨Measure.isProbabilityMeasure_map hF.aemeasurable, fun g hg => ⟨hrisk g hg, ?_, ?_⟩⟩
  · rw [hrisk g hg]
    exact OMA.P_mo_342988.decomp μ X ε hX hε hindep hsecond hcenter f hf g hg
  · rw [hrisk g hg, hrisk f hf, OMA.P_mo_342988.decomp μ X ε hX hε hindep hsecond hcenter f hf g hg,
      OMA.P_mo_342988.decomp μ X ε hX hε hindep hsecond hcenter f hf f hf]
    have : ∀ ω, OMA.S_mo_342988.sqDist (f (X ω)) (f (X ω)) = 0 := fun ω => by
      simp [OMA.S_mo_342988.sqDist]
    simp only [this, ENNReal.ofReal_zero, lintegral_zero, add_zero]
    exact le_self_add
