import OMAStatements.S_mo_398222

open Set Real MeasureTheory OMA.S_mo_398222
open scoped RealInnerProductSpace ContDiff

private theorem fixedTest {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) :
    energy Ω u (fun _ ↦ 1) = 0 := by simp [energy]

private theorem constantSpace {n : ℕ} (Ω : Set (Space n)) (c : ℝ) (v : Space n → ℝ) :
    energy Ω (fun _ ↦ c) v = 0 := by simp [energy]

private theorem totalMass {n : ℕ} (Ω : Set (Space n)) (u : Field n) (t : ℝ) :
    moment Ω u (fun _ ↦ 1) t = ∫ x in Ω, u t x := by simp [moment]

theorem OMA.solution : type_of% @OMA.S_mo_398222.main := by
  intro n _ Ω ho hn hb d _
  dsimp only
  constructor
  · rintro ⟨y,p,hyp⟩
    obtain ⟨initial,_,test⟩ := hyp
    obtain ⟨cy,cp,evol⟩ := test (fun _ ↦ 1) contDiff_const
    let Y := moment Ω y (fun _ ↦ 1)
    let P := moment Ω p (fun _ ↦ 1)
    let T := π / 2
    have dYP (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Y (P t) t ∧ HasDerivAt P (-Y t) t := by
      obtain ⟨dy,dp⟩ := evol t ht
      simpa only [Y,P,totalMass,mul_one,fixedTest,mul_zero,sub_zero,add_zero,integral_neg] using And.intro dy dp
    let Q (t : ℝ) := Y t * cos t - P t * sin t
    have cq : ContinuousOn Q (Icc 0 T) := (cy.mul continuous_cos.continuousOn).sub
      (cp.mul continuous_sin.continuousOn)
    have dq (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Q 0 t := by
      obtain ⟨dy,dp⟩ := dYP t ht
      apply ((dy.mul (hasDerivAt_cos t)).sub (dp.mul (hasDerivAt_sin t))).congr_deriv
      ring
    have hT : 0 < T := by dsimp [T]; positivity
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) hT cq dq
    have constQ : Q T = Q 0 := by
      have := (div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr hT.ne')
      linarith
    have hy : Y 0 = 0 := by
      rw [show Y 0 = ∫ x in Ω, y 0 x from totalMass ..]
      calc
        _ = ∫ _ in Ω, (0 : ℝ) := setIntegral_congr_fun ho.measurableSet fun x hx ↦ (initial x hx).1
        _ = _ := by simp
    have hp : P T = volume.real Ω := by
      rw [show P T = ∫ x in Ω, p T x from totalMass ..]
      calc
        _ = ∫ _ in Ω, (1 : ℝ) := setIntegral_congr_fun ho.measurableSet fun x hx ↦ (initial x hx).2
        _ = _ := by simp
    have hm : 0 < volume.real Ω := ENNReal.toReal_pos (ho.measure_pos volume hn).ne' (hb.measure_lt_top).ne
    simp [Q,T,hy,show P (π/2) = volume.real Ω from hp] at constQ
    linarith
  · intro A
    refine ⟨fun x _ ↦ ⟨by simp,by simp⟩,fun t _ ↦ ⟨contDiffOn_const,contDiffOn_const⟩,?_⟩
    intro v hv
    let M := ∫ x in Ω, v x
    have ms (t : ℝ) : moment Ω (fun t _ ↦ A * sin t) v t = A * sin t * M := by
      simp only [moment,integral_const_mul,M]
    have mc (t : ℝ) : moment Ω (fun t _ ↦ A * cos t) v t = A * cos t * M := by
      simp only [moment,integral_const_mul,M]
    simp_rw [funext ms,funext mc]
    refine ⟨by fun_prop,by fun_prop,?_⟩
    intro t ht
    constructor
    · simpa [constantSpace,integral_neg,integral_const_mul,M] using ((hasDerivAt_sin t).const_mul A).mul_const M
    · simpa [constantSpace,integral_neg,integral_const_mul,M] using ((hasDerivAt_cos t).const_mul A).mul_const M
