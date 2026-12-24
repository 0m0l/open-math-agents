import OMAStatements.S_finance_sabr_right_wing_correction

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped NNReal ENNReal
open OMA.S_finance_sabr_right_wing_correction

namespace OMA.Aux

abbrev E3 := ℝ × ℝ × ℝ
abbrev e0 : E3 := (1, 0, 0)
abbrev e1 : E3 := (0, 1, 0)
abbrev e2 : E3 := (0, 0, 1)

structure Reg (G : E3 → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  b0 : ∀ q, |G q| ≤ C
  b1 : ∀ q, ‖fderiv ℝ G q‖ ≤ C
  b2 : ∀ q, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ C
  l0 : ∀ p q, |G p - G q| ≤ C * ‖p - q‖
  l1 : ∀ p q, ‖fderiv ℝ G p - fderiv ℝ G q‖ ≤ C * ‖p - q‖
  l2 : ∀ p q, ‖fderiv ℝ (fderiv ℝ G) p - fderiv ℝ (fderiv ℝ G) q‖ ≤ C * ‖p - q‖
  cont : Continuous G
  cont1 : Continuous (fderiv ℝ G)
  cont2 : Continuous (fderiv ℝ (fderiv ℝ G))
  taylor : ∀ q v, |G (q + v) - G q - fderiv ℝ G q v - 1 / 2 * fderiv ℝ (fderiv ℝ G) q v v|
    ≤ C * ‖v‖ ^ 3

lemma taylor_aux (G : E3 → ℝ) (hG : ContDiff ℝ 3 G) (K : ℝ) (hK : 0 ≤ K)
    (hl : ∀ p q, ‖fderiv ℝ (fderiv ℝ G) p - fderiv ℝ (fderiv ℝ G) q‖ ≤ K * ‖p - q‖) (q v : E3) :
    |G (q + v) - G q - fderiv ℝ G q v - 1 / 2 * fderiv ℝ (fderiv ℝ G) q v v| ≤ K * ‖v‖ ^ 3 := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have dG : ∀ p, HasFDerivAt G (fderiv ℝ G p) p := fun p =>
    (hG.differentiable (by norm_num) p).hasFDerivAt
  have dG1 : ∀ p, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p := fun p =>
    (h1.differentiable (by norm_num) p).hasFDerivAt
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add q
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => G (q + s • v)) (fderiv ℝ G (q + s • v) v) s :=
    fun s => (dG _).comp_hasDerivAt s (hline s)
  have d2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ G (q + s • v) v)
      (fderiv ℝ (fderiv ℝ G) (q + s • v) v v) s := fun s =>
    (((dG1 _).comp_hasDerivAt s (hline s)).clm_apply (hasDerivAt_const s v)).congr_deriv (by simp)
  have b2 : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ G (q + s • v) v - fderiv ℝ G q v
      - s * fderiv ℝ (fderiv ℝ G) q v v| ≤ K * ‖v‖ ^ 3 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun s : ℝ => fderiv ℝ G (q + s • v) v - s * fderiv ℝ (fderiv ℝ G) q v v)
      (f' := fun s => fderiv ℝ (fderiv ℝ G) (q + s • v) v v - 1 * fderiv ℝ (fderiv ℝ G) q v v)
      (C := K * ‖v‖ ^ 3) (fun s _ => ((d2 s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt)
      (by
        intro s hs
        have e : fderiv ℝ (fderiv ℝ G) (q + s • v) v v - 1 * fderiv ℝ (fderiv ℝ G) q v v
          = (fderiv ℝ (fderiv ℝ G) (q + s • v) - fderiv ℝ (fderiv ℝ G) q) v v := by simp
        rw [e]
        have a1 := ContinuousLinearMap.le_opNorm₂
          (fderiv ℝ (fderiv ℝ G) (q + s • v) - fderiv ℝ (fderiv ℝ G) q) v v
        have a2 := hl (q + s • v) q
        have a3 : ‖q + s • v - q‖ ≤ ‖v‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          nlinarith [norm_nonneg v, hs.2]
        have a4 : ‖fderiv ℝ (fderiv ℝ G) (q + s • v) - fderiv ℝ (fderiv ℝ G) q‖ ≤ K * ‖v‖ :=
          a2.trans (by gcongr)
        calc _ ≤ _ := a1
          _ ≤ K * ‖v‖ * ‖v‖ * ‖v‖ := by gcongr
          _ = _ := by ring) s hs
    simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
    have h3 : K * ‖v‖ ^ 3 * s ≤ K * ‖v‖ ^ 3 := by
      have : 0 ≤ K * ‖v‖ ^ 3 := by positivity
      nlinarith [hs.2]
    refine le_trans (le_of_eq ?_) (this.trans h3)
    congr 1; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => G (q + s • v) - s * fderiv ℝ G q v
        - s ^ 2 / 2 * fderiv ℝ (fderiv ℝ G) q v v)
      (f' := fun s => fderiv ℝ G (q + s • v) v - fderiv ℝ G q v
      - s * fderiv ℝ (fderiv ℝ G) q v v) (C := K * ‖v‖ ^ 3)
      (fun s _ => by
        refine (((d1 s).sub ((hasDerivAt_id s).mul_const _)).sub
          ((((hasDerivAt_id s).pow 2).div_const 2).mul_const _)).hasDerivWithinAt.congr_deriv ?_
        simp)
      (fun s hs => b2 s ⟨hs.1, hs.2.le⟩)
  simp only [zero_smul, add_zero, one_smul, Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma bdd_lip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E3 → V}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ q, ‖f q‖ ≤ C) ∧ ∀ p q, ‖f p - f q‖ ≤ C * ‖p - q‖ := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  refine ⟨|B| + K, by positivity, fun q => (hB q).trans ?_, fun p q => (hK.norm_sub_le p q).trans ?_⟩
  · have := le_abs_self B
    have := K.coe_nonneg
    linarith
  · have := abs_nonneg B
    gcongr
    linarith

lemma exists_reg (G : E3 → ℝ) (hG : ContDiff ℝ 3 G) (hc : HasCompactSupport G) :
    ∃ C, Reg G C := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := h1.fderiv_right (by norm_num)
  have c1 : HasCompactSupport (fderiv ℝ G) := hc.fderiv (𝕜 := ℝ)
  have c2 : HasCompactSupport (fderiv ℝ (fderiv ℝ G)) := c1.fderiv (𝕜 := ℝ)
  obtain ⟨C0, p0, a0, l0⟩ := bdd_lip (hG.of_le (by norm_num)) hc
  obtain ⟨C1, p1, a1, l1⟩ := bdd_lip (h1.of_le (by norm_num)) c1
  obtain ⟨C2, p2, a2, l2⟩ := bdd_lip h2 c2
  have m0 : C0 ≤ C0 + C1 + C2 := by linarith
  have m1 : C1 ≤ C0 + C1 + C2 := by linarith
  have m2 : C2 ≤ C0 + C1 + C2 := by linarith
  have l2' : ∀ p q, ‖fderiv ℝ (fderiv ℝ G) p - fderiv ℝ (fderiv ℝ G) q‖
      ≤ (C0 + C1 + C2) * ‖p - q‖ := fun p q =>
    (l2 p q).trans (mul_le_mul_of_nonneg_right m2 (norm_nonneg _))
  exact ⟨C0 + C1 + C2,
    { nonneg := p0.trans m0
      b0 := fun q => (a0 q).trans m0
      b1 := fun q => (a1 q).trans m1
      b2 := fun q => (a2 q).trans m2
      l0 := fun p q => (l0 p q).trans (mul_le_mul_of_nonneg_right m0 (norm_nonneg _))
      l1 := fun p q => (l1 p q).trans (mul_le_mul_of_nonneg_right m1 (norm_nonneg _))
      l2 := l2'
      cont := hG.continuous
      cont1 := h1.continuous
      cont2 := h2.continuous
      taylor := taylor_aux G hG _ (p0.trans m0) l2' }⟩

lemma lin_exp (L : E3 →L[ℝ] ℝ) (h x y : ℝ) :
    L (h, x, y) = h * L e0 + x * L e1 + y * L e2 := by
  have dec : ((h, x, y) : E3) = h • e0 + x • e1 + y • e2 := by simp
  rw [dec]; simp only [map_add, map_smul, smul_eq_mul]

lemma bil_exp (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (h x y h' x' y' : ℝ) :
    B (h, x, y) (h', x', y') = h * (h' * B e0 e0 + x' * B e0 e1 + y' * B e0 e2)
      + x * (h' * B e1 e0 + x' * B e1 e1 + y' * B e1 e2)
      + y * (h' * B e2 e0 + x' * B e2 e1 + y' * B e2 e2) := by
  have dec : ((h, x, y) : E3) = h • e0 + x • e1 + y • e2 := by simp
  rw [lin_exp (B (h, x, y)), dec]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- frozen generator -/
noncomputable def gen (ρ : ℝ) (G : E3 → ℝ) (q : E3) (b c : ℝ) : ℝ :=
  fderiv ℝ G q e0 + 1 / 2 * (b ^ 2 * fderiv ℝ (fderiv ℝ G) q e1 e1
    + ρ * (b * c) * (fderiv ℝ (fderiv ℝ G) q e1 e2 + fderiv ℝ (fderiv ℝ G) q e2 e1)
    + c ^ 2 * fderiv ℝ (fderiv ℝ G) q e2 e2)


lemma step_alg {C R h b c X Y g0 g1 g2 g00 g01 g10 g02 g20 g11 g12 g21 g22 ρ D n : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hh : 0 ≤ h) (h1 : h ≤ 1) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (h00 : |g00| ≤ C) (h01 : |g01| ≤ C) (h10 : |g10| ≤ C) (h02 : |g02| ≤ C) (h20 : |g20| ≤ C)
    (hn : n ≤ h ^ 3 + R ^ 3 * |X| ^ 3 + R ^ 3 * |Y| ^ 3)
    (hT : |D - (h * g0 + b * X * g1 + c * Y * g2) - 1 / 2 * (h * (h * g00 + b * X * g01 + c * Y * g02)
      + b * X * (h * g10 + b * X * g11 + c * Y * g12)
      + c * Y * (h * g20 + b * X * g21 + c * Y * g22))| ≤ C * n) :
    h * (g0 + 1 / 2 * (b ^ 2 * g11 + ρ * (b * c) * (g12 + g21) + c ^ 2 * g22))
      + (b * g1) * X + (c * g2) * Y + (1 / 2 * b ^ 2 * g11) * (X ^ 2 - h)
      + (1 / 2 * c ^ 2 * g22) * (Y ^ 2 - h) + (1 / 2 * (b * c) * (g12 + g21)) * (X * Y - ρ * h)
      - C * R ^ 3 * (2 * h ^ 2 + h * |X| + h * |Y| + |X| ^ 3 + |Y| ^ 3) ≤ D := by
  have hR3 : R ≤ R ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hR)]
  have e1 : ∀ {b X g : ℝ}, |b| ≤ R → |g| ≤ C → |h * (b * X * g)| ≤ C * R ^ 3 * (h * |X|) := by
    intro b X g hb hg
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh]
    calc h * (|b| * |X| * |g|) ≤ h * (R * |X| * C) := by gcongr
      _ = C * R * (h * |X|) := by ring
      _ ≤ _ := by gcongr
  have a1 := abs_le.1 (e1 (X := X) hb h01)
  have a2 := abs_le.1 (e1 (X := X) hb h10)
  have a3 := abs_le.1 (e1 (X := Y) hc h02)
  have a4 := abs_le.1 (e1 (X := Y) hc h20)
  have a5 : |h ^ 2 * g00| ≤ C * R ^ 3 * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2)]
    calc h ^ 2 * |g00| ≤ h ^ 2 * C := by gcongr
      _ ≤ h ^ 2 * C * R ^ 3 := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have a6 := abs_le.1 a5
  have a7 : C * n ≤ C * R ^ 3 * (h ^ 2 + |X| ^ 3 + |Y| ^ 3) := by
    have : h ^ 3 ≤ R ^ 3 * h ^ 2 := by
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ R ^ 3 * h ^ 2 := by gcongr; linarith
    calc C * n ≤ C * (R ^ 3 * h ^ 2 + R ^ 3 * |X| ^ 3 + R ^ 3 * |Y| ^ 3) := by gcongr; linarith
      _ = _ := by ring
  have a8 := abs_le.1 hT
  have a9 : 0 ≤ C * R ^ 3 * h ^ 2 := by positivity
  linear_combination a8.1 + a7 + 1 / 2 * a1.1 + 1 / 2 * a2.1 + 1 / 2 * a3.1 + 1 / 2 * a4.1
    + 1 / 2 * a6.1 + 1 / 2 * a9

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

structure Noise (P : Measure Ω) (m : MeasurableSpace Ω) (ρ h κ : ℝ) (X Y : Ω → ℝ) : Prop where
  mX : Measurable[mΩ] X
  mY : Measurable[mΩ] Y
  iX : Integrable X P
  iY : Integrable Y P
  iX2 : Integrable (fun ω => X ω ^ 2) P
  iY2 : Integrable (fun ω => Y ω ^ 2) P
  iXY : Integrable (fun ω => X ω * Y ω) P
  iX3 : Integrable (fun ω => |X ω| ^ 3) P
  iY3 : Integrable (fun ω => |Y ω| ^ 3) P
  zX : ∀ U : Ω → ℝ, StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) → ∫ ω, U ω * X ω ∂P = 0
  zY : ∀ U : Ω → ℝ, StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) → ∫ ω, U ω * Y ω ∂P = 0
  zX2 : ∀ U : Ω → ℝ, StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) →
    ∫ ω, U ω * (X ω ^ 2 - h) ∂P = 0
  zY2 : ∀ U : Ω → ℝ, StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) →
    ∫ ω, U ω * (Y ω ^ 2 - h) ∂P = 0
  zXY : ∀ U : Ω → ℝ, StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) →
    ∫ ω, U ω * (X ω * Y ω - ρ * h) ∂P = 0
  rem : ∫ ω, (2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3) ∂P ≤ κ * (h * √h)

set_option maxHeartbeats 1000000 in
lemma one_step {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ρ h κ C R η : ℝ} {X Y : Ω → ℝ} (hN : Noise P m ρ h κ X Y) {G : E3 → ℝ} (hG : Reg G C)
    (hR : 1 ≤ R) (hh : 0 ≤ h) (h1 : h ≤ 1) (hη : 0 ≤ η) {A : Set Ω} (hA : MeasurableSet[m] A)
    {q : Ω → E3} (hq : StronglyMeasurable[m] q) {b c : Ω → ℝ} (hb : StronglyMeasurable[m] b)
    (hc : StronglyMeasurable[m] c) (bb : ∀ ω ∈ A, |b ω| ≤ R) (bc : ∀ ω ∈ A, |c ω| ≤ R)
    (hgen : ∀ ω ∈ A, -η ≤ gen ρ G (q ω) (b ω) (c ω)) :
    Integrable (A.indicator (fun ω => G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω))) P ∧
    -(h * η) - C * R ^ 3 * (κ * (h * √h)) ≤
      ∫ ω, A.indicator (fun ω => G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω)) ω ∂P := by
  classical
  have mf1 : ∀ v : E3, StronglyMeasurable[m] (fun ω => fderiv ℝ G (q ω) v) := fun v =>
    ((hG.cont1.clm_apply continuous_const).comp_stronglyMeasurable hq)
  have mf2 : ∀ v w : E3, StronglyMeasurable[m] (fun ω => fderiv ℝ (fderiv ℝ G) (q ω) v w) :=
    fun v w => (((hG.cont2.clm_apply continuous_const).clm_apply
      continuous_const).comp_stronglyMeasurable hq)
  have hC := hG.nonneg
  have nn : ∀ v ∈ ({e0, e1, e2} : Set E3), ‖v‖ ≤ 1 := by
    intro v hv
    rcases hv with rfl | rfl | rfl <;> simp [Prod.norm_def]
  have bd1 : ∀ p, ∀ v ∈ ({e0, e1, e2} : Set E3), |fderiv ℝ G p v| ≤ C := by
    intro p v hv
    refine ((fderiv ℝ G p).le_opNorm v).trans ?_
    calc _ ≤ C * 1 := mul_le_mul (hG.b1 p) (nn v hv) (norm_nonneg _) hC
      _ = C := mul_one C
  have bd2 : ∀ p, ∀ v ∈ ({e0, e1, e2} : Set E3), ∀ w ∈ ({e0, e1, e2} : Set E3),
      |fderiv ℝ (fderiv ℝ G) p v w| ≤ C := by
    intro p v hv w hw
    refine ((fderiv ℝ (fderiv ℝ G) p).le_opNorm₂ v w).trans ?_
    calc _ ≤ C * 1 * 1 := by
          gcongr
          · exact hG.b2 p
          · exact nn v hv
          · exact nn w hw
      _ = C := by ring
  have m0 : e0 ∈ ({e0, e1, e2} : Set E3) := by simp
  have m1 : e1 ∈ ({e0, e1, e2} : Set E3) := by simp
  have m2 : e2 ∈ ({e0, e1, e2} : Set E3) := by simp
  set U1 := A.indicator (fun ω => b ω * fderiv ℝ G (q ω) e1) with hU1
  set U2 := A.indicator (fun ω => c ω * fderiv ℝ G (q ω) e2) with hU2
  set U11 := A.indicator (fun ω => 1 / 2 * b ω ^ 2 * fderiv ℝ (fderiv ℝ G) (q ω) e1 e1) with hU11
  set U22 := A.indicator (fun ω => 1 / 2 * c ω ^ 2 * fderiv ℝ (fderiv ℝ G) (q ω) e2 e2) with hU22
  set U12 := A.indicator (fun ω => 1 / 2 * (b ω * c ω) * (fderiv ℝ (fderiv ℝ G) (q ω) e1 e2
    + fderiv ℝ (fderiv ℝ G) (q ω) e2 e1)) with hU12
  have sU1 : StronglyMeasurable[m] U1 := (hb.mul (mf1 e1)).indicator hA
  have sU2 : StronglyMeasurable[m] U2 := (hc.mul (mf1 e2)).indicator hA
  have sU11 : StronglyMeasurable[m] U11 :=
    (((hb.pow 2).const_mul (1/2)).mul (mf2 e1 e1)).indicator hA
  have sU22 : StronglyMeasurable[m] U22 :=
    (((hc.pow 2).const_mul (1/2)).mul (mf2 e2 e2)).indicator hA
  have sU12 : StronglyMeasurable[m] U12 :=
    (((hb.mul hc).const_mul (1/2)).mul ((mf2 e1 e2).add (mf2 e2 e1))).indicator hA
  have indb : ∀ (f : Ω → ℝ) (K : ℝ), 0 ≤ K → (∀ ω ∈ A, |f ω| ≤ K) →
      ∃ c, ∀ ω, |A.indicator f ω| ≤ c := by
    intro f K hK hf
    refine ⟨K, fun ω => ?_⟩
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; exact hf ω hω
    · rw [indicator_of_notMem hω]; simpa using hK
  have hR0 : 0 ≤ R := by linarith
  have bU1 := indb (fun ω => b ω * fderiv ℝ G (q ω) e1) (R * C) (by positivity) (fun ω hω => by
    rw [abs_mul]; exact mul_le_mul (bb ω hω) (bd1 _ _ m1) (abs_nonneg _) hR0)
  have bU2 := indb (fun ω => c ω * fderiv ℝ G (q ω) e2) (R * C) (by positivity) (fun ω hω => by
    rw [abs_mul]; exact mul_le_mul (bc ω hω) (bd1 _ _ m2) (abs_nonneg _) hR0)
  have bU11 := indb (fun ω => 1 / 2 * b ω ^ 2 * fderiv ℝ (fderiv ℝ G) (q ω) e1 e1)
    (1 / 2 * R ^ 2 * C) (by positivity) (fun ω hω => by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have := bb ω hω
      have := bd2 (q ω) _ m1 _ m1
      gcongr)
  have bU22 := indb (fun ω => 1 / 2 * c ω ^ 2 * fderiv ℝ (fderiv ℝ G) (q ω) e2 e2)
    (1 / 2 * R ^ 2 * C) (by positivity) (fun ω hω => by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have := bc ω hω
      have := bd2 (q ω) _ m2 _ m2
      gcongr)
  have bU12 := indb (fun ω => 1 / 2 * (b ω * c ω) * (fderiv ℝ (fderiv ℝ G) (q ω) e1 e2
    + fderiv ℝ (fderiv ℝ G) (q ω) e2 e1)) (1 / 2 * (R * R) * (C + C)) (by positivity)
    (fun ω hω => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have := bb ω hω
      have := bc ω hω
      have := (abs_add_le (fderiv ℝ (fderiv ℝ G) (q ω) e1 e2)
        (fderiv ℝ (fderiv ℝ G) (q ω) e2 e1)).trans
        (add_le_add (bd2 (q ω) _ m1 _ m2) (bd2 (q ω) _ m2 _ m1))
      gcongr)
  have ii : ∀ (U V : Ω → ℝ), StronglyMeasurable[m] U → (∃ c, ∀ ω, |U ω| ≤ c) → Integrable V P →
      Integrable (fun ω => U ω * V ω) P := by
    intro U V hU ⟨c, hc⟩ hV
    exact hV.bdd_mul (hU.mono hm).aestronglyMeasurable (Eventually.of_forall hc)
  have i1 := ii U1 X sU1 bU1 hN.iX
  have i2 := ii U2 Y sU2 bU2 hN.iY
  have i11 : Integrable (fun ω => U11 ω * (X ω ^ 2 - h)) P :=
    ii U11 _ sU11 bU11 (hN.iX2.sub (integrable_const h))
  have i22 : Integrable (fun ω => U22 ω * (Y ω ^ 2 - h)) P :=
    ii U22 _ sU22 bU22 (hN.iY2.sub (integrable_const h))
  have i12 : Integrable (fun ω => U12 ω * (X ω * Y ω - ρ * h)) P :=
    ii U12 _ sU12 bU12 (hN.iXY.sub (integrable_const (ρ * h)))
  have ir : Integrable (fun ω => 2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3) P :=
    ((((integrable_const _).add (hN.iX.abs.const_mul h)).add (hN.iY.abs.const_mul h)).add
      hN.iX3).add hN.iY3
  have key : ∀ ω, -(h * η) + U1 ω * X ω + U2 ω * Y ω + U11 ω * (X ω ^ 2 - h)
      + U22 ω * (Y ω ^ 2 - h) + U12 ω * (X ω * Y ω - ρ * h)
      - C * R ^ 3 * (2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3) ≤
      A.indicator (fun ω => G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [hU1, hU2, hU11, hU22, hU12, indicator_of_mem hω]
      have T := hG.taylor (q ω) (h, b ω * X ω, c ω * Y ω)
      have hn : ‖((h, b ω * X ω, c ω * Y ω) : E3)‖ ^ 3
          ≤ h ^ 3 + R ^ 3 * |X ω| ^ 3 + R ^ 3 * |Y ω| ^ 3 := by
        have t1 : |b ω * X ω| ^ 3 ≤ R ^ 3 * |X ω| ^ 3 := by
          rw [abs_mul, mul_pow]; have := bb ω hω; gcongr
        have t2 : |c ω * Y ω| ^ 3 ≤ R ^ 3 * |Y ω| ^ 3 := by
          rw [abs_mul, mul_pow]; have := bc ω hω; gcongr
        have p1 : 0 ≤ h ^ 3 := by positivity
        have p2 : 0 ≤ |b ω * X ω| ^ 3 := by positivity
        have p3 : 0 ≤ |c ω * Y ω| ^ 3 := by positivity
        simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hh]
        rcases max_choice h (max |b ω * X ω| |c ω * Y ω|) with e | e <;> rw [e]
        · linarith
        · rcases max_choice |b ω * X ω| |c ω * Y ω| with e | e <;> rw [e] <;> linarith
      have hg := hgen ω hω
      have R1 := step_alg (ρ := ρ) (D := G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω))
        (g0 := fderiv ℝ G (q ω) e0) (g1 := fderiv ℝ G (q ω) e1) (g2 := fderiv ℝ G (q ω) e2)
        (g11 := fderiv ℝ (fderiv ℝ G) (q ω) e1 e1) (g12 := fderiv ℝ (fderiv ℝ G) (q ω) e1 e2)
        (g21 := fderiv ℝ (fderiv ℝ G) (q ω) e2 e1) (g22 := fderiv ℝ (fderiv ℝ G) (q ω) e2 e2)
        hC hR hh h1 (bb ω hω) (bc ω hω) (bd2 (q ω) _ m0 _ m0) (bd2 (q ω) _ m0 _ m1)
        (bd2 (q ω) _ m1 _ m0) (bd2 (q ω) _ m0 _ m2) (bd2 (q ω) _ m2 _ m0) hn (by
          rw [lin_exp (fderiv ℝ G (q ω)), bil_exp (fderiv ℝ (fderiv ℝ G) (q ω))] at T
          refine le_trans (le_of_eq ?_) T
          congr 1)
      have R2 : h * (-η) ≤ h * gen ρ G (q ω) (b ω) (c ω) := by gcongr
      unfold gen at R2
      linarith
    · simp only [hU1, hU2, hU11, hU22, hU12, indicator_of_notMem hω]
      have : 0 ≤ C * R ^ 3 * (2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3) := by
        positivity
      have := mul_nonneg hh hη
      linarith
  have ig : Integrable
      (A.indicator (fun ω => G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω))) P := by
    have mG : StronglyMeasurable[mΩ] (fun ω => G (q ω + (h, b ω * X ω, c ω * Y ω)) - G (q ω)) := by
      have hq' := hq.mono hm
      have hv : Measurable[mΩ] (fun ω => ((h, b ω * X ω, c ω * Y ω) : E3)) :=
        measurable_const.prodMk (((hb.mono hm).measurable.mul hN.mX).prodMk
          ((hc.mono hm).measurable.mul hN.mY))
      exact ((hG.cont.measurable.comp (hq'.measurable.add hv)).sub
        (hG.cont.measurable.comp hq'.measurable)).stronglyMeasurable
    refine Integrable.of_bound (C := 2 * C) (mG.indicator (hm _ hA)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have := hG.b0 (q ω + (h, b ω * X ω, c ω * Y ω))
      have := hG.b0 (q ω)
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    · rw [indicator_of_notMem hω]; simpa using hC
  refine ⟨ig, ?_⟩
  have hint := integral_mono (((((((integrable_const (-(h * η))).add i1).add i2).add i11).add
    i22).add i12).sub (ir.const_mul (C * R ^ 3))) ig key
  refine le_trans ?_ hint
  have E : ∫ ω, (-(h * η) + U1 ω * X ω + U2 ω * Y ω + U11 ω * (X ω ^ 2 - h)
      + U22 ω * (Y ω ^ 2 - h) + U12 ω * (X ω * Y ω - ρ * h)
      - C * R ^ 3 * (2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3)) ∂P
      = -(h * η) - C * R ^ 3 *
        ∫ ω, (2 * h ^ 2 + h * |X ω| + h * |Y ω| + |X ω| ^ 3 + |Y ω| ^ 3) ∂P := by
    rw [integral_sub, integral_add, integral_add, integral_add, integral_add, integral_add,
      hN.zX U1 sU1 bU1, hN.zY U2 sU2 bU2, hN.zX2 U11 sU11 bU11, hN.zY2 U22 sU22 bU22,
      hN.zXY U12 sU12 bU12, integral_const_mul]
    · simp
    · exact integrable_const _
    · exact i1
    · exact (integrable_const _).add i1
    · exact i2
    · exact ((integrable_const _).add i1).add i2
    · exact i11
    · exact (((integrable_const _).add i1).add i2).add i11
    · exact i22
    · exact ((((integrable_const _).add i1).add i2).add i11).add i22
    · exact i12
    · exact ((((((integrable_const _).add i1).add i2).add i11).add i22).add i12)
    · exact ir.const_mul _
  refine le_trans ?_ (le_of_eq E.symm)
  have := mul_le_mul_of_nonneg_left hN.rem (by have := hG.nonneg; positivity : 0 ≤ C * R ^ 3)
  linarith


noncomputable def mom (j : ℕ) : ℝ := ∫ x, |x| ^ j ∂(gaussianReal 0 1)

lemma gauss_mom {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (j : ℕ) :
    Integrable (fun ω => |X ω| ^ j) P ∧ ∫ ω, |X ω| ^ j ∂P = √(v : ℝ) ^ j * mom j := by
  have hint : ∀ w : ℝ≥0, Integrable (fun x : ℝ => |x| ^ j) (gaussianReal 0 w) := by
    intro w
    have := (memLp_id_gaussianReal (μ := 0) (v := w) (j : ℝ≥0)).integrable_norm_pow'
    simpa using this
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  have hm : Measurable (fun x : ℝ => |x| ^ j) := by fun_prop
  constructor
  · have h1 := hint v
    rw [← hX.map_eq] at h1
    exact h1.comp_aemeasurable hX.aemeasurable
  · have e1 : ∫ ω, |X ω| ^ j ∂P = ∫ x, |x| ^ j ∂(gaussianReal 0 v) := by
      rw [← hX.map_eq, integral_map hX.aemeasurable hm.aestronglyMeasurable]
    rw [e1, hmap, integral_map (by fun_prop) hm.aestronglyMeasurable, mom, ← integral_const_mul]
    congr 1; ext x
    rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma incr_law {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFBrownian P 𝓕 B)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h := hB.brownian.toIsPreBrownianReal.hasLaw_sub t s
  have e : nndist (t : ℝ) (s : ℝ) = t - s := by
    ext
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast hst)
  have h' : HasLaw (B t - B s) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P := h
  rw [e] at h'
  exact h'

lemma incr_indep {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFBrownian P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) {U : Ω → ℝ} (hU : StronglyMeasurable[𝓕 s] U)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, U ω * g (B t ω - B s ω) ∂P = (∫ ω, U ω ∂P) * ∫ ω, g (B t ω - B s ω) ∂P := by
  have mB : ∀ u, Measurable[mΩ] (B u) := fun u => ((hB.adapted u).mono (𝓕.le u)).measurable
  have h1 : IndepFun U (fun ω => B t ω - B s ω) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hB.indep s t hst).symm hU.measurable.comap_le
  have h2 : IndepFun U (fun ω => g (B t ω - B s ω)) P := h1.comp measurable_id hg
  exact h2.integral_fun_mul_eq_mul_integral (hU.mono (𝓕.le s)).aestronglyMeasurable
    (hg.comp ((mB t).sub (mB s))).aestronglyMeasurable

lemma noise {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W Z : ℝ≥0 → Ω → ℝ} {ρ : ℝ} (hW : IsFBrownian P 𝓕 W) (hZ : IsFBrownian P 𝓕 Z)
    (hWZ : Martingale (fun (t : ℝ≥0) ω => W t ω * Z t ω - ρ * t) 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) (h1 : ((t - s : ℝ≥0) : ℝ) ≤ 1) :
    Noise P (𝓕 s) ρ ((t - s : ℝ≥0) : ℝ) (2 + 2 * mom 1 + 2 * mom 3)
      (fun ω => W t ω - W s ω) (fun ω => Z t ω - Z s ω) := by
  have basic : ∀ B : ℝ≥0 → Ω → ℝ, IsFBrownian P 𝓕 B →
      Measurable[mΩ] (fun ω => B t ω - B s ω) ∧ MemLp (fun ω => B t ω - B s ω) 2 P ∧
      (∀ u, MemLp (B u) 2 P) ∧ (∫ ω, (B t ω - B s ω) ∂P = 0) ∧
      (∫ ω, (B t ω - B s ω) ^ 2 ∂P = ((t - s : ℝ≥0) : ℝ)) := by
    intro B hB
    have mB : ∀ u, Measurable[mΩ] (B u) := fun u => ((hB.adapted u).mono (𝓕.le u)).measurable
    have L := incr_law hB hst
    refine ⟨(mB t).sub (mB s), L.hasGaussianLaw.memLp_two,
      fun u => (hB.brownian.toIsPreBrownianReal.hasLaw_eval u).hasGaussianLaw.memLp_two, ?_, ?_⟩
    · rw [L.integral_eq, integral_id_gaussianReal]
    · have hv := L.variance_eq
      rw [variance_id_gaussianReal, variance_of_integral_eq_zero L.aemeasurable] at hv
      · exact hv
      · rw [L.integral_eq, integral_id_gaussianReal]
  obtain ⟨mX, LX, LW, zX, vX⟩ := basic W hW
  obtain ⟨mY, LY, LZ, zY, vY⟩ := basic Z hZ
  have GX1 := gauss_mom (incr_law hW hst) 1
  have GY1 := gauss_mom (incr_law hZ hst) 1
  have GX3 := gauss_mom (incr_law hW hst) 3
  have GY3 := gauss_mom (incr_law hZ hst) 3
  simp only [pow_one] at GX1 GY1
  have iX := LX.integrable (by norm_num)
  have iY := LY.integrable (by norm_num)
  have sq : ∀ B : ℝ≥0 → Ω → ℝ, IsFBrownian P 𝓕 B → Integrable (fun ω => (B t ω - B s ω) ^ 2) P →
      (∫ ω, (B t ω - B s ω) ^ 2 ∂P = ((t - s : ℝ≥0) : ℝ)) → ∀ U : Ω → ℝ, StronglyMeasurable[𝓕 s] U →
      ∫ ω, U ω * ((B t ω - B s ω) ^ 2 - ((t - s : ℝ≥0) : ℝ)) ∂P = 0 := by
    intro B hB hi hv U hU
    rw [incr_indep hB hst hU (g := fun x => x ^ 2 - ((t - s : ℝ≥0) : ℝ)) (by fun_prop)]
    rw [integral_sub hi (integrable_const _), hv]
    simp
  refine
    { mX := mX, mY := mY, iX := iX, iY := iY, iX2 := LX.integrable_sq, iY2 := LY.integrable_sq
      iXY := LX.integrable_mul LY, iX3 := GX3.1, iY3 := GY3.1
      zX := fun U hU _ => ?_, zY := fun U hU _ => ?_
      zX2 := fun U hU _ => sq W hW LX.integrable_sq vX U hU
      zY2 := fun U hU _ => sq Z hZ LY.integrable_sq vY U hU
      zXY := fun U hU hb => ?_, rem := ?_ }
  · rw [incr_indep hW hst hU (g := fun x => x) measurable_id, zX, mul_zero]
  · rw [incr_indep hZ hst hU (g := fun x => x) measurable_id, zY, mul_zero]
  · obtain ⟨c, hc⟩ := hb
    have hUm : StronglyMeasurable[mΩ] U := hU.mono (𝓕.le s)
    have bdd : ∀ V : Ω → ℝ, Integrable V P → Integrable (fun ω => U ω * V ω) P := fun V hV =>
      hV.bdd_mul hUm.aestronglyMeasurable (Eventually.of_forall hc)
    have it := hWZ.integrable t
    have is := hWZ.integrable s
    have mart : ∫ ω, U ω * (W t ω * Z t ω - ρ * t) ∂P = ∫ ω, U ω * (W s ω * Z s ω - ρ * s) ∂P := by
      have e1 := condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) hU it c (Eventually.of_forall hc)
      have e2 := hWZ.condExp_ae_eq hst
      have e3 := integral_condExp (μ := P) (f := U * fun ω => W t ω * Z t ω - ρ * t) (𝓕.le s)
      calc _ = ∫ ω, (U * fun ω => W t ω * Z t ω - ρ * t) ω ∂P := rfl
        _ = _ := by
          rw [← e3]
          refine integral_congr_ae ?_
          filter_upwards [e1, e2] with ω h1 h2
          rw [h1, Pi.mul_apply, h2]
    have c1 : ∫ ω, (U ω * W s ω) * (Z t ω - Z s ω) ∂P = 0 := by
      rw [incr_indep hZ hst (U := fun ω => U ω * W s ω) (hU.mul (hW.adapted s)) (g := fun x => x)
        measurable_id, zY, mul_zero]
    have c2 : ∫ ω, (U ω * Z s ω) * (W t ω - W s ω) ∂P = 0 := by
      rw [incr_indep hW hst (U := fun ω => U ω * Z s ω) (hU.mul (hZ.adapted s)) (g := fun x => x)
        measurable_id, zX, mul_zero]
    have j1 : Integrable (fun ω => (U ω * W s ω) * (Z t ω - Z s ω)) P := by
      have := bdd _ ((LW s).integrable_mul LY)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have j2 : Integrable (fun ω => (U ω * Z s ω) * (W t ω - W s ω)) P := by
      have := bdd _ ((LZ s).integrable_mul LX)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have split : ∀ ω, U ω * ((W t ω - W s ω) * (Z t ω - Z s ω) - ρ * ((t - s : ℝ≥0) : ℝ))
        = U ω * (W t ω * Z t ω - ρ * t) - U ω * (W s ω * Z s ω - ρ * s)
          - (U ω * W s ω) * (Z t ω - Z s ω) - (U ω * Z s ω) * (W t ω - W s ω) := by
      intro ω; rw [NNReal.coe_sub hst]; ring
    simp_rw [split]
    have k1 := bdd _ it
    have k2 := bdd _ is
    have r1 := integral_sub ((k1.sub k2).sub j1) j2
    have r2 := integral_sub (k1.sub k2) j1
    have r3 := integral_sub k1 k2
    simp only [Pi.sub_apply] at r1 r2 r3
    rw [r1, r2, r3, mart, c1, c2]
    simp
  · set h : ℝ := ((t - s : ℝ≥0) : ℝ) with hh
    have h0 : 0 ≤ h := NNReal.coe_nonneg _
    have hs : √h * √h = h := Real.mul_self_sqrt h0
    have hs1 : h ≤ √h := by
      have : √h ≤ 1 := Real.sqrt_le_one.2 h1
      nlinarith [Real.sqrt_nonneg h]
    rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul h,
      integral_const_mul h, GX1.2, GY1.2, GX3.2, GY3.2]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have e3 : √h ^ 3 = h * √h := by rw [pow_succ, pow_two, hs]
      rw [e3]
      nlinarith [mul_le_mul_of_nonneg_left hs1 h0]
    · exact integrable_const _
    · exact GX1.1.const_mul h
    · exact (integrable_const _).add (GX1.1.const_mul h)
    · exact GY1.1.const_mul h
    · exact ((integrable_const _).add (GX1.1.const_mul h)).add (GY1.1.const_mul h)
    · exact GX3.1
    · exact (((integrable_const _).add (GX1.1.const_mul h)).add (GY1.1.const_mul h)).add GX3.1
    · exact GY3.1

open Classical in
lemma tele (x : ℕ → ℝ) (g : ℕ → Prop) (n : ℕ) : ∃ τ ≤ n, (∀ j < τ, g j) ∧ (τ = n ∨ ¬ g τ) ∧
    x 0 + ∑ j ∈ Finset.range n, (if ∀ k ≤ j, g k then x (j + 1) - x j else 0) = x τ := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, Or.inl rfl, by simp⟩
  | succ n ih =>
    obtain ⟨τ, hτ, h1, h2, h3⟩ := ih
    by_cases hg : g τ
    · have hn : τ = n := h2.resolve_right (not_not.2 hg)
      subst hn
      refine ⟨τ + 1, le_rfl, ?_, Or.inl rfl, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h1 j h
        · exact h ▸ hg
      · rw [Finset.sum_range_succ, ← add_assoc, h3, if_pos]
        · ring
        · intro k hk
          rcases Nat.lt_or_eq_of_le hk with h | h
          · exact h1 k h
          · exact h ▸ hg
    · refine ⟨τ, by omega, h1, Or.inr hg, ?_⟩
      rw [Finset.sum_range_succ, ← add_assoc, h3, if_neg, add_zero]
      exact fun h => hg (h τ hτ)

lemma gen_lip {G : E3 → ℝ} {C R ρ : ℝ} (hG : Reg G C) {b c : ℝ} (hb : |b| ≤ R)
    (hc : |c| ≤ R) (p q : E3) :
    gen ρ G q b c - C * (1 + (1 + |ρ|) * R ^ 2) * ‖p - q‖ ≤ gen ρ G p b c := by
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hC := hG.nonneg
  have nn : ∀ v ∈ ({e0, e1, e2} : Set E3), ‖v‖ ≤ 1 := by
    intro v hv
    rcases hv with rfl | rfl | rfl <;> simp [Prod.norm_def]
  set d := C * ‖p - q‖ with hd
  have hd0 : 0 ≤ d := by positivity
  have l1 : |fderiv ℝ G q e0 - fderiv ℝ G p e0| ≤ d := by
    have := (fderiv ℝ G q - fderiv ℝ G p).le_opNorm e0
    have h2 := hG.l1 q p
    rw [norm_sub_rev q p] at h2
    refine (show _ = ‖(fderiv ℝ G q - fderiv ℝ G p) e0‖ from rfl).trans_le (this.trans ?_)
    calc _ ≤ d * 1 := mul_le_mul h2 (nn _ (by simp)) (norm_nonneg _) hd0
      _ = d := mul_one d
  have l2 : ∀ v ∈ ({e0, e1, e2} : Set E3), ∀ w ∈ ({e0, e1, e2} : Set E3),
      |fderiv ℝ (fderiv ℝ G) q v w - fderiv ℝ (fderiv ℝ G) p v w| ≤ d := by
    intro v hv w hw
    have := (fderiv ℝ (fderiv ℝ G) q - fderiv ℝ (fderiv ℝ G) p).le_opNorm₂ v w
    have h2 := hG.l2 q p
    rw [norm_sub_rev q p] at h2
    refine (show _ = ‖(fderiv ℝ (fderiv ℝ G) q - fderiv ℝ (fderiv ℝ G) p) v w‖ from
      rfl).trans_le (this.trans ?_)
    calc _ ≤ d * 1 * 1 := by
          gcongr
          · exact nn v hv
          · exact nn w hw
      _ = d := by ring
  have k11 := l2 e1 (by simp) e1 (by simp)
  have k12 := l2 e1 (by simp) e2 (by simp)
  have k21 := l2 e2 (by simp) e1 (by simp)
  have k22 := l2 e2 (by simp) e2 (by simp)
  have bb : b ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have cc : c ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  have bc : |ρ * (b * c)| ≤ |ρ| * R ^ 2 := by
    rw [abs_mul, abs_mul, pow_two]; gcongr
  have u1 : b ^ 2 * (fderiv ℝ (fderiv ℝ G) q e1 e1 - fderiv ℝ (fderiv ℝ G) p e1 e1) ≤ R ^ 2 * d :=
    (mul_le_mul_of_nonneg_left (abs_le.1 k11).2 (sq_nonneg b)).trans (by gcongr)
  have u2 : c ^ 2 * (fderiv ℝ (fderiv ℝ G) q e2 e2 - fderiv ℝ (fderiv ℝ G) p e2 e2) ≤ R ^ 2 * d :=
    (mul_le_mul_of_nonneg_left (abs_le.1 k22).2 (sq_nonneg c)).trans (by gcongr)
  have u3 : ρ * (b * c) * (fderiv ℝ (fderiv ℝ G) q e1 e2 - fderiv ℝ (fderiv ℝ G) p e1 e2)
      ≤ |ρ| * R ^ 2 * d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; gcongr
  have u4 : ρ * (b * c) * (fderiv ℝ (fderiv ℝ G) q e2 e1 - fderiv ℝ (fderiv ℝ G) p e2 e1)
      ≤ |ρ| * R ^ 2 * d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; gcongr
  have u0 := (abs_le.1 l1).2
  have e : C * (1 + (1 + |ρ|) * R ^ 2) * ‖p - q‖ = d + R ^ 2 * d + |ρ| * R ^ 2 * d := by
    rw [hd]; ring
  rw [e]
  unfold gen
  linarith

noncomputable def tt (T : ℝ≥0) (n j : ℕ) : ℝ≥0 := j * T / n

lemma tt_mono (T : ℝ≥0) (n : ℕ) {i j : ℕ} (h : i ≤ j) : tt T n i ≤ tt T n j := by
  unfold tt; gcongr

lemma riemann_grid (H B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n j : ℕ) (hj : j ≤ n) (ω : Ω) :
    riemannSum H B T n (tt T n j) ω =
      ∑ i ∈ Finset.range j, H (tt T n i) ω * (B (tt T n (i + 1)) ω - B (tt T n i) ω) := by
  unfold riemannSum
  have : ∀ i ∈ Finset.range n, H (i * T / n) ω *
    (B (min ((i + 1) * T / n) (tt T n j)) ω - B (min (i * T / n) (tt T n j)) ω)
      = if i < j then H (tt T n i) ω * (B (tt T n (i + 1)) ω - B (tt T n i) ω) else 0 := by
    intro i _
    have e1 : ((i : ℝ≥0) + 1) * T / n = tt T n (i + 1) := by unfold tt; push_cast; rfl
    have e0 : (i : ℝ≥0) * T / n = tt T n i := rfl
    rw [e1, e0]
    split_ifs with h
    · rw [min_eq_left (tt_mono T n h), min_eq_left (tt_mono T n h.le)]
    · rw [min_eq_right (tt_mono T n (by omega)), min_eq_right (tt_mono T n (by omega))]
      simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  congr 1
  ext i; simp; omega

set_option maxHeartbeats 1000000 in
lemma gen_step {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {β ρ ν f₀ a₀ : ℝ} {W Z F a : ℝ≥0 → Ω → ℝ} (hβ : 0 < β)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a) {T : ℝ≥0}
    {G : E3 → ℝ} {C : ℝ} (hG : Reg G C) {D : Set (ℝ × ℝ)} (hD : IsCompact D) {R : ℝ} (hR : 1 ≤ R)
    (hR1 : ∀ p ∈ D, |p.2 * p.1 ^ β| ≤ R) (hR2 : ∀ p ∈ D, |ν * p.2| ≤ R)
    (hgen : ∀ t : ℝ≥0, t ≤ T → ∀ p ∈ D, 0 ≤ gen ρ G (t, p.1, p.2) (p.2 * p.1 ^ β) (ν * p.2))
    (hoff : ∀ t : ℝ≥0, t ≤ T → ∀ p, p ∉ D → G (t, p.1, p.2) ≤ 0) {K M m : ℝ}
    (hT : ∀ p ∈ D, G (T, p.1, p.2) ≤ M * (if K ≤ p.1 then 1 else 0))
    (hm : ∀ S : Set Ω, MeasurableSet S → S ⊆ {ω | K ≤ F T ω} →
      {ω | (∀ t ≤ T, (F t ω, a t ω) ∈ D) ∧ K ≤ F T ω} ⊆ S → M * P.real S ≤ M * m)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) (hn1 : (T : ℝ) / n ≤ 1) :
    G (0, f₀, a₀) - T * (C * (1 + (1 + |ρ|) * R ^ 2) * δ)
        - T * (C * R ^ 3 * ((2 + 2 * mom 1 + 2 * mom 3) * √((T : ℝ) / n))) ≤
      M * m + C * δ + (C + |M|) *
      (P.real {ω | ∃ t ≤ T, δ ≤ |riemannSum (fun t ω => a t ω * F t ω ^ β) W T n t ω - (F t ω - f₀)|}
      + P.real {ω | ∃ t ≤ T, δ ≤ |riemannSum (fun t ω => ν * a t ω) Z T n t ω - (a t ω - a₀)|}) := by
  classical
  have hC := hG.nonneg
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hnn : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  set M1 : ℕ → Ω → ℝ := fun j ω => f₀ + ∑ i ∈ Finset.range j,
    a (tt T n i) ω * F (tt T n i) ω ^ β * (W (tt T n (i + 1)) ω - W (tt T n i) ω) with hM1
  set M2 : ℕ → Ω → ℝ := fun j ω => a₀ + ∑ i ∈ Finset.range j,
    ν * a (tt T n i) ω * (Z (tt T n (i + 1)) ω - Z (tt T n i) ω) with hM2
  set q : ℕ → Ω → E3 := fun j ω => ((tt T n j : ℝ), M1 j ω, M2 j ω) with hq
  set cl : ℕ → Ω → Prop := fun j ω => |M1 j ω - F (tt T n j) ω| ≤ δ ∧ |M2 j ω - a (tt T n j) ω| ≤ δ
    with hcl
  set g : ℕ → Ω → Prop := fun j ω => (F (tt T n j) ω, a (tt T n j) ω) ∈ D ∧ cl j ω with hg
  set A : ℕ → Set Ω := fun j => {ω | ∀ k ≤ j, g k ω} with hA
  have ttT : tt T n n = T := by unfold tt; field_simp
  have ttle : ∀ j ≤ n, tt T n j ≤ T := fun j hj => (tt_mono T n hj).trans ttT.le
  -- measurability
  have aF : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (F (tt T n i)) := fun h =>
    (hsol.adapted_F _).mono (𝓕.mono (tt_mono T n h))
  have aa : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (a (tt T n i)) := fun h =>
    (hsol.adapted_a _).mono (𝓕.mono (tt_mono T n h))
  have aW : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (W (tt T n i)) := fun h =>
    (hsol.brownian_W.adapted _).mono (𝓕.mono (tt_mono T n h))
  have aZ : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (Z (tt T n i)) := fun h =>
    (hsol.brownian_Z.adapted _).mono (𝓕.mono (tt_mono T n h))
  have sb : ∀ {i j : ℕ}, i ≤ j →
      StronglyMeasurable[𝓕 (tt T n j)] (fun ω => a (tt T n i) ω * F (tt T n i) ω ^ β) := fun h =>
    (aa h).mul ((Real.continuous_rpow_const hβ.le).comp_stronglyMeasurable (aF h))
  have sc : ∀ {i j : ℕ}, i ≤ j →
      StronglyMeasurable[𝓕 (tt T n j)] (fun ω => ν * a (tt T n i) ω) := fun h => (aa h).const_mul ν
  have s1 : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (M1 i) := by
    intro i j h
    refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_)
    have := Finset.mem_range.1 hk
    exact (sb (by omega)).mul ((aW (by omega)).sub (aW (by omega)))
  have s2 : ∀ {i j : ℕ}, i ≤ j → StronglyMeasurable[𝓕 (tt T n j)] (M2 i) := by
    intro i j h
    refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_)
    have := Finset.mem_range.1 hk
    exact (sc (by omega)).mul ((aZ (by omega)).sub (aZ (by omega)))
  have mcl : ∀ {i j : ℕ}, i ≤ j → MeasurableSet[𝓕 (tt T n j)] {ω | cl i ω} := by
    intro i j h
    have h1 : Measurable[𝓕 (tt T n j)] (fun ω => |M1 i ω - F (tt T n i) ω|) :=
      (continuous_abs.comp_stronglyMeasurable ((s1 h).sub (aF h))).measurable
    have h2 : Measurable[𝓕 (tt T n j)] (fun ω => |M2 i ω - a (tt T n i) ω|) :=
      (continuous_abs.comp_stronglyMeasurable ((s2 h).sub (aa h))).measurable
    exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
  have mDD : ∀ {i j : ℕ}, i ≤ j →
      MeasurableSet[𝓕 (tt T n j)] {ω | (F (tt T n i) ω, a (tt T n i) ω) ∈ D} := by
    intro i j h
    exact ((aF h).measurable.prodMk (aa h).measurable) hD.measurableSet
  have mA : ∀ j, MeasurableSet[𝓕 (tt T n j)] (A j) := by
    intro j
    have : A j = ⋂ k ∈ Finset.range (j + 1), {ω | g k ω} := by
      ext ω; simp [hA, Nat.lt_succ_iff]
    rw [this]
    refine Finset.measurableSet_biInter _ fun k hk => ?_
    have := Finset.mem_range.1 hk
    exact (mDD (by omega)).inter (mcl (by omega))
  -- one step
  have hstep : ∀ j, ((tt T n (j + 1) - tt T n j : ℝ≥0) : ℝ) = (T : ℝ) / n := by
    intro j
    rw [NNReal.coe_sub (tt_mono T n (Nat.le_succ j))]
    unfold tt; push_cast; ring
  have qstep : ∀ j ω, q (j + 1) ω = q j ω + ((T : ℝ) / n,
      a (tt T n j) ω * F (tt T n j) ω ^ β * (W (tt T n (j + 1)) ω - W (tt T n j) ω),
      ν * a (tt T n j) ω * (Z (tt T n (j + 1)) ω - Z (tt T n j) ω)) := by
    intro j ω
    simp only [hq, hM1, hM2, Finset.sum_range_succ, Prod.mk_add_mk, add_assoc]
    congr 1
    unfold tt; push_cast; ring
  have hh0 : 0 ≤ (T : ℝ) / n := by positivity
  set η := C * (1 + (1 + |ρ|) * R ^ 2) * δ with hη
  have hη0 : 0 ≤ η := by positivity
  have st : ∀ j ∈ Finset.range n,
      Integrable ((A j).indicator (fun ω => G (q (j + 1) ω) - G (q j ω))) P ∧
      -((T : ℝ) / n * η) - C * R ^ 3 * ((2 + 2 * mom 1 + 2 * mom 3) * ((T : ℝ) / n * √((T : ℝ) / n)))
        ≤ ∫ ω, (A j).indicator (fun ω => G (q (j + 1) ω) - G (q j ω)) ω ∂P := by
    intro j hj
    have hjn := Finset.mem_range.1 hj
    have N := noise hsol.brownian_W hsol.brownian_Z hsol.covariation (tt_mono T n (Nat.le_succ j))
      (by rw [hstep]; exact hn1)
    rw [hstep] at N
    have := one_step (𝓕.le (tt T n j)) N hG hR hh0 hn1 hη0 (mA j) (q := q j)
      (stronglyMeasurable_const.prodMk ((s1 le_rfl).prodMk (s2 le_rfl)))
      (sb (le_refl j)) (sc (le_refl j))
      (fun ω hω => hR1 _ (hω j le_rfl).1) (fun ω hω => hR2 _ (hω j le_rfl).1) (fun ω hω => by
        obtain ⟨h1, h2, h3⟩ := hω j le_rfl
        have L := gen_lip (ρ := ρ) hG (hR1 _ h1) (hR2 _ h1) (q j ω)
          ((tt T n j : ℝ), F (tt T n j) ω, a (tt T n j) ω)
        have L2 := hgen (tt T n j) (ttle j hjn.le) _ h1
        have L3 : ‖q j ω - ((tt T n j : ℝ), F (tt T n j) ω, a (tt T n j) ω)‖ ≤ δ := by
          simp only [hq, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs]
          exact max_le hδ.le (max_le h2 h3)
        have L4 := mul_le_mul_of_nonneg_left L3
          (by positivity : 0 ≤ C * (1 + (1 + |ρ|) * R ^ 2))
        dsimp only at L L2 ⊢
        linarith)
    simp only [← qstep] at this
    exact this
  set S : Ω → ℝ := fun ω => G (q 0 ω) + ∑ j ∈ Finset.range n,
    (A j).indicator (fun ω => G (q (j + 1) ω) - G (q j ω)) ω with hS
  have q0 : ∀ ω, q 0 ω = (0, f₀, a₀) := by
    intro ω; simp [hq, hM1, hM2, tt]
  have lower : G (0, f₀, a₀) - T * η
        - T * (C * R ^ 3 * ((2 + 2 * mom 1 + 2 * mom 3) * √((T : ℝ) / n))) ≤ ∫ ω, S ω ∂P := by
    have e : ∫ ω, S ω ∂P = G (0, f₀, a₀) + ∑ j ∈ Finset.range n,
        ∫ ω, (A j).indicator (fun ω => G (q (j + 1) ω) - G (q j ω)) ω ∂P := by
      simp only [hS, q0]
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j hj => (st j hj).1),
        integral_finsetSum _ fun j hj => (st j hj).1]
      simp
    rw [e]
    have := Finset.sum_le_sum fun j hj => (st j hj).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    refine le_trans (le_of_eq ?_) (add_le_add_right this _)
    field_simp
    ring
  set Sn : Set Ω := {ω | K ≤ F T ω} ∩ ⋂ j ∈ Finset.range (n + 1),
    {ω | (F (tt T n j) ω, a (tt T n j) ω) ∈ D} with hSn
  set bad : Set Ω := ⋃ j ∈ Finset.range (n + 1), {ω | cl j ω}ᶜ with hbad
  have mSn : MeasurableSet[mΩ] Sn := by
    refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ fun j _ => 𝓕.le _ _ (mDD le_rfl))
    exact ((hsol.adapted_F T).mono (𝓕.le T)).measurable measurableSet_Ici
  have mbad : MeasurableSet[mΩ] bad :=
    Finset.measurableSet_biUnion _ fun j _ => (𝓕.le _ _ (mcl le_rfl)).compl
  have ptw : ∀ ω, S ω ≤ Sn.indicator (fun _ => M) ω + C * δ + bad.indicator (fun _ => C + |M|) ω := by
    intro ω
    obtain ⟨τ, hτ, t1, t2, t3⟩ := tele (fun j => G (q j ω)) (fun j => g j ω) n
    have eS : S ω = G (q τ ω) := by
      rw [← t3]; simp only [hS]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ∀ k ≤ j, g k ω
      · rw [if_pos h, indicator_of_mem (show ω ∈ A j from h)]
      · rw [if_neg h, indicator_of_notMem (show ω ∉ A j from h)]
    rw [eS]
    have hCd : 0 ≤ C * δ := by positivity
    by_cases hb : ω ∈ bad
    · rw [indicator_of_mem hb]
      have h1 := (abs_le.1 (hG.b0 (q τ ω))).2
      have h2 : -|M| ≤ Sn.indicator (fun _ => M) ω := by
        by_cases h : ω ∈ Sn
        · rw [indicator_of_mem h]; exact neg_abs_le M
        · rw [indicator_of_notMem h]; simp
      linarith
    · rw [indicator_of_notMem hb]
      have hcl' : ∀ j ≤ n, cl j ω := by
        intro j hj
        by_contra h
        exact hb (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) h)
      have hclose : G (q τ ω) ≤ G ((tt T n τ : ℝ), F (tt T n τ) ω, a (tt T n τ) ω) + C * δ := by
        have h1 := hG.l0 (q τ ω) ((tt T n τ : ℝ), F (tt T n τ) ω, a (tt T n τ) ω)
        have L3 : ‖q τ ω - ((tt T n τ : ℝ), F (tt T n τ) ω, a (tt T n τ) ω)‖ ≤ δ := by
          simp only [hq, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs]
          exact max_le hδ.le (max_le (hcl' τ hτ).1 (hcl' τ hτ).2)
        have := mul_le_mul_of_nonneg_left L3 hC
        have := (abs_le.1 h1).2
        linarith
      by_cases hin : (F (tt T n τ) ω, a (tt T n τ) ω) ∈ D
      · have hτn : τ = n := t2.resolve_right (not_not.2 ⟨hin, hcl' τ hτ⟩)
        subst hτn
        have hall : ∀ j ≤ τ, (F (tt T τ j) ω, a (tt T τ j) ω) ∈ D := by
          intro j hj
          rcases Nat.lt_or_eq_of_le hj with h | h
          · exact (t1 j h).1
          · rw [h]; exact hin
        have h1 := hT _ hin
        rw [ttT] at hclose h1
        dsimp only at h1
        have h2 : Sn.indicator (fun _ => M) ω = M * (if K ≤ F T ω then 1 else 0) := by
          by_cases h : K ≤ F T ω
          · rw [if_pos h, indicator_of_mem, mul_one]
            refine ⟨h, mem_iInter₂.2 fun j hj => hall j ?_⟩
            exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          · rw [if_neg h, indicator_of_notMem, mul_zero]
            exact fun h' => h h'.1
        rw [h2]; linarith
      · have h1 := hoff (tt T n τ) (ttle τ hτ) _ hin
        have h2 : Sn.indicator (fun _ => M) ω = 0 := by
          refine indicator_of_notMem (fun h => hin ?_) _
          exact mem_iInter₂.1 h.2 τ (Finset.mem_range.2 (Nat.lt_succ_of_le hτ))
        rw [h2]; dsimp only at h1; linarith
  have iS : Integrable S P :=
    (by simpa only [q0] using integrable_const (G (0, f₀, a₀)) :
      Integrable (fun ω => G (q 0 ω)) P).add (integrable_finsetSum _ fun j hj => (st j hj).1)
  have i1 : Integrable (Sn.indicator (fun _ => M)) P := (integrable_const M).indicator mSn
  have i2 : Integrable (bad.indicator (fun _ => C + |M|)) P := (integrable_const _).indicator mbad
  have i3 : Integrable (fun ω => Sn.indicator (fun _ => M) ω + C * δ) P :=
    i1.add (integrable_const (C * δ))
  have upper : ∫ ω, S ω ∂P ≤ M * P.real Sn + C * δ + (C + |M|) * P.real bad := by
    refine (integral_mono iS (i3.add i2) ptw).trans (le_of_eq ((integral_add i3 i2).trans ?_))
    rw [integral_add i1 (integrable_const _),
      integral_indicator_const _ mSn, integral_indicator_const _ mbad]
    simp [mul_comm]
  have hSnm : M * P.real Sn ≤ M * m := by
    refine hm Sn mSn inter_subset_left ?_
    rintro ω ⟨h1, h2⟩
    exact ⟨h2, mem_iInter₂.2 fun j hj => h1 _ (ttle j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))⟩
  have hbadle : P.real bad ≤
      P.real {ω | ∃ t ≤ T, δ ≤ |riemannSum (fun t ω => a t ω * F t ω ^ β) W T n t ω - (F t ω - f₀)|}
      + P.real {ω | ∃ t ≤ T, δ ≤ |riemannSum (fun t ω => ν * a t ω) Z T n t ω - (a t ω - a₀)|} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hω
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h' : ¬ cl j ω := h
    simp only [hcl, not_and_or, not_le] at h'
    rcases h' with h' | h'
    · left
      refine ⟨tt T n j, ttle j hj', ?_⟩
      rw [riemann_grid _ _ _ _ _ hj']
      refine h'.le.trans (le_of_eq ?_)
      simp only [hM1]; congr 1; ring
    · right
      refine ⟨tt T n j, ttle j hj', ?_⟩
      rw [riemann_grid _ _ _ _ _ hj']
      refine h'.le.trans (le_of_eq ?_)
      simp only [hM2]; congr 1; ring
  have := mul_le_mul_of_nonneg_left hbadle (by positivity : 0 ≤ C + |M|)
  linarith

lemma gen_main {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {β ρ ν f₀ a₀ : ℝ} {W Z F a : ℝ≥0 → Ω → ℝ} (hβ : 0 < β)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a) {T : ℝ≥0}
    {G : E3 → ℝ} (hG : ContDiff ℝ 3 G) (hGc : HasCompactSupport G)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hgen : ∀ t : ℝ≥0, t ≤ T → ∀ p ∈ D, 0 ≤ gen ρ G (t, p.1, p.2) (p.2 * p.1 ^ β) (ν * p.2))
    (hoff : ∀ t : ℝ≥0, t ≤ T → ∀ p, p ∉ D → G (t, p.1, p.2) ≤ 0) {K M m : ℝ}
    (hT : ∀ p ∈ D, G (T, p.1, p.2) ≤ M * (if K ≤ p.1 then 1 else 0))
    (hm : ∀ S : Set Ω, MeasurableSet S → S ⊆ {ω | K ≤ F T ω} →
      {ω | (∀ t ≤ T, (F t ω, a t ω) ∈ D) ∧ K ≤ F T ω} ⊆ S → M * P.real S ≤ M * m) :
    G (0, f₀, a₀) ≤ M * m := by
  obtain ⟨C, hC⟩ := exists_reg G hG hGc
  obtain ⟨R1, hR1⟩ := hD.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => p.2 * p.1 ^ β)
    ((continuous_snd.mul ((Real.continuous_rpow_const hβ.le).comp continuous_fst)).continuousOn)
  obtain ⟨R2, hR2⟩ := hD.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => ν * p.2)
    ((continuous_const.mul continuous_snd).continuousOn)
  set R := max 1 (max R1 R2) with hR
  have r1 : R1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have r2 : R2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have main : ∀ δ : ℝ, 0 < δ →
      G (0, f₀, a₀) - T * (C * (1 + (1 + |ρ|) * R ^ 2) * δ) ≤ M * m + C * δ := by
    intro δ hδ
    have t1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsol.sde_F T δ hδ)
    have t2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsol.sde_a T δ hδ)
    have t3 : Tendsto (fun n : ℕ => (T : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t4 : Tendsto (fun n : ℕ => √((T : ℝ) / n)) atTop (𝓝 0) := by
      simpa using t3.sqrt
    have L := (tendsto_const_nhds (x := G (0, f₀, a₀) - T * (C * (1 + (1 + |ρ|) * R ^ 2) * δ))).sub
      (((t4.const_mul (2 + 2 * mom 1 + 2 * mom 3)).const_mul (C * R ^ 3)).const_mul (T : ℝ))
    have U := ((t1.add t2).const_mul (C + |M|)).const_add (M * m + C * δ)
    simp only [ENNReal.toReal_zero, mul_zero, sub_zero, add_zero] at L U
    refine le_of_tendsto_of_tendsto L U ?_
    filter_upwards [eventually_gt_atTop 0, t3.eventually_le_const one_pos] with n hn hn1
    exact gen_step hβ hsol hC hD (le_max_left _ _) (fun p hp => (hR1 p hp).trans r1)
      (fun p hp => (hR2 p hp).trans r2) hgen hoff hT hm hδ hn hn1
  have lim : Tendsto (fun δ : ℝ => M * m + C * δ + T * (C * (1 + (1 + |ρ|) * R ^ 2) * δ))
      (𝓝[>] 0) (𝓝 (M * m + C * 0 + T * (C * (1 + (1 + |ρ|) * R ^ 2) * 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  simp only [mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have := main δ hδ
  linarith

/-- `g` has the second order jet `(g0, g1, g2)` at `0`. -/
def J2 (g : ℝ → ℝ) (g0 g1 g2 : ℝ) : Prop :=
  ∃ g' : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt g (g' s) s) ∧ g 0 = g0 ∧ g' 0 = g1 ∧ HasDerivAt g' g2 0

lemma J2.cont {g : ℝ → ℝ} {g0 g1 g2 : ℝ} (h : J2 g g0 g1 g2) : Tendsto g (𝓝 0) (𝓝 g0) := by
  obtain ⟨g', h1, h2, -, -⟩ := h
  rw [← h2]
  exact h1.self_of_nhds.continuousAt

lemma J2.affine (c d : ℝ) : J2 (fun s => c + s * d) c d 0 := by
  refine ⟨fun _ => d, Eventually.of_forall fun s => ?_, by simp, rfl, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id s).mul_const d).const_add c

lemma J2.congr {f g : ℝ → ℝ} {g0 g1 g2 : ℝ} (h : J2 g g0 g1 g2) (hf : f =ᶠ[𝓝 0] g) :
    J2 f g0 g1 g2 := by
  obtain ⟨g', h1, h2, h3, h4⟩ := h
  refine ⟨g', ?_, hf.eq_of_nhds.trans h2, h3, h4⟩
  filter_upwards [h1, hf.eventuallyEq_nhds] with s a b
  exact a.congr_of_eventuallyEq b

lemma J2.mul {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ} (hf : J2 f f0 f1 f2) (hg : J2 g g0 g1 g2) :
    J2 (fun s => f s * g s) (f0 * g0) (f1 * g0 + f0 * g1) (f2 * g0 + 2 * f1 * g1 + f0 * g2) := by
  obtain ⟨f', a1, a2, a3, a4⟩ := hf
  obtain ⟨g', b1, b2, b3, b4⟩ := hg
  refine ⟨fun s => f' s * g s + f s * g' s, ?_, by simp only [a2, b2], by simp only [a2, a3, b2, b3], ?_⟩
  · filter_upwards [a1, b1] with s u v
    exact u.mul v
  · refine ((a4.mul b1.self_of_nhds).add (a1.self_of_nhds.mul b4)).congr_deriv ?_
    rw [a2, a3, b2, b3]; ring

lemma J2.add {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ} (hf : J2 f f0 f1 f2) (hg : J2 g g0 g1 g2) :
    J2 (fun s => f s + g s) (f0 + g0) (f1 + g1) (f2 + g2) := by
  obtain ⟨f', a1, a2, a3, a4⟩ := hf
  obtain ⟨g', b1, b2, b3, b4⟩ := hg
  refine ⟨fun s => f' s + g' s, ?_, by simp only [a2, b2], by simp only [a3, b3], a4.add b4⟩
  filter_upwards [a1, b1] with s u v
  exact u.add v

lemma J2.cmul {g : ℝ → ℝ} {g0 g1 g2 : ℝ} (c : ℝ) (hg : J2 g g0 g1 g2) :
    J2 (fun s => c * g s) (c * g0) (c * g1) (c * g2) := by
  obtain ⟨g', b1, b2, b3, b4⟩ := hg
  refine ⟨fun s => c * g' s, ?_, by simp only [b2], by simp only [b3], b4.const_mul c⟩
  filter_upwards [b1] with s u
  exact u.const_mul c

lemma J2.comp {φ φ1 g : ℝ → ℝ} {φ2 g0 g1 g2 : ℝ} (hg : J2 g g0 g1 g2)
    (h1 : ∀ᶠ x in 𝓝 g0, HasDerivAt φ (φ1 x) x) (h2 : HasDerivAt φ1 φ2 g0) :
    J2 (fun s => φ (g s)) (φ g0) (φ1 g0 * g1) (φ2 * g1 ^ 2 + φ1 g0 * g2) := by
  have hc := hg.cont
  obtain ⟨g', b1, b2, b3, b4⟩ := hg
  refine ⟨fun s => φ1 (g s) * g' s, ?_, by simp only [b2], by simp only [b2, b3], ?_⟩
  · filter_upwards [b1, hc.eventually h1] with s u v
    exact v.comp s u
  · have h2' : HasDerivAt φ1 φ2 (g 0) := by rw [b2]; exact h2
    refine ((h2'.comp 0 b1.self_of_nhds).mul b4).congr_deriv ?_
    simp only [Function.comp, b2, b3]; ring

lemma J2.eq {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ} (hf : J2 f f0 f1 f2) (e0' : g0 = f0)
    (e1' : g1 = f1) (e2' : g2 = f2) (h : ∀ s, g s = f s) : J2 g g0 g1 g2 := by
  subst e0' e1' e2'
  exact (funext h : g = f) ▸ hf

lemma J2.fderiv2 {G : E3 → ℝ} (hG : ContDiff ℝ 3 G) (q v : E3) {g0 g1 g2 : ℝ}
    (h : J2 (fun s => G (q + s • v)) g0 g1 g2) : fderiv ℝ (fderiv ℝ G) q v v = g2 := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add q
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => G (q + s • v)) (fderiv ℝ G (q + s • v) v) s :=
    fun s => ((hG.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s (hline s)
  have d2 : HasDerivAt (fun s : ℝ => fderiv ℝ G (q + s • v) v)
      (fderiv ℝ (fderiv ℝ G) (q + (0 : ℝ) • v) v v) 0 :=
    ((((h1.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt 0 (hline 0)).clm_apply
      (hasDerivAt_const 0 v)).congr_deriv (by simp)
  obtain ⟨g', b1, -, -, b4⟩ := h
  have e : (fun s : ℝ => fderiv ℝ G (q + s • v) v) =ᶠ[𝓝 0] g' := by
    filter_upwards [b1] with s u
    exact (d1 s).unique u
  have := d2.unique (b4.congr_of_eventuallyEq e)
  simpa using this

lemma gen_dir {G : E3 → ℝ} (hG : ContDiff ℝ 3 G) (q : E3) {ρ w b c d x1 x2 : ℝ}
    (hw : w ^ 2 = 1 - ρ ^ 2) (hd : HasDerivAt (fun s : ℝ => G (q + s • e0)) d 0)
    (h1 : ∃ u0 u1, J2 (fun s => G (q + s • ((0, b, ρ * c) : E3))) u0 u1 x1)
    (h2 : ∃ u0 u1, J2 (fun s => G (q + s • ((0, 0, w * c) : E3))) u0 u1 x2) :
    gen ρ G q b c = d + 1 / 2 * (x1 + x2) := by
  obtain ⟨_, _, h1⟩ := h1
  obtain ⟨_, _, h2⟩ := h2
  have a1 := h1.fderiv2 hG
  have a2 := h2.fderiv2 hG
  rw [bil_exp] at a1 a2
  have hline : HasDerivAt (fun s : ℝ => q + s • e0) e0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add q
  have a0 := (((hG.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt 0 hline).unique hd
  simp only [zero_smul, add_zero] at a0
  unfold gen
  rw [a0, ← a1, ← a2]
  linear_combination (-1 / 2 * c ^ 2 * fderiv ℝ (fderiv ℝ G) q e2 e2) * hw

/-- jets of `y = X / a` and `n = log N / 2` -/
lemma jet_y {X A : ℝ → ℝ} {a y x1 x2 a1 : ℝ} (ha : 0 < a) (hX : J2 X (a * y) x1 x2)
    (hA : J2 A a a1 0) :
    J2 (fun s => X s / A s) y (x1 / a - y * a1 / a)
      (x2 / a - 2 * x1 * a1 / a ^ 2 + 2 * y * a1 ^ 2 / a ^ 2) := by
  have hi : J2 (fun s => (A s)⁻¹) a⁻¹ (-(a ^ 2)⁻¹ * a1) (2 * (a ^ 3)⁻¹ * a1 ^ 2 + -(a ^ 2)⁻¹ * 0) := by
    refine J2.comp (φ := fun x => x⁻¹) (φ1 := fun x => -(x ^ 2)⁻¹) hA ?_ ?_
    · filter_upwards [lt_mem_nhds ha] with x hx
      exact hasDerivAt_inv hx.ne'
    · refine ((hasDerivAt_pow 2 a).inv (by positivity)).neg.congr_deriv ?_
      field_simp
      norm_num
      ring
  refine (hX.mul hi).eq ?_ ?_ ?_ (fun s => div_eq_mul_inv _ _) <;> field_simp <;> ring

lemma jet_n {X A : ℝ → ℝ} {a y x1 x2 a1 ρ ν Q : ℝ} (ha : 0 < a) (hX : J2 X (a * y) x1 x2)
    (hA : J2 A a a1 0) (hQ : Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2) (hQ0 : 0 < Q) :
    J2 (fun s => 1 / 2 * Real.log (A s ^ 2 - 2 * ρ * ν * (A s * X s) + ν ^ 2 * X s ^ 2))
      (1 / 2 * Real.log (a ^ 2 * Q))
      ((a * a1 - ρ * ν * (a1 * (a * y) + a * x1) + ν ^ 2 * (a * y) * x1) / (a ^ 2 * Q))
      ((a1 ^ 2 - ρ * ν * (2 * a1 * x1 + a * x2) + ν ^ 2 * (x1 ^ 2 + a * y * x2)) / (a ^ 2 * Q)
        - 2 * ((a * a1 - ρ * ν * (a1 * (a * y) + a * x1) + ν ^ 2 * (a * y) * x1) / (a ^ 2 * Q)) ^ 2) := by
  have hN := ((hA.mul hA).add ((hA.mul hX).cmul (-(2 * ρ * ν)))).add ((hX.mul hX).cmul (ν ^ 2))
  have e : a * a + -(2 * ρ * ν) * (a * (a * y)) + ν ^ 2 * (a * y * (a * y)) = a ^ 2 * Q := by
    rw [hQ]; ring
  rw [e] at hN
  have hp : 0 < a ^ 2 * Q := by positivity
  have hl := (J2.comp (φ := Real.log) (φ1 := fun x => x⁻¹) hN (by
    filter_upwards [lt_mem_nhds hp] with x hx
    exact Real.hasDerivAt_log hx.ne') (hasDerivAt_inv hp.ne')).cmul (1 / 2)
  refine hl.eq rfl ?_ ?_ (fun s => ?_)
  · field_simp; ring
  · field_simp; ring
  · ring_nf

/-- the coordinates -/
noncomputable def XX (β F : ℝ) : ℝ := F ^ (1 - β) / (1 - β)
noncomputable def yy (β F a : ℝ) : ℝ := XX β F / a
noncomputable def nn (β ρ ν F a : ℝ) : ℝ :=
  1 / 2 * Real.log (a ^ 2 - 2 * ρ * ν * (a * XX β F) + ν ^ 2 * XX β F ^ 2)

lemma jet_X {β F a : ℝ} (hβ : β < 1) (hF : 0 < F) (ha : 0 < a) :
    J2 (fun s => XX β (F + s * (a * F ^ β))) (a * yy β F a) a
      (-(β / (1 - β)) * a / yy β F a) := by
  have h1 : 1 - β ≠ 0 := by linarith
  have hh := J2.comp (φ := XX β) (φ1 := fun x => x ^ (-β)) (φ2 := -β * F ^ (-β - 1))
    (J2.affine F (a * F ^ β)) (by
      filter_upwards [lt_mem_nhds hF] with x hx
      refine ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hx.ne')).div_const _).congr_deriv ?_
      rw [show 1 - β - 1 = -β by ring]; field_simp)
    (Real.hasDerivAt_rpow_const (Or.inl hF.ne'))
  have p0 : 0 < F ^ β := Real.rpow_pos_of_pos hF _
  have p1 : F ^ (-β) * F ^ β = 1 := by rw [← Real.rpow_add hF]; simp
  have p2 : F ^ (1 - β) = F / F ^ β := by rw [Real.rpow_sub hF, Real.rpow_one]
  have p3 : F ^ (-β - 1) = 1 / (F ^ β * F) := by
    rw [Real.rpow_sub hF, Real.rpow_one, Real.rpow_neg hF.le]; field_simp
  refine hh.eq ?_ ?_ ?_ (fun s => rfl)
  · unfold yy; field_simp
  · calc a = a * (F ^ (-β) * F ^ β) := by rw [p1, mul_one]
      _ = _ := by ring
  · unfold yy XX; rw [p2, p3]; field_simp; ring

lemma coord_alg {β ρ ν w y Q a b : ℝ} (hβ1 : β < 1) (ha : 0 < a) (hy : 0 < y)
    (hQ : Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2) (hQ0 : 0 < Q) (hw : w ^ 2 = 1 - ρ ^ 2)
    (hb : b = β / (2 * (1 - β))) {n1 n2 y1 y2 m1 m2 z1 z2 : ℝ}
    (en1 : n1 = ν ^ 2 * y * w ^ 2 / Q)
    (en2 : n2 = ((ρ * (ν * a)) ^ 2 - ρ * ν * (2 * (ρ * (ν * a)) * a + a * (-(β / (1 - β)) * a / y))
      + ν ^ 2 * (a ^ 2 + a * y * (-(β / (1 - β)) * a / y))) / (a ^ 2 * Q) - 2 * n1 ^ 2)
    (ey1 : y1 = 1 - ρ * ν * y)
    (ey2 : y2 = -(β / (1 - β)) / y - 2 * ρ * ν + 2 * y * ρ ^ 2 * ν ^ 2)
    (em1 : m1 = w * (ν * (1 - ρ * ν * y) / Q))
    (em2 : m2 = w ^ 2 * (ν ^ 2 / Q) - 2 * m1 ^ 2)
    (ez1 : z1 = w * (-(ν * y))) (ez2 : z2 = w ^ 2 * (2 * y * ν ^ 2)) :
    n1 ^ 2 + m1 ^ 2 = ν ^ 2 * (1 - ρ ^ 2) / Q ∧ n1 * y1 + m1 * z1 = 0 ∧ y1 ^ 2 + z1 ^ 2 = Q ∧
    n2 + m2 = 2 * (-(b * ν * (ν * y - ρ) / (y * Q))) ∧
    y2 + z2 = 2 * (ν * (ν * y - ρ) - b / y) := by
  have h1β : 1 - β ≠ 0 := by linarith
  have hb2 : β / (1 - β) = 2 * b := by rw [hb]; field_simp
  rw [hb2] at en2 ey2
  have S1 : n1 ^ 2 + m1 ^ 2 = ν ^ 2 * (1 - ρ ^ 2) / Q := by
    have : n1 ^ 2 + m1 ^ 2
        = (w ^ 2) * ν ^ 2 * (ν ^ 2 * y ^ 2 * w ^ 2 + (1 - ρ * ν * y) ^ 2) / Q ^ 2 := by
      rw [en1, em1]; field_simp
    rw [this, hw, show ν ^ 2 * y ^ 2 * (1 - ρ ^ 2) + (1 - ρ * ν * y) ^ 2 = Q by rw [hQ]; ring]
    field_simp
  refine ⟨S1, ?_, ?_, ?_, ?_⟩
  · rw [en1, em1, ey1, ez1]; ring
  · rw [ey1, ez1, mul_pow, hw, hQ]; ring
  · have : n2 + m2 = ((ρ * (ν * a)) ^ 2 - ρ * ν * (2 * (ρ * (ν * a)) * a + a * (-(2 * b) * a / y))
      + ν ^ 2 * (a ^ 2 + a * y * (-(2 * b) * a / y))) / (a ^ 2 * Q) + w ^ 2 * (ν ^ 2 / Q)
      - 2 * (n1 ^ 2 + m1 ^ 2) := by rw [en2, em2]; ring
    rw [this, S1, hw]
    field_simp
    ring
  · rw [ey2, ez2, hw]; field_simp; ring

set_option maxHeartbeats 800000 in
lemma gen_formula {β ρ ν : ℝ} (hβ1 : β < 1) (hρ : ρ ^ 2 < 1)
    {t F a : ℝ} (hF : 0 < F) (ha : 0 < a) {p Et g c' : ℝ} {E cA cB θA A1 A2 θB B1 B2 : ℝ → ℝ}
    (hE : HasDerivAt E Et t) (hcA : HasDerivAt cA g t) (hcB : HasDerivAt cB c' t)
    (hA1 : ∀ x, HasDerivAt θA (A1 x) x) (hA2 : ∀ x, HasDerivAt A1 (A2 x) x)
    (hB1 : ∀ x, HasDerivAt θB (B1 x) x) (hB2 : ∀ x, HasDerivAt B1 (B2 x) x)
    {G : E3 → ℝ} (hG : ContDiff ℝ 3 G)
    (hGg : G =ᶠ[𝓝 (t, F, a)] fun q => E q.1 * (Real.exp (p * nn β ρ ν q.2.1 q.2.2)
      * θA (nn β ρ ν q.2.1 q.2.2 - cA q.1) * θB (yy β q.2.1 q.2.2 - cB q.1)))
    {y Q b n u v : ℝ} (hy : y = yy β F a) (hQ : Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2)
    (hb : b = β / (2 * (1 - β))) (hn : n = nn β ρ ν F a) (hu : u = n - cA t) (hv : v = y - cB t) :
    gen ρ G (t, F, a) (a * F ^ β) (ν * a) = Real.exp (p * n) * (Et * (θA u * θB v) + E t *
      (-(g * A1 u * θB v) - c' * θA u * B1 v
       + (1 / 2 * (ν ^ 2 * (1 - ρ ^ 2) / Q) * p ^ 2 + p * (-(b * ν * (ν * y - ρ) / (y * Q))))
          * (θA u * θB v)
       + 1 / 2 * (ν ^ 2 * (1 - ρ ^ 2) / Q) * A2 u * θB v
       + (p * (ν ^ 2 * (1 - ρ ^ 2) / Q) + -(b * ν * (ν * y - ρ) / (y * Q))) * A1 u * θB v
       + 1 / 2 * Q * θA u * B2 v + (ν * (ν * y - ρ) - b / y) * θA u * B1 v)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w ^ 2 = 1 - ρ ^ 2 := ⟨√(1 - ρ ^ 2), Real.sq_sqrt (by linarith)⟩
  have h1β : 0 < 1 - β := by linarith
  have hy0 : 0 < y := by
    rw [hy]; unfold yy XX; positivity
  have hQ0 : 0 < Q := by
    have : Q = (1 - ρ * ν * y) ^ 2 + (1 - ρ ^ 2) * (ν * y) ^ 2 := by rw [hQ]; ring
    rw [this]
    rcases eq_or_ne (1 - ρ * ν * y) 0 with h | h
    · have hνy : ν * y ≠ 0 := by
        intro h0; apply one_ne_zero (α := ℝ); linear_combination h + ρ * h0
      have : 0 < 1 - ρ ^ 2 := by linarith
      positivity
    · have : 0 ≤ 1 - ρ ^ 2 := by linarith
      positivity
  have hX0 : XX β F = a * y := by rw [hy]; unfold yy; field_simp
  have hlog : n = 1 / 2 * Real.log (a ^ 2 * Q) := by
    rw [hn]; unfold nn; rw [hX0, hQ]; congr 2; ring
  -- second jets along a direction
  have prod : ∀ (b' c'' : ℝ) {n1 n2 y1 y2 : ℝ},
      J2 (fun s => nn β ρ ν (F + s * b') (a + s * c'')) n n1 n2 →
      J2 (fun s => yy β (F + s * b') (a + s * c'')) y y1 y2 →
      ∃ u0 u1, J2 (fun s => G ((t, F, a) + s • ((0, b', c'') : E3))) u0 u1
        (E t * Real.exp (p * n) * ((p ^ 2 * n1 ^ 2 + p * n2) * θA u * θB v
          + 2 * p * n1 ^ 2 * A1 u * θB v + n1 ^ 2 * A2 u * θB v + n2 * A1 u * θB v
          + 2 * (n1 * y1) * (p * θA u * B1 v + A1 u * B1 v) + y1 ^ 2 * θA u * B2 v
          + y2 * θA u * B1 v)) := by
    intro b' c'' n1 n2 y1 y2 jn jy
    have j1 := J2.comp (φ := fun x => Real.exp (p * x)) (φ1 := fun x => Real.exp (p * x) * p)
      (φ2 := Real.exp (p * n) * p * p) jn
      (Eventually.of_forall fun x => by
        simpa using ((hasDerivAt_id x).const_mul p).exp)
      (by simpa using (((hasDerivAt_id n).const_mul p).exp).mul_const p)
    have j2 := J2.comp (φ := fun x => θA (x - cA t)) (φ1 := fun x => A1 (x - cA t))
      (φ2 := A2 (n - cA t)) jn
      (Eventually.of_forall fun x => (hA1 _).comp_sub_const x _) ((hA2 _).comp_sub_const n _)
    have j3 := J2.comp (φ := fun x => θB (x - cB t)) (φ1 := fun x => B1 (x - cB t))
      (φ2 := B2 (y - cB t)) jy
      (Eventually.of_forall fun x => (hB1 _).comp_sub_const x _) ((hB2 _).comp_sub_const y _)
    refine ⟨_, _, J2.congr (g := fun s => E t * (Real.exp (p * nn β ρ ν (F + s * b') (a + s * c''))
      * θA (nn β ρ ν (F + s * b') (a + s * c'') - cA t)
      * θB (yy β (F + s * b') (a + s * c'') - cB t)))
      ((((j1.mul j2).mul j3).cmul (E t)).eq rfl rfl ?_ fun s => rfl) ?_⟩
    · rw [hu, hv]; ring
    have hl : Tendsto (fun s : ℝ => ((t, F, a) : E3) + s • ((0, b', c'') : E3)) (𝓝 0)
        (𝓝 (t, F, a)) := by
      have : Continuous (fun s : ℝ => ((t, F, a) : E3) + s • ((0, b', c'') : E3)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hl.eventually hGg] with s hs
    rw [hs]
    simp [smul_eq_mul]
  have jX1 := jet_X (F := F) (a := a) hβ1 hF ha
  rw [← hy] at jX1
  have ja1 := J2.affine a (ρ * (ν * a))
  have jX2 : J2 (fun s => XX β (F + s * 0)) (a * y) 0 0 := by
    refine (J2.affine (a * y) 0).eq rfl rfl rfl fun s => ?_
    simp [hX0]
  have ja2 := J2.affine a (w * (ν * a))
  have jy1 := jet_y ha jX1 ja1
  have jy2 := jet_y ha jX2 ja2
  have jn1 := jet_n (ρ := ρ) (ν := ν) ha jX1 ja1 hQ hQ0
  have jn2 := jet_n (ρ := ρ) (ν := ν) ha jX2 ja2 hQ hQ0
  rw [← hlog] at jn1 jn2
  have o1 : (a * (ρ * (ν * a)) - ρ * ν * (ρ * (ν * a) * (a * y) + a * a) + ν ^ 2 * (a * y) * a)
      / (a ^ 2 * Q) = ν ^ 2 * y * w ^ 2 / Q := by rw [hw]; field_simp; ring
  have o2 : (a * (w * (ν * a)) - ρ * ν * (w * (ν * a) * (a * y) + a * 0) + ν ^ 2 * (a * y) * 0)
      / (a ^ 2 * Q) = w * (ν * (1 - ρ * ν * y) / Q) := by field_simp; ring
  rw [o1] at jn1
  rw [o2] at jn2
  have jn2' := jn2.eq (g2 := w ^ 2 * (ν ^ 2 / Q) - 2 * (w * (ν * (1 - ρ * ν * y) / Q)) ^ 2) rfl rfl
    (by field_simp <;> ring_nf) (fun s => rfl)
  have jy1' := jy1.eq (g1 := 1 - ρ * ν * y)
    (g2 := -(β / (1 - β)) / y - 2 * ρ * ν + 2 * y * ρ ^ 2 * ν ^ 2) rfl
    (by field_simp) (by field_simp) (fun s => rfl)
  have jy2' := jy2.eq (g1 := w * (-(ν * y))) (g2 := w ^ 2 * (2 * y * ν ^ 2)) rfl
    (by field_simp <;> ring_nf) (by field_simp <;> ring_nf) (fun s => rfl)
  obtain ⟨S1, S2, S3, S4, S5⟩ := coord_alg (a := a) hβ1 ha hy0 hQ hQ0 hw hb rfl rfl rfl rfl rfl rfl
    rfl rfl
  have P1 := prod _ _ jn1 jy1'
  have P2 := prod _ _ jn2' jy2'
  have hd : HasDerivAt (fun s : ℝ => G ((t, F, a) + s • e0))
      (Et * (Real.exp (p * n) * θA u * θB v) + E t * (Real.exp (p * n) * (A1 u * -g) * θB v
        + Real.exp (p * n) * θA u * (B1 v * -c'))) 0 := by
    have hl : Tendsto (fun s : ℝ => ((t, F, a) : E3) + s • e0) (𝓝 0) (𝓝 (t, F, a)) := by
      have : Continuous (fun s : ℝ => ((t, F, a) : E3) + s • e0) := by fun_prop
      simpa using this.tendsto 0
    have ht : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hE' : HasDerivAt (fun s : ℝ => E (t + s)) Et 0 := by
      have : HasDerivAt E Et (t + 0) := by simpa using hE
      exact (this.comp 0 ht).congr_deriv (by simp)
    have hA' : HasDerivAt (fun s : ℝ => θA (n - cA (t + s))) (A1 u * -g) 0 := by
      have h0 : HasDerivAt cA g (t + 0) := by simpa using hcA
      have h1 := (h0.comp 0 ht).const_sub n
      have h2 : HasDerivAt θA (A1 u) (n - cA (t + 0)) := by rw [add_zero, ← hu]; exact hA1 u
      exact (h2.comp 0 h1).congr_deriv (by simp)
    have hB' : HasDerivAt (fun s : ℝ => θB (y - cB (t + s))) (B1 v * -c') 0 := by
      have h0 : HasDerivAt cB c' (t + 0) := by simpa using hcB
      have h1 := (h0.comp 0 ht).const_sub y
      have h2 : HasDerivAt θB (B1 v) (y - cB (t + 0)) := by rw [add_zero, ← hv]; exact hB1 v
      exact (h2.comp 0 h1).congr_deriv (by simp)
    have := hE'.mul ((hA'.const_mul (Real.exp (p * n))).mul hB')
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.mul_apply, add_zero, ← hu, ← hv]
    · filter_upwards [hl.eventually hGg] with s hs
      rw [hs]
      simp [smul_eq_mul, ← hn, ← hy]
  rw [gen_dir hG (t, F, a) hw hd P1 P2]
  linear_combination
    (1 / 2 * (E t * Real.exp (p * n)) * (p ^ 2 * θA u * θB v + 2 * p * A1 u * θB v + A2 u * θB v)) * S1
    + (E t * Real.exp (p * n) * (p * θA u * B1 v + A1 u * B1 v)) * S2
    + (1 / 2 * (E t * Real.exp (p * n)) * θA u * B2 v) * S3
    + (1 / 2 * (E t * Real.exp (p * n)) * (p * θA u * θB v + A1 u * θB v)) * S4
    + (1 / 2 * (E t * Real.exp (p * n)) * θA u * B1 v) * S5

lemma ppow_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (max 0 x) ^ (n + 2)) ((n + 2) * (max 0 x) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun x : ℝ => (max 0 x) ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with z hz
      rw [max_eq_left hz.le]; simp
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO]
    have h1 : (fun x : ℝ => (max 0 x) ^ (n + 2)) =O[𝓝 0] fun x : ℝ => x ^ (n + 2) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rw [one_mul, norm_pow, norm_pow]
      gcongr
      simp only [Real.norm_eq_abs]
      rcases le_total 0 x with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h]; simp
    have h2 : (fun x : ℝ => x ^ (n + 2)) =o[𝓝 0] fun x : ℝ => x := by
      simpa using isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := n + 2) (by omega)
    simpa using h1.trans_isLittleO h2
  · have e : (fun x : ℝ => (max 0 x) ^ (n + 2)) =ᶠ[𝓝 x] fun x => x ^ (n + 2) := by
      filter_upwards [lt_mem_nhds h] with z hz
      rw [max_eq_right hz.le]
    rw [max_eq_right h.le]
    refine (hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq e |>.congr_deriv ?_
    push_cast; rfl

lemma ppow_contDiff (n : ℕ) : ContDiff ℝ n (fun x : ℝ => (max 0 x) ^ (n + 1)) := by
  induction n with
  | zero =>
    exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    have hd : deriv (fun x : ℝ => (max 0 x) ^ (n + 1 + 1)) = fun x => ((n : ℝ) + 2) * (max 0 x) ^ (n + 1) := by
      ext x; exact (ppow_deriv n x).deriv
    have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [this, contDiff_succ_iff_deriv]
    refine ⟨fun x => (ppow_deriv n x).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact contDiff_const.mul ih

/-- a `C³` bump profile with support `[-w, w]` -/
noncomputable def th (w s : ℝ) : ℝ := (max 0 (1 - s ^ 2 / w ^ 2)) ^ 4
noncomputable def th1 (w s : ℝ) : ℝ := 4 * (max 0 (1 - s ^ 2 / w ^ 2)) ^ 3 * (-(2 * s / w ^ 2))
noncomputable def th2 (w s : ℝ) : ℝ :=
  12 * (max 0 (1 - s ^ 2 / w ^ 2)) ^ 2 * (2 * s / w ^ 2) ^ 2
    - 8 * (max 0 (1 - s ^ 2 / w ^ 2)) ^ 3 / w ^ 2

lemma th_contDiff (w : ℝ) : ContDiff ℝ 3 (th w) := by
  have h := ppow_contDiff 3
  have h2 : ContDiff ℝ 3 (fun s : ℝ => 1 - s ^ 2 / w ^ 2) := by fun_prop
  exact h.comp h2

lemma th_inner (w s : ℝ) : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / w ^ 2) (-(2 * s / w ^ 2)) s := by
  refine (((hasDerivAt_pow 2 s).div_const (w ^ 2)).const_sub 1).congr_deriv ?_
  norm_num

lemma th_d1 (w s : ℝ) : HasDerivAt (th w) (th1 w s) s := by
  have := (ppow_deriv 2 (1 - s ^ 2 / w ^ 2)).comp s (th_inner w s)
  refine this.congr_deriv ?_
  unfold th1; norm_num

lemma th_d2 (w s : ℝ) : HasDerivAt (th1 w) (th2 w s) s := by
  have h1 := ((ppow_deriv 1 (1 - s ^ 2 / w ^ 2)).comp s (th_inner w s)).const_mul 4
  have h2 : HasDerivAt (fun s : ℝ => -(2 * s / w ^ 2)) (-(2 / w ^ 2)) s := by
    exact (((hasDerivAt_id s).const_mul 2).div_const (w ^ 2)).neg.congr_deriv (by simp)
  refine (h1.mul h2).congr_deriv ?_
  unfold th2; simp only [Function.comp]; push_cast; ring

lemma cutoff (T ε R : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) (hR : ε < R) : ∃ χ : E3 → ℝ, ContDiff ℝ 3 χ ∧
    HasCompactSupport χ ∧ (∀ q, 0 ≤ χ q) ∧
    (∀ t ∈ Icc 0 T, ∀ F ∈ Icc ε R, ∀ a ∈ Icc ε R, ∀ᶠ q in 𝓝 ((t, F, a) : E3), χ q = 1) ∧
    (∀ q : E3, q.2.1 ≤ ε / 2 ∨ q.2.2 ≤ ε / 2 → χ q = 0) := by
  let f : ContDiffBump (T / 2) := ⟨T / 2 + 1, T / 2 + 2, by linarith, by linarith⟩
  let g : ContDiffBump ((ε + R) / 2) := ⟨(R - ε) / 2 + ε / 4, (R - ε) / 2 + ε / 2, by linarith,
    by linarith⟩
  have f1 : ∀ t ∈ Icc 0 T, ∀ᶠ x in 𝓝 t, f x = 1 := by
    intro t ht
    have : Metric.ball (T / 2) (T / 2 + 1) ∈ 𝓝 t := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    filter_upwards [this] with x hx
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have g1 : ∀ t ∈ Icc ε R, ∀ᶠ x in 𝓝 t, g x = 1 := by
    intro t ht
    have : Metric.ball ((ε + R) / 2) ((R - ε) / 2 + ε / 4) ∈ 𝓝 t := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    filter_upwards [this] with x hx
    exact g.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have g0 : ∀ x, x ≤ ε / 2 → g x = 0 := by
    intro x hx
    refine g.zero_of_le_dist ?_
    rw [Real.dist_eq]
    refine le_trans ?_ (neg_le_abs _)
    change (R - ε) / 2 + ε / 2 ≤ _
    linarith
  refine ⟨fun q => f q.1 * (g q.2.1 * g q.2.2), ?_, ?_, ?_, ?_, ?_⟩
  · exact (f.contDiff.comp contDiff_fst).mul ((g.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      (g.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  · refine HasCompactSupport.intro (K := Metric.closedBall (T / 2) (T / 2 + 2) ×ˢ
      (Metric.closedBall ((ε + R) / 2) ((R - ε) / 2 + ε / 2) ×ˢ
        Metric.closedBall ((ε + R) / 2) ((R - ε) / 2 + ε / 2)))
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) ?_
    intro q hq
    by_contra hne
    apply hq
    have k1 : f q.1 ≠ 0 := fun h => hne (by simp [h])
    have k2 : g q.2.1 ≠ 0 := fun h => hne (by simp [h])
    have k3 : g q.2.2 ≠ 0 := fun h => hne (by simp [h])
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact k1 (f.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at h; exact h.le))
    · by_contra h
      exact k2 (g.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at h; exact h.le))
    · by_contra h
      exact k3 (g.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at h; exact h.le))
  · intro q
    exact mul_nonneg f.nonneg (mul_nonneg g.nonneg g.nonneg)
  · intro t ht F hF a ha
    have c1 : Tendsto (fun q : E3 => q.1) (𝓝 (t, F, a)) (𝓝 t) := continuous_fst.tendsto _
    have c2 : Tendsto (fun q : E3 => q.2.1) (𝓝 (t, F, a)) (𝓝 F) :=
      (continuous_fst.comp continuous_snd).tendsto _
    have c3 : Tendsto (fun q : E3 => q.2.2) (𝓝 (t, F, a)) (𝓝 a) :=
      (continuous_snd.comp continuous_snd).tendsto _
    filter_upwards [c1.eventually (f1 t ht), c2.eventually (g1 F hF), c3.eventually (g1 a ha)]
      with q h1 h2 h3
    rw [h1, h2, h3]; norm_num
  · rintro q (h | h)
    · simp [g0 _ h]
    · simp [g0 _ h]

lemma box_main {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {β ρ ν f₀ a₀ : ℝ} {W Z F a : ℝ≥0 → Ω → ℝ} (hβ : 0 < β)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a) {T : ℝ≥0} {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    {g : E3 → ℝ} (hg : ∀ q : E3, 0 < q.2.1 → 0 < q.2.2 → ContDiffAt ℝ 3 g q)
    (hgen : ∀ G : E3 → ℝ, ContDiff ℝ 3 G → ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x ∈ Icc ε R, ∀ y ∈ Icc ε R,
      G =ᶠ[𝓝 (t, x, y)] g → 0 ≤ gen ρ G (t, x, y) (y * x ^ β) (ν * y))
    (hoff : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x y, 0 < x → 0 < y → ¬ (x ∈ Icc ε R ∧ y ∈ Icc ε R) →
      g (t, x, y) ≤ 0) {K M m : ℝ}
    (hT : ∀ x ∈ Icc ε R, ∀ y ∈ Icc ε R, g (T, x, y) ≤ M * (if K ≤ x then 1 else 0))
    (hm : ∀ S : Set Ω, MeasurableSet S → S ⊆ {ω | K ≤ F T ω} →
      {ω | (∀ t ≤ T, F t ω ∈ Icc ε R ∧ a t ω ∈ Icc ε R) ∧ K ≤ F T ω} ⊆ S →
      M * P.real S ≤ M * m)
    (h0 : f₀ ∈ Icc ε R) (h0' : a₀ ∈ Icc ε R) : g (0, f₀, a₀) ≤ M * m := by
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := cutoff T ε R T.2 hε hR
  have near : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc ε R, ∀ y ∈ Icc ε R,
      (fun q => χ q * g q) =ᶠ[𝓝 (t, x, y)] g := by
    intro t ht x hx y hy
    filter_upwards [c4 t ht x hx y hy] with q hq
    rw [hq, one_mul]
  have hG : ContDiff ℝ 3 (fun q => χ q * g q) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases h : 0 < q.2.1 ∧ 0 < q.2.2
    · exact c1.contDiffAt.mul (hg q h.1 h.2)
    · have hz : (fun q => χ q * g q) =ᶠ[𝓝 q] fun _ => 0 := by
        have k1 : Tendsto (fun q : E3 => q.2.1) (𝓝 q) (𝓝 q.2.1) :=
          (continuous_fst.comp continuous_snd).tendsto _
        have k2 : Tendsto (fun q : E3 => q.2.2) (𝓝 q) (𝓝 q.2.2) :=
          (continuous_snd.comp continuous_snd).tendsto _
        rw [not_and_or, not_lt, not_lt] at h
        rcases h with h | h
        · filter_upwards [k1.eventually (gt_mem_nhds (show q.2.1 < ε / 2 by linarith))] with z hz
          rw [c5 z (Or.inl hz.le), zero_mul]
        · filter_upwards [k2.eventually (gt_mem_nhds (show q.2.2 < ε / 2 by linarith))] with z hz
          rw [c5 z (Or.inr hz.le), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have := gen_main hβ hsol hG c2.mul_right (D := Icc ε R ×ˢ Icc ε R)
    (isCompact_Icc.prod isCompact_Icc) (T := T) (K := K) (M := M) (m := m)
    (fun t ht p hp => hgen _ hG t t.2 (by exact_mod_cast ht) p.1 hp.1 p.2 hp.2
      (near t ⟨t.2, by exact_mod_cast ht⟩ p.1 hp.1 p.2 hp.2))
    (fun t ht p hp => by
      by_cases h : 0 < p.1 ∧ 0 < p.2
      · exact mul_nonpos_of_nonneg_of_nonpos (c3 _)
          (hoff t t.2 (by exact_mod_cast ht) p.1 p.2 h.1 h.2 (fun h' => hp ⟨h'.1, h'.2⟩))
      · rw [not_and_or, not_lt, not_lt] at h
        rw [c5 _ (h.imp (fun h => by dsimp only; linarith) (fun h => by dsimp only; linarith)), zero_mul])
    (fun p hp => by
      rw [(near T ⟨T.2, le_rfl⟩ p.1 hp.1 p.2 hp.2).eq_of_nhds]
      exact hT p.1 hp.1 p.2 hp.2)
    (fun S h1 h2 h3 => hm S h1 h2 (fun ω hω => h3 ⟨fun t ht => ⟨(hω.1 t ht).1, (hω.1 t ht).2⟩, hω.2⟩))
  rwa [(near 0 ⟨le_rfl, T.2⟩ f₀ h0 a₀ h0').eq_of_nhds] at this

lemma XX_pos {β F : ℝ} (hβ1 : β < 1) (hF : 0 < F) : 0 < XX β F := by
  have : 0 < 1 - β := by linarith
  unfold XX; positivity

lemma XX_cd {β : ℝ} (q : E3) (hF : 0 < q.2.1) :
    ContDiffAt ℝ 3 (fun q : E3 => XX β q.2.1) q := by
  have h1 : ContDiffAt ℝ 3 (fun x : ℝ => x ^ (1 - β)) q.2.1 :=
    Real.contDiffAt_rpow_const_of_ne hF.ne'
  have h2 : ContDiffAt ℝ 3 (fun q : E3 => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  exact (h1.comp q h2).div_const _

lemma NN_pos {β ρ ν F a : ℝ} (hβ1 : β < 1) (hρ0 : ρ < 0) (hν : 0 < ν) (hF : 0 < F) (ha : 0 < a) :
    0 < a ^ 2 - 2 * ρ * ν * (a * XX β F) + ν ^ 2 * XX β F ^ 2 := by
  have h1 := XX_pos hβ1 hF
  have h2 : 0 < -ρ := by linarith
  have : 0 < a ^ 2 + 2 * (-ρ) * ν * (a * XX β F) + ν ^ 2 * XX β F ^ 2 := by positivity
  linarith

lemma nn_cd {β ρ ν : ℝ} (hβ1 : β < 1) (hρ0 : ρ < 0) (hν : 0 < ν) (q : E3) (hF : 0 < q.2.1)
    (ha : 0 < q.2.2) : ContDiffAt ℝ 3 (fun q : E3 => nn β ρ ν q.2.1 q.2.2) q := by
  have hX := XX_cd (β := β) q hF
  have h2 : ContDiffAt ℝ 3 (fun q : E3 => q.2.2) q :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hN : ContDiffAt ℝ 3 (fun q : E3 => q.2.2 ^ 2 - 2 * ρ * ν * (q.2.2 * XX β q.2.1)
      + ν ^ 2 * XX β q.2.1 ^ 2) q :=
    ((h2.pow 2).sub (contDiffAt_const.mul (h2.mul hX))).add (contDiffAt_const.mul (hX.pow 2))
  exact contDiffAt_const.mul (hN.log (NN_pos hβ1 hρ0 hν hF ha).ne')

lemma yy_cd {β : ℝ} (q : E3) (hF : 0 < q.2.1) (ha : 0 < q.2.2) :
    ContDiffAt ℝ 3 (fun q : E3 => yy β q.2.1 q.2.2) q :=
  (XX_cd (β := β) q hF).div (contDiff_snd.comp contDiff_snd).contDiffAt ha.ne'

lemma path_box {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : Continuous f) (h : ∀ t ≤ T, 0 < f t) :
    ∃ j : ℕ, ∀ i ≥ j, ∀ t ≤ T, f t ∈ Icc (1 / ((i : ℝ) + 2)) ((i : ℝ) + 2) := by
  have hc : IsCompact (Icc 0 T) := isCompact_Icc
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, zero_le⟩
  obtain ⟨t1, h1, m1⟩ := hc.exists_isMinOn hne hf.continuousOn
  obtain ⟨t2, h2, m2⟩ := hc.exists_isMaxOn hne hf.continuousOn
  have p1 := h t1 h1.2
  obtain ⟨j1, hj1⟩ := exists_nat_gt (1 / f t1)
  obtain ⟨j2, hj2⟩ := exists_nat_gt (f t2)
  refine ⟨max j1 j2, fun i hi t ht => ⟨?_, ?_⟩⟩
  · have : (j1 : ℝ) ≤ i := by exact_mod_cast (le_max_left _ _).trans hi
    refine le_trans ?_ (m1 ⟨zero_le, ht⟩ : f t1 ≤ f t)
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ p1] at hj1
    nlinarith
  · have : (j2 : ℝ) ≤ i := by exact_mod_cast (le_max_right _ _).trans hi
    have h3 : f t ≤ f t2 := m2 ⟨zero_le, ht⟩
    linarith

lemma upper_bound {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {β ρ ν f₀ a₀ : ℝ} {W Z F a : ℝ≥0 → Ω → ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ0 : ρ < 0) (hρ1 : -1 < ρ)
    (hν : 0 < ν) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a) {T : ℝ≥0} {p μ K : ℝ} (hK : 0 < K) (hp : 0 < p)
    (hμ : ∀ y Q : ℝ, 0 < y → Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2 →
      1 / 2 * (ν ^ 2 * (1 - ρ ^ 2) / Q) * p ^ 2
        + p * (-(β / (2 * (1 - β)) * ν * (ν * y - ρ) / (y * Q))) ≤ μ) :
    Real.exp (-μ * T + p * Real.log (ν * XX β K)) * P.real {ω | K ≤ F T ω}
      ≤ Real.exp (p * nn β ρ ν f₀ a₀) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  set M : ℝ := -Real.exp (-μ * T + p * Real.log (ν * XX β K)) with hM
  have hM0 : M < 0 := neg_neg_of_pos (Real.exp_pos _)
  set E : ℕ → Set Ω := fun i => {ω | (∀ t ≤ T, F t ω ∈ Icc (1 / ((i : ℝ) + 2)) ((i : ℝ) + 2) ∧
    a t ω ∈ Icc (1 / ((i : ℝ) + 2)) ((i : ℝ) + 2)) ∧ K ≤ F T ω} with hE
  have Emono : Monotone E := by
    intro i j hij ω hω
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have e : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) := by gcongr
    exact ⟨fun t ht => ⟨⟨e.trans (hω.1 t ht).1.1, (hω.1 t ht).1.2.trans (by linarith)⟩,
      ⟨e.trans (hω.1 t ht).2.1, (hω.1 t ht).2.2.trans (by linarith)⟩⟩, hω.2⟩
  have EU : P (⋃ i, E i) = P {ω | K ≤ F T ω} := by
    refine le_antisymm (measure_mono (iUnion_subset fun i ω hω => hω.2)) (measure_mono_ae ?_)
    filter_upwards [hsol.continuous_F, hsol.continuous_a, hsol.nonneg_F, hsol.pos_a, hsol.absorbed]
      with ω c1 c2 c3 c4 c5 hω
    have hω' : K ≤ F T ω := hω
    have pF : ∀ t ≤ T, 0 < F t ω := by
      intro t ht
      refine lt_of_le_of_ne (c3 t) fun h => ?_
      have := c5 t T ht h.symm
      linarith
    obtain ⟨j1, h1⟩ := path_box c1 pF
    obtain ⟨j2, h2⟩ := path_box c2 fun t (_ : t ≤ T) => c4 t
    exact mem_iUnion.2 ⟨max j1 j2, fun t ht => ⟨h1 _ (le_max_left _ _) t ht,
      h2 _ (le_max_right _ _) t ht⟩, hω'⟩
  have lim : Tendsto (fun i => M * P.real (E i)) atTop (𝓝 (M * P.real {ω | K ≤ F T ω})) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) Emono
    rw [EU] at h1
    exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1).const_mul M
  obtain ⟨j1, h1⟩ := path_box (T := 0) (f := fun _ => f₀) continuous_const (fun _ _ => hf₀)
  obtain ⟨j2, h2⟩ := path_box (T := 0) (f := fun _ => a₀) continuous_const (fun _ _ => ha₀)
  have key : -Real.exp (p * nn β ρ ν f₀ a₀) ≤ M * P.real {ω | K ≤ F T ω} := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop (max j1 j2)] with i hi
    have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have := box_main hβ hsol (T := T) (ε := 1 / ((i : ℝ) + 2)) (R := (i : ℝ) + 2) (by positivity)
      (by rw [div_lt_iff₀ hi2]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      (g := fun q => -Real.exp (-μ * q.1) * (Real.exp (p * nn β ρ ν q.2.1 q.2.2)
        * (fun _ => 1 : ℝ → ℝ) (nn β ρ ν q.2.1 q.2.2 - (fun _ => 0 : ℝ → ℝ) q.1)
        * (fun _ => 1 : ℝ → ℝ) (yy β q.2.1 q.2.2 - (fun _ => 0 : ℝ → ℝ) q.1)))
      (K := K) (M := M) (m := P.real (E i)) ?_ ?_ ?_ ?_ ?_
      (h1 i ((le_max_left _ _).trans hi) 0 le_rfl) (h2 i ((le_max_right _ _).trans hi) 0 le_rfl)
    · simpa using this
    · intro q hF ha
      have e1 : ContDiffAt ℝ 3 (fun q : E3 => -Real.exp (-μ * q.1)) q :=
        ((contDiff_const.mul contDiff_fst).exp.neg).contDiffAt
      exact e1.mul ((((contDiffAt_const.mul (nn_cd hβ1 hρ0 hν q hF ha)).exp).mul
        contDiffAt_const).mul contDiffAt_const)
    · intro G hG t ht0 htT x hx y hy hGg
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      have dE : HasDerivAt (fun t : ℝ => -Real.exp (-μ * t)) (μ * Real.exp (-μ * t)) t := by
        refine (((hasDerivAt_id t).const_mul (-μ)).exp.neg).congr_deriv ?_
        simp; ring
      rw [gen_formula hβ1 hρ2 hx0 hy0 dE (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
        (fun x => hasDerivAt_const x (1 : ℝ)) (fun x => hasDerivAt_const x (0 : ℝ))
        (fun x => hasDerivAt_const x (1 : ℝ)) (fun x => hasDerivAt_const x (0 : ℝ)) hG hGg rfl rfl rfl
        rfl rfl rfl]
      have h1β : 0 < 1 - β := by linarith
      have hyy : 0 < yy β x y := div_pos (XX_pos hβ1 hx0) hy0
      have := mul_le_mul_of_nonneg_left (hμ _ _ hyy rfl) (Real.exp_pos (-μ * t)).le
      refine mul_nonneg (Real.exp_pos _).le ?_
      linarith
    · intro t _ _ x y _ _ _
      have := Real.exp_pos (-μ * t)
      have := Real.exp_pos (p * nn β ρ ν x y)
      dsimp only
      nlinarith [mul_pos (Real.exp_pos (-μ * t)) (Real.exp_pos (p * nn β ρ ν x y))]
    · intro x hx y hy
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      dsimp only
      split_ifs with hKx
      · rw [hM, mul_one, mul_one, mul_one, neg_mul, ← Real.exp_add]
        refine neg_le_neg (Real.exp_le_exp.2 ?_)
        have hXK := XX_pos hβ1 hK
        have hXx := XX_pos hβ1 hx0
        have hle : XX β K ≤ XX β x := by
          unfold XX
          have : 0 < 1 - β := by linarith
          gcongr
        have : Real.log (ν * XX β K) ≤ nn β ρ ν x y := by
          unfold nn
          have e : Real.log (ν * XX β K) = 1 / 2 * Real.log ((ν * XX β K) ^ 2) := by
            rw [Real.log_pow]; push_cast; ring
          rw [e]
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
          have i1 : (ν * XX β K) ^ 2 ≤ ν ^ 2 * XX β x ^ 2 := by rw [mul_pow]; gcongr
          have i2 : 0 ≤ (-ρ) * ν * (y * XX β x) := by
            have : 0 < -ρ := by linarith
            positivity
          nlinarith [sq_nonneg y]
        have := mul_le_mul_of_nonneg_left this hp.le
        linarith
      · nlinarith [mul_pos (Real.exp_pos (-μ * T)) (Real.exp_pos (p * nn β ρ ν x y))]
    · intro S _ _ hS
      exact mul_le_mul_of_nonpos_left (measureReal_mono hS) hM0.le
  rw [hM] at key
  linarith

/-- optimal growth rate for the upper bound -/
lemma rate_upper {β ρ ν p b m κ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ0 : ρ < 0) (hρ1 : -1 < ρ)
    (hν : 0 < ν) (hp : 0 < p) (hb : b = β / (2 * (1 - β))) (hm : m = 1 / 2 * (ν ^ 2 * (1 - ρ ^ 2)) * p ^ 2)
    (hκ : κ = -ρ * ν * √(2 * p * b)) (y Q : ℝ) (hy : 0 < y)
    (hQ : Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2) :
    1 / 2 * (ν ^ 2 * (1 - ρ ^ 2) / Q) * p ^ 2 + p * (-(b * ν * (ν * y - ρ) / (y * Q)))
      ≤ m - 2 * κ * √m + 2 * κ ^ 2 := by
  have h1β : 0 < 1 - β := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hr : 0 < -ρ := by linarith
  have hρne : ρ ≠ 0 := hρ0.ne
  have hs : 0 < 1 - ρ ^ 2 := by nlinarith
  have hm0 : 0 < m := by rw [hm]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ2 : κ ^ 2 = ρ ^ 2 * ν ^ 2 * (2 * p * b) := by
    rw [hκ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  set d := √m - κ with hd
  have hdm : (√m) ^ 2 = m := Real.sq_sqrt hm0.le
  set μ := m - 2 * κ * √m + 2 * κ ^ 2 with hμ
  have hμd : μ = d ^ 2 + κ ^ 2 := by rw [hμ, hd]; linear_combination (-1 : ℝ) * hdm
  have hμ0 : 0 < μ := by rw [hμd]; positivity
  set s := √μ with hs'
  have hsμ : s ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hsd : d ≤ s := Real.le_sqrt_of_sq_le (by rw [hμd]; nlinarith)
  have h1 : m ≤ μ + 2 * κ * s := by
    have : m = d ^ 2 + κ ^ 2 + 2 * κ * d := by rw [hd]; linear_combination (-1 : ℝ) * hdm
    nlinarith
  have h2 : 2 * κ * s ≤ 2 * (-ρ) * ν * y * μ + p * b * ν * (-ρ) / y := by
    have hz : p * b * ν * (-ρ) / y = κ ^ 2 / (2 * (-ρ) * ν * y) := by
      rw [hκ2, div_eq_div_iff hy.ne' (by positivity)]; ring
    have e : 2 * (-ρ) * ν * y * μ + p * b * ν * (-ρ) / y - 2 * κ * s
        = (2 * (-ρ) * ν * s * y - κ) ^ 2 / (2 * (-ρ) * ν * y) := by
      rw [hz, ← hsμ]
      field_simp
      ring
    have : 0 ≤ (2 * (-ρ) * ν * s * y - κ) ^ 2 / (2 * (-ρ) * ν * y) := by positivity
    linarith
  have hQ1 : 1 + 2 * (-ρ) * ν * y ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (ν * y)]
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ1
  have h3 : μ * (1 + 2 * (-ρ) * ν * y) ≤ μ * Q := mul_le_mul_of_nonneg_left hQ1 hμ0.le
  have e : 1 / 2 * (ν ^ 2 * (1 - ρ ^ 2) / Q) * p ^ 2 + p * (-(b * ν * (ν * y - ρ) / (y * Q)))
      = (m - p * b * ν ^ 2 - p * b * ν * (-ρ) / y) / Q := by
    rw [hm]; field_simp; ring
  rw [e, div_le_iff₀ hQ0]
  have : 0 ≤ p * b * ν ^ 2 := by positivity
  linarith

lemma th_nonneg (w s : ℝ) : 0 ≤ th w s := by unfold th; positivity

lemma th_le_one (w s : ℝ) : th w s ≤ 1 := by
  unfold th
  refine pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_)
  have : 0 ≤ s ^ 2 / w ^ 2 := by positivity
  linarith

lemma th_zero (w : ℝ) : th w 0 = 1 := by unfold th; simp

lemma th_out {w s : ℝ} (h : 1 - s ^ 2 / w ^ 2 ≤ 0) : th w s = 0 ∧ th1 w s = 0 ∧ th2 w s = 0 := by
  unfold th th1 th2
  rw [max_eq_left h]; simp

lemma th_in {w s : ℝ} (hw : 0 < w) (h : ¬ 1 - s ^ 2 / w ^ 2 ≤ 0) : |s| < w := by
  rw [not_le, sub_pos, div_lt_one (by positivity)] at h
  exact abs_lt_of_sq_lt_sq h hw.le

/-- the localisation cost of the profile -/
lemma prof {w κ d Λ : ℝ} (hw : 0 < w) (hκ : 0 < κ) (hΛ : 4 * κ / w ^ 2 + d ^ 2 / κ ≤ Λ) (s : ℝ) :
    0 ≤ 1 / 2 * κ * th2 w s + d * th1 w s + Λ * th w s := by
  by_cases h : 1 - s ^ 2 / w ^ 2 ≤ 0
  · obtain ⟨h1, h2, h3⟩ := th_out h
    rw [h1, h2, h3]; simp
  · rw [not_le] at h
    unfold th th1 th2
    rw [max_eq_right h.le]
    set U := 1 - s ^ 2 / w ^ 2 with hU
    have hx : s ^ 2 = (1 - U) * w ^ 2 := by rw [hU]; field_simp; ring
    have hU1 : 0 ≤ 1 - U := by rw [hU]; have : 0 ≤ s ^ 2 / w ^ 2 := by positivity
                               linarith
    have e : 1 / 2 * κ * (12 * U ^ 2 * (2 * s / w ^ 2) ^ 2 - 8 * U ^ 3 / w ^ 2)
        + d * (4 * U ^ 3 * (-(2 * s / w ^ 2))) + Λ * U ^ 4
        = U ^ 2 * (κ * (4 * s / w ^ 2 - d * U / κ) ^ 2 + 8 * κ * s ^ 2 / w ^ 4 - 4 * κ * U / w ^ 2
          + (Λ - d ^ 2 / κ) * U ^ 2) := by
      field_simp; ring
    rw [e]
    refine mul_nonneg (by positivity) ?_
    have h1 : 0 ≤ κ * (4 * s / w ^ 2 - d * U / κ) ^ 2 := by positivity
    have h2 : 4 * κ / w ^ 2 * U ^ 2 ≤ (Λ - d ^ 2 / κ) * U ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 8 * κ * s ^ 2 / w ^ 4 - 4 * κ * U / w ^ 2 + 4 * κ / w ^ 2 * U ^ 2
        = 4 * κ / w ^ 2 * ((1 - U) * (2 - U)) := by
      rw [hx]; field_simp; ring
    have h4 : 0 ≤ 4 * κ / w ^ 2 * ((1 - U) * (2 - U)) := by
      have : 0 ≤ 2 - U := by linarith
      positivity
    linarith

lemma sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]


lemma tb_range {y0 η yt z v y : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hyt' : 0 < yt)
    (hyt0 : yt ≤ y0) (hyt1 : yt ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hv : |v| < η * yt)
    (hy : y = yt + (y0 - yt) * z + v) :
    yt * (1 - η) ≤ y ∧ y ≤ yt * (1 + η) + y0 * z ∧ y ≤ y0 + 1 := by
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  have hc : 0 ≤ (y0 - yt) * z := mul_nonneg (by linarith) hz0
  have hc2 : (y0 - yt) * z ≤ y0 * z := mul_le_mul_of_nonneg_right (by linarith) hz0
  have hc3 : (y0 - yt) * z ≤ y0 - yt := mul_le_of_le_one_right (by linarith) hz1
  have h1 : η * yt ≤ 1 / 2 * 1 := mul_le_mul hη2 hyt1 hyt'.le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]; linarith
  · rw [hy]; linarith
  · rw [hy]; linarith

lemma tb_sq {y0 η yt z y : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hy : 0 ≤ y) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (h : y ≤ yt * (1 + η) + y0 * z) :
    y ^ 2 ≤ 8 * yt ^ 2 + 2 * y0 ^ 2 * z := by
  have h1 : y ^ 2 ≤ (yt * (1 + η) + y0 * z) ^ 2 := pow_le_pow_left₀ hy h 2
  have h0 : (1 + η) ^ 2 ≤ 4 := by nlinarith
  have h2 : yt ^ 2 * (1 + η) ^ 2 ≤ yt ^ 2 * 4 := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
  have h4 : z ^ 2 ≤ z := by nlinarith
  have h3 : y0 ^ 2 * z ^ 2 ≤ y0 ^ 2 * z := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have h5 := sq_nonneg (yt * (1 + η) - y0 * z)
  linarith

lemma tb_inv {η yt y : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hyt : 0 < yt) (hy : 0 < y)
    (h : yt * (1 - η) ≤ y) : 1 / y ≤ (1 + 2 * η) / yt ∧ 1 / y ≤ 2 / yt := by
  have h1 : yt ≤ yt * (1 - η) * (1 + 2 * η) := by
    have : 0 ≤ yt * (η * (1 - 2 * η)) := by
      have : 0 ≤ 1 - 2 * η := by linarith
      positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + 2 * η)
  constructor
  · rw [div_le_div_iff₀ hy hyt]; linarith
  · rw [div_le_div_iff₀ hy hyt]
    have := mul_le_mul_of_nonneg_left hη2 hyt.le
    linarith

lemma tb_P1 {σ r ν p y Q S Y : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hν : 0 < ν) (hQ0 : 0 < Q)
    (hQ : Q = 1 + 2 * r * ν * y + ν ^ 2 * y ^ 2) (h1 : y ≤ S) (h2 : y ^ 2 ≤ Y) :
    1 / 2 * σ * p ^ 2 - σ * r * ν * p ^ 2 * S - 1 / 2 * σ * ν ^ 2 * p ^ 2 * Y
      ≤ 1 / 2 * (σ / Q) * p ^ 2 := by
  have Qinv : 1 - (Q - 1) ≤ 1 / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith [sq_nonneg (Q - 1)]
  have k1 := mul_le_mul_of_nonneg_left Qinv (by positivity : 0 ≤ 1 / 2 * σ * p ^ 2)
  have k2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ σ * r * ν * p ^ 2)
  have k3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / 2 * σ * ν ^ 2 * p ^ 2)
  have e : 1 / 2 * (σ / Q) * p ^ 2 = 1 / 2 * σ * p ^ 2 * (1 / Q) := by ring
  have e2 : 1 / 2 * σ * p ^ 2 * (1 - (Q - 1)) = 1 / 2 * σ * p ^ 2
      - σ * r * ν * p ^ 2 * y - 1 / 2 * σ * ν ^ 2 * p ^ 2 * y ^ 2 := by rw [hQ]; ring
  rw [e]; linarith

lemma tb_N {b ν r y Q : ℝ} (hb : 0 < b) (hν : 0 < ν) (hr : 0 < r) (hy : 0 < y) (hQ : 1 ≤ Q) :
    0 ≤ b * ν * (ν * y + r) / (y * Q) ∧
    b * ν * (ν * y + r) / (y * Q) ≤ b * ν ^ 2 + b * ν * r * (1 / y) := by
  have hQ0 : 0 < Q := by linarith
  refine ⟨by positivity, ?_⟩
  have : b * ν * (ν * y + r) / (y * Q) = (b * ν ^ 2 + b * ν * r * (1 / y)) * (1 / Q) := by
    field_simp
  rw [this]
  exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hQ0]; exact hQ)

lemma tb_D1 {σ p Q N k1 y B1 B2 Y I : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hQ1 : 1 ≤ Q) (hN0 : 0 ≤ N)
    (hN : N ≤ B1 + B2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hk : 0 ≤ k1) (hy : 0 ≤ y)
    (Qk : Q - 1 ≤ k1 * y) (hY : y ^ 2 ≤ Y) (hI : B2 ^ 2 ≤ I) :
    (p * (σ / Q) + -N - p * σ) ^ 2 ≤ 3 * (p ^ 2 * σ ^ 2 * k1 ^ 2 * Y + B1 ^ 2 + I) := by
  have hQ0 : 0 < Q := by linarith
  have Qinv : 1 - (Q - 1) ≤ 1 / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith [sq_nonneg (Q - 1)]
  have Qinv1 : 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ1
  have hpσ : 0 ≤ p * σ := by positivity
  have l1 := mul_le_mul_of_nonneg_left Qinv hpσ
  have l2 := mul_le_mul_of_nonneg_left Qinv1 hpσ
  have l3 := mul_le_mul_of_nonneg_left Qk hpσ
  have e : p * (σ / Q) = p * σ * (1 / Q) := by ring
  have l4 : 0 ≤ p * σ * (k1 * y) := by positivity
  have h2 : (p * (σ / Q) + -N - p * σ) ^ 2 ≤ (p * σ * (k1 * y) + B1 + B2) ^ 2 := by
    rw [e]; exact sq_le_sq' (by linarith) (by linarith)
  refine h2.trans ((sq3 _ _ _).trans ?_)
  have m1 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ p ^ 2 * σ ^ 2 * k1 ^ 2)
  have e2 : (p * σ * (k1 * y)) ^ 2 = p ^ 2 * σ ^ 2 * k1 ^ 2 * y ^ 2 := by ring
  rw [e2]; linarith

lemma tb_D2 {A A' B I D E Q : ℝ} (hQ : 1 ≤ Q) (hA0 : 0 ≤ A) (hA : A ≤ A') (hB : B ^ 2 ≤ I)
    (hD : D ^ 2 ≤ E) : (A - B - -D) ^ 2 / Q ≤ 3 * (A' ^ 2 + I + E) := by
  refine (div_le_self (sq_nonneg _) hQ).trans ?_
  rw [show A - B - -D = A + -B + D by ring]
  refine (sq3 _ _ _).trans ?_
  have : A ^ 2 ≤ A' ^ 2 := pow_le_pow_left₀ hA0 hA 2
  rw [neg_sq]; linarith

lemma tb_J {r ν η σ ys p sp yt : ℝ} (hr : 0 < r) (hν : 0 < ν) (hη : 0 < η) (hσ : 0 < σ)
    (hys : 0 < ys) (hp : 0 < p) (hsp : 0 < sp) (hsp2 : sp ^ 2 = p) (hyt : yt = ys / sp) :
    (σ * ys ^ 2) * ν * r * p * ((1 + 2 * η) / yt) = r * ν * (1 + 2 * η) * σ * ys * (p * sp) ∧
    σ * r * ν * p ^ 2 * (yt * (1 + η)) ≤ r * ν * (1 + 2 * η) * σ * ys * (p * sp) := by
  constructor
  · rw [hyt]; field_simp
  · have : p ^ 2 * yt = ys * (p * sp) := by
      rw [hyt, ← hsp2]; field_simp
    have e : σ * r * ν * p ^ 2 * (yt * (1 + η)) = r * ν * (1 + η) * σ * ys * (p * sp) := by
      linear_combination (σ * r * ν * (1 + η)) * this
    rw [e]
    have h0 : 0 ≤ r * ν * η * σ * ys * (p * sp) := by positivity
    linarith

lemma tb_sum {H J1 J2 a1 a2 a3 c1 c2 c3 c4 c5 c6 c7 c8 X1 X2 X3 X4 X5 X6 : ℝ}
    (P1 : H - (J1 + a1) - (c1 + a2) ≤ X1) (hJ : J1 ≤ J2) (P2 : X2 ≤ c2 + J2)
    (P3 : X3 ≤ c3) (P4 : X4 ≤ c4 + a3) (P5 : X5 ≤ c5) (P6 : X6 ≤ c6 + c7)
    (h8 : c8 = c1 + c2 + c3 + c4 + c5 + c6) :
    H - 2 * J2 - c8 - (a1 + a2 + a3 + c7) ≤ X1 + -X2 - (X3 + X4) - (X5 + X6) := by
  linarith

lemma tube_ineq {r ν b σ y0 η : ℝ} (hr : 0 < r) (hν : 0 < ν) (hb : 0 < b) (hσ : 0 < σ)
    (hy0 : 0 < y0) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ p sp ys yt z v y Q : ℝ, 1 ≤ p → 0 < sp → sp ^ 2 = p → 0 < ys →
      b = σ * ys ^ 2 → yt = ys / sp → yt ≤ y0 → yt ≤ 1 → 0 ≤ z → z ≤ 1 → |v| < η * yt →
      y = yt + (y0 - yt) * z + v → Q = 1 + 2 * r * ν * y + ν ^ 2 * y ^ 2 →
      (yt / 2 ≤ y ∧ y ≤ y0 + 1 ∧ 1 ≤ Q ∧ Q ≤ 1 + (2 * r * ν + ν ^ 2 * (y0 + 1)) * (y0 + 1)) ∧
      1 / 2 * σ * p ^ 2 - 2 * r * ν * (1 + 2 * η) * σ * ys * (p * sp) - C1 * p - C2 * p ^ 2 * z ≤
        1 / 2 * (σ / Q) * p ^ 2 + p * (-(b * ν * (ν * y + r) / (y * Q)))
        - (4 * (σ / Q) / 1 ^ 2 +
            (p * (σ / Q) + -(b * ν * (ν * y + r) / (y * Q)) - p * σ) ^ 2 / (σ / Q))
        - (4 * Q / (η * yt) ^ 2 + (ν * (ν * y + r) - b / y - -(p * (y0 - yt) * z)) ^ 2 / Q) := by
  obtain ⟨Ym, hYm⟩ : ∃ x, x = y0 + 1 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ x, x = 2 * r * ν + ν ^ 2 * Ym := ⟨_, rfl⟩
  obtain ⟨Qm, hQm⟩ : ∃ x, x = 1 + k1 * Ym := ⟨_, rfl⟩
  have hYm0 : 0 < Ym := by rw [hYm]; positivity
  have hk0 : 0 < k1 := by rw [hk1]; positivity
  have hQm0 : 0 < Qm := by rw [hQm]; positivity
  refine ⟨4 * ν ^ 2 * b + b * ν ^ 2 + 4 * σ
      + Qm / σ * (3 * (8 * b * σ * k1 ^ 2 + (b * ν ^ 2) ^ 2 + 4 * b * ν ^ 2 * r ^ 2 * σ))
      + 4 * Qm * σ / (η ^ 2 * b) + 3 * ((ν * (ν * Ym + r)) ^ 2 + 4 * b * σ),
    σ * r * ν * y0 + σ * ν ^ 2 * y0 ^ 2 + Qm / σ * (6 * σ ^ 2 * k1 ^ 2 * y0 ^ 2) + 3 * y0 ^ 2,
    by positivity, by positivity, ?_⟩
  intro p sp ys yt z v y Q hp hsp hsp2 hys hbys hyt hyt0 hyt1 hz0 hz1 hv hy hQ
  have hp0 : 0 < p := by linarith
  have hyt' : 0 < yt := by rw [hyt]; positivity
  obtain ⟨F1, F2, FY⟩ := tb_range hη hη2 hyt' hyt0 hyt1 hz0 hz1 hv hy
  rw [← hYm] at FY
  have F1' : yt / 2 ≤ y := by
    have := mul_le_mul_of_nonneg_left hη2 hyt'.le
    linarith
  have hy' : 0 < y := by linarith
  clear hv hy
  have hyt2 : yt ^ 2 = b / (σ * p) := by rw [hyt, div_pow, hsp2, hbys]; field_simp
  have F3 := tb_sq hη hη2 hy'.le hz0 hz1 F2
  rw [hyt2] at F3
  obtain ⟨F4, F4'⟩ := tb_inv hη hη2 hyt' hy' F1
  have F5 : (1 / y) ^ 2 ≤ 4 * (σ * p / b) := by
    have h2 : (2 / yt) ^ 2 = 4 * (σ * p / b) := by rw [div_pow, hyt2]; field_simp <;> norm_num
    rw [← h2]; exact pow_le_pow_left₀ (by positivity) F4' 2
  have Q1 : 1 ≤ Q := by
    rw [hQ]; have : 0 ≤ 2 * r * ν * y + ν ^ 2 * y ^ 2 := by positivity
    linarith
  have hQ0 : 0 < Q := by linarith
  have Qk : Q - 1 ≤ k1 * y := by
    have := mul_le_mul_of_nonneg_left FY (by positivity : 0 ≤ ν ^ 2 * y)
    rw [hQ, hk1]; linarith
  have QQm : Q ≤ Qm := by
    rw [hQm]; have := mul_le_mul_of_nonneg_left FY hk0.le
    linarith
  refine ⟨⟨F1', hYm ▸ FY, Q1, by rw [← hYm, ← hk1, ← hQm]; exact QQm⟩, ?_⟩
  have P1 := tb_P1 (p := p) hσ hr hν hQ0 hQ F2 F3
  obtain ⟨hN0, hN1⟩ := tb_N hb hν hr hy' Q1
  have hI : (b * ν * r * (1 / y)) ^ 2 ≤ 4 * b * ν ^ 2 * r ^ 2 * σ * p := by
    have h := mul_le_mul_of_nonneg_left F5 (by positivity : 0 ≤ b ^ 2 * ν ^ 2 * r ^ 2)
    have e : b ^ 2 * ν ^ 2 * r ^ 2 * (4 * (σ * p / b)) = 4 * b * ν ^ 2 * r ^ 2 * σ * p := by
      field_simp
    rw [e] at h
    linarith
  have D1 := tb_D1 (p := p) hσ hp0 Q1 hN0 hN1 (by positivity) (by positivity) hk0.le hy'.le Qk F3 hI
  have P2 : p * (b * ν * (ν * y + r) / (y * Q)) ≤ b * ν ^ 2 * p + b * ν * r * p * ((1 + 2 * η) / yt) := by
    have h0 := mul_le_mul_of_nonneg_left F4 (by positivity : 0 ≤ b * ν * r * p)
    have h1 := mul_le_mul_of_nonneg_left hN1 hp0.le
    linarith
  generalize b * ν * (ν * y + r) / (y * Q) = N at hN0 hN1 D1 P2 ⊢
  obtain ⟨J1, J2⟩ := tb_J hr hν hη hσ hys hp0 hsp hsp2 hyt
  rw [← hbys] at J1
  rw [J1] at P2
  have e1 : 1 / 2 * σ * ν ^ 2 * p ^ 2 * (8 * (b / (σ * p)) + 2 * y0 ^ 2 * z)
      = 4 * ν ^ 2 * b * p + σ * ν ^ 2 * y0 ^ 2 * p ^ 2 * z := by
    field_simp
    ring
  have e2 : σ * r * ν * p ^ 2 * (yt * (1 + η) + y0 * z)
      = σ * r * ν * p ^ 2 * (yt * (1 + η)) + σ * r * ν * y0 * p ^ 2 * z := by ring
  rw [e1, e2] at P1
  have e3 : p ^ 2 * σ ^ 2 * k1 ^ 2 * (8 * (b / (σ * p)) + 2 * y0 ^ 2 * z)
      = 8 * b * σ * k1 ^ 2 * p + 2 * σ ^ 2 * k1 ^ 2 * y0 ^ 2 * p ^ 2 * z := by field_simp
  rw [e3] at D1
  have hB1 : (b * ν ^ 2) ^ 2 ≤ (b * ν ^ 2) ^ 2 * p := le_mul_of_one_le_right (sq_nonneg _) hp
  have P4 : (p * (σ / Q) + -N - p * σ) ^ 2 / (σ / Q) ≤ Qm / σ * (3 * (8 * b * σ * k1 ^ 2
      + (b * ν ^ 2) ^ 2 + 4 * b * ν ^ 2 * r ^ 2 * σ)) * p
      + Qm / σ * (6 * σ ^ 2 * k1 ^ 2 * y0 ^ 2) * p ^ 2 * z := by
    have e : (p * (σ / Q) + -N - p * σ) ^ 2 / (σ / Q)
        = Q / σ * (p * (σ / Q) + -N - p * σ) ^ 2 := by field_simp
    have h1 : Q / σ ≤ Qm / σ := div_le_div_of_nonneg_right QQm hσ.le
    have h2 := mul_le_mul h1 D1 (sq_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ Qm / σ)
    rw [e]; refine h2.trans ?_
    linarith
  have P3 : 4 * (σ / Q) / 1 ^ 2 ≤ 4 * σ * p := by
    have h1 : σ / Q ≤ σ := div_le_self hσ.le Q1
    have h2 : σ ≤ σ * p := le_mul_of_one_le_right hσ.le hp
    linarith
  have P5 : 4 * Q / (η * yt) ^ 2 ≤ 4 * Qm * σ / (η ^ 2 * b) * p := by
    have e : 4 * Q / (η * yt) ^ 2 = Q * (4 * σ / (η ^ 2 * b) * p) := by
      rw [mul_pow, hyt2]; field_simp
    have h := mul_le_mul_of_nonneg_right QQm (by positivity : 0 ≤ 4 * σ / (η ^ 2 * b) * p)
    rw [e]; refine h.trans (le_of_eq ?_); ring
  have P6 := tb_D2 (A := ν * (ν * y + r)) (A' := ν * (ν * Ym + r)) (B := b / y)
    (I := 4 * b * σ * p) (D := p * (y0 - yt) * z) (E := y0 ^ 2 * p ^ 2 * z) Q1 (by positivity)
    (by gcongr) (by
      have h := mul_le_mul_of_nonneg_left F5 (by positivity : 0 ≤ b ^ 2)
      have e : b ^ 2 * (4 * (σ * p / b)) = 4 * b * σ * p := by field_simp
      have e' : (b / y) ^ 2 = b ^ 2 * (1 / y) ^ 2 := by ring
      rw [e', ← e]; exact h) (by
      have h1 : 0 ≤ p * (y0 - yt) := mul_nonneg hp0.le (by linarith)
      have h2 : p * (y0 - yt) ≤ p * y0 := mul_le_mul_of_nonneg_left (by linarith) hp0.le
      have h3 : (p * (y0 - yt)) ^ 2 ≤ (p * y0) ^ 2 := pow_le_pow_left₀ h1 h2 2
      have h4 : z ^ 2 ≤ z := by rw [pow_two]; exact mul_le_of_le_one_left hz0 hz1
      have h5 := mul_le_mul h3 h4 (sq_nonneg z) (sq_nonneg _)
      rw [mul_pow]; refine h5.trans (le_of_eq ?_); ring)
  have hA : (ν * (ν * Ym + r)) ^ 2 ≤ (ν * (ν * Ym + r)) ^ 2 * p :=
    le_mul_of_one_le_right (sq_nonneg _) hp
  have P6' : (ν * (ν * y + r) - b / y - -(p * (y0 - yt) * z)) ^ 2 / Q
      ≤ 3 * ((ν * (ν * Ym + r)) ^ 2 + 4 * b * σ) * p + 3 * y0 ^ 2 * p ^ 2 * z := by
    refine P6.trans ?_
    linarith
  have fin := tb_sum P1 J2 P2 P3 P4 P5 P6' rfl
  refine le_trans (le_of_eq ?_) (fin.trans (le_of_eq ?_))
  · ring
  · ring

lemma nn_eq {β ρ ν F a : ℝ} (ha : 0 < a) {y Q : ℝ} (hy : y = yy β F a)
    (hQ : Q = 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2) (hQ0 : 0 < Q) :
    nn β ρ ν F a = Real.log a + 1 / 2 * Real.log Q := by
  have hX : XX β F = a * y := by rw [hy]; unfold yy; field_simp
  unfold nn
  rw [hX, show a ^ 2 - 2 * ρ * ν * (a * (a * y)) + ν ^ 2 * (a * y) ^ 2 = a ^ 2 * Q by rw [hQ]; ring,
    Real.log_mul (by positivity) hQ0.ne', Real.log_pow]
  push_cast; ring

lemma XX_lt {β x y : ℝ} (hβ1 : β < 1) (hx : 0 < x) (h : x < y) : XX β x < XX β y := by
  have : 0 < 1 - β := by linarith
  unfold XX
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le h this) this

lemma XX_inv {β u : ℝ} (hβ1 : β < 1) (hu : 0 < u) : ∃ x, 0 < x ∧ XX β x = u := by
  have h : 0 < 1 - β := by linarith
  refine ⟨((1 - β) * u) ^ (1 / (1 - β)), by positivity, ?_⟩
  unfold XX
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h.ne', Real.rpow_one]
  field_simp

lemma alg_total {ka p mn lam A0 A1 A2 B0 B1 B2 g Q d2 muy c' LA LB : ℝ} (hA : 0 ≤ A0) (hB : 0 ≤ B0)
    (hlam : lam ≤ 1 / 2 * ka * p ^ 2 + p * mn - LA - LB)
    (IA : 0 ≤ 1 / 2 * ka * A2 + (p * ka + mn - g) * A1 + LA * A0)
    (IB : 0 ≤ 1 / 2 * Q * B2 + d2 * B1 + LB * B0) (hd2 : d2 = muy - c') :
    0 ≤ -lam * (A0 * B0) + (-(g * A1 * B0) - c' * A0 * B1 + (1 / 2 * ka * p ^ 2 + p * mn) * (A0 * B0)
      + 1 / 2 * ka * A2 * B0 + (p * ka + mn) * A1 * B0 + 1 / 2 * Q * A0 * B2 + muy * A0 * B1) := by
  subst hd2
  have h1 := mul_nonneg (mul_nonneg hA hB) (sub_nonneg.2 hlam)
  have h2 := mul_nonneg hB IA
  have h3 := mul_nonneg hA IB
  linarith

set_option maxHeartbeats 1000000 in
lemma lower_bound {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {β ρ ν f₀ a₀ : ℝ} {W Z F a : ℝ≥0 → Ω → ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ0 : ρ < 0) (hρ1 : -1 < ρ)
    (hν : 0 < ν) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a) {T : ℝ≥0} {η b σ ys : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (hb : b = β / (2 * (1 - β))) (hσ : σ = ν ^ 2 * (1 - ρ ^ 2)) (hys : 0 < ys)
    (hbys : b = σ * ys ^ 2) :
    ∃ C c0 : ℝ, ∀ p K : ℝ, 1 ≤ p → ys / √p ≤ yy β f₀ a₀ → ys / √p ≤ 1 → 0 < K →
      Real.log (XX β K) ≤ p * σ * T - 1 / 2 * Real.log p + c0 →
      0 < P.real {ω | K ≤ F T ω} ∧
      -Real.log (P.real {ω | K ≤ F T ω}) ≤ 1 / 2 * σ * p ^ 2 * T
        + 2 * (-ρ) * ν * (1 + 2 * η) * σ * ys * (p * √p) * T + C * p := by
  have h1β : 0 < 1 - β := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hσ0 : 0 < σ := by rw [hσ]; have : 0 < 1 - ρ ^ 2 := by linarith
                         positivity
  have hr : 0 < -ρ := by linarith
  obtain ⟨y0, hy0e⟩ : ∃ x, x = yy β f₀ a₀ := ⟨_, rfl⟩
  obtain ⟨n0, hn0e⟩ : ∃ x, x = nn β ρ ν f₀ a₀ := ⟨_, rfl⟩
  have hy0 : 0 < y0 := by rw [hy0e]; exact div_pos (XX_pos hβ1 hf₀) ha₀
  obtain ⟨C1, C2, hC1, hC2, tube⟩ := tube_ineq hr hν hb0 hσ0 hy0 hη hη2
  obtain ⟨Qm, hQm⟩ : ∃ x, x = 1 + (2 * (-ρ) * ν + ν ^ 2 * (y0 + 1)) * (y0 + 1) := ⟨_, rfl⟩
  have hQm0 : 0 < Qm := by rw [hQm]; positivity
  refine ⟨C1 * T + C2 + 1, n0 - 1 - 1 / 2 * Real.log Qm + Real.log (ys / 2), ?_⟩
  intro p K hp hyt0 hyt1 hK hlogK
  rw [← hy0e] at hyt0
  have hp0 : 0 < p := by linarith
  obtain ⟨sp, hsp⟩ : ∃ x, x = √p := ⟨_, rfl⟩
  have hsp0 : 0 < sp := by rw [hsp]; positivity
  have hsp2 : sp ^ 2 = p := by rw [hsp]; exact Real.sq_sqrt hp0.le
  rw [← hsp] at hyt0 hyt1 ⊢
  obtain ⟨yt, hyt⟩ : ∃ x, x = ys / sp := ⟨_, rfl⟩
  rw [← hyt] at hyt0 hyt1
  have hytp : 0 < yt := by rw [hyt]; positivity
  have hw : 0 < η * yt := by positivity
  obtain ⟨l0, hl0⟩ : ∃ x, x = 1 / 2 * σ * p ^ 2 - 2 * (-ρ) * ν * (1 + 2 * η) * σ * ys * (p * sp)
    - C1 * p := ⟨_, rfl⟩
  have hT0 : (0 : ℝ) ≤ T := T.2
  -- the test function
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun t => l0 * t + C2 * p * Real.exp (-p * t) := ⟨_, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ c : ℝ → ℝ, c = fun t => n0 + p * σ * t := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ c : ℝ → ℝ, c = fun t => yt + (y0 - yt) * Real.exp (-p * t) := ⟨_, rfl⟩
  have dexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-p * t)) (-p * Real.exp (-p * t)) t := by
    intro t
    refine (((hasDerivAt_id t).const_mul (-p)).exp).congr_deriv ?_
    simp; ring
  have dL : ∀ t, HasDerivAt (fun t => Real.exp (-L t))
      (-(l0 - C2 * p ^ 2 * Real.exp (-p * t)) * Real.exp (-L t)) t := by
    intro t
    have h1 : HasDerivAt L (l0 - C2 * p ^ 2 * Real.exp (-p * t)) t := by
      rw [hL]
      refine (((hasDerivAt_id t).const_mul l0).add ((dexp t).const_mul (C2 * p))).congr_deriv ?_
      ring
    refine h1.neg.exp.congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have dA : ∀ t, HasDerivAt cA (p * σ) t := by
    intro t; rw [hcA]
    exact (((hasDerivAt_id t).const_mul (p * σ)).const_add n0).congr_deriv (by simp)
  have dB : ∀ t, HasDerivAt cB (-(p * (y0 - yt) * Real.exp (-p * t))) t := by
    intro t; rw [hcB]
    exact (((dexp t).const_mul (y0 - yt)).const_add yt).congr_deriv (by ring)
  obtain ⟨g, hg⟩ : ∃ g : E3 → ℝ, g = fun q => (fun t => Real.exp (-L t)) q.1 *
    (Real.exp (p * nn β ρ ν q.2.1 q.2.2) * th 1 (nn β ρ ν q.2.1 q.2.2 - cA q.1)
      * th (η * yt) (yy β q.2.1 q.2.2 - cB q.1)) := ⟨_, rfl⟩
  have Qform : ∀ y : ℝ, 1 - 2 * ρ * ν * y + ν ^ 2 * y ^ 2 = 1 + 2 * (-ρ) * ν * y + ν ^ 2 * y ^ 2 := by
    intro y; ring
  -- facts inside the tube
  have T1 : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, |y - cB t| < η * yt → _ := fun t ht y hv =>
    tube p sp ys yt (Real.exp (-p * t)) (y - cB t) y (1 + 2 * (-ρ) * ν * y + ν ^ 2 * y ^ 2) hp hsp0
      hsp2 hys hbys hyt hyt0 hyt1 (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith)) hv (by rw [hcB]; ring) rfl
  -- localisation: nonzero test function
  have loc : ∀ t x y : ℝ, 0 ≤ t → 0 < x → 0 < y → g (t, x, y) ≠ 0 →
      |nn β ρ ν x y - cA t| < 1 ∧ yt / 2 ≤ yy β x y ∧ yy β x y ≤ y0 + 1 ∧
      nn β ρ ν x y - 1 / 2 * Real.log Qm ≤ Real.log y ∧ Real.log y ≤ nn β ρ ν x y := by
    intro t x y ht hx hy hne
    have hn1 : th 1 (nn β ρ ν x y - cA t) ≠ 0 := fun h => hne (by rw [hg]; simp [h])
    have hn2 : th (η * yt) (yy β x y - cB t) ≠ 0 := fun h => hne (by rw [hg]; simp [h])
    have a1 := th_in one_pos fun h => hn1 (th_out h).1
    have a2 := th_in hw fun h => hn2 (th_out h).1
    obtain ⟨⟨f1, f2, f3, f4⟩, -⟩ := T1 t ht _ a2
    have e := nn_eq (β := β) (ρ := ρ) (ν := ν) (F := x) hy rfl rfl (by rw [Qform]; linarith)
    rw [Qform] at e
    have g1 := Real.log_nonneg f3
    have g2 := Real.log_le_log (by linarith) f4
    rw [← hQm] at g2
    exact ⟨a1, f1, f2, by linarith, by linarith⟩
  -- the box
  obtain ⟨xl, hxl0, hxl⟩ := XX_inv hβ1
    (u := Real.exp (n0 - 1 - 1 / 2 * Real.log Qm) * (yt / 2)) (by positivity)
  obtain ⟨xh, hxh0, hxh⟩ := XX_inv hβ1
    (u := Real.exp (n0 + p * σ * T + 1) * (y0 + 1)) (by positivity)
  obtain ⟨ε, hεe⟩ : ∃ x, x = min (Real.exp (n0 - 1 - 1 / 2 * Real.log Qm)) xl := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ x, x = max (Real.exp (n0 + p * σ * T + 1)) xh + ε := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεe]; exact lt_min (Real.exp_pos _) hxl0
  have hεR : ε < R := by
    rw [hRe]
    have := lt_of_lt_of_le hxh0 (le_max_right (Real.exp (n0 + p * σ * T + 1)) xh)
    linarith
  have box : ∀ t x y : ℝ, 0 ≤ t → t ≤ T → 0 < x → 0 < y → g (t, x, y) ≠ 0 →
      x ∈ Icc ε R ∧ y ∈ Icc ε R := by
    intro t x y ht htT hx hy hne
    obtain ⟨a1, a2, a3, a4, a5⟩ := loc t x y ht hx hy hne
    obtain ⟨b1, b2⟩ := abs_lt.1 a1
    rw [hcA] at b1 b2
    dsimp only at b1 b2
    have pσ : 0 ≤ p * σ * t := by positivity
    have pσ' : p * σ * t ≤ p * σ * T := by gcongr
    have y1 : Real.exp (n0 - 1 - 1 / 2 * Real.log Qm) ≤ y := by
      rw [← Real.le_log_iff_exp_le hy]; linarith
    have y2 : y ≤ Real.exp (n0 + p * σ * T + 1) := by
      rw [← Real.log_le_iff_le_exp hy]; linarith
    have hX : XX β x = y * yy β x y := by unfold yy; field_simp
    have x1 : xl ≤ x := by
      by_contra h
      have h1 := XX_lt hβ1 hx (not_le.1 h)
      rw [hxl, hX] at h1
      have : Real.exp (n0 - 1 - 1 / 2 * Real.log Qm) * (yt / 2) ≤ y * yy β x y := by gcongr
      linarith
    have x2 : x ≤ xh := by
      by_contra h
      have h1 := XX_lt hβ1 hxh0 (not_le.1 h)
      rw [hxh, hX] at h1
      have h0 : 0 ≤ yy β x y := by linarith
      have : y * yy β x y ≤ Real.exp (n0 + p * σ * T + 1) * (y0 + 1) := by gcongr
      linarith
    have e1 : ε ≤ Real.exp (n0 - 1 - 1 / 2 * Real.log Qm) := by rw [hεe]; exact min_le_left _ _
    have e2 : ε ≤ xl := by rw [hεe]; exact min_le_right _ _
    have e3 := le_max_left (Real.exp (n0 + p * σ * T + 1)) xh
    have e4 := le_max_right (Real.exp (n0 + p * σ * T + 1)) xh
    exact ⟨⟨by linarith, by rw [hRe]; linarith⟩, ⟨by linarith, by rw [hRe]; linarith⟩⟩
  have gnn : ∀ q, 0 ≤ g q := by
    intro q; rw [hg]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (Real.exp_pos _).le (th_nonneg _ _))
      (th_nonneg _ _))
  have g0 : g (0, f₀, a₀) = Real.exp (-(C2 * p) + p * n0) := by
    have e1 : cA 0 = n0 := by rw [hcA]; simp
    have e2 : cB 0 = y0 := by rw [hcB]; simp
    have e3 : L 0 = C2 * p := by rw [hL]; simp
    rw [hg]; dsimp only
    rw [e1, e2, e3, ← hn0e, ← hy0e, sub_self, sub_self, th_zero, th_zero, mul_one, mul_one, Real.exp_add]
  have hin := box 0 f₀ a₀ le_rfl hT0 hf₀ ha₀ (by rw [g0]; exact (Real.exp_pos _).ne')
  obtain ⟨M, hM⟩ : ∃ x, x = Real.exp (-L T + p * (n0 + p * σ * T + 1)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  have cdL : ContDiff ℝ 3 L := by rw [hL]; fun_prop
  have cdA : ContDiff ℝ 3 cA := by rw [hcA]; fun_prop
  have cdB : ContDiff ℝ 3 cB := by rw [hcB]; fun_prop
  have key := box_main hβ hsol (T := T) hε hεR (g := g) (K := K) (M := M)
    (m := P.real {ω | K ≤ F T ω}) ?_ ?_ ?_ ?_ ?_ hin.1 hin.2
  · rw [g0] at key
    have hP : 0 < P.real {ω | K ≤ F T ω} := by
      by_contra h
      have := Real.exp_pos (-(C2 * p) + p * n0)
      have := mul_nonpos_of_nonneg_of_nonpos hM0.le (not_lt.1 h)
      linarith
    refine ⟨hP, ?_⟩
    have h1 := Real.log_le_log (Real.exp_pos _) key
    rw [Real.log_mul hM0.ne' hP.ne', hM, Real.log_exp, Real.log_exp, hL] at h1
    dsimp only at h1
    have h2 : 0 ≤ C2 * p * Real.exp (-p * T) := by positivity
    rw [hl0] at h1
    linarith
  · intro q hF ha
    rw [hg]
    have k1 := nn_cd (β := β) hβ1 hρ0 hν q hF ha
    have k2 := yy_cd (β := β) q hF ha
    have k3 : ContDiffAt ℝ 3 (fun q : E3 => Real.exp (-L q.1)) q :=
      ((cdL.comp contDiff_fst).neg.exp).contDiffAt
    have k4 : ContDiffAt ℝ 3 (fun q : E3 => cA q.1) q := (cdA.comp contDiff_fst).contDiffAt
    have k5 : ContDiffAt ℝ 3 (fun q : E3 => cB q.1) q := (cdB.comp contDiff_fst).contDiffAt
    exact k3.mul ((((contDiffAt_const.mul k1).exp).mul
      ((th_contDiff 1).contDiffAt.comp q (k1.sub k4))).mul
      ((th_contDiff (η * yt)).contDiffAt.comp q (k2.sub k5)))
  · intro G hG t ht0 htT x hx y hy hGg
    have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
    have hy0' : 0 < y := lt_of_lt_of_le hε hy.1
    rw [hg] at hGg
    rw [gen_formula hβ1 hρ2 hx0 hy0' (dL t) (dA t) (dB t) (th_d1 1) (th_d2 1) (th_d1 (η * yt))
      (th_d2 (η * yt)) hG hGg rfl rfl hb rfl rfl rfl]
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hv : 1 - (yy β x y - cB t) ^ 2 / (η * yt) ^ 2 ≤ 0
    · obtain ⟨z1, z2, z3⟩ := th_out hv
      rw [z1, z2, z3]; simp
    · obtain ⟨⟨f1, f2, f3, f4⟩, f5⟩ := T1 t ht0 _ (th_in hw hv)
      rw [Qform, ← hσ]
      generalize 1 + 2 * (-ρ) * ν * yy β x y + ν ^ 2 * yy β x y ^ 2 = Q at f3 f4 f5 ⊢
      have hQ0 : 0 < Q := by linarith
      rw [← sub_eq_add_neg (ν * yy β x y) ρ] at f5
      have IA := prof (w := 1) one_pos (div_pos hσ0 hQ0) le_rfl
        (d := p * (σ / Q) + -(b * ν * (ν * yy β x y - ρ) / (yy β x y * Q)) - p * σ)
        (nn β ρ ν x y - cA t)
      have IB := prof hw hQ0 le_rfl
        (d := ν * (ν * yy β x y - ρ) - b / yy β x y - -(p * (y0 - yt) * Real.exp (-p * t)))
        (yy β x y - cB t)
      have := alg_total (th_nonneg 1 (nn β ρ ν x y - cA t)) (th_nonneg (η * yt) (yy β x y - cB t))
        (lam := l0 - C2 * p ^ 2 * Real.exp (-p * t)) (by rw [hl0]; exact f5) IA IB rfl
      have h2 := mul_nonneg (Real.exp_pos (-L t)).le this
      refine h2.trans (le_of_eq ?_)
      ring
  · intro t ht0 htT x y hx hy hn
    by_contra h
    exact hn (box t x y ht0 htT hx hy (ne_of_gt (not_le.1 h)))
  · intro x hx y hy
    have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
    have hy0' : 0 < y := lt_of_lt_of_le hε hy.1
    by_cases hz : g (T, x, y) = 0
    · rw [hz]; split_ifs <;> simp [hM0.le]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := loc T x y hT0 hx0 hy0' hz
      obtain ⟨b1, b2⟩ := abs_lt.1 a1
      rw [hcA] at b1 b2
      dsimp only at b1 b2
      have hX : XX β x = y * yy β x y := by unfold yy; field_simp
      have hyy : 0 < yy β x y := by linarith
      have hKx : K ≤ x := by
        by_contra h
        have h1 := XX_lt hβ1 hx0 (not_le.1 h)
        have h2 := Real.log_lt_log (XX_pos hβ1 hx0) h1
        rw [hX, Real.log_mul hy0'.ne' hyy.ne'] at h2
        have h3 := Real.log_le_log (by positivity) a2
        have h4 : Real.log (yt / 2) = Real.log (ys / 2) - 1 / 2 * Real.log p := by
          rw [← hsp2, Real.log_pow, hyt, show ys / sp / 2 = ys / 2 / sp by ring,
            Real.log_div (by positivity) hsp0.ne']
          push_cast; ring
        linarith
      rw [if_pos hKx, mul_one, hg, hM, Real.exp_add]
      dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have c1 : Real.exp (p * nn β ρ ν x y) ≤ Real.exp (p * (n0 + p * σ * T + 1)) := by
        apply Real.exp_le_exp.2
        gcongr; linarith
      calc _ ≤ Real.exp (p * nn β ρ ν x y) * 1 * 1 := by
            gcongr
            · exact th_nonneg _ _
            · exact th_le_one _ _
            · exact th_le_one _ _
        _ ≤ _ := by linarith
  · intro S _ hS _
    exact mul_le_mul_of_nonneg_left (measureReal_mono hS) hM0.le

lemma asym {Lf : ℝ → ℝ} {c1 c2 S q e J : ℝ} (hS : 0 < S) (hq : 0 < q) (he : 0 < e) (hJ : 0 ≤ J)
    (hc1 : J * (q * √q) = c1) (hc2 : c2 = 1 / 2 * S * q ^ 2)
    (hA : ∃ C, ∀ᶠ s : ℝ in atTop, c2 * (s ^ 4) ^ 2 + c1 * s ^ 6 - C * s ^ 4 ≤ Lf (s ^ 4))
    (hB : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ C, ∀ᶠ s : ℝ in atTop,
      Lf (s ^ 4) ≤ 1 / 2 * S * (q * s ^ 4 + e * s) ^ 2
        + (1 + 2 * η) * J * ((q * s ^ 4 + e * s) * √(q * s ^ 4 + e * s)) + C * (q * s ^ 4 + e * s)) :
    (fun k : ℝ => Lf k - (c2 * k ^ 2 + c1 * k ^ (3 / 2 : ℝ))) =o[atTop]
      fun k : ℝ => k ^ (3 / 2 : ℝ) := by
  have hc10 : 0 ≤ c1 := by rw [← hc1]; positivity
  -- transfer to `k = s ^ 4`
  suffices h : ∀ c : ℝ, 0 < c → ∀ᶠ s : ℝ in atTop,
      |Lf (s ^ 4) - (c2 * (s ^ 4) ^ 2 + c1 * s ^ 6)| ≤ c * s ^ 6 by
    rw [isLittleO_iff]
    intro c hc
    have hs : Tendsto (fun k : ℝ => √(√k)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
    filter_upwards [hs.eventually (h c hc), eventually_gt_atTop 0] with k hk hk0
    have e4 : √(√k) ^ 4 = k := by
      rw [show √(√k) ^ 4 = (√(√k) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hk0.le]
    have e6 : √(√k) ^ 6 = k ^ (3 / 2 : ℝ) := by
      have hs0 : 0 ≤ √(√k) := Real.sqrt_nonneg _
      calc √(√k) ^ 6 = √(√k) ^ ((4 : ℝ) * (3 / 2)) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = (√(√k) ^ (4 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_mul hs0 _ _
        _ = _ := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, e4]
    rw [e4, e6] at hk
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hk
  intro c hc
  obtain ⟨Ca, hCa⟩ := hA
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 2 * η * c1 ≤ c / 4 := by
    refine ⟨min (1 / 2) (c / (8 * (c1 + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (c / (8 * (c1 + 1))) ≤ c / (8 * (c1 + 1)) := min_le_right _ _
    have h2 : c / (8 * (c1 + 1)) * c1 ≤ c / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 hc10
    linarith
  obtain ⟨Cb, hCb⟩ := hB η hη0 hη1
  have lim : Tendsto (fun s : ℝ => J * ((q + e / s ^ 3) * √(q + e / s ^ 3))) atTop (𝓝 c1) := by
    have h1 : Tendsto (fun s : ℝ => q + e / s ^ 3) atTop (𝓝 q) := by
      have := (tendsto_const_nhds (x := e)).div_atTop (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num))
      simpa using this.const_add q
    rw [← hc1]
    exact (h1.mul h1.sqrt).const_mul J
  obtain ⟨Cd, hCd⟩ : ∃ x, x = S * q * e + 1 / 2 * S * e ^ 2 + |Cb| * (q + e) := ⟨_, rfl⟩
  filter_upwards [hCa, hCb, lim.eventually_le_const (show c1 < c1 + c / 8 by linarith),
    eventually_ge_atTop 1, eventually_ge_atTop (|Ca| / c), eventually_ge_atTop (2 * Cd / c)]
    with s h1 h2 h3 h4 h5 h6
  have hs0 : 0 < s := by linarith
  rw [div_le_iff₀ hc] at h5 h6
  have p6 : 0 ≤ s ^ 6 := by positivity
  rw [abs_le]
  constructor
  · have k1 : Ca * s ^ 4 ≤ c * s ^ 6 := by
      have a1 : Ca ≤ s * c := (le_abs_self _).trans h5
      calc Ca * s ^ 4 ≤ s * c * s ^ 4 := by gcongr
        _ = c * s ^ 5 := by ring
        _ ≤ c * s ^ 6 := by gcongr <;> norm_num [h4]
    linarith
  · have hp : q * s ^ 4 + e * s = s ^ 4 * (q + e / s ^ 3) := by field_simp
    have hsq : √(q * s ^ 4 + e * s) = s ^ 2 * √(q + e / s ^ 3) := by
      rw [hp, Real.sqrt_mul (by positivity), show s ^ 4 = (s ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have k1 : J * ((q * s ^ 4 + e * s) * √(q * s ^ 4 + e * s)) ≤ (c1 + c / 8) * s ^ 6 := by
      rw [hsq, hp]
      calc _ = J * ((q + e / s ^ 3) * √(q + e / s ^ 3)) * s ^ 6 := by ring
        _ ≤ _ := by gcongr
    have k2 : (1 + 2 * η) * J * ((q * s ^ 4 + e * s) * √(q * s ^ 4 + e * s))
        ≤ (c1 + c / 2) * s ^ 6 := by
      calc _ = (1 + 2 * η) * (J * ((q * s ^ 4 + e * s) * √(q * s ^ 4 + e * s))) := by ring
        _ ≤ (1 + 2 * η) * ((c1 + c / 8) * s ^ 6) := by gcongr
        _ = ((1 + 2 * η) * (c1 + c / 8)) * s ^ 6 := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ p6
          have := mul_le_mul_of_nonneg_right hη1 hc.le
          linarith
    have s14 : s ≤ s ^ 5 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 5 := pow_le_pow_right₀ h4 (by norm_num)
    have s25 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ h4 (by norm_num)
    have s45 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ h4 (by norm_num)
    have k3 : 1 / 2 * S * (q * s ^ 4 + e * s) ^ 2 ≤ c2 * (s ^ 4) ^ 2
        + (S * q * e + 1 / 2 * S * e ^ 2) * s ^ 5 := by
      have := mul_le_mul_of_nonneg_left s25 (by positivity : 0 ≤ 1 / 2 * S * e ^ 2)
      rw [hc2]; linarith
    have k4 : Cb * (q * s ^ 4 + e * s) ≤ |Cb| * (q + e) * s ^ 5 := by
      have a1 : q * s ^ 4 + e * s ≤ (q + e) * s ^ 5 := by
        have := mul_le_mul_of_nonneg_left s45 hq.le
        have := mul_le_mul_of_nonneg_left s14 he.le
        linarith
      calc _ ≤ |Cb| * (q * s ^ 4 + e * s) := by gcongr; exact le_abs_self _
        _ ≤ |Cb| * ((q + e) * s ^ 5) := by gcongr
        _ = _ := by ring
    have k5 : Cd * s ^ 5 ≤ c / 2 * s ^ 6 := by
      have := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ s ^ 5)
      linarith
    rw [hCd] at k5
    linarith

lemma log_XX {β f₀ k : ℝ} (hβ1 : β < 1) (hf₀ : 0 < f₀) :
    Real.log (XX β (f₀ * Real.exp k))
      = (1 - β) * k + ((1 - β) * Real.log f₀ - Real.log (1 - β)) := by
  have h : 0 < 1 - β := by linarith
  have h1 := Real.exp_pos k
  unfold XX
  rw [Real.log_div (by positivity) h.ne', Real.log_rpow (by positivity),
    Real.log_mul hf₀.ne' h1.ne', Real.log_exp]
  ring

lemma coeff {β ρ ν T b σ ys q : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ0 : ρ < 0) (hρ2 : 0 < 1 - ρ ^ 2)
    (hν : 0 < ν) (hT : 0 < T) (hb : b = β / (2 * (1 - β))) (hσ : σ = ν ^ 2 * (1 - ρ ^ 2))
    (hys : 0 < ys) (hbys : b = σ * ys ^ 2) (hq : q = (1 - β) / (σ * T)) :
    2 * (-ρ) * ν * σ * ys * T * (q * √q)
      = √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √T) := by
  have h : 0 < 1 - β := by linarith
  have hr : 0 < -ρ := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hys2 : ys ^ 2 = β / (2 * (1 - β)) / σ := by
    rw [← hb, hbys]; field_simp
  rw [abs_of_neg hρ0]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  have e1 : (2 * (-ρ) * ν * σ * ys * T * (q * √q)) ^ 2
      = 4 * (-ρ) ^ 2 * ν ^ 2 * σ ^ 2 * ys ^ 2 * T ^ 2 * (q ^ 2 * √q ^ 2) := by ring
  have e2 : (√(2 * β) * (1 - β) * -ρ / (ν * (1 - ρ ^ 2) * √T)) ^ 2
      = √(2 * β) ^ 2 * (1 - β) ^ 2 * (-ρ) ^ 2 / (ν ^ 2 * (1 - ρ ^ 2) ^ 2 * √T ^ 2) := by
    rw [div_pow]; ring
  rw [e1, e2, Real.sq_sqrt hq0.le, Real.sq_sqrt (by positivity), Real.sq_sqrt hT.le, hys2, hq, hσ]
  field_simp
  ring

end OMA.Aux

open OMA.Aux in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_finance_sabr_right_wing_correction.main := by
  intro Ω mΩ P _ 𝓕 W Z F a β ρ ν f₀ a₀ T hβ' hρ' hν hT hf₀ ha₀ hsol
  obtain ⟨hβ, hβ1⟩ := hβ'
  obtain ⟨hρ1, hρ0⟩ := hρ'
  have h1β : 0 < 1 - β := by linarith
  have hr : 0 < -ρ := by linarith
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨b, hb⟩ : ∃ b, b = β / (2 * (1 - β)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ν ^ 2 * (1 - ρ ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨ys, hys⟩ : ∃ ys, ys = √(b / σ) := ⟨_, rfl⟩
  have hys0 : 0 < ys := by rw [hys]; positivity
  have hbys : b = σ * ys ^ 2 := by rw [hys, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - β) / (σ * T) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqS : q * (σ * T) = 1 - β := by rw [hq]; field_simp
  obtain ⟨n0, hn0⟩ : ∃ x, x = nn β ρ ν f₀ a₀ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ x, x = (1 - β) * Real.log f₀ - Real.log (1 - β) := ⟨_, rfl⟩
  have hc1 := coeff hβ hβ1 hρ0 hρ2 hν hT' hb hσ hys0 hbys hq
  have hc2 : (1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) = 1 / 2 * (σ * T) * q ^ 2 := by
    rw [hq, hσ]; field_simp
  have he : 0 < 1 / (σ * T) := by positivity
  -- the shifted exponent
  have hpe : ∀ s : ℝ, (q * s ^ 4 + 1 / (σ * T) * s) * σ * T = (1 - β) * s ^ 4 + s := by
    intro s
    have : 1 / (σ * T) * (σ * T) = 1 := by field_simp
    linear_combination s ^ 4 * hqS + s * this
  have hptop : Tendsto (fun s : ℝ => q * s ^ 4 + 1 / (σ * T) * s) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hq0).atTop_add_atTop
      (tendsto_id.const_mul_atTop he)
  have hysp : Tendsto (fun s : ℝ => ys / √(q * s ^ 4 + 1 / (σ * T) * s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hptop)
  have hy0 : 0 < yy β f₀ a₀ := div_pos (XX_pos hβ1 hf₀) ha₀
  -- lower bound for the probability
  have LB : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ C, ∀ᶠ s : ℝ in atTop,
      0 < P.real {ω | f₀ * Real.exp (s ^ 4) ≤ F T ω} ∧
      -Real.log (P.real {ω | f₀ * Real.exp (s ^ 4) ≤ F T ω})
        ≤ 1 / 2 * (σ * T) * (q * s ^ 4 + 1 / (σ * T) * s) ^ 2
        + (1 + 2 * η) * (2 * (-ρ) * ν * σ * ys * T) * ((q * s ^ 4 + 1 / (σ * T) * s)
          * √(q * s ^ 4 + 1 / (σ * T) * s)) + C * (q * s ^ 4 + 1 / (σ * T) * s) := by
    intro η hη hη2
    obtain ⟨C, c0, h⟩ := lower_bound hβ hβ1 hρ0 hρ1 hν hf₀ ha₀ hsol (T := T) hη hη2 hb hσ hys0 hbys
    refine ⟨C, ?_⟩
    have hlog : ∀ᶠ s : ℝ in atTop, Real.log s ≤ 1 / 4 * s := by
      have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num)
      filter_upwards [this, eventually_ge_atTop 1] with s h1 h2
      rw [Real.norm_of_nonneg (Real.log_nonneg h2), id, Real.norm_of_nonneg (by linarith)] at h1
      exact h1
    filter_upwards [hptop.eventually_ge_atTop 1, hysp.eventually_le_const hy0,
      hysp.eventually_le_const one_pos, hlog, eventually_ge_atTop 1,
      eventually_ge_atTop (2 * (c' - c0 + 1 / 2 * Real.log (q + 1 / (σ * T))))] with s h1 h2 h3 h4 h5 h6
    have hs0 : 0 < s := by linarith
    have hK : 0 < f₀ * Real.exp (s ^ 4) := by positivity
    obtain ⟨r1, r2⟩ := h _ _ h1 h2 h3 hK (by
      rw [log_XX hβ1 hf₀, ← hc', hpe]
      have a1 : q * s ^ 4 + 1 / (σ * T) * s ≤ (q + 1 / (σ * T)) * s ^ 4 := by
        have : s ≤ s ^ 4 := by
          calc s = s ^ 1 := (pow_one s).symm
            _ ≤ s ^ 4 := pow_le_pow_right₀ h5 (by norm_num)
        have := mul_le_mul_of_nonneg_left this he.le
        linarith
      have a2 := Real.log_le_log (by linarith) a1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at a2
      push_cast at a2
      linarith)
    exact ⟨r1, r2.trans (le_of_eq (by ring))⟩
  refine asym (Lf := fun k => -Real.log (P.real {ω | f₀ * Real.exp k ≤ F T ω}))
    (S := σ * T) (q := q) (e := 1 / (σ * T)) (J := 2 * (-ρ) * ν * σ * ys * T)
    (by positivity) hq0 he (by positivity) hc1 hc2 ?_ ?_
  · obtain ⟨_, hpos⟩ := LB (1 / 2) (by norm_num) le_rfl
    refine ⟨(4 * ρ ^ 2 * ν ^ 2 * b * T + n0 - c' - Real.log ν) * q, ?_⟩
    filter_upwards [hpos, eventually_gt_atTop 0] with s hP hs0
    have hK : 0 < f₀ * Real.exp (s ^ 4) := by positivity
    obtain ⟨p, hp⟩ : ∃ p, p = q * s ^ 4 := ⟨_, rfl⟩
    have hp0 : 0 < p := by rw [hp]; positivity
    have U := upper_bound hβ hβ1 hρ0 hρ1 hν hf₀ ha₀ hsol (T := T) hK hp0
      (by rw [← hb]; exact rate_upper hβ hβ1 hρ0 hρ1 hν hp0 hb rfl rfl)
    have V := Real.log_le_log (mul_pos (Real.exp_pos _) hP.1) U
    rw [Real.log_mul (Real.exp_pos _).ne' hP.1.ne', Real.log_exp, Real.log_exp,
      Real.log_mul hν.ne' (XX_pos hβ1 hK).ne', log_XX hβ1 hf₀, ← hc', ← hn0, ← hσ] at V
    have hkm : -ρ * ν * √(2 * p * b) * √(1 / 2 * σ * p ^ 2) = -ρ * ν * σ * ys * (p * √p) := by
      have e1 : √(2 * p * b) * √(1 / 2 * σ * p ^ 2) = σ * ys * (p * √p) := by
        rw [← Real.sqrt_mul (by positivity), show 2 * p * b * (1 / 2 * σ * p ^ 2)
          = (σ * ys * p) ^ 2 * p by rw [hbys]; ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring
      linear_combination (-ρ * ν) * e1
    have hk2 : (-ρ * ν * √(2 * p * b)) ^ 2 = 2 * ρ ^ 2 * ν ^ 2 * b * p := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq : √p = √q * s ^ 2 := by
      rw [hp, Real.sqrt_mul hq0.le, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hJ : 2 * (-ρ * ν * σ * ys * (p * √p)) * T
        = √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √(T : ℝ)) * s ^ 6 := by
      rw [← hc1, hsq, hp]; ring
    have hmain : p * ((1 - β) * s ^ 4) - 1 / 2 * σ * p ^ 2 * T
        = (1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) * (s ^ 4) ^ 2 := by
      rw [hc2, hp, ← hqS]; ring
    rw [show 2 * (-ρ * ν * √(2 * p * b)) * √(1 / 2 * σ * p ^ 2)
      = 2 * (-ρ * ν * √(2 * p * b) * √(1 / 2 * σ * p ^ 2)) by ring, hkm, hk2] at V
    rw [← hmain, ← hJ]
    have hpC : (4 * ρ ^ 2 * ν ^ 2 * b * T + n0 - c' - Real.log ν) * q * s ^ 4
        = (4 * ρ ^ 2 * ν ^ 2 * b * T + n0 - c' - Real.log ν) * p := by rw [hp]; ring
    rw [hpC]
    linarith
  · intro η hη hη2
    obtain ⟨C, h⟩ := LB η hη hη2
    exact ⟨C, h.mono fun s hs => hs.2⟩

