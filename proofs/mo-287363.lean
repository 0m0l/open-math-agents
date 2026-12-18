import OMAStatements.S_mo_287363

open MeasureTheory Filter
open scoped BigOperators

namespace VectorAzuma

lemma cosh_bound (b : ℝ) (hb : 0 ≤ b) : Real.cosh b ≤ Real.exp (b^2/2) := by
  have hd (x : ℝ) : HasDerivAt (fun x => x * Real.cosh x - Real.sinh x)
      (x * Real.sinh x) x := by
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x) using 1 <;>
      first | rfl | (simp only [id]; ring)
  have hg := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (show ContinuousOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) by fun_prop)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x).deriv]
      have hx' : 0 ≤ x := le_of_lt (by simpa using hx)
      exact mul_nonneg hx' (Real.sinh_nonneg_iff.mpr hx'))
  have he (x : ℝ) : HasDerivAt (fun x => Real.cosh x * Real.exp (-(x^2/2)))
      (-(x * Real.cosh x - Real.sinh x) * Real.exp (-(x^2/2))) x := by
    have haux : HasDerivAt (fun x : ℝ => -(x^2/2)) (-x) x := by
      convert (((hasDerivAt_id x).pow 2).div_const 2).neg using 1 <;>
        first | rfl | (simp only [id]; ring)
    convert (Real.hasDerivAt_cosh x).mul haux.exp using 1 <;> first | rfl | ring
  have hf := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (show ContinuousOn (fun x : ℝ => Real.cosh x * Real.exp (-(x^2/2))) (Set.Ici 0) by fun_prop)
    (fun x _ => (he x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(he x).deriv]
      have hx' : 0 ≤ x := le_of_lt (by simpa using hx)
      have hp : 0 ≤ x * Real.cosh x - Real.sinh x := by
        simpa using hg (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx' hx'
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (Real.exp_pos _).le)
  have hh := hf (show (0 : ℝ) ∈ Set.Ici 0 by simp) hb hb
  rw [← le_div_iff₀ (Real.exp_pos (-(b^2/2)))] at hh
  simpa [Real.exp_neg] using hh

lemma chord (z b : ℝ) (hb : 0 ≤ b) (hz : |z| ≤ b) :
    Real.exp z ≤ Real.exp (b^2/2) + (Real.sinh b / b) * z := by
  rcases hb.eq_or_lt with he | hp
  · have hz' : z = 0 := abs_eq_zero.mp (le_antisymm (hz.trans he.ge) (abs_nonneg z))
    simp [← he, hz']
  have hh : |z / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa)
  have h := Real.exp_mul_le_cosh_add_mul_sinh hh b
  rw [div_mul_cancel₀ _ hp.ne'] at h
  apply h.trans
  rw [show z / b * Real.sinh b = Real.sinh b / b * z by ring]
  exact add_le_add (cosh_bound b hp.le) le_rfl

section
variable {E : Type*} [NormedAddCommGroup E]

noncomputable def q (x : E) : ℝ := Real.sqrt (1 + ‖x‖^2)

noncomputable def w (x : E) : ℝ := Real.exp (q x)

lemma q_pos (x : E) : 0 < q x := by unfold q; positivity

lemma q_norm (x : E) : ‖x‖ ≤ q x := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  unfold q
  nlinarith [Real.sqrt_nonneg (1 + ‖x‖^2), norm_nonneg x]

lemma w_pos (x : E) : 0 < w x := Real.exp_pos _

lemma w_bound {x : E} {K : ℝ} (h : ‖x‖ ≤ K) : w x ≤ Real.exp (Real.sqrt (1 + K^2)) :=
  Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x]))

lemma q_cont : Continuous (q : E → ℝ) := by unfold q; fun_prop

lemma w_cont : Continuous (w : E → ℝ) := Real.continuous_exp.comp q_cont

variable [InnerProductSpace ℝ E]

lemma q_diff (x y : E) (b : ℝ) (hb : ‖y‖ ≤ b) :
    q (x+y) ≤ q x + inner ℝ ((q x)⁻¹ • x) y + b^2/2 := by
  have hq (v : E) : q v ^ 2 = 1 + ‖v‖^2 := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ q x := by nlinarith [hq x, (q_pos x).le, sq_nonneg ‖x‖]
  have h2 := norm_add_sq_real x y
  have h3 : 2 * q x * (q (x+y) - q x) ≤ 2 * inner ℝ x y + b^2 := by
    nlinarith [hq (x+y), hq x, sq_nonneg (q (x+y) - q x), norm_nonneg y]
  rw [real_inner_smul_left]
  have hp := q_pos x
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2 * q x by positivity))
  calc
    2 * q x * q (x+y) ≤ 2 * q x * q x + 2 * inner ℝ x y + b^2 := by linarith
    _ ≤ 2 * q x * (q x + (q x)⁻¹ * inner ℝ x y + b^2/2) := by
      have hh := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg b)
      field_simp [hp.ne']
      nlinarith [mul_nonneg hh hp.le]

lemma q_unit (x : E) : ‖(q x)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (q_pos x)), inv_mul_eq_div]
  exact (div_le_one (q_pos x)).mpr (q_norm x)

end

section
variable {E : Type*} [NormedAddCommGroup E]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma w_int {X : Ω → E} (hX : AEStronglyMeasurable X P) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K) : Integrable (fun ω => w (X ω)) P := by
  apply Integrable.of_bound (w_cont.comp_aestronglyMeasurable hX) (Real.exp (Real.sqrt (1 + K^2)))
  filter_upwards [hK] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (w_pos _)]
  exact w_bound hω

variable [InnerProductSpace ℝ E] [CompleteSpace E]

lemma step {k : MeasurableSpace Ω} (hk : k ≤ m) {X Y : Ω → E} (hx : StronglyMeasurable[k] X)
    (hy : Integrable Y P) (hzero : P[Y | k] =ᵐ[P] 0)
    {K b : ℝ} (hK : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K) (hb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ b) :
    (∫ ω, w (X ω + Y ω) ∂P) ≤ Real.exp (b^2) * ∫ ω, w (X ω) ∂P := by
  let U : Ω → E := fun ω => w (X ω) • ((q (X ω))⁻¹ • X ω)
  have hU : StronglyMeasurable[k] U := by
    have hcont : Continuous (fun x : E => w x • ((q x)⁻¹ • x)) :=
      w_cont.smul ((q_cont.inv₀ (fun x => (q_pos x).ne')).smul continuous_id)
    exact hcont.comp_stronglyMeasurable hx
  have hI : Integrable (fun ω => inner ℝ (U ω) (Y ω)) P := by
    apply Integrable.of_bound ((hU.mono hk).aestronglyMeasurable.inner hy.aestronglyMeasurable)
      (Real.exp (Real.sqrt (1 + K^2)) * b)
    filter_upwards [hK, hb] with ω h1 h2
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ h2 (norm_nonneg _) (by positivity))
    calc
      ‖U ω‖ ≤ w (X ω) := by
        dsimp only [U]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (w_pos _)]
        exact mul_le_of_le_one_right (w_pos _).le (q_unit _)
      _ ≤ _ := w_bound h1
  have hI0 : (∫ ω, inner ℝ (U ω) (Y ω) ∂P) = 0 := by
    let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have happ (x y : E) : L x y = inner ℝ x y := rfl
    have hJ : Integrable (fun ω => L (U ω) (Y ω)) P := by simpa only [happ] using hI
    have hc := condExp_bilin_of_stronglyMeasurable_left (m := k) L hU hJ hy
    simp only [happ] at hc
    have hh : P[(fun ω => inner ℝ (U ω) (Y ω)) | k] =ᵐ[P] (0 : Ω → ℝ) := by
      refine hc.trans ?_
      filter_upwards [hzero] with ω hω
      simp [hω]
    rw [← integral_condExp (μ := P) (f := fun ω => inner ℝ (U ω) (Y ω)) hk]
    simpa using integral_congr_ae hh
  have hL : Integrable (fun ω => w (X ω + Y ω)) P := by
    apply w_int ((hx.mono hk).aestronglyMeasurable.add hy.aestronglyMeasurable) (K := K+b)
    filter_upwards [hK, hb] with ω h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hR := w_int (P := P) (hx.mono hk).aestronglyMeasurable hK
  let D := Real.exp (b^2/2) * (Real.sinh b / b)
  have hR' := (hR.const_mul (Real.exp (b^2))).add (hI.const_mul D)
  calc
    _ ≤ ∫ ω, Real.exp (b^2) * w (X ω) + D * inner ℝ (U ω) (Y ω) ∂P := by
      apply integral_mono_ae hL hR'
      filter_upwards [hb] with ω hω
      let z := inner ℝ ((q (X ω))⁻¹ • X ω) (Y ω)
      have hz : |z| ≤ b := (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (q_unit _)).trans hω)
      calc
        _ ≤ Real.exp (q (X ω) + z + b^2/2) := Real.exp_le_exp.mpr (q_diff _ _ _ hω)
        _ = (Real.exp (b^2/2) * w (X ω)) * Real.exp z := by simp only [w, Real.exp_add]; ring
        _ ≤ (Real.exp (b^2/2) * w (X ω)) * (Real.exp (b^2/2) + (Real.sinh b / b) * z) :=
          mul_le_mul_of_nonneg_left (chord _ _ ((norm_nonneg _).trans hω) hz) (by unfold w; positivity)
        _ = _ := by
          have hh : Real.exp (b^2/2) * Real.exp (b^2/2) = Real.exp (b^2) := by rw [← Real.exp_add]; congr 1; ring
          rw [← hh]
          change _ = _ + D * inner ℝ (w (X ω) • ((q (X ω))⁻¹ • X ω)) (Y ω)
          rw [real_inner_smul_left]
          change _ * (_ + _ * z) = _ + _ * (_ * z)
          dsimp only [D]
          ring
    _ = _ := by
      rw [integral_add (hR.const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul, hI0, mul_zero, add_zero]

end
end VectorAzuma

open VectorAzuma in
set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_287363.main := by
  classical
  refine ⟨Real.exp 1, Real.exp_pos _, ?_⟩
  intro Ω m P hP d N F ε B h t ht
  let S : ℝ := ∑ i ∈ Finset.range N, B i ^ 2
  let A : Set Ω := {ω | t ≤ ‖∑ i ∈ Finset.range N, ε i ω‖}
  change P.real A ≤ Real.exp 1 * Real.exp (-(t^2)/(4*S))
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (B i)
  rcases hS₀.eq_or_lt with hzero | hS
  · rw [← hzero, mul_zero, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := P)).trans (Real.one_le_exp (by norm_num))
  let a := t / (2*S)
  have ha : 0 < a := by dsimp [a]; positivity
  let X (k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, a • ε i ω
  let V (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (a * B i)^2
  have hX (k : ℕ) (hk : k ≤ N) : StronglyMeasurable[F k] (X k) := by
    have hH := Finset.stronglyMeasurable_sum (m := F k) (f := fun i ω => a • ε i ω) (Finset.range k) (by
      intro i hi'
      have hh := Finset.mem_range.mp hi'
      exact (((h i (by omega)).1).mono (F.mono (show i + 1 ≤ k by omega))).const_smul a)
    convert hH using 1
    ext ω
    simp [X, Finset.sum_apply]
  have hYb (i : ℕ) (hi : i < N) : ∀ᵐ ω ∂P, ‖a • ε i ω‖ ≤ a * B i := by
    filter_upwards [(h i hi).2.2.2] with ω hω
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ha] using mul_le_mul_of_nonneg_left hω ha.le
  have hXb (k : ℕ) (hk : k ≤ N) : ∀ᵐ ω ∂P, ‖X k ω‖ ≤ ∑ i ∈ Finset.range k, a * B i := by
    induction k with
    | zero => simp [X]
    | succ k ih =>
      filter_upwards [ih (by omega), hYb k (by omega)] with ω h1 h2
      simp only [X, Finset.sum_range_succ] at h1 ⊢
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hYc (i : ℕ) (hi : i < N) : P[(fun ω => a • ε i ω) | F i] =ᵐ[P] 0 := by
    refine (condExp_smul a (ε i) (F i)).trans ?_
    filter_upwards [(h i hi).2.2.1] with ω hω
    simp [Pi.smul_apply, hω]
  have hVN : V N = a^2 * S := by
    simp [V, S, mul_pow, Finset.mul_sum]
  have hXN (ω : Ω) : X N ω = a • ∑ i ∈ Finset.range N, ε i ω := by
    simp [X, Finset.smul_sum]
  have hM : ∀ k : ℕ, k ≤ N → (∫ ω, w (X k ω) ∂P) ≤ Real.exp (1 + V k) := by
    intro k hk
    induction k with
    | zero => simp [X, V, w, q]
    | succ k ih =>
      have hkn : k < N := by omega
      have hXs (ω : Ω) : X (k+1) ω = X k ω + a • ε k ω := Finset.sum_range_succ _ _
      have hVs : V (k+1) = V k + (a * B k)^2 := Finset.sum_range_succ _ _
      rw [hVs]
      simp only [hXs]
      calc
        _ ≤ Real.exp ((a * B k)^2) * (∫ ω, w (X k ω) ∂P) :=
          VectorAzuma.step (F.le k) (hX k (by omega)) (Integrable.smul a (h k hkn).2.1)
            (hYc k hkn) (hXb k (by omega)) (hYb k hkn)
        _ ≤ Real.exp ((a * B k)^2) * Real.exp (1 + V k) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hInt := w_int (P := P) (((hX N le_rfl).mono (F.le _)).aestronglyMeasurable) (hXb N le_rfl)
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun ω => (w_pos (X N ω)).le)) hInt (Real.exp (a*t))
  have hSub : A ⊆ {ω | Real.exp (a*t) ≤ w (X N ω)} := by
    intro ω hω
    change t ≤ ‖∑ i ∈ Finset.range N, ε i ω‖ at hω
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left hω ha.le).trans ?_
    rw [← abs_of_pos ha, ← Real.norm_eq_abs, ← norm_smul, ← hXN ω]
    exact q_norm _
  have hProd := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hSub)
    (Real.exp_pos _).le).trans (hMark.trans (hM N le_rfl))
  apply (le_of_mul_le_mul_left ?_ (Real.exp_pos (a*t)))
  refine hProd.trans_eq ?_
  rw [hVN, ← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp [a]
  field_simp [hS.ne'] <;> ring
