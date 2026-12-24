import OMAStatements.S_mo_495502
import Mathlib
open MeasureTheory Filter Topology Set
namespace OMA_H_O
noncomputable def Ph (u : ℝ) : ℝ := ∫ s in (0:ℝ)..u, Real.exp (-1 * s ^ 2)
lemma Ph_d (u : ℝ) : HasDerivAt Ph (Real.exp (-1 * u ^ 2)) u := by
  have hc : Continuous (fun s : ℝ => Real.exp (-1 * s ^ 2)) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
lemma Ph_top : Tendsto Ph atTop (𝓝 (√Real.pi / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0
    ((integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn) tendsto_id
  rw [integral_gaussian_Ioi] at h
  rw [div_one] at h
  exact h
lemma Ph_neg (u : ℝ) : Ph (-u) = - Ph u := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := u) (fun s : ℝ => Real.exp (-1 * s ^ 2))
  simp only [neg_sq, neg_zero] at h
  unfold Ph
  rw [h, intervalIntegral.integral_symm]
lemma Ph_bot : Tendsto Ph atBot (𝓝 (-(√Real.pi / 2))) := by
  have h := (Ph_top.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun u => ?_
  simp [Ph_neg]
noncomputable def W (m b t : ℝ) : ℝ := Real.exp (-m * b) * Ph (m * √t - b / 2 * (√t)⁻¹)
lemma W_d (m b t : ℝ) (ht : 0 < t) : HasDerivAt (W m b)
    (Real.exp (-(b ^ 2) / (4 * t) - m ^ 2 * t) * (m / (2 * √t) + b / (4 * t * √t))) t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h1 := Real.hasDerivAt_sqrt ht.ne'
  have h2 := (h1.const_mul m).sub ((h1.inv hs.ne').const_mul (b / 2))
  have h3 := ((Ph_d (m * √t - b / 2 * (√t)⁻¹)).comp t h2).const_mul (Real.exp (-m * b))
  refine h3.congr_deriv ?_
  have e : Real.exp (-(b ^ 2) / (4 * t) - m ^ 2 * t) =
      Real.exp (-m * b) * Real.exp (-1 * (m * √t - b / 2 * (√t)⁻¹) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have ht2 : t = √t ^ 2 := (Real.sq_sqrt ht.le).symm
    generalize √t = s at *
    subst ht2
    field_simp
    ring
  rw [e]
  have ht2 : t = √t ^ 2 := (Real.sq_sqrt ht.le).symm
  generalize Real.exp (-1 * (m * √t - b / 2 * (√t)⁻¹) ^ 2) = E
  generalize √t = s at *
  subst ht2
  field_simp
  ring
lemma sq0 : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.2 ht
lemma W_inf (m b : ℝ) (hm : 0 < m) : Tendsto (W m b) atTop (𝓝 (Real.exp (-m * b) * (√Real.pi / 2))) := by
  refine (Ph_top.comp ?_).const_mul _
  have h1 := Real.tendsto_sqrt_atTop.const_mul_atTop hm
  have h2 := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (-(b/2))
  refine (h1.atTop_add h2).congr fun t => ?_
  simp only [Function.comp]
  ring
lemma arg0 (m : ℝ) : Tendsto (fun t : ℝ => m * √t) (𝓝[>] 0) (𝓝 (m * 0)) :=
  (sq0.mono_right nhdsWithin_le_nhds).const_mul m
lemma W_zp (m b : ℝ) (hb : 0 < b) : Tendsto (W m b) (𝓝[>] 0) (𝓝 (Real.exp (-m * b) * (-(√Real.pi / 2)))) := by
  refine (Ph_bot.comp ?_).const_mul _
  have h2 := (tendsto_inv_nhdsGT_zero.comp sq0).const_mul_atTop_of_neg (show -(b/2) < 0 by linarith)
  refine ((arg0 m).add_atBot h2).congr fun t => ?_
  simp only [Function.comp]
  ring
lemma W_zn (m b : ℝ) (hb : b < 0) : Tendsto (W m b) (𝓝[>] 0) (𝓝 (Real.exp (-m * b) * (√Real.pi / 2))) := by
  refine (Ph_top.comp ?_).const_mul _
  have h2 := (tendsto_inv_nhdsGT_zero.comp sq0).const_mul_atTop (show 0 < -(b/2) by linarith)
  refine ((arg0 m).add_atTop h2).congr fun t => ?_
  simp only [Function.comp]
  ring
lemma ftc (F f : ℝ → ℝ) (L M : ℝ) (hd : ∀ t, 0 < t → HasDerivAt F (f t) t) (hp : ∀ t, 0 < t → 0 ≤ f t)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 L)) (h1 : Tendsto F atTop (𝓝 M)) : ∫ t in Ioi (0:ℝ), f t = M - L := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (g := Function.update F 0 L) (g' := f) (a := 0) (l := M)
    (by
      rw [continuousWithinAt_update_same]
      simpa using h0)
    (fun t ht => (hd t ht).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds (show (0:ℝ) < t from ht)] with s hs
      exact Function.update_of_ne hs.ne' _ _))
    (fun t ht => hp t ht)
    (h1.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact (Function.update_of_ne hs.ne' _ _).symm))
  simpa using this
lemma I1 (m a : ℝ) (hm : 0 < m) (ha : 0 < a) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(a ^ 2) / (4 * t) - m ^ 2 * t) * (m / √t) = Real.exp (-m * a) * √Real.pi := by
  rw [ftc (fun t => W m a t + W m (-a) t) _ _ _ ?_ ?_ ((W_zp m a ha).add (W_zn m (-a) (by linarith))) ((W_inf m a hm).add (W_inf m (-a) hm))]
  · ring
  · intro t ht
    refine ((W_d m a t ht).add (W_d m (-a) t ht)).congr_deriv ?_
    rw [neg_sq]
    have := Real.sqrt_pos.2 ht
    field_simp
    ring
  · intro t ht
    positivity
lemma I2 (m a : ℝ) (hm : 0 < m) (ha : 0 < a) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(a ^ 2) / (4 * t) - m ^ 2 * t) * (a / (2 * t * √t)) = Real.exp (-m * a) * √Real.pi := by
  rw [ftc (fun t => W m a t - W m (-a) t) _ _ _ ?_ ?_ ((W_zp m a ha).sub (W_zn m (-a) (by linarith))) ((W_inf m a hm).sub (W_inf m (-a) hm))]
  · ring
  · intro t ht
    refine ((W_d m a t ht).sub (W_d m (-a) t ht)).congr_deriv ?_
    rw [neg_sq]
    have := Real.sqrt_pos.2 ht
    field_simp
    ring
  · intro t ht
    positivity
lemma hk (m x t : ℝ) (ht : 0 < t) : OMA.S_mo_495502.heatKernel1D m x t =
    Real.exp (-(|x| ^ 2) / (4 * t) - m ^ 2 * t) / (2 * √Real.pi * √t) := by
  unfold OMA.S_mo_495502.heatKernel1D
  have : (4 * Real.pi * t) ^ (-(1/2:ℝ)) = (2 * √Real.pi * √t)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this, sq_abs]
  ring
lemma P3 (m x : ℝ) (hm : 0 < m) (hx : x ≠ 0) :
      (∫ t in Set.Ioi (0 : ℝ), OMA.S_mo_495502.heatKernel1D m x t) = Real.exp (-m * |x|) / (2 * m) ∧
      (∫ t in Set.Ioi (0 : ℝ), (-x / (2 * t)) * OMA.S_mo_495502.heatKernel1D m x t) =
        -(if 0 < x then (1 : ℝ) else -1) * (Real.exp (-m * |x|) / 2) := by
  have ha := abs_pos.2 hx
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  constructor
  · rw [setIntegral_congr_fun (g := fun t => (1 / (2 * √Real.pi * m)) * (Real.exp (-(|x| ^ 2) / (4 * t) - m ^ 2 * t) * (m / √t))) measurableSet_Ioi, integral_const_mul, I1 m _ hm ha]
    · field_simp
    · intro t ht
      have ht : 0 < t := ht
      have := Real.sqrt_pos.2 ht
      simp only [hk m x t ht]
      field_simp
  · rw [setIntegral_congr_fun (g := fun t => (-x / |x| / (2 * √Real.pi)) * (Real.exp (-(|x| ^ 2) / (4 * t) - m ^ 2 * t) * (|x| / (2 * t * √t)))) measurableSet_Ioi, integral_const_mul, I2 m _ hm ha]
    · have : (if 0 < x then (1:ℝ) else -1) = x / |x| := by
        split_ifs with h
        · rw [abs_of_pos h, div_self hx]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hx), div_neg, div_self hx]
      rw [this]
      field_simp
    · intro t ht
      have ht : 0 < t := ht
      have := Real.sqrt_pos.2 ht
      simp only [hk m x t ht]
      field_simp
      try ring
lemma ei (l : ℝ) (h : l ≠ 0) : IntegrableOn (fun t : ℝ => Real.exp (-t * l ^ 2)) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 (show 0 < l ^ 2 by positivity)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  congr 1
  ring
lemma ev (l : ℝ) (h : l ≠ 0) : ∫ t in Ioi (0:ℝ), Real.exp (-t * l ^ 2) = (l ^ 2)⁻¹ := by
  have h0 : 0 < l ^ 2 := by positivity
  have := integral_exp_mul_Ioi (show -(l ^ 2) < 0 by linarith) 0
  rw [setIntegral_congr_fun (g := fun t => Real.exp (-(l ^ 2) * t)) measurableSet_Ioi, this]
  · simp
  · intro t _
    simp only
    congr 1
    ring
lemma ent {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i j : Fin n) :
    (U * Matrix.diagonal f * U.transpose) i j = ∑ k, U i k * U j k * f k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring
lemma cj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (h : U.transpose * U = 1) (f g : Fin n → ℝ) :
    (U * Matrix.diagonal f * U.transpose) * (U * Matrix.diagonal g * U.transpose) =
    U * Matrix.diagonal (fun k => f k * g k) * U.transpose := by
  calc _ = U * Matrix.diagonal f * (U.transpose * U) * Matrix.diagonal g * U.transpose := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
lemma intM {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (l c : Fin n → ℝ) (hl : ∀ k, l k ≠ 0) (i j : Fin n) :
    ∫ t in Ioi (0:ℝ), (U * Matrix.diagonal (fun k => c k * Real.exp (-t * l k ^ 2)) * U.transpose) i j =
    (U * Matrix.diagonal (fun k => c k * (l k ^ 2)⁻¹) * U.transpose) i j := by
  simp only [ent]
  rw [integral_finset_sum _ (fun k _ => ((ei (l k) (hl k)).const_mul _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul, ev _ (hl k)]
lemma P1 (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.transpose = D) (hu : IsUnit D.det) :
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
        U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
        D = U * Matrix.diagonal lam * U.transpose ∧
        (∀ k, lam k ≠ 0) ∧
        let H (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
          U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose
        H 0 = 1 ∧
        (∀ (t : ℝ) (i j : Fin n),
          deriv (fun s => H s i j) t = -(D * D * H t) i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), H t i j) = (D * D)⁻¹ i j) ∧
        (∀ i j : Fin n,
          (∫ t in Set.Ioi (0 : ℝ), (D * H t) i j) = D⁻¹ i j) ∧
        D * (D * D)⁻¹ = D⁻¹ := by
  have hH : D.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD
  obtain ⟨U, l, h1, h2, h3⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ), U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ D = U * Matrix.diagonal l * U.transpose := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
    · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    · have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
  have hl : ∀ k, l k ≠ 0 := by
    intro k hk
    apply hu.ne_zero
    rw [h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ k) hk]
    simp
  have hDD : D * D = U * Matrix.diagonal (fun k => l k * l k) * U.transpose := by
    rw [h3, cj U h1]
  have one : U * Matrix.diagonal (fun _ => (1:ℝ)) * U.transpose = 1 := by
    rw [Matrix.diagonal_one, Matrix.mul_one, h2]
  have i1 : D⁻¹ = U * Matrix.diagonal (fun k => l k * (l k ^ 2)⁻¹) * U.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [h3, cj U h1, ← one]
    congr 3
    ext k
    have := hl k
    field_simp
  have i2 : (D * D)⁻¹ = U * Matrix.diagonal (fun k => 1 * (l k ^ 2)⁻¹) * U.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [hDD, cj U h1, ← one]
    congr 3
    ext k
    have := hl k
    field_simp
  refine ⟨U, l, h1, h2, h3, hl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h2
  · intro t i j
    rw [hDD, cj U h1]
    simp only [ent]
    rw [← Finset.sum_neg_distrib]
    refine (HasDerivAt.fun_sum fun k _ => ?_).deriv
    have := ((((hasDerivAt_id t).neg.mul_const (l k ^ 2)).exp).const_mul (U i k * U j k))
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  · intro i j
    rw [i2, ← intM U l (fun _ => 1) hl]
    simp
  · intro i j
    rw [i1, ← intM U l l hl]
    congr 1
    ext t
    conv_lhs => rw [h3, cj U h1]
  · rw [i1, i2]
    conv_lhs => rw [h3, cj U h1]
    simp
lemma gp (m x : ℝ) (hx : 0 < x) : OMA.S_mo_495502.diracGreen1D m x = !![Real.exp (-m * x) / 2, Real.exp (-m * x) / 2; -(Real.exp (-m * x) / 2), -(Real.exp (-m * x) / 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_495502.diracGreen1D, hx, abs_of_pos hx]
lemma gn (m x : ℝ) (hx : x < 0) : OMA.S_mo_495502.diracGreen1D m x = !![Real.exp (m * x) / 2, -(Real.exp (m * x) / 2); Real.exp (m * x) / 2, -(Real.exp (m * x) / 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_495502.diracGreen1D, hx.not_gt, abs_of_neg hx]
lemma de (c x : ℝ) : HasDerivAt (fun y => Real.exp (c * y) / 2) (c * (Real.exp (c * x) / 2)) x := by
  refine ((((hasDerivAt_id x).const_mul c).exp).div_const 2).congr_deriv ?_
  simp
  ring
lemma P4 (m x : ℝ) (hx : x ≠ 0) : OMA.S_mo_495502.diracOp1D m (OMA.S_mo_495502.diracGreen1D m) x = 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have e : ∀ i j, deriv (fun y => OMA.S_mo_495502.diracGreen1D m y i j) x = deriv (fun y => (!![Real.exp (m * y) / 2, -(Real.exp (m * y) / 2); Real.exp (m * y) / 2, -(Real.exp (m * y) / 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) x := by
      intro i j
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [gt_mem_nhds h] with y hy
      rw [gn m y hy]
    unfold OMA.S_mo_495502.diracOp1D
    simp only [e, gn m x h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [(de m x).deriv, (de m x).neg.deriv, (de m x).fun_neg.deriv]
  · have e : ∀ i j, deriv (fun y => OMA.S_mo_495502.diracGreen1D m y i j) x = deriv (fun y => (!![Real.exp (-m * y) / 2, Real.exp (-m * y) / 2; -(Real.exp (-m * y) / 2), -(Real.exp (-m * y) / 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) x := by
      intro i j
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [lt_mem_nhds h] with y hy
      rw [gp m y hy]
    have d1 := (de (-m) x).deriv
    have d2 := (de (-m) x).fun_neg.deriv
    unfold OMA.S_mo_495502.diracOp1D
    simp only [e, gp m x h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp at d1 d2 ⊢ <;> simp [d1, d2]
lemma P4b (m x : ℝ) (hm : 0 < m) (i j : Fin 2) :
        |OMA.S_mo_495502.diracGreen1D m x i j -
          (1 / 2 : ℝ) * ![![1, if 0 < x then 1 else -1],
                          ![-(if 0 < x then 1 else -1), -1]] i j| ≤
        (m / 2) * |x| := by
  have h1 := Real.add_one_le_exp (-m * |x|)
  have h2 : Real.exp (-m * |x|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x])
  unfold OMA.S_mo_495502.diracGreen1D
  generalize Real.exp (-m * |x|) = E at *
  rw [abs_le]
  split_ifs <;> fin_cases i <;> fin_cases j <;> simp <;> constructor <;> nlinarith
lemma P5 (m : ℝ) : Filter.Tendsto (OMA.S_mo_495502.diracGreen1D m) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / 2 : ℝ) • ![![1, 1], ![-1, -1]])) ∧
      Filter.Tendsto (OMA.S_mo_495502.diracGreen1D m) (nhdsWithin 0 (Set.Iio 0))
        (nhds ((1 / 2 : ℝ) • ![![1, -1], ![1, -1]])) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-m * |x|) / 2) := by fun_prop
  have h := hc.tendsto 0
  simp only [abs_zero, mul_zero, Real.exp_zero] at h
  constructor
  · refine ((h.mono_left nhdsWithin_le_nhds).smul_const (![![1, 1], ![-1, -1]] : Fin 2 → Fin 2 → ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    simp [OMA.S_mo_495502.diracGreen1D, hx]
  · refine ((h.mono_left nhdsWithin_le_nhds).smul_const (![![1, -1], ![1, -1]] : Fin 2 → Fin 2 → ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x < 0 := hx
    simp [OMA.S_mo_495502.diracGreen1D, hx.not_gt]
lemma rd (c p s : ℝ) (h : 0 < c + s ^ 2) :
    HasDerivAt (fun s => (√(c + s ^ 2)) ^ p) (p * s * (√(c + s ^ 2)) ^ (p - 2)) s := by
  have hr := Real.sqrt_pos.2 h
  have h1 := ((((hasDerivAt_id s).pow 2).const_add c).sqrt h.ne').rpow_const (p := p) (Or.inl hr.ne')
  refine h1.congr_deriv ?_
  have : (√(c + s ^ 2)) ^ (p - 1) = (√(c + s ^ 2)) ^ (p - 2) * √(c + s ^ 2) := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    ring
  simp only [id, Pi.pow_apply] at *
  rw [this]
  field_simp
  try simp
  try ring
lemma ru {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (s : ℝ) : ∑ k, (Function.update x i s k) ^ 2 =
    (∑ k ∈ Finset.univ.erase i, x k ^ 2) + s ^ 2 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
lemma pg {d : ℕ} (p : ℝ) (y : Fin d → ℝ) (i : Fin d) (h : 0 < ∑ k, y k ^ 2) :
    deriv (fun s : ℝ => (OMA.S_mo_495502.radialNorm (Function.update y i s)) ^ p) (y i) =
    p * y i * (OMA.S_mo_495502.radialNorm y) ^ (p - 2) := by
  unfold OMA.S_mo_495502.radialNorm
  simp only [ru]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h ⊢
  exact (rd _ p (y i) h).deriv
lemma P6 (d : ℕ) (x : Fin d → ℝ) (hd : 3 ≤ d) (hx : x ≠ 0) :
      let G : (Fin d → ℝ) → ℝ := fun y => (OMA.S_mo_495502.radialNorm y) ^ ((2 : ℝ) - (d : ℝ))
      let pG (i : Fin d) (y : Fin d → ℝ) : ℝ :=
        deriv (fun s : ℝ => G (Function.update y i s)) (y i)
      (∀ i : Fin d, pG i x = ((2 : ℝ) - (d : ℝ)) * x i * (OMA.S_mo_495502.radialNorm x) ^ (-(d : ℝ))) ∧
      (∑ i : Fin d, deriv (fun s : ℝ => pG i (Function.update x i s)) (x i)) = 0 ∧
      Real.sqrt (∑ i : Fin d, (pG i x) ^ 2) =
        ((d : ℝ) - 2) * (OMA.S_mo_495502.radialNorm x) ^ ((1 : ℝ) - (d : ℝ)) := by
  intro G pG
  have hS : 0 < ∑ k, x k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    have hk : x k ≠ 0 := hk
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by positivity⟩
  have hp : ∀ (i : Fin d) (y : Fin d → ℝ), 0 < ∑ k, y k ^ 2 → pG i y = ((2 : ℝ) - (d : ℝ)) * y i * (OMA.S_mo_495502.radialNorm y) ^ (-(d : ℝ)) := by
    intro i y hy
    have := pg (2 - (d:ℝ)) y i hy
    rw [show (2 - (d:ℝ)) - 2 = -(d:ℝ) by ring] at this
    exact this
  have hN : 0 < OMA.S_mo_495502.radialNorm x := Real.sqrt_pos.2 hS
  have hN2 : OMA.S_mo_495502.radialNorm x ^ 2 = ∑ k, x k ^ 2 := Real.sq_sqrt hS.le
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨fun i => hp i x hS, ?_, ?_⟩
  · have key : ∀ i, deriv (fun s : ℝ => pG i (Function.update x i s)) (x i) =
        (2 - (d:ℝ)) * (OMA.S_mo_495502.radialNorm x) ^ (-(d:ℝ)) + x i ^ 2 * ((2 - (d:ℝ)) * (-(d:ℝ)) * (OMA.S_mo_495502.radialNorm x) ^ (-(d:ℝ) - 2)) := by
      intro i
      have hS' : 0 < (∑ k ∈ Finset.univ.erase i, x k ^ 2) + x i ^ 2 := by
        rwa [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hc : Continuous (fun s : ℝ => (∑ k ∈ Finset.univ.erase i, x k ^ 2) + s ^ 2) := by fun_prop
      have e : (fun s : ℝ => pG i (Function.update x i s)) =ᶠ[𝓝 (x i)] fun s => ((2 - (d:ℝ)) * s) * (√((∑ k ∈ Finset.univ.erase i, x k ^ 2) + s ^ 2)) ^ (-(d:ℝ)) := by
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hS')] with s hs
        rw [hp i _ (by rw [ru]; exact hs)]
        unfold OMA.S_mo_495502.radialNorm
        rw [ru, Function.update_self]
      rw [e.deriv_eq]
      have h := (((hasDerivAt_id (x i)).const_mul (2 - (d:ℝ))).mul (rd _ (-(d:ℝ)) (x i) hS')).deriv
      have hn : OMA.S_mo_495502.radialNorm x = √((∑ k ∈ Finset.univ.erase i, x k ^ 2) + x i ^ 2) := by
        unfold OMA.S_mo_495502.radialNorm
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [hn]
      refine h.trans ?_
      simp only [id]
      ring
    simp only [key]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hN2]
    have : (OMA.S_mo_495502.radialNorm x) ^ (-(d:ℝ)) = (OMA.S_mo_495502.radialNorm x) ^ (-(d:ℝ) - 2) * OMA.S_mo_495502.radialNorm x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN]
      congr 1
      push_cast
      ring
    rw [this]
    simp
    ring
  · have : ∑ i, (pG i x) ^ 2 = (((d : ℝ) - 2) * (OMA.S_mo_495502.radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) ^ 2 := by
      have e : (OMA.S_mo_495502.radialNorm x) ^ ((1:ℝ) - (d:ℝ)) = (OMA.S_mo_495502.radialNorm x) ^ (-(d:ℝ)) * OMA.S_mo_495502.radialNorm x := by
        rw [← Real.rpow_add_one hN.ne']
        congr 1
        ring
      simp only [hp _ x hS, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hN2, e]
      ring
    rw [this, Real.sqrt_sq]
    have : 0 ≤ (d:ℝ) - 2 := by linarith
    positivity
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_495502.main := by
  refine ⟨OMA_H_O.P1, ?_, OMA_H_O.P3, fun m x hm hx => ⟨OMA_H_O.P4 m x hx, OMA_H_O.P4b m x hm⟩,
    fun m _ => ⟨(OMA_H_O.P5 m).1, (OMA_H_O.P5 m).2, ?_⟩, OMA_H_O.P6⟩
  · intro l hl
    refine ⟨OMA_H_O.ev l hl, ?_⟩
    rw [MeasureTheory.integral_const_mul, OMA_H_O.ev l hl]
    field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
