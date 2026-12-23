import OMAStatements.S_mo_404550
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.MvPolynomial

open Matrix MeasureTheory ProbabilityTheory Filter Real
open scoped Matrix Topology

namespace OMA.S_mo_404550.Aux

lemma tilt_integral (g : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, g x * Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) =
      (Real.sqrt (1 + 2 * c))⁻¹ * ∫ x, g ((Real.sqrt (1 + 2 * c))⁻¹ * x) ∂(gaussianReal 0 1) := by
  set s := (Real.sqrt (1 + 2 * c))⁻¹ with hs
  have h1 : 0 < 1 + 2 * c := by linarith
  have hspos : 0 < s := by positivity
  have hs2 : s ^ 2 * (1 + 2 * c) = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt h1.le]; field_simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  set F : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x • (g x * Real.exp (-c * x ^ 2)) with hF
  have key := MeasureTheory.Measure.integral_comp_mul_left F s
  have : ∫ x, F x = s * ∫ y, F (s * y) := by
    rw [key, abs_inv, abs_of_pos hspos, smul_eq_mul]; field_simp
  rw [this]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [hF, gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have : Real.exp (-(s * y) ^ 2 / 2) * Real.exp (-c * (s * y) ^ 2) = Real.exp (-y ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1
    have : (s*y)^2 = s^2 * y^2 := by ring
    rw [this]
    linear_combination (-(1:ℝ)/2 * y^2) * hs2
  calc _ = (√(2 * π))⁻¹ * (Real.exp (-(s * y) ^ 2 / 2) * Real.exp (-c * (s * y) ^ 2)) * g (s*y) := by ring
    _ = _ := by rw [this]

lemma moment_odd {k : ℕ} (hk : Odd k) : ∫ x, x ^ k ∂(gaussianReal 0 1) = 0 := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  have : ∫ x, x ^ k ∂(gaussianReal 0 1) = ∫ x, (-x) ^ k ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [hk.neg_pow, integral_neg] at this
  linarith

lemma moment_even (j : ℕ) : ∫ x, x ^ (2 * j) ∂(gaussianReal 0 1) = ((Nat.doubleFactorial (2 * j - 1) : ℕ) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • x ^ (2 * j)) =
      fun x => (fun t : ℝ => (√(2 * π))⁻¹ * (t ^ (2 * j) * Real.exp (-(1/2) * t ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [pow_mul, pow_mul, sq_abs]
    ring_nf
  rw [hf, integral_comp_abs (f := fun t : ℝ => (√(2 * π))⁻¹ * (t ^ (2 * j) * Real.exp (-(1/2) * t ^ 2)))]
  have h2 : ∫ x in Set.Ioi (0:ℝ), (√(2 * π))⁻¹ * (x ^ (2 * j) * Real.exp (-(1/2) * x ^ 2)) =
      (√(2 * π))⁻¹ * ∫ x in Set.Ioi (0:ℝ), x ^ ((2 * j : ℕ) : ℝ) * Real.exp (-(1/2) * x ^ (2:ℝ)) := by
    rw [integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only
    rw [Real.rpow_natCast, Real.rpow_two]
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by have := (Nat.cast_nonneg (α:=ℝ) (2*j)); linarith) (by norm_num)]
  have hg : ((((2 * j : ℕ) : ℝ) + 1) / 2) = (j : ℝ) + 1 / 2 := by push_cast; ring
  rw [hg, Real.Gamma_nat_add_half]
  have hp : (1/2 : ℝ) ^ (-(((2 * j : ℕ) : ℝ) + 1) / 2) = 2 ^ j * √2 := by
    rw [show (-(((2 * j : ℕ) : ℝ) + 1) / 2) = -((j:ℝ) + 1/2) by push_cast; ring]
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hp, Real.sqrt_mul (by norm_num)]
  have : (0:ℝ) < √2 := by positivity
  have : (0:ℝ) < √π := by positivity
  field_simp

lemma moment (k : ℕ) : ∫ x, x ^ k ∂(gaussianReal 0 1) = normalPower k := by
  unfold normalPower
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [← two_mul, moment_even]
  · exact moment_odd (Nat.not_even_iff_odd.mp h)

lemma pow_integrable (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

lemma tilt_integrable (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) (gaussianReal 0 1) := by
  refine (pow_integrable k).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := sq_nonneg x
  nlinarith

lemma mat_prod {m n : ℕ} (g : Fin m × Fin n → ℝ → ℝ) (hg : ∀ p, Integrable (g p) (gaussianReal 0 1)) :
    Integrable (fun X : Sample m n => ∏ p, g p (X p.1 p.2)) (matrixGaussian m n) ∧
    ∫ X, ∏ p, g p (X p.1 p.2) ∂(matrixGaussian m n) = ∏ p, ∫ x, g p x ∂(gaussianReal 0 1) := by
  have e : (fun X : Sample m n => ∏ p, g p (X p.1 p.2)) =
      fun X => ∏ i, (fun row : Fin n → ℝ => ∏ j, g (i, j) (row j)) (X i) := by
    funext X; rw [Fintype.prod_prod_type]
  rw [e, Fintype.prod_prod_type]
  unfold matrixGaussian
  constructor
  · exact Integrable.fintype_prod (fun i => Integrable.fintype_prod (fun j => hg (i, j)))
  · refine (integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ => Fin n → ℝ)
      (μ := fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (fun i (row : Fin n → ℝ) => ∏ j, g (i, j) (row j))).trans ?_
    congr 1; funext i
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ => ℝ) (μ := fun _ => gaussianReal 0 1)
      (fun j x => g (i, j) x)

def ev {m n : ℕ} (X : Sample m n) : Fin m × Fin n → ℝ := fun p => X p.1 p.2

lemma poly_gen {m n : ℕ} (P : Poly m n) (w : ℝ → ℝ) (t : ℝ)
    (hw : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * w x) (gaussianReal 0 1)) :
    Integrable (fun X : Sample m n => MvPolynomial.eval (fun p => t * X p.1 p.2) P * ∏ p : Fin m × Fin n, w (X p.1 p.2))
      (matrixGaussian m n) ∧
    ∫ X, MvPolynomial.eval (fun p => t * X p.1 p.2) P * ∏ p : Fin m × Fin n, w (X p.1 p.2) ∂(matrixGaussian m n)
      = ∑ d ∈ P.support, P.coeff d * ∏ p, ∫ x, (t * x) ^ (d p) * w x ∂(gaussianReal 0 1) := by
  have e : (fun X : Sample m n => MvPolynomial.eval (fun p => t * X p.1 p.2) P * ∏ p : Fin m × Fin n, w (X p.1 p.2))
      = fun X => ∑ d ∈ P.support, P.coeff d * ∏ p : Fin m × Fin n, ((t * X p.1 p.2) ^ (d p) * w (X p.1 p.2)) := by
    funext X
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hint : ∀ d : Fin m × Fin n →₀ ℕ, ∀ p : Fin m × Fin n,
      Integrable (fun x : ℝ => (t * x) ^ (d p) * w x) (gaussianReal 0 1) := by
    intro d p
    have := (hw (d p)).const_mul (t ^ (d p))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only; ring
  rw [e]
  constructor
  · refine integrable_finsetSum _ fun d _ => ?_
    exact (mat_prod (fun p x => (t * x) ^ (d p) * w x) (hint d)).1.const_mul _
  · rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_const_mul, (mat_prod (fun p x => (t * x) ^ (d p) * w x) (hint d)).2]
    · intro d _
      exact (mat_prod (fun p x => (t * x) ^ (d p) * w x) (hint d)).1.const_mul _

lemma normalMoment_eq {m n : ℕ} (P : Poly m n) :
    Integrable (fun X : Sample m n => MvPolynomial.eval (ev X) P) (matrixGaussian m n) ∧
    ∫ X, MvPolynomial.eval (ev X) P ∂(matrixGaussian m n) = normalMoment P := by
  have h := poly_gen P (fun _ => 1) 1 (fun k => by simpa using pow_integrable k)
  simp only [one_mul, Finset.prod_const_one, mul_one] at h
  refine ⟨h.1, ?_⟩
  rw [show (fun X : Sample m n => MvPolynomial.eval (ev X) P) = fun X => MvPolynomial.eval (fun p => X p.1 p.2) P from rfl, h.2]
  unfold normalMoment
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ => moment _

def toM {m n : ℕ} (X : Sample m n) : Matrix (Fin m) (Fin n) ℝ := X

lemma toM_smul {m n : ℕ} (t : ℝ) (X : Sample m n) : toM (t • X) = t • toM X := rfl

def Gm {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) : Matrix (Fin m) (Fin m) ℝ :=
  toM X * diagonal a * (toM X)ᵀ

lemma eval_sample {m n : ℕ} (Y : Sample m n) :
    (polynomialSample m n).map (MvPolynomial.eval (ev Y)) = toM Y := by
  ext i j; simp [polynomialSample, ev, toM]

lemma eval_gram {m n : ℕ} (a : Fin n → ℝ) (Y : Sample m n) :
    (gram m a).map (MvPolynomial.eval (ev Y)) = Gm a Y := by
  simp only [gram, Gm]
  rw [Matrix.map_mul, Matrix.map_mul, eval_sample, Matrix.transpose_map, eval_sample,
    Matrix.diagonal_map (by simp)]
  simp

lemma eval_det {m n : ℕ} (a : Fin n → ℝ) (Y : Sample m n) :
    MvPolynomial.eval (ev Y) (gram m a).det = (Gm a Y).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_gram]

lemma eval_cof {m n : ℕ} (a : Fin n → ℝ) (Y : Sample m n) (i : Fin n) :
    MvPolynomial.eval (ev Y) (cofactorEntry m a i) =
      ((toM Y)ᵀ * (Gm a Y).adjugate * toM Y) i i := by
  simp only [cofactorEntry]
  rw [← Matrix.map_apply (f := MvPolynomial.eval (ev Y)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, eval_sample]
  have := RingHom.map_adjugate (MvPolynomial.eval (ev Y)) (gram m a)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eval_gram] at this
  rw [this]

lemma ev_smul {m n : ℕ} (t : ℝ) (X : Sample m n) : (fun p : Fin m × Fin n => t * X p.1 p.2) = ev (t • X) := by
  funext p; simp [ev]

lemma Gm_smul {m n : ℕ} (a : Fin n → ℝ) (t : ℝ) (X : Sample m n) : Gm a (t • X) = (t^2) • Gm a X := by
  simp only [Gm]
  rw [toM_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ring_nf

lemma det_hom {m n : ℕ} (a : Fin n → ℝ) (l : ℕ) (t : ℝ) (X : Sample m n) :
    MvPolynomial.eval (fun p => t * X p.1 p.2) ((gram m a).det ^ l) =
      t ^ (2 * (m * l)) * MvPolynomial.eval (ev X) ((gram m a).det ^ l) := by
  rw [ev_smul, map_pow, map_pow, eval_det, eval_det, Gm_smul, Matrix.det_smul, Fintype.card_fin,
    mul_pow, ← pow_mul, ← pow_mul]

lemma cof_hom {m n : ℕ} (hm : 0 < m) (a : Fin n → ℝ) (i : Fin n) (l : ℕ) (t : ℝ) (X : Sample m n) :
    MvPolynomial.eval (fun p => t * X p.1 p.2) (cofactorEntry m a i * (gram m a).det ^ l) =
      t ^ (2 * (m * (l + 1))) * MvPolynomial.eval (ev X) (cofactorEntry m a i * (gram m a).det ^ l) := by
  rw [map_mul, map_mul, det_hom, ev_smul, eval_cof, eval_cof, Gm_smul, Matrix.adjugate_smul,
    Fintype.card_fin]
  rw [toM_smul]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

def sq {m n : ℕ} (X : Sample m n) : ℝ := ∑ p : Fin m × Fin n, (X p.1 p.2) ^ 2

lemma tilt_poly {m n : ℕ} (Q : Poly m n) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun X : Sample m n => MvPolynomial.eval (ev X) Q * Real.exp (-c * sq X)) (matrixGaussian m n) ∧
    ∫ X, MvPolynomial.eval (ev X) Q * Real.exp (-c * sq X) ∂(matrixGaussian m n) =
      ((√(1 + 2 * c))⁻¹) ^ (m * n) *
        ∫ X, MvPolynomial.eval (fun p => (√(1 + 2 * c))⁻¹ * X p.1 p.2) Q * ∏ _p : Fin m × Fin n, (1:ℝ)
          ∂(matrixGaussian m n) := by
  have e : (fun X : Sample m n => MvPolynomial.eval (ev X) Q * Real.exp (-c * sq X)) =
      fun X => MvPolynomial.eval (fun p => 1 * X p.1 p.2) Q * ∏ p : Fin m × Fin n,
        (fun x : ℝ => Real.exp (-c * x ^ 2)) (X p.1 p.2) := by
    funext X
    simp only [sq, Finset.mul_sum, Real.exp_sum, one_mul]
    rfl
  have h1 := poly_gen Q (fun x : ℝ => Real.exp (-c * x ^ 2)) 1 (fun k => tilt_integrable k hc)
  have h2 := poly_gen Q (fun _ : ℝ => (1:ℝ)) ((√(1 + 2 * c))⁻¹) (fun k => by simpa using pow_integrable k)
  rw [e]
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h2.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : ∀ p : Fin m × Fin n, ∫ x, (1 * x) ^ (d p) * Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) =
      (√(1 + 2 * c))⁻¹ * ∫ x, ((√(1 + 2 * c))⁻¹ * x) ^ (d p) * 1 ∂(gaussianReal 0 1) := by
    intro p
    simp only [one_mul, mul_one]
    exact tilt_integral (fun x => x ^ (d p)) hc
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  ring

lemma rpow_cancel (y : ℝ) (hy : 0 < y) (N M : ℕ) :
    y ^ ((N : ℝ) / 2 + (M : ℝ)) * ((√y)⁻¹) ^ (N + 2 * M) = 1 := by
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  have : (1 / 2 : ℝ) * ((N + 2 * M : ℕ) : ℝ) = (N : ℝ) / 2 + (M : ℝ) := by push_cast; ring
  rw [this, mul_inv_cancel₀ (Real.rpow_pos_of_pos hy _).ne']

lemma tilt_hom {m n : ℕ} (Q : Poly m n) (M : ℕ)
    (hQ : ∀ (t : ℝ) (X : Sample m n), MvPolynomial.eval (fun p => t * X p.1 p.2) Q =
      t ^ (2 * M) * MvPolynomial.eval (ev X) Q) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun X : Sample m n => MvPolynomial.eval (ev X) Q * Real.exp (-c * sq X)) (matrixGaussian m n) ∧
    normalMoment Q = (1 + 2 * c) ^ ((((m * n : ℕ) : ℝ)) / 2 + (M : ℝ)) *
      ∫ X, MvPolynomial.eval (ev X) Q * Real.exp (-c * sq X) ∂(matrixGaussian m n) := by
  obtain ⟨hi, he⟩ := tilt_poly Q hc
  refine ⟨hi, ?_⟩
  rw [he]
  simp only [Finset.prod_const_one, mul_one, hQ]
  rw [integral_const_mul, (normalMoment_eq Q).2]
  have h := rpow_cancel (1 + 2 * c) (by linarith) (m * n) M
  rw [pow_add] at h
  calc normalMoment Q = ((1 + 2 * c) ^ ((((m * n : ℕ) : ℝ)) / 2 + (M : ℝ)) * (((√(1 + 2 * c))⁻¹) ^ (m * n) *
      ((√(1 + 2 * c))⁻¹) ^ (2 * M))) * normalMoment Q := by rw [h, one_mul]
    _ = _ := by ring

lemma tilted_eq {m n : ℕ} (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b) (L : ℕ) (Q : Poly m n)
    (hQ : ∀ (t : ℝ) (X : Sample m n), MvPolynomial.eval (fun p => t * X p.1 p.2) Q =
      t ^ (2 * (m * L)) * MvPolynomial.eval (ev X) Q) :
    Integrable (fun X : Sample m n => MvPolynomial.eval (ev X) Q * Real.exp (-((L:ℝ) * θ) * sq X))
      (matrixGaussian m n) ∧
    tilted θ b L Q = ∫ X, (θ / b) ^ (m * L) *
      (MvPolynomial.eval (ev X) Q * Real.exp (-((L:ℝ) * θ) * sq X)) ∂(matrixGaussian m n) := by
  have hc : 0 ≤ (L:ℝ) * θ := by positivity
  obtain ⟨hi, he⟩ := tilt_hom Q (m * L) hQ hc
  refine ⟨hi, ?_⟩
  unfold tilted
  rw [he, integral_const_mul, show 1 + 2 * (L:ℝ) * θ = 1 + 2 * ((L:ℝ) * θ) by ring]
  have hpos : 0 < (1 + 2 * ((L:ℝ) * θ)) ^ ((((m * n : ℕ) : ℝ)) / 2 + ((m * L : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  rw [← pow_mul, div_pow, div_pow]
  have : 0 < b ^ (m * L) := by positivity
  have : 0 < θ ^ (m * L) := by positivity
  field_simp

lemma estimate_eq {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) :
    estimate (diagonal a) (toM X) = ((Gm a X).det)⁻¹ • ((toM X)ᵀ * (Gm a X).adjugate * toM X) := by
  unfold estimate
  rw [show toM X * diagonal a * (toM X)ᵀ = Gm a X from rfl, Matrix.inv_def, Ring.inverse_eq_inv']
  simp [Matrix.mul_smul, Matrix.smul_mul]

lemma estimate_diag_bounds {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) (X : Sample m n) (i : Fin n) :
    0 ≤ estimate (diagonal a) (toM X) i i ∧ a i * estimate (diagonal a) (toM X) i i ≤ 1 := by
  set E := estimate (diagonal a) (toM X) with hE
  set G := Gm a X with hG
  by_cases hd : IsUnit G.det
  · have hGT : Gᵀ = G := by
      simp [hG, Gm, Matrix.transpose_mul, Matrix.mul_assoc]
    have hET : Eᵀ = E := by
      simp only [hE, estimate, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [show toM X * diagonal a * (toM X)ᵀ = G from rfl, Matrix.transpose_nonsing_inv, hGT, Matrix.mul_assoc]
    have hEAE : E * diagonal a * E = E := by
      simp only [hE, estimate]
      rw [show toM X * diagonal a * (toM X)ᵀ = G from rfl]
      calc (toM X)ᵀ * G⁻¹ * toM X * diagonal a * ((toM X)ᵀ * G⁻¹ * toM X)
          = (toM X)ᵀ * G⁻¹ * (toM X * diagonal a * (toM X)ᵀ) * G⁻¹ * toM X := by
            simp only [Matrix.mul_assoc]
        _ = (toM X)ᵀ * (G⁻¹ * G) * G⁻¹ * toM X := by
            rw [show toM X * diagonal a * (toM X)ᵀ = G from rfl]; simp only [Matrix.mul_assoc]
        _ = (toM X)ᵀ * G⁻¹ * toM X := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    have hsum : E i i = ∑ k, a k * (E i k) ^ 2 := by
      conv_lhs => rw [← hEAE]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      have : E k i = E i k := by rw [← Matrix.transpose_apply E i k, hET]
      rw [this]; ring
    have hnn : ∀ k, 0 ≤ a k * (E i k) ^ 2 := fun k => mul_nonneg (ha k).le (sq_nonneg _)
    have h0 : 0 ≤ E i i := by rw [hsum]; exact Finset.sum_nonneg fun k _ => hnn k
    have h1 : a i * (E i i) ^ 2 ≤ E i i := by
      conv_rhs => rw [hsum]
      exact Finset.single_le_sum (f := fun k => a k * (E i k) ^ 2) (fun k _ => hnn k) (Finset.mem_univ i)
    refine ⟨h0, ?_⟩
    rcases h0.lt_or_eq with h | h
    · have : (a i * E i i) * E i i ≤ 1 * E i i := by nlinarith
      exact le_of_mul_le_mul_right this h
    · rw [← h]; simp
  · have : E = 0 := by
      simp only [hE, estimate]
      rw [show toM X * diagonal a * (toM X)ᵀ = G from rfl, Matrix.nonsing_inv_apply_not_isUnit _ hd]
      simp
    simp [this]

lemma trace_le {m n : ℕ} (a : Fin n → ℝ) (b : ℝ) (ha : ∀ k, 0 < a k ∧ a k ≤ b) (X : Sample m n) :
    (Gm a X).trace ≤ b * sq X := by
  simp only [Gm, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mul_diagonal,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
  simp only [toM, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have := (ha j).2
  have := sq_nonneg (X k j)
  nlinarith

lemma Gm_psd {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) (X : Sample m n) : (Gm a X).PosSemidef := by
  have := (Matrix.PosSemidef.diagonal (d := a) (fun k => (ha k).le)).mul_mul_conjTranspose_same (toM X)
  simpa [Gm, Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma q_bounds {m n : ℕ} (a : Fin n → ℝ) (b θ : ℝ) (hθ : 0 < θ) (hb : 0 < b) (ha : ∀ k, 0 < a k ∧ a k ≤ b)
    (X : Sample m n) :
    0 ≤ (Gm a X).det ∧ (θ / b) ^ m * (Gm a X).det * Real.exp (-θ * sq X) ≤ 1 := by
  have hP := Gm_psd a (fun k => (ha k).1) X
  refine ⟨hP.det_nonneg, ?_⟩
  have hH := hP.1
  have hdet : (Gm a X).det = ∏ k, hH.eigenvalues k := by simpa using hH.det_eq_prod_eigenvalues
  have htr : (Gm a X).trace = ∑ k, hH.eigenvalues k := by simpa using hH.trace_eq_sum_eigenvalues
  have hl : ∀ k, 0 ≤ hH.eigenvalues k := hP.eigenvalues_nonneg
  have htb := trace_le a b ha X
  rw [htr] at htb
  have hexp : Real.exp (-θ * sq X) ≤ Real.exp (∑ k, (-(θ / b) * hH.eigenvalues k)) := by
    rw [Real.exp_le_exp, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left htb (le_of_lt (div_pos hθ hb))
    have e : θ / b * (b * sq X) = θ * sq X := by field_simp
    linarith
  rw [Real.exp_sum] at hexp
  have hc : 0 ≤ θ / b := (div_pos hθ hb).le
  calc (θ / b) ^ m * (Gm a X).det * Real.exp (-θ * sq X)
      = (∏ k, (θ / b * hH.eigenvalues k)) * Real.exp (-θ * sq X) := by
        rw [hdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (∏ k, (θ / b * hH.eigenvalues k)) * ∏ k, Real.exp (-(θ / b) * hH.eigenvalues k) :=
        mul_le_mul_of_nonneg_left hexp (Finset.prod_nonneg fun k _ => mul_nonneg hc (hl k))
    _ = ∏ k, (θ / b * hH.eigenvalues k * Real.exp (-(θ / b * hH.eigenvalues k))) := by
        rw [← Finset.prod_mul_distrib]; simp only [neg_mul]
    _ ≤ 1 := by
        refine Finset.prod_le_one (fun k _ => mul_nonneg (mul_nonneg hc (hl k)) (Real.exp_pos _).le)
          fun k _ => ?_
        set u := θ / b * hH.eigenvalues k
        have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma Gm_mulVec {m n : ℕ} (a : Fin n → ℝ) (X : Sample m n) (v : Fin m → ℝ) :
    Gm a X *ᵥ v = toM X *ᵥ (diagonal a *ᵥ ((toM X)ᵀ *ᵥ v)) := by
  simp only [Gm, Matrix.mul_assoc, Matrix.mulVec_mulVec]

lemma XT_mulVec {m n : ℕ} (X : Sample m n) (v : Fin m → ℝ) :
    (toM X)ᵀ *ᵥ v = ∑ k, v k • X k := by
  funext j
  simp only [Matrix.mulVec, dotProduct, toM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma det_eq_zero_iff {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) (X : Sample m n) :
    (Gm a X).det = 0 ↔ ¬ LinearIndependent ℝ X := by
  constructor
  · intro h hli
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    set w := (toM X)ᵀ *ᵥ v with hw
    have h1 : v ⬝ᵥ (Gm a X *ᵥ v) = w ⬝ᵥ (diagonal a *ᵥ w) := by
      rw [Gm_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hGv, dotProduct_zero] at h1
    have h2 : ∀ j, w j = 0 := by
      have hs : ∑ j, a j * w j ^ 2 = 0 := by
        rw [h1]; simp [dotProduct, Matrix.mulVec_diagonal]; apply Finset.sum_congr rfl; intro j _; ring
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (ha k).le (sq_nonneg (w k)))).mp hs j
        (Finset.mem_univ j)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ha j).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    have h3 : ∑ k, v k • X k = 0 := by
      rw [← XT_mulVec]; funext j; exact h2 j
    exact hv (funext (Fintype.linearIndependent_iff.mp hli v h3))
  · intro hnli
    rw [Fintype.linearIndependent_iff] at hnli
    push_neg at hnli
    obtain ⟨g, hg, i, hi⟩ := hnli
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨g, fun h => hi (by rw [h]; rfl), ?_⟩
    rw [Gm_mulVec, XT_mulVec, hg]
    simp

lemma pi_ac (n : ℕ) : Measure.pi (fun _ : Fin n => gaussianReal 0 1) ≪ (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    intro s hs
    rcases Set.eq_empty_or_nonempty s with h | ⟨x, hx⟩
    · rw [h]; simp
    · have : s = Set.univ := Set.eq_univ_of_forall fun y => by
        rwa [Subsingleton.elim y x]
      rw [this] at hs
      rw [MeasureTheory.volume_pi, Measure.pi_univ] at hs
      simp at hs
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).map_eq
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).map_eq
    have hac : (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
        (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    have := hac.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    rw [← h1, MeasurableEquiv.map_symm_map, ← Measure.volume_eq_prod, ← h2,
      MeasurableEquiv.map_symm_map] at this
    exact this

lemma cont_eval {m n : ℕ} (P : Poly m n) : Continuous fun X : Sample m n => MvPolynomial.eval (ev X) P :=
  (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))

lemma bad_meas (m n : ℕ) : MeasurableSet {X : Sample m n | ¬ LinearIndependent ℝ X} := by
  have : {X : Sample m n | ¬ LinearIndependent ℝ X} =
      {X | MvPolynomial.eval (ev X) (gram m (fun _ : Fin n => (1:ℝ))).det = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, eval_det]
    rw [det_eq_zero_iff _ (fun _ => one_pos)]
  rw [this]
  exact (isClosed_eq (cont_eval _) continuous_const).measurableSet

lemma snoc_eq {m n : ℕ} (x : Fin n → ℝ) (Y : Fin m → Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)).symm (x, Y) =
      Fin.snoc Y x := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.snocEquiv]

lemma li_null (n : ℕ) : ∀ m, m ≤ n →
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {X : Fin m → Fin n → ℝ | ¬ LinearIndependent ℝ X} = 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    have : {X : Fin 0 → Fin n → ℝ | ¬ LinearIndependent ℝ X} = ∅ := by
      ext X; simp [linearIndependent_empty_type]
    rw [this]; simp
  | succ m ih =>
    intro hmn
    set μn := Measure.pi fun _ : Fin n => gaussianReal 0 1
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μn) (Fin.last m)
    have hS := bad_meas (m + 1) n
    have hT : MeasurableSet (e.symm ⁻¹' {X : Sample (m + 1) n | ¬ LinearIndependent ℝ X}) :=
      e.symm.measurable hS
    have h1 : (Measure.pi fun _ : Fin (m + 1) => μn) {X : Fin (m + 1) → Fin n → ℝ | ¬ LinearIndependent ℝ X}
        = (μn.prod (Measure.pi fun _ : Fin m => μn))
            (e.symm ⁻¹' {X : Sample (m + 1) n | ¬ LinearIndependent ℝ X}) := by
      rw [← he.measure_preimage hT.nullMeasurableSet, ← Set.preimage_comp,
        show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Set.preimage_id]
    rw [h1, Measure.prod_apply_symm hT]
    have hY : ∀ᵐ Y ∂(Measure.pi fun _ : Fin m => μn), LinearIndependent ℝ Y := by
      rw [ae_iff]; exact ih (by omega)
    rw [lintegral_congr_ae (g := fun _ => 0)]
    · simp
    filter_upwards [hY] with Y hY
    have hne : Submodule.span ℝ (Set.range Y) ≠ ⊤ := by
      intro h
      have h1 := finrank_range_le_card (R := ℝ) Y
      rw [Set.finrank, h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
    have hsub : (fun x => (x, Y)) ⁻¹' (e.symm ⁻¹' {X : Sample (m + 1) n | ¬ LinearIndependent ℝ X}) ⊆
        (Submodule.span ℝ (Set.range Y) : Set (Fin n → ℝ)) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, snoc_eq] at hx
      rw [linearIndependent_finSnoc] at hx
      by_contra hc
      exact hx ⟨hY, hc⟩
    exact measure_mono_null hsub (pi_ac n (Measure.addHaar_submodule volume _ hne))

lemma ae_det_ne {m n : ℕ} (hmn : m ≤ n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) :
    ∀ᵐ X ∂(matrixGaussian m n), (Gm a X).det ≠ 0 := by
  have h := li_null n m hmn
  have h2 : ∀ᵐ X ∂(matrixGaussian m n), LinearIndependent ℝ X := by
    rw [ae_iff]; exact h
  filter_upwards [h2] with X hX
  rw [Ne, det_eq_zero_iff a ha]
  exact not_not.mpr hX

def flipFun {m n : ℕ} (i : Fin n) (X : Sample m n) : Sample m n :=
  fun r k => if k = i then -X r k else X r k

lemma flipFun_invol {m n : ℕ} (i : Fin n) (X : Sample m n) : flipFun i (flipFun i X) = X := by
  funext r k; simp only [flipFun]; split_ifs <;> simp

lemma flipFun_meas {m n : ℕ} (i : Fin n) : Measurable (flipFun (m := m) i) := by
  unfold flipFun
  refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun k => ?_
  split_ifs
  · fun_prop
  · fun_prop

def flipE {m n : ℕ} (i : Fin n) : Sample m n ≃ᵐ Sample m n where
  toFun := flipFun i
  invFun := flipFun i
  left_inv X := flipFun_invol i X
  right_inv X := flipFun_invol i X
  measurable_toFun := flipFun_meas i
  measurable_invFun := flipFun_meas i

lemma flip_mp {m n : ℕ} (i : Fin n) : MeasurePreserving (flipE (m := m) i) (matrixGaussian m n) (matrixGaussian m n) := by
  have hk : ∀ k : Fin n, MeasurePreserving (fun x : ℝ => if k = i then -x else x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro k
    split_ifs
    · exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    · exact MeasurePreserving.id _
  have hr := measurePreserving_pi _ _ hk
  have := measurePreserving_pi _ _ (fun _ : Fin m => hr)
  exact this

lemma flip_estimate {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (X : Sample m n) :
    estimate (diagonal a) (toM (flipE i X)) i j = - estimate (diagonal a) (toM X) i j := by
  set s : Fin n → ℝ := fun k => if k = i then -1 else 1 with hs
  have hX : toM (flipE i X) = toM X * diagonal s := by
    ext r k
    simp only [Matrix.mul_diagonal, hs]
    simp only [toM, flipE, flipFun, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    split_ifs <;> ring
  have hSAS : diagonal s * diagonal a * diagonal s = diagonal a := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; simp only [hs]; split_ifs <;> ring
  have hE : estimate (diagonal a) (toM (flipE i X)) = diagonal s * estimate (diagonal a) (toM X) * diagonal s := by
    unfold estimate
    have h1 : (toM X * diagonal s)ᵀ = diagonal s * (toM X)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have h2 : toM X * diagonal s * diagonal a * (diagonal s * (toM X)ᵀ) = toM X * diagonal a * (toM X)ᵀ := by
      calc toM X * diagonal s * diagonal a * (diagonal s * (toM X)ᵀ)
          = toM X * (diagonal s * diagonal a * diagonal s) * (toM X)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSAS]
    rw [hX, h1, h2]
    simp only [Matrix.mul_assoc]
  rw [hE, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [hs, hij.symm, Ne.symm hij]

instance mg_prob {m n : ℕ} : IsProbabilityMeasure (matrixGaussian m n) := by
  unfold matrixGaussian; infer_instance

lemma offdiag {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) : meanEntry m a i j = 0 := by
  unfold meanEntry
  have h := (flip_mp (m := m) i).integral_comp' (fun X => estimate (diagonal a) (toM X) i j)
  simp only [flip_estimate a i j hij, integral_neg] at h
  change ∫ X, estimate (diagonal a) (toM X) i j ∂(matrixGaussian m n) = 0
  linarith

lemma int_bdd {m n : ℕ} {f : Sample m n → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ X, |f X| ≤ C) :
    Integrable f (matrixGaussian m n) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact h X)

lemma binom (x : ℝ) (N : ℕ) :
    (1 - x) ^ N = ∑ l ∈ Finset.range (N + 1), (-1:ℝ) ^ l * (N.choose l : ℝ) * x ^ l := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [neg_pow, one_pow]; ring

lemma binom' (x : ℝ) (K : ℕ) :
    ∑ l ∈ Finset.range (K + 1), (-1:ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) * x ^ (l + 1) = 1 - (1 - x) ^ (K + 1) := by
  have h := binom x (K + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [h, show ∀ S : ℝ, 1 - (S + 1) = -S from fun S => by ring, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_succ]; ring

lemma sq_meas {m n : ℕ} : Measurable (sq (m := m) (n := n)) := by
  unfold sq
  refine Finset.measurable_sum _ fun p _ => ?_
  exact ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).pow_const 2

lemma det_meas {m n : ℕ} (a : Fin n → ℝ) : Measurable fun X : Sample m n => (Gm a X).det := by
  have : (fun X : Sample m n => (Gm a X).det) = fun X => MvPolynomial.eval (ev X) (gram m a).det := by
    funext X; rw [eval_det]
  rw [this]; exact (cont_eval _).measurable

lemma r_meas {m n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    Measurable fun X : Sample m n => estimate (diagonal a) (toM X) i i := by
  have : (fun X : Sample m n => estimate (diagonal a) (toM X) i i) =
      fun X => ((Gm a X).det)⁻¹ * MvPolynomial.eval (ev X) (cofactorEntry m a i) := by
    funext X; rw [estimate_eq, eval_cof]; rfl
  rw [this]; exact (det_meas a).inv.mul (cont_eval _).measurable

noncomputable def qf {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (X : Sample m n) : ℝ :=
  (θ / b) ^ m * (Gm a X).det * Real.exp (-θ * sq X)

lemma T1 {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b) (l : ℕ) :
    tilted θ b l ((gram m a).det ^ l) = ∫ X, (qf a θ b X) ^ l ∂(matrixGaussian m n) := by
  rw [(tilted_eq θ b hθ hb l _ (det_hom a l)).2]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [qf, map_pow, eval_det]
  rw [show -((l:ℝ) * θ) * sq X = (l:ℝ) * (-θ * sq X) by ring, Real.exp_nat_mul]
  ring

lemma T2 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) (θ b : ℝ)
    (hθ : 0 < θ) (hb : 0 < b) (i : Fin n) (l : ℕ) :
    tilted θ b (l + 1) (cofactorEntry m a i * (gram m a).det ^ l) =
      ∫ X, estimate (diagonal a) (toM X) i i * (qf a θ b X) ^ (l + 1) ∂(matrixGaussian m n) := by
  rw [(tilted_eq θ b hθ hb (l + 1) _ (cof_hom hm a i l)).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_det_ne hmn a ha] with X hX
  simp only [qf, map_pow, map_mul, eval_det, eval_cof, estimate_eq, Matrix.smul_apply, smul_eq_mul]
  rw [show -(((l + 1 : ℕ) : ℝ) * θ) * sq X = ((l + 1 : ℕ) : ℝ) * (-θ * sq X) by ring, Real.exp_nat_mul]
  field_simp
  ring

end OMA.S_mo_404550.Aux

open OMA.S_mo_404550 OMA.S_mo_404550.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_404550.main := by
  intro m n hm hmn a θ b hθ ha
  have hpos : ∀ k, 0 < a k := fun k => (ha k).1
  have hb : 0 < b := lt_of_lt_of_le (ha ⟨0, by omega⟩).1 (ha ⟨0, by omega⟩).2
  have hq : ∀ X : Sample m n, 0 ≤ qf a θ b X ∧ qf a θ b X ≤ 1 := by
    intro X
    refine ⟨?_, (q_bounds a b θ hθ hb ha X).2⟩
    have := (q_bounds a b θ hθ hb ha X).1
    unfold qf; positivity
  have hqm : Measurable (qf (m := m) a θ b) := by
    unfold qf
    exact (measurable_const.mul (det_meas a)).mul (Real.measurable_exp.comp (measurable_const.mul sq_meas))
  have hw : ∀ (K : ℕ) (X : Sample m n), 0 ≤ (1 - qf a θ b X) ^ (K + 1) ∧ (1 - qf a θ b X) ^ (K + 1) ≤ 1 := by
    intro K X
    have := hq X
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hint_pow : ∀ l : ℕ, Integrable (fun (X : Sample m n) => qf a θ b X ^ l) (matrixGaussian m n) := by
    intro l
    refine int_bdd (hqm.pow_const l) 1 fun (X : Sample m n) => ?_
    have := hq X
    rw [abs_of_nonneg (pow_nonneg this.1 _)]
    exact pow_le_one₀ this.1 this.2
  have hErr : ∀ K, errorFactor m a θ b K = ∫ X, (1 - qf a θ b X) ^ (K + 1) ∂(matrixGaussian m n) := by
    intro K
    have e : (fun (X : Sample m n) => (1 - qf a θ b X) ^ (K + 1)) = fun (X : Sample m n) => ∑ l ∈ Finset.range (K + 1 + 1),
        (-1:ℝ) ^ l * ((K + 1).choose l : ℝ) * qf a θ b X ^ l := funext fun (X : Sample m n) => binom _ _
    rw [e, integral_finsetSum _ (fun l _ => (hint_pow l).const_mul _)]
    unfold errorFactor
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, T1 a θ b hθ hb l]
  have hr : ∀ i (X : Sample m n), 0 ≤ estimate (diagonal a) (toM X) i i ∧
      estimate (diagonal a) (toM X) i i ≤ 1 / a i := by
    intro i X
    obtain ⟨h0, h1⟩ := estimate_diag_bounds a hpos X i
    refine ⟨h0, ?_⟩
    rw [le_div_iff₀ (hpos i)]; linarith
  have hrint : ∀ i, Integrable (fun X : Sample m n => estimate (diagonal a) (toM X) i i) (matrixGaussian m n) := by
    intro i
    refine int_bdd (r_meas a i) (1 / a i) fun (X : Sample m n) => ?_
    rw [abs_of_nonneg (hr i X).1]; exact (hr i X).2
  have hrq : ∀ i (l : ℕ), Integrable (fun X : Sample m n => estimate (diagonal a) (toM X) i i * qf a θ b X ^ l)
      (matrixGaussian m n) := by
    intro i l
    refine int_bdd ((r_meas a i).mul (hqm.pow_const l)) (1 / a i) fun (X : Sample m n) => ?_
    have := hq X
    rw [abs_mul, abs_of_nonneg (hr i X).1, abs_of_nonneg (pow_nonneg this.1 _)]
    calc _ ≤ 1 / a i * 1 := mul_le_mul (hr i X).2 (pow_le_one₀ this.1 this.2) (pow_nonneg this.1 _)
          (le_trans (hr i X).1 (hr i X).2)
      _ = _ := mul_one _
  have hPart : ∀ i K, partialEntry m a θ b i K = ∫ X, estimate (diagonal a) (toM X) i i *
      (1 - (1 - qf a θ b X) ^ (K + 1)) ∂(matrixGaussian m n) := by
    intro i K
    have e : (fun (X : Sample m n) => estimate (diagonal a) (toM X) i i * (1 - (1 - qf a θ b X) ^ (K + 1))) =
        fun (X : Sample m n) => ∑ l ∈ Finset.range (K + 1), (-1:ℝ) ^ l * ((K + 1).choose (l + 1) : ℝ) *
          (estimate (diagonal a) (toM X) i i * qf a θ b X ^ (l + 1)) := by
      funext (X : Sample m n)
      rw [← binom', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [e, integral_finsetSum _ (fun l _ => (hrq i (l + 1)).const_mul _)]
    unfold partialEntry
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, T2 hm hmn a hpos θ b hθ hb i l]
  have hmean : ∀ i, meanEntry m a i i = ∫ X, estimate (diagonal a) (toM X) i i ∂(matrixGaussian m n) :=
    fun i => rfl
  have hint1 : ∀ i K, Integrable (fun (X : Sample m n) => estimate (diagonal a) (toM X) i i *
      (1 - (1 - qf a θ b X) ^ (K + 1))) (matrixGaussian m n) := by
    intro i K
    have e : (fun (X : Sample m n) => estimate (diagonal a) (toM X) i i * (1 - (1 - qf a θ b X) ^ (K + 1))) =
        fun (X : Sample m n) => estimate (diagonal a) (toM X) i i - estimate (diagonal a) (toM X) i i *
          (1 - qf a θ b X) ^ (K + 1) := by funext (X : Sample m n); ring
    rw [e]
    refine (hrint i).sub ?_
    refine int_bdd ((r_meas a i).mul ((measurable_const.sub hqm).pow_const _)) (1 / a i) fun (X : Sample m n) => ?_
    rw [abs_mul, abs_of_nonneg (hr i X).1, abs_of_nonneg (hw K X).1]
    calc _ ≤ 1 / a i * 1 := mul_le_mul (hr i X).2 (hw K X).2 (hw K X).1 (le_trans (hr i X).1 (hr i X).2)
      _ = _ := mul_one _
  have hintw : ∀ K, Integrable (fun X : Sample m n => (1 - qf a θ b X) ^ (K + 1)) (matrixGaussian m n) := by
    intro K
    refine int_bdd ((measurable_const.sub hqm).pow_const _) 1 fun (X : Sample m n) => ?_
    rw [abs_of_nonneg (hw K X).1]; exact (hw K X).2
  refine ⟨fun i j hij => offdiag a i j hij, fun i K => ⟨?_, ?_⟩, ?_⟩
  · rw [hPart, hmean]
    refine integral_mono (hint1 i K) (hrint i) fun (X : Sample m n) => ?_
    have := (hr i X).1
    have := (hw K X).1
    simp only
    nlinarith
  · rw [hPart, hmean, hErr, ← integral_div, ← integral_add (hint1 i K) ((hintw K).div_const _)]
    refine integral_mono (hrint i) ((hint1 i K).add ((hintw K).div_const _)) fun (X : Sample m n) => ?_
    simp only
    have h1 := hr i X
    have h2 := hw K X
    have h3 : estimate (diagonal a) (toM X) i i * (1 - qf a θ b X) ^ (K + 1) ≤
        1 / a i * (1 - qf a θ b X) ^ (K + 1) := mul_le_mul_of_nonneg_right h1.2 h2.1
    rw [div_eq_mul_one_div ((1 - qf a θ b X) ^ (K + 1)) (a i)]
    nlinarith
  · rw [show errorFactor m a θ b = fun K => ∫ X, (1 - qf a θ b X) ^ (K + 1) ∂(matrixGaussian m n) from
      funext hErr]
    have := tendsto_integral_of_dominated_convergence (μ := matrixGaussian m n)
      (F := fun K X => (1 - qf a θ b X) ^ (K + 1)) (f := fun _ => 0) (fun _ => 1)
      (fun K => ((measurable_const.sub hqm).pow_const _).aestronglyMeasurable) (integrable_const 1)
      (fun K => ae_of_all _ fun (X : Sample m n) => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw K X).1]; exact (hw K X).2)
      (by
        filter_upwards [ae_det_ne hmn a hpos] with X hX
        have hd := (q_bounds a b θ hθ hb ha X).1
        have hqpos : 0 < qf a θ b X := by
          unfold qf
          have : 0 < (Gm a X).det := lt_of_le_of_ne hd (Ne.symm hX)
          have : 0 < θ / b := div_pos hθ hb
          positivity
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [(hq X).2]) (by linarith)).comp
          (tendsto_add_atTop_nat 1))
    simpa using this
