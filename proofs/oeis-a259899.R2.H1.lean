import OMAReductions.R_oeis_a259899_R2

/-!
# Attainment of the maximum of the Dyck-path height density

We prove `OMA.R_oeis_a259899_R2.H1`: the smooth function
`heightDensity x = x * ∑' j, (j + 1)^2 * (2 * (j + 1)^2 * x^2 - 3) * exp (-((j + 1)^2 * x^2))`
attains its maximum on `(0, ∞)`.

Proof outline:
1. Express the theta sum `g u = 1 + 2 * ∑' j, exp (-(u * (j + 1)^2))` using
   Gaussian Poisson summation (`Real.tsum_exp_neg_mul_int_sq`) to obtain
   `g u = √π * (√u)⁻¹ * g (π^2 / u)` for all `u > 0`.
2. Differentiate both sides twice termwise on open bounded intervals
   `Ioo (u / 2) (2 * u)` via `hasDerivAt_tsum_of_isPreconnected`. Under the
   differential operator `u * d^2/du^2 + (3/2) * d/du`, the leading term
   `√π * (√u)⁻¹` vanishes, yielding the dual representation
   `heightDensity x = 2 * √π * ∑' k, (c_k^2 / x^6 - 3 * c_k / (2 * x^4)) * exp (-(c_k / x^2))`
   where `c_k = π^2 * (k + 1)^2`.
3. Continuity on `(0, ∞)` follows from uniform exponential majorants,
   `heightDensity (3 / 2) > 0` holds termwise, and polynomial exponential
   decay gives explicit cutoffs `0 < δ < 3 / 2 < R` outside which
   `heightDensity x ≤ heightDensity (3 / 2)`. Compactness on `[δ, R]`
   then yields a global maximizer on `(0, ∞)`.
-/

open Set
open OMA.S_oeis_a259899

namespace OeisA259899R2H1

private lemma exp_neg_le_factorial_div_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ (k.factorial : ℝ) / t ^ k := by
  have h1 : t ^ k / (k.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht.le k
  have hpos : 0 < t ^ k / (k.factorial : ℝ) := div_pos (pow_pos ht k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (t ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hpos h1
    _ = (k.factorial : ℝ) / t ^ k := by rw [inv_div]

private lemma summable_one_div_sq :
    Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift := h.comp_injective Nat.succ_injective
  refine hshift.congr fun j => ?_
  simp [Function.comp, one_div, Nat.cast_succ]

private lemma summable_pow_mul_exp_neg (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ m * Real.exp (-(c * ((j : ℝ) + 1) ^ 2))) := by
  let k : ℕ := m + 2
  have hC : Summable (fun j : ℕ =>
      ((k.factorial : ℝ) / c ^ k) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) :=
    summable_one_div_sq.mul_left _
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hC
  set a : ℝ := (j : ℝ) + 1
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha0 : 0 < a := by linarith
  have hca : 0 < c * a ^ 2 := mul_pos hc (pow_pos ha0 2)
  have hexp := exp_neg_le_factorial_div_pow k hca
  have hpow_ge : a ^ 2 ≤ a ^ (m + 4) := pow_le_pow_right₀ ha1 (by omega)
  have hpow_eq : (c * a ^ 2) ^ k = c ^ k * (a ^ m * a ^ (m + 4)) := by
    rw [mul_pow, ← pow_mul, ← pow_add]
    congr 1
    congr 1
    dsimp [k]
    omega
  calc a ^ m * Real.exp (-(c * a ^ 2))
    _ ≤ a ^ m * ((k.factorial : ℝ) / (c * a ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg ha0.le m)
    _ = ((k.factorial : ℝ) / c ^ k) * (1 / a ^ (m + 4)) := by
        rw [hpow_eq]
        field_simp [hc.ne', ha0.ne']
    _ ≤ ((k.factorial : ℝ) / c ^ k) * (1 / a ^ 2) := by
        gcongr

private noncomputable def L0 (u : ℝ) : ℝ :=
  ∑' j : ℕ, Real.exp (-(u * ((j : ℝ) + 1) ^ 2))

private noncomputable def L1 (u : ℝ) : ℝ :=
  ∑' j : ℕ, -(((j : ℝ) + 1) ^ 2) * Real.exp (-(u * ((j : ℝ) + 1) ^ 2))

private noncomputable def L2 (u : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ 4 * Real.exp (-(u * ((j : ℝ) + 1) ^ 2))

private noncomputable def gTheta (u : ℝ) : ℝ :=
  1 + 2 * L0 u

private noncomputable def cSeq (k : ℕ) : ℝ :=
  Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2

private lemma cSeq_pos (k : ℕ) : 0 < cSeq k := by
  dsimp [cSeq]
  positivity

private noncomputable def r0 (c u : ℝ) : ℝ :=
  (Real.sqrt u)⁻¹ * Real.exp (-(c / u))

private noncomputable def r1 (c u : ℝ) : ℝ :=
  (c / u ^ 2 - 1 / (2 * u)) * (Real.sqrt u)⁻¹ * Real.exp (-(c / u))

private noncomputable def r2 (c u : ℝ) : ℝ :=
  (c ^ 2 / u ^ 4 - 3 * c / u ^ 3 + 3 / (4 * u ^ 2)) * (Real.sqrt u)⁻¹ * Real.exp (-(c / u))

private noncomputable def R0 (u : ℝ) : ℝ := ∑' k : ℕ, r0 (cSeq k) u
private noncomputable def R1 (u : ℝ) : ℝ := ∑' k : ℕ, r1 (cSeq k) u
private noncomputable def R2 (u : ℝ) : ℝ := ∑' k : ℕ, r2 (cSeq k) u

private lemma int_sq_tsum_eq {u : ℝ} (hu : 0 < u) :
    (∑' n : ℤ, Real.exp (-(u * (n : ℝ) ^ 2))) = gTheta u := by
  let f : ℤ → ℝ := fun n => Real.exp (-(u * (n : ℝ) ^ 2))
  have hsum : Summable (fun j : ℕ => Real.exp (-(u * ((j : ℝ) + 1) ^ 2))) := by
    simpa using summable_pow_mul_exp_neg 0 hu
  have hf1 : ∀ j : ℕ, f ((j : ℤ) + 1) = Real.exp (-(u * ((j : ℝ) + 1) ^ 2)) := by
    intro j; dsimp [f]; push_cast; rfl
  have hf2 : ∀ j : ℕ, f (-((j : ℤ) + 1)) = Real.exp (-(u * ((j : ℝ) + 1) ^ 2)) := by
    intro j; dsimp [f]; congr 2; push_cast; ring
  have h1 : Summable (fun j : ℕ => f ((j : ℤ) + 1)) := hsum.congr fun j => (hf1 j).symm
  have h2 : Summable (fun j : ℕ => f (-((j : ℤ) + 1))) := hsum.congr fun j => (hf2 j).symm
  change (∑' n : ℤ, f n) = gTheta u
  rw [tsum_of_add_one_of_neg_add_one h1 h2]
  have hz : f 0 = 1 := by simp [f]
  have heq1 : (∑' j : ℕ, f ((j : ℤ) + 1)) = L0 u := tsum_congr hf1
  have heq2 : (∑' j : ℕ, f (-((j : ℤ) + 1))) = L0 u := tsum_congr hf2
  rw [hz, heq1, heq2]
  dsimp [gTheta]
  ring

private lemma theta_functional_eq {u : ℝ} (hu : 0 < u) :
    gTheta u = Real.sqrt Real.pi * (Real.sqrt u)⁻¹ + 2 * Real.sqrt Real.pi * R0 u := by
  have ha : 0 < u / Real.pi := div_pos hu Real.pi_pos
  have hpo := Real.tsum_exp_neg_mul_int_sq ha
  have hL : (∑' n : ℤ, Real.exp (-Real.pi * (u / Real.pi) * (n : ℝ) ^ 2)) = gTheta u := by
    rw [← int_sq_tsum_eq hu]
    refine tsum_congr fun n => ?_
    congr 1
    field_simp [Real.pi_ne_zero]
  have hR_sum : (∑' n : ℤ, Real.exp (-Real.pi / (u / Real.pi) * (n : ℝ) ^ 2)) =
      gTheta (Real.pi ^ 2 / u) := by
    rw [← int_sq_tsum_eq (div_pos (pow_pos Real.pi_pos 2) hu)]
    refine tsum_congr fun n => ?_
    congr 1
    field_simp [Real.pi_ne_zero, hu.ne']
  have hpref : (1 : ℝ) / (u / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi * (Real.sqrt u)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hu.le]
    field_simp [Real.sqrt_ne_zero'.mpr hu, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [hL, hR_sum, hpref] at hpo
  have hR0 : Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * (2 * L0 (Real.pi ^ 2 / u)) =
      2 * Real.sqrt Real.pi * R0 u := by
    have hmul : (Real.sqrt u)⁻¹ * L0 (Real.pi ^ 2 / u) = R0 u := by
      dsimp [L0, R0, r0, cSeq]
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      congr 2
      ring
    calc Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * (2 * L0 (Real.pi ^ 2 / u))
      _ = 2 * Real.sqrt Real.pi * ((Real.sqrt u)⁻¹ * L0 (Real.pi ^ 2 / u)) := by ring
      _ = 2 * Real.sqrt Real.pi * R0 u := by rw [hmul]
  dsimp [gTheta] at hpo
  calc gTheta u
    _ = Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * (1 + 2 * L0 (Real.pi ^ 2 / u)) := hpo
    _ = Real.sqrt Real.pi * (Real.sqrt u)⁻¹ +
          Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * (2 * L0 (Real.pi ^ 2 / u)) := by ring
    _ = Real.sqrt Real.pi * (Real.sqrt u)⁻¹ + 2 * Real.sqrt Real.pi * R0 u := by rw [hR0]

private lemma hasDerivAt_L0 {u : ℝ} (hu : 0 < u) : HasDerivAt L0 (L1 u) u := by
  let a : ℝ := u / 2
  let b : ℝ := 2 * u
  have ha : 0 < a := by dsimp [a]; linarith
  have hu_mem : u ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hmaj : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * Real.exp (-(a * ((j : ℝ) + 1) ^ 2))) :=
    summable_pow_mul_exp_neg 2 ha
  have hsum0 : Summable (fun j : ℕ => Real.exp (-(u * ((j : ℝ) + 1) ^ 2))) := by
    simpa using summable_pow_mul_exp_neg 0 hu
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j y => Real.exp (-(y * ((j : ℝ) + 1) ^ 2)))
    (g' := fun j y => -(((j : ℝ) + 1) ^ 2) * Real.exp (-(y * ((j : ℝ) + 1) ^ 2)))
    (u := fun j : ℕ => ((j : ℝ) + 1) ^ 2 * Real.exp (-(a * ((j : ℝ) + 1) ^ 2)))
    (t := Ioo a b) (y₀ := u) hmaj isOpen_Ioo isPreconnected_Ioo
    (fun j y _ => ?_) (fun j y hy => ?_) hu_mem hsum0 hu_mem
  · have hlin : HasDerivAt (fun z : ℝ => -(z * ((j : ℝ) + 1) ^ 2)) (-(((j : ℝ) + 1) ^ 2)) y := by
      have h := ((hasDerivAt_id y).mul_const (((j : ℝ) + 1) ^ 2)).fun_neg
      exact h.congr_deriv (by ring)
    exact (hlin.exp).congr_deriv (by ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact hy.1.le

private lemma hasDerivAt_L1 {u : ℝ} (hu : 0 < u) : HasDerivAt L1 (L2 u) u := by
  let a : ℝ := u / 2
  let b : ℝ := 2 * u
  have ha : 0 < a := by dsimp [a]; linarith
  have hu_mem : u ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hmaj : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 4 * Real.exp (-(a * ((j : ℝ) + 1) ^ 2))) :=
    summable_pow_mul_exp_neg 4 ha
  have hsum1 : Summable (fun j : ℕ => -(((j : ℝ) + 1) ^ 2) * Real.exp (-(u * ((j : ℝ) + 1) ^ 2))) := by
    have h := summable_pow_mul_exp_neg 2 hu
    simpa [neg_mul] using h.neg
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j y => -(((j : ℝ) + 1) ^ 2) * Real.exp (-(y * ((j : ℝ) + 1) ^ 2)))
    (g' := fun j y => ((j : ℝ) + 1) ^ 4 * Real.exp (-(y * ((j : ℝ) + 1) ^ 2)))
    (u := fun j : ℕ => ((j : ℝ) + 1) ^ 4 * Real.exp (-(a * ((j : ℝ) + 1) ^ 2)))
    (t := Ioo a b) (y₀ := u) hmaj isOpen_Ioo isPreconnected_Ioo
    (fun j y _ => ?_) (fun j y hy => ?_) hu_mem hsum1 hu_mem
  · have hlin : HasDerivAt (fun z : ℝ => -(z * ((j : ℝ) + 1) ^ 2)) (-(((j : ℝ) + 1) ^ 2)) y := by
      have h := ((hasDerivAt_id y).mul_const (((j : ℝ) + 1) ^ 2)).fun_neg
      exact h.congr_deriv (by ring)
    exact ((hlin.exp).const_mul (-(((j : ℝ) + 1) ^ 2))).congr_deriv (by ring)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact hy.1.le

private lemma continuousOn_L2 : ContinuousOn L2 (Ioi 0) := by
  intro u hu
  let a : ℝ := u / 2
  let b : ℝ := 2 * u
  have ha : 0 < a := by dsimp [a]; linarith [show 0 < u from hu]
  have hu_mem : u ∈ Ioo a b := ⟨by dsimp [a]; linarith [show 0 < u from hu], by dsimp [b]; linarith [show 0 < u from hu]⟩
  have hmaj : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 4 * Real.exp (-(a * ((j : ℝ) + 1) ^ 2))) :=
    summable_pow_mul_exp_neg 4 ha
  have hcont : ContinuousOn L2 (Ioo a b) := by
    refine continuousOn_tsum (fun j => ?_) hmaj (fun j y hy => ?_)
    · fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact hy.1.le
  exact (hcont.continuousAt (isOpen_Ioo.mem_nhds hu_mem)).continuousWithinAt

private lemma hasDerivAt_inv_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹) (-(1 / (2 * u)) * (Real.sqrt u)⁻¹) u := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.ne'
  have hinv := hsq.fun_inv (Real.sqrt_ne_zero'.mpr hu)
  refine hinv.congr_deriv ?_
  have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  field_simp [hu.ne', Real.sqrt_ne_zero'.mpr hu]
  nlinarith [hsq2]

private lemma hasDerivAt_inv_sqrt_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => -(1 / (2 * y)) * (Real.sqrt y)⁻¹)
      ((3 / (4 * u ^ 2)) * (Real.sqrt u)⁻¹) u := by
  have h1 : HasDerivAt (fun y : ℝ => -(1 / (2 * y))) (1 / (2 * u ^ 2)) u := by
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h3 := (h2.fun_inv (by positivity : 2 * u ≠ 0)).fun_neg
    have h4 : HasDerivAt (fun y : ℝ => -(1 / (2 * y))) (-(-2 / (2 * u) ^ 2)) u := by
      simpa only [one_div] using h3
    refine h4.congr_deriv ?_
    field_simp [hu.ne']
  refine (h1.fun_mul (hasDerivAt_inv_sqrt hu)).congr_deriv ?_
  field_simp [hu.ne', Real.sqrt_ne_zero'.mpr hu]
  ring

private lemma hasDerivAt_r0 (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (r0 c) (r1 c u) u := by
  have h1 : HasDerivAt (fun y : ℝ => -(c / y)) (c / u ^ 2) u := by
    have hinv := (hasDerivAt_id u).fun_inv hu.ne'
    have hm := (hinv.const_mul c).fun_neg
    have hm' : HasDerivAt (fun y : ℝ => -(c / y)) (-(c * (-1 / u ^ 2))) u := by
      simpa only [div_eq_mul_inv, id_eq] using hm
    refine hm'.congr_deriv ?_
    field_simp [hu.ne']
  have hexp := h1.exp
  refine ((hasDerivAt_inv_sqrt hu).fun_mul hexp).congr_deriv ?_
  dsimp [r1]
  ring

private lemma hasDerivAt_r1 (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (r1 c) (r2 c u) u := by
  have hcoeff : HasDerivAt (fun y : ℝ => c / y ^ 2 - 1 / (2 * y))
      (-2 * c / u ^ 3 + 1 / (2 * u ^ 2)) u := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have ha : HasDerivAt (fun y : ℝ => c / y ^ 2) (-2 * c / u ^ 3) u := by
      have h := (hpow.fun_inv (pow_ne_zero 2 hu.ne')).const_mul c
      have h' : HasDerivAt (fun y : ℝ => c / y ^ 2) (c * (-(2 * u) / (u ^ 2) ^ 2)) u := by
        simpa only [div_eq_mul_inv] using h
      refine h'.congr_deriv ?_
      field_simp [hu.ne']
    have hb : HasDerivAt (fun y : ℝ => 1 / (2 * y)) (-(1 / (2 * u ^ 2))) u := by
      have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h := h2.fun_inv (by positivity : 2 * u ≠ 0)
      have h' : HasDerivAt (fun y : ℝ => 1 / (2 * y)) (-2 / (2 * u) ^ 2) u := by
        simpa only [one_div] using h
      refine h'.congr_deriv ?_
      field_simp [hu.ne']
    exact (ha.fun_sub hb).congr_deriv (by ring)
  have hprod := hcoeff.fun_mul (hasDerivAt_r0 c hu)
  have hfun : (fun y : ℝ => (c / y ^ 2 - 1 / (2 * y)) * r0 c y) = r1 c := by
    funext y; dsimp [r1, r0]; ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  dsimp [r1, r2, r0]
  field_simp [hu.ne', Real.sqrt_ne_zero'.mpr hu]
  ring

private lemma summable_r0 {u : ℝ} (hu : 0 < u) : Summable (fun k : ℕ => r0 (cSeq k) u) := by
  have h := summable_pow_mul_exp_neg 0 (div_pos (pow_pos Real.pi_pos 2) hu)
  refine (h.mul_left (Real.sqrt u)⁻¹).congr fun k => ?_
  dsimp [r0, cSeq]
  simp only [pow_zero, one_mul]
  congr 2
  ring

private lemma hasDerivAt_R0 {u : ℝ} (hu : 0 < u) : HasDerivAt R0 (R1 u) u := by
  let a : ℝ := u / 2
  let b : ℝ := 2 * u
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hu_mem : u ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let A1 : ℝ := (Real.pi ^ 2 / a ^ 2 + 1 / (2 * a)) * (Real.sqrt a)⁻¹
  have hmaj : Summable (fun k : ℕ =>
      A1 * (((k : ℝ) + 1) ^ 2 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)))) :=
    (summable_pow_mul_exp_neg 2 (div_pos (pow_pos Real.pi_pos 2) hb)).mul_left A1
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k y => r0 (cSeq k) y)
    (g' := fun k y => r1 (cSeq k) y)
    (u := fun k : ℕ =>
      A1 * (((k : ℝ) + 1) ^ 2 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2))))
    (t := Ioo a b) (y₀ := u) hmaj isOpen_Ioo isPreconnected_Ioo
    (fun k y hy => hasDerivAt_r0 (cSeq k) (ha.trans hy.1))
    (fun k y hy => ?_) hu_mem (summable_r0 hu) hu_mem
  have hy0 : 0 < y := ha.trans hy.1
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have h1 : |cSeq k / y ^ 2 - 1 / (2 * y)| ≤ (Real.pi ^ 2 / a ^ 2 + 1 / (2 * a)) * ((k : ℝ) + 1) ^ 2 := by
    have habs : |cSeq k / y ^ 2 - 1 / (2 * y)| ≤ cSeq k / y ^ 2 + 1 / (2 * y) := by
      have hca : 0 ≤ cSeq k / y ^ 2 := by have := cSeq_pos k; positivity
      have hcb : 0 ≤ 1 / (2 * y) := by positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hca, abs_of_nonneg hcb])
    have hc1 : cSeq k / y ^ 2 ≤ (Real.pi ^ 2 / a ^ 2) * ((k : ℝ) + 1) ^ 2 := by
      dsimp [cSeq]
      rw [mul_div_right_comm]
      gcongr
      exact hy.1.le
    have hc2 : 1 / (2 * y) ≤ (1 / (2 * a)) * ((k : ℝ) + 1) ^ 2 := by
      have hle : 1 / (2 * y) ≤ 1 / (2 * a) := by gcongr; exact hy.1.le
      nlinarith [show (0 : ℝ) < 1 / (2 * a) by positivity]
    linarith
  have h2 : (Real.sqrt y)⁻¹ ≤ (Real.sqrt a)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hy.1.le)
  have h3 : Real.exp (-(cSeq k / y)) ≤ Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    dsimp [cSeq]
    have : (Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / y := by
      rw [div_mul_eq_mul_div]
      gcongr
      exact hy.2.le
    linarith
  rw [Real.norm_eq_abs]
  dsimp [r1]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.exp_pos _).le]
  calc |cSeq k / y ^ 2 - 1 / (2 * y)| * (Real.sqrt y)⁻¹ * Real.exp (-(cSeq k / y))
    _ ≤ ((Real.pi ^ 2 / a ^ 2 + 1 / (2 * a)) * ((k : ℝ) + 1) ^ 2) * (Real.sqrt a)⁻¹ *
          Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = A1 * (((k : ℝ) + 1) ^ 2 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2))) := by
        dsimp [A1]
        ring

private lemma summable_r1 {u : ℝ} (hu : 0 < u) : Summable (fun k : ℕ => r1 (cSeq k) u) := by
  let A : ℝ := (Real.pi ^ 2 / u ^ 2 + 1 / (2 * u)) * (Real.sqrt u)⁻¹
  have hmaj : Summable (fun k : ℕ =>
      A * (((k : ℝ) + 1) ^ 2 * Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2)))) :=
    (summable_pow_mul_exp_neg 2 (div_pos (pow_pos Real.pi_pos 2) hu)).mul_left A
  refine Summable.of_norm_bounded hmaj fun k => ?_
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  rw [Real.norm_eq_abs]
  dsimp [r1]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.exp_pos _).le]
  have habs : |cSeq k / u ^ 2 - 1 / (2 * u)| ≤ (Real.pi ^ 2 / u ^ 2 + 1 / (2 * u)) * ((k : ℝ) + 1) ^ 2 := by
    have h0 : |cSeq k / u ^ 2 - 1 / (2 * u)| ≤ cSeq k / u ^ 2 + 1 / (2 * u) := by
      have hca : 0 ≤ cSeq k / u ^ 2 := by have := cSeq_pos k; positivity
      have hcb : 0 ≤ 1 / (2 * u) := by positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hca, abs_of_nonneg hcb])
    have heq : cSeq k / u ^ 2 = (Real.pi ^ 2 / u ^ 2) * ((k : ℝ) + 1) ^ 2 := by
      dsimp [cSeq]; ring
    nlinarith [show (0 : ℝ) < 1 / (2 * u) by positivity]
  have hexp_eq : cSeq k / u = (Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2 := by dsimp [cSeq]; ring
  rw [hexp_eq]
  calc |cSeq k / u ^ 2 - 1 / (2 * u)| * (Real.sqrt u)⁻¹ *
        Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2))
    _ ≤ ((Real.pi ^ 2 / u ^ 2 + 1 / (2 * u)) * ((k : ℝ) + 1) ^ 2) * (Real.sqrt u)⁻¹ *
          Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = A * (((k : ℝ) + 1) ^ 2 * Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2))) := by
        dsimp [A]; ring

private lemma hasDerivAt_R1 {u : ℝ} (hu : 0 < u) : HasDerivAt R1 (R2 u) u := by
  let a : ℝ := u / 2
  let b : ℝ := 2 * u
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hu_mem : u ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let A2 : ℝ := (Real.pi ^ 4 / a ^ 4 + 3 * Real.pi ^ 2 / a ^ 3 + 3 / (4 * a ^ 2)) * (Real.sqrt a)⁻¹
  have hmaj : Summable (fun k : ℕ =>
      A2 * (((k : ℝ) + 1) ^ 4 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)))) :=
    (summable_pow_mul_exp_neg 4 (div_pos (pow_pos Real.pi_pos 2) hb)).mul_left A2
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k y => r1 (cSeq k) y)
    (g' := fun k y => r2 (cSeq k) y)
    (u := fun k : ℕ =>
      A2 * (((k : ℝ) + 1) ^ 4 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2))))
    (t := Ioo a b) (y₀ := u) hmaj isOpen_Ioo isPreconnected_Ioo
    (fun k y hy => hasDerivAt_r1 (cSeq k) (ha.trans hy.1))
    (fun k y hy => ?_) hu_mem (summable_r1 hu) hu_mem
  have hy0 : 0 < y := ha.trans hy.1
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hk4 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by nlinarith
  have hk4_1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := hk1.trans hk4
  have h1 : |cSeq k ^ 2 / y ^ 4 - 3 * cSeq k / y ^ 3 + 3 / (4 * y ^ 2)| ≤
      (Real.pi ^ 4 / a ^ 4 + 3 * Real.pi ^ 2 / a ^ 3 + 3 / (4 * a ^ 2)) * ((k : ℝ) + 1) ^ 4 := by
    have hc_pos := cSeq_pos k
    have ht1 : 0 ≤ cSeq k ^ 2 / y ^ 4 := by positivity
    have ht2 : 0 ≤ 3 * cSeq k / y ^ 3 := by positivity
    have ht3 : 0 ≤ 3 / (4 * y ^ 2) := by positivity
    have habs : |cSeq k ^ 2 / y ^ 4 - 3 * cSeq k / y ^ 3 + 3 / (4 * y ^ 2)| ≤
        cSeq k ^ 2 / y ^ 4 + 3 * cSeq k / y ^ 3 + 3 / (4 * y ^ 2) := by
      have htri1 := abs_add_le (cSeq k ^ 2 / y ^ 4 - 3 * cSeq k / y ^ 3) (3 / (4 * y ^ 2))
      have htri2 := abs_sub (cSeq k ^ 2 / y ^ 4) (3 * cSeq k / y ^ 3)
      rw [abs_of_nonneg ht3] at htri1
      rw [abs_of_nonneg ht1, abs_of_nonneg ht2] at htri2
      linarith
    have hb1 : cSeq k ^ 2 / y ^ 4 ≤ (Real.pi ^ 4 / a ^ 4) * ((k : ℝ) + 1) ^ 4 := by
      have : cSeq k ^ 2 / y ^ 4 = (Real.pi ^ 4 / y ^ 4) * ((k : ℝ) + 1) ^ 4 := by
        dsimp [cSeq]; ring
      rw [this]
      gcongr
      exact hy.1.le
    have hb2 : 3 * cSeq k / y ^ 3 ≤ (3 * Real.pi ^ 2 / a ^ 3) * ((k : ℝ) + 1) ^ 4 := by
      have : 3 * cSeq k / y ^ 3 = (3 * Real.pi ^ 2 / y ^ 3) * ((k : ℝ) + 1) ^ 2 := by
        dsimp [cSeq]; ring
      rw [this]
      have hle : 3 * Real.pi ^ 2 / y ^ 3 ≤ 3 * Real.pi ^ 2 / a ^ 3 := by gcongr; exact hy.1.le
      calc (3 * Real.pi ^ 2 / y ^ 3) * ((k : ℝ) + 1) ^ 2
        _ ≤ (3 * Real.pi ^ 2 / a ^ 3) * ((k : ℝ) + 1) ^ 2 := by gcongr
        _ ≤ (3 * Real.pi ^ 2 / a ^ 3) * ((k : ℝ) + 1) ^ 4 := by gcongr
    have hb3 : 3 / (4 * y ^ 2) ≤ (3 / (4 * a ^ 2)) * ((k : ℝ) + 1) ^ 4 := by
      have hle : 3 / (4 * y ^ 2) ≤ 3 / (4 * a ^ 2) := by gcongr; exact hy.1.le
      nlinarith [show (0 : ℝ) < 3 / (4 * a ^ 2) by positivity]
    linarith
  have h2 : (Real.sqrt y)⁻¹ ≤ (Real.sqrt a)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hy.1.le)
  have h3 : Real.exp (-(cSeq k / y)) ≤ Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    dsimp [cSeq]
    have : (Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / y := by
      rw [div_mul_eq_mul_div]
      gcongr
      exact hy.2.le
    linarith
  rw [Real.norm_eq_abs]
  dsimp [r2]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.exp_pos _).le]
  calc |cSeq k ^ 2 / y ^ 4 - 3 * cSeq k / y ^ 3 + 3 / (4 * y ^ 2)| * (Real.sqrt y)⁻¹ *
        Real.exp (-(cSeq k / y))
    _ ≤ ((Real.pi ^ 4 / a ^ 4 + 3 * Real.pi ^ 2 / a ^ 3 + 3 / (4 * a ^ 2)) * ((k : ℝ) + 1) ^ 4) *
          (Real.sqrt a)⁻¹ * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = A2 * (((k : ℝ) + 1) ^ 4 * Real.exp (-((Real.pi ^ 2 / b) * ((k : ℝ) + 1) ^ 2))) := by
        dsimp [A2]
        ring

private lemma summable_r2 {u : ℝ} (hu : 0 < u) : Summable (fun k : ℕ => r2 (cSeq k) u) := by
  let A : ℝ := (Real.pi ^ 4 / u ^ 4 + 3 * Real.pi ^ 2 / u ^ 3 + 3 / (4 * u ^ 2)) * (Real.sqrt u)⁻¹
  have hmaj : Summable (fun k : ℕ =>
      A * (((k : ℝ) + 1) ^ 4 * Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2)))) :=
    (summable_pow_mul_exp_neg 4 (div_pos (pow_pos Real.pi_pos 2) hu)).mul_left A
  refine Summable.of_norm_bounded hmaj fun k => ?_
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hk4 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by nlinarith
  have hk4_1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := hk1.trans hk4
  rw [Real.norm_eq_abs]
  dsimp [r2]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.exp_pos _).le]
  have hc_pos := cSeq_pos k
  have ht1 : 0 ≤ cSeq k ^ 2 / u ^ 4 := by positivity
  have ht2 : 0 ≤ 3 * cSeq k / u ^ 3 := by positivity
  have ht3 : 0 ≤ 3 / (4 * u ^ 2) := by positivity
  have habs : |cSeq k ^ 2 / u ^ 4 - 3 * cSeq k / u ^ 3 + 3 / (4 * u ^ 2)| ≤
      (Real.pi ^ 4 / u ^ 4 + 3 * Real.pi ^ 2 / u ^ 3 + 3 / (4 * u ^ 2)) * ((k : ℝ) + 1) ^ 4 := by
    have htri1 := abs_add_le (cSeq k ^ 2 / u ^ 4 - 3 * cSeq k / u ^ 3) (3 / (4 * u ^ 2))
    have htri2 := abs_sub (cSeq k ^ 2 / u ^ 4) (3 * cSeq k / u ^ 3)
    rw [abs_of_nonneg ht3] at htri1
    rw [abs_of_nonneg ht1, abs_of_nonneg ht2] at htri2
    have h1 : cSeq k ^ 2 / u ^ 4 = (Real.pi ^ 4 / u ^ 4) * ((k : ℝ) + 1) ^ 4 := by dsimp [cSeq]; ring
    have h2 : 3 * cSeq k / u ^ 3 = (3 * Real.pi ^ 2 / u ^ 3) * ((k : ℝ) + 1) ^ 2 := by dsimp [cSeq]; ring
    nlinarith [show (0 : ℝ) < 3 * Real.pi ^ 2 / u ^ 3 by positivity,
      show (0 : ℝ) < 3 / (4 * u ^ 2) by positivity]
  have hexp_eq : cSeq k / u = (Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2 := by dsimp [cSeq]; ring
  rw [hexp_eq]
  calc |cSeq k ^ 2 / u ^ 4 - 3 * cSeq k / u ^ 3 + 3 / (4 * u ^ 2)| * (Real.sqrt u)⁻¹ *
        Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2))
    _ ≤ ((Real.pi ^ 4 / u ^ 4 + 3 * Real.pi ^ 2 / u ^ 3 + 3 / (4 * u ^ 2)) * ((k : ℝ) + 1) ^ 4) *
          (Real.sqrt u)⁻¹ * Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = A * (((k : ℝ) + 1) ^ 4 * Real.exp (-((Real.pi ^ 2 / u) * ((k : ℝ) + 1) ^ 2))) := by
        dsimp [A]; ring

private lemma deriv1_eq {u : ℝ} (hu : 0 < u) :
    2 * L1 u = Real.sqrt Real.pi * (-(1 / (2 * u)) * (Real.sqrt u)⁻¹) +
      2 * Real.sqrt Real.pi * R1 u := by
  have hL : HasDerivAt gTheta (2 * L1 u) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_L0 hu).const_mul (2 : ℝ))
    exact h.congr_deriv (by ring)
  have hR : HasDerivAt (fun v => Real.sqrt Real.pi * (Real.sqrt v)⁻¹ + 2 * Real.sqrt Real.pi * R0 v)
      (Real.sqrt Real.pi * (-(1 / (2 * u)) * (Real.sqrt u)⁻¹) + 2 * Real.sqrt Real.pi * R1 u) u :=
    ((hasDerivAt_inv_sqrt hu).const_mul (Real.sqrt Real.pi)).add
      ((hasDerivAt_R0 hu).const_mul (2 * Real.sqrt Real.pi))
  have hev : gTheta =ᶠ[nhds u]
      (fun v => Real.sqrt Real.pi * (Real.sqrt v)⁻¹ + 2 * Real.sqrt Real.pi * R0 v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact theta_functional_eq hv
  exact (hL.congr_of_eventuallyEq hev.symm).unique hR

private lemma deriv2_eq {u : ℝ} (hu : 0 < u) :
    2 * L2 u = Real.sqrt Real.pi * ((3 / (4 * u ^ 2)) * (Real.sqrt u)⁻¹) +
      2 * Real.sqrt Real.pi * R2 u := by
  have hL : HasDerivAt (fun v => 2 * L1 v) (2 * L2 u) u := (hasDerivAt_L1 hu).const_mul (2 : ℝ)
  have hR : HasDerivAt
      (fun v => Real.sqrt Real.pi * (-(1 / (2 * v)) * (Real.sqrt v)⁻¹) + 2 * Real.sqrt Real.pi * R1 v)
      (Real.sqrt Real.pi * ((3 / (4 * u ^ 2)) * (Real.sqrt u)⁻¹) + 2 * Real.sqrt Real.pi * R2 u) u :=
    ((hasDerivAt_inv_sqrt_deriv hu).const_mul (Real.sqrt Real.pi)).add
      ((hasDerivAt_R1 hu).const_mul (2 * Real.sqrt Real.pi))
  have hev : (fun v => 2 * L1 v) =ᶠ[nhds u]
      (fun v => Real.sqrt Real.pi * (-(1 / (2 * v)) * (Real.sqrt v)⁻¹) + 2 * Real.sqrt Real.pi * R1 v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact deriv1_eq hv
  exact (hL.congr_of_eventuallyEq hev.symm).unique hR

private lemma heightDensity_eq_L {x : ℝ} (hx : 0 < x) :
    heightDensity x = x * (2 * x ^ 2 * L2 (x ^ 2) + 3 * L1 (x ^ 2)) := by
  have hu : 0 < x ^ 2 := pow_pos hx 2
  have hs2 : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 4 * Real.exp (-(x ^ 2 * ((j : ℝ) + 1) ^ 2))) :=
    summable_pow_mul_exp_neg 4 hu
  have hs1 : Summable (fun j : ℕ => -(((j : ℝ) + 1) ^ 2) * Real.exp (-(x ^ 2 * ((j : ℝ) + 1) ^ 2))) := by
    simpa [neg_mul] using (summable_pow_mul_exp_neg 2 hu).neg
  dsimp [heightDensity, L2, L1]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs2.mul_left _) (hs1.mul_left _)]
  refine tsum_congr fun j => ?_
  have hexp : ((j : ℝ) + 1) ^ 2 * x ^ 2 = x ^ 2 * ((j : ℝ) + 1) ^ 2 := mul_comm _ _
  rw [hexp]
  ring

private lemma heightDensity_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2 * Real.sqrt Real.pi *
      ∑' k : ℕ, (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2)) := by
  have hu : 0 < x ^ 2 := pow_pos hx 2
  have hd1 := deriv1_eq hu
  have hd2 := deriv2_eq hu
  have hcomb : 2 * x ^ 2 * L2 (x ^ 2) + 3 * L1 (x ^ 2) =
      2 * Real.sqrt Real.pi * (x ^ 2 * R2 (x ^ 2) + (3 / 2 : ℝ) * R1 (x ^ 2)) := by
    have hcancel : x ^ 2 * (Real.sqrt Real.pi * ((3 / (4 * (x ^ 2) ^ 2)) * (Real.sqrt (x ^ 2))⁻¹)) +
        (3 / 2 : ℝ) * (Real.sqrt Real.pi * (-(1 / (2 * x ^ 2)) * (Real.sqrt (x ^ 2))⁻¹)) = 0 := by
      field_simp [hu.ne', Real.sqrt_ne_zero'.mpr hu]
      ring
    linarith [congrArg (fun z => x ^ 2 * z) hd2, congrArg (fun z => (3 / 2 : ℝ) * z) hd1]
  rw [heightDensity_eq_L hx, hcomb]
  have hsR2 := summable_r2 hu
  have hsR1 := summable_r1 hu
  have hR_sum : x * (x ^ 2 * R2 (x ^ 2) + (3 / 2 : ℝ) * R1 (x ^ 2)) =
      ∑' k : ℕ, (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2)) := by
    dsimp [R2, R1]
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hsR2.mul_left _) (hsR1.mul_left _),
      ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [r2, r1]
    rw [Real.sqrt_sq hx.le]
    field_simp [hx.ne']
    ring
  calc x * (2 * Real.sqrt Real.pi * (x ^ 2 * R2 (x ^ 2) + (3 / 2 : ℝ) * R1 (x ^ 2)))
    _ = 2 * Real.sqrt Real.pi * (x * (x ^ 2 * R2 (x ^ 2) + (3 / 2 : ℝ) * R1 (x ^ 2))) := by ring
    _ = 2 * Real.sqrt Real.pi *
          ∑' k : ℕ, (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2)) := by
        rw [hR_sum]

private lemma continuousOn_heightDensity : ContinuousOn heightDensity (Ioi 0) := by
  have hL1 : ContinuousOn L1 (Ioi 0) := fun u hu => (hasDerivAt_L1 hu).continuousAt.continuousWithinAt
  have hsq : MapsTo (fun x : ℝ => x ^ 2) (Ioi 0) (Ioi 0) := fun x hx => pow_pos (show 0 < x from hx) 2
  have hc1 : ContinuousOn (fun x : ℝ => L1 (x ^ 2)) (Ioi 0) := hL1.comp (continuous_pow 2).continuousOn hsq
  have hc2 : ContinuousOn (fun x : ℝ => L2 (x ^ 2)) (Ioi 0) := continuousOn_L2.comp (continuous_pow 2).continuousOn hsq
  have hcomb : ContinuousOn (fun x : ℝ => x * (2 * x ^ 2 * L2 (x ^ 2) + 3 * L1 (x ^ 2))) (Ioi 0) := by
    fun_prop (disch := assumption)
  exact hcomb.congr fun x hx => heightDensity_eq_L hx

private lemma heightDensity_three_halves_pos : 0 < heightDensity (3 / 2 : ℝ) := by
  have hu : 0 < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hterm_nonneg : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) ^ 2 *
      (2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2)) := by
    intro j
    have ha1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have ha2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have hfac : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3 := by nlinarith
    positivity
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 *
      (2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2))) := by
    have hs4 := summable_pow_mul_exp_neg 4 hu
    have hs2 := summable_pow_mul_exp_neg 2 hu
    refine ((hs4.mul_left (2 * (3 / 2 : ℝ) ^ 2)).sub (hs2.mul_left 3)).congr fun j => ?_
    have hexp : ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 * ((j : ℝ) + 1) ^ 2 := mul_comm _ _
    rw [hexp]
    ring
  have h0 : ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2)) ≤
      ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2)) :=
    hsum.le_tsum 0 (fun j _ => hterm_nonneg j)
  have h0_pos : 0 < ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2)) := by
    have : 0 < Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2)) := Real.exp_pos _
    norm_num at this ⊢
    exact this
  dsimp [heightDensity]
  exact mul_pos (by norm_num) (lt_of_lt_of_le h0_pos h0)

private lemma large_x_bound {x : ℝ} (hx : 2 ≤ x) :
    heightDensity x ≤ (12 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) / x := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x ^ 2 := pow_pos hx0 2
  have hsum_hd : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 *
      (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) * Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2))) := by
    have hs4 := summable_pow_mul_exp_neg 4 hu
    have hs2 := summable_pow_mul_exp_neg 2 hu
    refine ((hs4.mul_left (2 * x ^ 2)).sub (hs2.mul_left 3)).congr fun j => ?_
    have hexp : ((j : ℝ) + 1) ^ 2 * x ^ 2 = x ^ 2 * ((j : ℝ) + 1) ^ 2 := mul_comm _ _
    rw [hexp]
    ring
  have hsum_ub : Summable (fun j : ℕ => (12 / x ^ 4) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) :=
    summable_one_div_sq.mul_left _
  have hterm_le : ∀ j : ℕ, ((j : ℝ) + 1) ^ 2 *
      (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) * Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2)) ≤
      (12 / x ^ 4) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    intro j
    set a : ℝ := (j : ℝ) + 1
    have ha0 : 0 < a := by dsimp [a]; positivity
    have hax : 0 < a ^ 2 * x ^ 2 := mul_pos (pow_pos ha0 2) hu
    have hexp := exp_neg_le_factorial_div_pow 3 hax
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at hexp
    calc a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2))
      _ ≤ a ^ 2 * (2 * a ^ 2 * x ^ 2) * Real.exp (-(a ^ 2 * x ^ 2)) := by
          have : 0 ≤ a ^ 2 * Real.exp (-(a ^ 2 * x ^ 2)) := by positivity
          nlinarith
      _ ≤ a ^ 2 * (2 * a ^ 2 * x ^ 2) * (6 / (a ^ 2 * x ^ 2) ^ 3) := by
          gcongr
      _ = (12 / x ^ 4) * (1 / a ^ 2) := by
          field_simp [ha0.ne', hx0.ne']
          ring
  have htsum_le := hsum_hd.tsum_le_tsum hterm_le hsum_ub
  rw [tsum_mul_left] at htsum_le
  have hS2_nonneg : 0 ≤ ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun j => by positivity
  dsimp [heightDensity]
  calc x * ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2))
    _ ≤ x * ((12 / x ^ 4) * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le hx0.le
    _ = (12 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) / x ^ 3 := by
        field_simp [hx0.ne']
    _ ≤ (12 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) / x := by
        have hx3 : x ≤ x ^ 3 := by nlinarith
        gcongr

private lemma small_x_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    heightDensity x ≤
      (48 * Real.sqrt Real.pi / Real.pi ^ 4 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) * x := by
  rw [heightDensity_dual hx0]
  have hu : 0 < x ^ 2 := pow_pos hx0 2
  have hsum_dual : Summable (fun k : ℕ =>
      (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2))) := by
    have hR2 := summable_r2 hu
    have hR1 := summable_r1 hu
    refine (((hR2.mul_left (x ^ 2)).add (hR1.mul_left (3 / 2 : ℝ))).mul_left x).congr fun k => ?_
    dsimp [r2, r1]
    rw [Real.sqrt_sq hx0.le]
    field_simp [hx0.ne']
    ring
  have hsum_ub : Summable (fun k : ℕ =>
      (24 * x / Real.pi ^ 4) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) :=
    summable_one_div_sq.mul_left _
  have hterm_le : ∀ k : ℕ,
      (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2)) ≤
      (24 * x / Real.pi ^ 4) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hc : 0 < cSeq k := cSeq_pos k
    have hcx : 0 < cSeq k / x ^ 2 := div_pos hc hu
    have hexp := exp_neg_le_factorial_div_pow 4 hcx
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hexp
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hx2 : x ^ 2 ≤ x := by nlinarith
    calc (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2))
      _ ≤ (cSeq k ^ 2 / x ^ 6) * Real.exp (-(cSeq k / x ^ 2)) := by
          have : 0 ≤ 3 * cSeq k / (2 * x ^ 4) * Real.exp (-(cSeq k / x ^ 2)) := by positivity
          linarith
      _ ≤ (cSeq k ^ 2 / x ^ 6) * (24 / (cSeq k / x ^ 2) ^ 4) := by
          gcongr
      _ = (24 * x ^ 2 / Real.pi ^ 4) * (1 / ((k : ℝ) + 1) ^ 4) := by
          dsimp [cSeq]
          field_simp [hx0.ne', Real.pi_ne_zero, show ((k : ℝ) + 1) ≠ 0 by positivity]
      _ ≤ (24 * x / Real.pi ^ 4) * (1 / ((k : ℝ) + 1) ^ 2) := by
          have h1 : 24 * x ^ 2 / Real.pi ^ 4 ≤ 24 * x / Real.pi ^ 4 := by gcongr
          have h2 : (1 : ℝ) / ((k : ℝ) + 1) ^ 4 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
            have hk4 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by nlinarith
            gcongr
          gcongr
  have htsum_le := hsum_dual.tsum_le_tsum hterm_le hsum_ub
  rw [tsum_mul_left] at htsum_le
  calc 2 * Real.sqrt Real.pi *
        ∑' k : ℕ, (cSeq k ^ 2 / x ^ 6 - 3 * cSeq k / (2 * x ^ 4)) * Real.exp (-(cSeq k / x ^ 2))
    _ ≤ 2 * Real.sqrt Real.pi *
          ((24 * x / Real.pi ^ 4) * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (48 * Real.sqrt Real.pi / Real.pi ^ 4 * ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) * x := by
        ring

end OeisA259899R2H1

theorem OMA.solution : OMA.R_oeis_a259899_R2.H1 := by
  set M : ℝ := heightDensity (3 / 2 : ℝ)
  have hM : 0 < M := OeisA259899R2H1.heightDensity_three_halves_pos
  set S2 : ℝ := ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
  have hS2 : 0 ≤ S2 := tsum_nonneg fun j => by positivity
  set C0 : ℝ := 48 * Real.sqrt Real.pi / Real.pi ^ 4 * S2
  have hC0 : 0 ≤ C0 := by positivity
  set δ : ℝ := min 1 (M / (C0 + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hM (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ M / (C0 + 1) := min_le_right _ _
  set R : ℝ := max 2 (12 * S2 / M + 1)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_ge : 12 * S2 / M + 1 ≤ R := le_max_right _ _
  have hδ_lt_R : δ ≤ R := by linarith
  have hsub : Set.Icc δ R ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hδ_pos hx.1
  have hcont : ContinuousOn heightDensity (Set.Icc δ R) :=
    OeisA259899R2H1.continuousOn_heightDensity.mono hsub
  obtain ⟨K, hK_mem, hK_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hδ_lt_R) hcont
  have h32_mem : (3 / 2 : ℝ) ∈ Set.Icc δ R := ⟨by linarith, by linarith⟩
  have hM_le_K : M ≤ heightDensity K := hK_max h32_mem
  refine ⟨K, hsub hK_mem, fun x hx => ?_⟩
  by_cases h1 : x ≤ δ
  · have hsm := OeisA259899R2H1.small_x_bound hx (h1.trans hδ_le1)
    have hleM : C0 * x ≤ M := by
      have h1' : C0 * x ≤ C0 * (M / (C0 + 1)) := mul_le_mul_of_nonneg_left (h1.trans hδ_le) hC0
      have h2' : C0 * (M / (C0 + 1)) ≤ M := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C0 + 1)]
        nlinarith
      exact h1'.trans h2'
    exact (hsm.trans hleM).trans hM_le_K
  · by_cases h2 : R ≤ x
    · have hlg := OeisA259899R2H1.large_x_bound (hR_ge2.trans h2)
      have hleM : 12 * S2 / x ≤ M := by
        rw [div_le_iff₀ hx]
        have : 12 * S2 / M ≤ x := by linarith
        have hmul := mul_le_mul_of_nonneg_left this hM.le
        rw [mul_div_cancel₀ _ hM.ne'] at hmul
        linarith
      exact (hlg.trans hleM).trans hM_le_K
    · exact hK_max ⟨le_of_not_ge h1, le_of_not_ge h2⟩
