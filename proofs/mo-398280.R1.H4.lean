import OMAReductions.R_mo_398280_R1

open Complex Real Filter Topology Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped ModularForm MatrixGroups Real BigOperators Manifold

namespace OMA.P_mo_398280_R1_H4

open OMA.S_mo_398280 (level zetaPower coeff eis degreeProducts)

private instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### Section 1: 6-term linear functional obstruction on weight-1 Eisenstein series -/

noncomputable def L : PowerSeries ℂ →ₗ[ℂ] ℂ :=
  PowerSeries.coeff 276 - PowerSeries.coeff 138 - PowerSeries.coeff 92 +
  PowerSeries.coeff 46 + PowerSeries.coeff 253 - PowerSeries.coeff 23

private lemma zetaPower_23_mul_23 (k : ℕ) : zetaPower 23 (23 * k) = 1 := by
  unfold zetaPower
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((23 * k : ℕ) : ℂ) / ((23 : ℕ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma zetaPower_23_mul_eq_one {n : ℕ} (h : 23 ∣ n) : zetaPower 23 n = 1 := by
  rcases h with ⟨k, rfl⟩
  exact zetaPower_23_mul_23 k

private lemma zetaPower_23_eleven_mul (b : ℕ) :
    zetaPower 23 (b * 11) = (zetaPower 23 (b * 12))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  unfold zetaPower
  rw [← Complex.exp_add]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((b * 11 : ℕ) : ℂ) / ((23 : ℕ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((b * 12 : ℕ) : ℂ) / ((23 : ℕ) : ℂ) =
      (b : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma divisors_276 :
    Nat.divisors 276 = {1, 2, 3, 4, 6, 12, 23, 46, 69, 92, 138, 276} := by decide
private lemma divisors_138 :
    Nat.divisors 138 = {1, 2, 3, 6, 23, 46, 69, 138} := by decide
private lemma divisors_92 :
    Nat.divisors 92 = {1, 2, 4, 23, 46, 92} := by decide
private lemma divisors_46 :
    Nat.divisors 46 = {1, 2, 23, 46} := by decide
private lemma divisors_253 :
    Nat.divisors 253 = {1, 11, 23, 253} := by decide
private lemma divisors_23 :
    Nat.divisors 23 = {1, 23} := by decide

private lemma L_eis_eq_zero (u : Fin 23 × Fin 23) : L (eis 23 u) = 0 := by
  rcases u with ⟨a, b⟩
  simp only [L, LinearMap.sub_apply, LinearMap.add_apply, eis, PowerSeries.coeff_mk, coeff]
  simp only [show (276 : ℕ) ≠ 0 by omega, show (138 : ℕ) ≠ 0 by omega,
    show (92 : ℕ) ≠ 0 by omega, show (46 : ℕ) ≠ 0 by omega,
    show (253 : ℕ) ≠ 0 by omega, show (23 : ℕ) ≠ 0 by omega, ↓reduceIte]
  rw [divisors_276, divisors_138, divisors_92, divisors_46, divisors_253, divisors_23]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceDiv, Nat.reduceMod]
  have hmul : ∀ m : ℕ, 23 ∣ m → zetaPower 23 (b.val * m) = 1 :=
    fun m hm ↦ zetaPower_23_mul_eq_one (dvd_mul_of_dvd_right hm b.val)
  have h276 : zetaPower 23 (b.val * 276) = 1 := hmul 276 (by decide)
  have h138 : zetaPower 23 (b.val * 138) = 1 := hmul 138 (by decide)
  have h92 : zetaPower 23 (b.val * 92) = 1 := hmul 92 (by decide)
  have h69 : zetaPower 23 (b.val * 69) = 1 := hmul 69 (by decide)
  have h46 : zetaPower 23 (b.val * 46) = 1 := hmul 46 (by decide)
  have h23 : zetaPower 23 (b.val * 23) = 1 := hmul 23 (by decide)
  have h253 : zetaPower 23 (b.val * 253) = 1 := hmul 253 (by decide)
  rw [h276, h138, h92, h69, h46, h23, h253]
  have h23a : ∀ k : ℕ, (23 * k + a.val) % 23 = a.val := fun k ↦ by
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
  have h11 : (11 + a.val) % 23 = 0 ↔ a.val = 12 := by omega
  have h12 : (12 + a.val) % 23 = 0 ↔ a.val = 11 := by omega
  by_cases ha0 : a.val = 0
  · simp only [ha0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 0 by omega,
      show (11 : ℕ) ≠ 0 by omega, show (12 : ℕ) ≠ 0 by omega, add_zero, Nat.reduceMod,
      sub_self, zero_add]
    rw [zetaPower_23_eleven_mul b.val, inv_inv]
    ring
  · have hmod0 : ∀ k : ℕ, (23 * k + a.val) % 23 ≠ 0 := fun k ↦ by
      rw [h23a k]; exact ha0
    have h23_ne : (23 + a.val) % 23 ≠ 0 := hmod0 1
    have h46_ne : (46 + a.val) % 23 ≠ 0 := hmod0 2
    have h69_ne : (69 + a.val) % 23 ≠ 0 := hmod0 3
    have h92_ne : (92 + a.val) % 23 ≠ 0 := hmod0 4
    have h138_ne : (138 + a.val) % 23 ≠ 0 := hmod0 6
    have h253_ne : (253 + a.val) % 23 ≠ 0 := hmod0 11
    have h276_ne : (276 + a.val) % 23 ≠ 0 := hmod0 12
    have h0_ne : ¬ ((0 : ℕ) = a.val) := fun h ↦ ha0 h.symm
    simp only [h0_ne, h23_ne, h46_ne, h69_ne, h92_ne, h138_ne, h253_ne, h276_ne,
      ↓reduceIte, inv_one, sub_self, add_zero]
    have h11_12 : (if (12 : ℕ) = a.val then (1 : ℂ) else 0) -
        (if (12 + a.val) % 23 = 0 then 1 else 0) +
        ((if (11 : ℕ) = a.val then 1 else 0) -
        (if (11 + a.val) % 23 = 0 then 1 else 0)) = 0 := by
      simp only [h11, h12]
      by_cases h1 : a.val = 12
      · simp [h1]
      · by_cases h2 : a.val = 11
        · simp [h2]
        · have h1' : (12 : ℕ) ≠ a.val := fun h ↦ h1 h.symm
          have h2' : (11 : ℕ) ≠ a.val := fun h ↦ h2 h.symm
          simp [h1, h2, h1', h2']
    linear_combination h11_12

private lemma L_eq_zero_of_mem_span {g : PowerSeries ℂ}
    (hg : g ∈ Submodule.span ℂ (degreeProducts 23 1)) : L g = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, rfl⟩
    simp only [Fin.prod_univ_one]
    exact L_eis_eq_zero (u 0)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-! ### Section 2: ZMod 23 additive/quadratic characters, Gauss sum, and Weil representation -/

private noncomputable def e23 (k : ZMod 23) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / 23)

private lemma e23_zero : e23 0 = 1 := by
  simp [e23]

private lemma e23_intCast (n : ℤ) :
    e23 (n : ZMod 23) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 23) := by
  unfold e23
  have hdvd : ((23 : ℕ) : ℤ) ∣ ((n : ZMod 23).val : ℤ) - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases hdvd with ⟨q, hq⟩
  have hval : (((n : ZMod 23).val : ℂ)) = (n : ℂ) + 23 * (q : ℂ) := by
    have hq' : ((n : ZMod 23).val : ℤ) = n + 23 * q := by omega
    have := congr_arg (Int.cast : ℤ → ℂ) hq'
    simpa [Int.cast_add, Int.cast_mul] using this
  rw [hval]
  have hexp : 2 * Real.pi * Complex.I * ((n : ℂ) + 23 * (q : ℂ)) / 23 =
      2 * Real.pi * Complex.I * (n : ℂ) / 23 + (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

private lemma e23_add (x y : ZMod 23) : e23 (x + y) = e23 x * e23 y := by
  have hx : x = ((x.val : ℤ) : ZMod 23) := by simp
  have hy : y = ((y.val : ℤ) : ZMod 23) := by simp
  rw [hx, hy, ← Int.cast_add, e23_intCast, e23_intCast, e23_intCast, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e23_neg (x : ZMod 23) : e23 (-x) = (e23 x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← e23_add, neg_add_cancel, e23_zero]

private lemma e23_conj (x : ZMod 23) : starRingEnd ℂ (e23 x) = e23 (-x) := by
  rw [e23_neg, e23, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma e23_one_ne_one : e23 1 ≠ 1 := by
  unfold e23
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h1 : (1 : ZMod 23).val = 1 := rfl
  rw [h1] at hn
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : ((1 : ℂ) / 23) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hn
  have h3 : (1 : ℂ) = 23 * (n : ℂ) := by
    have := congr_arg (23 * ·) h2
    field_simp at this
    exact this
  have h4 : (1 : ℤ) = 23 * n := by
    exact_mod_cast h3
  omega

private lemma sum_e23_mul (a : ZMod 23) :
    ∑ x : ZMod 23, e23 (a * x) = if a = 0 then (23 : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [e23_zero]
  · have hshift : ∑ x : ZMod 23, e23 (a * x) = e23 a * ∑ x : ZMod 23, e23 (a * x) := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod 23)) (fun x ↦ e23 (a * x))).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [mul_add, e23_add, mul_comm]
    have hne : e23 a ≠ 1 := by
      intro heq
      have h1 : e23 1 = 1 := by
        have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
        have hmul : ∀ n : ℕ, e23 ((n : ZMod 23) * a) = 1 := by
          intro n
          induction n with
          | zero => simp [e23_zero]
          | succ k ih =>
            rw [Nat.cast_succ, add_mul, one_mul, e23_add, ih, heq, one_mul]
        have := hmul (a⁻¹).val
        simpa [ZMod.natCast_zmod_val, mul_comm, hinv] using this
      exact e23_one_ne_one h1
    have h0 : (1 - e23 a) * ∑ x : ZMod 23, e23 (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

private def chi23Val (a : ZMod 23) : ℤ :=
  if a = 0 then 0 else if a ^ 11 = 1 then 1 else -1

private noncomputable def chi23 (a : ZMod 23) : ℂ := (chi23Val a : ℂ)

private lemma chi23Val_mul (a b : ZMod 23) :
    chi23Val (a * b) = chi23Val a * chi23Val b := by
  revert a b; decide

private lemma chi23_mul (a b : ZMod 23) : chi23 (a * b) = chi23 a * chi23 b := by
  simp only [chi23, chi23Val_mul, Int.cast_mul]

private lemma chi23_one : chi23 1 = 1 := by
  simp only [chi23]
  have : chi23Val 1 = 1 := by decide
  rw [this]; norm_num

private lemma chi23_neg_one : chi23 (-1) = -1 := by
  simp only [chi23]
  have : chi23Val (-1) = -1 := by decide
  rw [this]; norm_num

private lemma chi23_inv (a : ZMod 23) : chi23 a⁻¹ = chi23 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hmul : chi23 a * chi23 a⁻¹ = 1 := by
      rw [← chi23_mul, mul_inv_cancel₀ ha, chi23_one]
    have hsq : chi23 a * chi23 a = 1 := by
      rw [← chi23_mul]
      have hsqVal : ∀ x : ZMod 23, x ≠ 0 → chi23Val (x * x) = 1 := by decide
      simp [chi23, hsqVal a ha]
    have hne : chi23 a ≠ 0 := left_ne_zero_of_mul_eq_one hsq
    apply mul_left_cancel₀ hne
    rw [hmul, hsq]

private lemma sum_e23_sq_add_neg :
    ∑ x : ZMod 23, e23 (x ^ 2) + ∑ x : ZMod 23, e23 (-(x ^ 2)) = 0 := by
  have h1 : ∀ f : ZMod 23 → ℂ,
      ∑ x : ZMod 23, f (x ^ 2) + ∑ x : ZMod 23, f (-(x ^ 2)) = 2 * ∑ y : ZMod 23, f y := by
    intro f
    have hcount : ∀ y : ZMod 23,
        ((Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card +
         (Finset.univ.filter (fun x : ZMod 23 ↦ -(x ^ 2) = y)).card) = 2 := by
      decide
    have hA : ∑ x : ZMod 23, f (x ^ 2) =
        ∑ y : ZMod 23, ((Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card : ℂ) * f y := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ZMod 23 ↦ x ^ 2) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])]
      simp [nsmul_eq_mul]
    have hB : ∑ x : ZMod 23, f (-(x ^ 2)) =
        ∑ y : ZMod 23, ((Finset.univ.filter (fun x : ZMod 23 ↦ -(x ^ 2) = y)).card : ℂ) * f y := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ZMod 23 ↦ -(x ^ 2)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])]
      simp [nsmul_eq_mul]
    rw [hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hc : (((Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card : ℂ) +
        ((Finset.univ.filter (fun x : ZMod 23 ↦ -(x ^ 2) = y)).card : ℂ)) = 2 := by
      exact_mod_cast hcount y
    rw [← add_mul, hc]
  rw [h1 e23]
  have hsum := sum_e23_mul 1
  have h10 : (1 : ZMod 23) ≠ 0 := by decide
  simp only [one_mul, h10, ↓reduceIte] at hsum
  rw [hsum, mul_zero]

private lemma gaussSum_re_eq_zero : (∑ x : ZMod 23, e23 (x ^ 2)).re = 0 := by
  have hconj : starRingEnd ℂ (∑ x : ZMod 23, e23 (x ^ 2)) = ∑ x : ZMod 23, e23 (-(x ^ 2)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ e23_conj (x ^ 2)
  have hadd := sum_e23_sq_add_neg
  rw [← hconj, Complex.add_conj] at hadd
  have : 2 * (∑ x : ZMod 23, e23 (x ^ 2)).re = 0 := by
    exact_mod_cast hadd
  linarith

private lemma gaussSum_mul_conj :
    (∑ x : ZMod 23, e23 (x ^ 2)) * starRingEnd ℂ (∑ x : ZMod 23, e23 (x ^ 2)) = 23 := by
  have hconj : starRingEnd ℂ (∑ x : ZMod 23, e23 (x ^ 2)) = ∑ y : ZMod 23, e23 (-(y ^ 2)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ e23_conj (y ^ 2)
  rw [hconj, Finset.sum_mul_sum]
  have heq : ∑ p : ZMod 23 × ZMod 23, e23 (p.1 ^ 2) * e23 (-(p.2 ^ 2)) =
      ∑ p : ZMod 23 × ZMod 23, e23 (p.1 * p.2) := by
    let e : ZMod 23 × ZMod 23 ≃ ZMod 23 × ZMod 23 :=
      { toFun := fun p ↦ (p.1 + p.2, p.1 - p.2)
        invFun := fun q ↦ ((12 : ZMod 23) * (q.1 + q.2), (12 : ZMod 23) * (q.1 - q.2))
        left_inv := fun p ↦ by
          have h2 : (12 : ZMod 23) * 2 = 1 := by decide
          ext <;> dsimp
          · linear_combination (p.1) * h2
          · linear_combination (p.2) * h2
        right_inv := fun q ↦ by
          have h2 : (12 : ZMod 23) * 2 = 1 := by decide
          ext <;> dsimp
          · linear_combination (q.1) * h2
          · linear_combination (q.2) * h2 }
    rw [← e.sum_comp (fun q : ZMod 23 × ZMod 23 ↦ e23 (q.1 * q.2))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [e]
    rw [← e23_add]
    congr 1
    ring
  rw [← Fintype.sum_prod_type', heq, Fintype.sum_prod_type]
  simp_rw [sum_e23_mul]
  simp

private lemma gaussSum_im_pos : 0 < (∑ x : ZMod 23, e23 (x ^ 2)).im := by
  have him : (∑ x : ZMod 23, e23 (x ^ 2)).im =
      ∑ x : ZMod 23, Real.sin (2 * Real.pi * ((x ^ 2 : ZMod 23).val : ℝ) / 23) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold e23
    have : 2 * (Real.pi : ℂ) * Complex.I * (((x ^ 2 : ZMod 23).val : ℕ) : ℂ) / 23 =
        ((2 * Real.pi * ((x ^ 2 : ZMod 23).val : ℝ) / 23 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  rw [him]
  have hfib : ∑ x : ZMod 23, Real.sin (2 * Real.pi * ((x ^ 2 : ZMod 23).val : ℝ) / 23) =
      ∑ y : ZMod 23, ((Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card : ℝ) *
        Real.sin (2 * Real.pi * (y.val : ℝ) / 23) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : ZMod 23 ↦ x ^ 2) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])]
    simp [nsmul_eq_mul]
  let QR : Finset (ZMod 23) := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
  have hcard : ∀ y : ZMod 23,
      (Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card =
        if y = 0 then 1 else if y ∈ QR then 2 else 0 := by
    decide
  rw [hfib]
  have hsum_QR : ∑ y : ZMod 23, ((Finset.univ.filter (fun x : ZMod 23 ↦ x ^ 2 = y)).card : ℝ) *
      Real.sin (2 * Real.pi * (y.val : ℝ) / 23) =
      2 * ∑ y ∈ QR, Real.sin (2 * Real.pi * (y.val : ℝ) / 23) := by
    simp_rw [hcard]
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ QR)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ 0 := by revert y hy; decide
      simp [hy0, hy]
    · intro y _ hy
      by_cases hy0 : y = 0
      · subst hy0; simp
      · simp [hy0, hy]
  rw [hsum_QR]
  have hexpand : ∑ y ∈ QR, Real.sin (2 * Real.pi * (y.val : ℝ) / 23) =
      Real.sin (2 * Real.pi * 1 / 23) + Real.sin (2 * Real.pi * 2 / 23) +
      Real.sin (2 * Real.pi * 3 / 23) + Real.sin (2 * Real.pi * 4 / 23) +
      Real.sin (2 * Real.pi * 6 / 23) + Real.sin (2 * Real.pi * 8 / 23) +
      Real.sin (2 * Real.pi * 9 / 23) + Real.sin (2 * Real.pi * 12 / 23) +
      Real.sin (2 * Real.pi * 13 / 23) + Real.sin (2 * Real.pi * 16 / 23) +
      Real.sin (2 * Real.pi * 18 / 23) := by
    have hQR : QR = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} := rfl
    rw [hQR]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
    have hv : (1 : ZMod 23).val = 1 ∧ (2 : ZMod 23).val = 2 ∧ (3 : ZMod 23).val = 3 ∧
      (4 : ZMod 23).val = 4 ∧ (6 : ZMod 23).val = 6 ∧ (8 : ZMod 23).val = 8 ∧
      (9 : ZMod 23).val = 9 ∧ (12 : ZMod 23).val = 12 ∧ (13 : ZMod 23).val = 13 ∧
      (16 : ZMod 23).val = 16 ∧ (18 : ZMod 23).val = 18 := by decide
    simp only [hv]
    norm_num
    ring
  rw [hexpand]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsym : ∀ k : ℝ, Real.sin (2 * Real.pi * (23 - k) / 23) = -Real.sin (2 * Real.pi * k / 23) := by
    intro k
    have : 2 * Real.pi * (23 - k) / 23 = 2 * Real.pi - 2 * Real.pi * k / 23 := by ring
    rw [this, Real.sin_two_pi_sub]
  have hrefl : ∀ k : ℝ, Real.sin (2 * Real.pi * k / 23) = Real.sin ((23 - 2 * k) * Real.pi / 23) := by
    intro k
    have : 2 * Real.pi * k / 23 = Real.pi - (23 - 2 * k) * Real.pi / 23 := by ring
    rw [this, Real.sin_pi_sub]
  have h12 : Real.sin (2 * Real.pi * 12 / 23) = -Real.sin (1 * Real.pi / 23) := by
    have := hsym 11
    norm_num at this
    rw [this, hrefl 11]; norm_num
  have h13 : Real.sin (2 * Real.pi * 13 / 23) = -Real.sin (3 * Real.pi / 23) := by
    have := hsym 10
    norm_num at this
    rw [this, hrefl 10]; norm_num
  have h16 : Real.sin (2 * Real.pi * 16 / 23) = -Real.sin (9 * Real.pi / 23) := by
    have := hsym 7
    norm_num at this
    rw [this, hrefl 7]; norm_num
  have h18 : Real.sin (2 * Real.pi * 18 / 23) = -Real.sin (10 * Real.pi / 23) := by
    have := hsym 5
    norm_num at this
    rw [this]; congr 1; ring
  have h6 : Real.sin (2 * Real.pi * 6 / 23) = Real.sin (11 * Real.pi / 23) := by
    rw [hrefl 6]; norm_num
  have h8 : Real.sin (2 * Real.pi * 8 / 23) = Real.sin (7 * Real.pi / 23) := by
    rw [hrefl 8]; norm_num
  have h9 : Real.sin (2 * Real.pi * 9 / 23) = Real.sin (5 * Real.pi / 23) := by
    rw [hrefl 9]; norm_num
  have h4 : Real.sin (2 * Real.pi * 4 / 23) = Real.sin (8 * Real.pi / 23) := by congr 1; ring
  have h3 : Real.sin (2 * Real.pi * 3 / 23) = Real.sin (6 * Real.pi / 23) := by congr 1; ring
  have h2 : Real.sin (2 * Real.pi * 2 / 23) = Real.sin (4 * Real.pi / 23) := by congr 1; ring
  have h1 : Real.sin (2 * Real.pi * 1 / 23) = Real.sin (2 * Real.pi / 23) := by congr 1; ring
  rw [h1, h2, h3, h4, h6, h8, h9, h12, h13, h16, h18]
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi / 2 → Real.sin a < Real.sin b := by
    intro a b ha hab hb
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ hab
  have ha1 : Real.sin (1 * Real.pi / 23) < Real.sin (5 * Real.pi / 23) :=
    hmono _ _ (by positivity) (by linarith) (by linarith)
  have ha2 : Real.sin (3 * Real.pi / 23) < Real.sin (7 * Real.pi / 23) :=
    hmono _ _ (by positivity) (by linarith) (by linarith)
  have ha3 : Real.sin (10 * Real.pi / 23) < Real.sin (11 * Real.pi / 23) :=
    hmono _ _ (by positivity) (by linarith) (by linarith)
  have hb1 : (1 / 2 : ℝ) < Real.sin (6 * Real.pi / 23) := by
    rw [← Real.sin_pi_div_six]
    exact hmono _ _ (by positivity) (by linarith) (by linarith)
  have hb2 : (1 / 2 : ℝ) < Real.sin (8 * Real.pi / 23) := by
    rw [← Real.sin_pi_div_six]
    exact hmono _ _ (by positivity) (by linarith) (by linarith)
  have hb3 : Real.sin (9 * Real.pi / 23) ≤ 1 := Real.sin_le_one _
  have hc1 : 0 < Real.sin (2 * Real.pi / 23) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc2 : 0 < Real.sin (4 * Real.pi / 23) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  linarith

private lemma gaussSum_one :
    ∑ x : ZMod 23, e23 (x ^ 2) = Complex.I * (Real.sqrt 23 : ℂ) := by
  set G := ∑ x : ZMod 23, e23 (x ^ 2)
  have hre : G.re = 0 := gaussSum_re_eq_zero
  have him_pos : 0 < G.im := gaussSum_im_pos
  have hmc : G * starRingEnd ℂ G = 23 := gaussSum_mul_conj
  have hsq : G.im ^ 2 = 23 := by
    have hnorm : G * starRingEnd ℂ G = ((G.re ^ 2 + G.im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply]
      push_cast; ring
    rw [hnorm, hre] at hmc
    have : (0 : ℝ) ^ 2 + G.im ^ 2 = 23 := by exact_mod_cast hmc
    linarith
  have him_eq : G.im = Real.sqrt 23 := by
    rw [← Real.sqrt_sq him_pos.le, hsq]
  apply Complex.ext
  · simp [hre]
  · simp [him_eq]

private lemma gaussSum_mul (a : ZMod 23) (ha : a ≠ 0) :
    ∑ x : ZMod 23, e23 (a * x ^ 2) = chi23 a * (Complex.I * (Real.sqrt 23 : ℂ)) := by
  have hcases : chi23Val a = 1 ∨ chi23Val a = -1 := by
    revert a ha; decide
  rcases hcases with h1 | hm1
  · have hsq : ∃ u : ZMod 23, u ≠ 0 ∧ u ^ 2 = a := by
      revert a ha h1; decide
    rcases hsq with ⟨u, hu, rfl⟩
    have hchi : chi23 (u ^ 2) = 1 := by simp [chi23, h1]
    rw [hchi, one_mul, ← gaussSum_one]
    let e : ZMod 23 ≃ ZMod 23 := Equiv.mulLeft₀ u hu
    rw [← e.sum_comp (fun x : ZMod 23 ↦ e23 (x ^ 2))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [e, Equiv.mulLeft₀_apply]; congr 1; ring
  · have hnsq : ∃ u : ZMod 23, u ≠ 0 ∧ -(u ^ 2) = a := by
      revert a ha hm1; decide
    rcases hnsq with ⟨u, hu, rfl⟩
    have hchi : chi23 (-(u ^ 2)) = -1 := by simp [chi23, hm1]
    rw [hchi, neg_one_mul, ← gaussSum_one]
    have hsum : ∑ x : ZMod 23, e23 (-(u ^ 2) * x ^ 2) = ∑ x : ZMod 23, e23 (-(x ^ 2)) := by
      let e : ZMod 23 ≃ ZMod 23 := Equiv.mulLeft₀ u hu
      rw [← e.sum_comp (fun x : ZMod 23 ↦ e23 (-(x ^ 2)))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [e, Equiv.mulLeft₀_apply]; congr 1; ring
    rw [hsum]
    linear_combination sum_e23_sq_add_neg

private lemma gaussSum_quadratic (a b : ZMod 23) (ha : a ≠ 0) :
    ∑ t : ZMod 23, e23 (a * t ^ 2 + b * t) =
      e23 (-(4 * a)⁻¹ * b ^ 2) * chi23 a * (Complex.I * (Real.sqrt 23 : ℂ)) := by
  have h2 : (2 : ZMod 23) ≠ 0 := by decide
  have h4 : (4 : ZMod 23) ≠ 0 := by decide
  let s : ZMod 23 := (2 * a)⁻¹ * b
  have hshift : ∑ t : ZMod 23, e23 (a * t ^ 2 + b * t) =
      ∑ t : ZMod 23, e23 (a * (t - s) ^ 2 + b * (t - s)) :=
    (Equiv.sum_comp (Equiv.subRight s) (fun t ↦ e23 (a * t ^ 2 + b * t))).symm
  rw [hshift]
  have hcompl : ∀ t : ZMod 23,
      a * (t - s) ^ 2 + b * (t - s) = -(4 * a)⁻¹ * b ^ 2 + a * t ^ 2 := by
    intro t
    have h2a : (2 : ZMod 23) * a ≠ 0 := mul_ne_zero h2 ha
    have h4a : (4 : ZMod 23) * a ≠ 0 := mul_ne_zero h4 ha
    dsimp only [s]
    field_simp [ha, h2, h4, h2a, h4a]
    ring
  simp_rw [hcompl, e23_add]
  rw [← Finset.mul_sum, gaussSum_mul a ha]
  ring

private noncomputable def weilMat (M : SL(2, ZMod 23)) : Matrix (ZMod 23) (ZMod 23) ℂ :=
  fun r s ↦
    if M 1 0 = 0 then
      if s = M 0 0 * r then chi23 (M 0 0) * e23 (M 0 0 * M 0 1 * r ^ 2) else 0
    else
      (chi23 (M 1 0) / (Complex.I * (Real.sqrt 23 : ℂ))) *
        e23 ((M 1 0)⁻¹ * (M 0 0 * r ^ 2 - 2 * r * s + M 1 1 * s ^ 2))

private lemma weilMat_one : weilMat 1 = 1 := by
  ext r s
  simp only [weilMat, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  simp [chi23_one, e23_zero, eq_comm]

private lemma isqrt23_sq : (Complex.I * (Real.sqrt 23 : ℂ)) ^ 2 = -23 := by
  rw [mul_pow, Complex.I_sq]
  have h : ((Real.sqrt 23 : ℂ)) ^ 2 = 23 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [h]; ring

private lemma isqrt23_ne_zero : (Complex.I * (Real.sqrt 23 : ℂ)) ≠ 0 := by
  apply mul_ne_zero Complex.I_ne_zero
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 23)).ne'

private lemma weilMat_mul (M1 M2 : SL(2, ZMod 23)) :
    weilMat (M1 * M2) = weilMat M1 * weilMat M2 := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [weilMat]
  set a1 : ZMod 23 := M1 0 0
  set b1 : ZMod 23 := M1 0 1
  set c1 : ZMod 23 := M1 1 0
  set d1 : ZMod 23 := M1 1 1
  set a2 : ZMod 23 := M2 0 0
  set b2 : ZMod 23 := M2 0 1
  set c2 : ZMod 23 := M2 1 0
  set d2 : ZMod 23 := M2 1 1
  set a : ZMod 23 := (M1 * M2) 0 0
  set b : ZMod 23 := (M1 * M2) 0 1
  set c : ZMod 23 := (M1 * M2) 1 0
  set d : ZMod 23 := (M1 * M2) 1 1
  have hdet1 : a1 * d1 - b1 * c1 = 1 := by
    rw [← Matrix.det_fin_two]; exact M1.2
  have hdet2 : a2 * d2 - b2 * c2 = 1 := by
    rw [← Matrix.det_fin_two]; exact M2.2
  have hdetM : a * d - b * c = 1 := by
    rw [← Matrix.det_fin_two]; exact (M1 * M2).2
  have ha : a = a1 * a2 + b1 * c2 := by
    simp [a, Matrix.mul_apply, Fin.sum_univ_two, a1, b1, a2, c2]
  have hb : b = a1 * b2 + b1 * d2 := by
    simp [b, Matrix.mul_apply, Fin.sum_univ_two, a1, b1, b2, d2]
  have hc : c = c1 * a2 + d1 * c2 := by
    simp [c, Matrix.mul_apply, Fin.sum_univ_two, c1, d1, a2, c2]
  have hd : d = c1 * b2 + d1 * d2 := by
    simp [d, Matrix.mul_apply, Fin.sum_univ_two, c1, d1, b2, d2]
  by_cases hc1 : c1 = 0 <;> by_cases hc2 : c2 = 0
  · -- Case 1: c1 = 0, c2 = 0
    have ha1d1 : a1 * d1 = 1 := by linear_combination hdet1 + b1 * hc1
    have ha2d2 : a2 * d2 = 1 := by linear_combination hdet2 + b2 * hc2
    have hc0 : c = 0 := by rw [hc, hc1, hc2]; ring
    simp only [hc0, hc1, hc2, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    have ha_eq : a = a1 * a2 := by rw [ha, hc2]; ring
    rw [ha_eq]
    by_cases hs : s = a1 * a2 * r
    · have hs' : s = a2 * (a1 * r) := by linear_combination hs
      rw [if_pos hs, if_pos hs', chi23_mul]
      have hexp : a1 * a2 * b * r ^ 2 = a1 * b1 * r ^ 2 + a2 * b2 * (a1 * r) ^ 2 := by
        rw [hb]
        linear_combination a1 * b1 * r ^ 2 * ha2d2
      rw [hexp, e23_add]
      ring
    · have hs' : s ≠ a2 * (a1 * r) := fun h ↦ hs (by linear_combination h)
      rw [if_neg hs, if_neg hs', mul_zero]
  · -- Case 2: c1 = 0, c2 ≠ 0
    have ha1d1 : a1 * d1 = 1 := by linear_combination hdet1 + b1 * hc1
    have hd1_ne : d1 ≠ 0 := right_ne_zero_of_mul_eq_one ha1d1
    have hc_eq : c = d1 * c2 := by rw [hc, hc1]; ring
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hd1_ne hc2
    simp only [hc1, hc2, hc_ne, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    have hchi : chi23 c = chi23 a1 * chi23 c2 := by
      rw [hc_eq, chi23_mul]
      have hd1_inv : d1 = a1⁻¹ := eq_inv_of_mul_eq_one_right ha1d1
      rw [hd1_inv, chi23_inv]
    have hexp : c⁻¹ * (a * r ^ 2 - 2 * r * s + d * s ^ 2) =
        a1 * b1 * r ^ 2 + c2⁻¹ * (a2 * (a1 * r) ^ 2 - 2 * (a1 * r) * s + d2 * s ^ 2) := by
      have hc_inv : c⁻¹ = a1 * c2⁻¹ := by
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [hc_eq]
        calc a1 * c2⁻¹ * (d1 * c2) = (a1 * d1) * (c2⁻¹ * c2) := by ring
          _ = 1 * 1 := by rw [ha1d1, inv_mul_cancel₀ hc2]
          _ = 1 := mul_one 1
      rw [hc_inv, ha, hd, hc1]
      field_simp [hc2]
      linear_combination (d2 * s ^ 2) * ha1d1
    rw [hchi, hexp, e23_add]
    ring
  · -- Case 3: c1 ≠ 0, c2 = 0
    have ha2d2 : a2 * d2 = 1 := by linear_combination hdet2 + b2 * hc2
    have ha2_ne : a2 ≠ 0 := left_ne_zero_of_mul_eq_one ha2d2
    have hc_eq : c = c1 * a2 := by rw [hc, hc2]; ring
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hc1 ha2_ne
    simp only [hc1, hc2, hc_ne, ↓reduceIte, mul_ite, mul_zero]
    have hts : ∀ t : ZMod 23, (s = a2 * t) ↔ (t = d2 * s) := fun t ↦ by
      constructor
      · intro h; rw [h]; linear_combination -t * ha2d2
      · intro h; rw [h]; linear_combination -s * ha2d2
    simp_rw [hts]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hchi : chi23 c = chi23 c1 * chi23 a2 := by rw [hc_eq, chi23_mul]
    have hexp : c⁻¹ * (a * r ^ 2 - 2 * r * s + d * s ^ 2) =
        c1⁻¹ * (a1 * r ^ 2 - 2 * r * (d2 * s) + d1 * (d2 * s) ^ 2) + a2 * b2 * (d2 * s) ^ 2 := by
      have hc_inv : c⁻¹ = d2 * c1⁻¹ := by
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [hc_eq]
        calc d2 * c1⁻¹ * (c1 * a2) = (a2 * d2) * (c1⁻¹ * c1) := by ring
          _ = 1 * 1 := by rw [ha2d2, inv_mul_cancel₀ hc1]
          _ = 1 := mul_one 1
      rw [hc_inv, ha, hd, hc2]
      field_simp [hc1]
      linear_combination (a1 * r ^ 2 - c1 * b2 * d2 * s ^ 2) * ha2d2
    rw [hchi, hexp, e23_add]
    ring
  · -- Case 4: c1 ≠ 0, c2 ≠ 0
    simp only [hc1, hc2, ↓reduceIte]
    have hterm : ∀ t : ZMod 23,
        (chi23 c1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
          e23 (c1⁻¹ * (a1 * r ^ 2 - 2 * r * t + d1 * t ^ 2)) *
        ((chi23 c2 / (Complex.I * (Real.sqrt 23 : ℂ))) *
          e23 (c2⁻¹ * (a2 * t ^ 2 - 2 * t * s + d2 * s ^ 2))) =
        (chi23 c1 * chi23 c2 / (-23 : ℂ)) * e23 (c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2) *
          e23 ((c1⁻¹ * c2⁻¹ * c) * t ^ 2 + (-2 * (c1⁻¹ * r + c2⁻¹ * s)) * t) := by
      intro t
      have hsq := isqrt23_sq
      have hcoef : (chi23 c1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
          (chi23 c2 / (Complex.I * (Real.sqrt 23 : ℂ))) = chi23 c1 * chi23 c2 / (-23 : ℂ) := by
        rw [div_mul_div_comm, ← sq, hsq]
      have hexp : c1⁻¹ * (a1 * r ^ 2 - 2 * r * t + d1 * t ^ 2) +
          c2⁻¹ * (a2 * t ^ 2 - 2 * t * s + d2 * s ^ 2) =
          (c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2) +
          ((c1⁻¹ * c2⁻¹ * c) * t ^ 2 + (-2 * (c1⁻¹ * r + c2⁻¹ * s)) * t) := by
        rw [hc]
        field_simp [hc1, hc2]
        ring
      calc (chi23 c1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
            e23 (c1⁻¹ * (a1 * r ^ 2 - 2 * r * t + d1 * t ^ 2)) *
            ((chi23 c2 / (Complex.I * (Real.sqrt 23 : ℂ))) *
            e23 (c2⁻¹ * (a2 * t ^ 2 - 2 * t * s + d2 * s ^ 2)))
          = ((chi23 c1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
            (chi23 c2 / (Complex.I * (Real.sqrt 23 : ℂ)))) *
            (e23 (c1⁻¹ * (a1 * r ^ 2 - 2 * r * t + d1 * t ^ 2)) *
            e23 (c2⁻¹ * (a2 * t ^ 2 - 2 * t * s + d2 * s ^ 2))) := by ring
        _ = (chi23 c1 * chi23 c2 / (-23 : ℂ)) *
            e23 (c1⁻¹ * (a1 * r ^ 2 - 2 * r * t + d1 * t ^ 2) +
                 c2⁻¹ * (a2 * t ^ 2 - 2 * t * s + d2 * s ^ 2)) := by rw [hcoef, ← e23_add]
        _ = _ := by rw [hexp, e23_add]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hc0 : c = 0
    · -- Case 4a: c = 0
      simp only [hc0, ↓reduceIte, mul_zero, zero_mul, zero_add]
      rw [sum_e23_mul]
      have ha_eq : c1 * a = -c2 := by
        have hc_eq : c1 * a2 + d1 * c2 = 0 := hc ▸ hc0
        rw [ha]
        linear_combination a1 * hc_eq - c2 * hdet1
      have ha_val : a = -(c2 * c1⁻¹) := by
        field_simp [hc1]
        linear_combination ha_eq
      have had1 : a * d = 1 := by linear_combination hdetM + b * hc0
      have hd_val : d = -(c1 * c2⁻¹) := by
        have hd_inv : d = a⁻¹ := eq_inv_of_mul_eq_one_right had1
        rw [hd_inv, ha_val]
        field_simp [hc1, hc2]
      have hcond : (-2 * (c1⁻¹ * r + c2⁻¹ * s) = 0) ↔ (s = a * r) := by
        have hneg2 : (-2 : ZMod 23) ≠ 0 := by decide
        rw [mul_eq_zero, or_iff_right hneg2, ha_val]
        constructor
        · intro h
          have : c2 * (c1⁻¹ * r + c2⁻¹ * s) = 0 := by rw [h, mul_zero]
          field_simp [hc1, hc2] at this ⊢
          linear_combination this
        · intro h
          rw [h]
          field_simp [hc1, hc2]
          ring
      by_cases hs : s = a * r
      · have hs0 : -2 * (c1⁻¹ * r + c2⁻¹ * s) = 0 := hcond.mpr hs
        rw [if_pos hs, if_pos hs0]
        have hchi : chi23 a = -(chi23 c1 * chi23 c2) := by
          have : a = (-1) * (c2 * c1⁻¹) := by rw [ha_val]; ring
          rw [this, chi23_mul, chi23_neg_one, chi23_mul, chi23_inv]
          ring
        have hexp : a * b * r ^ 2 = c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2 := by
          rw [hs]
          have hcb : c1 * b = a1 * d - d2 := by
            rw [hb, hd]
            linear_combination -d2 * hdet1
          have h1 : c1 ^ 2 * (a * b) = c1 * a1 + c2 * d2 := by
            calc c1 ^ 2 * (a * b) = (c1 * a) * (c1 * b) := by ring
              _ = (-c2) * (a1 * d - d2) := by rw [ha_eq, hcb]
              _ = -c2 * a1 * d + c2 * d2 := by ring
              _ = -c2 * a1 * (-(c1 * c2⁻¹)) + c2 * d2 := by rw [hd_val]
              _ = c1 * a1 + c2 * d2 := by field_simp [hc2]
          have h2 : c1 ^ 2 * a * b = c1 * a1 + c2 * d2 := by linear_combination h1
          rw [ha_val] at h2 ⊢
          field_simp [hc1, hc2] at h2 ⊢
          linear_combination r ^ 2 * h2
        rw [hchi, hexp]
        ring
      · have hs0 : -2 * (c1⁻¹ * r + c2⁻¹ * s) ≠ 0 := fun h ↦ hs (hcond.mp h)
        rw [if_neg hs, if_neg hs0, mul_zero]
    · -- Case 4b: c ≠ 0
      simp only [hc0, ↓reduceIte]
      have hα : c1⁻¹ * c2⁻¹ * c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero hc1) (inv_ne_zero hc2)) hc0
      rw [gaussSum_quadratic (c1⁻¹ * c2⁻¹ * c) (-2 * (c1⁻¹ * r + c2⁻¹ * s)) hα]
      have hchi : chi23 c1 * chi23 c2 * chi23 (c1⁻¹ * c2⁻¹ * c) = chi23 c := by
        rw [chi23_mul, chi23_mul, chi23_inv, chi23_inv]
        have hsqVal : ∀ x : ZMod 23, x ≠ 0 → chi23Val (x * x) = 1 := by decide
        have hc1_sq : chi23 c1 * chi23 c1 = 1 := by
          rw [← chi23_mul]; simp [chi23, hsqVal c1 hc1]
        have hc2_sq : chi23 c2 * chi23 c2 = 1 := by
          rw [← chi23_mul]; simp [chi23, hsqVal c2 hc2]
        calc chi23 c1 * chi23 c2 * (chi23 c1 * chi23 c2 * chi23 c)
            = (chi23 c1 * chi23 c1) * (chi23 c2 * chi23 c2) * chi23 c := by ring
          _ = 1 * 1 * chi23 c := by rw [hc1_sq, hc2_sq]
          _ = chi23 c := by ring
      have hfac : (Complex.I * (Real.sqrt 23 : ℂ)) / (-23 : ℂ) =
          1 / (Complex.I * (Real.sqrt 23 : ℂ)) := by
        have hne := isqrt23_ne_zero
        have hsq := isqrt23_sq
        field_simp [hne]
        linear_combination -hsq
      have hexp : c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2 +
          -(4 * (c1⁻¹ * c2⁻¹ * c))⁻¹ * (-2 * (c1⁻¹ * r + c2⁻¹ * s)) ^ 2 =
          c⁻¹ * (a * r ^ 2 - 2 * r * s + d * s ^ 2) := by
        have h4 : (4 : ZMod 23) ≠ 0 := by decide
        field_simp [hc1, hc2, hc0, h4]
        rw [ha, hc, hd]
        linear_combination 4 * c2 ^ 2 * r ^ 2 * hdet1 + 4 * c1 ^ 2 * s ^ 2 * hdet2
      have hreord : (chi23 c1 * chi23 c2 / (-23 : ℂ)) * e23 (c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2) *
          (e23 (-(4 * (c1⁻¹ * c2⁻¹ * c))⁻¹ * (-2 * (c1⁻¹ * r + c2⁻¹ * s)) ^ 2) *
          chi23 (c1⁻¹ * c2⁻¹ * c) * (Complex.I * (Real.sqrt 23 : ℂ))) =
          (chi23 c1 * chi23 c2 * chi23 (c1⁻¹ * c2⁻¹ * c)) *
          ((Complex.I * (Real.sqrt 23 : ℂ)) / (-23 : ℂ)) *
          (e23 (c1⁻¹ * a1 * r ^ 2 + c2⁻¹ * d2 * s ^ 2) *
          e23 (-(4 * (c1⁻¹ * c2⁻¹ * c))⁻¹ * (-2 * (c1⁻¹ * r + c2⁻¹ * s)) ^ 2)) := by ring
      rw [hreord, hchi, hfac, ← e23_add, hexp]
      ring

private noncomputable def weilRep : SL(2, ZMod 23) →* Matrix (ZMod 23) (ZMod 23) ℂ where
  toFun := weilMat
  map_one' := weilMat_one
  map_mul' := weilMat_mul

/-! ### Section 3: 1D shifted theta function via Mathlib jacobiTheta₂ -/

private noncomputable def theta1D (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * w) * jacobiTheta₂ ((a : ℂ) * w) w

private lemma summable_theta1D_term (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    Summable (fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (a : ℂ)) ^ 2 * w)) := by
  have h1 : Summable (fun n : ℤ ↦
      Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * w) *
        jacobiTheta₂_term n ((a : ℂ) * w) w) :=
    ((summable_jacobiTheta₂_term_iff ((a : ℂ) * w) w).mpr hw).mul_left _
  refine h1.congr fun n ↦ ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma theta1D_eq_tsum (a : ℝ) (w : ℂ) :
    theta1D a w = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (a : ℂ)) ^ 2 * w) := by
  unfold theta1D jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma theta1D_add_int (a : ℝ) (k : ℤ) (w : ℂ) :
    theta1D (a + (k : ℝ)) w = theta1D a w := by
  rw [theta1D_eq_tsum, theta1D_eq_tsum]
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Complex.ofReal_add, Complex.ofReal_intCast]
  congr 2
  ring

private lemma differentiableAt_theta1D_mul (a : ℝ) {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun τ : ℂ ↦ theta1D a ((c : ℂ) * τ)) w := by
  unfold theta1D
  have hcw : 0 < ((c : ℂ) * w).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hc hw
  have h1 : DifferentiableAt ℂ (fun τ : ℂ ↦
      Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * ((c : ℂ) * τ))) w := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun τ : ℂ ↦ jacobiTheta₂ ((a : ℂ) * ((c : ℂ) * τ)) ((c : ℂ) * τ)) w := by
    have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
        ((a : ℂ) * ((c : ℂ) * w), (c : ℂ) * w) :=
      (hasFDerivAt_jacobiTheta₂ ((a : ℂ) * ((c : ℂ) * w)) hcw).differentiableAt
    have hg : DifferentiableAt ℂ (fun τ : ℂ ↦ ((a : ℂ) * ((c : ℂ) * τ), (c : ℂ) * τ)) w := by
      fun_prop
    exact hf.comp w hg
  exact h1.mul h2

private lemma mdifferentiable_theta1D_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    MDiff (fun z : ℍ ↦ theta1D a ((c : ℂ) * (z : ℂ))) :=
  fun z ↦ (differentiableAt_theta1D_mul a hc z.2).mdifferentiableAt.comp z z.mdifferentiable_coe

private lemma ofReal_mul_cpow {c : ℝ} (hc : 0 < c) {b : ℂ} (hb : b ≠ 0) (r : ℂ) :
    ((c : ℂ) * b) ^ r = (c : ℂ) ^ r * b ^ r := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hb), Complex.log_ofReal_mul hc hb,
    Complex.ofReal_log hc.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hc', ← Complex.cpow_def_of_ne_zero hb]

private lemma ofReal_cpow_half {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt c : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hc, Real.sqrt_eq_rpow]

private lemma theta1D_S_transform (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℍ) :
    theta1D a ((c : ℂ) * (-(z : ℂ)⁻¹)) =
      1 / ((Real.sqrt c : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ (a : ℂ) ((z : ℂ) / (c : ℂ)) := by
  set w : ℂ := (c : ℂ) * (-(z : ℂ)⁻¹)
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hw : w ≠ 0 := mul_ne_zero hc' (neg_ne_zero.mpr (inv_ne_zero hz))
  have hIz : Complex.I / (z : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hz
  unfold theta1D
  rw [jacobiTheta₂_functional_equation ((a : ℂ) * w) w]
  have hexp : Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * w) *
      Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * w) ^ 2 / w) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (a : ℂ) ^ 2 * w +
        -Real.pi * Complex.I * ((a : ℂ) * w) ^ 2 / w = 0 := by
      field_simp [hw]
      ring
    rw [h0, Complex.exp_zero]
  have harg1 : (a : ℂ) * w / w = (a : ℂ) := mul_div_cancel_right₀ (a : ℂ) hw
  have harg2 : -1 / w = (z : ℂ) / (c : ℂ) := by
    dsimp only [w]
    field_simp [hc', hz]
  have harg3 : -Complex.I * w = (c : ℂ) * (Complex.I / (z : ℂ)) := by
    dsimp only [w]
    field_simp [hz]
  rw [harg1, harg2, harg3, ofReal_mul_cpow hc hIz, ofReal_cpow_half hc.le]
  calc Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * w) *
        (1 / ((Real.sqrt c : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * w) ^ 2 / w) *
        jacobiTheta₂ (a : ℂ) ((z : ℂ) / (c : ℂ)))
      = (Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * w) *
        Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * w) ^ 2 / w)) *
        (1 / ((Real.sqrt c : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ (a : ℂ) ((z : ℂ) / (c : ℂ))) := by ring
    _ = _ := by rw [hexp, one_mul]

private lemma norm_theta1D_term (n : ℤ) (b : ℝ) {c : ℝ} (z : ℍ) :
    ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (b : ℂ)) ^ 2 * ((c : ℂ) * (z : ℂ)))‖ =
      Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * (c * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  have h : Real.pi * Complex.I * ((n : ℂ) + (b : ℂ)) ^ 2 * ((c : ℂ) * (z : ℂ)) =
      (((Real.pi * ((n : ℝ) + b) ^ 2 * c : ℝ) : ℂ) * (z : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul]
  change -(Real.pi * ((n : ℝ) + b) ^ 2 * c * z.im) = -Real.pi * ((n : ℝ) + b) ^ 2 * (c * z.im)
  ring

private lemma tendsto_exp_div_one_sub_exp {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun z : ℍ ↦ Real.exp (-Real.pi * p * (c * z.im)) /
      (1 - Real.exp (-Real.pi * (c * z.im)))) atImInfty (nhds 0) := by
  have him : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := tendsto_comap
  have h1 : Tendsto (fun z : ℍ ↦ Real.exp (-Real.pi * p * (c * z.im))) atImInfty (nhds 0) := by
    have hneg : Tendsto (fun z : ℍ ↦ -Real.pi * p * (c * z.im)) atImInfty atBot := by
      have : (fun z : ℍ ↦ -Real.pi * p * (c * z.im)) =
          fun z : ℍ ↦ -(Real.pi * p * c * z.im) := by ext z; ring
      rw [this, tendsto_neg_atBot_iff]
      exact him.const_mul_atTop (by positivity)
    exact Real.tendsto_exp_atBot.comp hneg
  have h2 : Tendsto (fun z : ℍ ↦ 1 - Real.exp (-Real.pi * (c * z.im))) atImInfty (nhds 1) := by
    have hneg : Tendsto (fun z : ℍ ↦ -Real.pi * (c * z.im)) atImInfty atBot := by
      have : (fun z : ℍ ↦ -Real.pi * (c * z.im)) =
          fun z : ℍ ↦ -(Real.pi * c * z.im) := by ext z; ring
      rw [this, tendsto_neg_atBot_iff]
      exact him.const_mul_atTop (by positivity)
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
  simpa [Pi.div_def] using h1.div h2 one_ne_zero

private lemma tendsto_theta1D_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℍ ↦ theta1D a ((c : ℂ) * (z : ℂ))) atImInfty
      (nhds (if Int.fract a = 0 then (1 : ℂ) else 0)) := by
  set b : ℝ := Int.fract a
  have hb0 : 0 ≤ b := Int.fract_nonneg a
  have hb1 : b < 1 := Int.fract_lt_one a
  have hba : a = b + (⌊a⌋ : ℝ) := (Int.fract_add_floor a).symm
  have heq : (fun z : ℍ ↦ theta1D a ((c : ℂ) * (z : ℂ))) =
      fun z : ℍ ↦ theta1D b ((c : ℂ) * (z : ℂ)) := by
    ext z
    rw [hba, theta1D_add_int b ⌊a⌋]
  rw [heq]
  by_cases hbz : b = 0
  · rw [hbz]
    simp only [↓reduceIte]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ z : ℍ, ‖theta1D 0 ((c : ℂ) * (z : ℂ)) - 1‖ ≤
        2 * (Real.exp (-Real.pi * 1 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im)))) := by
      intro z
      have hcw : 0 < ((c : ℂ) * (z : ℂ)).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hc z.2
      have ht : 0 < c * z.im := mul_pos hc z.2
      let f : ℤ → ℂ := fun n ↦ Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (0 : ℝ)) ^ 2 * ((c : ℂ) * (z : ℂ)))
      have hf : Summable f := summable_theta1D_term 0 hcw
      have hnat_sum : Summable (fun n : ℕ ↦ f n) :=
        hf.comp_injective (fun _ _ h ↦ Int.ofNat_inj.mp h)
      have hneg_sum : Summable (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) :=
        hf.comp_injective (fun a b h ↦ by omega)
      have hsplit : theta1D 0 ((c : ℂ) * (z : ℂ)) =
          (∑' n : ℕ, f n) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
        rw [theta1D_eq_tsum 0]
        exact tsum_of_nat_of_neg_add_one hnat_sum hneg_sum
      have hpos : ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
        rw [hnat_sum.tsum_eq_zero_add]
        simp [f]
      have hsub : theta1D 0 ((c : ℂ) * (z : ℂ)) - 1 =
          (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
        rw [hsplit, hpos]; ring
      rw [hsub]
      have hnorm_pos : ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)‖ ≤
          Real.exp (-Real.pi * 1 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) := by
        have hF := HurwitzKernelBounds.F_nat_zero_le zero_le_one ht
        have hF_nonneg : 0 ≤ HurwitzKernelBounds.F_nat 0 1 (c * z.im) :=
          tsum_nonneg fun n ↦ by simp [HurwitzKernelBounds.f_nat]; positivity
        rw [Real.norm_of_nonneg hF_nonneg] at hF
        refine le_trans (norm_tsum_le_tsum_norm ((hnat_sum.comp_injective Nat.succ_injective).norm)) ?_
        refine le_trans (le_of_eq ?_) (by simpa [one_pow] using hF)
        unfold HurwitzKernelBounds.F_nat HurwitzKernelBounds.f_nat
        refine tsum_congr fun n ↦ ?_
        have := norm_theta1D_term ((n + 1 : ℕ) : ℤ) 0 (c := c) z
        simp only [f, pow_zero, one_mul, Nat.cast_add, Nat.cast_one, add_zero] at this ⊢
        push_cast at this ⊢
        exact this
      have hnorm_neg : ‖∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))‖ ≤
          Real.exp (-Real.pi * 1 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) := by
        have hF := HurwitzKernelBounds.F_nat_zero_le zero_le_one ht
        have hF_nonneg : 0 ≤ HurwitzKernelBounds.F_nat 0 1 (c * z.im) :=
          tsum_nonneg fun n ↦ by simp [HurwitzKernelBounds.f_nat]; positivity
        rw [Real.norm_of_nonneg hF_nonneg] at hF
        refine le_trans (norm_tsum_le_tsum_norm hneg_sum.norm) ?_
        refine le_trans (le_of_eq ?_) (by simpa [one_pow] using hF)
        unfold HurwitzKernelBounds.F_nat HurwitzKernelBounds.f_nat
        refine tsum_congr fun n ↦ ?_
        have := norm_theta1D_term (-((n + 1 : ℕ) : ℤ)) 0 (c := c) z
        simp only [f, pow_zero, one_mul, Int.cast_neg, Nat.cast_add,
          Nat.cast_one, add_zero, neg_sq] at this ⊢
        push_cast at this ⊢
        exact this
      calc ‖(∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))‖
          ≤ ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)‖ + ‖∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))‖ :=
            norm_add_le _ _
        _ ≤ _ := by linarith
    refine squeeze_zero (fun z ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_exp_div_one_sub_exp zero_lt_one hc).const_mul 2
  · simp only [hbz, ↓reduceIte]
    have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ z : ℍ, ‖theta1D b ((c : ℂ) * (z : ℂ))‖ ≤
        Real.exp (-Real.pi * b ^ 2 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) +
        Real.exp (-Real.pi * (1 - b) ^ 2 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) := by
      intro z
      have hcw : 0 < ((c : ℂ) * (z : ℂ)).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hc z.2
      have ht : 0 < c * z.im := mul_pos hc z.2
      let f : ℤ → ℂ := fun n ↦ Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (b : ℂ)) ^ 2 * ((c : ℂ) * (z : ℂ)))
      have hf : Summable f := summable_theta1D_term b hcw
      have hnat_sum : Summable (fun n : ℕ ↦ f n) :=
        hf.comp_injective (fun _ _ h ↦ Int.ofNat_inj.mp h)
      have hneg_sum : Summable (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) :=
        hf.comp_injective (fun a b h ↦ by omega)
      have hsplit : theta1D b ((c : ℂ) * (z : ℂ)) =
          (∑' n : ℕ, f n) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
        rw [theta1D_eq_tsum b]
        exact tsum_of_nat_of_neg_add_one hnat_sum hneg_sum
      rw [hsplit]
      have hnorm_pos : ‖∑' n : ℕ, f n‖ ≤
          Real.exp (-Real.pi * b ^ 2 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) := by
        have hF := HurwitzKernelBounds.F_nat_zero_le hb0 ht
        have hF_nonneg : 0 ≤ HurwitzKernelBounds.F_nat 0 b (c * z.im) :=
          tsum_nonneg fun n ↦ by simp [HurwitzKernelBounds.f_nat]; positivity
        rw [Real.norm_of_nonneg hF_nonneg] at hF
        refine le_trans (norm_tsum_le_tsum_norm hnat_sum.norm) ?_
        refine le_trans (le_of_eq ?_) hF
        unfold HurwitzKernelBounds.F_nat HurwitzKernelBounds.f_nat
        refine tsum_congr fun n ↦ ?_
        have := norm_theta1D_term (n : ℤ) b (c := c) z
        simpa [f] using this
      have hnorm_neg : ‖∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))‖ ≤
          Real.exp (-Real.pi * (1 - b) ^ 2 * (c * z.im)) / (1 - Real.exp (-Real.pi * (c * z.im))) := by
        have hF := HurwitzKernelBounds.F_nat_zero_le h1b_pos.le ht
        have hF_nonneg : 0 ≤ HurwitzKernelBounds.F_nat 0 (1 - b) (c * z.im) :=
          tsum_nonneg fun n ↦ by simp [HurwitzKernelBounds.f_nat]; positivity
        rw [Real.norm_of_nonneg hF_nonneg] at hF
        refine le_trans (norm_tsum_le_tsum_norm hneg_sum.norm) ?_
        refine le_trans (le_of_eq ?_) hF
        unfold HurwitzKernelBounds.F_nat HurwitzKernelBounds.f_nat
        refine tsum_congr fun n ↦ ?_
        have := norm_theta1D_term (-((n + 1 : ℕ) : ℤ)) b (c := c) z
        simp only [f, pow_zero, one_mul, Int.cast_neg, Nat.cast_add, Nat.cast_one] at this ⊢
        rw [this]
        congr 2
        push_cast
        ring
      exact (norm_add_le _ _).trans (add_le_add hnorm_pos hnorm_neg)
    refine squeeze_zero (fun z ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_exp_div_one_sub_exp (sq_pos_of_pos hb_pos) hc).add
      (tendsto_exp_div_one_sub_exp (sq_pos_of_pos h1b_pos) hc)

/-! ### Section 4: Binary theta functions, Weil transformation, and CuspForm (level 23) 1 -/

private def Q1 (u v : ℝ) : ℝ := u ^ 2 + u * v + 6 * v ^ 2
private def Q2 (u v : ℝ) : ℝ := 2 * u ^ 2 + u * v + 3 * v ^ 2

private noncomputable def Θ1 (r : ZMod 23) (z : ℍ) : ℂ :=
  ∑ j : Fin 2,
    theta1D ((j.val : ℝ) / 2) ((2 : ℂ) * (z : ℂ)) *
    theta1D ((j.val : ℝ) / 2 - (r.val : ℝ) / 23) ((46 : ℂ) * (z : ℂ))

private noncomputable def Θ2 (r : ZMod 23) (z : ℍ) : ℂ :=
  ∑ j : Fin 4,
    theta1D ((j.val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
    theta1D ((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ))

private lemma hasSum_prod_of_fintype {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → β → ℂ} {a : ι → ℂ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun p : ι × β ↦ f p.1 p.2) (∑ i, a i) := by
  have hg : ∀ i : ι, HasSum (fun p : ι × β ↦ if p.1 = i then f i p.2 else 0) (a i) := by
    intro i
    rw [← hasSum_subtype_iff_of_support_subset (s := {p : ι × β | p.1 = i}) (by
      intro p hp
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
      exact hp.1)]
    let e : β ≃ ({p : ι × β | p.1 = i} : Set (ι × β)) :=
      { toFun := fun b ↦ ⟨(i, b), rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨j, b⟩, hj⟩ ↦ by
          change j = i at hj
          subst hj; rfl }
    rw [← e.hasSum_iff]
    exact (h i).congr_fun fun b ↦ by simp [e]
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hg i
  refine hsum.congr_fun fun p ↦ ?_
  simp

private lemma hasSum_theta1D (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * ((n : ℂ) + (a : ℂ)) ^ 2 * w))
      (theta1D a w) := by
  rw [theta1D_eq_tsum]
  exact (summable_theta1D_term a hw).hasSum

private lemma hasSum_mul_complex {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.mpr hf.summable)
    (summable_norm_iff.mpr hg.summable))

private lemma im_ofReal_mul_pos {c : ℝ} (hc : 0 < c) (z : ℍ) :
    0 < ((c : ℂ) * (z : ℂ)).im := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos hc z.2

private lemma im_div_ofReal_pos {c : ℝ} (hc : 0 < c) (z : ℍ) :
    0 < ((z : ℂ) / (c : ℂ)).im := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv]
  exact im_ofReal_mul_pos (inv_pos.mpr hc) z

private def equiv1 : ℤ × ℤ ≃ Fin 2 × (ℤ × ℤ) where
  toFun p := (⟨(p.2 % 2).toNat, by omega⟩, (p.1 + p.2 / 2, p.2 / 2))
  invFun q := (q.2.1 - q.2.2, 2 * q.2.2 + (q.1.val : ℤ))
  left_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨⟨jv, hjv⟩, ⟨n, m⟩⟩ ↦ by ext <;> dsimp <;> omega

private def equiv2 : ℤ × ℤ ≃ Fin 4 × (ℤ × ℤ) where
  toFun p := (⟨(p.2 % 4).toNat, by omega⟩, (p.1 + p.2 / 4, p.2 / 4))
  invFun q := (q.2.1 - q.2.2, 4 * q.2.2 + (q.1.val : ℤ))
  left_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨⟨jv, hjv⟩, ⟨n, m⟩⟩ ↦ by ext <;> dsimp <;> omega

private lemma q1_exp_alg (z x m j r : ℂ) :
    Real.pi * Complex.I * ((x + m) + j / 2) ^ 2 * (2 * z) +
    Real.pi * Complex.I * (m + (j / 2 - r / 23)) ^ 2 * (46 * z) =
    2 * Real.pi * Complex.I * z *
      ((x + r / 23) ^ 2 + (x + r / 23) * ((2 * m + j) - 2 * r / 23) +
        6 * ((2 * m + j) - 2 * r / 23) ^ 2) := by
  ring

private lemma q2_exp_alg (z x m j r : ℂ) :
    Real.pi * Complex.I * ((x + m) + (j / 4 + r / 2)) ^ 2 * (4 * z) +
    Real.pi * Complex.I * (m + (j / 4 - 5 * r / 46)) ^ 2 * (92 * z) =
    2 * Real.pi * Complex.I * z *
      (2 * (x + 14 * r / 23) ^ 2 + (x + 14 * r / 23) * ((4 * m + j) - 10 * r / 23) +
        3 * ((4 * m + j) - 10 * r / 23) ^ 2) := by
  ring

private lemma hasSum_Θ1 (r : ZMod 23) (z : ℍ) :
    HasSum (fun p : ℤ × ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q1 ((p.1 : ℝ) + (r.val : ℝ) / 23) ((p.2 : ℝ) - 2 * (r.val : ℝ) / 23) : ℝ) : ℂ)))
      (Θ1 r z) := by
  have h2 : 0 < ((2 : ℂ) * (z : ℂ)).im := by
    simpa using im_ofReal_mul_pos (by norm_num : (0 : ℝ) < 2) z
  have h46 : 0 < ((46 : ℂ) * (z : ℂ)).im := by
    simpa using im_ofReal_mul_pos (by norm_num : (0 : ℝ) < 46) z
  have hprod (j : Fin 2) := hasSum_mul_complex
    (hasSum_theta1D ((j.val : ℝ) / 2) h2)
    (hasSum_theta1D ((j.val : ℝ) / 2 - (r.val : ℝ) / 23) h46)
  have hbig := hasSum_prod_of_fintype hprod
  have hreidx := (equiv1.hasSum_iff).mpr hbig
  refine hreidx.congr_fun fun ⟨x, y⟩ ↦ ?_
  simp only [Function.comp_apply, equiv1, Equiv.coe_fn_mk]
  rw [← Complex.exp_add]
  congr 1
  have hy : (y : ℂ) = 2 * ((y / 2 : ℤ) : ℂ) + (((y % 2).toNat : ℕ) : ℂ) := by
    have : y = 2 * (y / 2) + ((y % 2).toNat : ℤ) := by omega
    exact_mod_cast this
  unfold Q1
  push_cast
  rw [hy]
  exact (q1_exp_alg (z : ℂ) (x : ℂ) ((y / 2 : ℤ) : ℂ) (((y % 2).toNat : ℕ) : ℂ) (r.val : ℂ)).symm

private lemma hasSum_Θ2 (r : ZMod 23) (z : ℍ) :
    HasSum (fun p : ℤ × ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q2 ((p.1 : ℝ) + 14 * (r.val : ℝ) / 23) ((p.2 : ℝ) - 10 * (r.val : ℝ) / 23) : ℝ) : ℂ)))
      (Θ2 r z) := by
  have h4 : 0 < ((4 : ℂ) * (z : ℂ)).im := by
    simpa using im_ofReal_mul_pos (by norm_num : (0 : ℝ) < 4) z
  have h92 : 0 < ((92 : ℂ) * (z : ℂ)).im := by
    simpa using im_ofReal_mul_pos (by norm_num : (0 : ℝ) < 92) z
  have hprod (j : Fin 4) := hasSum_mul_complex
    (hasSum_theta1D ((j.val : ℝ) / 4 + (r.val : ℝ) / 2) h4)
    (hasSum_theta1D ((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) h92)
  have hbig := hasSum_prod_of_fintype hprod
  have hreidx := (equiv2.hasSum_iff).mpr hbig
  refine hreidx.congr_fun fun ⟨x, y⟩ ↦ ?_
  simp only [Function.comp_apply, equiv2, Equiv.coe_fn_mk]
  rw [← Complex.exp_add]
  congr 1
  have hy : (y : ℂ) = 4 * ((y / 4 : ℤ) : ℂ) + (((y % 4).toNat : ℕ) : ℂ) := by
    have : y = 4 * (y / 4) + ((y % 4).toNat : ℤ) := by omega
    exact_mod_cast this
  unfold Q2
  push_cast
  rw [hy]
  exact (q2_exp_alg (z : ℂ) (x : ℂ) ((y / 4 : ℤ) : ℂ) (((y % 4).toNat : ℕ) : ℂ) (r.val : ℂ)).symm

private lemma mdifferentiable_Θ1 (r : ZMod 23) : MDiff (Θ1 r) := by
  have hterm : ∀ j : Fin 2, MDiff (fun z : ℍ ↦
      theta1D ((j.val : ℝ) / 2) ((2 : ℂ) * (z : ℂ)) *
      theta1D ((j.val : ℝ) / 2 - (r.val : ℝ) / 23) ((46 : ℂ) * (z : ℂ))) :=
    fun j ↦ (mdifferentiable_theta1D_mul _ (by norm_num : (0 : ℝ) < 2)).mul
      (mdifferentiable_theta1D_mul _ (by norm_num : (0 : ℝ) < 46))
  have heq : Θ1 r =
      (fun z : ℍ ↦ theta1D (((0 : Fin 2).val : ℝ) / 2) ((2 : ℂ) * (z : ℂ)) *
        theta1D (((0 : Fin 2).val : ℝ) / 2 - (r.val : ℝ) / 23) ((46 : ℂ) * (z : ℂ))) +
      (fun z : ℍ ↦ theta1D (((1 : Fin 2).val : ℝ) / 2) ((2 : ℂ) * (z : ℂ)) *
        theta1D (((1 : Fin 2).val : ℝ) / 2 - (r.val : ℝ) / 23) ((46 : ℂ) * (z : ℂ))) := by
    ext z; simp [Θ1, Fin.sum_univ_two]
  rw [heq]
  exact (hterm 0).add (hterm 1)

private lemma mdifferentiable_Θ2 (r : ZMod 23) : MDiff (Θ2 r) := by
  have hterm : ∀ j : Fin 4, MDiff (fun z : ℍ ↦
      theta1D ((j.val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
      theta1D ((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ))) :=
    fun j ↦ (mdifferentiable_theta1D_mul _ (by norm_num : (0 : ℝ) < 4)).mul
      (mdifferentiable_theta1D_mul _ (by norm_num : (0 : ℝ) < 92))
  have heq : Θ2 r =
      ((fun z : ℍ ↦
        theta1D (((0 : Fin 4).val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
        theta1D (((0 : Fin 4).val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ))) +
       (fun z : ℍ ↦
        theta1D (((1 : Fin 4).val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
        theta1D (((1 : Fin 4).val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ)))) +
      ((fun z : ℍ ↦
        theta1D (((2 : Fin 4).val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
        theta1D (((2 : Fin 4).val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ))) +
       (fun z : ℍ ↦
        theta1D (((3 : Fin 4).val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * (z : ℂ)) *
        theta1D (((3 : Fin 4).val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * (z : ℂ)))) := by
    ext z
    simp only [Θ2, Fin.sum_univ_four, Pi.add_apply]
    ring
  rw [heq]
  exact ((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3))

private noncomputable def mod23 : SL(2, ℤ) →* SL(2, ZMod 23) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 23))

private lemma weilRep_T (r s : ZMod 23) :
    weilRep (mod23 ModularGroup.T) r s = if s = r then e23 (r ^ 2) else 0 := by
  simp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMat, mod23,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    ModularGroup.coe_T]
  simp [chi23_one]

private lemma weilRep_S (r s : ZMod 23) :
    weilRep (mod23 ModularGroup.S) r s =
      (1 / (Complex.I * (Real.sqrt 23 : ℂ))) * e23 (-(2 * r * s)) := by
  simp only [weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilMat, mod23,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    ModularGroup.coe_S]
  have h1ne : (1 : ZMod 23) ≠ 0 := by decide
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, map_one, h1ne, ↓reduceIte, chi23_one, inv_one, one_mul, zero_mul, zero_sub,
    add_zero]

private lemma denom_T (z : ℍ) : UpperHalfPlane.denom ModularGroup.T z = 1 := by
  simp [UpperHalfPlane.denom, ModularGroup.coe_T]

private lemma denom_S (z : ℍ) : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
  simp [UpperHalfPlane.denom, ModularGroup.coe_S]

private lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [inv_neg]

private lemma Θ1_T_transform (r : ZMod 23) :
    (Θ1 r ∣[(1 : ℤ)] ModularGroup.T) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.T) r s • Θ1 s := by
  ext z
  simp only [ModularForm.SL_slash_apply, denom_T, _root_.one_zpow, mul_one,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weilRep_T, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hTz : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul]
    simp [add_comm]
  have hLHS := hasSum_Θ1 r (ModularGroup.T • z)
  have hRHS := (hasSum_Θ1 r z).mul_left (e23 (r ^ 2))
  refine hLHS.unique (hRHS.congr_fun fun p ↦ ?_)
  rcases p with ⟨x, y⟩
  have he : e23 (r ^ 2) = Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℂ) ^ 2) / 23) := by
    have hsq : r ^ 2 = (((r.val : ℤ) ^ 2 : ℤ) : ZMod 23) := by simp
    rw [hsq, e23_intCast]
    push_cast; rfl
  rw [hTz, he, ← Complex.exp_add]
  have hint : 2 * Real.pi * Complex.I * ((z : ℂ) + 1) *
      ((Q1 ((x : ℝ) + (r.val : ℝ) / 23) ((y : ℝ) - 2 * (r.val : ℝ) / 23) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * ((r.val : ℂ) ^ 2) / 23 +
      2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q1 ((x : ℝ) + (r.val : ℝ) / 23) ((y : ℝ) - 2 * (r.val : ℝ) / 23) : ℝ) : ℂ)) +
      (((x ^ 2 + x * y + 6 * y ^ 2 - y * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold Q1; push_cast; ring
  rw [hint, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

private lemma Θ2_T_transform (r : ZMod 23) :
    (Θ2 r ∣[(1 : ℤ)] ModularGroup.T) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.T) r s • Θ2 s := by
  ext z
  simp only [ModularForm.SL_slash_apply, denom_T, _root_.one_zpow, mul_one,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weilRep_T, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hTz : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul]
    simp [add_comm]
  have hLHS := hasSum_Θ2 r (ModularGroup.T • z)
  have hRHS := (hasSum_Θ2 r z).mul_left (e23 (r ^ 2))
  refine hLHS.unique (hRHS.congr_fun fun p ↦ ?_)
  rcases p with ⟨x, y⟩
  have he : e23 (r ^ 2) = Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℂ) ^ 2) / 23) := by
    have hsq : r ^ 2 = (((r.val : ℤ) ^ 2 : ℤ) : ZMod 23) := by simp
    rw [hsq, e23_intCast]
    push_cast; rfl
  rw [hTz, he, ← Complex.exp_add]
  have hint : 2 * Real.pi * Complex.I * ((z : ℂ) + 1) *
      ((Q2 ((x : ℝ) + 14 * (r.val : ℝ) / 23) ((y : ℝ) - 10 * (r.val : ℝ) / 23) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * ((r.val : ℂ) ^ 2) / 23 +
      2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q2 ((x : ℝ) + 14 * (r.val : ℝ) / 23) ((y : ℝ) - 10 * (r.val : ℝ) / 23) : ℝ) : ℂ)) +
      (((2 * x ^ 2 + x * y + 3 * y ^ 2 + 2 * x * (r.val : ℤ) - 2 * y * (r.val : ℤ) +
        (r.val : ℤ) ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold Q2; push_cast; ring
  rw [hint, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

private lemma cexp_pi_I_int_add_one (k : ℤ) :
    (1 : ℂ) + Complex.exp (Real.pi * Complex.I * (k : ℂ)) =
      if k % 2 = 0 then 2 else 0 := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [if_pos h0]
    have hpow : Real.pi * Complex.I * (k : ℂ) = ((k / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : (k : ℂ) = 2 * ((k / 2 : ℤ) : ℂ) := by
        have : k = 2 * (k / 2) := by omega
        exact_mod_cast this
      rw [this]; ring
    rw [hpow, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
    norm_num
  · rw [if_neg (by omega)]
    have hpow : Real.pi * Complex.I * (k : ℂ) =
        ((k / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      have : (k : ℂ) = 2 * ((k / 2 : ℤ) : ℂ) + 1 := by
        have : k = 2 * (k / 2) + 1 := by omega
        exact_mod_cast this
      rw [this]; ring
    rw [hpow, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
      one_mul, Complex.exp_pi_mul_I]
    ring

private lemma cexp_pi_I_div_two_sum (k : ℤ) :
    (∑ j : Fin 4, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((j.val : ℂ) / 4))) =
      if k % 4 = 0 then 4 else 0 := by
  have hbase : ∀ j : Fin 4,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((j.val : ℂ) / 4)) =
      (Complex.exp (Real.pi * Complex.I * (k : ℂ) / 2)) ^ j.val := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hbase, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl]
  have hev : Complex.exp (Real.pi * Complex.I * (k : ℂ) / 2) =
      Complex.exp (Real.pi * Complex.I * ((k % 4 : ℤ) : ℂ) / 2) := by
    have hk : (k : ℂ) = 4 * ((k / 4 : ℤ) : ℂ) + ((k % 4 : ℤ) : ℂ) := by
      have : k = 4 * (k / 4) + k % 4 := by omega
      exact_mod_cast this
    rw [hk]
    have hsplit : Real.pi * Complex.I * (4 * ((k / 4 : ℤ) : ℂ) + ((k % 4 : ℤ) : ℂ)) / 2 =
        ((k / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        Real.pi * Complex.I * ((k % 4 : ℤ) : ℂ) / 2 := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
      one_mul]
  rw [hev]
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [if_pos h0, h0]; norm_num
  · rw [if_neg (by omega), h1]
    have hi : Complex.exp (Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 2) = Complex.I := by
      simpa [mul_comm, mul_div_assoc] using Complex.exp_pi_div_two_mul_I
    rw [hi]
    ring_nf; simp [Complex.I_sq]
  · rw [if_neg (by omega), h2]
    have hm1 : Complex.exp (Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 2) = -1 := by
      have : Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 2 = Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hm1]; norm_num
  · rw [if_neg (by omega), h3]
    have hmi : Complex.exp (Real.pi * Complex.I * ((3 : ℤ) : ℂ) / 2) = -Complex.I := by
      have : Real.pi * Complex.I * ((3 : ℤ) : ℂ) / 2 =
          Real.pi * Complex.I + Real.pi / 2 * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
      ring
    rw [hmi]
    ring_nf; simp [Complex.I_sq]; ring

private lemma cpow_half_mul_half {u : ℂ} (hu : u ≠ 0) :
    u ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ) = u := by
  rw [← Complex.cpow_add _ _ hu]
  norm_num

private lemma prefactor_S_mul {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (z : ℍ) :
    (1 / ((Real.sqrt c1 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) *
    (1 / ((Real.sqrt c2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) * (z : ℂ)⁻¹ =
    1 / (Complex.I * (Real.sqrt (c1 * c2) : ℂ)) := by
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hIz : Complex.I / (z : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hz
  have hsq : (Real.sqrt c1 : ℂ) * (Real.sqrt c2 : ℂ) = (Real.sqrt (c1 * c2) : ℂ) := by
    norm_cast
    exact (Real.sqrt_mul hc1.le c2).symm
  have h1 : ((Real.sqrt c1 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
      ((Real.sqrt c2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) =
      (Real.sqrt (c1 * c2) : ℂ) * (Complex.I / (z : ℂ)) := by
    calc ((Real.sqrt c1 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
          ((Real.sqrt c2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))
        = ((Real.sqrt c1 : ℂ) * (Real.sqrt c2 : ℂ)) *
          ((Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) := by ring
      _ = (Real.sqrt (c1 * c2) : ℂ) * (Complex.I / (z : ℂ)) := by rw [hsq, cpow_half_mul_half hIz]
  have hsq_ne : (Real.sqrt (c1 * c2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hc1 hc2)).ne'
  calc (1 / ((Real.sqrt c1 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) *
        (1 / ((Real.sqrt c2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) * (z : ℂ)⁻¹
      = (1 / (((Real.sqrt c1 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
        ((Real.sqrt c2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)))) * (z : ℂ)⁻¹ := by ring
    _ = (1 / ((Real.sqrt (c1 * c2) : ℂ) * (Complex.I / (z : ℂ)))) * (z : ℂ)⁻¹ := by rw [h1]
    _ = 1 / (Complex.I * (Real.sqrt (c1 * c2) : ℂ)) := by
        field_simp [hz, hsq_ne, Complex.I_ne_zero]

set_option maxHeartbeats 800000 in
private lemma Θ1_S_transform (r : ZMod 23) :
    (Θ1 r ∣[(1 : ℤ)] ModularGroup.S) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.S) r s • Θ1 s := by
  ext z
  simp only [ModularForm.SL_slash_apply, denom_S, _root_.zpow_neg_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, weilRep_S]
  unfold Θ1
  simp_rw [coe_S_smul]
  have htrans : ∀ j : Fin 2,
      theta1D ((j.val : ℝ) / 2) ((2 : ℂ) * -(z : ℂ)⁻¹) *
      theta1D ((j.val : ℝ) / 2 - (r.val : ℝ) / 23) ((46 : ℂ) * -(z : ℂ)⁻¹) * (z : ℂ)⁻¹ =
      (1 / (2 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
      (jacobiTheta₂ (((j.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (2 : ℂ)) *
       jacobiTheta₂ (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) ((z : ℂ) / (46 : ℂ))) := by
    intro j
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        show (46 : ℂ) = ((46 : ℝ) : ℂ) by norm_num,
        theta1D_S_transform _ (by norm_num : (0 : ℝ) < 2) z,
        theta1D_S_transform _ (by norm_num : (0 : ℝ) < 46) z]
    have hpref := prefactor_S_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 46) z
    have hsqrt : Real.sqrt (2 * 46) = 2 * Real.sqrt 23 := by
      rw [show (2 * 46 : ℝ) = 2 ^ 2 * 23 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hpref
    calc (1 / ((Real.sqrt 2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
            jacobiTheta₂ (((j.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / ((2 : ℝ) : ℂ))) *
          (1 / ((Real.sqrt 46 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
            jacobiTheta₂ (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) ((z : ℂ) / ((46 : ℝ) : ℂ))) *
          (z : ℂ)⁻¹
        = ((1 / ((Real.sqrt 2 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) *
           (1 / ((Real.sqrt 46 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) * (z : ℂ)⁻¹) *
          (jacobiTheta₂ (((j.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / ((2 : ℝ) : ℂ)) *
           jacobiTheta₂ (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) ((z : ℂ) / ((46 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hpref]; push_cast; ring
  rw [Finset.sum_mul]
  simp_rw [htrans, ← Finset.mul_sum]
  have h2im : 0 < ((z : ℂ) / (2 : ℂ)).im := by
    simpa using im_div_ofReal_pos (by norm_num : (0 : ℝ) < 2) z
  have h46im : 0 < ((z : ℂ) / (46 : ℂ)).im := by
    simpa using im_div_ofReal_pos (by norm_num : (0 : ℝ) < 46) z
  have hJ (j : Fin 2) := hasSum_mul_complex
    (hasSum_jacobiTheta₂_term (((j.val : ℝ) / 2 : ℝ) : ℂ) h2im)
    (hasSum_jacobiTheta₂_term (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) h46im)
  have hLHS_sum : HasSum (fun q : ℤ × ℤ ↦
      (if (q.1 + q.2) % 2 = 0 then
        (1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (q.2 : ℂ) * (r.val : ℂ) / 23 +
          Real.pi * Complex.I * (z : ℂ) * ((q.1 : ℂ) ^ 2 / 2 + (q.2 : ℂ) ^ 2 / 46))
      else 0))
      ((1 / (2 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
        ∑ j : Fin 2,
          jacobiTheta₂ (((j.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (2 : ℂ)) *
          jacobiTheta₂ (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) ((z : ℂ) / (46 : ℂ))) := by
    have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ hJ j).mul_left
      (1 / (2 * (Complex.I * (Real.sqrt 23 : ℂ))))
    refine hsum.congr_fun fun ⟨n, m⟩ ↦ ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      jacobiTheta₂_term]
    have ht0 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((0 : ℝ) / 2 : ℝ) : ℂ) +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * ((z : ℂ) / 2)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((0 : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) +
        Real.pi * Complex.I * (m : ℂ) ^ 2 * ((z : ℂ) / 46)) =
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / 23 +
          Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 2 + (m : ℂ) ^ 2 / 46)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have ht1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((1 : ℝ) / 2 : ℝ) : ℂ) +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * ((z : ℂ) / 2)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((1 : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) +
        Real.pi * Complex.I * (m : ℂ) ^ 2 * ((z : ℂ) / 46)) =
        Complex.exp (Real.pi * Complex.I * ((n + m : ℤ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / 23 +
          Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 2 + (m : ℂ) ^ 2 / 46)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [ht0, ht1]
    have hfac : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / 23 +
        Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 2 + (m : ℂ) ^ 2 / 46)) +
        Complex.exp (Real.pi * Complex.I * ((n + m : ℤ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / 23 +
          Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 2 + (m : ℂ) ^ 2 / 46)) =
        (1 + Complex.exp (Real.pi * Complex.I * ((n + m : ℤ) : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / 23 +
          Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 2 + (m : ℂ) ^ 2 / 46)) := by ring
    rw [hfac, cexp_pi_I_int_add_one (n + m)]
    split_ifs <;> ring
  have hLHS_sub : HasSum (fun q : {q : ℤ × ℤ // (q.1 + q.2) % 2 = 0} ↦
      (1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * (q.1.2 : ℂ) * (r.val : ℂ) / 23 +
        Real.pi * Complex.I * (z : ℂ) * ((q.1.1 : ℂ) ^ 2 / 2 + (q.1.2 : ℂ) ^ 2 / 46)))
      ((1 / (2 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
        ∑ j : Fin 2,
          jacobiTheta₂ (((j.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (2 : ℂ)) *
          jacobiTheta₂ (((j.val : ℝ) / 2 - (r.val : ℝ) / 23 : ℝ) : ℂ) ((z : ℂ) / (46 : ℂ))) := by
    have h := (hasSum_subtype_iff_of_support_subset
      (s := {q : ℤ × ℤ | (q.1 + q.2) % 2 = 0}) (by
        intro q hq
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
        exact hq.1)).mpr hLHS_sum
    refine h.congr_fun fun ⟨q, hq⟩ ↦ ?_
    change (q.1 + q.2) % 2 = 0 at hq
    simp [hq]
  let σ : ZMod 23 × (ℤ × ℤ) ≃ {q : ℤ × ℤ // (q.1 + q.2) % 2 = 0} :=
    { toFun := fun ⟨s, ⟨x, y⟩⟩ ↦ ⟨(2 * x + y, 2 * (s.val : ℤ) - 23 * y), by omega⟩
      invFun := fun ⟨⟨n, m⟩, _⟩ ↦
        let s : ZMod 23 := (12 : ZMod 23) * (m : ZMod 23)
        let y : ℤ := (2 * (s.val : ℤ) - m) / 23
        let x : ℤ := (n - y) / 2
        (s, (x, y))
      left_inv := fun ⟨s, ⟨x, y⟩⟩ ↦ by
        have h12 : (12 : ZMod 23) * 2 = 1 := by decide
        have hs : (12 : ZMod 23) * ((2 * (s.val : ℤ) - 23 * y : ℤ) : ZMod 23) = s := by
          push_cast
          have h23 : (23 : ZMod 23) = 0 := by decide
          rw [h23, zero_mul, sub_zero, ZMod.natCast_zmod_val]
          linear_combination s * h12
        dsimp only
        rw [hs]
        ext
        · rfl
        · dsimp; omega
        · dsimp; omega
      right_inv := fun ⟨⟨n, m⟩, hnm⟩ ↦ by
        dsimp only
        set s : ZMod 23 := (12 : ZMod 23) * (m : ZMod 23)
        have h212 : (2 : ZMod 23) * 12 = 1 := by decide
        have hmod : ((2 * (s.val : ℤ) - m : ℤ) : ZMod 23) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp only [s]
          linear_combination (m : ZMod 23) * h212
        have hdvd23 : ((23 : ℕ) : ℤ) ∣ 2 * (s.val : ℤ) - m :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
        rcases hdvd23 with ⟨y0, hy0⟩
        have hy_eq : (2 * (s.val : ℤ) - m) / 23 = y0 := by omega
        apply Subtype.ext
        ext <;> dsimp <;> omega }
  have hLHS_reidx := (σ.hasSum_iff).mpr hLHS_sub
  have hRHS_sum : HasSum (fun p : ZMod 23 × (ℤ × ℤ) ↦
      ((1 / (Complex.I * (Real.sqrt 23 : ℂ))) * e23 (-(2 * r * p.1))) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q1 ((p.2.1 : ℝ) + (p.1.val : ℝ) / 23) ((p.2.2 : ℝ) - 2 * (p.1.val : ℝ) / 23) : ℝ) : ℂ)))
      (∑ s : ZMod 23, ((1 / (Complex.I * (Real.sqrt 23 : ℂ))) * e23 (-(2 * r * s))) * Θ1 s z) :=
    hasSum_prod_of_fintype fun s ↦ (hasSum_Θ1 s z).mul_left _
  refine hLHS_reidx.unique (hRHS_sum.congr_fun fun ⟨s, ⟨x, y⟩⟩ ↦ ?_)
  simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
  have he : e23 (-(2 * r * s)) =
      Complex.exp (-2 * Real.pi * Complex.I * (2 * (s.val : ℤ) - 23 * y : ℂ) * (r.val : ℂ) / 23) := by
    have hcast : -(2 * r * s) = ((-(2 * (r.val : ℤ) * (s.val : ℤ)) : ℤ) : ZMod 23) := by
      push_cast; simp
    rw [hcast, e23_intCast]
    have hdiff : -2 * Real.pi * Complex.I * ((2 * (s.val : ℤ) - 23 * y : ℤ) : ℂ) * (r.val : ℂ) / 23 =
        2 * Real.pi * Complex.I * ((-(2 * (r.val : ℤ) * (s.val : ℤ)) : ℤ) : ℂ) / 23 +
        ((y * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hcast2 : (2 * (s.val : ℤ) - 23 * y : ℂ) = ((2 * (s.val : ℤ) - 23 * y : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast2, hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
      _root_.one_zpow, mul_one]
  rw [he, mul_assoc (1 / (Complex.I * (Real.sqrt 23 : ℂ))), ← Complex.exp_add]
  congr 2
  unfold Q1
  push_cast
  ring

set_option maxHeartbeats 800000 in
private lemma Θ2_S_transform (r : ZMod 23) :
    (Θ2 r ∣[(1 : ℤ)] ModularGroup.S) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.S) r s • Θ2 s := by
  ext z
  simp only [ModularForm.SL_slash_apply, denom_S, _root_.zpow_neg_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, weilRep_S]
  unfold Θ2
  simp_rw [coe_S_smul]
  have htrans : ∀ j : Fin 4,
      theta1D ((j.val : ℝ) / 4 + (r.val : ℝ) / 2) ((4 : ℂ) * -(z : ℂ)⁻¹) *
      theta1D ((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46) ((92 : ℂ) * -(z : ℂ)⁻¹) * (z : ℂ)⁻¹ =
      (1 / (4 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
      (jacobiTheta₂ (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (4 : ℂ)) *
       jacobiTheta₂ (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / (92 : ℂ))) := by
    intro j
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        show (92 : ℂ) = ((92 : ℝ) : ℂ) by norm_num,
        theta1D_S_transform _ (by norm_num : (0 : ℝ) < 4) z,
        theta1D_S_transform _ (by norm_num : (0 : ℝ) < 92) z]
    have hpref := prefactor_S_mul (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 92) z
    have hsqrt : Real.sqrt (4 * 92) = 4 * Real.sqrt 23 := by
      rw [show (4 * 92 : ℝ) = 4 ^ 2 * 23 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hpref
    calc (1 / ((Real.sqrt 4 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
            jacobiTheta₂ (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / ((4 : ℝ) : ℂ))) *
          (1 / ((Real.sqrt 92 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ)) *
            jacobiTheta₂ (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / ((92 : ℝ) : ℂ))) *
          (z : ℂ)⁻¹
        = ((1 / ((Real.sqrt 4 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) *
           (1 / ((Real.sqrt 92 : ℂ) * (Complex.I / (z : ℂ)) ^ (1 / 2 : ℂ))) * (z : ℂ)⁻¹) *
          (jacobiTheta₂ (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / ((4 : ℝ) : ℂ)) *
           jacobiTheta₂ (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / ((92 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hpref]; push_cast; ring
  rw [Finset.sum_mul]
  simp_rw [htrans, ← Finset.mul_sum]
  have h4im : 0 < ((z : ℂ) / (4 : ℂ)).im := by
    simpa using im_div_ofReal_pos (by norm_num : (0 : ℝ) < 4) z
  have h92im : 0 < ((z : ℂ) / (92 : ℂ)).im := by
    simpa using im_div_ofReal_pos (by norm_num : (0 : ℝ) < 92) z
  have hJ (j : Fin 4) := hasSum_mul_complex
    (hasSum_jacobiTheta₂_term (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) h4im)
    (hasSum_jacobiTheta₂_term (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) h92im)
  have hLHS_sum : HasSum (fun q : ℤ × ℤ ↦
      (if (q.1 + q.2) % 4 = 0 then
        (1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (23 * (q.1 : ℂ) - 5 * (q.2 : ℂ)) / 46 +
          Real.pi * Complex.I * (z : ℂ) * ((q.1 : ℂ) ^ 2 / 4 + (q.2 : ℂ) ^ 2 / 92))
      else 0))
      ((1 / (4 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
        ∑ j : Fin 4,
          jacobiTheta₂ (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (4 : ℂ)) *
          jacobiTheta₂ (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / (92 : ℂ))) := by
    have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ hJ j).mul_left
      (1 / (4 * (Complex.I * (Real.sqrt 23 : ℂ))))
    refine hsum.congr_fun fun ⟨n, m⟩ ↦ ?_
    have hsplit : ∀ j : Fin 4,
        jacobiTheta₂_term n (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (4 : ℂ)) *
        jacobiTheta₂_term m (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / (92 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((n + m : ℤ) : ℂ) * ((j.val : ℂ) / 4)) *
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (23 * (n : ℂ) - 5 * (m : ℂ)) / 46 +
          Real.pi * Complex.I * (z : ℂ) * ((n : ℂ) ^ 2 / 4 + (m : ℂ) ^ 2 / 92)) := by
      intro j
      simp only [jacobiTheta₂_term, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hsplit, ← Finset.sum_mul, cexp_pi_I_div_two_sum (n + m)]
    split_ifs <;> ring
  have hLHS_sub : HasSum (fun q : {q : ℤ × ℤ // (q.1 + q.2) % 4 = 0} ↦
      (1 / (Complex.I * (Real.sqrt 23 : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (23 * (q.1.1 : ℂ) - 5 * (q.1.2 : ℂ)) / 46 +
        Real.pi * Complex.I * (z : ℂ) * ((q.1.1 : ℂ) ^ 2 / 4 + (q.1.2 : ℂ) ^ 2 / 92)))
      ((1 / (4 * (Complex.I * (Real.sqrt 23 : ℂ)))) *
        ∑ j : Fin 4,
          jacobiTheta₂ (((j.val : ℝ) / 4 + (r.val : ℝ) / 2 : ℝ) : ℂ) ((z : ℂ) / (4 : ℂ)) *
          jacobiTheta₂ (((j.val : ℝ) / 4 - 5 * (r.val : ℝ) / 46 : ℝ) : ℂ) ((z : ℂ) / (92 : ℂ))) := by
    have h := (hasSum_subtype_iff_of_support_subset
      (s := {q : ℤ × ℤ | (q.1 + q.2) % 4 = 0}) (by
        intro q hq
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
        exact hq.1)).mpr hLHS_sum
    refine h.congr_fun fun ⟨q, hq⟩ ↦ ?_
    change (q.1 + q.2) % 4 = 0 at hq
    simp only [Function.comp_apply, if_pos hq]
  let σ : ZMod 23 × (ℤ × ℤ) ≃ {q : ℤ × ℤ // (q.1 + q.2) % 4 = 0} :=
    { toFun := fun ⟨s, ⟨x, y⟩⟩ ↦
        ⟨(-(4 * x + y + 2 * (s.val : ℤ)), 10 * (s.val : ℤ) - 23 * y), by omega⟩
      invFun := fun ⟨⟨n, m⟩, _⟩ ↦
        let s : ZMod 23 := (7 : ZMod 23) * (m : ZMod 23)
        let y : ℤ := (10 * (s.val : ℤ) - m) / 23
        let x : ℤ := -(n + y + 2 * (s.val : ℤ)) / 4
        (s, (x, y))
      left_inv := fun ⟨s, ⟨x, y⟩⟩ ↦ by
        have h710 : (7 : ZMod 23) * 10 = 1 := by decide
        have hs : (7 : ZMod 23) * ((10 * (s.val : ℤ) - 23 * y : ℤ) : ZMod 23) = s := by
          push_cast
          have h23 : (23 : ZMod 23) = 0 := by decide
          rw [h23, zero_mul, sub_zero, ZMod.natCast_zmod_val]
          linear_combination s * h710
        dsimp only
        rw [hs]
        ext
        · rfl
        · dsimp; omega
        · dsimp; omega
      right_inv := fun ⟨⟨n, m⟩, hnm⟩ ↦ by
        dsimp only
        set s : ZMod 23 := (7 : ZMod 23) * (m : ZMod 23)
        have h107 : (10 : ZMod 23) * 7 = 1 := by decide
        have hmod : ((10 * (s.val : ℤ) - m : ℤ) : ZMod 23) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp only [s]
          linear_combination (m : ZMod 23) * h107
        have hdvd23 : ((23 : ℕ) : ℤ) ∣ 10 * (s.val : ℤ) - m :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
        rcases hdvd23 with ⟨y0, hy0⟩
        have hy_eq : (10 * (s.val : ℤ) - m) / 23 = y0 := by omega
        apply Subtype.ext
        ext <;> dsimp <;> omega }
  have hLHS_reidx := (σ.hasSum_iff).mpr hLHS_sub
  have hRHS_sum : HasSum (fun p : ZMod 23 × (ℤ × ℤ) ↦
      ((1 / (Complex.I * (Real.sqrt 23 : ℂ))) * e23 (-(2 * r * p.1))) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) *
        ((Q2 ((p.2.1 : ℝ) + 14 * (p.1.val : ℝ) / 23) ((p.2.2 : ℝ) - 10 * (p.1.val : ℝ) / 23) : ℝ) : ℂ)))
      (∑ s : ZMod 23, ((1 / (Complex.I * (Real.sqrt 23 : ℂ))) * e23 (-(2 * r * s))) * Θ2 s z) :=
    hasSum_prod_of_fintype fun s ↦ (hasSum_Θ2 s z).mul_left _
  refine hLHS_reidx.unique (hRHS_sum.congr_fun fun ⟨s, ⟨x, y⟩⟩ ↦ ?_)
  simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
  have he : e23 (-(2 * r * s)) =
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) *
        (23 * ((-(4 * x + y + 2 * (s.val : ℤ)) : ℤ) : ℂ) -
         5 * ((10 * (s.val : ℤ) - 23 * y : ℤ) : ℂ)) / 46) := by
    have hcast : -(2 * r * s) = ((-(2 * (r.val : ℤ) * (s.val : ℤ)) : ℤ) : ZMod 23) := by
      push_cast; simp
    rw [hcast, e23_intCast]
    have hdiff : 2 * Real.pi * Complex.I * (r.val : ℂ) *
        (23 * ((-(4 * x + y + 2 * (s.val : ℤ)) : ℤ) : ℂ) -
         5 * ((10 * (s.val : ℤ) - 23 * y : ℤ) : ℂ)) / 46 =
        2 * Real.pi * Complex.I * ((-(2 * (r.val : ℤ) * (s.val : ℤ)) : ℤ) : ℂ) / 23 +
        (((-2 * x + 2 * y - 2 * (s.val : ℤ)) * (r.val : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
      _root_.one_zpow, mul_one]
  rw [he, mul_assoc (1 / (Complex.I * (Real.sqrt 23 : ℂ))), ← Complex.exp_add]
  congr 2
  unfold Q2
  push_cast
  ring

private lemma weil_transform_of_S_T (Θ : ZMod 23 → ℍ → ℂ)
    (hS : ∀ r : ZMod 23, (Θ r ∣[(1 : ℤ)] ModularGroup.S) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.S) r s • Θ s)
    (hT : ∀ r : ZMod 23, (Θ r ∣[(1 : ℤ)] ModularGroup.T) =
      ∑ s : ZMod 23, weilRep (mod23 ModularGroup.T) r s • Θ s)
    (γ : SL(2, ℤ)) :
    ∀ r : ZMod 23, (Θ r ∣[(1 : ℤ)] γ) = ∑ s : ZMod 23, weilRep (mod23 γ) r s • Θ s := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top γ
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ r : ZMod 23,
      (Θ r ∣[(1 : ℤ)] g) = ∑ s : ZMod 23, weilRep (mod23 g) r s • Θ s) ?_ ?_ ?_ ?_ hmem
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hS
    · exact hT
  · intro r
    simp [map_one, Matrix.one_apply]
  · intro g1 g2 _ _ ih1 ih2 r
    rw [SlashAction.slash_mul, ih1 r, SlashAction.sum_slash]
    simp_rw [ModularForm.SL_smul_slash, ih2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_smul, map_mul, map_mul, Matrix.mul_apply]
  · intro g _ ih r
    have hstep : (∑ t : ZMod 23, weilRep (mod23 g⁻¹) r t • Θ t) ∣[(1 : ℤ)] g = Θ r := by
      rw [SlashAction.sum_slash]
      simp_rw [ModularForm.SL_smul_slash, ih, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hsum : ∀ s : ZMod 23,
          ∑ t : ZMod 23, (weilRep (mod23 g⁻¹) r t * weilRep (mod23 g) t s) • Θ s =
          (if r = s then (1 : ℂ) else 0) • Θ s := by
        intro s
        rw [← Finset.sum_smul, ← Matrix.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel,
          map_one, map_one, Matrix.one_apply]
      simp_rw [hsum]
      simp
    calc Θ r ∣[(1 : ℤ)] g⁻¹
        = ((∑ t : ZMod 23, weilRep (mod23 g⁻¹) r t • Θ t) ∣[(1 : ℤ)] g) ∣[(1 : ℤ)] g⁻¹ := by
          rw [hstep]
      _ = (∑ t : ZMod 23, weilRep (mod23 g⁻¹) r t • Θ t) ∣[(1 : ℤ)] (g * g⁻¹) := by
          rw [SlashAction.slash_mul]
      _ = ∑ t : ZMod 23, weilRep (mod23 g⁻¹) r t • Θ t := by
          rw [mul_inv_cancel, SlashAction.slash_one]

private lemma Θ1_transform (γ : SL(2, ℤ)) (r : ZMod 23) :
    (Θ1 r ∣[(1 : ℤ)] γ) = ∑ s : ZMod 23, weilRep (mod23 γ) r s • Θ1 s :=
  weil_transform_of_S_T Θ1 Θ1_S_transform Θ1_T_transform γ r

private lemma Θ2_transform (γ : SL(2, ℤ)) (r : ZMod 23) :
    (Θ2 r ∣[(1 : ℤ)] γ) = ∑ s : ZMod 23, weilRep (mod23 γ) r s • Θ2 s :=
  weil_transform_of_S_T Θ2 Θ2_S_transform Θ2_T_transform γ r

private lemma fract_ne_zero_of_not_int {p q : ℤ} (hq : 0 < q) (hdvd : ¬ q ∣ p) :
    Int.fract ((p : ℝ) / (q : ℝ)) ≠ 0 := by
  intro h
  rw [Int.fract_eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  apply hdvd
  refine ⟨k, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (p : ℝ) = (q : ℝ) * (k : ℝ) := by
    field_simp [hq'] at hk
    linarith
  exact_mod_cast this

private lemma tendsto_Θ1_atImInfty (r : ZMod 23) :
    Tendsto (Θ1 r) atImInfty (nhds (if r = 0 then (1 : ℂ) else 0)) := by
  have heq : Θ1 r = fun z : ℍ ↦
      theta1D 0 (((2 : ℝ) : ℂ) * (z : ℂ)) * theta1D (-(r.val : ℝ) / 23) (((46 : ℝ) : ℂ) * (z : ℂ)) +
      theta1D (1 / 2) (((2 : ℝ) : ℂ) * (z : ℂ)) * theta1D (1 / 2 - (r.val : ℝ) / 23) (((46 : ℝ) : ℂ) * (z : ℂ)) := by
    ext z
    simp only [Θ1, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_div, zero_sub, neg_div, Complex.ofReal_ofNat]
  rw [heq]
  have h0a := tendsto_theta1D_mul (0 : ℝ) (by norm_num : (0 : ℝ) < 2)
  have h0b := tendsto_theta1D_mul (-(r.val : ℝ) / 23) (by norm_num : (0 : ℝ) < 46)
  have h1a := tendsto_theta1D_mul (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 2)
  have h1b := tendsto_theta1D_mul (1 / 2 - (r.val : ℝ) / 23) (by norm_num : (0 : ℝ) < 46)
  have hcomb := (h0a.mul h0b).add (h1a.mul h1b)
  have hf0 : Int.fract (0 : ℝ) = 0 := Int.fract_zero
  have hf_half : Int.fract (1 / 2 : ℝ) ≠ 0 := by
    simpa using fract_ne_zero_of_not_int (p := 1) (q := 2) (by omega) (by omega)
  have hf_r : Int.fract (-(r.val : ℝ) / 23) = 0 ↔ r = 0 := by
    constructor
    · intro h
      by_contra hr
      have hval_pos : 0 < r.val := Nat.pos_of_ne_zero (fun hv ↦ hr (by rw [← ZMod.natCast_zmod_val r, hv]; simp))
      have hval_lt : r.val < 23 := r.val_lt
      have hne := fract_ne_zero_of_not_int (p := -(r.val : ℤ)) (q := 23) (by omega) (by omega)
      push_cast at hne
      exact hne h
    · intro hr; subst hr; simp
  simpa only [hf0, hf_half, ↓reduceIte, one_mul, zero_mul, add_zero,
    if_congr hf_r rfl rfl] using hcomb

private lemma tendsto_Θ2_atImInfty (r : ZMod 23) :
    Tendsto (Θ2 r) atImInfty (nhds (if r = 0 then (1 : ℂ) else 0)) := by
  have heq : Θ2 r = fun z : ℍ ↦
      (theta1D ((r.val : ℝ) / 2) (((4 : ℝ) : ℂ) * (z : ℂ)) *
        theta1D (-5 * (r.val : ℝ) / 46) (((92 : ℝ) : ℂ) * (z : ℂ)) +
       theta1D (1 / 4 + (r.val : ℝ) / 2) (((4 : ℝ) : ℂ) * (z : ℂ)) *
        theta1D (1 / 4 - 5 * (r.val : ℝ) / 46) (((92 : ℝ) : ℂ) * (z : ℂ))) +
      (theta1D (1 / 2 + (r.val : ℝ) / 2) (((4 : ℝ) : ℂ) * (z : ℂ)) *
        theta1D (1 / 2 - 5 * (r.val : ℝ) / 46) (((92 : ℝ) : ℂ) * (z : ℂ)) +
       theta1D (3 / 4 + (r.val : ℝ) / 2) (((4 : ℝ) : ℂ) * (z : ℂ)) *
        theta1D (3 / 4 - 5 * (r.val : ℝ) / 46) (((92 : ℝ) : ℂ) * (z : ℂ))) := by
    ext z
    simp only [Θ2, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_ofNat]
    have h0a : (0 : ℝ) / 4 + (r.val : ℝ) / 2 = (r.val : ℝ) / 2 := by ring
    have h0b : (0 : ℝ) / 4 - 5 * (r.val : ℝ) / 46 = -5 * (r.val : ℝ) / 46 := by ring
    have h2a : (2 : ℝ) / 4 + (r.val : ℝ) / 2 = 1 / 2 + (r.val : ℝ) / 2 := by ring
    have h2b : (2 : ℝ) / 4 - 5 * (r.val : ℝ) / 46 = 1 / 2 - 5 * (r.val : ℝ) / 46 := by ring
    rw [h0a, h0b, h2a, h2b]; ring
  rw [heq]
  have h0a := tendsto_theta1D_mul ((r.val : ℝ) / 2) (by norm_num : (0 : ℝ) < 4)
  have h0b := tendsto_theta1D_mul (-5 * (r.val : ℝ) / 46) (by norm_num : (0 : ℝ) < 92)
  have h1a := tendsto_theta1D_mul (1 / 4 + (r.val : ℝ) / 2) (by norm_num : (0 : ℝ) < 4)
  have h1b := tendsto_theta1D_mul (1 / 4 - 5 * (r.val : ℝ) / 46) (by norm_num : (0 : ℝ) < 92)
  have h2a := tendsto_theta1D_mul (1 / 2 + (r.val : ℝ) / 2) (by norm_num : (0 : ℝ) < 4)
  have h2b := tendsto_theta1D_mul (1 / 2 - 5 * (r.val : ℝ) / 46) (by norm_num : (0 : ℝ) < 92)
  have h3a := tendsto_theta1D_mul (3 / 4 + (r.val : ℝ) / 2) (by norm_num : (0 : ℝ) < 4)
  have h3b := tendsto_theta1D_mul (3 / 4 - 5 * (r.val : ℝ) / 46) (by norm_num : (0 : ℝ) < 92)
  have hcomb := ((h0a.mul h0b).add (h1a.mul h1b)).add ((h2a.mul h2b).add (h3a.mul h3b))
  have hf1a : Int.fract (1 / 4 + (r.val : ℝ) / 2) ≠ 0 := by
    have h := fract_ne_zero_of_not_int (p := 1 + 2 * (r.val : ℤ)) (q := 4) (by omega) (by omega)
    convert h using 2; push_cast; ring
  have hf3a : Int.fract (3 / 4 + (r.val : ℝ) / 2) ≠ 0 := by
    have h := fract_ne_zero_of_not_int (p := 3 + 2 * (r.val : ℤ)) (q := 4) (by omega) (by omega)
    convert h using 2; push_cast; ring
  have hf2b : Int.fract (1 / 2 - 5 * (r.val : ℝ) / 46) ≠ 0 := by
    have hrlt : r.val < 23 := r.val_lt
    have h := fract_ne_zero_of_not_int (p := 23 - 5 * (r.val : ℤ)) (q := 46) (by omega) (by omega)
    convert h using 2; push_cast; ring
  have hlim : ((if Int.fract ((r.val : ℝ) / 2) = 0 then (1 : ℂ) else 0) *
        (if Int.fract (-5 * (r.val : ℝ) / 46) = 0 then 1 else 0) +
      (if Int.fract (1 / 4 + (r.val : ℝ) / 2) = 0 then 1 else 0) *
        (if Int.fract (1 / 4 - 5 * (r.val : ℝ) / 46) = 0 then 1 else 0)) +
      ((if Int.fract (1 / 2 + (r.val : ℝ) / 2) = 0 then 1 else 0) *
        (if Int.fract (1 / 2 - 5 * (r.val : ℝ) / 46) = 0 then 1 else 0) +
      (if Int.fract (3 / 4 + (r.val : ℝ) / 2) = 0 then 1 else 0) *
        (if Int.fract (3 / 4 - 5 * (r.val : ℝ) / 46) = 0 then 1 else 0)) =
      if r = 0 then (1 : ℂ) else 0 := by
    simp only [hf1a, hf3a, hf2b, ↓reduceIte, zero_mul, mul_zero, add_zero]
    by_cases hr : r = 0
    · subst hr; simp
    · have hval_pos : 0 < r.val := Nat.pos_of_ne_zero (fun hv ↦ hr (by rw [← ZMod.natCast_zmod_val r, hv]; simp))
      have hval_lt : r.val < 23 := r.val_lt
      have hf0b : Int.fract (-5 * (r.val : ℝ) / 46) ≠ 0 := by
        have h := fract_ne_zero_of_not_int (p := -5 * (r.val : ℤ)) (q := 46) (by omega) (by omega)
        convert h using 2; push_cast; ring
      rw [if_neg hf0b, if_neg hr, mul_zero]
  rwa [hlim] at hcomb

private lemma isZeroAtImInfty_Θ1_sub_Θ2 (r : ZMod 23) :
    UpperHalfPlane.IsZeroAtImInfty (fun z : ℍ ↦ Θ1 r z - Θ2 r z) := by
  have h := (tendsto_Θ1_atImInfty r).sub (tendsto_Θ2_atImInfty r)
  simpa [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] using h

private noncomputable def fFun : ℍ → ℂ :=
  (1 / 2 : ℂ) • (Θ1 0 - Θ2 0)

private lemma fFun_slash (γ : SL(2, ℤ)) :
    (fFun ∣[(1 : ℤ)] γ) =
      (1 / 2 : ℂ) • ∑ s : ZMod 23, weilRep (mod23 γ) 0 s • (Θ1 s - Θ2 s) := by
  unfold fFun
  rw [ModularForm.SL_smul_slash, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    Θ1_transform γ 0, Θ2_transform γ 0]
  congr 1
  ext z
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private noncomputable def fCusp : CuspForm (level 23) 1 where
  toFun := fFun
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    change fFun ∣[(1 : ℤ)] γ = fFun
    have hmod : mod23 γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    rw [fFun_slash, hmod, map_one]
    ext z
    simp [fFun, Matrix.one_apply, eq_comm]
  holo' := by
    unfold fFun
    have hsub : MDiff (Θ1 0 - Θ2 0) := (mdifferentiable_Θ1 0).sub (mdifferentiable_Θ2 0)
    exact mdifferentiable_const.mul hsub
  zero_at_cusps' {c} hc := by
    have hle : level 23 ≤ 𝒮ℒ := fun g ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩
    have hc' : IsCusp c 𝒮ℒ := hc.mono hle
    rw [OnePoint.isZeroAt_iff_exists_SL2Z hc']
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc'
    refine ⟨γ, rfl, ?_⟩
    rw [fFun_slash]
    have hsum : Tendsto (fun z : ℍ ↦ ∑ s : ZMod 23, weilRep (mod23 γ) 0 s * (Θ1 s z - Θ2 s z))
        atImInfty (nhds 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (ZMod 23)) fun s _ ↦
        (isZeroAtImInfty_Θ1_sub_Θ2 s).const_mul (weilRep (mod23 γ) 0 s)
      simpa using this
    have hmul := hsum.const_mul (1 / 2 : ℂ)
    have hfn : ((1 / 2 : ℂ) • ∑ s : ZMod 23, weilRep (mod23 γ) 0 s • (Θ1 s - Θ2 s)) =
        fun z : ℍ ↦ (1 / 2 : ℂ) * ∑ s : ZMod 23, weilRep (mod23 γ) 0 s * (Θ1 s z - Θ2 s z) := by
      ext z; simp [Finset.sum_apply]
    rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, hfn]
    simpa using hmul

/-! ### Section 5: q-expansion of fCusp, finite counts, and conclusion -/

private def q1Int (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + 6 * p.2 ^ 2
private def q2Int (p : ℤ × ℤ) : ℤ := 2 * p.1 ^ 2 + p.1 * p.2 + 3 * p.2 ^ 2

private lemma q1Int_nonneg (p : ℤ × ℤ) : 0 ≤ q1Int p := by
  unfold q1Int
  have : 2 * (p.1 ^ 2 + p.1 * p.2 + 6 * p.2 ^ 2) =
      (p.1 + p.2) ^ 2 + p.1 ^ 2 + 11 * p.2 ^ 2 := by ring
  nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]

private lemma q2Int_nonneg (p : ℤ × ℤ) : 0 ≤ q2Int p := by
  unfold q2Int
  have : 2 * (2 * p.1 ^ 2 + p.1 * p.2 + 3 * p.2 ^ 2) =
      (p.1 + p.2) ^ 2 + 3 * p.1 ^ 2 + 5 * p.2 ^ 2 := by ring
  nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]

private def intList (k : ℕ) : List ℤ :=
  (List.range (2 * k + 1)).map (fun i : ℕ ↦ (i : ℤ) - (k : ℤ))

private lemma nodup_intList (k : ℕ) : (intList k).Nodup := by
  unfold intList
  exact List.nodup_range.map (fun a b (h : (a : ℤ) - (k : ℤ) = (b : ℤ) - (k : ℤ)) ↦ by omega)

private lemma mem_intList {k : ℕ} {x : ℤ} :
    x ∈ intList k ↔ -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) := by
  simp only [intList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(x + (k : ℤ)).toNat, by omega, by omega⟩

private def bx (n : ℕ) : ℕ := if n ≤ 12 then 4 else 2 * n
private def by_ (n : ℕ) : ℕ := if n ≤ 12 then 2 else 2 * n

private def boxList (n : ℕ) : List (ℤ × ℤ) :=
  (intList (bx n)).flatMap fun x ↦
    (intList (by_ n)).map fun y ↦ (x, y)

private lemma nodup_boxList (n : ℕ) : (boxList n).Nodup := by
  unfold boxList
  rw [List.nodup_flatMap]
  refine ⟨fun x _ ↦ (nodup_intList _).map (fun a b h ↦ by cases h; rfl), ?_⟩
  exact (nodup_intList _).imp fun {x1 x2} hne p hp1 hp2 ↦ by
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma mem_boxList {n : ℕ} {p : ℤ × ℤ} :
    p ∈ boxList n ↔
      -(bx n : ℤ) ≤ p.1 ∧ p.1 ≤ (bx n : ℤ) ∧
      -(by_ n : ℤ) ≤ p.2 ∧ p.2 ≤ (by_ n : ℤ) := by
  rcases p with ⟨x, y⟩
  simp only [boxList, List.mem_flatMap, List.mem_map, mem_intList, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx', y', hy', rfl, rfl⟩; exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨x, ⟨h1, h2⟩, y, ⟨h3, h4⟩, rfl, rfl⟩

private def r1 (n : ℕ) : ℕ :=
  ((boxList n).filter (fun p ↦ decide (q1Int p = (n : ℤ)))).length

private def r2 (n : ℕ) : ℕ :=
  ((boxList n).filter (fun p ↦ decide (q2Int p = (n : ℤ)))).length

private lemma mem_boxList_of_bounds {n : ℕ} {x y : ℤ} (hx : x ^ 2 ≤ 2 * (n : ℤ))
    (hy : 5 * y ^ 2 ≤ 2 * (n : ℤ)) : (x, y) ∈ boxList n := by
  rw [mem_boxList]
  have hbx : -(bx n : ℤ) ≤ x ∧ x ≤ (bx n : ℤ) := by
    unfold bx
    split_ifs with h12
    · have h12z : (n : ℤ) ≤ 12 := by exact_mod_cast h12
      push_cast
      constructor <;> nlinarith
    · have h12z : (12 : ℤ) < (n : ℤ) := by omega
      push_cast
      constructor <;> nlinarith
  have hby : -(by_ n : ℤ) ≤ y ∧ y ≤ (by_ n : ℤ) := by
    unfold by_
    split_ifs with h12
    · have h12z : (n : ℤ) ≤ 12 := by exact_mod_cast h12
      push_cast
      constructor <;> nlinarith
    · have h12z : (12 : ℤ) < (n : ℤ) := by omega
      push_cast
      constructor <;> nlinarith
  exact ⟨hbx.1, hbx.2, hby.1, hby.2⟩

private lemma mem_boxList_of_q1 {n : ℕ} {p : ℤ × ℤ} (h : q1Int p = (n : ℤ)) : p ∈ boxList n := by
  rcases p with ⟨x, y⟩
  apply mem_boxList_of_bounds
  · have : 2 * (x ^ 2 + x * y + 6 * y ^ 2) = (x + y) ^ 2 + x ^ 2 + 11 * y ^ 2 := by ring
    unfold q1Int at h
    nlinarith [sq_nonneg (x + y), sq_nonneg y]
  · have : 2 * (x ^ 2 + x * y + 6 * y ^ 2) = (x + y) ^ 2 + x ^ 2 + 11 * y ^ 2 := by ring
    unfold q1Int at h
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

private lemma mem_boxList_of_q2 {n : ℕ} {p : ℤ × ℤ} (h : q2Int p = (n : ℤ)) : p ∈ boxList n := by
  rcases p with ⟨x, y⟩
  apply mem_boxList_of_bounds
  · have : 2 * (2 * x ^ 2 + x * y + 3 * y ^ 2) = (x + y) ^ 2 + 3 * x ^ 2 + 5 * y ^ 2 := by ring
    unfold q2Int at h
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  · have : 2 * (2 * x ^ 2 + x * y + 3 * y ^ 2) = (x + y) ^ 2 + 3 * x ^ 2 + 5 * y ^ 2 := by ring
    unfold q2Int at h
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

private lemma qParam_23_pow_23_mul (k : ℕ) (z : ℍ) :
    Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ (23 * k) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (k : ℂ)) := by
  unfold Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma hasSum_fiber_nat {q : ℤ × ℤ → ℕ} {cnt : ℕ → ℕ} {S : ℂ} (z : ℍ)
    (hS : HasSum (fun p : ℤ × ℤ ↦ Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ (23 * q p)) S)
    (hcnt : ∀ n : ℕ, ∃ F : Finset (ℤ × ℤ), F.card = cnt n ∧ ∀ p : ℤ × ℤ, p ∈ F ↔ q p = n) :
    HasSum (fun m : ℕ ↦ (if 23 ∣ m then (cnt (m / 23) : ℂ) else 0) •
      Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m) S := by
  let φ : ℤ × ℤ → ℕ := fun p ↦ 23 * q p
  have hsig : HasSum (fun x : Σ m : ℕ, {p : ℤ × ℤ // φ p = m} ↦
      Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ (23 * q x.2.1)) S :=
    (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hS
  refine hsig.sigma fun m ↦ ?_
  by_cases hm : 23 ∣ m
  · simp only [hm, ↓reduceIte, smul_eq_mul]
    rcases hcnt (m / 23) with ⟨F, hcard, hmem⟩
    let hfin : {p : ℤ × ℤ // φ p = m} ≃ F :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, (hmem p).mpr (by dsimp [φ] at hp; omega)⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, by
          have := (hmem p).mp hp
          dsimp [φ]; rcases hm with ⟨k, rfl⟩; omega⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← hfin.symm.hasSum_iff]
    have hconst : ((fun c : {p : ℤ × ℤ // φ p = m} ↦
        Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ (23 * q c.1)) ∘ hfin.symm) =
        fun _ : F ↦ Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m := by
      ext ⟨p, hp⟩
      have hqp := (hmem p).mp hp
      rcases hm with ⟨k, rfl⟩
      dsimp only [Function.comp_apply, hfin, Equiv.coe_fn_symm_mk]
      rw [hqp]
      congr 1; omega
    rw [hconst]
    have hfinSum := hasSum_fintype (fun _ : F ↦ Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m)
    simpa [Fintype.card_coe, hcard, nsmul_eq_mul] using hfinSum
  · simp only [hm, ↓reduceIte, zero_smul]
    have hempty : IsEmpty {p : ℤ × ℤ // φ p = m} :=
      ⟨fun ⟨p, hp⟩ ↦ hm ⟨q p, by dsimp [φ] at hp; omega⟩⟩
    exact hasSum_empty

private noncomputable def fCoeff (m : ℕ) : ℂ :=
  if 23 ∣ m then ((r1 (m / 23) : ℂ) - (r2 (m / 23) : ℂ)) / 2 else 0

private lemma hasSum_fCusp_qExpansion (z : ℍ) :
    HasSum (fun m : ℕ ↦ fCoeff m • Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m) (fCusp z) := by
  have h1 : HasSum (fun m : ℕ ↦ (if 23 ∣ m then (r1 (m / 23) : ℂ) else 0) •
      Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m) (Θ1 0 z) := by
    apply hasSum_fiber_nat (q := fun p ↦ (q1Int p).toNat) (cnt := r1) z
    · refine (hasSum_Θ1 0 z).congr_fun fun p ↦ ?_
      rw [qParam_23_pow_23_mul]
      congr 1
      have hnn := q1Int_nonneg p
      have hcast : (((q1Int p).toNat : ℕ) : ℂ) = ((q1Int p : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      unfold Q1 q1Int
      simp only [ZMod.val_zero, Nat.cast_zero, zero_div, add_zero, mul_zero, sub_zero]
      push_cast
      ring
    · intro n
      let L := (boxList n).filter (fun p ↦ decide (q1Int p = (n : ℤ)))
      have hnd : L.Nodup := (nodup_boxList n).filter _
      refine ⟨L.toFinset, List.toFinset_card_of_nodup hnd, fun p ↦ ?_⟩
      simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hp; omega
      · intro hp
        have hnn := q1Int_nonneg p
        have hq : q1Int p = (n : ℤ) := by omega
        exact ⟨mem_boxList_of_q1 hq, hq⟩
  have h2 : HasSum (fun m : ℕ ↦ (if 23 ∣ m then (r2 (m / 23) : ℂ) else 0) •
      Function.Periodic.qParam (23 : ℝ) (z : ℂ) ^ m) (Θ2 0 z) := by
    apply hasSum_fiber_nat (q := fun p ↦ (q2Int p).toNat) (cnt := r2) z
    · refine (hasSum_Θ2 0 z).congr_fun fun p ↦ ?_
      rw [qParam_23_pow_23_mul]
      congr 1
      have hnn := q2Int_nonneg p
      have hcast : (((q2Int p).toNat : ℕ) : ℂ) = ((q2Int p : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      unfold Q2 q2Int
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, sub_zero]
      push_cast
      ring
    · intro n
      let L := (boxList n).filter (fun p ↦ decide (q2Int p = (n : ℤ)))
      have hnd : L.Nodup := (nodup_boxList n).filter _
      refine ⟨L.toFinset, List.toFinset_card_of_nodup hnd, fun p ↦ ?_⟩
      simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hp; omega
      · intro hp
        have hnn := q2Int_nonneg p
        have hq : q2Int p = (n : ℤ) := by omega
        exact ⟨mem_boxList_of_q2 hq, hq⟩
  have hsub := (h1.sub h2).mul_left (1 / 2 : ℂ)
  refine hsub.congr_fun fun m ↦ ?_
  unfold fCoeff
  split_ifs
  · simp [smul_eq_mul]; ring
  · simp

private lemma periodic_fCusp_23 :
    Function.Periodic (fCusp ∘ UpperHalfPlane.ofComplex) (23 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (23 : ℂ)).im := by simp [hw]
    simp only [Function.comp_apply, Complex.ofReal_ofNat,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    have hq : Function.Periodic.qParam (23 : ℝ) (w + (23 : ℂ)) =
        Function.Periodic.qParam (23 : ℝ) w := by
      unfold Function.Periodic.qParam
      have h : 2 * Real.pi * Complex.I * (w + (23 : ℂ)) / (23 : ℂ) =
          2 * Real.pi * Complex.I * w / (23 : ℂ) + 2 * Real.pi * Complex.I := by ring
      rw [show ((23 : ℝ) : ℂ) = (23 : ℂ) by norm_num, h, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    have h1 := hasSum_fCusp_qExpansion ⟨w + (23 : ℂ), hw'⟩
    have h2 := hasSum_fCusp_qExpansion ⟨w, hw⟩
    simp only [hq] at h1
    exact h1.unique h2
  · have hw' : (w + (23 : ℂ)).im ≤ 0 := by simp; linarith
    have hw0 : w.im ≤ 0 := le_of_not_gt hw
    simp only [Function.comp_apply, Complex.ofReal_ofNat,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw',
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw0]

private lemma coe_fCusp_eq : (fCusp : ℍ → ℂ) = fun z : ℍ ↦ (1 / 2 : ℂ) * (Θ1 0 z - Θ2 0 z) := by
  ext z
  change fFun z = _
  simp [fFun]

private lemma fCusp_qExpansion_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion (23 : ℝ) fCusp).coeff m = fCoeff m := by
  have hh : (0 : ℝ) < 23 := by norm_num
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (fCusp : ℍ → ℂ) := by
    have hz : UpperHalfPlane.IsZeroAtImInfty (fCusp : ℍ → ℂ) := by
      rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, coe_fCusp_eq]
      simpa using (isZeroAtImInfty_Θ1_sub_Θ2 0).const_mul (1 / 2 : ℂ)
    exact hz.isBigO_one ℝ
  have hhol : MDiff (fCusp : ℍ → ℂ) := CuspFormClass.holo fCusp
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (23 : ℝ) (fCusp : ℍ → ℂ)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hh periodic_fCusp_23 hhol hbdd
  have h : fCoeff m = (UpperHalfPlane.qExpansion (23 : ℝ) fCusp).coeff m :=
    UpperHalfPlane.qExpansion_coeff_unique fCusp hh hana hasSum_fCusp_qExpansion m
  exact h.symm

private lemma r1_1 : r1 1 = 2 := rfl
private lemma r2_1 : r2 1 = 0 := rfl
private lemma r1_2 : r1 2 = 0 := rfl
private lemma r2_2 : r2 2 = 2 := rfl
private lemma r1_4 : r1 4 = 2 := rfl
private lemma r2_4 : r2 4 = 2 := rfl
private lemma r1_6 : r1 6 = 4 := rfl
private lemma r2_6 : r2 6 = 2 := rfl
private lemma r1_11 : r1 11 = 0 := rfl
private lemma r2_11 : r2 11 = 0 := rfl
private lemma r1_12 : r1 12 = 4 := rfl
private lemma r2_12 : r2 12 = 4 := rfl

private lemma L_qExpansion_fCusp :
    L (UpperHalfPlane.qExpansion (23 : ℝ) fCusp) = -3 := by
  simp only [L, LinearMap.sub_apply, LinearMap.add_apply, fCusp_qExpansion_coeff, fCoeff]
  have hd276 : (23 : ℕ) ∣ 276 := by decide
  have hd138 : (23 : ℕ) ∣ 138 := by decide
  have hd92 : (23 : ℕ) ∣ 92 := by decide
  have hd46 : (23 : ℕ) ∣ 46 := by decide
  have hd253 : (23 : ℕ) ∣ 253 := by decide
  have hd23 : (23 : ℕ) ∣ 23 := by decide
  simp only [hd276, hd138, hd92, hd46, hd253, hd23, ↓reduceIte, Nat.reduceDiv,
    r1_1, r2_1, r1_2, r2_2, r1_4, r2_4, r1_6, r2_6, r1_11, r2_11, r1_12, r2_12]
  norm_num

theorem solution_proof : OMA.R_mo_398280_R1.H4 := by
  refine ⟨fCusp, ?_⟩
  intro hmem
  have h0 : L (UpperHalfPlane.qExpansion (23 : ℝ) fCusp) = 0 := L_eq_zero_of_mem_span hmem
  rw [L_qExpansion_fCusp] at h0
  norm_num at h0

end OMA.P_mo_398280_R1_H4

theorem OMA.solution : OMA.R_mo_398280_R1.H4 :=
  OMA.P_mo_398280_R1_H4.solution_proof
