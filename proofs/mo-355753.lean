import OMAStatements.S_mo_355753

open OMA.S_mo_355753

namespace OMA.P_mo_355753

open Polynomial WeierstrassCurve

noncomputable def W0 : WeierstrassCurve ℂ := ⟨0, 0, 0, 1, 0⟩

lemma W0_delta : W0.Δ = -64 := by
  simp [WeierstrassCurve.Δ, W0, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  norm_num

instance W0_isElliptic : W0.IsElliptic := by
  refine ⟨?_⟩
  rw [W0_delta]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

abbrev R0 := W0.toAffine.CoordinateRing
abbrev K0 := W0.toAffine.FunctionField

noncomputable def ι0 : R0 →+* K0 := algebraMap R0 K0

lemma ι0_inj : Function.Injective ι0 :=
  IsFractionRing.injective R0 K0

noncomputable def xC : R0 := Affine.CoordinateRing.mk W0.toAffine (C X)
noncomputable def yC : R0 := Affine.CoordinateRing.mk W0.toAffine (Polynomial.X : Polynomial ℂ[X])

noncomputable def x0 : K0 := ι0 xC
noncomputable def y0 : K0 := ι0 yC

noncomputable def cK (c : ℂ) : K0 := ι0 (C c • (1 : R0))

lemma cK_eq_smul (c : ℂ) : cK c = c • (1 : K0) := by
  rw [cK, Algebra.smul_def (C c) (1 : R0), mul_one, Algebra.smul_def c (1 : K0), mul_one,
    IsScalarTower.algebraMap_apply ℂ R0 K0 c, IsScalarTower.algebraMap_apply ℂ ℂ[X] R0 c]
  rfl

lemma cK_mul_eq_smul (c : ℂ) (v : K0) : cK c * v = c • v := by
  rw [cK_eq_smul, smul_mul_assoc, one_mul]

lemma cK_add (u v : ℂ) : cK (u + v) = cK u + cK v := by
  simp only [cK, C_add, add_smul, map_add]

lemma cK_sub (u v : ℂ) : cK (u - v) = cK u - cK v := by
  simp only [cK, C_sub, sub_smul, map_sub]

lemma cK_mul (u v : ℂ) : cK (u * v) = cK u * cK v := by
  simp only [cK, C_mul, Affine.CoordinateRing.smul, map_mul, mul_one]

lemma cK_pow (u : ℂ) (n : ℕ) : cK (u ^ n) = cK u ^ n := by
  induction n with
  | zero => simp [cK]
  | succ k ih => rw [pow_succ, pow_succ, cK_mul, ih]

lemma cK_one : cK 1 = 1 := by simp [cK]
lemma cK_two : cK 2 = 2 := by
  have h2 : (2 : ℂ) = 1 + 1 := by norm_num
  rw [cK_eq_smul, h2, add_smul, one_smul]
  ring

lemma ι0_poly_mul (p q : ℂ[X]) :
    ι0 ((p * q) • (1 : R0)) = ι0 (p • (1 : R0)) * ι0 (q • (1 : R0)) := by
  rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, Affine.CoordinateRing.smul,
    mul_one, mul_one, mul_one, C_mul, map_mul, map_mul]

lemma ι0_C_mul_yC (c : ℂ) : ι0 (C c • yC) = cK c * y0 := by
  rw [cK, y0, Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one, map_mul]

lemma ι0_X_smul : ι0 ((X : ℂ[X]) • (1 : R0)) = x0 := by
  rw [Affine.CoordinateRing.smul (W' := W0.toAffine) (X : ℂ[X]) 1, mul_one]
  rfl

lemma ι0_C_smul (u : ℂ) : ι0 (C u • (1 : R0)) = cK u := rfl

lemma ι0_C_add_C_mul_X (a b : ℂ) :
    ι0 ((C a + C b * X) • (1 : R0)) = a • (1 : K0) + b • x0 := by
  simp only [Affine.CoordinateRing.smul, C_add, C_mul, map_add, map_mul, mul_one]
  have ha : ι0 (Affine.CoordinateRing.mk W0.toAffine (C (C a))) = a • (1 : K0) := by
    rw [← cK_eq_smul, cK, Affine.CoordinateRing.smul, mul_one]
  have hb : ι0 (Affine.CoordinateRing.mk W0.toAffine (C (C b))) = b • (1 : K0) := by
    rw [← cK_eq_smul, cK, Affine.CoordinateRing.smul, mul_one]
  have hx : ι0 (Affine.CoordinateRing.mk W0.toAffine (C X)) = x0 := rfl
  rw [ha, hb, hx, smul_mul_assoc, one_mul]

lemma exists_smul_basis_W0 (z : R0) : ∃ p q : ℂ[X], p • (1 : R0) + q • yC = z :=
  Affine.CoordinateRing.exists_smul_basis_eq (W' := W0.toAffine) z

lemma smul_basis_eq_zero_W0 {p q : ℂ[X]} (h : p • (1 : R0) + q • yC = 0) : p = 0 ∧ q = 0 :=
  Affine.CoordinateRing.smul_basis_eq_zero (W' := W0.toAffine) h

lemma smul_basis_C_inv {c : ℂ} (hc : c ≠ 0) (p q : ℂ[X]) :
    (C c • (1 : R0)) * ((C c⁻¹ * p) • (1 : R0) + (C c⁻¹ * q) • yC) = p • (1 : R0) + q • yC := by
  rw [mul_add, smul_mul_smul_comm, one_mul, smul_mul_smul_comm, one_mul]
  have hcp : C c * (C c⁻¹ * p) = p := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hcq : C c * (C c⁻¹ * q) = q := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  rw [hcp, hcq]

lemma W0_a1 : W0.toAffine.a₁ = 0 := rfl
lemma W0_a2 : W0.toAffine.a₂ = 0 := rfl
lemma W0_a3 : W0.toAffine.a₃ = 0 := rfl
lemma W0_a4 : W0.toAffine.a₄ = 1 := rfl
lemma W0_a6 : W0.toAffine.a₆ = 0 := rfl

lemma smul_basis_mul_Y_W0 (p q : ℂ[X]) :
    (p • (1 : R0) + q • yC) * yC = (q * (X ^ 3 + X)) • (1 : R0) + p • yC := by
  have h := Affine.CoordinateRing.smul_basis_mul_Y (W' := W0.toAffine) p q
  simpa [yC, W0_a1, W0_a2, W0_a3, W0_a4, W0_a6] using h

lemma yC_sq : yC ^ 2 = ((X : ℂ[X]) ^ 3 + X) • (1 : R0) := by
  have h := smul_basis_mul_Y_W0 0 1
  simpa [sq] using h

lemma y0_sq : y0 ^ 2 = x0 ^ 3 + x0 := by
  have h : yC ^ 2 = xC ^ 3 + xC := by
    rw [yC_sq, Affine.CoordinateRing.smul, xC]
    simp only [map_add, map_pow, mul_one]
  simpa [y0, x0, map_pow, map_add] using congrArg ι0 h

lemma yC_ne_zero : yC ≠ 0 := by
  have h := Affine.CoordinateRing.YClass_ne_zero (W' := W0.toAffine) 0
  simpa [Affine.CoordinateRing.YClass, yC] using h

lemma y0_ne_zero : y0 ≠ 0 := by
  intro h
  apply yC_ne_zero
  exact ι0_inj (by simpa [y0] using h)

lemma x0_ne_zero : x0 ≠ 0 := by
  intro h
  have : ((X : ℂ[X]) • (1 : R0)) = 0 := by
    apply ι0_inj
    rw [ι0_X_smul, h, map_zero]
  have h0 := (smul_basis_eq_zero_W0 (p := X) (q := 0) (by simpa using this)).1
  exact Polynomial.X_ne_zero h0

lemma xC_ne_zero : xC ≠ 0 := by
  intro h
  exact x0_ne_zero (by simp [x0, h])

lemma poly_smul_one_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : p • (1 : R0) ≠ 0 := by
  intro h
  have h0 := (smul_basis_eq_zero_W0 (p := p) (q := 0) (by simpa using h)).1
  exact hp h0

lemma ι0_poly_smul_one_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : ι0 (p • (1 : R0)) ≠ 0 := by
  intro h
  exact poly_smul_one_ne_zero hp (ι0_inj (by simpa using h))

lemma X_sub_C_smul_eq (a : ℂ) :
    ι0 ((X - C a) • (1 : R0)) = x0 - cK a := by
  simp only [Affine.CoordinateRing.smul, map_sub, mul_one, x0, xC, cK]

lemma X_sub_C_ne_zero_K0 (a : ℂ) : x0 - cK a ≠ 0 := by
  rw [← X_sub_C_smul_eq]
  exact ι0_poly_smul_one_ne_zero (Polynomial.X_sub_C_ne_zero a)

lemma ι0_X_sub_C_mul (a : ℂ) (p : ℂ[X]) :
    ι0 (((X - C a) * p) • (1 : R0)) = (x0 - cK a) * ι0 (p • (1 : R0)) := by
  rw [ι0_poly_mul, X_sub_C_smul_eq]

lemma ι0_X_sub_C_pow (a : ℂ) (m : ℕ) :
    ι0 (((X - C a) ^ m) • (1 : R0)) = (x0 - cK a) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', ι0_X_sub_C_mul, ih, pow_succ']

lemma x0_cube_add_x0 : x0 ^ 3 + x0 = ι0 (((X : ℂ[X]) ^ 3 + X) • (1 : R0)) := by
  rw [add_smul, map_add, show ((X : ℂ[X]) ^ 3) = X * X * X by ring,
    ι0_poly_mul, ι0_poly_mul, ι0_X_smul]
  ring

/-! ### Norms on R0 -/

lemma norm_smul_basis_W0 (p q : ℂ[X]) :
    Algebra.norm ℂ[X] (p • (1 : R0) + q • yC) = p ^ 2 - q ^ 2 * (X ^ 3 + X) := by
  have h := Affine.CoordinateRing.norm_smul_basis (W' := W0.toAffine) p q
  simpa [yC, W0_a1, W0_a2, W0_a3, W0_a4, W0_a6] using h

lemma poly_cube_add_X_ne_zero : ((X : ℂ[X]) ^ 3 + X) ≠ 0 := by
  intro h
  have := congrArg (fun f : ℂ[X] => f.coeff 1) h
  simp at this

lemma poly_cube_add_X_natDegree : ((X : ℂ[X]) ^ 3 + X).natDegree = 3 := by
  compute_degree!

lemma norm_smul_basis_W0_ne_zero {p q : ℂ[X]} (hpq : p ≠ 0 ∨ q ≠ 0) :
    Algebra.norm ℂ[X] (p • (1 : R0) + q • yC) ≠ 0 := by
  rw [norm_smul_basis_W0]
  by_cases hp : p = 0
  · have hq : q ≠ 0 := hpq.elim (fun h => absurd hp h) id
    simp only [hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      neg_eq_zero]
    exact mul_ne_zero (pow_ne_zero 2 hq) poly_cube_add_X_ne_zero
  · by_cases hq : q = 0
    · simp only [hq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero]
      exact pow_ne_zero 2 hp
    · intro h0
      have heq : p ^ 2 = q ^ 2 * ((X : ℂ[X]) ^ 3 + X) := sub_eq_zero.mp h0
      have hd := congrArg Polynomial.natDegree heq
      rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq) poly_cube_add_X_ne_zero,
        natDegree_pow, poly_cube_add_X_natDegree] at hd
      omega

lemma norm_ne_zero_of_ne_zero {r : R0} (hr : r ≠ 0) : Algebra.norm ℂ[X] r ≠ 0 := by
  rcases exists_smul_basis_W0 r with ⟨p, q, rfl⟩
  apply norm_smul_basis_W0_ne_zero
  by_contra h
  push Not at h
  exact hr (by simp [h.1, h.2])

lemma natDegree_norm_zero : (Algebra.norm ℂ[X] (0 : R0)).natDegree = 0 := by
  have h0 : Algebra.norm ℂ[X] (0 : R0) = 0 := by simpa using norm_smul_basis_W0 0 0
  simp [h0]

lemma natDegree_norm_neg (z : R0) :
    (Algebra.norm ℂ[X] (-z)).natDegree = (Algebra.norm ℂ[X] z).natDegree := by
  rcases exists_smul_basis_W0 z with ⟨p, q, rfl⟩
  have hneg : -(p • (1 : R0) + q • yC) = (-p) • (1 : R0) + (-q) • yC := by
    rw [neg_add, neg_smul, neg_smul]
  rw [hneg, norm_smul_basis_W0, norm_smul_basis_W0]
  simp

lemma natDegree_norm_mul {r s : R0} (hr : r ≠ 0) (hs : s ≠ 0) :
    (Algebra.norm ℂ[X] (r * s)).natDegree =
      (Algebra.norm ℂ[X] r).natDegree + (Algebra.norm ℂ[X] s).natDegree := by
  rw [map_mul]
  exact Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero hr) (norm_ne_zero_of_ne_zero hs)

lemma natDegree_norm_pow {r : R0} (hr : r ≠ 0) (n : ℕ) :
    (Algebra.norm ℂ[X] (r ^ n)).natDegree = n * (Algebra.norm ℂ[X] r).natDegree := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, natDegree_norm_mul (pow_ne_zero k hr) hr, ih, Nat.succ_mul]

lemma natDegree_norm_C (p : ℂ[X]) :
    (Algebra.norm ℂ[X] (p • (1 : R0))).natDegree = 2 * p.natDegree := by
  have h := norm_smul_basis_W0 p 0
  simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero] at h
  rw [h, natDegree_pow]

lemma natDegree_norm_Y : (Algebra.norm ℂ[X] yC).natDegree = 3 := by
  have h := norm_smul_basis_W0 0 1
  simp only [zero_smul, zero_add, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, one_pow, one_mul, zero_sub] at h
  rw [h, natDegree_neg]
  compute_degree!

lemma natDegree_norm_X : (Algebra.norm ℂ[X] xC).natDegree = 2 := by
  rw [show xC = (X : ℂ[X]) • (1 : R0) by simp [xC, Affine.CoordinateRing.smul], natDegree_norm_C]
  simp

lemma natDegree_norm_smul_basis_bounds (p q : ℂ[X]) :
    (p ≠ 0 → 2 * p.natDegree ≤ (Algebra.norm ℂ[X] (p • (1 : R0) + q • yC)).natDegree) ∧
    (q ≠ 0 → 2 * q.natDegree + 3 ≤ (Algebra.norm ℂ[X] (p • (1 : R0) + q • yC)).natDegree) := by
  rw [norm_smul_basis_W0]
  have hp2 : p ≠ 0 → (p ^ 2).natDegree = 2 * p.natDegree := by intro _; rw [natDegree_pow]
  have hq3 : q ≠ 0 → (q ^ 2 * ((X : ℂ[X]) ^ 3 + X)).natDegree = 2 * q.natDegree + 3 := by
    intro hq
    rw [natDegree_mul (pow_ne_zero 2 hq) poly_cube_add_X_ne_zero, natDegree_pow,
      poly_cube_add_X_natDegree]
  constructor
  · intro hp
    by_cases hq : q = 0
    · simp [hq, hp2 hp]
    · have hne : (q ^ 2 * ((X : ℂ[X]) ^ 3 + X)).natDegree ≠ (p ^ 2).natDegree := by
        rw [hp2 hp, hq3 hq]; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hp2 hp]
      · have hgt2 : 2 * p.natDegree < 2 * q.natDegree + 3 := by
          rw [← hp2 hp, ← hq3 hq]; exact hgt
        rw [natDegree_sub_eq_right_of_natDegree_lt hgt, hq3 hq]; omega
  · intro hq
    by_cases hp : p = 0
    · simp [hp, hq3 hq]
    · have hne : (q ^ 2 * ((X : ℂ[X]) ^ 3 + X)).natDegree ≠ (p ^ 2).natDegree := by
        rw [hp2 hp, hq3 hq]; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 : 2 * q.natDegree + 3 < 2 * p.natDegree := by
          rw [← hp2 hp, ← hq3 hq]; exact hlt
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hp2 hp]; omega
      · rw [natDegree_sub_eq_right_of_natDegree_lt hgt, hq3 hq]

lemma deg_le_of_natDegree_norm_le_two {p q : ℂ[X]}
    (h : (Algebra.norm ℂ[X] (p • (1 : R0) + q • yC)).natDegree ≤ 2) :
    q = 0 ∧ p.natDegree ≤ 1 := by
  have hb := natDegree_norm_smul_basis_bounds p q
  have hq : q = 0 := by
    by_contra hqn
    have := (hb.2 hqn).trans h
    omega
  refine ⟨hq, ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  · have := (hb.1 hp).trans h
    omega

lemma deg_le_of_natDegree_norm_le_four {p q : ℂ[X]}
    (h : (Algebra.norm ℂ[X] (p • (1 : R0) + q • yC)).natDegree ≤ 4) :
    q.natDegree = 0 ∧ p.natDegree ≤ 2 := by
  have hb := natDegree_norm_smul_basis_bounds p q
  constructor
  · by_cases hq : q = 0
    · simp [hq]
    · have := (hb.2 hq).trans h
      omega
  · by_cases hp : p = 0
    · simp [hp]
    · have := (hb.1 hp).trans h
      omega

/-! ### Evaluation and XYIdeal on W0 -/

lemma W0_equation_iff (a b : ℂ) : W0.toAffine.Equation a b ↔ b ^ 2 = a ^ 3 + a := by
  rw [Affine.equation_iff]
  simp [W0_a1, W0_a2, W0_a3, W0_a4, W0_a6]

lemma W0_nonsingular_of_eq {a b : ℂ} (h : b ^ 2 = a ^ 3 + a) :
    W0.toAffine.Nonsingular a b := by
  rw [Affine.nonsingular_iff']
  refine ⟨(W0_equation_iff a b).mpr h, ?_⟩
  simp only [W0_a1, W0_a2, W0_a3, W0_a4, zero_mul, zero_sub, add_zero, neg_ne_zero]
  by_cases hb : b = 0
  · left
    subst hb
    have ha : a * (a ^ 2 + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp ha with rfl | ha2
    · norm_num
    · have ha2' : a ^ 2 = -1 := by linear_combination ha2
      rw [ha2']
      norm_num
  · right
    exact mul_ne_zero (by norm_num) hb

lemma eval_map_evalRingHom (a b : ℂ) (f : Polynomial ℂ[X]) :
    (f.map (Polynomial.evalRingHom a)).eval b = (f.eval (C b)).eval a := by
  rw [Polynomial.eval_map]
  calc f.eval₂ (Polynomial.evalRingHom a) b
      = f.eval₂ ((Polynomial.evalRingHom a).comp (RingHom.id ℂ[X]))
          (Polynomial.evalRingHom a (C b)) := by simp
    _ = (Polynomial.evalRingHom a) (f.eval₂ (RingHom.id ℂ[X]) (C b)) :=
          (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = (f.eval (C b)).eval a := rfl

noncomputable def evalHom (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) : R0 →+* ℂ :=
  AdjoinRoot.lift (Polynomial.evalRingHom a) b <| by
    have heq : (W0.toAffine.polynomial.eval (C b)).eval a = 0 :=
      (W0_equation_iff a b).mpr h
    rw [Polynomial.eval₂_eq_eval_map, eval_map_evalRingHom]
    exact heq

lemma evalHom_mk (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) (f : Polynomial ℂ[X]) :
    evalHom a b h (Affine.CoordinateRing.mk W0.toAffine f) =
      (f.map (Polynomial.evalRingHom a)).eval b := by
  rw [evalHom, AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map]

lemma evalHom_smul_basis (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) (p q : ℂ[X]) :
    evalHom a b h (p • (1 : R0) + q • yC) = p.eval a + q.eval a * b := by
  have hof : ∀ r : ℂ[X], evalHom a b h (AdjoinRoot.of W0.toAffine.polynomial r) = r.eval a := by
    intro r
    rw [evalHom, AdjoinRoot.lift_of]
    rfl
  have hy : evalHom a b h yC = b := by
    rw [yC, evalHom_mk]
    simp
  simp [Affine.CoordinateRing.smul, hof, hy]

lemma evalHom_XClass (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) :
    evalHom a b h (Affine.CoordinateRing.XClass W0.toAffine a) = 0 := by
  rw [Affine.CoordinateRing.XClass, evalHom_mk]
  simp

lemma evalHom_YClass (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) :
    evalHom a b h (Affine.CoordinateRing.YClass W0.toAffine (C b)) = 0 := by
  rw [Affine.CoordinateRing.YClass, evalHom_mk]
  simp

lemma mem_XYIdeal_iff (a b : ℂ) (h : b ^ 2 = a ^ 3 + a) (z : R0) :
    z ∈ Affine.CoordinateRing.XYIdeal W0.toAffine a (C b) ↔ evalHom a b h z = 0 := by
  constructor
  · intro hz
    have hle : Affine.CoordinateRing.XYIdeal W0.toAffine a (C b) ≤ RingHom.ker (evalHom a b h) := by
      rw [Affine.CoordinateRing.XYIdeal, Ideal.span_le]
      rintro w (rfl | rfl)
      · exact evalHom_XClass a b h
      · exact evalHom_YClass a b h
    exact hle hz
  · intro hz
    rcases exists_smul_basis_W0 z with ⟨p, q, rfl⟩
    rw [evalHom_smul_basis a b h] at hz
    have hp : ∃ p', p - C (p.eval a) = (X - C a) * p' :=
      dvd_iff_isRoot.mpr (by simp [IsRoot])
    have hq : ∃ q', q - C (q.eval a) = (X - C a) * q' :=
      dvd_iff_isRoot.mpr (by simp [IsRoot])
    rcases hp with ⟨p', hp'⟩
    rcases hq with ⟨q', hq'⟩
    have hp_eq : p = C (p.eval a) + (X - C a) * p' := by linear_combination hp'
    have hq_eq : q = C (q.eval a) + (X - C a) * q' := by linear_combination hq'
    have hdecomp : p • (1 : R0) + q • yC =
        ((X - C a) * p') • (1 : R0) + ((X - C a) * q') • yC +
          (C (q.eval a)) • Affine.CoordinateRing.YClass W0.toAffine (C b) := by
      have hp1 : p • (1 : R0) = C (p.eval a) • (1 : R0) + ((X - C a) * p') • (1 : R0) := by
        nth_rw 1 [hp_eq]
        rw [add_smul]
      have hq1 : q • yC = C (q.eval a) • yC + ((X - C a) * q') • yC := by
        nth_rw 1 [hq_eq]
        rw [add_smul]
      have hzC : C (p.eval a) • (1 : R0) + C (q.eval a) • yC =
          C (q.eval a) • Affine.CoordinateRing.YClass W0.toAffine (C b) := by
        simp only [Affine.CoordinateRing.smul, Affine.CoordinateRing.YClass, yC, mul_one,
          map_sub]
        have h0 : Affine.CoordinateRing.mk W0.toAffine (C (C (p.eval a))) +
            Affine.CoordinateRing.mk W0.toAffine (C (C (q.eval a))) *
              Affine.CoordinateRing.mk W0.toAffine (C (C b)) = 0 := by
          rw [← map_mul, ← map_add, ← C_mul, ← C_add]
          have : C (p.eval a) + C (q.eval a) * C b = (0 : ℂ[X]) := by
            rw [← C_mul, ← C_add, hz, C_0]
          rw [this, C_0, map_zero]
        rw [mul_sub]
        linear_combination h0
      rw [hp1, hq1, ← hzC]
      abel
    rw [hdecomp]
    have hXmem : Affine.CoordinateRing.XClass W0.toAffine a ∈
        Affine.CoordinateRing.XYIdeal W0.toAffine a (C b) :=
      Ideal.subset_span (by simp)
    have hYmem : Affine.CoordinateRing.YClass W0.toAffine (C b) ∈
        Affine.CoordinateRing.XYIdeal W0.toAffine a (C b) :=
      Ideal.subset_span (by simp)
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [Affine.CoordinateRing.smul, mul_one, C_mul, map_mul,
        show Affine.CoordinateRing.mk W0.toAffine (C (X - C a)) =
          Affine.CoordinateRing.XClass W0.toAffine a from rfl]
      exact Ideal.mul_mem_right _ _ hXmem
    · rw [Affine.CoordinateRing.smul, C_mul, map_mul,
        show Affine.CoordinateRing.mk W0.toAffine (C (X - C a)) =
          Affine.CoordinateRing.XClass W0.toAffine a from rfl, mul_assoc]
      exact Ideal.mul_mem_right _ _ hXmem
    · rw [Affine.CoordinateRing.smul]
      exact Ideal.mul_mem_left _ _ hYmem

lemma localRing_affine_mem_of_eval {a b : ℂ} (hns : W0.toAffine.Nonsingular a b)
    (num den : R0) (hden : evalHom a b ((W0_equation_iff a b).mp hns.1) den ≠ 0) :
    ι0 num / ι0 den ∈ localRing W0 (.some a b hns) := by
  refine ⟨num, den, ?_, ?_⟩
  · rw [mem_XYIdeal_iff a b ((W0_equation_iff a b).mp hns.1)]
    exact hden
  · have hdn : ι0 den ≠ 0 := by
      intro h0
      apply hden
      rw [show den = 0 from ι0_inj (h0.trans (map_zero ι0).symm), map_zero]
    change ι0 num / ι0 den * ι0 den = ι0 num
    rw [div_mul_cancel₀ _ hdn]

lemma localRing_affine_sub {a b : ℂ} (hns : W0.toAffine.Nonsingular a b) {f g : K0}
    (hf : f ∈ localRing W0 (.some a b hns)) (hg : g ∈ localRing W0 (.some a b hns)) :
    f - g ∈ localRing W0 (.some a b hns) := by
  rcases hf with ⟨a₁, b₁, hb₁, hfa⟩
  rcases hg with ⟨a₂, b₂, hb₂, hga⟩
  have heq := (W0_equation_iff a b).mp hns.1
  rw [mem_XYIdeal_iff a b heq] at hb₁ hb₂
  have hb₁₂ : b₁ * b₂ ∉ Affine.CoordinateRing.XYIdeal W0.toAffine a (C b) := by
    rw [mem_XYIdeal_iff a b heq, map_mul]
    exact mul_ne_zero hb₁ hb₂
  refine ⟨a₁ * b₂ - a₂ * b₁, b₁ * b₂, hb₁₂, ?_⟩
  change f * ι0 b₁ = ι0 a₁ at hfa
  change g * ι0 b₂ = ι0 a₂ at hga
  change (f - g) * ι0 (b₁ * b₂) = ι0 (a₁ * b₂ - a₂ * b₁)
  calc (f - g) * ι0 (b₁ * b₂)
      = (f * ι0 b₁) * ι0 b₂ - (g * ι0 b₂) * ι0 b₁ := by rw [map_mul]; ring
    _ = ι0 a₁ * ι0 b₂ - ι0 a₂ * ι0 b₁ := by rw [hfa, hga]
    _ = ι0 (a₁ * b₂ - a₂ * b₁) := by rw [map_sub, map_mul, map_mul]

lemma localRing_affine_smul {a b : ℂ} (hns : W0.toAffine.Nonsingular a b) (c : ℂ) {f : K0}
    (hf : f ∈ localRing W0 (.some a b hns)) :
    cK c * f ∈ localRing W0 (.some a b hns) := by
  rcases hf with ⟨a₁, b₁, hb₁, hfa⟩
  refine ⟨(C c • (1 : R0)) * a₁, b₁, hb₁, ?_⟩
  change f * ι0 b₁ = ι0 a₁ at hfa
  change cK c * f * ι0 b₁ = ι0 ((C c • (1 : R0)) * a₁)
  calc cK c * f * ι0 b₁
      = cK c * (f * ι0 b₁) := by ring
    _ = ι0 (C c • (1 : R0)) * ι0 a₁ := by rw [hfa]; rfl
    _ = ι0 ((C c • (1 : R0)) * a₁) := by rw [← map_mul]

/-! ### The counterexample matrix M0 -/

noncomputable def M0 : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) K0 :=
  fun i j => match i, j with
  | 0, Sum.inr 0 => -1
  | 1, Sum.inl 1 => 1
  | 1, Sum.inl 2 => x0
  | 1, Sum.inr 1 => -y0
  | 2, Sum.inl 1 => x0
  | 2, Sum.inl 2 => 1
  | 2, Sum.inr 2 => -y0
  | _, _ => 0

lemma M0_linearIndependent : LinearIndependent K0 M0 := by
  change LinearIndependent K0 (fun i j => M0 i j)
  rw [linearIndependent_iff]
  intro l hl
  have hsum : ∑ j ∈ l.support, l j • (fun k => M0 j k) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have h0 := congrFun hsum (Sum.inr 0)
  have h1 := congrFun hsum (Sum.inr 1)
  have h2 := congrFun hsum (Sum.inr 2)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
  ext i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  fin_cases i
  · by_cases hi : (0 : Fin 3) ∈ l.support
    · rw [Finset.sum_eq_single 0
          (fun j _ hj => by fin_cases j <;> simp [M0] <;> exact absurd rfl hj)
          (fun h => absurd hi h)] at h0
      simp only [M0, mul_neg, mul_one, neg_eq_zero] at h0
      exact h0
    · simpa using hi
  · by_cases hi : (1 : Fin 3) ∈ l.support
    · rw [Finset.sum_eq_single 1
          (fun j _ hj => by fin_cases j <;> simp [M0] <;> exact absurd rfl hj)
          (fun h => absurd hi h)] at h1
      simp only [M0, mul_neg, neg_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right y0_ne_zero
    · simpa using hi
  · by_cases hi : (2 : Fin 3) ∈ l.support
    · rw [Finset.sum_eq_single 2
          (fun j _ hj => by fin_cases j <;> simp [M0] <;> exact absurd rfl hj)
          (fun h => absurd hi h)] at h2
      simp only [M0, mul_neg, neg_eq_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right y0_ne_zero
    · simpa using hi

lemma M0_lagrangian : M0 * Matrix.J (Fin 3) K0 * M0.transpose = 0 := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_three, M0])
  all_goals ring

noncomputable def M0R : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) R0 :=
  Matrix.of fun i j => match i, j with
  | 0, Sum.inr 0 => -1
  | 1, Sum.inl 1 => 1
  | 1, Sum.inl 2 => xC
  | 1, Sum.inr 1 => -yC
  | 2, Sum.inl 1 => xC
  | 2, Sum.inl 2 => 1
  | 2, Sum.inr 2 => -yC
  | _, _ => 0

noncomputable def pluckerR0 (σ : Fin 3 → Fin 3 ⊕ Fin 3) : R0 :=
  (M0R.submatrix id σ).det

lemma ι0_pluckerR0 (σ : Fin 3 → Fin 3 ⊕ Fin 3) : ι0 (pluckerR0 σ) = plucker M0 σ := by
  have hM : ∀ a b, ι0 (M0R a b) = M0 a b := by
    intro a b
    fin_cases a <;> rcases b with k | k <;> fin_cases k <;> simp [M0, M0R, x0, y0]
  rw [pluckerR0, plucker, RingHom.map_det]
  congr 1
  ext i j
  simpa using hM (id i) (σ j)

def IsSmallR0 (z : R0) : Prop :=
  ∃ p q : ℂ[X], z = p • (1 : R0) + q • yC ∧ p.natDegree ≤ 3 ∧ q.natDegree ≤ 1

lemma isSmallR0_zero : IsSmallR0 0 :=
  ⟨0, 0, by simp, by simp, by simp⟩

lemma isSmallR0_neg {z : R0} (hz : IsSmallR0 z) : IsSmallR0 (-z) := by
  rcases hz with ⟨p, q, rfl, hp, hq⟩
  refine ⟨-p, -q, ?_, by simpa using hp, by simpa using hq⟩
  rw [neg_add, neg_smul, neg_smul]

lemma isSmallR0_add {u v : R0} (hu : IsSmallR0 u) (hv : IsSmallR0 v) :
    IsSmallR0 (u + v) := by
  rcases hu with ⟨p1, q1, rfl, hp1, hq1⟩
  rcases hv with ⟨p2, q2, rfl, hp2, hq2⟩
  refine ⟨p1 + p2, q1 + q2, ?_, (natDegree_add_le p1 p2).trans (max_le hp1 hp2),
    (natDegree_add_le q1 q2).trans (max_le hq1 hq2)⟩
  rw [add_smul, add_smul]
  abel

lemma isSmallR0_sub {u v : R0} (hu : IsSmallR0 u) (hv : IsSmallR0 v) :
    IsSmallR0 (u - v) := by
  rw [sub_eq_add_neg]
  exact isSmallR0_add hu (isSmallR0_neg hv)

lemma natDegree_norm_of_isSmallR0 {z : R0} (hz : IsSmallR0 z) :
    (Algebra.norm ℂ[X] z).natDegree ≤ 6 := by
  rcases hz with ⟨p, q, rfl, hp, hq⟩
  rw [norm_smul_basis_W0]
  have h1 : (p ^ 2).natDegree ≤ 6 := natDegree_pow_le.trans (by omega)
  have h2 : (q ^ 2 * ((X : ℂ[X]) ^ 3 + X)).natDegree ≤ 6 := by
    refine natDegree_mul_le.trans ?_
    have hq2 : (q ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    have hcub : ((X : ℂ[X]) ^ 3 + X).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

def IsEntryR0 (z : R0) : Prop :=
  z = 0 ∨ z = 1 ∨ z = xC ∨ z = -yC

lemma isEntryR0_row1 (j : Fin 3 ⊕ Fin 3) : IsEntryR0 (M0R 1 j) := by
  rcases j with k | k <;> fin_cases k <;> simp [M0R, IsEntryR0]

lemma isEntryR0_row2 (j : Fin 3 ⊕ Fin 3) : IsEntryR0 (M0R 2 j) := by
  rcases j with k | k <;> fin_cases k <;> simp [M0R, IsEntryR0]

lemma isSmallR0_mul_entry {u v : R0} (hu : IsEntryR0 u) (hv : IsEntryR0 v) :
    IsSmallR0 (u * v) := by
  have hx1 : xC = (X : ℂ[X]) • (1 : R0) := by simp [xC, Affine.CoordinateRing.smul]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals
    try (rw [zero_mul]; exact isSmallR0_zero)
    try (rw [mul_zero]; exact isSmallR0_zero)
  · exact ⟨1, 0, by simp, by simp, by simp⟩
  · exact ⟨X, 0, by simp [hx1], by simp, by simp⟩
  · exact ⟨0, -1, by simp, by simp, by simp⟩
  · exact ⟨X, 0, by simp [hx1], by simp, by simp⟩
  · refine ⟨(X : ℂ[X]) ^ 2, 0, ?_, by simp, by simp⟩
    rw [hx1, smul_mul_smul_comm, one_mul, ← sq, zero_smul, add_zero]
  · refine ⟨0, -X, ?_, by simp, by simp⟩
    rw [hx1, mul_neg, smul_mul_assoc, one_mul, zero_smul, zero_add, neg_smul]
  · exact ⟨0, -1, by simp, by simp, by simp⟩
  · refine ⟨0, -X, ?_, by simp, by simp⟩
    rw [hx1, neg_mul, mul_comm yC ((X : ℂ[X]) • (1 : R0)), smul_mul_assoc, one_mul, zero_smul,
      zero_add, neg_smul]
  · refine ⟨(X : ℂ[X]) ^ 3 + X, 0, ?_,
        (natDegree_add_le _ _).trans (max_le (by simp) (by simp)), by simp⟩
    rw [neg_mul_neg, ← sq, yC_sq, zero_smul, add_zero]

lemma isSmallR0_triple (j0 j1 j2 : Fin 3 ⊕ Fin 3) :
    IsSmallR0 (M0R 0 j0 * M0R 1 j1 * M0R 2 j2) := by
  have h0 : M0R 0 j0 = 0 ∨ M0R 0 j0 = -1 := by
    rcases j0 with k | k <;> fin_cases k <;> simp [M0R]
  rcases h0 with h | h
  · rw [h, zero_mul, zero_mul]
    exact isSmallR0_zero
  · rw [h, neg_one_mul, neg_mul]
    exact isSmallR0_neg (isSmallR0_mul_entry (isEntryR0_row1 j1) (isEntryR0_row2 j2))

lemma natDegree_norm_pluckerR0 (σ : Fin 3 → Fin 3 ⊕ Fin 3) :
    (Algebra.norm ℂ[X] (pluckerR0 σ)).natDegree ≤ 6 := by
  refine natDegree_norm_of_isSmallR0 ?_
  rw [pluckerR0, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq]
  repeat (first
    | apply isSmallR0_add
    | apply isSmallR0_sub
    | exact isSmallR0_triple _ _ _)

lemma x0_div_y0_mem_maxIdeal : x0 / y0 ∈ maxIdeal W0 .zero := by
  constructor
  · refine ⟨xC, yC, yC_ne_zero, ?_, ?_⟩
    · change x0 / y0 * y0 = x0
      rw [div_mul_cancel₀ _ y0_ne_zero]
    · rw [natDegree_norm_X, natDegree_norm_Y]; omega
  · rintro ⟨a, b, hb, hba, hdeg⟩
    change (x0 / y0)⁻¹ * ι0 b = ι0 a at hba
    rw [inv_div] at hba
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hba
      have hy : y0 / x0 = 0 := by
        have := congrArg (· * (ι0 b)⁻¹) hba
        have hb0 : ι0 b ≠ 0 := fun h => hb (ι0_inj (by simpa using h))
        simpa [hb0] using this
      rcases div_eq_zero_iff.mp hy with h | h
      · exact y0_ne_zero h
      · exact x0_ne_zero h
    have hmul : yC * b = xC * a := by
      apply ι0_inj
      have hx0 : x0 ≠ 0 := x0_ne_zero
      have h1 : (y0 / x0) * ι0 b * x0 = ι0 a * x0 := congrArg (· * x0) hba
      have h2 : y0 * ι0 b = x0 * ι0 a := by
        calc y0 * ι0 b = (y0 / x0) * ι0 b * x0 := by field_simp [hx0]
          _ = ι0 a * x0 := h1
          _ = x0 * ι0 a := mul_comm _ _
      simpa [x0, y0, map_mul] using h2
    have hd := congrArg (fun z : R0 => (Algebra.norm ℂ[X] z).natDegree) hmul
    rw [natDegree_norm_mul yC_ne_zero hb, natDegree_norm_mul xC_ne_zero ha,
      natDegree_norm_Y, natDegree_norm_X] at hd
    omega

lemma M0_plucker : PluckerSectionsOfSixP W0 M0 := by
  intro Q
  rcases Q with _ | ⟨a, b, hns⟩
  · constructor
    · intro σ h hmem
      rcases hmem with ⟨⟨num, den, hden, hnum, hdeg⟩, hinv⟩
      have hnum_ne : num ≠ 0 := by
        intro hn0
        apply hinv
        have hh0 : h = 0 := by
          change h * ι0 den = ι0 num at hnum
          have hden0 : ι0 den ≠ 0 := fun hz => hden (ι0_inj (by simpa using hz))
          have := congrArg (· * (ι0 den)⁻¹) hnum
          simpa [hn0, hden0] using this
        rw [hh0, inv_zero]
        refine ⟨0, 1, one_ne_zero, by simp, by simp [natDegree_norm_zero]⟩
      have hdeg_lt : (Algebra.norm ℂ[X] num).natDegree < (Algebra.norm ℂ[X] den).natDegree := by
        by_contra hle
        push Not at hle
        apply hinv
        refine ⟨den, num, hnum_ne, ?_, hle⟩
        have hden0 : ι0 den ≠ 0 := fun hz => hden (ι0_inj (by simpa using hz))
        have hnum0 : ι0 num ≠ 0 := fun hz => hnum_ne (ι0_inj (by simpa using hz))
        have hh0 : h = ι0 num / ι0 den := by
          change h * ι0 den = ι0 num at hnum
          exact eq_div_of_mul_eq hden0 hnum
        change h⁻¹ * ι0 num = ι0 den
        rw [hh0, inv_div, div_mul_cancel₀ _ hnum0]
      rw [← ι0_pluckerR0]
      by_cases hp0 : pluckerR0 σ = 0
      · rw [hp0, map_zero, zero_mul]
        refine ⟨0, 1, one_ne_zero, by simp, by simp [natDegree_norm_zero]⟩
      · refine ⟨pluckerR0 σ * num ^ 6, den ^ 6, pow_ne_zero 6 hden, ?_, ?_⟩
        · have hnum' : h * ι0 den = ι0 num := hnum
          calc ι0 (pluckerR0 σ) * h ^ 6 * ι0 (den ^ 6)
              = ι0 (pluckerR0 σ) * (h * ι0 den) ^ 6 := by simp [ι0]; ring
            _ = ι0 (pluckerR0 σ) * (ι0 num) ^ 6 := by rw [hnum']
            _ = ι0 (pluckerR0 σ * num ^ 6) := by simp [ι0]
        · rw [natDegree_norm_mul hp0 (pow_ne_zero 6 hnum_ne),
            natDegree_norm_pow hnum_ne 6, natDegree_norm_pow hden 6]
          have h6 := natDegree_norm_pluckerR0 σ
          omega
    · refine ⟨Sum.inr, ?_⟩
      intro g hg
      have hpl : plucker M0 Sum.inr = -(y0 ^ 2) := by
        simp [plucker, M0, Matrix.det_fin_three]; ring
      have hg6 := hg (x0 / y0) x0_div_y0_mem_maxIdeal
      rcases hg6 with ⟨num, den, hden, hnum, hdeg⟩
      have hy2_ne : -(y0 ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 y0_ne_zero)
      refine ⟨g / (-(y0 ^ 2)), ?_, ?_⟩
      · by_cases hnum0 : num = 0
        · have hg0 : g = 0 := by
            have hden0 : ι0 den ≠ 0 :=
              fun hz => hden (ι0_inj (hz.trans (map_zero ι0).symm))
            have hxy0 : (x0 / y0) ^ 6 ≠ 0 := pow_ne_zero 6 (div_ne_zero x0_ne_zero y0_ne_zero)
            change g * (x0 / y0) ^ 6 * ι0 den = ι0 num at hnum
            have := congrArg (· * (ι0 den)⁻¹) hnum
            rw [mul_inv_cancel_right₀ hden0, hnum0, map_zero, zero_mul] at this
            exact (mul_eq_zero.mp this).resolve_right hxy0
          rw [hg0, zero_div]
          refine ⟨0, 1, one_ne_zero, by simp, by simp [natDegree_norm_zero]⟩
        · refine ⟨num * yC ^ 4, -(den * xC ^ 6),
            neg_ne_zero.mpr (mul_ne_zero hden (pow_ne_zero 6 xC_ne_zero)), ?_, ?_⟩
          · have : g * (x0 / y0) ^ 6 * ι0 den = ι0 num := hnum
            simp only [map_neg, map_mul, map_pow]
            calc (g / -(y0 ^ 2)) * -(ι0 den * x0 ^ 6)
                = g * (x0 / y0) ^ 6 * ι0 den * y0 ^ 4 := by field_simp [y0_ne_zero]
              _ = ι0 num * y0 ^ 4 := by rw [this]
          · rw [natDegree_norm_neg, natDegree_norm_mul hnum0 (pow_ne_zero 4 yC_ne_zero),
              natDegree_norm_mul hden (pow_ne_zero 6 xC_ne_zero),
              natDegree_norm_pow yC_ne_zero 4, natDegree_norm_pow xC_ne_zero 6,
              natDegree_norm_Y, natDegree_norm_X]
            omega
      · rw [hpl, div_mul_cancel₀ _ hy2_ne]
  · constructor
    · intro σ
      rw [← ι0_pluckerR0]
      refine ⟨pluckerR0 σ, 1, ?_, by simp [ι0]⟩
      intro hmem
      have := (mem_XYIdeal_iff a b ((W0_equation_iff a b).mp hns.1) 1).mp hmem
      simp at this
    · have heq := (W0_equation_iff a b).mp hns.1
      by_cases hb : b = 0
      · refine ⟨![Sum.inr 0, Sum.inl 1, Sum.inl 2], ?_⟩
        have hpl : plucker M0 ![Sum.inr 0, Sum.inl 1, Sum.inl 2] = -(1 - x0 ^ 2) := by
          simp [plucker, M0, Matrix.det_fin_three]; ring
        have hplR : plucker M0 ![Sum.inr 0, Sum.inl 1, Sum.inl 2] =
            ι0 (-((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) := by
          rw [hpl]
          simp [ι0, x0, xC, Affine.CoordinateRing.smul]
        have hne_ev : evalHom a b heq (-((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) ≠ 0 := by
          rw [map_neg, ← add_zero ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)),
            ← zero_smul ℂ[X] yC, evalHom_smul_basis a b heq (1 - X ^ 2) 0]
          have ha : a * (a ^ 2 + 1) = 0 := by
            rw [hb] at heq
            linear_combination -heq
          simp only [eval_sub, eval_one, eval_pow, eval_X, neg_ne_zero]
          rcases mul_eq_zero.mp ha with rfl | ha2
          · norm_num
          · have ha2' : a ^ 2 = -1 := by linear_combination ha2
            rw [ha2']
            norm_num
        intro g hg
        rcases hg with ⟨num, den, hden, hnum⟩
        have hden_ev : evalHom a b heq den ≠ 0 := by
          rw [mem_XYIdeal_iff a b heq] at hden
          exact hden
        refine ⟨g / plucker M0 ![Sum.inr 0, Sum.inl 1, Sum.inl 2], ?_, ?_⟩
        · rw [hplR]
          have hmul_ev : evalHom a b heq (den * -((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) ≠ 0 := by
            rw [map_mul]
            exact mul_ne_zero hden_ev hne_ev
          have hden0 : ι0 den ≠ 0 :=
            fun hz => hden_ev (by rw [show den = 0 from ι0_inj (hz.trans (map_zero ι0).symm), map_zero])
          have hpl0 : ι0 (-((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) ≠ 0 :=
            fun hz => hne_ev (by
              rw [show -((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) = 0 from
                ι0_inj (hz.trans (map_zero ι0).symm), map_zero])
          have hg_eq : g / ι0 (-((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) =
              ι0 num / ι0 (den * -((1 - (X : ℂ[X]) ^ 2) • (1 : R0))) := by
            have hg_val : g = ι0 num / ι0 den := by
              apply eq_div_of_mul_eq hden0
              change g * ι0 den = ι0 num at hnum
              exact hnum
            rw [map_mul, hg_val]
            field_simp [hden0, hpl0]
          rw [hg_eq]
          exact localRing_affine_mem_of_eval hns num _ hmul_ev
        · rw [div_mul_cancel₀ _ (by
            rw [hplR]
            intro hz
            exact hne_ev (by
              rw [show -((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) = 0 from
                ι0_inj (hz.trans (map_zero ι0).symm), map_zero]))]
      · refine ⟨Sum.inr, ?_⟩
        have hpl : plucker M0 Sum.inr = -(y0 ^ 2) := by
          simp [plucker, M0, Matrix.det_fin_three]; ring
        have hplR : plucker M0 Sum.inr = ι0 (-(yC ^ 2)) := by
          rw [hpl]; simp [ι0, y0]
        have hne_ev : evalHom a b heq (-(yC ^ 2)) ≠ 0 := by
          have : evalHom a b heq yC = b := by
            have := evalHom_smul_basis a b heq 0 1
            simpa using this
          rw [map_neg, map_pow, this]
          exact neg_ne_zero.mpr (pow_ne_zero 2 hb)
        intro g hg
        rcases hg with ⟨num, den, hden, hnum⟩
        have hden_ev : evalHom a b heq den ≠ 0 := by
          rw [mem_XYIdeal_iff a b heq] at hden
          exact hden
        refine ⟨g / plucker M0 Sum.inr, ?_, ?_⟩
        · rw [hplR]
          have hmul_ev : evalHom a b heq (den * -(yC ^ 2)) ≠ 0 := by
            rw [map_mul]
            exact mul_ne_zero hden_ev hne_ev
          have hden0 : ι0 den ≠ 0 :=
            fun hz => hden_ev (by rw [show den = 0 from ι0_inj (hz.trans (map_zero ι0).symm), map_zero])
          have hpl0 : ι0 (-(yC ^ 2)) ≠ 0 :=
            fun hz => hne_ev (by rw [show -(yC ^ 2) = 0 from ι0_inj (hz.trans (map_zero ι0).symm), map_zero])
          have hg_eq : g / ι0 (-(yC ^ 2)) = ι0 num / ι0 (den * -(yC ^ 2)) := by
            have hg_val : g = ι0 num / ι0 den := by
              apply eq_div_of_mul_eq hden0
              change g * ι0 den = ι0 num at hnum
              exact hnum
            rw [map_mul, hg_val]
            field_simp [hden0, hpl0]
          rw [hg_eq]
          exact localRing_affine_mem_of_eval hns num _ hmul_ev
        · rw [div_mul_cancel₀ _ (by rw [hpl]; exact neg_ne_zero.mpr (pow_ne_zero 2 y0_ne_zero))]

/-! ### The quotient map ψ0 and 7 global sections -/

noncomputable def ψ0 : (Fin 3 ⊕ Fin 3 → K0) →ₗ[K0] (Fin 3 → K0) where
  toFun v := ![v (Sum.inl 0),
    y0 * v (Sum.inl 1) + v (Sum.inr 1) + x0 * v (Sum.inr 2),
    y0 * v (Sum.inl 2) + x0 * v (Sum.inr 1) + v (Sum.inr 2)]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

noncomputable def s0 : (Fin 3 → K0) →ₗ[K0] (Fin 3 ⊕ Fin 3 → K0) where
  toFun u := Sum.elim ![u 0, u 1 / y0, u 2 / y0] (fun _ => 0)
  map_add' u v := by ext j; rcases j with k | k <;> fin_cases k <;> simp [add_div]
  map_smul' c u := by ext j; rcases j with k | k <;> fin_cases k <;> simp [mul_div_assoc]

lemma ψ0_s0 (u : Fin 3 → K0) : ψ0 (s0 u) = u := by
  ext i
  fin_cases i <;> simp [ψ0, s0, mul_div_cancel₀ _ y0_ne_zero]

lemma ker_ψ0 : LinearMap.ker ψ0 = Submodule.span K0 (Set.range M0) := by
  apply le_antisymm
  · intro v hv
    have hv0 : v (Sum.inl 0) = 0 := congrFun hv 0
    have hv1 : y0 * v (Sum.inl 1) + v (Sum.inr 1) + x0 * v (Sum.inr 2) = 0 := congrFun hv 1
    have hv2 : y0 * v (Sum.inl 2) + x0 * v (Sum.inr 1) + v (Sum.inr 2) = 0 := congrFun hv 2
    have hv_eq : v = (-v (Sum.inr 0)) • M0 0 + (-v (Sum.inr 1) / y0) • M0 1 +
        (-v (Sum.inr 2) / y0) • M0 2 := by
      ext j
      rcases j with k | k <;> fin_cases k <;> simp [M0]
      · exact hv0
      · apply mul_left_cancel₀ y0_ne_zero
        calc y0 * v (Sum.inl 1) = -v (Sum.inr 1) - x0 * v (Sum.inr 2) := by linear_combination hv1
          _ = y0 * (-v (Sum.inr 1) / y0 + -v (Sum.inr 2) / y0 * x0) := by
            field_simp [y0_ne_zero]; ring
      · apply mul_left_cancel₀ y0_ne_zero
        calc y0 * v (Sum.inl 2) = -x0 * v (Sum.inr 1) - v (Sum.inr 2) := by linear_combination hv2
          _ = y0 * (-v (Sum.inr 1) / y0 * x0 + -v (Sum.inr 2) / y0) := by
            field_simp [y0_ne_zero]; ring
      · field_simp [y0_ne_zero]
      · field_simp [y0_ne_zero]
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp [ψ0, M0] <;> ring

noncomputable def vVec : Fin 7 → (Fin 3 → K0) :=
  ![ ![1, 0, 0], ![0, 1, 0], ![0, x0, 0], ![0, y0, 0], ![0, 0, 1], ![0, 0, x0], ![0, 0, y0] ]

lemma linearIndependent_one_x0_y0 (a b c : ℂ) (h : a • (1 : K0) + b • x0 + c • y0 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hR : (C a + C b * X) • (1 : R0) + C c • yC = 0 := by
    apply ι0_inj
    have h1 : ι0 ((C a + C b * X) • (1 : R0) + C c • yC) = a • (1 : K0) + b • x0 + c • y0 := by
      rw [map_add, ι0_C_add_C_mul_X, ι0_C_mul_yC, cK_mul_eq_smul]
    rw [h1, h, map_zero]
  have h0 := smul_basis_eq_zero_W0 hR
  have hc : c = 0 := by
    have := congrArg (fun p : ℂ[X] => p.eval 0) h0.2
    simpa using this
  have ha : a = 0 := by
    have := congrArg (fun p : ℂ[X] => p.eval 0) h0.1
    simpa using this
  have hb : b = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 1) h0.1
    simpa using this
  exact ⟨ha, hb, hc⟩

lemma vVec_linearIndependent : LinearIndependent ℂ vVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.smul_apply, vVec,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_zero, add_zero,
    Pi.zero_apply] at h0 h1 h2
  have hc0 : c 0 = 0 := by
    have := linearIndependent_one_x0_y0 (c 0) 0 0 (by simpa using h0)
    exact this.1
  have hc123 := linearIndependent_one_x0_y0 (c 1) (c 2) (c 3) (by simpa [add_assoc] using h1)
  have hc456 := linearIndependent_one_x0_y0 (c 4) (c 5) (c 6) (by simpa [add_assoc] using h2)
  intro i
  fin_cases i <;> simp [hc0, hc123.1, hc123.2.1, hc123.2.2, hc456.1, hc456.2.1, hc456.2.2]

lemma one_div_y0_mem_zero : 1 / y0 ∈ localRing W0 .zero := by
  refine ⟨1, yC, yC_ne_zero, ?_, ?_⟩
  · change 1 / y0 * y0 = ι0 1
    rw [map_one, one_div_mul_cancel y0_ne_zero]
  · rw [map_one, natDegree_one, natDegree_norm_Y]; omega

lemma inv_y0_mem_zero : y0⁻¹ ∈ localRing W0 .zero := by
  rw [← one_div]
  exact one_div_y0_mem_zero

lemma x0_div_y0_mem_zero : x0 / y0 ∈ localRing W0 .zero :=
  x0_div_y0_mem_maxIdeal.1

lemma zero_mem_localRing (Q : W0.toAffine.Point) : (0 : K0) ∈ localRing W0 Q := by
  rcases Q with _ | ⟨a, b, hns⟩
  · refine ⟨0, 1, one_ne_zero, by simp, ?_⟩
    have h0 : Algebra.norm ℂ[X] (0 : R0) = 0 := by simpa using norm_smul_basis_W0 0 0
    simp [h0]
  · refine ⟨0, 1, ?_, by simp⟩
    intro hmem
    have := (mem_XYIdeal_iff a b ((W0_equation_iff a b).mp hns.1) 1).mp hmem
    simp at this

lemma one_mem_localRing (Q : W0.toAffine.Point) : (1 : K0) ∈ localRing W0 Q := by
  rcases Q with _ | ⟨a, b, hns⟩
  · refine ⟨1, 1, one_ne_zero, by simp, by simp⟩
  · refine ⟨1, 1, ?_, by simp⟩
    intro hmem
    have := (mem_XYIdeal_iff a b ((W0_equation_iff a b).mp hns.1) 1).mp hmem
    simp at this

lemma one_sub_x0_sq_ne_zero : (1 : K0) - x0 ^ 2 ≠ 0 := by
  intro h
  have h1 : (1 - (X : ℂ[X]) ^ 2) • (1 : R0) = 0 := by
    apply ι0_inj
    have h2 : ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) = 1 - x0 ^ 2 := by
      rw [sub_smul, one_smul, map_sub, map_one, sq, ι0_poly_mul, ι0_X_smul, ← sq]
    rw [h2, h, map_zero]
  have h2 := (smul_basis_eq_zero_W0 (p := 1 - X ^ 2) (q := 0) (by simpa using h1)).1
  have h3 := congrArg (fun p : ℂ[X] => p.eval 0) h2
  norm_num at h3

lemma vVec_mem_image_stalkSix (i : Fin 7) (Q : W0.toAffine.Point) :
    vVec i ∈ ψ0 '' stalkSix W0 Q := by
  fin_cases i
  · refine ⟨Sum.elim ![1, 0, 0] ![0, 0, 0], ?_, ?_⟩
    · intro j; rcases j with k | k <;> fin_cases k <;>
        simp [zero_mem_localRing, one_mem_localRing]
    · ext j; fin_cases j <;> simp [ψ0, vVec]
  · -- ![0, 1, 0]
    rcases Q with _ | ⟨a, b, hns⟩
    · refine ⟨Sum.elim ![0, 1 / y0, 0] ![0, 0, 0], ?_, ?_⟩
      · intro j; rcases j with k | k <;> fin_cases k <;>
          simp [zero_mem_localRing, inv_y0_mem_zero]
      · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
    · have heq := (W0_equation_iff a b).mp hns.1
      by_cases hb : b = 0
      · have h1a : evalHom a b heq ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) ≠ 0 := by
          rw [← add_zero ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)), ← zero_smul ℂ[X] yC,
            evalHom_smul_basis a b heq (1 - X ^ 2) 0]
          have ha : a * (a ^ 2 + 1) = 0 := by rw [hb] at heq; linear_combination -heq
          simp only [eval_sub, eval_one, eval_pow, eval_X]
          rcases mul_eq_zero.mp ha with rfl | ha2
          · norm_num
          · have ha2' : a ^ 2 = -1 := by linear_combination ha2
            rw [ha2']; norm_num
        refine ⟨Sum.elim ![0, 0, 0] ![0, 1 / (1 - x0 ^ 2), -x0 / (1 - x0 ^ 2)], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          · rw [show (1 - x0 ^ 2)⁻¹ = ι0 1 / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns 1 _ h1a
          · rw [show -x0 / (1 - x0 ^ 2) = ι0 (-xC) / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns (-xC) _ h1a
        · ext j; fin_cases j <;> simp [ψ0, vVec]
          · field_simp [one_sub_x0_sq_ne_zero]; ring
          · field_simp [one_sub_x0_sq_ne_zero]; ring
      · have hyev : evalHom a b heq yC ≠ 0 := by
          have := evalHom_smul_basis a b heq 0 1
          simp only [zero_smul, zero_add, one_smul, eval_zero, eval_one, one_mul] at this
          exact this.trans_ne hb
        refine ⟨Sum.elim ![0, 1 / y0, 0] ![0, 0, 0], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          rw [show y0⁻¹ = ι0 1 / ι0 yC by simp [ι0, y0]]
          exact localRing_affine_mem_of_eval hns 1 yC hyev
        · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
  · -- ![0, x0, 0]
    rcases Q with _ | ⟨a, b, hns⟩
    · refine ⟨Sum.elim ![0, x0 / y0, 0] ![0, 0, 0], ?_, ?_⟩
      · intro j; rcases j with k | k <;> fin_cases k <;>
          simp [zero_mem_localRing, x0_div_y0_mem_zero]
      · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
    · have heq := (W0_equation_iff a b).mp hns.1
      by_cases hb : b = 0
      · have h1a : evalHom a b heq ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) ≠ 0 := by
          rw [← add_zero ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)), ← zero_smul ℂ[X] yC,
            evalHom_smul_basis a b heq (1 - X ^ 2) 0]
          have ha : a * (a ^ 2 + 1) = 0 := by rw [hb] at heq; linear_combination -heq
          simp only [eval_sub, eval_one, eval_pow, eval_X]
          rcases mul_eq_zero.mp ha with rfl | ha2
          · norm_num
          · have ha2' : a ^ 2 = -1 := by linear_combination ha2
            rw [ha2']; norm_num
        refine ⟨Sum.elim ![0, 0, 0] ![0, x0 / (1 - x0 ^ 2), -(x0 ^ 2) / (1 - x0 ^ 2)], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          · rw [show x0 / (1 - x0 ^ 2) = ι0 xC / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns xC _ h1a
          · rw [show -(x0 ^ 2) / (1 - x0 ^ 2) =
                ι0 (-(xC ^ 2)) / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns (-(xC ^ 2)) _ h1a
        · ext j; fin_cases j <;> simp [ψ0, vVec]
          · field_simp [one_sub_x0_sq_ne_zero]; ring
          · field_simp [one_sub_x0_sq_ne_zero]; ring
      · have hyev : evalHom a b heq yC ≠ 0 := by
          have := evalHom_smul_basis a b heq 0 1
          simp only [zero_smul, zero_add, one_smul, eval_zero, eval_one, one_mul] at this
          exact this.trans_ne hb
        refine ⟨Sum.elim ![0, x0 / y0, 0] ![0, 0, 0], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          rw [show x0 / y0 = ι0 xC / ι0 yC by simp [ι0, x0, y0]]
          exact localRing_affine_mem_of_eval hns xC yC hyev
        · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
  · -- ![0, y0, 0]
    refine ⟨Sum.elim ![0, 1, 0] ![0, 0, 0], ?_, ?_⟩
    · intro j; rcases j with k | k <;> fin_cases k <;>
        simp [zero_mem_localRing, one_mem_localRing]
    · ext j; fin_cases j <;> simp [ψ0, vVec]
  · -- ![0, 0, 1]
    rcases Q with _ | ⟨a, b, hns⟩
    · refine ⟨Sum.elim ![0, 0, 1 / y0] ![0, 0, 0], ?_, ?_⟩
      · intro j; rcases j with k | k <;> fin_cases k <;>
          simp [zero_mem_localRing, inv_y0_mem_zero]
      · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
    · have heq := (W0_equation_iff a b).mp hns.1
      by_cases hb : b = 0
      · have h1a : evalHom a b heq ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) ≠ 0 := by
          rw [← add_zero ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)), ← zero_smul ℂ[X] yC,
            evalHom_smul_basis a b heq (1 - X ^ 2) 0]
          have ha : a * (a ^ 2 + 1) = 0 := by rw [hb] at heq; linear_combination -heq
          simp only [eval_sub, eval_one, eval_pow, eval_X]
          rcases mul_eq_zero.mp ha with rfl | ha2
          · norm_num
          · have ha2' : a ^ 2 = -1 := by linear_combination ha2
            rw [ha2']; norm_num
        refine ⟨Sum.elim ![0, 0, 0] ![0, -x0 / (1 - x0 ^ 2), 1 / (1 - x0 ^ 2)], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          · rw [show -x0 / (1 - x0 ^ 2) = ι0 (-xC) / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns (-xC) _ h1a
          · rw [show (1 - x0 ^ 2)⁻¹ = ι0 1 / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns 1 _ h1a
        · ext j; fin_cases j <;> simp [ψ0, vVec]
          · field_simp [one_sub_x0_sq_ne_zero]; ring
          · field_simp [one_sub_x0_sq_ne_zero]; ring
      · have hyev : evalHom a b heq yC ≠ 0 := by
          have := evalHom_smul_basis a b heq 0 1
          simp only [zero_smul, zero_add, one_smul, eval_zero, eval_one, one_mul] at this
          exact this.trans_ne hb
        refine ⟨Sum.elim ![0, 0, 1 / y0] ![0, 0, 0], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          rw [show y0⁻¹ = ι0 1 / ι0 yC by simp [ι0, y0]]
          exact localRing_affine_mem_of_eval hns 1 yC hyev
        · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
  · -- ![0, 0, x0]
    rcases Q with _ | ⟨a, b, hns⟩
    · refine ⟨Sum.elim ![0, 0, x0 / y0] ![0, 0, 0], ?_, ?_⟩
      · intro j; rcases j with k | k <;> fin_cases k <;>
          simp [zero_mem_localRing, x0_div_y0_mem_zero]
      · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
    · have heq := (W0_equation_iff a b).mp hns.1
      by_cases hb : b = 0
      · have h1a : evalHom a b heq ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) ≠ 0 := by
          rw [← add_zero ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)), ← zero_smul ℂ[X] yC,
            evalHom_smul_basis a b heq (1 - X ^ 2) 0]
          have ha : a * (a ^ 2 + 1) = 0 := by rw [hb] at heq; linear_combination -heq
          simp only [eval_sub, eval_one, eval_pow, eval_X]
          rcases mul_eq_zero.mp ha with rfl | ha2
          · norm_num
          · have ha2' : a ^ 2 = -1 := by linear_combination ha2
            rw [ha2']; norm_num
        refine ⟨Sum.elim ![0, 0, 0] ![0, -(x0 ^ 2) / (1 - x0 ^ 2), x0 / (1 - x0 ^ 2)], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          · rw [show -(x0 ^ 2) / (1 - x0 ^ 2) =
                ι0 (-(xC ^ 2)) / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns (-(xC ^ 2)) _ h1a
          · rw [show x0 / (1 - x0 ^ 2) = ι0 xC / ι0 ((1 - (X : ℂ[X]) ^ 2) • (1 : R0)) by
              simp [ι0, Affine.CoordinateRing.smul, x0, xC]]
            exact localRing_affine_mem_of_eval hns xC _ h1a
        · ext j; fin_cases j <;> simp [ψ0, vVec]
          · field_simp [one_sub_x0_sq_ne_zero]; ring
          · field_simp [one_sub_x0_sq_ne_zero]; ring
      · have hyev : evalHom a b heq yC ≠ 0 := by
          have := evalHom_smul_basis a b heq 0 1
          simp only [zero_smul, zero_add, one_smul, eval_zero, eval_one, one_mul] at this
          exact this.trans_ne hb
        refine ⟨Sum.elim ![0, 0, x0 / y0] ![0, 0, 0], ?_, ?_⟩
        · intro j; rcases j with k | k <;> fin_cases k <;> simp [zero_mem_localRing]
          rw [show x0 / y0 = ι0 xC / ι0 yC by simp [ι0, x0, y0]]
          exact localRing_affine_mem_of_eval hns xC yC hyev
        · ext j; (fin_cases j <;> simp [ψ0, vVec]); field_simp [y0_ne_zero]
  · -- ![0, 0, y0]
    refine ⟨Sum.elim ![0, 0, 1] ![0, 0, 0], ?_, ?_⟩
    · intro j; rcases j with k | k <;> fin_cases k <;>
        simp [zero_mem_localRing, one_mem_localRing]
    · ext j; fin_cases j <;> simp [ψ0, vVec]

/-! ### Global sections of twist W0 2 D have dimension <= 2 -/

lemma exists_poly_den (f : K0) :
    ∃ (num : R0) (den : ℂ[X]), den ≠ 0 ∧ f = ι0 num / ι0 (den • (1 : R0)) := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R0) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rcases exists_smul_basis_W0 b with ⟨p, q, hb_eq⟩
  let b' : R0 := p • (1 : R0) - q • yC
  have hbb' : (p • (1 : R0) + q • yC) * b' = (p ^ 2 - q ^ 2 * (X ^ 3 + X)) • (1 : R0) := by
    have hmul : (p • (1 : R0) + q • yC) * (p • (1 : R0) - q • yC) =
        p • (1 : R0) * (p • (1 : R0)) - (q • yC) * (q • yC) := by ring
    have hp2 : p • (1 : R0) * (p • (1 : R0)) = (p ^ 2) • (1 : R0) := by
      rw [smul_mul_smul_comm, one_mul, ← sq]
    have hy2 : (q • yC) * (q • yC) = (q ^ 2 * (X ^ 3 + X)) • (1 : R0) := by
      rw [smul_mul_smul_comm, ← sq, ← sq, yC_sq, smul_smul]
    rw [hmul, hp2, hy2, ← sub_smul]
  let den : ℂ[X] := p ^ 2 - q ^ 2 * (X ^ 3 + X)
  have hden : den ≠ 0 := by
    have := norm_ne_zero_of_ne_zero hb0
    rw [← hb_eq, norm_smul_basis_W0 p q] at this
    exact this
  refine ⟨a * b', den, hden, ?_⟩
  have hden0 : ι0 (den • (1 : R0)) ≠ 0 := ι0_poly_smul_one_ne_zero hden
  apply eq_div_of_mul_eq hden0
  change f * ι0 b = ι0 a at h
  rw [← hb_eq] at h
  calc f * ι0 (den • (1 : R0))
      = f * ι0 ((p • (1 : R0) + q • yC) * b') := by rw [← hbb']
    _ = (f * ι0 (p • (1 : R0) + q • yC)) * ι0 b' := by rw [map_mul]; ring
    _ = ι0 a * ι0 b' := by rw [h]
    _ = ι0 (a * b') := by rw [← map_mul]

lemma cancel_root_eval_eq_zero {p q den : ℂ[X]} (hden : den ≠ 0) {r s : ℂ}
    (hs : s ^ 2 = r ^ 3 + r) (hns : W0.toAffine.Nonsingular r s)
    (hf : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den) • (1 : R0)) ∈
      localRing W0 (.some r s hns)) :
    p.eval r + q.eval r * s = 0 ∧ (s = 0 → q.eval r = 0) := by
  rcases hf with ⟨a₁, b₁, hb₁, hfa⟩
  change ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den) • (1 : R0)) * ι0 b₁ = ι0 a₁ at hfa
  have hmul_ne : (X - C r) * den ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) hden
  have hm0 : ι0 (((X - C r) * den) • (1 : R0)) ≠ 0 := ι0_poly_smul_one_ne_zero hmul_ne
  have hR : (p • (1 : R0) + q • yC) * b₁ = a₁ * (((X - C r) * den) • (1 : R0)) := by
    apply ι0_inj
    calc ι0 ((p • (1 : R0) + q • yC) * b₁)
        = ι0 (p • (1 : R0) + q • yC) * ι0 b₁ := by rw [map_mul]
      _ = (ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den) • (1 : R0)) * ι0 b₁) *
            ι0 (((X - C r) * den) • (1 : R0)) := by field_simp [hm0]
      _ = ι0 a₁ * ι0 (((X - C r) * den) • (1 : R0)) := by rw [hfa]
      _ = ι0 (a₁ * (((X - C r) * den) • (1 : R0))) := by rw [← map_mul]
  have hb₁_ev : evalHom r s hs b₁ ≠ 0 := by
    rw [mem_XYIdeal_iff r s hs] at hb₁
    exact hb₁
  have h_ev := congrArg (evalHom r s hs) hR
  have hrhs : evalHom r s hs (((X - C r) * den) • (1 : R0)) = 0 := by
    rw [← add_zero (((X - C r) * den) • (1 : R0)), ← zero_smul ℂ[X] yC,
      evalHom_smul_basis r s hs]
    simp
  rw [map_mul, map_mul, hrhs, mul_zero, evalHom_smul_basis r s hs] at h_ev
  have hpq : p.eval r + q.eval r * s = 0 := (mul_eq_zero.mp h_ev).resolve_right hb₁_ev
  refine ⟨hpq, ?_⟩
  intro hs0
  have hp0 : p.eval r = 0 := by simpa [hs0] using hpq
  rcases exists_smul_basis_W0 b₁ with ⟨b₁₀, b₁₁, rfl⟩
  rcases exists_smul_basis_W0 a₁ with ⟨a₁₀, a₁₁, rfl⟩
  rw [evalHom_smul_basis r s hs, hs0, mul_zero, add_zero] at hb₁_ev
  have hdiff : ((p • (1 : R0) + q • yC) * (b₁₀ • (1 : R0) + b₁₁ • yC)) -
      ((a₁₀ • (1 : R0) + a₁₁ • yC) * (((X - C r) * den) • (1 : R0))) = 0 := sub_eq_zero.mpr hR
  have hy_coeff : p * b₁₁ + q * b₁₀ - a₁₁ * ((X - C r) * den) = 0 := by
    have h1 : (p • (1 : R0) + q • yC) * (b₁₀ • (1 : R0) + b₁₁ • yC) =
        (p * b₁₀ + q * b₁₁ * (X ^ 3 + X)) • (1 : R0) + (p * b₁₁ + q * b₁₀) • yC := by
      have hm1 : (p • (1 : R0)) * (b₁₀ • (1 : R0)) = (p * b₁₀) • (1 : R0) := by
        rw [smul_mul_smul_comm, one_mul]
      have hm2 : (p • (1 : R0)) * (b₁₁ • yC) = (p * b₁₁) • yC := by
        rw [smul_mul_smul_comm, one_mul]
      have hm3 : (q • yC) * (b₁₀ • (1 : R0)) = (q * b₁₀) • yC := by
        rw [smul_mul_smul_comm, mul_one]
      have hm4 : (q • yC) * (b₁₁ • yC) = (q * b₁₁ * (X ^ 3 + X)) • (1 : R0) := by
        rw [smul_mul_smul_comm, ← sq, yC_sq, smul_smul]
      rw [add_mul, mul_add, mul_add, hm1, hm2, hm3, hm4, add_smul, add_smul]
      abel_nf
    have h2 : (a₁₀ • (1 : R0) + a₁₁ • yC) * (((X - C r) * den) • (1 : R0)) =
        (a₁₀ * ((X - C r) * den)) • (1 : R0) + (a₁₁ * ((X - C r) * den)) • yC := by
      rw [add_mul, smul_mul_smul_comm, one_mul, smul_mul_smul_comm, mul_one]
    rw [h1, h2] at hdiff
    have h3 : (p * b₁₀ + q * b₁₁ * (X ^ 3 + X) - a₁₀ * ((X - C r) * den)) • (1 : R0) +
        (p * b₁₁ + q * b₁₀ - a₁₁ * ((X - C r) * den)) • yC = 0 := by
      rw [sub_smul, sub_smul]
      linear_combination hdiff
    exact (smul_basis_eq_zero_W0 h3).2
  have hev_y := congrArg (eval r) hy_coeff
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, sub_self, zero_mul, eval_zero,
    hp0] at hev_y
  have hqb : q.eval r * b₁₀.eval r = 0 := by linear_combination hev_y
  exact (mul_eq_zero.mp hqb).resolve_right hb₁_ev

lemma cancel_root {p q den : ℂ[X]} (hden : den ≠ 0) {r s : ℂ}
    (hs : s ^ 2 = r ^ 3 + r)
    (h1 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den) • (1 : R0)) ∈
      localRing W0 (.some r s (W0_nonsingular_of_eq hs)))
    (h2 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den) • (1 : R0)) ∈
      localRing W0 (.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)))) :
    (X - C r) ∣ p ∧ (X - C r) ∣ q := by
  have c1 := cancel_root_eval_eq_zero hden hs (W0_nonsingular_of_eq hs) h1
  have c2 := cancel_root_eval_eq_zero hden (by simpa [neg_sq] using hs)
    (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)) h2
  have hp : p.eval r = 0 := by linear_combination (c1.1 + c2.1) / 2
  have hq : q.eval r = 0 := by
    by_cases hs0 : s = 0
    · exact c1.2 hs0
    · have : 2 * s * q.eval r = 0 := by linear_combination c1.1 - c2.1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hs0)
  exact ⟨dvd_iff_isRoot.mpr hp, dvd_iff_isRoot.mpr hq⟩

lemma exists_sqrt_C (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  have hdeg : (X ^ 2 - C w : ℂ[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num) w]
    simp
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C w) hdeg
  refine ⟨s, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hs
  linear_combination hs

lemma reduce_den_zero {f : K0} (hf : ∀ Q, f ∈ twist W0 2 .zero Q) :
    ∃ p q : ℂ[X], f = ι0 (p • (1 : R0) + q • yC) := by
  obtain ⟨num, den, hden, rfl⟩ := exists_poly_den f
  rcases exists_smul_basis_W0 num with ⟨p, q, rfl⟩
  suffices H : ∀ (n : ℕ) (p q den : ℂ[X]), den ≠ 0 → den.natDegree ≤ n →
      (∀ Q, ι0 (p • (1 : R0) + q • yC) / ι0 (den • (1 : R0)) ∈ twist W0 2 .zero Q) →
      ∃ p' q' : ℂ[X], ι0 (p • (1 : R0) + q • yC) / ι0 (den • (1 : R0)) =
        ι0 (p' • (1 : R0) + q' • yC) by
    exact H den.natDegree p q den hden le_rfl hf
  intro n
  induction n with
  | zero =>
    intro p q den hden hdeg _
    have hc := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
    rcases hc with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by simpa using hden
    refine ⟨C c⁻¹ * p, C c⁻¹ * q, ?_⟩
    have hden0 := ι0_poly_smul_one_ne_zero hden
    rw [div_eq_iff hden0, ← map_mul, mul_comm _ (C c • (1 : R0)), smul_basis_C_inv hc0 p q]
  | succ k ih =>
    intro p q den hden hdeg htw
    by_cases h0 : den.natDegree = 0
    · exact ih p q den hden (by omega) htw
    · have hdnz : den.degree ≠ 0 := by
        intro hd
        exact h0 (natDegree_eq_of_degree_eq_some (by rw [hd]; rfl))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root den hdnz
      obtain ⟨den', hden_eq⟩ := dvd_iff_isRoot.mpr hr
      have hden'0 : den' ≠ 0 := fun hz => hden (by simp [hden_eq, hz])
      obtain ⟨s, hs⟩ := exists_sqrt_C (r ^ 3 + r)
      have hne1 : (Affine.Point.some r s (W0_nonsingular_of_eq hs) : W0.toAffine.Point) ≠ .zero :=
        fun h => by cases h
      have hne2 : (Affine.Point.some r (-s)
          (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)) : W0.toAffine.Point) ≠ .zero :=
        fun h => by cases h
      have h1 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den') • (1 : R0)) ∈
          localRing W0 (.some r s (W0_nonsingular_of_eq hs)) := by
        have := htw (.some r s (W0_nonsingular_of_eq hs))
        simp only [twist, if_neg hne1, hden_eq] at this
        exact this
      have h2 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * den') • (1 : R0)) ∈
          localRing W0 (.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs))) := by
        have := htw (.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)))
        simp only [twist, if_neg hne2, hden_eq] at this
        exact this
      obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ := cancel_root hden'0 hs h1 h2
      have hdeg' : den'.natDegree ≤ k := by
        rw [hden_eq, natDegree_mul (X_sub_C_ne_zero r) hden'0, natDegree_X_sub_C] at hdeg
        omega
      have heq_f : ι0 (p • (1 : R0) + q • yC) / ι0 (den • (1 : R0)) =
          ι0 (p' • (1 : R0) + q' • yC) / ι0 (den' • (1 : R0)) := by
        rw [hp', hq', hden_eq]
        have hXr0 : ι0 ((X - C r) • (1 : R0)) ≠ 0 := ι0_poly_smul_one_ne_zero (X_sub_C_ne_zero r)
        have hnum_eq : ι0 (((X - C r) * p') • (1 : R0) + ((X - C r) * q') • yC) =
            ι0 ((X - C r) • (1 : R0)) * ι0 (p' • (1 : R0) + q' • yC) := by
          simp only [Affine.CoordinateRing.smul, map_add, map_mul, mul_one]; ring
        have hden_eq' : ι0 (((X - C r) * den') • (1 : R0)) =
            ι0 ((X - C r) • (1 : R0)) * ι0 (den' • (1 : R0)) := by
          rw [ι0_poly_mul]
        rw [hnum_eq, hden_eq', mul_div_mul_left _ _ hXr0]
      rw [heq_f]
      exact ih p' q' den' hden'0 hdeg' (fun Q => heq_f ▸ htw Q)

lemma split_X_sub_C (den : ℂ[X]) (hden : den ≠ 0) (xD : ℂ) :
    ∃ (m : ℕ) (den₁ : ℂ[X]), den₁ ≠ 0 ∧ den₁.eval xD ≠ 0 ∧ den = (X - C xD) ^ m * den₁ := by
  suffices H : ∀ (n : ℕ) (d : ℂ[X]), d ≠ 0 → d.natDegree ≤ n →
      ∃ (m : ℕ) (d₁ : ℂ[X]), d₁ ≠ 0 ∧ d₁.eval xD ≠ 0 ∧ d = (X - C xD) ^ m * d₁ from
    H den.natDegree den hden le_rfl
  intro n
  induction n with
  | zero =>
    intro d hd hdeg
    refine ⟨0, d, hd, ?_, by simp⟩
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
    simpa using hd
  | succ k ih =>
    intro d hd hdeg
    by_cases hev : d.eval xD = 0
    · obtain ⟨d', hd'⟩ := dvd_iff_isRoot.mpr hev
      have hd'0 : d' ≠ 0 := fun hz => hd (by simp [hd', hz])
      have hdeg' : d'.natDegree ≤ k := by
        rw [hd', natDegree_mul (X_sub_C_ne_zero xD) hd'0, natDegree_X_sub_C] at hdeg
        omega
      obtain ⟨m, d₁, hd₁0, hd₁ev, hd'eq⟩ := ih d' hd'0 hdeg'
      refine ⟨m + 1, d₁, hd₁0, hd₁ev, ?_⟩
      rw [hd', hd'eq, pow_succ']
      ring
    · exact ⟨0, d, hd, hev, by simp⟩

lemma reduce_den_affine {f : K0} (xD yD : ℂ) (hnsD : W0.toAffine.Nonsingular xD yD)
    (hf : ∀ Q, f ∈ twist W0 2 (.some xD yD hnsD) Q) :
    ∃ (p q : ℂ[X]) (m : ℕ), f = ι0 (p • (1 : R0) + q • yC) / (x0 - cK xD) ^ m := by
  obtain ⟨num, den, hden, rfl⟩ := exists_poly_den f
  rcases exists_smul_basis_W0 num with ⟨p, q, rfl⟩
  obtain ⟨m, den₁, hden₁0, hden₁ev, rfl⟩ := split_X_sub_C den hden xD
  suffices H : ∀ (n : ℕ) (p q den₁ : ℂ[X]), den₁ ≠ 0 → den₁.eval xD ≠ 0 → den₁.natDegree ≤ n →
      (∀ Q, ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C xD) ^ m * den₁) • (1 : R0)) ∈
        twist W0 2 (.some xD yD hnsD) Q) →
      ∃ p' q' : ℂ[X], ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C xD) ^ m * den₁) • (1 : R0)) =
        ι0 (p' • (1 : R0) + q' • yC) / (x0 - cK xD) ^ m by
    obtain ⟨p', q', hpq⟩ := H den₁.natDegree p q den₁ hden₁0 hden₁ev le_rfl hf
    exact ⟨p', q', m, hpq⟩
  intro n
  induction n with
  | zero =>
    intro p q den₁ hden₁0 _ hdeg _
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
    have hc0 : c ≠ 0 := by simpa using hden₁0
    refine ⟨C c⁻¹ * p, C c⁻¹ * q, ?_⟩
    have hden_eq : ι0 (((X - C xD) ^ m * C c) • (1 : R0)) =
        (x0 - cK xD) ^ m * ι0 (C c • (1 : R0)) := by
      rw [ι0_poly_mul, ι0_X_sub_C_pow]
    have hxpow0 : (x0 - cK xD) ^ m ≠ 0 := pow_ne_zero m (X_sub_C_ne_zero_K0 xD)
    have hcR0 : ι0 (C c • (1 : R0)) ≠ 0 := ι0_poly_smul_one_ne_zero hden₁0
    have h1 : ι0 (p • (1 : R0) + q • yC) =
        ι0 ((C c⁻¹ * p) • (1 : R0) + (C c⁻¹ * q) • yC) * ι0 (C c • (1 : R0)) := by
      rw [← map_mul, mul_comm _ (C c • (1 : R0)), smul_basis_C_inv hc0 p q]
    rw [hden_eq, h1]
    field_simp [hxpow0, hcR0]
  | succ k ih =>
    intro p q den₁ hden₁0 hden₁ev hdeg htw
    by_cases h0 : den₁.natDegree = 0
    · exact ih p q den₁ hden₁0 hden₁ev (by omega) htw
    · have hdnz : den₁.degree ≠ 0 := by
        intro hd
        exact h0 (natDegree_eq_of_degree_eq_some (by rw [hd]; rfl))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root den₁ hdnz
      obtain ⟨den', hden_eq⟩ := dvd_iff_isRoot.mpr hr
      have hden'0 : den' ≠ 0 := fun hz => hden₁0 (by simp [hden_eq, hz])
      have hrx : r ≠ xD := by
        intro h
        subst h
        exact hden₁ev hr
      have hden'ev : den'.eval xD ≠ 0 := by
        intro hz
        apply hden₁ev
        simp [hden_eq, hz]
      obtain ⟨s, hs⟩ := exists_sqrt_C (r ^ 3 + r)
      have hne1 : Affine.Point.some r s (W0_nonsingular_of_eq hs) ≠
          Affine.Point.some xD yD hnsD := by
        intro h; exact hrx (Affine.Point.some.inj h).1
      have hne2 : Affine.Point.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)) ≠
          Affine.Point.some xD yD hnsD := by
        intro h; exact hrx (Affine.Point.some.inj h).1
      have hmul_eq : (X - C xD) ^ m * den₁ = (X - C r) * ((X - C xD) ^ m * den') := by
        rw [hden_eq]; ring
      have hxm_ne : (X - C xD) ^ m * den' ≠ 0 :=
        mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero xD)) hden'0
      have h1 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * ((X - C xD) ^ m * den')) • (1 : R0)) ∈
          localRing W0 (.some r s (W0_nonsingular_of_eq hs)) := by
        have := htw (.some r s (W0_nonsingular_of_eq hs))
        simp only [twist, if_neg hne1, hmul_eq] at this
        exact this
      have h2 : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C r) * ((X - C xD) ^ m * den')) • (1 : R0)) ∈
          localRing W0 (.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs))) := by
        have := htw (.some r (-s) (W0_nonsingular_of_eq (by simpa [neg_sq] using hs)))
        simp only [twist, if_neg hne2, hmul_eq] at this
        exact this
      obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ := cancel_root hxm_ne hs h1 h2
      have hdeg' : den'.natDegree ≤ k := by
        rw [hden_eq, natDegree_mul (X_sub_C_ne_zero r) hden'0, natDegree_X_sub_C] at hdeg
        omega
      have heq_f : ι0 (p • (1 : R0) + q • yC) / ι0 (((X - C xD) ^ m * den₁) • (1 : R0)) =
          ι0 (p' • (1 : R0) + q' • yC) / ι0 (((X - C xD) ^ m * den') • (1 : R0)) := by
        rw [hp', hq', hmul_eq]
        have hXr0 : ι0 ((X - C r) • (1 : R0)) ≠ 0 := ι0_poly_smul_one_ne_zero (X_sub_C_ne_zero r)
        have hnum_eq : ι0 (((X - C r) * p') • (1 : R0) + ((X - C r) * q') • yC) =
            ι0 ((X - C r) • (1 : R0)) * ι0 (p' • (1 : R0) + q' • yC) := by
          simp only [Affine.CoordinateRing.smul, map_add, map_mul, mul_one]; ring
        have hden_eq' : ι0 (((X - C r) * ((X - C xD) ^ m * den')) • (1 : R0)) =
            ι0 ((X - C r) • (1 : R0)) * ι0 (((X - C xD) ^ m * den') • (1 : R0)) := by
          rw [ι0_poly_mul]
        rw [hnum_eq, hden_eq', mul_div_mul_left _ _ hXr0]
      rw [heq_f]
      exact ih p' q' den' hden'0 hden'ev hdeg' (fun Q => heq_f ▸ htw Q)

lemma y0_mem_maxIdeal_zero_Y {xD : ℂ} (hnsD : W0.toAffine.Nonsingular xD 0) :
    y0 ∈ maxIdeal W0 (.some xD 0 hnsD) := by
  have heq := (W0_equation_iff xD 0).mp hnsD.1
  constructor
  · refine ⟨yC, 1, ?_, by simp [y0, ι0]⟩
    intro hmem
    have := (mem_XYIdeal_iff xD 0 heq 1).mp hmem
    simp at this
  · rintro ⟨a, b, hb, hba⟩
    apply hb
    rw [mem_XYIdeal_iff xD 0 heq]
    change y0⁻¹ * ι0 b = ι0 a at hba
    have hR : b = a * yC := by
      apply ι0_inj
      calc ι0 b = (y0⁻¹ * ι0 b) * y0 := by field_simp [y0_ne_zero]
        _ = ι0 a * ι0 yC := by rw [hba, y0]
        _ = ι0 (a * yC) := by rw [← map_mul]
    rw [hR, map_mul]
    have hy0 : evalHom xD 0 heq yC = 0 := by
      have := evalHom_smul_basis xD 0 heq 0 1
      simpa using this
    rw [hy0, mul_zero]

lemma X_sub_xD_mem_maxIdeal {xD yD : ℂ} (hnsD : W0.toAffine.Nonsingular xD yD) :
    x0 - cK xD ∈ maxIdeal W0 (.some xD yD hnsD) := by
  have heq := (W0_equation_iff xD yD).mp hnsD.1
  constructor
  · refine ⟨(X - C xD) • (1 : R0), 1, ?_, ?_⟩
    · intro hmem
      have := (mem_XYIdeal_iff xD yD heq 1).mp hmem
      simp at this
    · rw [map_one, mul_one, ← X_sub_C_smul_eq]; rfl
  · rintro ⟨a, b, hb, hba⟩
    apply hb
    rw [mem_XYIdeal_iff xD yD heq]
    have hx0 : x0 - cK xD ≠ 0 := X_sub_C_ne_zero_K0 xD
    change (x0 - cK xD)⁻¹ * ι0 b = ι0 a at hba
    have hR : b = a * ((X - C xD) • (1 : R0)) := by
      apply ι0_inj
      calc ι0 b = ((x0 - cK xD)⁻¹ * ι0 b) * (x0 - cK xD) := by field_simp [hx0]
        _ = ι0 a * ι0 ((X - C xD) • (1 : R0)) := by rw [hba, X_sub_C_smul_eq]
        _ = ι0 (a * ((X - C xD) • (1 : R0))) := by rw [← map_mul]
    rw [hR, map_mul]
    have hxev : evalHom xD yD heq ((X - C xD) • (1 : R0)) = 0 := by
      rw [← add_zero ((X - C xD) • (1 : R0)), ← zero_smul ℂ[X] yC,
        evalHom_smul_basis xD yD heq (X - C xD) 0]
      simp
    rw [hxev, mul_zero]

lemma poly_deg_le_one_span (p : ℂ[X]) (hp : p.natDegree ≤ 1) :
    ι0 (p • (1 : R0)) ∈ Submodule.span ℂ ({1, x0} : Set K0) := by
  have hp_eq : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
  rw [hp_eq, ι0_C_add_C_mul_X]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

lemma poly_div_X_sub_C_eval_zero {p den : ℂ[X]} (hden : den ≠ 0) {xD yD : ℂ}
    (heq : yD ^ 2 = xD ^ 3 + xD) (hns : W0.toAffine.Nonsingular xD yD)
    (hf : ι0 (p • (1 : R0)) / ι0 (((X - C xD) * den) • (1 : R0)) ∈
      localRing W0 (.some xD yD hns)) :
    p.eval xD = 0 := by
  rcases hf with ⟨a₁, b₁, hb₁, hfa⟩
  change ι0 (p • (1 : R0)) / ι0 (((X - C xD) * den) • (1 : R0)) * ι0 b₁ = ι0 a₁ at hfa
  have hm0 : ι0 (((X - C xD) * den) • (1 : R0)) ≠ 0 :=
    ι0_poly_smul_one_ne_zero (mul_ne_zero (X_sub_C_ne_zero xD) hden)
  have hR : p • (1 : R0) * b₁ = a₁ * (((X - C xD) * den) • (1 : R0)) := by
    apply ι0_inj
    calc ι0 (p • (1 : R0) * b₁)
        = ι0 (p • (1 : R0)) * ι0 b₁ := by rw [map_mul]
      _ = (ι0 (p • (1 : R0)) / ι0 (((X - C xD) * den) • (1 : R0)) * ι0 b₁) *
            ι0 (((X - C xD) * den) • (1 : R0)) := by field_simp [hm0]
      _ = ι0 a₁ * ι0 (((X - C xD) * den) • (1 : R0)) := by rw [hfa]
      _ = ι0 (a₁ * (((X - C xD) * den) • (1 : R0))) := by rw [← map_mul]
  have hb₁_ev : evalHom xD yD heq b₁ ≠ 0 := by
    rw [mem_XYIdeal_iff xD yD heq] at hb₁
    exact hb₁
  have h_ev := congrArg (evalHom xD yD heq) hR
  have hrhs : evalHom xD yD heq (((X - C xD) * den) • (1 : R0)) = 0 := by
    rw [← add_zero (((X - C xD) * den) • (1 : R0)), ← zero_smul ℂ[X] yC,
      evalHom_smul_basis xD yD heq]
    simp
  have hlhs : evalHom xD yD heq (p • (1 : R0)) = p.eval xD := by
    rw [← add_zero (p • (1 : R0)), ← zero_smul ℂ[X] yC, evalHom_smul_basis xD yD heq]
    simp
  rw [map_mul, map_mul, hrhs, mul_zero, hlhs] at h_ev
  exact (mul_eq_zero.mp h_ev).resolve_right hb₁_ev

lemma gD_mem_localRing {xD yD : ℂ} (heqD : yD ^ 2 = xD ^ 3 + xD) (hyD : yD ≠ 0)
    (heqD' : (-yD) ^ 2 = xD ^ 3 + xD) (hnsD' : W0.toAffine.Nonsingular xD (-yD)) :
    (y0 + cK yD + cK ((3 * xD ^ 2 + 1) / (2 * yD)) * (x0 - cK xD)) / (x0 - cK xD) ^ 2 ∈
      localRing W0 (.some xD (-yD) hnsD') := by
  let lam : ℂ := (3 * xD ^ 2 + 1) / (2 * yD)
  let d0 : K0 := x0 - cK xD
  have hd0 : d0 ≠ 0 := X_sub_C_ne_zero_K0 xD
  have hy_diff_ne : y0 - cK yD ≠ 0 := by
    intro h
    have hR : yC - C yD • (1 : R0) = 0 := by
      apply ι0_inj
      rw [map_sub, map_zero]
      exact h
    have hev := congrArg (evalHom xD (-yD) heqD') hR
    have hyC_ev : evalHom xD (-yD) heqD' yC = -yD := by
      have := evalHom_smul_basis xD (-yD) heqD' 0 1
      simpa using this
    have hc_ev : evalHom xD (-yD) heqD' (C yD • (1 : R0)) = yD := by
      rw [← add_zero (C yD • (1 : R0)), ← zero_smul ℂ[X] yC,
        evalHom_smul_basis xD (-yD) heqD']
      simp
    rw [map_sub, hyC_ev, hc_ev, map_zero] at hev
    have h2 : 2 * yD = 0 := by linear_combination -hev
    exact hyD ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  let S : K0 := x0 ^ 2 + cK xD * x0 + cK (xD ^ 2 + 1)
  have hgD_eq : (y0 + cK yD + cK lam * d0) / d0 ^ 2 =
      ((x0 + cK (2 * xD)) * (y0 - cK yD) + cK lam * S) / (y0 - cK yD) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hy_diff_ne)]
    have hnum_eq : (y0 + cK yD + cK lam * d0) / d0 ^ 2 * (y0 - cK yD) ^ 2 =
        ((y0 + cK yD + cK lam * d0) * (y0 - cK yD) ^ 2) / d0 ^ 2 := by ring
    rw [hnum_eq, div_eq_iff (pow_ne_zero 2 hd0)]
    have h2y : (2 : K0) * cK yD ≠ 0 := by
      rw [← cK_two, ← cK_mul]
      intro h
      have hR : C (2 * yD) • (1 : R0) = 0 := ι0_inj (by simpa [cK] using h)
      have h0 := (smul_basis_eq_zero_W0 (p := C (2 * yD)) (q := 0) (by simpa using hR)).1
      have h1 := congrArg (eval 0) h0
      simp [hyD] at h1
    have hcyD2 : cK yD ^ 2 = cK xD ^ 3 + cK xD := by
      rw [← cK_pow, heqD, cK_add, cK_pow]
    have hlam2 : cK lam * (2 * cK yD) = 3 * cK xD ^ 2 + 1 := by
      rw [← cK_two, ← cK_mul, ← cK_mul]
      have hl : lam * (2 * yD) = 3 * xD ^ 2 + 1 := by simp only [lam]; field_simp [hyD]
      rw [hl, cK_add, cK_mul, cK_pow, cK_one]
      have hc3 : cK 3 = 3 := by
        rw [show (3 : ℂ) = 2 + 1 by norm_num, cK_add, cK_two, cK_one]
        norm_num
      rw [hc3]
    have hc2x : cK (2 * xD) = 2 * cK xD := by rw [cK_mul, cK_two]
    have hc1 : cK (xD ^ 2 + 1) = cK xD ^ 2 + 1 := by rw [cK_add, cK_pow, cK_one]
    have hy2 : y0 ^ 2 - cK yD ^ 2 = d0 * S := by
      rw [y0_sq, hcyD2]; simp only [d0, S, hc1]; ring
    have hsq : (y0 - cK yD) ^ 2 = S * d0 - 2 * cK yD * (y0 - cK yD) := by
      rw [mul_comm S d0, ← hy2]; ring
    have hS_eq : S - (3 * cK xD ^ 2 + 1) = (x0 + 2 * cK xD) * d0 := by
      simp only [S, d0, hc1]; ring
    apply mul_left_cancel₀ h2y
    calc (2 : K0) * cK yD * ((y0 + cK yD + cK lam * d0) * (y0 - cK yD) ^ 2)
        = (2 * cK yD) * ((y0 + cK yD) * (y0 - cK yD)) * (y0 - cK yD) +
            (cK lam * (2 * cK yD)) * d0 * (y0 - cK yD) ^ 2 := by ring
      _ = (2 * cK yD) * (d0 * S) * (y0 - cK yD) +
            (3 * cK xD ^ 2 + 1) * d0 * (y0 - cK yD) ^ 2 := by
            rw [show (y0 + cK yD) * (y0 - cK yD) = y0 ^ 2 - cK yD ^ 2 by ring, hy2, hlam2]
      _ = (2 * cK yD) * (d0 * S) * (y0 - cK yD) +
            (3 * cK xD ^ 2 + 1) * d0 * (S * d0 - 2 * cK yD * (y0 - cK yD)) := by rw [hsq]
      _ = 2 * cK yD * d0 * (y0 - cK yD) * (S - (3 * cK xD ^ 2 + 1)) +
            (3 * cK xD ^ 2 + 1) * S * d0 ^ 2 := by ring
      _ = 2 * cK yD * d0 * (y0 - cK yD) * ((x0 + 2 * cK xD) * d0) +
            (3 * cK xD ^ 2 + 1) * S * d0 ^ 2 := by rw [hS_eq]
      _ = (2 * cK yD) * (((x0 + cK (2 * xD)) * (y0 - cK yD)) * d0 ^ 2) +
            (cK lam * (2 * cK yD)) * S * d0 ^ 2 := by rw [hc2x, hlam2]; ring
      _ = (2 : K0) * cK yD * (((x0 + cK (2 * xD)) * (y0 - cK yD) + cK lam * S) * d0 ^ 2) := by
            ring
  change (y0 + cK yD + cK lam * d0) / d0 ^ 2 ∈ localRing W0 (.some xD (-yD) hnsD')
  rw [hgD_eq]
  have hnumR : ((x0 + cK (2 * xD)) * (y0 - cK yD) + cK lam * S) =
      ι0 (((X + C (2 * xD)) • (1 : R0)) * (yC - C yD • (1 : R0)) +
        (C lam * (X ^ 2 + C xD * X + C (xD ^ 2 + 1))) • (1 : R0)) := by
    have hX2 : ι0 ((X + C (2 * xD)) • (1 : R0)) = x0 + cK (2 * xD) := by
      rw [add_smul, map_add, ι0_X_smul, ι0_C_smul]
    have hy_sub : ι0 (yC - C yD • (1 : R0)) = y0 - cK yD := by
      rw [map_sub, ι0_C_smul]; rfl
    have hS_R : ι0 ((C lam * (X ^ 2 + C xD * X + C (xD ^ 2 + 1))) • (1 : R0)) = cK lam * S := by
      rw [ι0_poly_mul, ι0_C_smul]
      have hS1 : ι0 ((X ^ 2 + C xD * X + C (xD ^ 2 + 1)) • (1 : R0)) = S := by
        have hx0_sq : ι0 (((X : ℂ[X]) ^ 2) • (1 : R0)) = x0 ^ 2 := by
          rw [sq, ι0_poly_mul, ι0_X_smul, ← sq]
        have hcx : ι0 ((C xD * X) • (1 : R0)) = cK xD * x0 := by
          rw [ι0_poly_mul, ι0_C_smul, ι0_X_smul]
        rw [add_smul, add_smul, map_add, map_add, hx0_sq, hcx, ι0_C_smul]
      rw [hS1]
    rw [map_add, map_mul, hX2, hy_sub, hS_R]
  have hdenR : (y0 - cK yD) ^ 2 = ι0 ((yC - C yD • (1 : R0)) ^ 2) := by
    rw [map_pow, map_sub, ι0_C_smul]; rfl
  rw [hnumR, hdenR]
  refine localRing_affine_mem_of_eval hnsD' _ _ ?_
  have hev_y : evalHom xD (-yD) heqD' (yC - C yD • (1 : R0)) = -2 * yD := by
    have h1 : yC - C yD • (1 : R0) = (-C yD) • (1 : R0) + (1 : ℂ[X]) • yC := by
      simp [sub_eq_neg_add, add_comm]
    rw [h1, evalHom_smul_basis xD (-yD) heqD']
    simp; ring
  rw [map_pow, hev_y]
  exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hyD)

lemma twist_affine_y_ne_zero_finish {xD yD : ℂ} (heqD : yD ^ 2 = xD ^ 3 + xD) (hyD : yD ≠ 0)
    (heqD' : (-yD) ^ 2 = xD ^ 3 + xD) (hnsD' : W0.toAffine.Nonsingular xD (-yD))
    (p' : ℂ[X]) (hp' : p'.natDegree ≤ 2) (c : ℂ)
    (hfD' : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 ∈
      localRing W0 (.some xD (-yD) hnsD')) :
    ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 ∈
      Submodule.span ℂ ({1, (y0 + cK yD + cK ((3 * xD ^ 2 + 1) / (2 * yD)) * (x0 - cK xD)) /
        (x0 - cK xD) ^ 2} : Set K0) := by
  have hd0 : x0 - cK xD ≠ 0 := X_sub_C_ne_zero_K0 xD
  let lam : ℂ := (3 * xD ^ 2 + 1) / (2 * yD)
  let gD : K0 := (y0 + cK yD + cK lam * (x0 - cK xD)) / (x0 - cK xD) ^ 2
  have hgD_mem : gD ∈ localRing W0 (.some xD (-yD) hnsD') :=
    gD_mem_localRing heqD hyD heqD' hnsD'
  have hh_mem : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 - cK c * gD ∈
      localRing W0 (.some xD (-yD) hnsD') :=
    localRing_affine_sub hnsD' hfD' (localRing_affine_smul hnsD' c hgD_mem)
  let p1 : ℂ[X] := p' - C c * (C yD + C lam * (X - C xD))
  have h_num : ι0 (p1 • (1 : R0)) =
      ι0 (p' • (1 : R0) + C c • yC) - cK c * (y0 + cK yD + cK lam * (x0 - cK xD)) := by
    have hsub : ι0 ((C c * (C yD + C lam * (X - C xD))) • (1 : R0)) =
        cK c * (cK yD + cK lam * (x0 - cK xD)) := by
      rw [ι0_poly_mul, add_smul, map_add, ι0_poly_mul, X_sub_C_smul_eq,
        ι0_C_smul, ι0_C_smul, ι0_C_smul]
    have hp1_def : p1 = p' - C c * (C yD + C lam * (X - C xD)) := rfl
    rw [hp1_def, sub_smul, map_sub, hsub, map_add, ι0_C_mul_yC]
    ring
  have hh_eq : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 - cK c * gD =
      ι0 (p1 • (1 : R0)) / (x0 - cK xD) ^ 2 := by
    rw [h_num]
    change ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 -
        cK c * ((y0 + cK yD + cK lam * (x0 - cK xD)) / (x0 - cK xD) ^ 2) =
      (ι0 (p' • (1 : R0) + C c • yC) - cK c * (y0 + cK yD + cK lam * (x0 - cK xD))) /
        (x0 - cK xD) ^ 2
    ring
  rw [hh_eq] at hh_mem
  have hp1_ev : p1.eval xD = 0 := by
    have hh_eq' : ι0 (p1 • (1 : R0)) / ι0 (((X - C xD) * (X - C xD)) • (1 : R0)) ∈
        localRing W0 (.some xD (-yD) hnsD') := by
      have h1 : ι0 (((X - C xD) * (X - C xD)) • (1 : R0)) = (x0 - cK xD) ^ 2 := by
        rw [ι0_X_sub_C_mul, X_sub_C_smul_eq, sq]
      rw [h1]
      exact hh_mem
    exact poly_div_X_sub_C_eval_zero (X_sub_C_ne_zero xD) heqD' hnsD' hh_eq'
  obtain ⟨p2, hp2_eq⟩ := dvd_iff_isRoot.mpr hp1_ev
  have hp1_deg : p1.natDegree ≤ 2 := by
    have h1 : (C c * (C yD + C lam * (X - C xD))).natDegree ≤ 1 := by
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_C, zero_add]
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_C, zero_add, natDegree_X_sub_C]
    exact (natDegree_sub_le _ _).trans (max_le hp' (by omega))
  have hp2_deg : p2.natDegree ≤ 1 := by
    by_cases hp20 : p2 = 0
    · simp [hp20]
    · have := natDegree_mul (X_sub_C_ne_zero xD) hp20
      rw [← hp2_eq, natDegree_X_sub_C] at this
      omega
  have hh_eq2 : ι0 (p1 • (1 : R0)) / (x0 - cK xD) ^ 2 = ι0 (p2 • (1 : R0)) / (x0 - cK xD) := by
    rw [hp2_eq, ι0_X_sub_C_mul, sq]
    field_simp [hd0]
  rw [hh_eq2] at hh_mem
  have hp2_ev : p2.eval xD = 0 := by
    have hh_eq' : ι0 (p2 • (1 : R0)) / ι0 (((X - C xD) * 1) • (1 : R0)) ∈
        localRing W0 (.some xD (-yD) hnsD') := by
      have h1 : ι0 (((X - C xD) * 1) • (1 : R0)) = x0 - cK xD := by
        rw [mul_one, X_sub_C_smul_eq]
      rw [h1]
      exact hh_mem
    exact poly_div_X_sub_C_eval_zero one_ne_zero heqD' hnsD' hh_eq'
  obtain ⟨p3, hp3_eq⟩ := dvd_iff_isRoot.mpr hp2_ev
  have hp3_deg : p3.natDegree = 0 := by
    by_cases hp30 : p3 = 0
    · simp [hp30]
    · have := natDegree_mul (X_sub_C_ne_zero xD) hp30
      rw [← hp3_eq, natDegree_X_sub_C] at this
      omega
  obtain ⟨beta, hbeta⟩ := Polynomial.natDegree_eq_zero.mp hp3_deg
  have hh_const : ι0 (p2 • (1 : R0)) / (x0 - cK xD) = cK beta := by
    rw [hp3_eq, ← hbeta, ι0_X_sub_C_mul, ι0_C_smul, mul_div_cancel_left₀ _ hd0]
  have hf_eq : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 = beta • (1 : K0) + c • gD := by
    have hsub : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 - cK c * gD = cK beta := by
      rw [hh_eq, hh_eq2, hh_const]
    have hadd : ι0 (p' • (1 : R0) + C c • yC) / (x0 - cK xD) ^ 2 = cK beta + cK c * gD := by
      linear_combination hsub
    rw [hadd, cK_eq_smul, cK_mul_eq_smul]
  rw [hf_eq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

lemma twist_zero_span :
    ∃ e₁ e₂ : K0, ∀ f : K0, (∀ Q, f ∈ twist W0 2 .zero Q) →
      f ∈ Submodule.span ℂ ({e₁, e₂} : Set K0) := by
  refine ⟨1, x0, ?_⟩
  intro f hf
  obtain ⟨p, q, rfl⟩ := reduce_den_zero hf
  have htw := hf .zero (x0 / y0) x0_div_y0_mem_maxIdeal
  rcases htw with ⟨a, b, hb, hba, hdeg⟩
  by_cases hnum : p • (1 : R0) + q • yC = 0
  · rw [hnum, map_zero]
    exact Submodule.zero_mem _
  · have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hba
      have hb0 : ι0 b ≠ 0 := fun hz => hb (ι0_inj (by simpa using hz))
      have hxy : (x0 / y0) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero x0_ne_zero y0_ne_zero)
      change ι0 (p • (1 : R0) + q • yC) * (x0 / y0) ^ 2 * ι0 b = 0 at hba
      have h0 := (mul_eq_zero.mp hba).resolve_right hb0
      have hnum0 := (mul_eq_zero.mp h0).resolve_right hxy
      exact hnum (ι0_inj (by simpa using hnum0))
    have hmul : (p • (1 : R0) + q • yC) * xC ^ 2 * b = a * yC ^ 2 := by
      apply ι0_inj
      change ι0 (p • (1 : R0) + q • yC) * (x0 / y0) ^ 2 * ι0 b = ι0 a at hba
      calc ι0 ((p • (1 : R0) + q • yC) * xC ^ 2 * b)
          = ι0 (p • (1 : R0) + q • yC) * x0 ^ 2 * ι0 b := by
            simp only [ι0, map_mul, map_pow, x0]
        _ = ι0 (p • (1 : R0) + q • yC) * (x0 / y0) ^ 2 * ι0 b * y0 ^ 2 := by
            field_simp [y0_ne_zero]
        _ = ι0 a * y0 ^ 2 := by rw [hba]
        _ = ι0 (a * yC ^ 2) := by simp only [ι0, map_mul, map_pow, y0]
    have hd := congrArg (fun z : R0 => (Algebra.norm ℂ[X] z).natDegree) hmul
    rw [natDegree_norm_mul (mul_ne_zero hnum (pow_ne_zero 2 xC_ne_zero)) hb,
      natDegree_norm_mul hnum (pow_ne_zero 2 xC_ne_zero),
      natDegree_norm_mul ha (pow_ne_zero 2 yC_ne_zero),
      natDegree_norm_pow xC_ne_zero 2, natDegree_norm_pow yC_ne_zero 2,
      natDegree_norm_X, natDegree_norm_Y] at hd
    have hle : (Algebra.norm ℂ[X] (p • (1 : R0) + q • yC)).natDegree ≤ 2 := by omega
    obtain ⟨rfl, hpdeg⟩ := deg_le_of_natDegree_norm_le_two hle
    simp only [zero_smul, add_zero]
    exact poly_deg_le_one_span p hpdeg

lemma twist_affine_y_zero_span (xD : ℂ) (hnsD : W0.toAffine.Nonsingular xD 0) :
    ∃ e₁ e₂ : K0, ∀ f : K0, (∀ Q, f ∈ twist W0 2 (.some xD 0 hnsD) Q) →
      f ∈ Submodule.span ℂ ({e₁, e₂} : Set K0) := by
  have heqD := (W0_equation_iff xD 0).mp hnsD.1
  let d0 : K0 := x0 - cK xD
  have hd0 : d0 ≠ 0 := X_sub_C_ne_zero_K0 xD
  refine ⟨1 / d0, x0 / d0, ?_⟩
  intro f hf
  obtain ⟨p, q, m, rfl⟩ := reduce_den_affine xD 0 hnsD hf
  have hred : ∀ (m : ℕ) (p q : ℂ[X]),
      (∀ Q, ι0 (p • (1 : R0) + q • yC) / d0 ^ m ∈ twist W0 2 (.some xD 0 hnsD) Q) →
      ∃ p' q' : ℂ[X], ι0 (p • (1 : R0) + q • yC) / d0 ^ m =
        ι0 (p' • (1 : R0) + q' • yC) / d0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p q htw
      rcases m with _ | _ | k
      · refine ⟨(X - C xD) * p, (X - C xD) * q, ?_⟩
        have h1 : ι0 (((X - C xD) * p) • (1 : R0) + ((X - C xD) * q) • yC) =
            d0 * ι0 (p • (1 : R0) + q • yC) := by
          simp only [d0, ← X_sub_C_smul_eq, Affine.CoordinateRing.smul, map_add, map_mul,
            mul_one]; ring
        rw [pow_zero, div_one, h1, mul_div_cancel_left₀ _ hd0]
      · exact ⟨p, q, by simp⟩
      · let R : ℂ[X] := X ^ 2 + C xD * X + C (xD ^ 2 + 1)
        have hR_eq : (X : ℂ[X]) ^ 3 + X = (X - C xD) * R := by
          have hx3 : xD ^ 3 + xD = 0 := by linear_combination -heqD
          calc (X : ℂ[X]) ^ 3 + X = X ^ 3 + X - C (xD ^ 3 + xD) := by rw [hx3, C_0, sub_zero]
            _ = (X - C xD) * R := by simp [R]; ring
        have hR_ev : R.eval xD ≠ 0 := by
          simp only [R, eval_add, eval_pow, eval_X, eval_mul, eval_C]
          have hx3 : xD * (xD ^ 2 + 1) = 0 := by linear_combination -heqD
          rcases mul_eq_zero.mp hx3 with rfl | hx2
          · norm_num
          · have hx2' : xD ^ 2 = -1 := by linear_combination hx2
            intro h0
            rw [← sq, hx2'] at h0
            norm_num at h0
        have htw_y := htw (.some xD 0 hnsD)
        simp only [twist] at htw_y
        have hy2_mem := htw_y y0 (y0_mem_maxIdeal_zero_Y hnsD)
        have hy2_eq : ι0 (p • (1 : R0) + q • yC) / d0 ^ (k + 2) * y0 ^ 2 =
            ι0 ((p * R) • (1 : R0) + (q * R) • yC) /
              ι0 (((X - C xD) * (X - C xD) ^ k) • (1 : R0)) := by
          have hy02 : y0 ^ 2 = d0 * ι0 (R • (1 : R0)) := by
            rw [y0_sq, x0_cube_add_x0, hR_eq, ι0_X_sub_C_mul]
          rw [hy02]
          have hden_eq : ι0 (((X - C xD) * (X - C xD) ^ k) • (1 : R0)) = d0 ^ (k + 1) := by
            rw [ι0_X_sub_C_mul, ι0_X_sub_C_pow, pow_succ']
          have hnum_eq : ι0 ((p * R) • (1 : R0) + (q * R) • yC) =
              ι0 (p • (1 : R0) + q • yC) * ι0 (R • (1 : R0)) := by
            simp only [Affine.CoordinateRing.smul, map_add, map_mul, mul_one]; ring
          rw [hden_eq, hnum_eq, pow_succ]
          field_simp [hd0]
        rw [hy2_eq] at hy2_mem
        have hxk0 : (X - C xD) ^ k ≠ 0 := pow_ne_zero k (X_sub_C_ne_zero xD)
        have hcr := cancel_root hxk0 heqD hy2_mem (by simpa using hy2_mem)
        have hdv_p : X - C xD ∣ p := by
          obtain ⟨w, hw⟩ := hcr.1
          have hp0 : (p * R).eval xD = 0 := by
            rw [hw, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
          rw [eval_mul] at hp0
          exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hp0).resolve_right hR_ev)
        have hdv_q : X - C xD ∣ q := by
          obtain ⟨w, hw⟩ := hcr.2
          have hq0 : (q * R).eval xD = 0 := by
            rw [hw, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
          rw [eval_mul] at hq0
          exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hq0).resolve_right hR_ev)
        obtain ⟨p', hp'⟩ := hdv_p
        obtain ⟨q', hq'⟩ := hdv_q
        have heq_f : ι0 (p • (1 : R0) + q • yC) / d0 ^ (k + 2) =
            ι0 (p' • (1 : R0) + q' • yC) / d0 ^ (k + 1) := by
          rw [hp', hq']
          have hnum_eq : ι0 (((X - C xD) * p') • (1 : R0) + ((X - C xD) * q') • yC) =
              d0 * ι0 (p' • (1 : R0) + q' • yC) := by
            simp only [d0, ← X_sub_C_smul_eq, Affine.CoordinateRing.smul, map_add,
              map_mul, mul_one]; ring
          rw [hnum_eq, pow_succ']
          field_simp [hd0]
        rw [heq_f]
        exact ih (k + 1) (by omega) p' q' (fun Q => heq_f ▸ htw Q)
  obtain ⟨p', q', heq'⟩ := hred m p q hf
  rw [heq']
  have hne0 : (Affine.Point.zero : W0.toAffine.Point) ≠ .some xD 0 hnsD :=
    fun h => by cases h
  have h0 := hf .zero
  simp only [twist, if_neg hne0] at h0
  rw [heq'] at h0
  rcases h0 with ⟨a, b, hb, hba, hdeg⟩
  change ι0 (p' • (1 : R0) + q' • yC) / d0 * ι0 b = ι0 a at hba
  by_cases hnum : p' • (1 : R0) + q' • yC = 0
  · rw [hnum, map_zero, zero_div]
    exact Submodule.zero_mem _
  · have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hba
      have hb0 : ι0 b ≠ 0 := fun hz => hb (ι0_inj (by simpa using hz))
      have h0 := (mul_eq_zero.mp hba).resolve_right hb0
      have hnum0 := (div_eq_zero_iff.mp h0).resolve_right hd0
      exact hnum (ι0_inj (by simpa using hnum0))
    have hmul : (p' • (1 : R0) + q' • yC) * b = a * ((X - C xD) • (1 : R0)) := by
      apply ι0_inj
      calc ι0 ((p' • (1 : R0) + q' • yC) * b)
          = (ι0 (p' • (1 : R0) + q' • yC) / d0 * ι0 b) * d0 := by
            rw [map_mul]; field_simp [hd0]
        _ = ι0 a * d0 := by rw [hba]
        _ = ι0 (a * ((X - C xD) • (1 : R0))) := by
            rw [map_mul]; dsimp only [d0]; rw [X_sub_C_smul_eq]
    have hd := congrArg (fun z : R0 => (Algebra.norm ℂ[X] z).natDegree) hmul
    rw [natDegree_norm_mul hnum hb,
      natDegree_norm_mul ha (poly_smul_one_ne_zero (X_sub_C_ne_zero xD)),
      natDegree_norm_C] at hd
    have hle : (Algebra.norm ℂ[X] (p' • (1 : R0) + q' • yC)).natDegree ≤ 2 := by
      rw [natDegree_X_sub_C] at hd; omega
    obtain ⟨rfl, hpdeg⟩ := deg_le_of_natDegree_norm_le_two hle
    simp only [zero_smul, add_zero]
    have h1 : ι0 (p' • (1 : R0)) / d0 = (p'.coeff 0) • (1 / d0) + (p'.coeff 1) • (x0 / d0) := by
      have hp_eq : p' = C (p'.coeff 0) + C (p'.coeff 1) * X := by
        ext n
        rcases n with _ | _ | k
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p'.natDegree < k + 2)]
      nth_rw 1 [hp_eq]
      rw [ι0_C_add_C_mul_X, add_div, smul_div_assoc, smul_div_assoc]
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma twist_affine_y_ne_zero_span (xD yD : ℂ) (hyD : yD ≠ 0)
    (hnsD : W0.toAffine.Nonsingular xD yD) :
    ∃ e₁ e₂ : K0, ∀ f : K0, (∀ Q, f ∈ twist W0 2 (.some xD yD hnsD) Q) →
      f ∈ Submodule.span ℂ ({e₁, e₂} : Set K0) := by
  have heqD := (W0_equation_iff xD yD).mp hnsD.1
  let d0 : K0 := x0 - cK xD
  have hd0 : d0 ≠ 0 := X_sub_C_ne_zero_K0 xD
  let lam : ℂ := (3 * xD ^ 2 + 1) / (2 * yD)
  let gD : K0 := (y0 + cK yD + cK lam * d0) / d0 ^ 2
  refine ⟨1, gD, ?_⟩
  intro f hf
  obtain ⟨p, q, m, rfl⟩ := reduce_den_affine xD yD hnsD hf
  have heqD' : (-yD) ^ 2 = xD ^ 3 + xD := by simpa [neg_sq] using heqD
  let hnsD' := W0_nonsingular_of_eq heqD'
  have hDD' : Affine.Point.some xD (-yD) hnsD' ≠ .some xD yD hnsD := by
    intro h
    have hy_eq : -yD = yD := (Affine.Point.some.inj h).2
    have hy2 : 2 * yD = 0 := by linear_combination -hy_eq
    exact hyD ((mul_eq_zero.mp hy2).resolve_left (by norm_num))
  have hred : ∀ (m : ℕ) (p q : ℂ[X]),
      (∀ Q, ι0 (p • (1 : R0) + q • yC) / d0 ^ m ∈ twist W0 2 (.some xD yD hnsD) Q) →
      ∃ p' q' : ℂ[X], ι0 (p • (1 : R0) + q • yC) / d0 ^ m =
        ι0 (p' • (1 : R0) + q' • yC) / d0 ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p q htw
      rcases m with _ | _ | _ | k
      · refine ⟨(X - C xD) ^ 2 * p, (X - C xD) ^ 2 * q, ?_⟩
        have h1 : ι0 (((X - C xD) ^ 2 * p) • (1 : R0) + ((X - C xD) ^ 2 * q) • yC) =
            d0 ^ 2 * ι0 (p • (1 : R0) + q • yC) := by
          simp only [d0, ← X_sub_C_smul_eq, Affine.CoordinateRing.smul, map_add,
            map_mul, map_pow, mul_one]; ring
        rw [pow_zero, div_one, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd0)]
      · refine ⟨(X - C xD) * p, (X - C xD) * q, ?_⟩
        have h1 : ι0 (((X - C xD) * p) • (1 : R0) + ((X - C xD) * q) • yC) =
            d0 * ι0 (p • (1 : R0) + q • yC) := by
          simp only [d0, ← X_sub_C_smul_eq, Affine.CoordinateRing.smul, map_add, map_mul,
            mul_one]; ring
        rw [pow_one, h1, pow_succ', mul_div_mul_left _ _ hd0, pow_one]
      · exact ⟨p, q, rfl⟩
      · have h1 : ι0 (p • (1 : R0) + q • yC) /
            ι0 (((X - C xD) * (X - C xD) ^ k) • (1 : R0)) ∈ localRing W0 (.some xD yD hnsD) := by
          have := htw (.some xD yD hnsD)
          simp only [twist] at this
          have hm := this d0 (X_sub_xD_mem_maxIdeal hnsD)
          have hden_eq : ι0 (((X - C xD) * (X - C xD) ^ k) • (1 : R0)) = d0 ^ (k + 1) := by
            rw [ι0_X_sub_C_mul, ι0_X_sub_C_pow, pow_succ']
          have heq_mul : ι0 (p • (1 : R0) + q • yC) / d0 ^ (k + 3) * d0 ^ 2 =
              ι0 (p • (1 : R0) + q • yC) /
                ι0 (((X - C xD) * (X - C xD) ^ k) • (1 : R0)) := by
            rw [hden_eq, show k + 3 = (k + 1) + 2 from rfl, pow_add]
            field_simp [hd0]
          rwa [heq_mul] at hm
        have h2 : ι0 (p • (1 : R0) + q • yC) /
            ι0 (((X - C xD) * (X - C xD) ^ (k + 2)) • (1 : R0)) ∈
            localRing W0 (.some xD (-yD) hnsD') := by
          have := htw (.some xD (-yD) hnsD')
          simp only [twist, if_neg hDD'] at this
          have hden_eq : ι0 (((X - C xD) * (X - C xD) ^ (k + 2)) • (1 : R0)) = d0 ^ (k + 3) := by
            rw [ι0_X_sub_C_mul, ι0_X_sub_C_pow, ← pow_succ']
          rwa [← hden_eq] at this
        have c1 := cancel_root_eval_eq_zero (pow_ne_zero k (X_sub_C_ne_zero xD)) heqD hnsD h1
        have c2 := cancel_root_eval_eq_zero (pow_ne_zero (k + 2) (X_sub_C_ne_zero xD)) heqD'
          hnsD' h2
        have hp0 : p.eval xD = 0 := by linear_combination (c1.1 + c2.1) / 2
        have hq0 : q.eval xD = 0 := by
          have : 2 * yD * q.eval xD = 0 := by linear_combination c1.1 - c2.1
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hyD)
        obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr hp0
        obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0
        have heq_f : ι0 (p • (1 : R0) + q • yC) / d0 ^ (k + 3) =
            ι0 (p' • (1 : R0) + q' • yC) / d0 ^ (k + 2) := by
          rw [hp', hq']
          have hnum_eq : ι0 (((X - C xD) * p') • (1 : R0) + ((X - C xD) * q') • yC) =
              d0 * ι0 (p' • (1 : R0) + q' • yC) := by
            simp only [d0, ← X_sub_C_smul_eq, Affine.CoordinateRing.smul, map_add,
              map_mul, mul_one]; ring
          rw [hnum_eq, pow_succ']
          field_simp [hd0]
        rw [heq_f]
        exact ih (k + 2) (by omega) p' q' (fun Q => heq_f ▸ htw Q)
  obtain ⟨p', q', heq'⟩ := hred m p q hf
  rw [heq']
  have hne0 : (Affine.Point.zero : W0.toAffine.Point) ≠ .some xD yD hnsD :=
    fun h => by cases h
  have h0 := hf .zero
  simp only [twist, if_neg hne0] at h0
  rw [heq'] at h0
  have hdeg4 : q'.natDegree = 0 ∧ p'.natDegree ≤ 2 := by
    by_cases hnum : p' • (1 : R0) + q' • yC = 0
    · have hpq := smul_basis_eq_zero_W0 hnum
      simp [hpq.1, hpq.2]
    · rcases h0 with ⟨a, b, hb, hba, hdeg⟩
      change ι0 (p' • (1 : R0) + q' • yC) / d0 ^ 2 * ι0 b = ι0 a at hba
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, map_zero] at hba
        have hb0 : ι0 b ≠ 0 := fun hz => hb (ι0_inj (by simpa using hz))
        have h0 := (mul_eq_zero.mp hba).resolve_right hb0
        have hnum0 := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hd0)
        exact hnum (ι0_inj (by simpa using hnum0))
      have hmul : (p' • (1 : R0) + q' • yC) * b = a * (((X - C xD) ^ 2) • (1 : R0)) := by
        apply ι0_inj
        calc ι0 ((p' • (1 : R0) + q' • yC) * b)
            = (ι0 (p' • (1 : R0) + q' • yC) / d0 ^ 2 * ι0 b) * d0 ^ 2 := by
              rw [map_mul]; field_simp [hd0]
          _ = ι0 a * d0 ^ 2 := by rw [hba]
          _ = ι0 (a * (((X - C xD) ^ 2) • (1 : R0))) := by
              have hsq : ι0 (((X - C xD) ^ 2) • (1 : R0)) = d0 ^ 2 := by
                rw [ι0_X_sub_C_pow]
              rw [map_mul, hsq]
      have hd := congrArg (fun z : R0 => (Algebra.norm ℂ[X] z).natDegree) hmul
      rw [natDegree_norm_mul hnum hb,
        natDegree_norm_mul ha (poly_smul_one_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero xD))),
        natDegree_norm_C, natDegree_pow, natDegree_X_sub_C] at hd
      have hle : (Algebra.norm ℂ[X] (p' • (1 : R0) + q' • yC)).natDegree ≤ 4 := by omega
      exact deg_le_of_natDegree_norm_le_four hle
  obtain ⟨c, hc_eq⟩ := Polynomial.natDegree_eq_zero.mp hdeg4.1
  have hfD' : ι0 (p' • (1 : R0) + C c • yC) / d0 ^ 2 ∈
      localRing W0 (.some xD (-yD) hnsD') := by
    have := hf (.some xD (-yD) hnsD')
    simp only [twist, if_neg hDD'] at this
    rw [heq', ← hc_eq] at this
    exact this
  have hfin := twist_affine_y_ne_zero_finish heqD hyD heqD' hnsD' p' hdeg4.2 c hfD'
  simpa only [← hc_eq, gD, lam, d0] using hfin

lemma twist_two_global_subset_span (D : W0.toAffine.Point) :
    ∃ e₁ e₂ : K0, ∀ f : K0, (∀ Q, f ∈ twist W0 2 D Q) →
      f ∈ Submodule.span ℂ ({e₁, e₂} : Set K0) := by
  rcases D with _ | ⟨xD, yD, hnsD⟩
  · exact twist_zero_span
  · by_cases hyD : yD = 0
    · subst hyD
      exact twist_affine_y_zero_span xD hnsD
    · exact twist_affine_y_ne_zero_span xD yD hyD hnsD

end OMA.P_mo_355753

open OMA.P_mo_355753 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355753.main) := by
  intro hmain
  obtain ⟨A, B, C, -, ψ, hψ_surj, hψ_ker, hψ_stalk⟩ :=
    hmain ℂ W0 M0 M0_linearIndependent M0_lagrangian M0_plucker
  let φ : (Fin 3 → K0) →ₗ[K0] (Fin 3 → K0) := ψ.comp s0
  have hφ_comp : ∀ v, φ (ψ0 v) = ψ v := by
    intro v
    have hker : s0 (ψ0 v) - v ∈ LinearMap.ker ψ := by
      rw [hψ_ker, ← ker_ψ0, LinearMap.mem_ker, map_sub, ψ0_s0, sub_self]
    rw [LinearMap.mem_ker, map_sub] at hker
    exact sub_eq_zero.mp hker
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hs : s0 u ∈ LinearMap.ker ψ := hu
    rw [hψ_ker, ← ker_ψ0, LinearMap.mem_ker, ψ0_s0] at hs
    exact hs
  obtain ⟨a₁, a₂, ha⟩ := twist_two_global_subset_span A
  obtain ⟨b₁, b₂, hb⟩ := twist_two_global_subset_span B
  obtain ⟨c₁, c₂, hc⟩ := twist_two_global_subset_span C
  let gen : Fin 6 → (Fin 3 → K0) :=
    ![ ![a₁, 0, 0], ![a₂, 0, 0], ![0, b₁, 0], ![0, b₂, 0], ![0, 0, c₁], ![0, 0, c₂] ]
  let U : Submodule ℂ (Fin 3 → K0) := Submodule.span ℂ (Set.range gen)
  have hU_mem : ∀ i : Fin 7, φ (vVec i) ∈ U := by
    intro i
    have hst : ∀ Q, φ (vVec i) ∈ stalkSum W0 A B C Q := by
      intro Q
      rw [← hψ_stalk Q]
      obtain ⟨w, hw_st, hw_eq⟩ := vVec_mem_image_stalkSix i Q
      refine ⟨w, hw_st, ?_⟩
      rw [← hw_eq, hφ_comp]
    have h0 := ha (φ (vVec i) 0) (fun Q => by simpa using hst Q 0)
    have h1 := hb (φ (vVec i) 1) (fun Q => by simpa using hst Q 1)
    have h2 := hc (φ (vVec i) 2) (fun Q => by simpa using hst Q 2)
    rw [Submodule.mem_span_pair] at h0 h1 h2
    rcases h0 with ⟨α₁, α₂, hα⟩
    rcases h1 with ⟨β₁, β₂, hβ⟩
    rcases h2 with ⟨γ₁, γ₂, hγ⟩
    have hvec : φ (vVec i) = α₁ • gen 0 + α₂ • gen 1 + β₁ • gen 2 + β₂ • gen 3 +
        γ₁ • gen 4 + γ₂ • gen 5 := by
      ext j
      fin_cases j
      · simp [gen, ← hα]
      · simp [gen, ← hβ]
      · simp [gen, ← hγ]
    rw [hvec]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let φC : (Fin 3 → K0) →ₗ[ℂ] (Fin 3 → K0) := φ.restrictScalars ℂ
  have : Module.Finite ℂ U := Module.Finite.span_of_finite ℂ (Set.finite_range gen)
  have hli : LinearIndependent ℂ (fun i : Fin 7 => (⟨φ (vVec i), hU_mem i⟩ : U)) := by
    have hli1 : LinearIndependent ℂ (fun i : Fin 7 => φC (vVec i)) :=
      vVec_linearIndependent.map' φC (LinearMap.ker_eq_bot.mpr hφ_inj)
    exact (LinearIndependent.of_comp U.subtype hli1)
  have h7 := hli.fintype_card_le_finrank
  have h6 : Module.finrank ℂ U ≤ 6 :=
    (finrank_range_le_card gen).trans (by simp)
  simp only [Fintype.card_fin] at h7
  omega
