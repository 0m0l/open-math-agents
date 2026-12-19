import OMAStatements.S_mo_377397

namespace MO377397Proof

open scoped BigOperators
open OMA.S_mo_377397 Polynomial

/-! ### Section 1: Additive characters on `ZMod c` -/

private lemma norm_exponential (c : ℕ) (x : ZMod c) : ‖exponential c x‖ = 1 := by
  simpa [exponential] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (x.val : ℝ) / (c : ℝ))

private lemma exp_two_pi_I_int (m : ℤ) :
    Complex.exp (((2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I) = 1 := by
  have h : (((2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_zmod_eq_int (c : ℕ) [NeZero c] (n : ℤ) :
    exponential c (n : ZMod c) =
      Complex.exp (((2 * Real.pi * (n : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by
  unfold exponential
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hmod : (((n : ZMod c).val : ℤ) : ZMod c) = (n : ZMod c) := by simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  rcases hmod with ⟨q, hq⟩
  have hn : (n : ℝ) = ((n : ZMod c).val : ℝ) + (c : ℝ) * (q : ℝ) := by
    have hq' : n = ((n : ZMod c).val : ℤ) + (c : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hsplit :
      (((2 * Real.pi * (n : ℝ) / (c : ℝ)) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((n : ZMod c).val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) +
        (((2 * Real.pi * (q : ℝ)) : ℂ) * Complex.I) := by
    have hr : 2 * Real.pi * (n : ℝ) / (c : ℝ) =
        2 * Real.pi * ((n : ZMod c).val : ℝ) / (c : ℝ) + 2 * Real.pi * (q : ℝ) := by
      rw [hn]; field_simp
    rw [← add_mul]
    exact congrArg (· * Complex.I) (by exact_mod_cast hr)
  rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma exponential_zero (c : ℕ) [NeZero c] : exponential c 0 = 1 := by
  simpa using exp_zmod_eq_int c 0

private lemma exponential_add (c : ℕ) [NeZero c] (x y : ZMod c) :
    exponential c (x + y) = exponential c x * exponential c y := by
  have hx : ((x.val : ℤ) : ZMod c) = x := by simp
  have hy : ((y.val : ℤ) : ZMod c) = y := by simp
  rw [← hx, ← hy, ← Int.cast_add, exp_zmod_eq_int, exp_zmod_eq_int, exp_zmod_eq_int,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exponential_int_mul (c : ℕ) [NeZero c] (k : ℤ) (x : ZMod c) :
    exponential c ((k : ZMod c) * x) =
      Complex.exp (((2 * Real.pi * (k : ℝ) * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by
  have hx : ((x.val : ℤ) : ZMod c) = x := by simp
  conv_lhs => rw [← hx, ← Int.cast_mul, exp_zmod_eq_int]
  congr 1; push_cast; ring

private lemma exponential_nat_pow (c : ℕ) [NeZero c] (x : ZMod c) (m : ℕ) :
    exponential c x ^ m = exponential c ((m : ZMod c) * x) := by
  induction m with
  | zero => simp [exponential_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← exponential_add]
    congr 1; push_cast; ring

private lemma exponential_eq_one_of_zero {c : ℕ} [NeZero c] {x : ZMod c} (hx : x ≠ 0) :
    exponential c x ≠ 1 := by
  intro h
  unfold exponential at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨m, hm⟩
  have hc : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm' : 2 * Real.pi * (x.val : ℝ) / (c : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have h1 : ((2 * Real.pi * (x.val : ℝ) / (c : ℝ) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc ((2 * Real.pi * (x.val : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I
          = (((2 * Real.pi * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I) := by push_cast; rfl
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    exact Complex.ofReal_injective h1
  have hxc : (x.val : ℝ) = (m : ℝ) * (c : ℝ) := by
    have h2 : 2 * Real.pi * (x.val : ℝ) = (m : ℝ) * (2 * Real.pi) * (c : ℝ) :=
      (div_eq_iff hc.ne').mp hm'
    nlinarith
  have hlt : x.val < c := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hm0 : (0 : ℤ) < m := by
    by_contra hle
    push Not at hle
    have : (m : ℝ) * (c : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) hc.le
    have : (0 : ℝ) < (x.val : ℝ) := Nat.cast_pos.mpr hpos
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have : (c : ℝ) ≤ (x.val : ℝ) := by nlinarith
  have : (x.val : ℝ) < (c : ℝ) := Nat.cast_lt.mpr hlt
  linarith

private lemma sum_exponential (c : ℕ) [NeZero c] (a : ZMod c) :
    ∑ y : ZMod c, exponential c (a * y) = if a = 0 then (c : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, exponential_zero, ZMod.card]
  · have hmul : (exponential c a - 1) * ∑ y : ZMod c, exponential c (a * y) = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have : ∑ y : ZMod c, exponential c a * exponential c (a * y) =
          ∑ y : ZMod c, exponential c (a * (y + 1)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← exponential_add]; congr 1; ring
      rw [this]
      have hbij : ∑ y : ZMod c, exponential c (a * (y + 1)) =
          ∑ y : ZMod c, exponential c (a * y) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) (fun y => exponential c (a * y))
      rw [hbij, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (exponential_eq_one_of_zero ha))

/-! ### Section 2: Bombieri-Stepanov elementary proof of Weil's bound for prime moduli -/

section WeilPrime

section BombieriCurve

variable (p : ℕ) [hp : Fact p.Prime] {Fq : Type*} [Field Fq]

private abbrev LPoly (Fq : Type*) [CommSemiring Fq] := LaurentPolynomial Fq

private noncomputable def curveRel (β c : Fq) : (LPoly Fq)[X] :=
  X ^ p - X - C (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
    LaurentPolynomial.C c * LaurentPolynomial.T (-1))

private lemma curveRel_monic_and_deg (β c : Fq) :
    (curveRel p β c).Monic ∧ (curveRel p β c).natDegree = p := by
  have : Nontrivial (LPoly Fq) := inferInstance
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlt1 : (X : (LPoly Fq)[X]).degree < (X ^ p : (LPoly Fq)[X]).degree := by
    rw [degree_X, degree_X_pow]; exact_mod_cast (show 1 < p by omega)
  have hm1 : (X ^ p - X : (LPoly Fq)[X]).Monic := Polynomial.Monic.sub_of_left (monic_X_pow p) hlt1
  have hd1 : (X ^ p - X : (LPoly Fq)[X]).degree = (p : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hlt1, degree_X_pow]
  have hlt2 : (C (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
      LaurentPolynomial.C c * LaurentPolynomial.T (-1)) : (LPoly Fq)[X]).degree <
      (X ^ p - X : (LPoly Fq)[X]).degree := by
    rw [hd1]; exact degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
  unfold curveRel
  refine ⟨Polynomial.Monic.sub_of_left hm1 hlt2,
    Polynomial.natDegree_eq_of_degree_eq_some (by rw [degree_sub_eq_left_of_degree_lt hlt2, hd1])⟩

private lemma curveRel_monic (β c : Fq) : (curveRel p β c).Monic :=
  (curveRel_monic_and_deg p β c).1

private abbrev CurveAlg (β c : Fq) := AdjoinRoot (curveRel p β c)

private noncomputable def curveBasis (β c : Fq) :
    Module.Basis (Fin p) (LPoly Fq) (CurveAlg p β c) :=
  (AdjoinRoot.powerBasis' (curveRel_monic p β c)).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim (curveRel_monic p β c)).trans
      (curveRel_monic_and_deg p β c).2))

private noncomputable def yGen (β c : Fq) : CurveAlg p β c :=
  AdjoinRoot.root (curveRel p β c)

private lemma curveBasis_apply (β c : Fq) (e : Fin p) :
    curveBasis p β c e = yGen p β c ^ e.val := by
  simp [curveBasis, AdjoinRoot.powerBasis'_gen, yGen]

omit hp in
private lemma yGen_pow_p (β c : Fq) :
    yGen p β c ^ p = yGen p β c +
      algebraMap (LPoly Fq) (CurveAlg p β c)
        (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
          LaurentPolynomial.C c * LaurentPolynomial.T (-1)) := by
  have h0 := AdjoinRoot.eval₂_root (curveRel p β c)
  unfold curveRel at h0
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h0
  change yGen p β c ^ p - yGen p β c -
    algebraMap (LPoly Fq) (CurveAlg p β c) _ = 0 at h0
  linear_combination h0

private noncomputable def coeffLP {β c : Fq} (z : CurveAlg p β c) (e : Fin p) : LPoly Fq :=
  (curveBasis p β c).repr z e

private lemma lp_coeff_T (m i : ℤ) : (LaurentPolynomial.T m : LPoly Fq).coeff i =
    if i = m then 1 else 0 := by
  change (Finsupp.single m (1 : Fq)) i = _
  simp [Finsupp.single_apply, eq_comm]

private lemma lp_coeff_C_mul (r : Fq) (f : LPoly Fq) (i : ℤ) :
    (LaurentPolynomial.C r * f).coeff i = r * f.coeff i := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  rfl

private lemma lp_coeff_T_mul (m : ℤ) (f : LPoly Fq) (i : ℤ) :
    (LaurentPolynomial.T m * f).coeff i = f.coeff (i - m) := by
  induction f using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add] at ih₁ ih₂ ⊢
      change (LaurentPolynomial.T m * (p₁.toLaurent * LaurentPolynomial.T (-n))).coeff i +
        (LaurentPolynomial.T m * (p₂.toLaurent * LaurentPolynomial.T (-n))).coeff i =
        (p₁.toLaurent * LaurentPolynomial.T (-n)).coeff (i - m) +
        (p₂.toLaurent * LaurentPolynomial.T (-n)).coeff (i - m)
      rw [ih₁, ih₂]
    | monomial k a =>
      rw [Polynomial.toLaurent_C_mul_T, mul_assoc (LaurentPolynomial.C a),
        ← LaurentPolynomial.T_add, ← mul_assoc, LaurentPolynomial.T_mul m (LaurentPolynomial.C a),
        mul_assoc, ← LaurentPolynomial.T_add, lp_coeff_C_mul, lp_coeff_C_mul,
        lp_coeff_T, lp_coeff_T]
      have hiff : (i = m + ((k : ℤ) + -(n : ℤ))) ↔ (i - m = (k : ℤ) + -(n : ℤ)) := by omega
      by_cases h : i - m = (k : ℤ) + -(n : ℤ)
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma lp_coeff_sum {ι : Type*} (s : Finset ι) (g : ι → LPoly Fq) (i : ℤ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

private lemma coeffLP_smul_basis (β c : Fq) (f : LPoly Fq) (e e' : Fin p) :
    coeffLP p (algebraMap (LPoly Fq) (CurveAlg p β c) f * yGen p β c ^ e.val) e' =
      if e' = e then f else 0 := by
  have : algebraMap (LPoly Fq) (CurveAlg p β c) f * yGen p β c ^ e.val =
      f • curveBasis p β c e := by
    rw [Algebra.smul_def, curveBasis_apply]
  rw [this]
  simp [coeffLP, Finsupp.single_apply, eq_comm]

private def MemAplus {β c : Fq} (z : CurveAlg p β c) : Prop :=
  ∀ (e : Fin p) (i : ℤ), (coeffLP p z e).coeff i ≠ 0 →
    (0 ≤ i ∧ (e.val ≠ 0 → 1 ≤ i))

private def MemV {β c : Fq} (M : ℕ) (z : CurveAlg p β c) : Prop :=
  MemAplus p z ∧ ∀ (e : Fin p) (i : ℤ), (coeffLP p z e).coeff i ≠ 0 →
    (p : ℤ) * i + (e.val : ℤ) ≤ (M : ℤ)

private noncomputable def phi (β c : Fq) (a : ℕ) (e : Fin p) : CurveAlg p β c :=
  algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (a : ℤ)) * yGen p β c ^ e.val

private lemma coeffLP_phi (β c : Fq) (a : ℕ) (e e' : Fin p) (i : ℤ) :
    (coeffLP p (phi p β c a e) e').coeff i = if e' = e ∧ i = (a : ℤ) then 1 else 0 := by
  unfold phi
  rw [coeffLP_smul_basis]
  by_cases he : e' = e
  · subst he; rw [if_pos rfl, lp_coeff_T]; simp
  · rw [if_neg he]; change (0 : Fq) = _; symm; exact if_neg (fun h => he h.1)

private lemma phi_memV (β c : Fq) {M a : ℕ} {e : Fin p}
    (ha : e.val ≠ 0 → 1 ≤ a) (hd : p * a + e.val ≤ M) :
    MemV p M (phi p β c a e) := by
  refine ⟨fun e' i h => ?_, fun e' i h => ?_⟩
  · rw [coeffLP_phi] at h
    split_ifs at h with hif
    · rcases hif with ⟨rfl, rfl⟩
      exact ⟨Int.natCast_nonneg a, fun he => by exact_mod_cast ha he⟩
    · exact absurd rfl h
  · rw [coeffLP_phi] at h
    split_ifs at h with hif
    · rcases hif with ⟨rfl, rfl⟩
      exact_mod_cast hd
    · exact absurd rfl h

private noncomputable def subV (β c : Fq) (M : ℕ) : Submodule Fq (CurveAlg p β c) where
  carrier := {z | MemV p M z}
  zero_mem' := ⟨fun e i h => by simp [coeffLP] at h, fun e i h => by simp [coeffLP] at h⟩
  add_mem' := fun {z₁ z₂} h₁ h₂ => by
    refine ⟨fun e i h => ?_, fun e i h => ?_⟩
    · have : (coeffLP p z₁ e).coeff i ≠ 0 ∨ (coeffLP p z₂ e).coeff i ≠ 0 := by
        by_contra hall; push Not at hall
        apply h; simp only [coeffLP, map_add, Finsupp.coe_add, Pi.add_apply]; change (coeffLP p z₁ e).coeff i + (coeffLP p z₂ e).coeff i = 0; simp [hall.1, hall.2]
      exact this.elim (h₁.1 e i) (h₂.1 e i)
    · have : (coeffLP p z₁ e).coeff i ≠ 0 ∨ (coeffLP p z₂ e).coeff i ≠ 0 := by
        by_contra hall; push Not at hall
        apply h; simp only [coeffLP, map_add, Finsupp.coe_add, Pi.add_apply]; change (coeffLP p z₁ e).coeff i + (coeffLP p z₂ e).coeff i = 0; simp [hall.1, hall.2]
      exact this.elim (h₁.2 e i) (h₂.2 e i)
  smul_mem' := fun r z hz => by
    have hrepr : ∀ e i, (coeffLP p (r • z) e).coeff i = r * (coeffLP p z e).coeff i := fun e i => by
      have hsm : r • z = (LaurentPolynomial.C r) • z := by
        rw [Algebra.smul_def, Algebra.smul_def]; rfl
      rw [hsm]
      simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    refine ⟨fun e i h => hz.1 e i fun h0 => h (by rw [hrepr, h0, mul_zero]),
            fun e i h => hz.2 e i fun h0 => h (by rw [hrepr, h0, mul_zero])⟩

private lemma z_decomp {β c : Fq} (z : CurveAlg p β c) :
    z = ∑ e : Fin p, ∑ i ∈ (coeffLP p z e).coeff.support,
      ((coeffLP p z e).coeff i) •
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T i) *
          yGen p β c ^ e.val) := by
  conv_lhs => rw [← (curveBasis p β c).sum_repr z]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (coeffLP p z e) • curveBasis p β c e = _
  rw [Algebra.smul_def, curveBasis_apply]
  have hlp : coeffLP p z e =
      ∑ i ∈ (coeffLP p z e).coeff.support,
        LaurentPolynomial.C ((coeffLP p z e).coeff i) * LaurentPolynomial.T i := by
    apply LaurentPolynomial.ext; intro j
    rw [lp_coeff_sum]
    simp only [lp_coeff_C_mul, lp_coeff_T, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ (coeffLP p z e).coeff.support
    · rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd hj h),
        if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : j = b => hj (h.symm ▸ hb)))]
      exact Finsupp.notMem_support_iff.mp hj
  conv_lhs => rw [hlp]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc, LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    Algebra.smul_def]

private lemma z_decomp_aplus {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) :
    z = ∑ e : Fin p, ∑ i ∈ (coeffLP p z e).coeff.support,
      ((coeffLP p z e).coeff i) • phi p β c i.toNat e := by
  conv_lhs => rw [z_decomp p z]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i hi => ?_
  have h0 : 0 ≤ i := (hz e i (Finsupp.mem_support_iff.mp hi)).1
  unfold phi
  rw [Int.toNat_of_nonneg h0]

private lemma phi_mul_memV_and_lead (β c : Fq) {a₁ a₂ : ℕ} {e₁ e₂ : Fin p}
    (ha₁ : e₁.val ≠ 0 → 1 ≤ a₁) (ha₂ : e₂.val ≠ 0 → 1 ≤ a₂) :
    let d := (p * a₁ + e₁.val) + (p * a₂ + e₂.val)
    ∃ rest : CurveAlg p β c,
      phi p β c a₁ e₁ * phi p β c a₂ e₂ =
        phi p β c (d / p) ⟨d % p, Nat.mod_lt d hp.out.pos⟩ + rest ∧
      (d = 0 → rest = 0) ∧
      (0 < d → MemV p (d - 1) rest) := by
  intro d
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hprod : phi p β c a₁ e₁ * phi p β c a₂ e₂ =
      algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
        yGen p β c ^ (e₁.val + e₂.val) := by
    unfold phi
    rw [Nat.cast_add, LaurentPolynomial.T_add, map_mul, pow_add]
    ring
  by_cases hlt : e₁.val + e₂.val < p
  · refine ⟨0, ?_, fun _ => rfl, fun _ => (subV p β c (d - 1)).zero_mem⟩
    have hd_eq : d = p * (a₁ + a₂) + (e₁.val + e₂.val) := by dsimp [d]; ring
    have hdiv : d / p = a₁ + a₂ := by
      rw [hd_eq, Nat.mul_add_div hp_pos, Nat.div_eq_zero_iff.mpr (Or.inr hlt), add_zero]
    have hmod : d % p = e₁.val + e₂.val := by
      rw [hd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [add_zero, hprod]; unfold phi; rw [hdiv]; simp only [hmod]
  · push Not at hlt
    have he₁ : e₁.val ≠ 0 := by have := e₂.isLt; omega
    have he₂ : e₂.val ≠ 0 := by have := e₁.isLt; omega
    have h1 : 1 ≤ a₁ := ha₁ he₁
    have h2 : 1 ≤ a₂ := ha₂ he₂
    have ha12 : 2 ≤ a₁ + a₂ := by omega
    set s := e₁.val + e₂.val - p
    have hs_lt : s < p - 1 := by have := e₁.isLt; have := e₂.isLt; omega
    have hs_lt_p : s < p := by omega
    have hs1_lt_p : s + 1 < p := by omega
    have hes : e₁.val + e₂.val = p + s := by omega
    have hd_eq : d = p * (a₁ + a₂ + 1) + s := by
      have : e₁.val + e₂.val = p + s := hes
      dsimp [d]; linarith
    have hdiv : d / p = a₁ + a₂ + 1 := by
      rw [hd_eq, Nat.mul_add_div hp_pos, Nat.div_eq_zero_iff.mpr (Or.inr hs_lt_p), add_zero]
    have hmod : d % p = s := by
      rw [hd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt_p]
    let fs : Fin p := ⟨s, hs_lt_p⟩
    let fs1 : Fin p := ⟨s + 1, hs1_lt_p⟩
    let rest : CurveAlg p β c :=
      phi p β c (a₁ + a₂) fs1 +
      β • phi p β c (a₁ + a₂) fs +
      c • phi p β c (a₁ + a₂ - 1) fs
    have hd_pos : 0 < d := by nlinarith
    refine ⟨rest, ?_, fun h0 => absurd h0 hd_pos.ne', fun _ => ?_⟩
    · rw [hprod, hes, pow_add, yGen_pow_p]
      have hexp :
          algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
            ((yGen p β c + algebraMap (LPoly Fq) (CurveAlg p β c)
              (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
                LaurentPolynomial.C c * LaurentPolynomial.T (-1))) * yGen p β c ^ s) =
          phi p β c (a₁ + a₂ + 1) fs + rest := by
        have hT1 : (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ) : LPoly Fq) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T ((a₁ + a₂ + 1 : ℕ) : ℤ) := by
          rw [← LaurentPolynomial.T_add]; push_cast; ring
        have hTm1 : (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ) : LPoly Fq) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ) := by
          rw [← LaurentPolynomial.T_add]
          congr 1; omega
        have hsmul : ∀ (r : Fq) (x : CurveAlg p β c),
            r • x = algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C r) * x :=
          fun r x => by rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
        simp only [rest, phi, fs, fs1, hsmul, map_add, map_mul]
        have hcalc1 :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T 1) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ + 1 : ℕ) : ℤ)) := by
          rw [← map_mul, hT1]
        have hcalc :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
                algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (-1))) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
              algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ)) := by
          rw [← mul_assoc, mul_comm (algebraMap _ _ (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ))),
            mul_assoc, ← map_mul, hTm1]
        have hcalc' :
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ - 1 : ℕ) : ℤ)) *
                yGen p β c ^ s) =
            algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T ((a₁ + a₂ : ℕ) : ℤ)) *
              (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C c) *
                algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (-1))) *
                yGen p β c ^ s := by
          rw [← mul_assoc, ← hcalc]
        rw [← hcalc1, hcalc']; ring
      rw [hexp]
      have hfeq : (⟨d % p, Nat.mod_lt d hp_pos⟩ : Fin p) = fs := Fin.ext hmod
      rw [hdiv, hfeq]
    · change rest ∈ subV p β c (d - 1)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ β ?_))
        (Submodule.smul_mem _ c ?_)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂) + (s + 1) ≤ d - 1
          have : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂) + s ≤ d - 1
          have : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)
      · exact phi_memV p β c (fun _ => by omega) (by
          change p * (a₁ + a₂ - 1) + s ≤ d - 1
          have h1 : p * (a₁ + a₂ - 1) + p = p * (a₁ + a₂) := by
            have hs1 : (a₁ + a₂ - 1) + 1 = a₁ + a₂ := by omega
            calc p * (a₁ + a₂ - 1) + p = p * ((a₁ + a₂ - 1) + 1) := (Nat.mul_succ _ _).symm
              _ = p * (a₁ + a₂) := by rw [hs1]
          have h2 : p * (a₁ + a₂ + 1) = p * (a₁ + a₂) + p := by ring
          omega)

private lemma memV_mono {β c : Fq} {M N : ℕ} (h : M ≤ N) {z : CurveAlg p β c}
    (hz : MemV p M z) : MemV p N z :=
  ⟨hz.1, fun e i hi => (hz.2 e i hi).trans (by exact_mod_cast h)⟩

private lemma mul_memV {β c : Fq} {M N : ℕ} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemV p M z₁) (h₂ : MemV p N z₂) : MemV p (M + N) (z₁ * z₂) := by
  rw [z_decomp_aplus p h₁.1, z_decomp_aplus p h₂.1, Finset.sum_mul]
  change _ ∈ subV p β c (M + N)
  refine Submodule.sum_mem _ fun e₁ _ => ?_
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i₁ hi₁ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun e₂ _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun i₂ hi₂ => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hnz₁ := Finsupp.mem_support_iff.mp hi₁
  have hnz₂ := Finsupp.mem_support_iff.mp hi₂
  have ha₁ : e₁.val ≠ 0 → 1 ≤ i₁.toNat := fun he => by
    have := (h₁.1 e₁ i₁ hnz₁).2 he; omega
  have ha₂ : e₂.val ≠ 0 → 1 ≤ i₂.toNat := fun he => by
    have := (h₂.1 e₂ i₂ hnz₂).2 he; omega
  have hd₁ : p * i₁.toNat + e₁.val ≤ M := by
    have hd := h₁.2 e₁ i₁ hnz₁
    rw [← Int.toNat_of_nonneg (h₁.1 e₁ i₁ hnz₁).1] at hd
    exact_mod_cast hd
  have hd₂ : p * i₂.toNat + e₂.val ≤ N := by
    have hd := h₂.2 e₂ i₂ hnz₂
    rw [← Int.toNat_of_nonneg (h₂.1 e₂ i₂ hnz₂).1] at hd
    exact_mod_cast hd
  rcases phi_mul_memV_and_lead p β c ha₁ ha₂ with ⟨rest, heq, h0, hpos⟩
  set d := (p * i₁.toNat + e₁.val) + (p * i₂.toNat + e₂.val)
  have hdMN : d ≤ M + N := by omega
  have hlead : MemV p (M + N) (phi p β c (d / p) ⟨d % p, Nat.mod_lt d hp.out.pos⟩) := by
    refine phi_memV p β c (fun hmod => ?_) ?_
    · by_contra hlt
      have hdiv0 : d / p = 0 := Nat.eq_zero_of_not_pos (fun h => hlt h)
      have hd_small : d < p := by
        have := Nat.div_add_mod d p; rw [hdiv0, mul_zero, zero_add] at this; rw [← this]
        exact Nat.mod_lt d hp.out.pos
      have hp_pos : 0 < p := hp.out.pos
      have hi10 : i₁.toNat = 0 := by
        by_contra h
        have h1 : p ≤ p * i₁.toNat := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h)
        have h2 : p * i₁.toNat ≤ d := by change p * i₁.toNat ≤ (p * i₁.toNat + e₁.val) + _; omega
        omega
      have hi20 : i₂.toNat = 0 := by
        by_contra h
        have h1 : p ≤ p * i₂.toNat := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h)
        have h2 : p * i₂.toNat ≤ d := by change p * i₂.toNat ≤ _ + (p * i₂.toNat + e₂.val); omega
        omega
      have he10 : e₁.val = 0 := by by_contra h; have := ha₁ h; omega
      have he20 : e₂.val = 0 := by by_contra h; have := ha₂ h; omega
      have hd0 : d = 0 := by dsimp [d]; rw [hi10, hi20, he10, he20]; simp
      simp [hd0] at hmod
    · exact (Nat.div_add_mod d p).trans_le hdMN
  have hrest : MemV p (M + N) rest := by
    by_cases hd0 : d = 0
    · rw [h0 hd0]; exact (subV p β c (M + N)).zero_mem
    · exact memV_mono p (by omega) (hpos (Nat.pos_of_ne_zero hd0))
  change _ ∈ subV p β c (M + N)
  rw [heq]
  exact Submodule.add_mem _ hlead hrest

private lemma pow_memV {β c : Fq} {M : ℕ} {z : CurveAlg p β c} (hz : MemV p M z) (n : ℕ) :
    MemV p (n * M) (z ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    have h1 : (1 : CurveAlg p β c) = phi p β c 0 ⟨0, hp.out.pos⟩ := by
      simp [phi, LaurentPolynomial.T_zero]
    rw [h1]
    exact phi_memV p β c (fun h => absurd rfl h) (by simp)
  | succ n ih =>
    rw [pow_succ, show (n + 1) * M = n * M + M by ring]
    exact mul_memV p ih hz

private lemma memAplus_mul {β c : Fq} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemAplus p z₁) (h₂ : MemAplus p z₂) : MemAplus p (z₁ * z₂) := by
  have hex : ∀ z : CurveAlg p β c, MemAplus p z → ∃ M : ℕ, MemV p M z := fun z hz => by
    let B : Fin p → ℕ := fun e =>
      (coeffLP p z e).coeff.support.sup (fun i => p * i.toNat + e.val)
    refine ⟨(Finset.univ : Finset (Fin p)).sup B, hz, fun e i hi => ?_⟩
    have h0 := (hz e i hi).1
    have hmem : i ∈ (coeffLP p z e).coeff.support := Finsupp.mem_support_iff.mpr hi
    have hle1 : p * i.toNat + e.val ≤ B e :=
      Finset.le_sup (f := fun j : ℤ => p * j.toNat + e.val) hmem
    have hle2 : B e ≤ (Finset.univ : Finset (Fin p)).sup B := Finset.le_sup (f := B) (Finset.mem_univ e)
    have hle : p * i.toNat + e.val ≤ (Finset.univ : Finset (Fin p)).sup B := hle1.trans hle2
    have hleZ : (p : ℤ) * (i.toNat : ℤ) + (e.val : ℤ) ≤
        (((Finset.univ : Finset (Fin p)).sup B : ℕ) : ℤ) := by exact_mod_cast hle
    rwa [Int.toNat_of_nonneg h0] at hleZ
  rcases hex z₁ h₁ with ⟨M, hM⟩
  rcases hex z₂ h₂ with ⟨N, hN⟩
  exact (mul_memV p hM hN).1

private noncomputable def degCoeff {β c : Fq} (z : CurveAlg p β c) (d : ℕ) : Fq :=
  (coeffLP p z ⟨d % p, Nat.mod_lt d hp.out.pos⟩).coeff ((d / p : ℕ) : ℤ)

private lemma exists_degInf {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) (hnz : z ≠ 0) :
    ∃ d : ℕ, MemV p d z ∧ degCoeff p z d ≠ 0 := by
  have hex : ∃ M : ℕ, MemV p M z := by
    let B : Fin p → ℕ := fun e =>
      (coeffLP p z e).coeff.support.sup (fun i => p * i.toNat + e.val)
    refine ⟨(Finset.univ : Finset (Fin p)).sup B, hz, fun e i hi => ?_⟩
    have h0 := (hz e i hi).1
    have hle : p * i.toNat + e.val ≤ (Finset.univ : Finset (Fin p)).sup B :=
      (Finset.le_sup (f := fun j : ℤ => p * j.toNat + e.val) (Finsupp.mem_support_iff.mpr hi)).trans
        (Finset.le_sup (f := B) (Finset.mem_univ e))
    have hleZ : (p : ℤ) * (i.toNat : ℤ) + (e.val : ℤ) ≤
        (((Finset.univ : Finset (Fin p)).sup B : ℕ) : ℤ) := by exact_mod_cast hle
    rwa [Int.toNat_of_nonneg h0] at hleZ
  classical
  let d := Nat.find hex
  have hd : MemV p d z := Nat.find_spec hex
  refine ⟨d, hd, fun h0 => ?_⟩
  by_cases hd0 : d = 0
  · apply hnz
    rw [z_decomp_aplus p hz]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i hi => ?_
    have hne := Finsupp.mem_support_iff.mp hi
    have hnonneg := (hz e i hne).1
    have hle := hd.2 e i hne
    rw [hd0] at hle
    have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.out.pos
    have heZ : (0 : ℤ) ≤ (e.val : ℤ) := Int.natCast_nonneg _
    have hpi : (0 : ℤ) ≤ (p : ℤ) * i := mul_nonneg hpZ.le hnonneg
    have hi0 : i = 0 := by
      by_contra h
      have h1 : (p : ℤ) ≤ (p : ℤ) * i := by simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ i by omega) hpZ.le
      have h2 : (p : ℤ) * i + (e.val : ℤ) ≤ 0 := by simpa using hle
      linarith
    have he0 : e.val = 0 := by rw [hi0, mul_zero, zero_add] at hle; exact_mod_cast le_antisymm hle heZ
    have hfe : e = ⟨0 % p, Nat.mod_lt 0 hp.out.pos⟩ := Fin.ext (by simp [he0])
    rw [hd0] at h0
    unfold degCoeff at h0; simp only [Nat.zero_div, Nat.cast_zero] at h0
    rw [← hfe, ← hi0] at h0
    exact absurd h0 hne
  · have hprev : MemV p (d - 1) z := by
      refine ⟨hz, fun e i hi => ?_⟩
      have hnonneg := (hz e i hi).1
      have hle := hd.2 e i hi
      by_contra hgt
      push Not at hgt
      have heq : (p : ℤ) * i + (e.val : ℤ) = (d : ℤ) := by omega
      have hnat : p * i.toNat + e.val = d := by
        rw [← Int.toNat_of_nonneg hnonneg] at heq
        exact_mod_cast heq
      have hdiv : d / p = i.toNat := by
        rw [← hnat, Nat.mul_add_div hp.out.pos,
          Nat.div_eq_zero_iff.mpr (Or.inr e.isLt), add_zero]
      have hmod : d % p = e.val := by
        rw [← hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
      apply hi
      have hfe : (⟨d % p, Nat.mod_lt d hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
      have hie : ((d / p : ℕ) : ℤ) = i := by rw [hdiv, Int.toNat_of_nonneg hnonneg]
      have h0' : (coeffLP p z ⟨d % p, Nat.mod_lt d hp.out.pos⟩).coeff ((d / p : ℕ) : ℤ) = 0 := h0
      rwa [hfe, hie] at h0'
    exact Nat.find_min hex (m := d - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos) hprev

private lemma degCoeff_eq_zero_of_memV {β c : Fq} {M d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p M z) (hgt : M < d) : degCoeff p z d = 0 := by
  unfold degCoeff
  by_contra hne
  have hle := hz.2 ⟨d % p, Nat.mod_lt d hp.out.pos⟩ ((d / p : ℕ) : ℤ) hne
  have hdm : (p : ℤ) * ((d / p : ℕ) : ℤ) + ((d % p : ℕ) : ℤ) = (d : ℤ) := by
    exact_mod_cast Nat.div_add_mod d p
  change (p : ℤ) * ((d / p : ℕ) : ℤ) + ((d % p : ℕ) : ℤ) ≤ (M : ℤ) at hle
  omega

private lemma degInf_decompose {β c : Fq} {d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p d z) :
    ∃ r : CurveAlg p β c,
      z = (degCoeff p z d) • phi p β c (d / p) ⟨d % p, Nat.mod_lt d hp.out.pos⟩ + r ∧
      (d = 0 → r = 0) ∧ (0 < d → MemV p (d - 1) r) := by
  let e₀ : Fin p := ⟨d % p, Nat.mod_lt d hp.out.pos⟩
  let r := z - (degCoeff p z d) • phi p β c (d / p) e₀
  have hlead_mem : MemV p d ((degCoeff p z d) • phi p β c (d / p) e₀) := by
    by_cases hc0 : degCoeff p z d = 0
    · simp [hc0]; exact (subV p β c d).zero_mem
    · refine Submodule.smul_mem (subV p β c d) _ (phi_memV p β c (fun he => ?_) ?_)
      · have := (hz.1 e₀ ((d / p : ℕ) : ℤ) hc0).2 he; omega
      · have := Nat.div_add_mod d p; exact this.le
  have hr_mem : MemV p d r := by
    change z - _ ∈ subV p β c d
    exact Submodule.sub_mem _ hz hlead_mem
  have hr_top : degCoeff p r d = 0 := by
    unfold degCoeff r
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c) e i,
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x e i => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [Algebra.smul_def, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    simp only [coeffLP, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    change (coeffLP p z e₀).coeff ((d / p : ℕ) : ℤ) -
      (coeffLP p ((degCoeff p z d) • phi p β c (d / p) e₀) e₀).coeff ((d / p : ℕ) : ℤ) = 0
    rw [hsm, coeffLP_phi, if_pos ⟨rfl, rfl⟩, mul_one]
    exact sub_self _
  refine ⟨r, by dsimp [r]; abel, fun hd0 => ?_, fun hdpos => ⟨hr_mem.1, fun e i hi => ?_⟩⟩
  · rw [z_decomp_aplus p hr_mem.1]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i hi => ?_
    have hne := Finsupp.mem_support_iff.mp hi
    have h0 := (hr_mem.1 e i hne).1
    have hle := hr_mem.2 e i hne
    rw [hd0] at hle hr_top
    have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.out.pos
    have heZ : (0 : ℤ) ≤ (e.val : ℤ) := Int.natCast_nonneg _
    have hi0 : i = 0 := by
      by_contra h
      have h1 : (p : ℤ) ≤ (p : ℤ) * i := by simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ i by omega) hpZ.le
      have h2 : (p : ℤ) * i + (e.val : ℤ) ≤ 0 := by simpa using hle
      linarith
    have he0v : e.val = 0 := by rw [hi0, mul_zero, zero_add] at hle; exact_mod_cast le_antisymm hle heZ
    have he0 : e = ⟨0 % p, Nat.mod_lt 0 hp.out.pos⟩ := Fin.ext (by simp [he0v])
    unfold degCoeff at hr_top; simp only [Nat.zero_div, Nat.cast_zero] at hr_top
    rw [← he0, ← hi0] at hr_top
    exact absurd hr_top hne
  · have h0 := (hr_mem.1 e i hi).1
    have hle := hr_mem.2 e i hi
    by_contra hgt; push Not at hgt
    have hnat : p * i.toNat + e.val = d := by
      have heq : (p : ℤ) * i + (e.val : ℤ) = (d : ℤ) := by omega
      rw [← Int.toNat_of_nonneg h0] at heq
      exact_mod_cast heq
    have hdiv : d / p = i.toNat := by
      rw [← hnat, Nat.mul_add_div hp.out.pos,
        Nat.div_eq_zero_iff.mpr (Or.inr e.isLt), add_zero]
    have hmod : d % p = e.val := by
      rw [← hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    apply hi
    have hfe : (⟨d % p, Nat.mod_lt d hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
    have hie : ((d / p : ℕ) : ℤ) = i := by rw [hdiv, Int.toNat_of_nonneg h0]
    unfold degCoeff at hr_top
    rwa [hfe, hie] at hr_top

private lemma mul_degInf {β c : Fq} {d₁ d₂ : ℕ} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemV p d₁ z₁) (hc₁ : degCoeff p z₁ d₁ ≠ 0)
    (h₂ : MemV p d₂ z₂) (hc₂ : degCoeff p z₂ d₂ ≠ 0) :
    MemV p (d₁ + d₂) (z₁ * z₂) ∧
      degCoeff p (z₁ * z₂) (d₁ + d₂) = degCoeff p z₁ d₁ * degCoeff p z₂ d₂ := by
  refine ⟨mul_memV p h₁ h₂, ?_⟩
  rcases degInf_decompose p h₁ with ⟨r₁, hz₁, hr₁0, hr₁pos⟩
  rcases degInf_decompose p h₂ with ⟨r₂, hz₂, hr₂0, hr₂pos⟩
  let e₁ : Fin p := ⟨d₁ % p, Nat.mod_lt d₁ hp.out.pos⟩
  let e₂ : Fin p := ⟨d₂ % p, Nat.mod_lt d₂ hp.out.pos⟩
  have ha₁ : e₁.val ≠ 0 → 1 ≤ d₁ / p := fun he => by
    have := (h₁.1 e₁ ((d₁ / p : ℕ) : ℤ) hc₁).2 he; omega
  have ha₂ : e₂.val ≠ 0 → 1 ≤ d₂ / p := fun he => by
    have := (h₂.1 e₂ ((d₂ / p : ℕ) : ℤ) hc₂).2 he; omega
  rcases phi_mul_memV_and_lead p β c ha₁ ha₂ with ⟨rest, hphi, hrest0, hrestpos⟩
  have hdsum : (p * (d₁ / p) + e₁.val) + (p * (d₂ / p) + e₂.val) = d₁ + d₂ := by
    have h1' := Nat.div_add_mod d₁ p
    have h2' := Nat.div_add_mod d₂ p
    change (p * (d₁ / p) + d₁ % p) + (p * (d₂ / p) + d₂ % p) = d₁ + d₂
    rw [h1', h2']
  have htail : ∀ w : CurveAlg p β c,
      ((d₁ + d₂ = 0 → w = 0) ∧ (0 < d₁ + d₂ → MemV p (d₁ + d₂ - 1) w)) →
      degCoeff p w (d₁ + d₂) = 0 := fun w hw => by
    by_cases h0 : d₁ + d₂ = 0
    · rw [hw.1 h0]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p (hw.2 (Nat.pos_of_ne_zero h0)) (by omega)
  have hlin_add : ∀ u v : CurveAlg p β c,
      degCoeff p (u + v) (d₁ + d₂) = degCoeff p u (d₁ + d₂) + degCoeff p v (d₁ + d₂) := by
    intro u v; simp [degCoeff, coeffLP]
  have hlin_smul : ∀ (s : Fq) (u : CurveAlg p β c),
      degCoeff p (s • u) (d₁ + d₂) = s * degCoeff p u (d₁ + d₂) := by
    intro s u
    have : s • u = (LaurentPolynomial.C s) • u := by rw [Algebra.smul_def, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]; rfl
    rw [this]; simp only [degCoeff, coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
  have hsplit : z₁ * z₂ =
      (degCoeff p z₁ d₁ * degCoeff p z₂ d₂) • (phi p β c (d₁ / p) e₁ * phi p β c (d₂ / p) e₂) +
      ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * r₂ + r₁ * z₂) := by
    calc z₁ * z₂ = ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) + r₁) * z₂ := by rw [← hz₁]
      _ = (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * z₂ + r₁ * z₂ := add_mul _ _ _
      _ = (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) *
            ((degCoeff p z₂ d₂ • phi p β c (d₂ / p) e₂) + r₂) + r₁ * z₂ := by rw [← hz₂]
      _ = _ := by rw [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, add_assoc]
  rw [hsplit, hlin_add, hlin_smul, hphi, hlin_add]
  have hmain : degCoeff p (phi p β c ((d₁ + d₂) / p) ⟨(d₁ + d₂) % p, Nat.mod_lt _ hp.out.pos⟩)
      (d₁ + d₂) = 1 := by
    unfold degCoeff; rw [coeffLP_phi, if_pos ⟨rfl, rfl⟩]
  have hrest_z : degCoeff p rest (d₁ + d₂) = 0 := by
    apply htail
    refine ⟨fun h0 => hrest0 (hdsum.trans h0), fun hpos => ?_⟩
    have hm := hrestpos (by omega)
    rwa [hdsum] at hm
  have hlead1 : MemV p d₁ (degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) :=
    Submodule.smul_mem (subV p β c d₁) _ (phi_memV p β c ha₁ (Nat.div_add_mod d₁ p).le)
  have ht1 : degCoeff p ((degCoeff p z₁ d₁ • phi p β c (d₁ / p) e₁) * r₂) (d₁ + d₂) = 0 := by
    by_cases hd20 : d₂ = 0
    · rw [hr₂0 hd20, mul_zero]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p
        (mul_memV p hlead1 (hr₂pos (Nat.pos_of_ne_zero hd20))) (by omega)
  have ht2 : degCoeff p (r₁ * z₂) (d₁ + d₂) = 0 := by
    by_cases hd10 : d₁ = 0
    · rw [hr₁0 hd10, zero_mul]; simp [degCoeff, coeffLP]
    · exact degCoeff_eq_zero_of_memV p
        (mul_memV p (hr₁pos (Nat.pos_of_ne_zero hd10)) h₂) (by omega)
  simp only [hdsum]
  rw [hmain, hrest_z, hlin_add, ht1, ht2]
  ring

private lemma aplus_mul_ne_zero {β c : Fq} {z₁ z₂ : CurveAlg p β c}
    (h₁ : MemAplus p z₁) (hnz₁ : z₁ ≠ 0) (h₂ : MemAplus p z₂) (hnz₂ : z₂ ≠ 0) :
    z₁ * z₂ ≠ 0 := by
  rcases exists_degInf p h₁ hnz₁ with ⟨d₁, hd₁, hc₁⟩
  rcases exists_degInf p h₂ hnz₂ with ⟨d₂, hd₂, hc₂⟩
  have hm := (mul_degInf p hd₁ hc₁ hd₂ hc₂).2
  intro h0
  apply mul_ne_zero hc₁ hc₂
  rw [← hm, h0]
  simp [degCoeff, coeffLP]

private lemma pow_degInf {β c : Fq} {d : ℕ} {z : CurveAlg p β c}
    (hz : MemV p d z) (hc : degCoeff p z d ≠ 0) (n : ℕ) :
    MemV p (n * d) (z ^ n) ∧ degCoeff p (z ^ n) (n * d) ≠ 0 := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    have h1 : (1 : CurveAlg p β c) = phi p β c 0 ⟨0, hp.out.pos⟩ := by
      simp [phi, LaurentPolynomial.T_zero]
    refine ⟨?_, ?_⟩
    · rw [h1]; exact phi_memV p β c (fun h => absurd rfl h) (by simp)
    · rw [h1]; unfold degCoeff; simp [coeffLP_phi]
  | succ n ih =>
    rw [pow_succ, show (n + 1) * d = n * d + d by ring]
    have hm := mul_degInf p ih.1 ih.2 hz hc
    exact ⟨hm.1, hm.2.symm ▸ mul_ne_zero ih.2 hc⟩

/-! Basis index set for `subV M` and dimension bounds -/

private def degSet (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun d => d = 0 ∨ p ≤ d)

private lemma card_degSet_ge {M : ℕ} (hM : p ≤ M) :
    M - p + 2 ≤ (degSet p M).card := by
  have hsub : insert 0 (Finset.Icc p M) ⊆ degSet p M := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_Icc] at hd
    simp only [degSet, Finset.mem_filter, Finset.mem_range]
    rcases hd with rfl | ⟨h1, h2⟩
    · exact ⟨by omega, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr h1⟩
  have h0 : (0 : ℕ) ∉ Finset.Icc p M := by
    simp only [Finset.mem_Icc]; have := hp.out.pos; omega
  calc M - p + 2 = (M + 1 - p) + 1 := by omega
    _ = (Finset.Icc p M).card + 1 := by rw [Nat.card_Icc]
    _ = (insert 0 (Finset.Icc p M)).card := (Finset.card_insert_of_notMem h0).symm
    _ ≤ (degSet p M).card := Finset.card_le_card hsub

private noncomputable def phiDeg (β c : Fq) (d : ℕ) : CurveAlg p β c :=
  phi p β c (d / p) ⟨d % p, Nat.mod_lt d hp.out.pos⟩

private lemma phiDeg_mem_subV (β c : Fq) {M d : ℕ} (hd : d ∈ degSet p M) :
    phiDeg p β c d ∈ subV p β c M := by
  simp only [degSet, Finset.mem_filter, Finset.mem_range] at hd
  refine phi_memV p β c (fun hmod => ?_) ((Nat.div_add_mod d p).trans_le (Nat.lt_succ_iff.mp hd.1))
  rcases hd.2 with rfl | hge
  · simp at hmod
  · exact Nat.div_pos hge hp.out.pos

private noncomputable def subVBasis (β c : Fq) (M : ℕ) :
    Module.Basis (degSet p M) Fq (subV p β c M) := by
  refine Module.Basis.mk (v := fun d => ⟨phiDeg p β c d.1, phiDeg_mem_subV p β c d.2⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg d
    have hg' : ∑ x : degSet p M, g x • phiDeg p β c x.1 = 0 := by
      have := congrArg Subtype.val hg
      simpa using this
    have hc := congrArg (fun z => (coeffLP p z ⟨d.1 % p, Nat.mod_lt d.1 hp.out.pos⟩).coeff
      ((d.1 / p : ℕ) : ℤ)) hg'
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c) e i,
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x e i => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [Algebra.smul_def, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    simp only [coeffLP, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      lp_coeff_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      AddMonoidAlgebra.coeff_zero] at hc
    have hsum : (∑ x : degSet p M,
        (coeffLP p (g x • phiDeg p β c x.1) ⟨d.1 % p, Nat.mod_lt d.1 hp.out.pos⟩).coeff
          ((d.1 / p : ℕ) : ℤ)) = g d := by
      rw [Finset.sum_eq_single d]
      · rw [hsm, phiDeg, coeffLP_phi, if_pos ⟨rfl, rfl⟩, mul_one]
      · intro b _ hbd
        rw [hsm, phiDeg, coeffLP_phi, if_neg, mul_zero]
        rintro ⟨he, hi⟩
        apply hbd
        apply Subtype.ext
        have hmod : d.1 % p = b.1 % p := congrArg Fin.val he
        have hdiv : d.1 / p = b.1 / p := Int.ofNat.inj hi
        calc b.1 = p * (b.1 / p) + b.1 % p := (Nat.div_add_mod b.1 p).symm
          _ = p * (d.1 / p) + d.1 % p := by rw [hdiv, hmod]
          _ = d.1 := Nat.div_add_mod d.1 p
      · intro h; exact absurd (Finset.mem_univ d) h
    exact hsum.symm.trans hc
  · rintro ⟨z, hz⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun d => degCoeff p z d.1, Subtype.ext ?_⟩
    push_cast
    apply (curveBasis p β c).repr.injective
    ext e i
    have hsm : ∀ (u : Fq) (x : CurveAlg p β c),
        (coeffLP p (u • x) e).coeff i = u * (coeffLP p x e).coeff i := fun u x => by
      have : u • x = (LaurentPolynomial.C u) • x := by rw [Algebra.smul_def, Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]; rfl
      rw [this]; simp only [coeffLP, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lp_coeff_C_mul]
    change (coeffLP p (∑ x : degSet p M, degCoeff p z x.1 • phiDeg p β c x.1) e).coeff i =
      (coeffLP p z e).coeff i
    simp only [coeffLP, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      lp_coeff_sum]
    change (∑ x : degSet p M, (coeffLP p (degCoeff p z x.1 • phiDeg p β c x.1) e).coeff i) =
      (coeffLP p z e).coeff i
    by_cases hnz : (coeffLP p z e).coeff i = 0
    · rw [hnz]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hsm, phiDeg, coeffLP_phi]
      split_ifs with hif
      · rcases hif with ⟨heq, hiq⟩
        unfold degCoeff; rw [← heq, ← hiq, hnz, zero_mul]
      · simp
    · have h0 := (hz.1 e i hnz).1
      have hle := hz.2 e i hnz
      have hit : (i.toNat : ℤ) = i := Int.toNat_of_nonneg h0
      have hmem : p * i.toNat + e.val ∈ degSet p M := by
        have hleN : p * i.toNat + e.val ≤ M := by
          rw [← hit] at hle; exact_mod_cast hle
        simp only [degSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        by_cases he0 : e.val = 0
        · by_cases hi0 : i.toNat = 0
          · exact Or.inl (by simp [he0, hi0])
          · exact Or.inr (by have : 1 ≤ i.toNat := Nat.pos_of_ne_zero hi0; nlinarith)
        · have h1 := (hz.1 e i hnz).2 he0
          have : 1 ≤ i.toNat := by omega
          exact Or.inr (by nlinarith)
      let d₀ : degSet p M := ⟨p * i.toNat + e.val, hmem⟩
      have hdiv : d₀.1 / p = i.toNat := by
        change (p * i.toNat + e.val) / p = i.toNat
        rw [Nat.mul_add_div hp.out.pos,
          Nat.div_eq_zero_iff.mpr (Or.inr e.isLt), add_zero]
      have hmod : d₀.1 % p = e.val := by
        change (p * i.toNat + e.val) % p = e.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
      have hfe : (⟨d₀.1 % p, Nat.mod_lt d₀.1 hp.out.pos⟩ : Fin p) = e := Fin.ext hmod
      have hie : ((d₀.1 / p : ℕ) : ℤ) = i := by rw [hdiv, hit]
      rw [Finset.sum_eq_single d₀]
      · rw [hsm, phiDeg, coeffLP_phi, if_pos ⟨hfe.symm, hie.symm⟩, mul_one]
        unfold degCoeff; rw [hfe, hie]
      · intro b _ hbd
        rw [hsm, phiDeg, coeffLP_phi, if_neg, mul_zero]
        rintro ⟨he', hi'⟩
        apply hbd; apply Subtype.ext
        have hm' : b.1 % p = e.val := congrArg Fin.val he'.symm
        have hd' : b.1 / p = i.toNat := by omega
        calc b.1 = p * (b.1 / p) + b.1 % p := (Nat.div_add_mod b.1 p).symm
          _ = p * i.toNat + e.val := by rw [hd', hm']
      · intro h; exact absurd (Finset.mem_univ d₀) h

private lemma finrank_subV (β c : Fq) (M : ℕ) :
    Module.finrank Fq (subV p β c M) = (degSet p M).card := by
  rw [Module.finrank_eq_card_basis (subVBasis p β c M), Fintype.card_coe]

private lemma finrank_subV_le (β c : Fq) (M : ℕ) :
    Module.finrank Fq (subV p β c M) ≤ M + 1 := by
  rw [finrank_subV]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-! Existence of Bombieri's auxiliary element `Θ` -/

private lemma add_pow_char_pow {R : Type*} [CommRing R] [CharP R p] (k : ℕ) (x y : R) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma sum_pow_char_pow {R ι : Type*} [CommRing R] [CharP R p] (k : ℕ)
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, f i ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.pow_pos hp.out.pos).ne']
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_pow_char_pow p k, ih]

private lemma exists_bombieri_theta [Fintype Fq] [CharP Fq p] (β c : Fq) {k : ℕ} (hk : 2 ≤ k) (hp3 : 3 ≤ p)
    (hcard : Fintype.card Fq = p ^ (2 * k)) :
    let r := p ^ k
    let q := r * r
    let M₁ := r - 1
    let M₂ := r + 3 * p
    ∃ w : ℕ → CurveAlg p β c,
      (∀ d ∈ degSet p M₂, MemV p M₁ (w d)) ∧
      (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d = 0) ∧
      let Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
      MemV p (r * M₁ + q * M₂) Θ ∧ Θ ≠ 0 := by
  intro r q M₁ M₂
  have hr_ge : p ^ 2 ≤ r := Nat.pow_le_pow_right hp.out.pos hk
  have hpM₁ : p ≤ M₁ := by
    have : p * 3 ≤ p ^ 2 := by nlinarith
    omega
  have hpM₂ : p ≤ M₂ := by omega
  have hq_card : Fintype.card Fq = q := by
    rw [hcard]; dsimp [q, r]; rw [← pow_add, ← two_mul]
  have hpow_q : ∀ x : Fq, (x ^ r) ^ r = x := fun x => by
    rw [← pow_mul]; change x ^ q = x; rw [← hq_card]; exact FiniteField.pow_card x
  have hterm_mem : ∀ (d : degSet p M₂) (a : degSet p M₁),
      phiDeg p β c a.1 ^ r * phiDeg p β c d.1 ∈ subV p β c (r * M₁ + M₂) := fun d a =>
    mul_memV p (pow_memV p (phiDeg_mem_subV p β c a.2) r) (phiDeg_mem_subV p β c d.2)
  let L : (degSet p M₂ → degSet p M₁ → Fq) →ₗ[Fq] subV p β c (r * M₁ + M₂) :=
    { toFun := fun f => ∑ d : degSet p M₂, ∑ a : degSet p M₁,
        f d a • ⟨phiDeg p β c a.1 ^ r * phiDeg p β c d.1, hterm_mem d a⟩
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hdim_gt : Module.finrank Fq (subV p β c (r * M₁ + M₂)) <
      Module.finrank Fq (degSet p M₂ → degSet p M₁ → Fq) := by
    have hdom : Module.finrank Fq (degSet p M₂ → degSet p M₁ → Fq) =
        (degSet p M₂).card * (degSet p M₁).card := by
      rw [Module.finrank_pi_fintype]
      simp
    have hcod : Module.finrank Fq (subV p β c (r * M₁ + M₂)) ≤ r * M₁ + M₂ + 1 :=
      finrank_subV_le p β c _
    have hc1 : M₁ - p + 2 ≤ (degSet p M₁).card := card_degSet_ge p hpM₁
    have hc2 : M₂ - p + 2 ≤ (degSet p M₂).card := card_degSet_ge p hpM₂
    have hmul : (M₂ - p + 2) * (M₁ - p + 2) ≤ (degSet p M₂).card * (degSet p M₁).card :=
      Nat.mul_le_mul hc2 hc1
    have hstrict : r * M₁ + M₂ + 1 < (M₂ - p + 2) * (M₁ - p + 2) := by
      have hm1 : M₁ - p + 2 = r + 1 - p := by omega
      have hm2 : M₂ - p + 2 = r + 2 * p + 2 := by omega
      have hrm1 : r * M₁ + M₂ + 1 = r * r + 3 * p + 1 := by
        have hr1 : 1 ≤ r := by omega
        have hrr : r * (r - 1) + r = r * r := by
          calc r * (r - 1) + r = r * ((r - 1) + 1) := (Nat.mul_succ _ _).symm
            _ = r * r := by rw [Nat.sub_add_cancel hr1]
        change r * (r - 1) + (r + 3 * p) + 1 = r * r + 3 * p + 1
        omega
      rw [hm1, hm2, hrm1]
      zify [show p ≤ r + 1 by omega]
      have hpr : (p : ℤ) ^ 2 ≤ (r : ℤ) := by exact_mod_cast hr_ge
      have hp3' : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      nlinarith
    omega
  have : Module.Finite Fq (subV p β c (r * M₁ + M₂)) :=
    Module.Finite.of_basis (subVBasis p β c (r * M₁ + M₂))
  have : CharP (CurveAlg p β c) p := by
    have hinj1 : Function.Injective (algebraMap Fq (LPoly Fq)) := fun x y h => by
      have h1 : (LaurentPolynomial.C x * 1).coeff 0 = (LaurentPolynomial.C y * 1).coeff 0 := by
        simp only [mul_one, LaurentPolynomial.C_eq_algebraMap, h]
      rw [lp_coeff_C_mul, lp_coeff_C_mul] at h1
      have h10 : (1 : LPoly Fq).coeff 0 = 1 := by rw [← LaurentPolynomial.T_zero, lp_coeff_T, if_pos rfl]
      rw [h10, mul_one, mul_one] at h1; exact h1
    have hinj2 : Function.Injective (algebraMap (LPoly Fq) (CurveAlg p β c)) := fun x y h => by
      have hsub : (algebraMap (LPoly Fq) (CurveAlg p β c) (x - y)) * yGen p β c ^ (⟨0, hp.out.pos⟩ : Fin p).val = 0 := by
        rw [map_sub, sub_eq_zero.mpr h, zero_mul]
      have hc : coeffLP p ((algebraMap (LPoly Fq) (CurveAlg p β c) (x - y)) *
          yGen p β c ^ (⟨0, hp.out.pos⟩ : Fin p).val) ⟨0, hp.out.pos⟩ = 0 := by
        rw [hsub]; simp [coeffLP]
      rw [coeffLP_smul_basis, if_pos rfl] at hc
      exact sub_eq_zero.mp hc
    have hinj : Function.Injective (algebraMap Fq (CurveAlg p β c)) := by
      intro x y h; exact hinj1 (hinj2 (by simp only [← IsScalarTower.algebraMap_apply Fq (LPoly Fq) (CurveAlg p β c), h]))
    exact charP_of_injective_algebraMap hinj p
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hdim_gt
  have hex_ker : ∃ f, f ≠ 0 ∧ L f = 0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨f, hf1, hf2⟩
    exact ⟨f, hf2, hf1⟩
  rcases hex_ker with ⟨f, hf_ne, hf_ker⟩
  let w : ℕ → CurveAlg p β c := fun d =>
    if hd : d ∈ degSet p M₂ then
      ∑ a : degSet p M₁, (f ⟨d, hd⟩ a ^ r) • phiDeg p β c a.1
    else 0
  have hw_mem : ∀ d ∈ degSet p M₂, MemV p M₁ (w d) := fun d hd => by
    simp only [w, dif_pos hd]
    exact Submodule.sum_mem (subV p β c M₁) fun a _ =>
      Submodule.smul_mem _ _ (phiDeg_mem_subV p β c a.2)
  have hwr : ∀ (d : degSet p M₂),
      w d.1 ^ r = ∑ a : degSet p M₁, f d a • (phiDeg p β c a.1 ^ r) := fun d => by
    simp only [w, dif_pos d.2]
    rw [sum_pow_char_pow p k]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm : ∀ (s : Fq) (x : CurveAlg p β c),
        s • x = algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s) * x :=
      fun s x => by rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
    rw [hsm, mul_pow, ← map_pow, ← map_pow LaurentPolynomial.C, hpow_q, ← hsm]
  have hrel : ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d = 0 := by
    rw [← Finset.sum_attach (degSet p M₂)]
    have h0 : (L f).1 = 0 := congrArg Subtype.val hf_ker
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hwr d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => smul_mul_assoc _ _ _
  have hw_ex : ∃ d ∈ degSet p M₂, w d ≠ 0 := by
    have : ∃ (d : degSet p M₂) (a : degSet p M₁), f d a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf_ne (funext fun d => funext fun a => hall d a)
    rcases this with ⟨d, a, hfa⟩
    refine ⟨d.1, d.2, fun h0 => ?_⟩
    have hsub : (∑ x : degSet p M₁, (f d x ^ r) •
        (⟨phiDeg p β c x.1, phiDeg_mem_subV p β c x.2⟩ : subV p β c M₁)) = 0 := by
      apply Subtype.ext
      simpa [w, dif_pos d.2] using h0
    have hli := (subVBasis p β c M₁).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have hsub' : ∑ x : degSet p M₁, (f d x ^ r) • subVBasis p β c M₁ x = 0 := by
      simpa [subVBasis] using hsub
    have hr0 : f d a ^ r = 0 := hli (fun x => f d x ^ r) hsub' a
    apply hfa
    rw [← hpow_q (f d a), hr0, zero_pow (Nat.pow_pos hp.out.pos).ne']
  refine ⟨w, hw_mem, hrel, ?_, ?_⟩
  · exact Submodule.sum_mem (subV p β c (r * M₁ + q * M₂)) fun d hd =>
      mul_memV p (pow_memV p (hw_mem d hd) r)
        (pow_memV p (phiDeg_mem_subV p β c hd) q)
  · classical
    let S := (degSet p M₂).filter (fun d => w d ≠ 0)
    have hSne : S.Nonempty := by
      rcases hw_ex with ⟨d, hd, hnz⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hnz⟩⟩
    let d₀ := S.max' hSne
    have hd₀S : d₀ ∈ S := Finset.max'_mem S hSne
    have hd₀M : d₀ ∈ degSet p M₂ := (Finset.mem_filter.mp hd₀S).1
    have hwd₀ : w d₀ ≠ 0 := (Finset.mem_filter.mp hd₀S).2
    rcases exists_degInf p (hw_mem d₀ hd₀M).1 hwd₀ with ⟨dw, hdw, hcw⟩
    have hpow_w := pow_degInf p hdw hcw r
    have hphi_d₀ : MemV p d₀ (phiDeg p β c d₀) ∧ degCoeff p (phiDeg p β c d₀) d₀ ≠ 0 := by
      refine ⟨phi_memV p β c (fun hmod => ?_) (Nat.div_add_mod d₀ p).le, ?_⟩
      · have hm := (Finset.mem_filter.mp hd₀M).2
        rcases hm with h0 | hge
        · simp [h0] at hmod
        · exact Nat.div_pos hge hp.out.pos
      · unfold degCoeff phiDeg; rw [coeffLP_phi, if_pos ⟨rfl, rfl⟩]; exact one_ne_zero
    have hpow_phi := pow_degInf p hphi_d₀.1 hphi_d₀.2 q
    set D := r * dw + q * d₀
    have hlead := mul_degInf p hpow_w.1 hpow_w.2 hpow_phi.1 hpow_phi.2
    have hlead_nz : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q) D ≠ 0 :=
      hlead.2.symm ▸ mul_ne_zero hpow_w.2 hpow_phi.2
    intro hΘ0
    have hsum_eq : (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q) =
        w d₀ ^ r * phiDeg p β c d₀ ^ q +
          ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q := by
      have hfilt : (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q) =
          ∑ d ∈ S, w d ^ r * phiDeg p β c d ^ q := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        have hw0 : w d = 0 := by
          by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
        rw [hw0, zero_pow (Nat.pow_pos hp.out.pos).ne', zero_mul]
      rw [hfilt, ← Finset.add_sum_erase _ _ hd₀S]
    have hother_zero : degCoeff p (∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D = 0 := by
      by_cases hD0 : D = 0
      · have hd₀0 : d₀ = 0 := by
          have hqpos : 0 < q := Nat.mul_pos (Nat.pow_pos hp.out.pos) (Nat.pow_pos hp.out.pos)
          have hqd0 : q * d₀ = 0 := by dsimp [D] at hD0; omega
          exact (Nat.mul_eq_zero.mp hqd0).resolve_left hqpos.ne'
        have hempty : S.erase d₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          have hne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
          have hle : d ≤ d₀ := Finset.le_max' S d (Finset.mem_erase.mp hd).2
          omega
        rw [hempty, Finset.sum_empty]; simp [degCoeff, coeffLP]
      · refine degCoeff_eq_zero_of_memV p ?_ (Nat.sub_lt (Nat.pos_of_ne_zero hD0) Nat.one_pos)
        refine Submodule.sum_mem (subV p β c (D - 1)) fun d hd => ?_
        have hne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
        have hdS : d ∈ S := (Finset.mem_erase.mp hd).2
        have hle : d ≤ d₀ := Finset.le_max' S d hdS
        have hlt : d + 1 ≤ d₀ := by omega
        have hdM : d ∈ degSet p M₂ := (Finset.mem_filter.mp hdS).1
        have hmem_d : MemV p d (phiDeg p β c d) := by
          refine phi_memV p β c (fun hmod => ?_) (Nat.div_add_mod d p).le
          rcases (Finset.mem_filter.mp hdM).2 with rfl | hge
          · simp at hmod
          · exact Nat.div_pos hge hp.out.pos
        have hterm : MemV p (r * M₁ + q * d) (w d ^ r * phiDeg p β c d ^ q) :=
          mul_memV p (pow_memV p (hw_mem d hdM) r) (pow_memV p hmem_d q)
        refine memV_mono p ?_ hterm
        have hr_pos : 0 < r := by dsimp [r]; positivity
        have h1 : r * M₁ + r = q := by
          change r * (r - 1) + r = r * r
          calc r * (r - 1) + r = r * ((r - 1) + 1) := (Nat.mul_succ _ _).symm
            _ = r * r := by rw [Nat.sub_add_cancel hr_pos]
        have h2 : q * d + q ≤ q * d₀ := by
          calc q * d + q = q * (d + 1) := by ring
            _ ≤ q * d₀ := Nat.mul_le_mul_left q hlt
        omega
    have h0' : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q +
        ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D = 0 := by
      rw [← hsum_eq, hΘ0]; simp [degCoeff, coeffLP]
    have hadd : degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q +
        ∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D =
        degCoeff p (w d₀ ^ r * phiDeg p β c d₀ ^ q) D +
        degCoeff p (∑ d ∈ S.erase d₀, w d ^ r * phiDeg p β c d ^ q) D := by
      simp [degCoeff, coeffLP]
    rw [hadd, hother_zero, add_zero] at h0'
    exact hlead_nz h0'

/-! Norm polynomial of `Θ` on the free `Fq[X]`-basis `{1, X Y, ..., X Y^{p-1}}` of `Aplus` -/

private def shiftOf {n : ℕ} (e : Fin n) : ℕ := if e.val = 0 then 0 else 1

private noncomputable def aplusVec (β c : Fq) (e : Fin p) : CurveAlg p β c :=
  phi p β c (shiftOf e) e

private lemma aplusVec_memV (β c : Fq) (e : Fin p) :
    MemV p (p * shiftOf e + e.val) (aplusVec p β c e) :=
  phi_memV p β c (fun he => by simp [shiftOf, he]) le_rfl

private noncomputable def lpToShiftedPoly (f : LPoly Fq) (s : ℕ) : Fq[X] :=
  LaurentPolynomial.trunc (LaurentPolynomial.T (-(s : ℤ)) * f)

private lemma coeff_trunc_eq (g : LPoly Fq) (n : ℕ) :
    (LaurentPolynomial.trunc g).coeff n = g.coeff (n : ℤ) := by
  induction g using LaurentPolynomial.induction_on_mul_T with
  | mul_T q k =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, coeff_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]; rfl
    | monomial m a =>
      rw [Polynomial.toLaurent_C_mul_T, mul_assoc, ← LaurentPolynomial.T_add,
        LaurentPolynomial.trunc_C_mul_T, lp_coeff_C_mul, lp_coeff_T]
      by_cases h0 : (0 : ℤ) ≤ (m : ℤ) + -(k : ℤ)
      · rw [if_pos h0, coeff_monomial]
        have hiff : ((m : ℤ) + -(k : ℤ)).toNat = n ↔ (n : ℤ) = (m : ℤ) + -(k : ℤ) := by
          constructor
          · intro h; rw [← h, Int.toNat_of_nonneg h0]
          · intro h; rw [← h, Int.toNat_natCast]
        by_cases h : (n : ℤ) = (m : ℤ) + -(k : ℤ)
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
        · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
      · rw [if_neg h0, coeff_zero, if_neg (by omega), mul_zero]

private lemma coeff_lpToShiftedPoly (f : LPoly Fq) (s n : ℕ) :
    (lpToShiftedPoly f s).coeff n = f.coeff ((s + n : ℕ) : ℤ) := by
  unfold lpToShiftedPoly
  rw [coeff_trunc_eq, lp_coeff_T_mul]
  congr 1; omega

private lemma toLaurent_lpToShiftedPoly {f : LPoly Fq} {s : ℕ}
    (hf : ∀ i : ℤ, f.coeff i ≠ 0 → (s : ℤ) ≤ i) :
    LaurentPolynomial.T (s : ℤ) * (lpToShiftedPoly f s).toLaurent = f := by
  apply LaurentPolynomial.ext; intro i
  rw [lp_coeff_T_mul]
  by_cases hge : (s : ℤ) ≤ i
  · set n : ℕ := (i - (s : ℤ)).toNat
    have hn : (n : ℤ) = i - (s : ℤ) := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    have htl : (lpToShiftedPoly f s).toLaurent.coeff (n : ℤ) = (lpToShiftedPoly f s).coeff n :=
      by rw [Polynomial.toLaurent_apply]; exact Finsupp.mapDomain_apply Nat.cast_injective _ n
    rw [← hn, htl, coeff_lpToShiftedPoly]
    congr 1; omega
  · push Not at hge
    have hnot : i - (s : ℤ) ∉ Set.range (Nat.cast : ℕ → ℤ) := by rintro ⟨n, hn⟩; omega
    have hlhs : (lpToShiftedPoly f s).toLaurent.coeff (i - (s : ℤ)) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ hnot
    rw [hlhs]
    by_contra hne
    exact hge.not_ge (hf i (Ne.symm hne))

private noncomputable def mulMat (β c : Fq) (z : CurveAlg p β c) :
    Matrix (Fin p) (Fin p) Fq[X] :=
  fun i j => lpToShiftedPoly (coeffLP p (z * aplusVec p β c j) i) (shiftOf i)

private lemma mulMat_spec {β c : Fq} {z : CurveAlg p β c} (hz : MemAplus p z) (j : Fin p) :
    z * aplusVec p β c j =
      ∑ i : Fin p,
        algebraMap (LPoly Fq) (CurveAlg p β c) ((mulMat p β c z i j).toLaurent) *
          aplusVec p β c i := by
  have hzj : MemAplus p (z * aplusVec p β c j) :=
    memAplus_mul p hz (aplusVec_memV p β c j).1
  conv_lhs => rw [← (curveBasis p β c).sum_repr (z * aplusVec p β c j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (coeffLP p (z * aplusVec p β c j) i) • curveBasis p β c i = _
  rw [Algebra.smul_def, curveBasis_apply]
  have hmerge : algebraMap (LPoly Fq) (CurveAlg p β c) ((mulMat p β c z i j).toLaurent) *
      algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T (shiftOf i : ℤ)) =
      algebraMap (LPoly Fq) (CurveAlg p β c) (coeffLP p (z * aplusVec p β c j) i) := by
    rw [← map_mul, mul_comm ((mulMat p β c z i j).toLaurent), mulMat, toLaurent_lpToShiftedPoly]
    intro m hm
    have h := hzj i m hm
    by_cases hi0 : i.val = 0
    · simp [shiftOf, hi0, h.1]
    · simp [shiftOf, hi0, h.2 hi0]
  change _ = algebraMap _ _ _ * (algebraMap _ _ (LaurentPolynomial.T (shiftOf i : ℤ)) * yGen p β c ^ i.val)
  rw [← mul_assoc, hmerge]

private lemma mulMat_entry_deg {β c : Fq} {D : ℕ} {z : CurveAlg p β c} (hz : MemV p D z)
    (i j : Fin p) (hnz : mulMat p β c z i j ≠ 0) :
    p * (mulMat p β c z i j).natDegree + (p * shiftOf i + i.val) ≤
      D + (p * shiftOf j + j.val) := by
  have hmem : MemV p (D + (p * shiftOf j + j.val)) (z * aplusVec p β c j) :=
    mul_memV p hz (aplusVec_memV p β c j)
  set n := (mulMat p β c z i j).natDegree
  have hlc : (mulMat p β c z i j).coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnz
  rw [mulMat, coeff_lpToShiftedPoly] at hlc
  have hle : p * (shiftOf i + n) + i.val ≤ D + (p * shiftOf j + j.val) := by
    exact_mod_cast hmem.2 i ((shiftOf i + n : ℕ) : ℤ) hlc
  linarith

private lemma mulMat_det_natDegree_le {β c : Fq} {D : ℕ} {z : CurveAlg p β c}
    (hz : MemV p D z) :
    (mulMat p β c z).det.natDegree ≤ D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  by_cases h0 : (Equiv.Perm.sign σ • ∏ j : Fin p, mulMat p β c z (σ j) j) = 0
  · simp [h0]
  · have hsign : (Equiv.Perm.sign σ • ∏ j : Fin p, mulMat p β c z (σ j) j).natDegree ≤
        (∏ j : Fin p, mulMat p β c z (σ j) j).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    refine hsign.trans ?_
    have hprod_nz : (∏ j : Fin p, mulMat p β c z (σ j) j) ≠ 0 := fun hp0 => by
      simp [hp0] at h0
    have hall_nz : ∀ j : Fin p, mulMat p β c z (σ j) j ≠ 0 := fun j hj =>
      hprod_nz (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hdeg_prod : (∏ j : Fin p, mulMat p β c z (σ j) j).natDegree =
        ∑ j : Fin p, (mulMat p β c z (σ j) j).natDegree :=
      Polynomial.natDegree_prod _ _ fun j _ => hall_nz j
    rw [hdeg_prod]
    have hsum : ∑ j : Fin p,
        (p * (mulMat p β c z (σ j) j).natDegree + (p * shiftOf (σ j) + (σ j).val)) ≤
        ∑ j : Fin p, (D + (p * shiftOf j + j.val)) :=
      Finset.sum_le_sum fun j _ => mulMat_entry_deg p hz (σ j) j (hall_nz j)
    have hbij : ∑ j : Fin p, (p * shiftOf (σ j) + (σ j).val) =
        ∑ j : Fin p, (p * shiftOf j + j.val) :=
      Equiv.sum_comp σ (fun j => p * shiftOf j + j.val)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbij, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hp_pos : 0 < p := hp.out.pos
    exact Nat.le_of_mul_le_mul_left (by omega) hp_pos

private lemma mulMat_det_ne_zero {β c : Fq} {z : CurveAlg p β c}
    (hz : MemAplus p z) (hnz : z ≠ 0) :
    (mulMat p β c z).det ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp.out.pos⟩⟩
  intro hdet
  let K := FractionRing Fq[X]
  let MK : Matrix (Fin p) (Fin p) K := (mulMat p β c z).map (algebraMap Fq[X] K)
  have hdetK : MK.det = 0 := by
    have h := RingHom.map_det (algebraMap Fq[X] K) (mulMat p β c z); rw [hdet, map_zero] at h; exact h.symm
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetK with ⟨v, hv_ne, hv0⟩
  have hden : ∀ j : Fin p, ∃ (num : Fq[X]) (den : nonZeroDivisors Fq[X]),
      v j = IsLocalization.mk' K num den := fun j => by
    rcases IsLocalization.surj (nonZeroDivisors Fq[X]) (v j) with ⟨ab, hab⟩
    rcases ab with ⟨a, b⟩
    exact ⟨a, b, (IsLocalization.mk'_eq_iff_eq_mul.mpr hab.symm).symm⟩
  choose num den hvd using hden
  let D : Fq[X] := ∏ j : Fin p, (den j).1
  have hD_nz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    mem_nonZeroDivisors_iff_ne_zero.mp (den j).2
  let g : Fin p → Fq[X] := fun j => num j * ∏ l ∈ Finset.univ.erase j, (den l).1
  have hg_eq : ∀ j : Fin p, algebraMap Fq[X] K (g j) = algebraMap Fq[X] K D * v j := fun j => by
    have hDsplit : D = (den j).1 * ∏ l ∈ Finset.univ.erase j, (den l).1 := by
      exact (Finset.mul_prod_erase Finset.univ (fun l => (den l).1) (Finset.mem_univ j)).symm
    simp only [g, hvd j, hDsplit, map_mul]
    rw [mul_comm (algebraMap Fq[X] K (den j).1), mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left, mul_comm]
  have hg_ne : ∃ j : Fin p, g j ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv_ne; ext j
    have h0 : algebraMap Fq[X] K D * v j = 0 := by rw [← hg_eq j, hall j, map_zero]
    have hD_K : algebraMap Fq[X] K D ≠ 0 := fun h =>
      hD_nz (IsFractionRing.injective Fq[X] K (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp h0).resolve_left hD_K
  have hmul_zero : ∀ i : Fin p, ∑ j : Fin p, mulMat p β c z i j * g j = 0 := fun i => by
    apply IsFractionRing.injective Fq[X] K
    simp only [map_sum, map_mul, map_zero, hg_eq]
    have : ∑ j : Fin p, algebraMap Fq[X] K (mulMat p β c z i j) *
        (algebraMap Fq[X] K D * v j) =
        algebraMap Fq[X] K D * (MK.mulVec v i) := by
      simp only [Matrix.mulVec, dotProduct, MK, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hv0, Pi.zero_apply, mul_zero]
  let W : CurveAlg p β c :=
    ∑ j : Fin p,
      algebraMap (LPoly Fq) (CurveAlg p β c) ((g j).toLaurent) * aplusVec p β c j
  have hW_aplus : MemAplus p W := by
    intro e m hm
    have hco : coeffLP p W e =
        LaurentPolynomial.T (shiftOf e : ℤ) * (g e).toLaurent := by
      simp only [W, coeffLP, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single e]
      · unfold aplusVec phi
        rw [← mul_assoc, ← map_mul, mul_comm _ (LaurentPolynomial.T _)]
        change coeffLP p _ e = _
        rw [coeffLP_smul_basis, if_pos rfl]
      · intro j _ hje
        unfold aplusVec phi
        rw [← mul_assoc, ← map_mul]
        change coeffLP p _ e = _
        rw [coeffLP_smul_basis, if_neg hje.symm]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hco, lp_coeff_T_mul] at hm
    have hnn : 0 ≤ m - (shiftOf e : ℤ) := by
      by_contra hlt; push Not at hlt
      exact hm (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨n, hn⟩; change (n : ℤ) = m - (shiftOf e : ℤ) at hn; omega))
    refine ⟨by omega, fun he => by simp [shiftOf, he] at hnn; omega⟩
  have hW_nz : W ≠ 0 := by
    rcases hg_ne with ⟨j₀, hj₀⟩
    intro hW0
    have hco : coeffLP p W j₀ = 0 := by simp [hW0, coeffLP]
    have hco2 : coeffLP p W j₀ =
        LaurentPolynomial.T (shiftOf j₀ : ℤ) * (g j₀).toLaurent := by
      simp only [W, coeffLP, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single j₀]
      · unfold aplusVec phi
        rw [← mul_assoc, ← map_mul, mul_comm _ (LaurentPolynomial.T _)]
        change coeffLP p _ j₀ = _
        rw [coeffLP_smul_basis, if_pos rfl]
      · intro j _ hje
        unfold aplusVec phi
        rw [← mul_assoc, ← map_mul]
        change coeffLP p _ j₀ = _
        rw [coeffLP_smul_basis, if_neg hje.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hco2] at hco
    have htl : (g j₀).toLaurent = 0 := by
      have := congrArg (LaurentPolynomial.T (-(shiftOf j₀ : ℤ)) * ·) hco
      simpa [← mul_assoc, ← LaurentPolynomial.T_add] using this
    exact hj₀ (Polynomial.toLaurent_injective (by simpa using htl))
  have hzW : z * W = 0 := by
    simp only [W, Finset.mul_sum]
    have hstep : ∀ j : Fin p,
        z * (algebraMap (LPoly Fq) (CurveAlg p β c) ((g j).toLaurent) * aplusVec p β c j) =
        ∑ i : Fin p,
          algebraMap (LPoly Fq) (CurveAlg p β c)
            ((mulMat p β c z i j * g j).toLaurent) * aplusVec p β c i := fun j => by
      rw [← mul_assoc, mul_comm z, mul_assoc, mulMat_spec p hz j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul, mul_comm ((g j).toLaurent), ← Polynomial.toLaurent.map_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← map_sum Polynomial.toLaurent, hmul_zero i,
      map_zero, map_zero, zero_mul]
  exact aplus_mul_ne_zero p hz hnz hW_aplus hW_nz hzW

/-! Vanishing of `mulMat Θ` modulo `(X - C x₀)^r` at every `Fq`-rational point -/

private lemma poly_eq_zero_of_unit_diff_roots {S : Type*} [CommRing S] :
    ∀ (m : ℕ) (Q : S[X]) (pts : Fin m → S),
      Q.degree < (m : WithBot ℕ) →
      (∀ t : Fin m, Q.eval (pts t) = 0) →
      (∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → IsUnit (pts t₁ - pts t₂)) →
      Q = 0
  | 0, Q, _, hdeg, _, _ => Polynomial.degree_eq_bot.mp ((by cases hd : Q.degree with | bot => rfl | coe k => rw [hd] at hdeg; exact absurd hdeg (by simp)))
  | m + 1, Q, pts, hdeg, heval, hunit => by
    have hdvd : X - C (pts 0) ∣ Q := Polynomial.dvd_iff_isRoot.mpr (heval 0)
    rcases hdvd with ⟨Q₁, hQ₁⟩
    suffices hQ₁0 : Q₁ = 0 by rw [hQ₁, hQ₁0, mul_zero]
    refine poly_eq_zero_of_unit_diff_roots m Q₁ (fun t => pts t.succ) ?_ ?_ ?_
    · by_cases hQ0 : Q₁ = 0
      · simp [hQ0]
      · have hmon : (X - C (pts 0) : S[X]).Monic := Polynomial.monic_X_sub_C (pts 0)
        have hdegQ : Q.degree = (X - C (pts 0) : S[X]).degree + Q₁.degree := by
          rw [hQ₁]; exact Polynomial.degree_mul' (by
            rw [hmon.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)
        have : Nontrivial S := ⟨⟨Q₁.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hQ0⟩⟩
        rw [hdegQ, Polynomial.degree_X_sub_C] at hdeg
        cases hd : Q₁.degree with
        | bot => exact absurd (Polynomial.degree_eq_bot.mp hd) hQ0
        | coe k =>
          rw [hd] at hdeg
          have hdeg' : ((1 + k : ℕ) : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
            rwa [Nat.cast_add, Nat.cast_one]
          have hk : 1 + k < m + 1 := WithBot.coe_lt_coe.mp hdeg'
          have hkm : k < m := by omega
          exact WithBot.coe_lt_coe.mpr hkm
    · intro t
      have h0 := heval t.succ
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases hunit t.succ 0 (Fin.succ_ne_zero t) with ⟨u, hu⟩
      rw [← hu] at h0
      have := congrArg ((↑u⁻¹ : S) * ·) h0
      simpa [← mul_assoc] using this
    · intro t₁ t₂ hne
      exact hunit t₁.succ t₂.succ (Fin.succ_inj.not.mpr hne)

private lemma artin_schreier_lift {S : Type*} [CommRing S] [CharP S p]
    (u g : S) {r : ℕ} (hu : u ^ r = 0) (y₀ : S) (hy₀ : ∃ s : S, y₀ ^ p - y₀ - g = u * s) :
    ∃ y : S, y ^ p - y = g ∧ ∃ t : S, y - y₀ = u * t := by
  suffices hstep : ∀ n : ℕ, ∃ y : S,
      (∃ s : S, y ^ p - y - g = u ^ (n + 1) * s) ∧ (∃ t : S, y - y₀ = u * t) by
    rcases hstep r with ⟨y, ⟨s, hs⟩, ht⟩
    refine ⟨y, ?_, ht⟩
    rw [pow_succ, hu, zero_mul, zero_mul] at hs
    exact sub_eq_zero.mp hs
  intro n
  induction n with
  | zero =>
    rcases hy₀ with ⟨s, hs⟩
    exact ⟨y₀, ⟨s, by simpa using hs⟩, ⟨0, by simp⟩⟩
  | succ n ih =>
    rcases ih with ⟨y, ⟨s, hs⟩, ⟨t, ht⟩⟩
    set δ := y ^ p - y - g
    refine ⟨y + δ, ?_, ?_⟩
    · have hp2 : 2 ≤ p := hp.out.two_le
      have hcalc : (y + δ) ^ p - (y + δ) - g = δ ^ p := by
        rw [add_pow_char]
        dsimp [δ]; ring
      rw [hcalc, hs, mul_pow, ← pow_mul]
      have hge : n + 2 ≤ (n + 1) * p := by nlinarith
      refine ⟨u ^ ((n + 1) * p - (n + 2)) * s ^ p, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
    · refine ⟨t + u ^ n * s, ?_⟩
      have : y + δ - y₀ = (y - y₀) + δ := by ring
      rw [this, ht, hs, pow_succ']; ring

private noncomputable def evalPt {β c : Fq} (x₀ y₀ : Fq) (hx₀ : x₀ ≠ 0)
    (hy₀ : y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹) : CurveAlg p β c →+* Fq := by
  let lpHom : LPoly Fq →+* Fq := AddMonoidAlgebra.liftNCRingHom (RingHom.id Fq)
    ((Units.coeHom Fq).comp (zpowersHom Fqˣ (Units.mk0 x₀ hx₀))) (fun _ _ => Commute.all _ _)
  refine AdjoinRoot.lift lpHom y₀ ?_
  unfold curveRel
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  have hT1 : lpHom (LaurentPolynomial.T 1) = x₀ := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : Fq)) = x₀
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hTm1 : lpHom (LaurentPolynomial.T (-1)) = x₀⁻¹ := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (-1 : ℤ) (1 : Fq)) = x₀⁻¹
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hC : ∀ s : Fq, lpHom (LaurentPolynomial.C s) = s := fun s => by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) s) = s
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  rw [map_add, map_add, map_mul, hT1, hTm1, hC, hC, hy₀, sub_self]

private lemma mulMat_dvd_at_point [Fintype Fq] [CharP Fq p] {β c : Fq} {k M₂ : ℕ}
    (hcard : Fintype.card Fq = p ^ (2 * k))
    {w : ℕ → CurveAlg p β c}
    (hΘA : MemAplus p (∑ d ∈ degSet p M₂,
      w d ^ (p ^ k) * phiDeg p β c d ^ (p ^ k * p ^ k)))
    (hrel : ∑ d ∈ degSet p M₂, w d ^ (p ^ k) * phiDeg p β c d = 0)
    {x₀ y₀ : Fq} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)
    (i j : Fin p) :
    let r := p ^ k
    let q := r * r
    let Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
    (X - C x₀) ^ r ∣ mulMat p β c Θ i j := by
  intro r q Θ
  have hr_pos : 0 < r := Nat.pow_pos hp.out.pos
  let I : Ideal Fq[X] := Ideal.span {(X - C x₀) ^ r}
  let Sr := Fq[X] ⧸ I
  let mk : Fq[X] →+* Sr := Ideal.Quotient.mk I
  let cHom : Fq →+* Sr := mk.comp C
  have : CharP Sr p := by
    constructor
    intro n
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      refine ⟨fun _ => ⟨m, rfl⟩, fun _ => ?_⟩
      rw [Nat.cast_mul, show (p : Sr) = cHom (p : Fq) from map_natCast cHom p, CharP.cast_eq_zero, map_zero, zero_mul]
    · refine ⟨fun h0 => ?_, fun h => absurd h hdvd⟩
      have hne : (n : Fq) ≠ 0 := fun h => hdvd ((CharP.cast_eq_zero_iff Fq p n).mp h)
      have hcn : mk (C (n : Fq)) = 0 := by have : (n : Sr) = cHom (n : Fq) := map_natCast cHom n; rwa [this] at h0
      have hdvdP : (X - C x₀) ^ r ∣ C (n : Fq) := Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hcn)
      have hdeg := Polynomial.natDegree_le_of_dvd hdvdP (Polynomial.C_ne_zero.mpr hne)
      rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
        mul_one] at hdeg
      omega
  let u : Sr := mk (X - C x₀)
  have hu_pow : u ^ r = 0 := by
    dsimp [u]
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hu_nil : IsNilpotent u := ⟨r, hu_pow⟩
  have hx_eq : mk X = cHom x₀ + u := by
    simp only [cHom, RingHom.coe_comp, Function.comp_apply, u, ← map_add, add_sub_cancel]
  have hx_unit : IsUnit (mk X) := by
    rw [hx_eq]
    have hc_unit : IsUnit (cHom x₀) := (IsUnit.mk0 x₀ hx₀).map cHom
    rcases hc_unit with ⟨uc, huc⟩
    rw [← huc, add_comm]
    have hnil2 : IsNilpotent (u * (↑uc⁻¹ : Sr)) := by
      rcases hu_nil with ⟨m, hm⟩; exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩
    have hrew : u + (↑uc : Sr) = (1 + u * (↑uc⁻¹ : Sr)) * (↑uc : Sr) := by
      rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_comm]
    rw [hrew]; exact hnil2.isUnit_one_add.mul uc.isUnit
  rcases hx_unit with ⟨uX, huX⟩
  let lpSr : LPoly Fq →+* Sr := AddMonoidAlgebra.liftNCRingHom cHom
    ((Units.coeHom Sr).comp (zpowersHom Srˣ uX)) (fun _ _ => .all _ _)
  have hlpSr_C : ∀ s : Fq, lpSr (LaurentPolynomial.C s) = cHom s := fun s => by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) s) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hlpSr_T1 : lpSr (LaurentPolynomial.T 1) = mk X := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : Fq)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp [huX]
  have hlpSr_Tm1 : lpSr (LaurentPolynomial.T (-1)) = (↑uX⁻¹ : Sr) := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (-1 : ℤ) (1 : Fq)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hlpSr_poly : ∀ f : Fq[X], lpSr f.toLaurent = mk f := fun f => by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
    | monomial n s =>
      rw [Polynomial.toLaurent_C_mul_T, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, hlpSr_C, map_mul]
      congr 1
      have hTn : LaurentPolynomial.T (n : ℤ) = (LaurentPolynomial.T 1 : LPoly Fq) ^ n := by
        induction n with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ n ih =>
          rw [pow_succ, ← ih, ← LaurentPolynomial.T_add]; push_cast; rfl
      rw [hTn, map_pow, hlpSr_T1, map_pow]
  have hlpSr_mod : ∀ f : LPoly Fq, ∃ s : Sr,
      lpSr f - cHom (evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c) f)) = u * s := by
    have hinv_mod : ∃ s : Sr, (↑uX⁻¹ : Sr) - cHom x₀⁻¹ = u * s := by
      refine ⟨-(↑uX⁻¹ : Sr) * cHom x₀⁻¹, ?_⟩
      have h1 : (↑uX : Sr) * (↑uX⁻¹ : Sr) = 1 := Units.mul_inv uX
      have h2 : (↑uX : Sr) = cHom x₀ + u := by rw [huX, hx_eq]
      have h3 : cHom x₀ * cHom x₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx₀, map_one]
      calc (↑uX⁻¹ : Sr) - cHom x₀⁻¹
          = (↑uX⁻¹ : Sr) * (cHom x₀ * cHom x₀⁻¹) - ((↑uX : Sr) * (↑uX⁻¹ : Sr)) * cHom x₀⁻¹ := by
              rw [h3, mul_one, h1, one_mul]
        _ = u * (-(↑uX⁻¹ : Sr) * cHom x₀⁻¹) := by rw [h2]; ring
    have hev_T : ∀ m : ℤ, evalPt p x₀ y₀ hx₀ hy₀
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m)) = x₀ ^ m := fun m => by
      unfold evalPt
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ m (1 : Fq)).trans (by simp)
    have hev_C : ∀ s : Fq, evalPt p x₀ y₀ hx₀ hy₀
        (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s)) = s := fun s => by
      unfold evalPt
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) s).trans (by simp)
    intro f
    refine AddMonoidAlgebra.induction_linear f ⟨0, by simp⟩
      (fun f₁ f₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ =>
        ⟨s₁ + s₂, by simp only [map_add]; linear_combination hs₁ + hs₂⟩)
      fun m s => ?_
    have hsingle : (AddMonoidAlgebra.single m s : LPoly Fq) =
        LaurentPolynomial.C s * LaurentPolynomial.T m :=
      LaurentPolynomial.single_eq_C_mul_T s m
    have hTm : ∃ st : Sr,
        lpSr (LaurentPolynomial.T m) -
          cHom (evalPt p x₀ y₀ hx₀ hy₀
            (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m))) = u * st := by
      have hpos : ∀ n : ℕ, ∃ st : Sr,
          lpSr (LaurentPolynomial.T (n : ℤ)) - cHom (x₀ ^ n) = u * st := fun n => by
        induction n with
        | zero => exact ⟨0, by simp [LaurentPolynomial.T_zero]⟩
        | succ n ihn =>
          rcases ihn with ⟨st, hst⟩
          have hsp : (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : LPoly Fq) =
              LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T 1 := by
            rw [← LaurentPolynomial.T_add]; push_cast; rfl
          rw [hsp, map_mul, hlpSr_T1, hx_eq, pow_succ, map_mul]
          refine ⟨st * (cHom x₀ + u) + cHom (x₀ ^ n), ?_⟩
          linear_combination hst * (cHom x₀ + u)
      have hneg : ∀ n : ℕ, ∃ st : Sr,
          lpSr (LaurentPolynomial.T (-(n : ℤ))) - cHom ((x₀⁻¹) ^ n) = u * st := fun n => by
        induction n with
        | zero => exact ⟨0, by simp [LaurentPolynomial.T_zero]⟩
        | succ n ihn =>
          rcases ihn with ⟨st, hst⟩
          rcases hinv_mod with ⟨si, hsi⟩
          have hsp : (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) : LPoly Fq) =
              LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (-1) := by
            rw [← LaurentPolynomial.T_add]; push_cast; ring
          rw [hsp, map_mul, hlpSr_Tm1, pow_succ, map_mul]
          refine ⟨st * (↑uX⁻¹ : Sr) + cHom ((x₀⁻¹) ^ n) * si, ?_⟩
          linear_combination hst * (↑uX⁻¹ : Sr) + cHom ((x₀⁻¹) ^ n) * hsi
      cases m with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, hev_T, zpow_natCast]; exact hpos n
      | negSucc n =>
        have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        rw [hns, hev_T, zpow_neg, zpow_natCast, ← inv_pow]; exact hneg (n + 1)
    rcases hTm with ⟨st, hst⟩
    refine ⟨cHom s * st, ?_⟩
    rw [hsingle, map_mul, hlpSr_C, map_mul, map_mul, map_mul, hev_C]
    linear_combination cHom s * hst
  set gSr : Sr := lpSr (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
    LaurentPolynomial.C c * LaurentPolynomial.T (-1))
  have hgSr_mod : ∃ sg : Sr, gSr - cHom (x₀ + β + c * x₀⁻¹) = u * sg := by
    have hev : evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c)
        (LaurentPolynomial.T 1 + LaurentPolynomial.C β +
          LaurentPolynomial.C c * LaurentPolynomial.T (-1))) = x₀ + β + c * x₀⁻¹ := by
      have hT : ∀ m : ℤ, evalPt p x₀ y₀ hx₀ hy₀
          (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.T m)) = x₀ ^ m := fun m => by
        unfold evalPt; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ m (1 : Fq)).trans (by simp)
      have hC : ∀ s : Fq, evalPt p x₀ y₀ hx₀ hy₀
          (algebraMap (LPoly Fq) (CurveAlg p β c) (LaurentPolynomial.C s)) = s := fun s => by
        unfold evalPt; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) s).trans (by simp)
      simp only [map_add, map_mul, hT, hC, zpow_one, zpow_neg_one]
    rw [← hev]
    exact hlpSr_mod _
  have hyt_ex : ∀ t : Fin p, ∃ yt : Sr,
      yt ^ p - yt = gSr ∧ ∃ st : Sr, yt - cHom (y₀ + (t.val : Fq)) = u * st := fun t => by
    have hyt0 : (y₀ + (t.val : Fq)) ^ p - (y₀ + (t.val : Fq)) = x₀ + β + c * x₀⁻¹ := by
      have htf : (t.val : Fq) ^ p = (t.val : Fq) := (by rw [← map_natCast (ZMod.castHom (dvd_refl p) Fq), ← map_pow, ZMod.pow_card])
      rw [add_pow_char, htf]
      linear_combination hy₀
    rcases hgSr_mod with ⟨sg, hsg⟩
    refine artin_schreier_lift p u gSr hu_pow (cHom (y₀ + (t.val : Fq))) ⟨-sg, ?_⟩
    have : cHom (y₀ + (t.val : Fq)) ^ p - cHom (y₀ + (t.val : Fq)) = cHom (x₀ + β + c * x₀⁻¹) := by
      rw [← map_pow, ← map_sub, hyt0]
    rw [this]; linear_combination -hsg
  choose yt hyt_eq hyt_mod using hyt_ex
  have hyt_Theta : ∀ t : Fin p, ∃ ev : CurveAlg p β c →+* Sr,
      (∀ f : LPoly Fq, ev (algebraMap (LPoly Fq) (CurveAlg p β c) f) = lpSr f) ∧
      ev (yGen p β c) = yt t ∧ ev Θ = 0 := fun t => by
    let y_t : Fq := y₀ + (t.val : Fq)
    have hyt_fq : y_t ^ p - y_t = x₀ + β + c * x₀⁻¹ := by
      dsimp [y_t]
      have htf : (t.val : Fq) ^ p = (t.val : Fq) := (by rw [← map_natCast (ZMod.castHom (dvd_refl p) Fq), ← map_pow, ZMod.pow_card])
      rw [add_pow_char, htf]; linear_combination hy₀
    let ev : CurveAlg p β c →+* Sr := AdjoinRoot.lift lpSr (yt t) (by
      unfold curveRel
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      change (yt t) ^ p - yt t - gSr = 0
      rw [hyt_eq t, sub_self])
    have hev_of : ∀ f : LPoly Fq, ev (algebraMap (LPoly Fq) (CurveAlg p β c) f) = lpSr f :=
      fun f => AdjoinRoot.lift_of _
    have hev_y : ev (yGen p β c) = yt t := AdjoinRoot.lift_root _
    have hev_mod : ∀ z : CurveAlg p β c, ∃ sz : Sr,
        ev z - cHom (evalPt p x₀ y_t hx₀ hyt_fq z) = u * sz := fun z => by
      have hsame_lp : ∀ f : LPoly Fq,
          evalPt p x₀ y_t hx₀ hyt_fq (algebraMap (LPoly Fq) (CurveAlg p β c) f) =
          evalPt p x₀ y₀ hx₀ hy₀ (algebraMap (LPoly Fq) (CurveAlg p β c) f) := fun f => by
        simp [evalPt, AdjoinRoot.lift_of]
      have hy_pow : ∀ n : ℕ, ∃ sn : Sr, (yt t) ^ n - cHom (y_t ^ n) = u * sn := fun n => by
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ihn =>
          rcases ihn with ⟨sn, hsn⟩
          rcases hyt_mod t with ⟨st, hst⟩
          refine ⟨sn * yt t + cHom (y_t ^ n) * st, ?_⟩
          rw [pow_succ, pow_succ, map_mul]
          linear_combination hsn * yt t + cHom (y_t ^ n) * hst
      rw [← (curveBasis p β c).sum_repr z]
      have hsum_mod : ∀ s : Finset (Fin p), ∃ ss : Sr,
          ev (∑ e ∈ s, (coeffLP p z e) • curveBasis p β c e) -
          cHom (evalPt p x₀ y_t hx₀ hyt_fq (∑ e ∈ s, (coeffLP p z e) • curveBasis p β c e)) =
          u * ss := fun s => by
        refine Finset.induction_on s ⟨0, by simp⟩ fun e s' hes ih => ?_
        rcases ih with ⟨ss, hss⟩
        rcases hlpSr_mod (coeffLP p z e) with ⟨sl, hsl⟩
        rcases hy_pow e.val with ⟨sy, hsy⟩
        rw [← hsame_lp] at hsl
        have hey : evalPt p x₀ y_t hx₀ hyt_fq (yGen p β c) = y_t := by unfold evalPt yGen; exact AdjoinRoot.lift_root _
        set a0 : Fq := evalPt p x₀ y_t hx₀ hyt_fq (algebraMap _ _ (coeffLP p z e))
        have hL : ev (∑ x ∈ insert e s', (coeffLP p z x) • curveBasis p β c x) =
            lpSr (coeffLP p z e) * (yt t) ^ e.val +
              ev (∑ x ∈ s', (coeffLP p z x) • curveBasis p β c x) := by
          rw [Finset.sum_insert hes, map_add, Algebra.smul_def, curveBasis_apply, map_mul,
            hev_of, map_pow, hev_y]
        have hR : cHom (evalPt p x₀ y_t hx₀ hyt_fq
            (∑ x ∈ insert e s', (coeffLP p z x) • curveBasis p β c x)) =
            cHom a0 * cHom (y_t ^ e.val) +
              cHom (evalPt p x₀ y_t hx₀ hyt_fq
                (∑ x ∈ s', (coeffLP p z x) • curveBasis p β c x)) := by
          rw [Finset.sum_insert hes, map_add, map_add, Algebra.smul_def, curveBasis_apply,
            map_mul (evalPt p x₀ y_t hx₀ hyt_fq), map_mul cHom,
            map_pow (evalPt p x₀ y_t hx₀ hyt_fq), hey]
        rw [hL, hR]
        exact ⟨sl * (yt t) ^ e.val + cHom a0 * sy + ss,
          by linear_combination hsl * (yt t) ^ e.val + cHom a0 * hsy + hss⟩
      exact hsum_mod Finset.univ
    have hev_r : ∀ z : CurveAlg p β c,
        ev (z ^ r) = cHom (evalPt p x₀ y_t hx₀ hyt_fq z ^ r) := fun z => by
      rcases hev_mod z with ⟨sz, hsz⟩
      have h1 : ev z = cHom (evalPt p x₀ y_t hx₀ hyt_fq z) + u * sz := eq_add_of_sub_eq' hsz
      rw [map_pow, h1, add_pow_char_pow p k, mul_pow, hu_pow, zero_mul, add_zero, map_pow]
    have hev_q : ∀ z : CurveAlg p β c,
        ev (z ^ q) = cHom (evalPt p x₀ y_t hx₀ hyt_fq z) := fun z => by
      have hqq : z ^ q = (z ^ r) ^ r := by dsimp [q]; rw [pow_mul]
      rw [hqq, map_pow, hev_r z, ← map_pow, ← pow_mul]
      have hcq : r * r = Fintype.card Fq := by
        rw [hcard]; dsimp [r]; rw [← pow_add, ← two_mul]
      rw [hcq, FiniteField.pow_card]
    refine ⟨ev, hev_of, hev_y, ?_⟩
    dsimp [Θ]
    rw [map_sum]
    have hsum : ∑ d ∈ degSet p M₂, ev (w d ^ r * phiDeg p β c d ^ q) =
        cHom (evalPt p x₀ y_t hx₀ hyt_fq (∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, hev_r (w d), hev_q (phiDeg p β c d), ← map_mul cHom, map_mul (evalPt p x₀ y_t hx₀ hyt_fq), map_pow (evalPt p x₀ y_t hx₀ hyt_fq)]
    rw [hsum, hrel, map_zero, map_zero]
  let Q : Sr[X] := ∑ e : Fin p,
    C (mk (mulMat p β c Θ e j) * (↑uX : Sr) ^ shiftOf e) * X ^ e.val
  have hQ_deg : Q.degree < (p : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun e _ =>
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr e.isLt))
  have hQ_eval : ∀ t : Fin p, Q.eval (yt t) = 0 := fun t => by
    rcases hyt_Theta t with ⟨ev, hev_of, hev_y, hev_Θ⟩
    have h0 : ev (Θ * aplusVec p β c j) = 0 := by rw [map_mul, hev_Θ, zero_mul]
    rw [mulMat_spec p hΘA j, map_sum] at h0
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold aplusVec phi
    rw [map_mul, map_mul, hev_of, hlpSr_poly, map_pow, hev_y, hev_of, ← mul_assoc]
    congr 2
    by_cases he0 : e.val = 0
    · have hs : shiftOf e = 0 := if_pos he0
      rw [hs]; simp [LaurentPolynomial.T_zero]
    · have hs : shiftOf e = 1 := if_neg he0
      rw [hs]; simp [hlpSr_T1, huX]
  have hQ_unit : ∀ t₁ t₂ : Fin p, t₁ ≠ t₂ → IsUnit (yt t₁ - yt t₂) := fun t₁ t₂ hne => by
    rcases hyt_mod t₁ with ⟨s₁, hs₁⟩
    rcases hyt_mod t₂ with ⟨s₂, hs₂⟩
    have hdiff : yt t₁ - yt t₂ =
        cHom ((t₁.val : Fq) - (t₂.val : Fq)) + u * (s₁ - s₂) := by
      have h1 : cHom (y₀ + (t₁.val : Fq)) - cHom (y₀ + (t₂.val : Fq)) =
          cHom ((t₁.val : Fq) - (t₂.val : Fq)) := by
        rw [← map_sub]; congr 1; ring
      linear_combination hs₁ - hs₂ + h1
    rw [hdiff]
    have hnz_fq : (t₁.val : Fq) - (t₂.val : Fq) ≠ 0 := by
      intro hsub
      have heq := sub_eq_zero.mp hsub
      have h1 : (t₁.val : ZMod p) = (t₂.val : ZMod p) := by
        have hinj := RingHom.injective (ZMod.castHom (dvd_refl p) Fq)
        apply hinj; simpa using heq
      have h2 : t₁.val = t₂.val := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt t₁.isLt, ZMod.val_natCast_of_lt t₂.isLt] at this
      exact hne (Fin.ext h2)
    have hcu : IsUnit (cHom ((t₁.val : Fq) - (t₂.val : Fq))) :=
      (IsUnit.mk0 _ hnz_fq).map cHom
    rcases hcu with ⟨uc, huc⟩
    rcases hu_nil with ⟨m, hm⟩
    have hnil2 : IsNilpotent (u * (s₁ - s₂) * (↑uc⁻¹ : Sr)) := ⟨m, by rw [mul_pow, mul_pow, hm, zero_mul, zero_mul]⟩
    have hrew : (↑uc : Sr) + u * (s₁ - s₂) = (1 + u * (s₁ - s₂) * (↑uc⁻¹ : Sr)) * (↑uc : Sr) := by
      rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [← huc, hrew]; exact hnil2.isUnit_one_add.mul uc.isUnit
  have hQ0 : Q = 0 := poly_eq_zero_of_unit_diff_roots p Q yt hQ_deg hQ_eval hQ_unit
  have hci : Q.coeff i.val = 0 := by rw [hQ0, Polynomial.coeff_zero]
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hci
  rw [Finset.sum_eq_single i (fun e _ hei => if_neg (Fin.val_injective.ne hei.symm))
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at hci
  have hmat_zero : mk (mulMat p β c Θ i j) = 0 := by
    have hu_pow_inv : ((↑uX : Sr) ^ shiftOf i) * ((↑uX⁻¹ : Sr) ^ shiftOf i) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have := congrArg (· * ((↑uX⁻¹ : Sr) ^ shiftOf i)) hci
    simp only [mul_assoc, hu_pow_inv, mul_one, zero_mul] at this
    exact this
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmat_zero)

private lemma artin_schreier_kloosterman_upper [Fintype Fq] [CharP Fq p] (β c : Fq) {k : ℕ} (hk : 2 ≤ k) (hp3 : 3 ≤ p)
    (hcard : Fintype.card Fq = p ^ (2 * k)) :
    open scoped Classical in
    p * (Finset.univ.filter (fun x₀ : Fq =>
      x₀ ≠ 0 ∧ ∃ y₀ : Fq, y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)).card ≤
      p ^ (2 * k) + (3 * p + 1) * p ^ k := by
  classical
  rcases exists_bombieri_theta p β c hk hp3 hcard with ⟨w, _, hrel, hΘV, hΘnz⟩
  set r := p ^ k
  set q := r * r
  set M₁ := r - 1
  set M₂ := r + 3 * p
  set Θ := ∑ d ∈ degSet p M₂, w d ^ r * phiDeg p β c d ^ q
  set P := (mulMat p β c Θ).det
  have hP_nz : P ≠ 0 := mulMat_det_ne_zero p hΘV.1 hΘnz
  have hP_deg : P.natDegree ≤ r * M₁ + q * M₂ := mulMat_det_natDegree_le p hΘV
  set S₀ := Finset.univ.filter (fun x₀ : Fq =>
    x₀ ≠ 0 ∧ ∃ y₀ : Fq, y₀ ^ p - y₀ = x₀ + β + c * x₀⁻¹)
  have hdvd_pt : ∀ x₀ ∈ S₀, (X - C x₀) ^ (p * r) ∣ P := fun x₀ hx₀ => by
    rcases (Finset.mem_filter.mp hx₀).2 with ⟨hxnz, y₀, hy₀⟩
    dsimp [P]
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    have hprod_dvd : (∏ _j : Fin p, (X - C x₀) ^ r) ∣
        ∏ j : Fin p, mulMat p β c Θ (σ j) j :=
      Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
        mulMat_dvd_at_point p hcard hΘV.1 hrel hxnz hy₀ (σ j) j
    have hpow_eq : (∏ _j : Fin p, (X - C x₀) ^ r) = (X - C x₀) ^ (p * r) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hpow_eq] at hprod_dvd
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hprod_dvd
    · simpa [hs] using hprod_dvd.neg_right
  have hdvd_prod : (∏ x₀ ∈ S₀, (X - C x₀) ^ (p * r)) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun x₁ _ x₂ _ hne => ?_) hdvd_pt
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hne))).pow
  have hdeg_prod : (∏ x₀ ∈ S₀, (X - C x₀) ^ (p * r)).natDegree = S₀.card * (p * r) := by
    rw [Polynomial.natDegree_prod _ _ fun x₀ _ =>
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x₀)]
    simp [Polynomial.natDegree_pow]
  have hle := hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hdvd_prod hP_nz
  have hr_pos : 0 < r := Nat.pow_pos hp.out.pos
  have hmul_le : r * (p * S₀.card) ≤ r * (M₁ + r * M₂) := by
    have h1 : r * (p * S₀.card) = S₀.card * (p * r) := by ring
    have h2 : r * M₁ + q * M₂ = r * (M₁ + r * M₂) := by dsimp [q]; ring
    omega
  have hdiv : p * S₀.card ≤ M₁ + r * M₂ := Nat.le_of_mul_le_mul_left hmul_le hr_pos
  have hrhs : M₁ + r * M₂ ≤ p ^ (2 * k) + (3 * p + 1) * p ^ k := by
    have hqq : r * r = p ^ (2 * k) := by dsimp [r]; rw [← pow_add, ← two_mul]
    have h1 : r * M₂ = p ^ (2 * k) + 3 * p * r := by rw [← hqq]; dsimp [M₂]; ring
    have h2 : M₁ ≤ r := Nat.sub_le r 1
    have h3 : (3 * p + 1) * p ^ k = 3 * p * r + r := by dsimp [r]; ring
    omega
  exact hdiv.trans hrhs

end BombieriCurve

/-! Trace-exponential Kloosterman sums over `GaloisField p n` and Davenport-Hasse identity -/

private noncomputable def extKloosterman (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) : ℂ :=
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ∑ᶠ u : (GaloisField p n)ˣ,
    exponential p (Algebra.trace (ZMod p) (GaloisField p n)
      ((u : GaloisField p n) + algebraMap (ZMod p) (GaloisField p n) c *
        (u⁻¹ : (GaloisField p n)ˣ)))

private lemma norm_extKloosterman_even_le (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (c : ZMod p) {k : ℕ} (hk : 2 ≤ k) :
    ‖extKloosterman p (2 * k) c‖ ≤ 4 * (p : ℝ) ^ 2 * ((p : ℝ) ^ k) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  let Fq := GaloisField p (2 * k)
  have h2k : 2 * k ≠ 0 := by omega
  have : Finite Fq := Module.finite_of_finite (ZMod p)
  let : Fintype Fq := Fintype.ofFinite Fq
  have hcard : Fintype.card Fq = p ^ (2 * k) := by
    exact (Nat.card_eq_fintype_card (α := Fq)).symm.trans (GaloisField.card p (2 * k) h2k)
  have : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  let tr : Fq →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) Fq
  have htr_surj : Function.Surjective tr := Algebra.trace_surjective (ZMod p) Fq
  rcases htr_surj 1 with ⟨γ, hγ⟩
  have htr_frob : ∀ y : Fq, tr (y ^ p - y) = 0 := fun y => by
    rw [map_sub, sub_eq_zero]
    apply (algebraMap (ZMod p) Fq).injective
    have htp : ∀ z : Fq, algebraMap (ZMod p) Fq (tr z) = ∑ i ∈ Finset.range (2 * k), z ^ (p ^ i) := fun z => by
      have h1 := FiniteField.algebraMap_trace_eq_sum_pow (L := Fq) (K := ZMod p) z
      have hfr : Module.finrank (ZMod p) Fq = 2 * k := GaloisField.finrank p h2k
      rwa [hfr, Nat.card_zmod] at h1
    rw [htp (y ^ p), htp y]
    have hm_eq : 2 * k = (2 * k - 1) + 1 := by omega
    have hshift : ∑ i ∈ Finset.range (2 * k), (y ^ p) ^ (p ^ i) =
        ∑ i ∈ Finset.range (2 * k), y ^ (p ^ (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ']
    have hrng : Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) :=
      congrArg Finset.range hm_eq
    rw [hshift, hrng]
    conv_rhs => rw [Finset.sum_range_succ' (fun i => y ^ (p ^ i)), pow_zero, pow_one]
    conv_lhs => rw [Finset.sum_range_succ]
    have hypm : y ^ (p ^ ((2 * k - 1) + 1)) = y := by
      rw [← hm_eq, ← hcard]; exact FiniteField.pow_card y
    rw [hypm]
  let asMap : Fq →ₗ[ZMod p] Fq :=
    { toFun := fun y => y ^ p - y
      map_add' := fun x y => by rw [add_pow_char]; ring
      map_smul' := fun s x => by
        simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, ← map_pow, ZMod.pow_card]
        ring }
  have hker_card : Nat.card (LinearMap.ker asMap) = p := by
    have hker_eq : (LinearMap.ker asMap : Set Fq) =
        Set.range (algebraMap (ZMod p) Fq) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_ker, asMap, LinearMap.coe_mk, AddHom.coe_mk,
        Set.mem_range]
      constructor
      · intro hy
        have hroot : y ∈ (X ^ p - X : Fq[X]).roots := by
          rw [Polynomial.mem_roots (by
            have h1 : (X ^ p - X : Fq[X]).natDegree = p := by
              rw [natDegree_sub_eq_left_of_natDegree_lt]
              · exact natDegree_X_pow p
              · rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega
            intro h0; rw [h0, natDegree_zero] at h1; exact hp.out.ne_zero h1.symm)]
          simp [Polynomial.IsRoot, hy]
        let S : Finset Fq := Finset.univ.image (algebraMap (ZMod p) Fq)
        have hScard : S.card = p := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) Fq).injective,
            Finset.card_univ, ZMod.card]
        have hSsub : S.val ≤ (X ^ p - X : Fq[X]).roots := by
          rw [Multiset.le_iff_subset S.nodup]
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨s, _, rfl⟩
          rw [Polynomial.mem_roots (by
            intro h0
            have := congrArg Polynomial.natDegree h0
            rw [natDegree_sub_eq_left_of_natDegree_lt (by
              rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega),
              natDegree_X_pow, natDegree_zero] at this
            exact hp.out.ne_zero this)]
          simp [Polynomial.IsRoot, ← map_pow, ZMod.pow_card]
        have hdeg : (X ^ p - X : Fq[X]).roots.card ≤ p := by
          refine (Polynomial.card_roots' _).trans ?_
          rw [natDegree_sub_eq_left_of_natDegree_lt (by
            rw [natDegree_X_pow, natDegree_X]; have := hp.out.two_le; omega), natDegree_X_pow]
        have heq_m : S.val = (X ^ p - X : Fq[X]).roots :=
          Multiset.eq_of_le_of_card_le hSsub (by simpa [hScard] using hdeg)
        have hyS : y ∈ S := by change y ∈ S.val; rwa [heq_m]
        rcases Finset.mem_image.mp hyS with ⟨s, _, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        rw [← map_pow, ZMod.pow_card, sub_self]
    calc Nat.card (LinearMap.ker asMap)
        = Nat.card (Set.range (algebraMap (ZMod p) Fq)) := by rw [← hker_eq]; rfl
      _ = Nat.card (ZMod p) := Nat.card_range_of_injective (algebraMap (ZMod p) Fq).injective
      _ = p := Nat.card_zmod p
  have hhilb90 : ∀ z : Fq, (∃ y : Fq, y ^ p - y = z) ↔ tr z = 0 := by
    have hle : LinearMap.range asMap ≤ LinearMap.ker tr := by
      rintro _ ⟨y, rfl⟩; exact htr_frob y
    have hcard_range : Nat.card (LinearMap.range asMap) * p = p ^ (2 * k) := by
      calc Nat.card (LinearMap.range asMap) * p
          = Nat.card (LinearMap.ker asMap) * Nat.card (Fq ⧸ LinearMap.ker asMap) := by
            rw [mul_comm, hker_card, Nat.card_congr asMap.quotKerEquivRange.toEquiv]
        _ = Nat.card Fq := (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker asMap)).symm
        _ = p ^ (2 * k) := by rw [Nat.card_eq_fintype_card, hcard]
    have hcard_ker : p * Nat.card (LinearMap.ker tr) = p ^ (2 * k) := by
      have hrng : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.mpr htr_surj
      have hrc : Nat.card (LinearMap.range tr) = p := by
        rw [hrng]
        exact (Nat.card_congr (Submodule.topEquiv (R := ZMod p) (M := ZMod p)).toEquiv).trans
          (Nat.card_zmod p)
      calc p * Nat.card (LinearMap.ker tr)
          = Nat.card (LinearMap.range tr) * Nat.card (LinearMap.ker tr) := by rw [hrc]
        _ = Nat.card (LinearMap.ker tr) * Nat.card (Fq ⧸ LinearMap.ker tr) := by
            rw [mul_comm, Nat.card_congr tr.quotKerEquivRange.toEquiv]
        _ = Nat.card Fq := (Submodule.card_eq_card_quotient_mul_card _).symm
        _ = p ^ (2 * k) := by rw [Nat.card_eq_fintype_card, hcard]
    have heq_card : Nat.card (LinearMap.range asMap) = Nat.card (LinearMap.ker tr) :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
    have heq_sub : LinearMap.range asMap = LinearMap.ker tr :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.range asMap)
        have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker tr)
        rw [Nat.card_zmod] at h1 h2
        exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans (heq_card.trans h2)))
    intro z
    change z ∈ LinearMap.range asMap ↔ z ∈ LinearMap.ker tr
    rw [heq_sub]
  let cFq : Fq := algebraMap (ZMod p) Fq c
  let fiber : ZMod p → Finset Fq := fun t =>
    Finset.univ.filter (fun x : Fq => x ≠ 0 ∧ tr (x + cFq * x⁻¹) = t)
  have hfiber_upper : ∀ t : ZMod p,
      ((fiber t).card : ℝ) ≤ (p : ℝ) ^ (2 * k - 1) + 4 * (p : ℝ) ^ k := fun t => by
    let β : Fq := -(t • γ)
    have hfeq : fiber t = Finset.univ.filter (fun x : Fq =>
        x ≠ 0 ∧ ∃ y : Fq, y ^ p - y = x + β + cFq * x⁻¹) := by
      ext x
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ?_
      rw [hhilb90]
      have : x + β + cFq * x⁻¹ = (x + cFq * x⁻¹) - t • γ := by dsimp [β]; ring
      rw [this, map_sub, map_smul, hγ, smul_eq_mul, mul_one, sub_eq_zero]
    have hup := artin_schreier_kloosterman_upper p β cFq hk hp3 hcard
    rw [← hfeq] at hup
    have hupR : (p : ℝ) * ((fiber t).card : ℝ) ≤
        (p : ℝ) ^ (2 * k) + (3 * (p : ℝ) + 1) * (p : ℝ) ^ k := by exact_mod_cast hup
    have hpow_split : (p : ℝ) ^ (2 * k) = (p : ℝ) * (p : ℝ) ^ (2 * k - 1) := by
      rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have h4 : 3 * (p : ℝ) + 1 ≤ 4 * (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    nlinarith [pow_pos hp_pos k]
  have hfiber_sum : ∑ t : ZMod p, (fiber t).card = p ^ (2 * k) - 1 := by
    have hpart : (∑ t : ZMod p, (fiber t).card) =
        (Finset.univ.filter (fun x : Fq => x ≠ 0)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [fiber]
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
    rw [hpart]
    have : (Finset.univ.filter (fun x : Fq => x ≠ 0)) = Finset.univ.erase (0 : Fq) := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hfiber_diff : ∀ t : ZMod p,
      |((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)| ≤ 4 * (p : ℝ) * (p : ℝ) ^ k := fun t => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hrest : ∑ s ∈ Finset.univ.erase t,
          (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) ≤
          ((p - 1 : ℕ) : ℝ) * (4 * (p : ℝ) ^ k) := by
        have hcard_er : (Finset.univ.erase t : Finset (ZMod p)).card = p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, ZMod.card]
        calc ∑ s ∈ Finset.univ.erase t, (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1))
            ≤ ∑ _s ∈ Finset.univ.erase t, (4 * (p : ℝ) ^ k) :=
              Finset.sum_le_sum fun s _ => by linarith [hfiber_upper s]
          _ = ((p - 1 : ℕ) : ℝ) * (4 * (p : ℝ) ^ k) := by simp [hcard_er]
      have htot : ∑ s : ZMod p, (((fiber s).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) = -1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hsumR : ∑ s : ZMod p, ((fiber s).card : ℝ) = (p : ℝ) ^ (2 * k) - 1 := by
          have h1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.out.pos
          have := congrArg (Nat.cast : ℕ → ℝ) hfiber_sum
          rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_sum] at this
        have hpow : (p : ℝ) * (p : ℝ) ^ (2 * k - 1) = (p : ℝ) ^ (2 * k) := by
          rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
        rw [hsumR, hpow]; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at htot
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
      rw [hpm1] at hrest
      have h1le : (1 : ℝ) ≤ 4 * (p : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
        linarith
      nlinarith
    · have := hfiber_upper t
      nlinarith
  have hext_eq : extKloosterman p (2 * k) c =
      ∑ t : ZMod p, ((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) *
        exponential p t := by
    have hzero : ∑ t : ZMod p, ((p : ℝ) ^ (2 * k - 1) : ℂ) * exponential p t = 0 := by
      rw [← Finset.mul_sum]
      have hs := sum_exponential p (1 : ZMod p)
      simp only [one_mul, one_ne_zero, if_false] at hs
      rw [hs, mul_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hzero, sub_zero]
    unfold extKloosterman
    rw [finsum_eq_sum_of_fintype]
    have hunit_sum : (∑ u : Fqˣ, exponential p (tr ((u : Fq) + cFq * (u⁻¹ : Fqˣ)))) =
        ∑ x ∈ Finset.univ.filter (fun x : Fq => x ≠ 0),
          exponential p (tr (x + cFq * x⁻¹)) := by
      refine Finset.sum_bij (fun (u : Fqˣ) _ => (u : Fq))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩)
        (fun u₁ _ u₂ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.mem_filter.mp hx).2, Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp)
    rw [hunit_sum]
    have hpart : Finset.univ.filter (fun x : Fq => x ≠ 0) =
        Finset.univ.biUnion fiber := by
      ext x; simp [fiber]
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have : ∑ x ∈ fiber t, exponential p (tr (x + cFq * x⁻¹)) =
          ∑ _x ∈ fiber t, exponential p t :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2]
      rw [this, Finset.sum_const, nsmul_eq_mul]; simp
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
  rw [hext_eq]
  calc ‖∑ t : ZMod p, ((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) * exponential p t‖
      ≤ ∑ t : ZMod p,
          ‖((((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)) : ℂ) * exponential p t‖ :=
        norm_sum_le _ _
    _ = ∑ t : ZMod p, |((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1)| := by
        refine Finset.sum_congr rfl fun t _ => by
          rw [norm_mul, norm_exponential, mul_one]
          simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow,
            Real.norm_eq_abs] using
            Complex.norm_real (((fiber t).card : ℝ) - (p : ℝ) ^ (2 * k - 1))
    _ ≤ ∑ _t : ZMod p, (4 * (p : ℝ) * (p : ℝ) ^ k) :=
        Finset.sum_le_sum fun t _ => hfiber_diff t
    _ = 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-! Davenport-Hasse trace formula via Newton's identity on monic polynomials over `ZMod p` -/

private noncomputable def polyChar (p : ℕ) [Fact p.Prime] (c : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if f.natDegree = 0 then 1
  else exponential p (-f.coeff (f.natDegree - 1) - c * f.coeff 1 * (f.coeff 0)⁻¹)

private lemma polyChar_mul (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    polyChar p c (f * g) = polyChar p c f * polyChar p c g := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hfd : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hfd
    simp [hf1, polyChar]
  · by_cases hgd : g.natDegree = 0
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hgd
      simp [hg1, polyChar]
    · have hfgd : (f * g).natDegree = f.natDegree + g.natDegree :=
        hf.natDegree_mul hg
      have hfg_pos : (f * g).natDegree ≠ 0 := by omega
      unfold polyChar
      rw [if_neg hfg_pos, if_neg hfd, if_neg hgd, ← exponential_add]
      congr 1
      have htop : (f * g).coeff (f.natDegree + g.natDegree - 1) =
          f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => f.coeff i * g.coeff j)]
        set d₁ := f.natDegree
        set d₂ := g.natDegree
        have hsub : ({d₁ - 1, d₁} : Finset ℕ) ⊆ Finset.range (d₁ + d₂ - 1 + 1) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega)]
          have hs1 : d₁ + d₂ - 1 - (d₁ - 1) = d₂ := by omega
          have hs2 : d₁ + d₂ - 1 - d₁ = d₂ - 1 := by omega
          rw [hs1, hs2, show f.coeff d₁ = 1 from hf.leadingCoeff,
            show g.coeff d₂ = 1 from hg.leadingCoeff]; ring
        · intro i hi hnot
          rw [Finset.mem_range] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases h1 : d₁ < i
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show d₂ < d₁ + d₂ - 1 - i by omega),
              mul_zero]
      have hc0 : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := Polynomial.mul_coeff_zero f g
      have hc1 : (f * g).coeff 1 = f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j), Finset.sum_range_succ, Finset.sum_range_one]; ring
      have hfg0 : f.coeff 0 * g.coeff 0 ≠ 0 := mul_ne_zero hf0 hg0
      rw [hfgd, htop, hc0, hc1]
      have h1 : (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹ =
          f.coeff 1 * (f.coeff 0)⁻¹ + g.coeff 1 * (g.coeff 0)⁻¹ := by
        apply mul_right_cancel₀ hfg0
        rw [mul_assoc, inv_mul_cancel₀ hfg0, mul_one, add_mul]
        have ha1 : f.coeff 1 * (f.coeff 0)⁻¹ * (f.coeff 0 * g.coeff 0) =
            (f.coeff 1 * ((f.coeff 0)⁻¹ * f.coeff 0)) * g.coeff 0 := by ring
        have ha2 : g.coeff 1 * (g.coeff 0)⁻¹ * (f.coeff 0 * g.coeff 0) =
            f.coeff 0 * (g.coeff 1 * ((g.coeff 0)⁻¹ * g.coeff 0)) := by ring
        rw [ha1, ha2, inv_mul_cancel₀ hf0, inv_mul_cancel₀ hg0]; ring
      calc -(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
            c * (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹
          = -(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
            c * ((f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 0)⁻¹) := by ring
        _ = _ := by rw [h1]; ring

private noncomputable def monicGood (p : ℕ) [Fact p.Prime] (d : ℕ) : Finset (ZMod p)[X] :=
  open scoped Classical in
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if hd : d = 0 then {1}
  else ((Finset.univ : Finset (Fin d → ZMod p)).filter
    (fun a => a ⟨0, Nat.pos_of_ne_zero hd⟩ ≠ 0)).image
    (fun a => X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val)

private lemma mem_monicGood_iff (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (f : (ZMod p)[X]) :
    f ∈ monicGood p d ↔ f.Monic ∧ f.natDegree = d ∧ f.coeff 0 ≠ 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  unfold monicGood
  by_cases hd : d = 0
  · subst hd
    rw [dif_pos rfl, Finset.mem_singleton]
    constructor
    · rintro rfl; simp [Polynomial.monic_one]
    · rintro ⟨hm, hdeg, _⟩; exact Polynomial.eq_one_of_monic_natDegree_zero hm hdeg
  · rw [dif_neg hd, Finset.mem_image]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hpoly_prop : ∀ a : Fin d → ZMod p,
        let g : (ZMod p)[X] := X ^ d + ∑ i : Fin d, C (a i) * X ^ i.val
        g.Monic ∧ g.natDegree = d ∧ ∀ i : Fin d, g.coeff i.val = a i := fun a => by
      intro g
      have hdeg_lt : (∑ i : Fin d, C (a i) * X ^ i.val).degree < (X ^ d : (ZMod p)[X]).degree := by
        rw [degree_X_pow]
        refine (degree_sum_le _ _).trans_lt ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
      have hm : g.Monic := (monic_X_pow d).add_of_left hdeg_lt
      have hnd : g.natDegree = d := by
        have h1 : g.degree = d := by
          dsimp [g]; rw [degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
        exact Polynomial.natDegree_eq_of_degree_eq_some h1
      refine ⟨hm, hnd, fun i => ?_⟩
      simp only [g, coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add, finsetSum_coeff,
        coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Fin.val_injective.ne hji.symm))
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases hpoly_prop a with ⟨hm, hnd, hco⟩
      refine ⟨hm, hnd, ?_⟩
      have := hco ⟨0, hd_pos⟩
      simpa [this] using (Finset.mem_filter.mp ha).2
    · rintro ⟨hm, hnd, hc0⟩
      refine ⟨fun i => f.coeff i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, ?_⟩
      rcases hpoly_prop (fun i : Fin d => f.coeff i.val) with ⟨hm', hnd', hco⟩
      ext k
      by_cases hk : k < d
      · exact hco ⟨k, hk⟩
      · by_cases hke : k = d
        · subst hke
          have h1 : (X ^ k + ∑ i : Fin k, C (f.coeff i.val) * X ^ i.val).coeff k = 1 := by
            have := hm'.leadingCoeff
            rwa [Polynomial.leadingCoeff, hnd'] at this
          have h2 : f.coeff k = 1 := by rw [← hnd]; exact hm.leadingCoeff
          rw [h1, h2]
        · have hgt : d < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (hnd'.symm ▸ hgt),
              coeff_eq_zero_of_natDegree_lt (hnd.symm ▸ hgt)]

private noncomputable def lCoeff (p : ℕ) [Fact p.Prime] (c : ZMod p) (d : ℕ) : ℂ :=
  ∑ f ∈ monicGood p d, polyChar p c f

private lemma lCoeff_values (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    lCoeff p c 0 = 1 ∧
    lCoeff p c 1 = ∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ)) ∧
    lCoeff p c 2 = (p : ℂ) ∧
    ∀ d : ℕ, 3 ≤ d → lCoeff p c d = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lCoeff, monicGood, polyChar]
  · unfold lCoeff
    refine Finset.sum_bij (fun (f : (ZMod p)[X]) hf =>
        Units.mk0 (-f.coeff 0) (neg_ne_zero.mpr ((mem_monicGood_iff p 1 f).mp hf).2.2))
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        rcases (mem_monicGood_iff p 1 f₁).mp hf₁ with ⟨hm₁, hd₁, _⟩
        rcases (mem_monicGood_iff p 1 f₂).mp hf₂ with ⟨hm₂, hd₂, _⟩
        have hc0 : f₁.coeff 0 = f₂.coeff 0 :=
          neg_injective (congrArg Units.val heq)
        ext k
        cases k with
        | zero => exact hc0
        | succ k =>
          cases k with
          | zero =>
            have h1 : f₁.coeff 1 = 1 := by rw [← hd₁]; exact hm₁.leadingCoeff
            have h2 : f₂.coeff 1 = 1 := by rw [← hd₂]; exact hm₂.leadingCoeff
            rw [h1, h2]
          | succ k =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega)])
      (fun u _ => ⟨X + C (-(u : ZMod p)), (mem_monicGood_iff p 1 _).mpr ⟨by
          simpa using Polynomial.monic_X_add_C (-(u : ZMod p)),
          Polynomial.natDegree_X_add_C _, by simp [u.ne_zero]⟩, by
        ext; simp⟩)
      (fun f hf => by
        rcases (mem_monicGood_iff p 1 f).mp hf with ⟨hm, hd, hc0⟩
        have hpc : polyChar p c f = exponential p (-f.coeff 0 - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
          unfold polyChar; rw [if_neg (by omega), hd]
        rw [hpc]
        have hf1 : f.coeff 1 = 1 := by rw [← hd]; exact hm.leadingCoeff
        have hinv : ((Units.mk0 (-f.coeff 0) (neg_ne_zero.mpr hc0))⁻¹ : (ZMod p)ˣ) =
            (-(f.coeff 0)⁻¹ : ZMod p) := by
          have : (-f.coeff 0)⁻¹ = -(f.coeff 0)⁻¹ := inv_neg
          simp [this]
        simp only [hf1, mul_one, Units.val_mk0, hinv]
        congr 1; ring)
  · unfold lCoeff
    let pairs : Finset (ZMod p × (ZMod p)ˣ) := Finset.univ
    have hbij : ∑ f ∈ monicGood p 2, polyChar p c f =
        ∑ q ∈ pairs, exponential p (-q.1 * (1 + c * (q.2⁻¹ : (ZMod p)ˣ))) := by
      refine Finset.sum_bij
        (fun f hf => (f.coeff 1, Units.mk0 (f.coeff 0) ((mem_monicGood_iff p 2 f).mp hf).2.2))
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ heq => by
          rcases (mem_monicGood_iff p 2 f₁).mp hf₁ with ⟨hm₁, hd₁, _⟩
          rcases (mem_monicGood_iff p 2 f₂).mp hf₂ with ⟨hm₂, hd₂, _⟩
          have hc1 : f₁.coeff 1 = f₂.coeff 1 := congrArg Prod.fst heq
          have hc0 : f₁.coeff 0 = f₂.coeff 0 := congrArg (Units.val ∘ Prod.snd) heq
          ext k
          match k with
          | 0 => exact hc0
          | 1 => exact hc1
          | 2 =>
            have h1 : f₁.coeff 2 = 1 := by rw [← hd₁]; exact hm₁.leadingCoeff
            have h2 : f₂.coeff 2 = 1 := by rw [← hd₂]; exact hm₂.leadingCoeff
            rw [h1, h2]
          | k + 3 =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega)])
        (fun q _ => by
          let f : (ZMod p)[X] := X ^ 2 + C q.1 * X + C (q.2 : ZMod p)
          have hdeg_lt : (C q.1 * X + C (q.2 : ZMod p)).degree < (X ^ 2 : (ZMod p)[X]).degree := by
            rw [degree_X_pow]
            refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
            · exact (Polynomial.degree_C_mul_X_le q.1).trans_lt (by norm_num)
            · exact degree_C_le.trans_lt (by norm_num)
          have hfa : f = X ^ 2 + (C q.1 * X + C (q.2 : ZMod p)) := by dsimp [f]; ring
          have hm : f.Monic := hfa ▸ (monic_X_pow 2).add_of_left hdeg_lt
          have hd : f.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some
            (by rw [hfa, degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow])
          have hc0 : f.coeff 0 = (q.2 : ZMod p) := by simp [f]
          have hc1 : f.coeff 1 = q.1 := by simp [f]
          refine ⟨f, (mem_monicGood_iff p 2 f).mpr ⟨hm, hd, hc0 ▸ q.2.ne_zero⟩, ?_⟩
          ext <;> simp [hc0, hc1])
        (fun f hf => by
          rcases (mem_monicGood_iff p 2 f).mp hf with ⟨_, hd, _⟩
          have hpc : polyChar p c f = exponential p (-f.coeff 1 - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hd]
          rw [hpc]
          simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
          congr 1; ring)
    rw [hbij]
    change ∑ q : ZMod p × (ZMod p)ˣ, _ = _
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ u : (ZMod p)ˣ,
        ∑ a₁ : ZMod p, exponential p (-a₁ * (1 + c * (u⁻¹ : (ZMod p)ˣ))) =
          if u = Units.mk0 (-c) (neg_ne_zero.mpr hc) then (p : ℂ) else 0 := fun u => by
      have hrw : ∀ a₁ : ZMod p,
          -a₁ * (1 + c * (u⁻¹ : (ZMod p)ˣ)) = (-(1 + c * (u⁻¹ : (ZMod p)ˣ))) * a₁ :=
        fun a₁ => by ring
      simp_rw [hrw, sum_exponential]
      have hiff : -(1 + c * (u⁻¹ : (ZMod p)ˣ)) = 0 ↔
          u = Units.mk0 (-c) (neg_ne_zero.mpr hc) := by
        rw [neg_eq_zero]
        constructor
        · intro h
          ext
          simp only [Units.val_mk0]
          have h1 := congrArg (· * (u : ZMod p)) h
          simp only [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul] at h1
          linear_combination h1
        · rintro rfl
          simp [Units.val_inv_eq_inv_val, inv_neg, mul_inv_cancel₀ hc]
      by_cases hu : u = Units.mk0 (-c) (neg_ne_zero.mpr hc)
      · rw [if_pos hu, if_pos (hiff.mpr hu)]
      · rw [if_neg hu, if_neg (mt hiff.mp hu)]
    simp_rw [hinner]
    simp
  · intro d hd3
    unfold lCoeff
    have hd_ne : d ≠ 0 := by omega
    have hgroup : ∀ f ∈ monicGood p d, ∀ t : ZMod p,
        f + C t * X ^ (d - 1) ∈ monicGood p d := fun f hf t => by
      rcases (mem_monicGood_iff p d f).mp hf with ⟨hm, hd, hc0⟩
      refine (mem_monicGood_iff p d _).mpr ?_
      have hlt : (C t * X ^ (d - 1)).degree < f.degree := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
        exact (Polynomial.degree_C_mul_X_pow_le (d - 1) t).trans_lt (by exact_mod_cast (show d - 1 < d by omega))
      refine ⟨hm.add_of_left hlt, ?_, ?_⟩
      · rw [natDegree_add_eq_left_of_degree_lt hlt, hd]
      · simp [coeff_X_pow, show (0 : ℕ) ≠ d - 1 by omega, hc0]
    have hshift : ∀ t : ZMod p,
        lCoeff p c d = exponential p t * lCoeff p c d := fun t => by
      unfold lCoeff
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun f _ => f + C t * X ^ (d - 1))
        (fun f hf => hgroup f hf t)
        (fun f₁ _ f₂ _ h => add_right_cancel h)
        (fun g hg => ⟨g + C (-t) * X ^ (d - 1), hgroup g hg (-t), by simp [add_assoc]⟩)
        (fun f hf => by
          rcases (mem_monicGood_iff p d f).mp hf with ⟨hm, hd, _⟩
          have hlt : (C t * X ^ (d - 1)).degree < f.degree := by
            rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
            exact (Polynomial.degree_C_mul_X_pow_le (d - 1) t).trans_lt
              (by exact_mod_cast (show d - 1 < d by omega))
          have hnd : (f + C t * X ^ (d - 1)).natDegree = d := by
            rw [natDegree_add_eq_left_of_degree_lt hlt, hd]
          have hpc1 : polyChar p c (f + C t * X ^ (d - 1)) =
              exponential p (-(f + C t * X ^ (d - 1)).coeff (d - 1) -
                c * (f + C t * X ^ (d - 1)).coeff 1 * ((f + C t * X ^ (d - 1)).coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hnd]
          have hpc2 : polyChar p c f =
              exponential p (-f.coeff (d - 1) - c * f.coeff 1 * (f.coeff 0)⁻¹) := by
            unfold polyChar; rw [if_neg (by omega), hd]
          rw [hpc1, hpc2, ← exponential_add]
          congr 1
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, if_true, mul_one,
            if_neg (show (1 : ℕ) ≠ d - 1 by omega), if_neg (show (0 : ℕ) ≠ d - 1 by omega),
            mul_zero, add_zero]
          ring)
    have h1 := hshift 1
    have hmul : (exponential p 1 - 1) * lCoeff p c d = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (exponential_eq_one_of_zero one_ne_zero))

private noncomputable def irredGood (p : ℕ) [Fact p.Prime] (m : ℕ) : Finset (ZMod p)[X] :=
  open scoped Classical in (monicGood p m).filter Irreducible

private noncomputable def traceSum (p : ℕ) [Fact p.Prime] (c : ZMod p) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m, (m : ℂ) * polyChar p c P ^ (n / m)

private lemma newton_polyChar (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) {n : ℕ} (_hn : 1 ≤ n) :
    (n : ℂ) * lCoeff p c n =
      ∑ k ∈ Finset.Icc 1 n, traceSum p c k * lCoeff p c (n - k) := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hpow_char : ∀ (P : (ZMod p)[X]) (j : ℕ), P.Monic → P.coeff 0 ≠ 0 →
      polyChar p c (P ^ j) = polyChar p c P ^ j := fun P j hPm hP0 => by
    induction j with
    | zero => simp [polyChar]
    | succ j ih =>
      rw [pow_succ, pow_succ, polyChar_mul p c (hPm.pow j) hPm
        (by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow];
            exact pow_ne_zero j (by rwa [Polynomial.coeff_zero_eq_eval_zero] at hP0)) hP0, ih]
  have hfac_deg : ∀ f ∈ monicGood p n,
      (n : ℂ) = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
        ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f), (m : ℂ) := fun f hf => by
    rcases (mem_monicGood_iff p n f).mp hf with ⟨hfm, hfd, hf0⟩
    have hfact : ∃ nf : Multiset (ZMod p)[X],
        (∀ P ∈ nf, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.coeff 0 ≠ 0) ∧
        nf.prod = f ∧
        (∀ (P : (ZMod p)[X]) (j : ℕ), P.Monic → Irreducible P → P ^ j ∣ f → j ≤ nf.count P) := by
      refine ⟨UniqueFactorizationMonoid.normalizedFactors f, ?_, ?_, ?_⟩
      · intro P hP
        have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
        have hmon : P.Monic := by
          have hnu : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
          have hm0 : (normalize P).Monic := Polynomial.monic_normalize hirr.ne_zero
          rwa [hnu] at hm0
        have hP0 : P.coeff 0 ≠ 0 := by
          rcases UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP with ⟨q, hq⟩
          intro h0; apply hf0; rw [hq, Polynomial.mul_coeff_zero, h0, zero_mul]
        exact ⟨hmon, hirr, hirr.natDegree_pos, hP0⟩
      · have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hfm.ne_zero
        have hpm : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic :=
          by
          have hlist : ∀ l : List (ZMod p)[X], (∀ q ∈ l, q.Monic) → l.prod.Monic := fun l hl => by
            induction l with
            | nil => exact Polynomial.monic_one
            | cons q l ih => rw [List.prod_cons]; exact (hl q List.mem_cons_self).mul (ih fun r hr => hl r (List.mem_cons_of_mem q hr))
          rcases Quot.exists_rep (UniqueFactorizationMonoid.normalizedFactors f) with ⟨l, hl⟩
          rw [← hl]; exact hlist l fun P hP => by
            have hP' : P ∈ UniqueFactorizationMonoid.normalizedFactors f := by rw [← hl]; exact hP
            have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP'
            have hnu : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP'
            have hmn : (normalize P).Monic := Polynomial.monic_normalize hirr.ne_zero
            rwa [hnu] at hmn
        exact Polynomial.eq_of_monic_of_associated hpm hfm hassoc
      · intro P j hPm hPirr ⟨Q, hQeq⟩
        have hP_norm : normalize P = P :=
          Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hPirr.ne_zero) hPm (associated_normalize P).symm
        have hQnz : Q ≠ 0 := fun h0 => hfm.ne_zero (by rw [hQeq, h0, mul_zero])
        rw [hQeq, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero j hPirr.ne_zero) hQnz,
          Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr, hP_norm,
          Multiset.nsmul_singleton, Multiset.count_replicate_self]
        omega
    rcases hfact with ⟨nf, hnorm, hnf_prod, hnf_cnt⟩
    let S : Finset (ZMod p)[X] := nf.toFinset
    have hf_prod : ∏ P ∈ S, P ^ nf.count P = f := by
      rw [← hnf_prod]; exact (Finset.prod_multiset_count nf).symm
    have hn_eq : n = ∑ P ∈ S,
        nf.count P * P.natDegree := by
      rw [← hfd, ← hf_prod, Polynomial.natDegree_prod S _ (fun P hP => pow_ne_zero _ (hnorm P (Multiset.mem_toFinset.mp hP)).1.ne_zero)]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Polynomial.natDegree_pow]
    have hlhs : (n : ℂ) = ∑ x ∈ S.sigma (fun P =>
        Finset.Icc 1 (nf.count P)),
        (x.1.natDegree : ℂ) := by
      rw [Finset.sum_sigma, hn_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [Nat.card_Icc]
    let Tset : Finset ((_ : (_ : ℕ) × ℕ) × (ZMod p)[X]) :=
      ((Finset.Icc 1 n).sigma (fun k => k.divisors)).sigma
        (fun km => (irredGood p km.2).filter (fun P => P ^ (km.1 / km.2) ∣ f))
    have hrhs : (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
        ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f), (m : ℂ)) =
        ∑ y ∈ Tset, (y.1.2 : ℂ) := by
      dsimp [Tset]; rw [Finset.sum_sigma, Finset.sum_sigma]
    rw [hlhs, hrhs]
    refine Finset.sum_bij
      (fun (x : (p_1 : (ZMod p)[X]) × ℕ) _ =>
        (⟨⟨x.2 * x.1.natDegree, x.1.natDegree⟩, x.1⟩ : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X]))
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hPS, hj⟩
        have hP := Multiset.mem_toFinset.mp hPS
        rcases hnorm x.1 hP with ⟨hPm, hPirr, hPd, hP0⟩
        rw [Finset.mem_Icc] at hj
        have hdvd_pow : x.1 ^ x.2 ∣ f := by
          have h1 : x.1 ^ x.2 ∣
              x.1 ^ nf.count x.1 :=
            pow_dvd_pow x.1 hj.2
          have h2 : x.1 ^ nf.count x.1 ∣ f := by
            rw [← hf_prod]; exact Finset.dvd_prod_of_mem _ hPS
          exact h1.trans h2
        have hdeg_le : x.2 * x.1.natDegree ≤ n := by
          have := Polynomial.natDegree_le_of_dvd hdvd_pow hfm.ne_zero
          rwa [Polynomial.natDegree_pow, hfd] at this
        have hkpos : 1 ≤ x.2 * x.1.natDegree := Nat.mul_pos hj.1 hPd
        refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hdeg_le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, Nat.ne_of_gt hkpos⟩⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_monicGood_iff p _ _).mpr ⟨hPm, rfl, hP0⟩, hPirr⟩, ?_⟩
        rwa [Nat.mul_div_cancel _ hPd])
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have hPeq : x₁.1 = x₂.1 := congrArg Sigma.snd heq
        have hkeq : x₁.2 * x₁.1.natDegree = x₂.2 * x₂.1.natDegree :=
          congrArg (fun z : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X] => z.1.1) heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨hPS₁, _⟩
        have hPd := (hnorm x₁.1 (Multiset.mem_toFinset.mp hPS₁)).2.2.1
        rw [← hPeq] at hkeq
        exact Sigma.ext hPeq (by simpa using Nat.eq_of_mul_eq_mul_right hPd hkeq))
      (fun (y : (_ : (_ : ℕ) × ℕ) × (ZMod p)[X]) hy => by
        rcases y with ⟨⟨k, m⟩, P⟩
        rcases Finset.mem_sigma.mp hy with ⟨hkm, hPf⟩
        rcases Finset.mem_sigma.mp hkm with ⟨hk, hm⟩
        rcases Finset.mem_filter.mp hPf with ⟨hPirrG, hPdvd⟩
        rcases Finset.mem_filter.mp hPirrG with ⟨hPmg, hPirr⟩
        rcases (mem_monicGood_iff p m P).mp hPmg with ⟨hPm, hPdeg, _⟩
        have hm_dvd : m ∣ k := (Nat.mem_divisors.mp hm).1
        have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        set j := k / m
        have hm_pos : 0 < m := hPdeg ▸ hPirr.natDegree_pos
        have hjm : j * m = k := Nat.div_mul_cancel hm_dvd
        have hj_pos : 1 ≤ j :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hjm; omega
        have hj_le : j ≤ nf.count P := hnf_cnt P j hPm hPirr hPdvd
        have hPS : P ∈ S := Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (by omega))
        refine ⟨⟨P, j⟩, Finset.mem_sigma.mpr ⟨hPS, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩⟩, ?_⟩
        simp [hPdeg, hjm])
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨_, _⟩
        rfl)
  unfold lCoeff
  rw [Finset.mul_sum]
  calc ∑ f ∈ monicGood p n, (n : ℂ) * polyChar p c f
      = ∑ f ∈ monicGood p n, ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
          ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f),
            (m : ℂ) * polyChar p c f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [hfac_deg f hf]
        simp_rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors, ∑ P ∈ irredGood p m,
          ∑ f ∈ (monicGood p n).filter (fun f => P ^ (k / m) ∣ f),
            (m : ℂ) * polyChar p c f := by
        have hswap : ∀ f ∈ monicGood p n,
            (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
              ∑ P ∈ (irredGood p m).filter (fun P => P ^ (k / m) ∣ f),
                (m : ℂ) * polyChar p c f) =
            ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors, ∑ P ∈ irredGood p m,
              if P ^ (k / m) ∣ f then (m : ℂ) * polyChar p c f else 0 := fun f _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
            rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => by rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.Icc 1 n, traceSum p c k * ∑ g ∈ monicGood p (n - k), polyChar p c g := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ n := (Finset.mem_Icc.mp hk).2
        unfold traceSum
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmdvd : m ∣ k := (Nat.mem_divisors.mp hm).1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun P hP => ?_
        rcases (mem_monicGood_iff p m P).mp (Finset.mem_filter.mp hP).1 with ⟨hPm, hPd, hP0⟩
        have hPj_m : (P ^ (k / m)).Monic := hPm.pow _
        have hPj_d : (P ^ (k / m)).natDegree = k := by
          rw [Polynomial.natDegree_pow, hPd, Nat.div_mul_cancel hmdvd]
        have hPj_0 : (P ^ (k / m)).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
          exact pow_ne_zero _ (by rwa [Polynomial.coeff_zero_eq_eval_zero] at hP0)
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun g _ => P ^ (k / m) * g)
          (fun g hg => by
            rcases (mem_monicGood_iff p (n - k) g).mp hg with ⟨hgm, hgd, hg0⟩
            refine Finset.mem_filter.mpr ⟨(mem_monicGood_iff p n _).mpr
              ⟨hPj_m.mul hgm, by rw [hPj_m.natDegree_mul hgm, hPj_d, hgd]; omega,
               by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hPj_0 hg0⟩,
              dvd_mul_right _ _⟩)
          (fun g₁ _ g₂ _ h => mul_left_cancel₀ hPj_m.ne_zero h)
          (fun f hf => by
            rcases Finset.mem_filter.mp hf with ⟨hfmg, Q, hQ⟩
            rcases (mem_monicGood_iff p n f).mp hfmg with ⟨hfm, hfd, hf0⟩
            have hQnz : Q ≠ 0 := fun h0 => hfm.ne_zero (by rw [hQ, h0, mul_zero])
            have hQm : Q.Monic := by
              have : (P ^ (k / m) * Q).leadingCoeff = 1 := hQ ▸ hfm.leadingCoeff
              rwa [Polynomial.leadingCoeff_mul, hPj_m.leadingCoeff, one_mul] at this
            have hQd : Q.natDegree = n - k := by
              have := hQ ▸ hfd
              rw [hPj_m.natDegree_mul hQm, hPj_d] at this; omega
            have hQ0 : Q.coeff 0 ≠ 0 := fun h0 =>
              hf0 (by rw [hQ, Polynomial.mul_coeff_zero, h0, mul_zero])
            exact ⟨Q, (mem_monicGood_iff p (n - k) Q).mpr ⟨hQm, hQd, hQ0⟩, hQ.symm⟩)
          (fun g hg => by
            rcases (mem_monicGood_iff p (n - k) g).mp hg with ⟨hgm, _, hg0⟩
            rw [polyChar_mul p c hPj_m hgm hPj_0 hg0, hpow_char P (k / m) hPm hP0, mul_assoc])

private lemma traceSum_eq_extKloosterman (p : ℕ) [hp : Fact p.Prime] (c : ZMod p)
    {n : ℕ} (hn : 1 ≤ n) :
    traceSum p c n = extKloosterman p n c := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  let Fq := GaloisField p n
  have hn0 : n ≠ 0 := by omega
  have : Finite Fq := Module.finite_of_finite (ZMod p)
  let : Fintype Fq := Fintype.ofFinite Fq
  have hfr : Module.finrank (ZMod p) Fq = n := GaloisField.finrank p hn0
  have hmin_trace : ∀ u : Fqˣ,
      let P := minpoly (ZMod p) (u : Fq)
      P ∈ irredGood p P.natDegree ∧ P.natDegree ∣ n ∧
      exponential p (Algebra.trace (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) =
        polyChar p c P ^ (n / P.natDegree) := fun u => by
    intro P
    have hint : IsIntegral (ZMod p) (u : Fq) := Algebra.IsIntegral.isIntegral _
    have hPm : P.Monic := minpoly.monic hint
    have hPirr : Irreducible P := minpoly.irreducible hint
    have hPd_pos : 0 < P.natDegree := hPirr.natDegree_pos
    have hP0 : P.coeff 0 ≠ 0 := by
      intro h0
      have hxdvd : X ∣ P := Polynomial.X_dvd_iff.mpr h0
      rcases hxdvd with ⟨Q, hQ⟩
      have hev := minpoly.aeval (ZMod p) (u : Fq)
      change aeval (u : Fq) P = 0 at hev
      rw [hQ, map_mul, aeval_X] at hev
      rcases mul_eq_zero.mp hev with hu0 | hQ0
      · exact u.ne_zero hu0
      · have hlt : Q.natDegree < P.natDegree := by
          have hQnz : Q ≠ 0 := fun h => hPm.ne_zero (by rw [hQ, h, mul_zero])
          have := congrArg Polynomial.natDegree hQ
          rw [Polynomial.natDegree_mul X_ne_zero hQnz, natDegree_X] at this; omega
        exact minpoly.min (ZMod p) (u : Fq)
          (by
            have : (X * Q).leadingCoeff = 1 := hQ ▸ hPm.leadingCoeff
            rwa [leadingCoeff_mul, leadingCoeff_X, one_mul] at this) hQ0 |>.not_gt
          (by
            have hQnz : Q ≠ 0 := fun h => hPm.ne_zero (by rw [hQ, h, mul_zero])
            rw [Polynomial.degree_eq_natDegree hPm.ne_zero,
              Polynomial.degree_eq_natDegree hQnz]
            exact_mod_cast hlt)
    have hdvd : P.natDegree ∣ n := by
      have htower := Module.finrank_mul_finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
      rw [IntermediateField.adjoin.finrank hint, hfr] at htower
      exact ⟨_, htower.symm⟩
    have htr_u : Algebra.trace (ZMod p) Fq (u : Fq) =
        -((n / P.natDegree : ℕ) : ZMod p) * P.coeff (P.natDegree - 1) := by
      have h1 := _root_.trace_eq_finrank_mul_minpoly_nextCoeff (ZMod p) (u : Fq)
      have hfr_q : Module.finrank (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq =
          n / P.natDegree := by
        have htower := Module.finrank_mul_finrank (ZMod p)
          (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
        rw [IntermediateField.adjoin.finrank hint, hfr] at htower
        exact Nat.eq_div_of_mul_eq_right hPd_pos.ne' htower
      have hnc : P.nextCoeff = P.coeff (P.natDegree - 1) := by
        rw [Polynomial.nextCoeff, if_neg hPd_pos.ne']
      change Algebra.trace (ZMod p) Fq (u : Fq) = _ at h1
      rw [h1, hfr_q, hnc]; ring
    let Q : (ZMod p)[X] := C (P.coeff 0)⁻¹ * P.reverse
    have hPrev_deg : P.reverse.natDegree = P.natDegree := by
      apply le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [Polynomial.coeff_reverse, (show Polynomial.revAt P.natDegree k = k from Function.Embedding.coeFn_mk _ _ ▸ if_neg hk.not_ge), Polynomial.coeff_eq_zero_of_natDegree_lt hk])
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
      exact hP0
    have hQ_deg : Q.natDegree = P.natDegree := by
      dsimp [Q]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hP0), hPrev_deg]
    have hQ_monic : Q.Monic := by
      change Q.coeff Q.natDegree = 1
      rw [hQ_deg]
      simp [Q, Polynomial.coeff_reverse, inv_mul_cancel₀ hP0]
    have hQ_aeval : aeval ((u⁻¹ : Fqˣ) : Fq) Q = 0 := by
      dsimp [Q]
      rw [map_mul, aeval_C]
      suffices h : aeval ((u⁻¹ : Fqˣ) : Fq) P.reverse = 0 by rw [h, mul_zero]
      have hrev : aeval ((u⁻¹ : Fqˣ) : Fq) P.reverse =
          ((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree * aeval (u : Fq) P := by
        have hPsum : P = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow P
        have hPrev : P.reverse = ∑ i ∈ Finset.range (P.natDegree + 1),
            C (P.coeff (P.natDegree - i)) * X ^ i := by
          ext j
          simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hj : j ≤ P.natDegree
          · rw [Finset.sum_eq_single j (fun b _ hbj => if_neg hbj.symm)
              (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl,
              Polynomial.coeff_reverse, Polynomial.revAt_le hj]
          · rw [Finset.sum_eq_zero (fun b hb => if_neg (by
              have := Finset.mem_range.mp hb; omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt]
            rw [hPrev_deg]; omega
        have haP : aeval (u : Fq) P = ∑ i ∈ Finset.range (P.natDegree + 1),
            algebraMap (ZMod p) Fq (P.coeff i) * (u : Fq) ^ i := by
          conv_lhs => rw [hPsum]
          simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
        rw [haP]
        conv_lhs => rw [hPrev]
        simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
        rw [Finset.mul_sum]
        have hrefl := (Finset.sum_range_reflect (fun i =>
          algebraMap (ZMod p) Fq (P.coeff (P.natDegree - i)) * ((u⁻¹ : Fqˣ) : Fq) ^ i)
          (P.natDegree + 1)).symm
        refine hrefl.trans (Finset.sum_congr rfl fun i hi => ?_)
        have hile : i ≤ P.natDegree := by have := Finset.mem_range.mp hi; omega
        have hsub : P.natDegree + 1 - 1 - i = P.natDegree - i := by omega
        rw [hsub, Nat.sub_sub_self hile]
        have hpow_eq : ((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree * (u : Fq) ^ i =
            ((u⁻¹ : Fqˣ) : Fq) ^ (P.natDegree - i) := by
          have : P.natDegree = (P.natDegree - i) + i := (Nat.sub_add_cancel hile).symm
          conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rw [← mul_assoc, mul_comm (((u⁻¹ : Fqˣ) : Fq) ^ P.natDegree), mul_assoc, hpow_eq]
      rw [hrev, show aeval (u : Fq) P = 0 from minpoly.aeval (ZMod p) (u : Fq), mul_zero]
    have hQ_min : Q = minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq) := by
      have hint_inv : IsIntegral (ZMod p) ((u⁻¹ : Fqˣ) : Fq) := Algebra.IsIntegral.isIntegral _
      have hdvdQ : minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq) ∣ Q := minpoly.dvd _ _ hQ_aeval
      have hadj_eq : IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)} =
          IntermediateField.adjoin (ZMod p) {(u : Fq)} := by
        apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) (u : Fq))
        · have hm := inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) ((u⁻¹ : Fqˣ) : Fq))
          have hinv2 : (((u⁻¹ : Fqˣ) : Fq))⁻¹ = (u : Fq) := inv_eq_of_mul_eq_one_right (Units.inv_mul u)
          rwa [hinv2] at hm
      have hdeg_eq : (minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq)).natDegree = Q.natDegree := by
        rw [hQ_deg, ← IntermediateField.adjoin.finrank hint_inv, hadj_eq,
          IntermediateField.adjoin.finrank hint]
      rcases hdvdQ with ⟨R, hR⟩
      have hRnz : R ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hR, h0, mul_zero])
      have hRd : R.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hR
        rw [Polynomial.natDegree_mul (minpoly.ne_zero hint_inv) hRnz, hdeg_eq] at this; omega
      have hRm : R.Monic := by
        have : ((minpoly (ZMod p) ((u⁻¹ : Fqˣ) : Fq)) * R).leadingCoeff = 1 :=
          hR ▸ hQ_monic.leadingCoeff
        rwa [leadingCoeff_mul, (minpoly.monic hint_inv).leadingCoeff, one_mul] at this
      rw [hR, Polynomial.eq_one_of_monic_natDegree_zero hRm hRd, mul_one]
    have htr_inv : Algebra.trace (ZMod p) Fq ((u⁻¹ : Fqˣ) : Fq) =
        -((n / P.natDegree : ℕ) : ZMod p) * (P.coeff 1 * (P.coeff 0)⁻¹) := by
      have h1 := _root_.trace_eq_finrank_mul_minpoly_nextCoeff (ZMod p) ((u⁻¹ : Fqˣ) : Fq)
      rw [← hQ_min] at h1
      have hadj_eq : IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)} =
          IntermediateField.adjoin (ZMod p) {(u : Fq)} := by
        apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) (u : Fq))
        · have hm := inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) ((u⁻¹ : Fqˣ) : Fq))
          have hinv2 : (((u⁻¹ : Fqˣ) : Fq))⁻¹ = (u : Fq) := inv_eq_of_mul_eq_one_right (Units.inv_mul u)
          rwa [hinv2] at hm
      have hfr_q : Module.finrank
          (IntermediateField.adjoin (ZMod p) {((u⁻¹ : Fqˣ) : Fq)}) Fq = n / P.natDegree := by
        rw [hadj_eq]
        have htower := Module.finrank_mul_finrank (ZMod p)
          (IntermediateField.adjoin (ZMod p) {(u : Fq)}) Fq
        rw [IntermediateField.adjoin.finrank hint, hfr] at htower
        exact Nat.eq_div_of_mul_eq_right hPd_pos.ne' htower
      have hnc : Q.nextCoeff = (P.coeff 0)⁻¹ * P.coeff 1 := by
        rw [Polynomial.nextCoeff, if_neg (hQ_deg ▸ hPd_pos.ne'), hQ_deg]
        dsimp [Q]
        rw [coeff_C_mul, Polynomial.coeff_reverse,
          Polynomial.revAt_le (Nat.sub_le P.natDegree 1),
          show P.natDegree - (P.natDegree - 1) = 1 by omega]
      rw [h1, hfr_q, hnc]; ring
    refine ⟨Finset.mem_filter.mpr ⟨(mem_monicGood_iff p P.natDegree P).mpr ⟨hPm, rfl, hP0⟩, hPirr⟩,
      hdvd, ?_⟩
    unfold polyChar
    rw [if_neg hPd_pos.ne', exponential_nat_pow, map_add]
    have hsm : algebraMap (ZMod p) Fq c * ((u⁻¹ : Fqˣ) : Fq) = c • ((u⁻¹ : Fqˣ) : Fq) := (Algebra.smul_def c _).symm
    rw [hsm, LinearMap.map_smul, smul_eq_mul, htr_u, htr_inv]
    congr 1; ring
  have hcard_roots : ∀ m ∈ n.divisors, ∀ P ∈ irredGood p m,
      (Finset.univ.filter (fun u : Fqˣ => minpoly (ZMod p) (u : Fq) = P)).card = m := by
    intro m hm P hP
    have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
    rcases Finset.mem_filter.mp hP with ⟨hPmg, hPirr⟩
    rcases (mem_monicGood_iff p m P).mp hPmg with ⟨hPm, hPd, hP0⟩
    have : Fact (Irreducible P) := ⟨hPirr⟩
    let E := AdjoinRoot P
    have hfrE : Module.finrank (ZMod p) E = m := by
      rw [← hPd]; exact PowerBasis.finrank (AdjoinRoot.powerBasis hPirr.ne_zero)
    have hne_hom : Nonempty (E →ₐ[ZMod p] Fq) :=
      FiniteField.nonempty_algHom_of_finrank_dvd (by rwa [hfrE, hfr])
    rcases hne_hom with ⟨ι⟩
    let α : Fq := ι (AdjoinRoot.root P)
    have hα_root : aeval α P = 0 := by
      have hr : aeval (AdjoinRoot.root P) P = 0 := by simp [Polynomial.aeval_def, AdjoinRoot.eval₂_root]
      have := congrArg ι hr; rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
    have hPm_fq : (P.map (algebraMap (ZMod p) Fq)).Splits := by
      have hgal : IsGalois (ZMod p) Fq := inferInstance
      rw [← (minpoly.eq_of_irreducible_of_monic hPirr hα_root hPm).symm]
      exact IsGalois.splits (ZMod p) α
    have hsep : (P.map (algebraMap (ZMod p) Fq)).Separable :=
      (by have hs : (minpoly (ZMod p) α).Separable := Algebra.IsSeparable.isSeparable (ZMod p) α; rwa [← minpoly.eq_of_irreducible_of_monic hPirr hα_root hPm] at hs : P.Separable).map
    let R : Finset Fq := (P.map (algebraMap (ZMod p) Fq)).roots.toFinset
    have hRcard : R.card = m := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        Polynomial.Splits.natDegree_eq_card_roots hPm_fq |>.symm,
        Polynomial.natDegree_map, hPd]
    rw [← hRcard]
    refine Finset.card_bij (fun (u : Fqˣ) _ => (u : Fq))
      (fun u hu => by
        have hmu : minpoly (ZMod p) (u : Fq) = P := (Finset.mem_filter.mp hu).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPm.map _).ne_zero,
          Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← hmu]
        exact minpoly.aeval (ZMod p) (u : Fq))
      (fun u₁ _ u₂ _ h => Units.ext h)
      (fun x hx => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPm.map _).ne_zero,
          Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx
        have hxnz : x ≠ 0 := by
          rintro rfl
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hx
          exact hP0 ((algebraMap (ZMod p) Fq).injective (by simpa using hx))
        exact ⟨Units.mk0 x hxnz, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (minpoly.eq_of_irreducible_of_monic hPirr hx hPm).symm⟩, rfl⟩)
  unfold extKloosterman traceSum
  rw [finsum_eq_sum_of_fintype]
  let fib (m : ℕ) (P : (ZMod p)[X]) : Finset Fqˣ :=
    Finset.univ.filter (fun u : Fqˣ => minpoly (ZMod p) (u : Fq) = P)
  have hterm : ∀ m ∈ n.divisors, ∀ P ∈ irredGood p m,
      (m : ℂ) * polyChar p c P ^ (n / m) =
      ∑ u ∈ fib m P, exponential p (Algebra.trace (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) := fun m hm P hP => by
    have hdegP : P.natDegree = m := ((mem_monicGood_iff p m P).mp (Finset.mem_filter.mp hP).1).2.1
    have hcongr : ∑ u ∈ fib m P, exponential p (Algebra.trace (ZMod p) Fq
        ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) =
        ∑ _u ∈ fib m P, polyChar p c P ^ (n / m) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hmu : minpoly (ZMod p) (u : Fq) = P := (Finset.mem_filter.mp hu).2
      have h := (hmin_trace u).2.2
      rwa [hmu, hdegP] at h
    rw [hcongr, Finset.sum_const, hcard_roots m hm P hP, nsmul_eq_mul]
  calc ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m, (m : ℂ) * polyChar p c P ^ (n / m)
      = ∑ m ∈ n.divisors, ∑ P ∈ irredGood p m,
          ∑ u ∈ fib m P, exponential p (Algebra.trace (ZMod p) Fq
            ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun P hP => hterm m hm P hP
    _ = ∑ u : Fqˣ, exponential p (Algebra.trace (ZMod p) Fq
          ((u : Fq) + algebraMap (ZMod p) Fq c * (u⁻¹ : Fqˣ))) := by
        rw [Finset.sum_sigma']
        rw [← Finset.sum_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_sigma, fib, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rcases hmin_trace u with ⟨hirr, hdvd, _⟩
          exact ⟨⟨(minpoly (ZMod p) (u : Fq)).natDegree, minpoly (ZMod p) (u : Fq)⟩,
            ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hirr⟩, rfl⟩
        · intro x₁ hx₁ x₂ hx₂ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have hP : x₁.2 = x₂.2 :=
            (Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2
          have hm1 : x₁.2.natDegree = x₁.1 :=
            ((mem_monicGood_iff p x₁.1 x₁.2).mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).2.1
          have hm2 : x₂.2.natDegree = x₂.1 :=
            ((mem_monicGood_iff p x₂.1 x₂.2).mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2.1
          rcases x₁ with ⟨m₁, P₁⟩; rcases x₂ with ⟨m₂, P₂⟩
          dsimp at hP hm1 hm2; subst hP; subst hm1; exact hne (by subst hm2; rfl)

private lemma weil_prime_unit (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (c : ZMod p) (hc : c ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ))‖ ≤
      2 * Real.sqrt (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  set S : ℂ := ∑ u : (ZMod p)ˣ, exponential p ((u : ZMod p) + c * (u⁻¹ : (ZMod p)ˣ))
  rcases lCoeff_values p c hc with ⟨hA0, hA1, hA2, hA3⟩
  change lCoeff p c 1 = S at hA1
  rcases IsAlgClosed.exists_eq_mul_self (S ^ 2 - 4 * (p : ℂ)) with ⟨δ, hδ⟩
  let α : ℂ := (-S + δ) / 2
  let β : ℂ := (-S - δ) / 2
  have hsum_ab : α + β = -S := by dsimp [α, β]; ring
  have hprod_ab : α * β = (p : ℂ) := by
    dsimp [α, β]
    have : δ * δ = S ^ 2 - 4 * (p : ℂ) := hδ.symm
    linear_combination -this / 4
  have htrace_pow : ∀ n : ℕ, 1 ≤ n → traceSum p c n = -(α ^ n + β ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 1 =>
        have h1 := newton_polyChar p c (le_refl 1)
        simp only [Nat.cast_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
          Nat.sub_self, hA0, mul_one, hA1] at h1
        rw [← h1, pow_one, pow_one, hsum_ab, neg_neg]
      | 2 =>
        have h2 := newton_polyChar p c (show 1 ≤ 2 by omega)
        have hicc : Finset.Icc 1 2 = {1, 2} := by ext x; simp; omega
        rw [hicc, Finset.sum_pair (by omega)] at h2
        simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, Nat.sub_self, hA0, hA1, hA2,
          mul_one] at h2
        have ht1 : traceSum p c 1 = S := by
          rw [ih 1 (by omega) (le_refl 1), pow_one, pow_one, hsum_ab, neg_neg]
        rw [ht1] at h2
        have hsq : α ^ 2 + β ^ 2 = S ^ 2 - 2 * (p : ℂ) := by
          calc α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = S ^ 2 - 2 * (p : ℂ) := by rw [hsum_ab, hprod_ab]; ring
        rw [hsq]; linear_combination -h2
      | m + 3 =>
        have hm3 := newton_polyChar p c (show 1 ≤ m + 3 by omega)
        rw [hA3 (m + 3) (by omega), mul_zero] at hm3
        have hsplit : ∑ k ∈ Finset.Icc 1 (m + 3), traceSum p c k * lCoeff p c (m + 3 - k) =
            traceSum p c (m + 1) * (p : ℂ) + traceSum p c (m + 2) * S +
              traceSum p c (m + 3) := by
          have hsub : ({m + 1, m + 2, m + 3} : Finset ℕ) ⊆ Finset.Icc 1 (m + 3) := by
            intro x hx; simp at hx ⊢; omega
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
            simp only [show m + 3 - (m + 1) = 2 by omega, show m + 3 - (m + 2) = 1 by omega,
              Nat.sub_self, hA0, hA1, hA2, mul_one]
            ring
          · intro k hk hnot
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hA3 (m + 3 - k) (by omega), mul_zero]
        rw [hsplit, ih (m + 1) (by omega) (by omega), ih (m + 2) (by omega) (by omega)] at hm3
        have hrec_a : α ^ 2 + S * α + (p : ℂ) = 0 := by
          rw [← neg_eq_iff_eq_neg.mpr hsum_ab, ← hprod_ab]; ring
        have hrec_b : β ^ 2 + S * β + (p : ℂ) = 0 := by
          rw [← neg_eq_iff_eq_neg.mpr hsum_ab, ← hprod_ab]; ring
        have hrec : α ^ (m + 3) + β ^ (m + 3) + (α ^ (m + 2) + β ^ (m + 2)) * S +
            (α ^ (m + 1) + β ^ (m + 1)) * (p : ℂ) = 0 := by
          linear_combination α ^ (m + 1) * hrec_a + β ^ (m + 1) * hrec_b
        linear_combination -hm3 + hrec
  have hroot_le : ∀ (u v : ℂ), u * v = (p : ℂ) →
      (∀ k : ℕ, 2 ≤ k → ‖u ^ (2 * k) + v ^ (2 * k)‖ ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k) →
      ‖u‖ ≤ Real.sqrt (p : ℝ) := by
    intro u v huv hbd
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    by_contra hgt; push Not at hgt
    have hu_pos : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hgt
    have hsq_gt : (p : ℝ) < ‖u‖ ^ 2 := by
      calc (p : ℝ) = Real.sqrt (p : ℝ) ^ 2 := (Real.sq_sqrt hp_pos.le).symm
        _ < ‖u‖ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (p : ℝ)]) hgt
    have huv_norm : ‖u‖ * ‖v‖ = (p : ℝ) := by
      have := congrArg norm huv
      rwa [norm_mul, Complex.norm_natCast] at this
    have hv_sq : ‖v‖ ^ 2 < (p : ℝ) := by
      have hv_eq : ‖v‖ = (p : ℝ) / ‖u‖ := (eq_div_iff hu_pos.ne').mpr (by linarith)
      rw [hv_eq, div_pow, div_lt_iff₀ (sq_pos_of_pos hu_pos)]
      nlinarith
    set ρ : ℝ := ‖u‖ ^ 2 / (p : ℝ)
    have hρ_gt : 1 < ρ := (one_lt_div hp_pos).mpr hsq_gt
    have hρ_bdd : ∀ k : ℕ, 2 ≤ k → ρ ^ k ≤ 4 * (p : ℝ) ^ 2 + 1 := fun k hk => by
      have h1 := hbd k hk
      have h2 : ‖u‖ ^ (2 * k) - ‖v‖ ^ (2 * k) ≤ ‖u ^ (2 * k) + v ^ (2 * k)‖ := by
        have := norm_sub_norm_le (u ^ (2 * k)) (-v ^ (2 * k))
        simpa [sub_neg_eq_add, norm_pow] using this
      have hv_le : ‖v‖ ^ (2 * k) ≤ (p : ℝ) ^ k := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hv_sq.le k
      have hu_eq : ‖u‖ ^ (2 * k) = ρ ^ k * (p : ℝ) ^ k := by
        rw [pow_mul, ← mul_pow]; congr 1
        dsimp [ρ]; exact (div_mul_cancel₀ _ hp_pos.ne').symm
      have hpk_pos : 0 < (p : ℝ) ^ k := pow_pos hp_pos k
      have h3 : (ρ ^ k - 1) * (p : ℝ) ^ k ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := by linarith
      have h4 : ρ ^ k - 1 ≤ 4 * (p : ℝ) ^ 2 := le_of_mul_le_mul_right h3 hpk_pos
      linarith
    rcases exists_nat_gt ((4 * (p : ℝ) ^ 2 + 1) / (ρ - 1)) with ⟨K, hK⟩
    let k := max K 2
    have hk2 : 2 ≤ k := le_max_right K 2
    have hbern : 1 + (k : ℝ) * (ρ - 1) ≤ ρ ^ k := by
      have := one_add_mul_sub_le_pow (a := ρ) (by linarith) k
      linarith
    have hk_gt : 4 * (p : ℝ) ^ 2 + 1 < (k : ℝ) * (ρ - 1) := by
      have hsub_pos : 0 < ρ - 1 := sub_pos.mpr hρ_gt
      have hKle : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left K 2)
      calc 4 * (p : ℝ) ^ 2 + 1 < (K : ℝ) * (ρ - 1) := (div_lt_iff₀ hsub_pos).mp hK
        _ ≤ (k : ℝ) * (ρ - 1) := mul_le_mul_of_nonneg_right hKle hsub_pos.le
    linarith [hρ_bdd k hk2]
  have hbd_ab : ∀ k : ℕ, 2 ≤ k →
      ‖α ^ (2 * k) + β ^ (2 * k)‖ ≤ 4 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := fun k hk => by
    have heq : -(α ^ (2 * k) + β ^ (2 * k)) = extKloosterman p (2 * k) c := by
      rw [← htrace_pow (2 * k) (by omega), traceSum_eq_extKloosterman p c (by omega)]
    rw [← norm_neg, heq]
    exact norm_extKloosterman_even_le p hp3 c hk
  have hα : ‖α‖ ≤ Real.sqrt (p : ℝ) := hroot_le α β hprod_ab hbd_ab
  have hβ : ‖β‖ ≤ Real.sqrt (p : ℝ) :=
    hroot_le β α (mul_comm β α ▸ hprod_ab) (fun k hk => by rw [add_comm]; exact hbd_ab k hk)
  calc ‖S‖ = ‖-(α + β)‖ := by rw [hsum_ab, neg_neg]
    _ = ‖α + β‖ := norm_neg _
    _ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
    _ ≤ 2 * Real.sqrt (p : ℝ) := by linarith

private lemma weil_prime_coprime (p : ℕ) [hp : Fact p.Prime] (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖kloosterman a b p‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  by_cases hp2 : p = 2
  · subst hp2
    calc ‖kloosterman a b 2‖
        ≤ ∑ u : (ZMod 2)ˣ, ‖exponential 2 ((a : ZMod 2) * (u : ZMod 2) +
            (b : ZMod 2) * (u⁻¹ : (ZMod 2)ˣ))‖ := norm_sum_le _ _
      _ = (Fintype.card (ZMod 2)ˣ : ℝ) := by simp only [norm_exponential, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ (2 : ℝ) := by
          exact_mod_cast (Fintype.card_le_of_injective (Units.val : (ZMod 2)ˣ → ZMod 2)
            Units.val_injective).trans (le_of_eq (ZMod.card 2))
      _ ≤ 2 * Real.sqrt (2 : ℝ) := by
          have : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
  · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    by_cases hb0 : (b : ZMod p) = 0
    · have hram : kloosterman a b p = -1 := by
        unfold kloosterman
        simp only [hb0, zero_mul, add_zero]
        have htot := sum_exponential p (a : ZMod p)
        rw [if_neg ha0] at htot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), mul_zero,
          exponential_zero] at htot
        have hbij : ∑ u : (ZMod p)ˣ, exponential p ((a : ZMod p) * (u : ZMod p)) =
            ∑ x ∈ Finset.univ.erase (0 : ZMod p), exponential p ((a : ZMod p) * x) :=
          Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
            (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
            (fun u₁ _ u₂ _ h => Units.ext h)
            (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]; linear_combination htot
      rw [hram, norm_neg, norm_one]
      have : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp.out.pos)
      linarith
    · let ua : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
      let c : ZMod p := (a : ZMod p) * (b : ZMod p)
      have hc : c ≠ 0 := mul_ne_zero ha0 hb0
      have hrescale : kloosterman a b p =
          ∑ v : (ZMod p)ˣ, exponential p ((v : ZMod p) + c * (v⁻¹ : (ZMod p)ˣ)) := by
        unfold kloosterman
        symm
        refine (Equiv.sum_comp (Equiv.mulLeft ua)
          (fun v : (ZMod p)ˣ => exponential p ((v : ZMod p) + c * (v⁻¹ : (ZMod p)ˣ)))).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        have haua : (a : ZMod p) * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv ua
        calc ((ua * u : (ZMod p)ˣ) : ZMod p) + c * (((ua * u)⁻¹ : (ZMod p)ˣ) : ZMod p)
            = (a : ZMod p) * (u : ZMod p) +
              ((a : ZMod p) * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((b : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
              simp only [Units.val_mul, mul_inv_rev, ua, c, Units.val_mk0]; ring
          _ = (a : ZMod p) * (u : ZMod p) + (b : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
              rw [haua, one_mul]
      rw [hrescale]
      exact weil_prime_unit p hp3 c hc

end WeilPrime

/-! ### Section 3: Estermann prime-power bound and CRT multiplicativity -/

private lemma card_sq_eq_prime_pow_le (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
    (c : ZMod (p ^ m)) :
    letI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    (Finset.univ.filter (fun v : (ZMod (p ^ m))ˣ => (v : ZMod (p ^ m)) ^ 2 = c)).card ≤
      if p = 2 then (if m = 1 then 1 else if m = 2 then 2 else 4) else 2 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  set S := Finset.univ.filter (fun v : (ZMod (p ^ m))ˣ => (v : ZMod (p ^ m)) ^ 2 = c)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨v₀, hv₀⟩
    have hv₀_sq : (v₀ : ZMod (p ^ m)) ^ 2 = c := (Finset.mem_filter.mp hv₀).2
    have hcop_v₀ : Nat.Coprime (v₀ : ZMod (p ^ m)).val p := by
      have h1 : IsUnit (v₀ : ZMod (p ^ m)) := v₀.isUnit
      have hcop_pm : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ m) :=
        (ZMod.val_coe_unit_coprime v₀)
      exact hcop_pm.coprime_dvd_right (dvd_pow_self p (by omega))
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      by_cases hm1 : m = 1
      · subst hm1; rw [if_pos rfl]
        refine (Finset.card_le_univ _).trans ?_
        have : Fintype.card (ZMod (2 ^ 1))ˣ = 1 := by
          rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime Nat.prime_two]
        omega
      · rw [if_neg hm1]
        by_cases hm2 : m = 2
        · subst hm2; rw [if_pos rfl]
          refine (Finset.card_le_univ _).trans ?_
          have : Fintype.card (ZMod (2 ^ 2))ˣ = 2 := by
            rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
            norm_num
          omega
        · rw [if_neg hm2]
          have hm3 : 3 ≤ m := by omega
          let half : ZMod (2 ^ m) := ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
          let T : Finset (ZMod (2 ^ m)) :=
            {(v₀ : ZMod (2 ^ m)), -(v₀ : ZMod (2 ^ m)),
             (v₀ : ZMod (2 ^ m)) + half, -(v₀ : ZMod (2 ^ m)) + half}
          have hsub : S.image (Units.val : (ZMod (2 ^ m))ˣ → ZMod (2 ^ m)) ⊆ T := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            have hsq : (v : ZMod (2 ^ m)) ^ 2 = (v₀ : ZMod (2 ^ m)) ^ 2 := by
              rw [(Finset.mem_filter.mp hv).2, hv₀_sq]
            let a : ℤ := ((v : ZMod (2 ^ m)).val : ℤ)
            let b : ℤ := ((v₀ : ZMod (2 ^ m)).val : ℤ)
            have hdvd : ((2 : ℤ) ^ m) ∣ (a - b) * (a + b) := by
              change ((2 ^ m : ℕ) : ℤ) ∣ _
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              simp only [a, b, Int.cast_natCast, ZMod.natCast_zmod_val]
              linear_combination hsq
            have hb_odd : ¬ (2 : ℤ) ∣ b := by
              intro h2
              have : 2 ∣ (v₀ : ZMod (2 ^ m)).val := Int.ofNat_dvd.mp h2
              have := Nat.dvd_gcd this (dvd_refl 2)
              rw [hcop_v₀.gcd_eq_one] at this; omega
            have hnot4 : ¬ ((4 : ℤ) ∣ (a - b) ∧ (4 : ℤ) ∣ (a + b)) := by
              rintro ⟨h1, h2⟩
              have h2b : (4 : ℤ) ∣ 2 * b := by
                have := dvd_sub h2 h1
                simpa [show (a + b) - (a - b) = 2 * b by ring] using this
              rcases h2b with ⟨q, hq⟩
              exact hb_odd ⟨q, by omega⟩
            have hhalf_dvd : ∀ d : ℤ, ((2 : ℤ) ^ (m - 1)) ∣ d →
                (d : ZMod (2 ^ m)) = 0 ∨ (d : ZMod (2 ^ m)) = half := fun d hd => by
              rcases hd with ⟨q, rfl⟩
              rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · left
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                refine ⟨k, ?_⟩
                have : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ (m - 1) * 2 := by
                  push_cast; rw [← pow_succ, show m - 1 + 1 = m by omega]
                rw [this]; ring
              · right
                have hdiff : ((((2 : ℤ) ^ (m - 1) * (2 * k + 1) : ℤ)) : ZMod (2 ^ m)) - half = 0 := by
                  dsimp [half]
                  have hpm : (2 : ℤ) ^ (m - 1) * 2 = ((2 ^ m : ℕ) : ℤ) := by
                    push_cast; rw [← pow_succ, show m - 1 + 1 = m by omega]
                  have heq : ((((2 : ℤ) ^ (m - 1) * (2 * k + 1) : ℤ)) : ZMod (2 ^ m)) -
                      ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
                      ((((2 ^ m : ℕ) : ℤ) * k : ℤ) : ZMod (2 ^ m)) := by
                    rw [← hpm]; push_cast; ring
                  rw [heq, ZMod.intCast_zmod_eq_zero_iff_dvd]
                  exact dvd_mul_right _ _
                exact sub_eq_zero.mp hdiff
            have h2dvd_each : ¬ (4 : ℤ) ∣ (a - b) → ((2 : ℤ) ^ (m - 1)) ∣ (a + b) := fun hn4 => by
              by_cases h2 : (2 : ℤ) ∣ (a - b)
              · rcases h2 with ⟨k, hk⟩
                have hk_odd : IsCoprime k ((2 : ℤ) ^ (m - 1)) := by
                  refine IsCoprime.pow_right ?_
                  have hnd : ¬ (2 : ℤ) ∣ k := fun ⟨l, hl⟩ => hn4 ⟨l, by rw [hk, hl]; ring⟩
                  exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr hnd |>.symm
                have hd2 : (2 : ℤ) * (2 : ℤ) ^ (m - 1) ∣ (2 : ℤ) * (k * (a + b)) := by
                  have hpm : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
                    rw [← pow_succ', show m - 1 + 1 = m by omega]
                  rw [← hpm, show 2 * (k * (a + b)) = (a - b) * (a + b) by rw [hk]; ring]
                  exact hdvd
                exact hk_odd.symm.dvd_of_dvd_mul_left (mul_dvd_mul_iff_left (by norm_num) |>.mp hd2)
              · have hcop : IsCoprime (a - b) ((2 : ℤ) ^ m) :=
                  ((Prime.coprime_iff_not_dvd Int.prime_two).mpr h2).symm.pow_right
                exact (pow_dvd_pow 2 (Nat.sub_le m 1)).trans (hcop.symm.dvd_of_dvd_mul_left hdvd)
            have h2dvd_sym : ¬ (4 : ℤ) ∣ (a + b) → ((2 : ℤ) ^ (m - 1)) ∣ (a - b) := fun hn4 => by
              rw [mul_comm] at hdvd
              by_cases h2 : (2 : ℤ) ∣ (a + b)
              · rcases h2 with ⟨k, hk⟩
                have hnd : ¬ (2 : ℤ) ∣ k := fun ⟨l, hl⟩ => hn4 ⟨l, by rw [hk, hl]; ring⟩
                have hk_odd : IsCoprime ((2 : ℤ) ^ (m - 1)) k :=
                  ((Prime.coprime_iff_not_dvd Int.prime_two).mpr hnd).pow_left
                have hd2 : (2 : ℤ) * (2 : ℤ) ^ (m - 1) ∣ (2 : ℤ) * (k * (a - b)) := by
                  have hpm : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
                    rw [← pow_succ', show m - 1 + 1 = m by omega]
                  rw [← hpm, show 2 * (k * (a - b)) = (a + b) * (a - b) by rw [hk]; ring]
                  exact hdvd
                exact hk_odd.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by norm_num)).mp hd2)
              · have hcop : IsCoprime ((2 : ℤ) ^ m) (a + b) :=
                  ((Prime.coprime_iff_not_dvd Int.prime_two).mpr h2).pow_left
                exact (pow_dvd_pow 2 (Nat.sub_le m 1)).trans (hcop.dvd_of_dvd_mul_left hdvd)
            have ha_cast : (a : ZMod (2 ^ m)) = (v : ZMod (2 ^ m)) := by simp [a]
            have hb_cast : (b : ZMod (2 ^ m)) = (v₀ : ZMod (2 ^ m)) := by simp [b]
            simp only [T, Finset.mem_insert, Finset.mem_singleton]
            by_cases h4 : (4 : ℤ) ∣ (a - b)
            · have hn4 : ¬ (4 : ℤ) ∣ (a + b) := fun h => hnot4 ⟨h4, h⟩
              rcases hhalf_dvd (a - b) (h2dvd_sym hn4) with h0 | hh
              · rw [Int.cast_sub, ha_cast, hb_cast] at h0
                exact Or.inl (sub_eq_zero.mp h0)
              · rw [Int.cast_sub, ha_cast, hb_cast] at hh
                exact Or.inr (Or.inr (Or.inl (by linear_combination hh)))
            · rcases hhalf_dvd (a + b) (h2dvd_each h4) with h0 | hh
              · rw [Int.cast_add, ha_cast, hb_cast] at h0
                exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h0))
              · rw [Int.cast_add, ha_cast, hb_cast] at hh
                exact Or.inr (Or.inr (Or.inr (by linear_combination hh)))
          calc S.card = (S.image (Units.val : (ZMod (2 ^ m))ˣ → ZMod (2 ^ m))).card :=
                (Finset.card_image_of_injective _ Units.val_injective).symm
            _ ≤ T.card := Finset.card_le_card hsub
            _ ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))))
    · rw [if_neg hp2]
      have hp_odd : ¬ 2 ∣ p := fun h2 =>
        hp2 ((hp.out.eq_one_or_self_of_dvd 2 h2).resolve_left (by omega)).symm
      let T : Finset (ZMod (p ^ m)) := {(v₀ : ZMod (p ^ m)), -(v₀ : ZMod (p ^ m))}
      have hsub : S.image (Units.val : (ZMod (p ^ m))ˣ → ZMod (p ^ m)) ⊆ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hsq : (v : ZMod (p ^ m)) ^ 2 = (v₀ : ZMod (p ^ m)) ^ 2 := by
          rw [(Finset.mem_filter.mp hv).2, hv₀_sq]
        let a : ℤ := ((v : ZMod (p ^ m)).val : ℤ)
        let b : ℤ := ((v₀ : ZMod (p ^ m)).val : ℤ)
        have hdvd : ((p : ℤ) ^ m) ∣ (a - b) * (a + b) := by
          change ((p ^ m : ℕ) : ℤ) ∣ _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [a, b, Int.cast_natCast, ZMod.natCast_zmod_val]
          linear_combination hsq
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        have hnot_both : ¬ ((p : ℤ) ∣ (a - b) ∧ (p : ℤ) ∣ (a + b)) := by
          rintro ⟨h1, h2⟩
          have h2b : (p : ℤ) ∣ 2 * b := by
            simpa [show (a + b) - (a - b) = 2 * b by ring] using dvd_sub h2 h1
          rcases hp_int.dvd_or_dvd h2b with h2p | hpb
          · have hp2 : p ≤ 2 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h2p)
            have hpeq : p = 2 := le_antisymm hp2 hp.out.two_le
            exact hp_odd ⟨1, by omega⟩
          · have hpb' : p ∣ (v₀ : ZMod (p ^ m)).val := Int.ofNat_dvd.mp hpb
            exact hp.out.not_dvd_one (hcop_v₀.gcd_eq_one ▸ Nat.dvd_gcd hpb' (dvd_refl p))
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : (p : ℤ) ∣ (a - b)
        · have h2 : ¬ (p : ℤ) ∣ (a + b) := fun h => hnot_both ⟨h1, h⟩
          have hcop : IsCoprime ((p : ℤ) ^ m) (a + b) :=
            ((Prime.coprime_iff_not_dvd hp_int).mpr h2).pow_left
          rw [mul_comm] at hdvd
          have hd : ((p : ℤ) ^ m) ∣ (a - b) := hcop.dvd_of_dvd_mul_left hdvd
          have hz : ((a - b : ℤ) : ZMod (p ^ m)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hd)
          simp only [Int.cast_sub, a, b, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
          exact Or.inl (sub_eq_zero.mp hz)
        · have hcop : IsCoprime ((p : ℤ) ^ m) (a - b) :=
            ((Prime.coprime_iff_not_dvd hp_int).mpr h1).pow_left
          have hd : ((p : ℤ) ^ m) ∣ (a + b) := hcop.dvd_of_dvd_mul_left hdvd
          have hz : ((a + b : ℤ) : ZMod (p ^ m)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hd)
          simp only [Int.cast_add, a, b, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
          exact Or.inr (eq_neg_of_add_eq_zero_left hz)
      calc S.card = (S.image (Units.val : (ZMod (p ^ m))ˣ → ZMod (p ^ m))).card :=
            (Finset.card_image_of_injective _ Units.val_injective).symm
        _ ≤ T.card := Finset.card_le_card hsub
        _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    split_ifs <;> omega

private lemma norm_quad_gauss_sum (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α β : ZMod p) (hα : α ≠ 0) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ‖∑ z : ZMod p, exponential p (α * z ^ 2 + β * z)‖ = Real.sqrt (p : ℝ) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hd; omega
  set G : ℂ := ∑ z : ZMod p, exponential p (α * z ^ 2 + β * z)
  have hconj : ∀ x : ZMod p, starRingEnd ℂ (exponential p x) = exponential p (-x) := fun x => by
    have h1 : exponential p x * starRingEnd ℂ (exponential p x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exponential]; simp
    have h2 : exponential p x * exponential p (-x) = 1 := by
      rw [← exponential_add, add_neg_cancel, exponential_zero]
    exact mul_left_cancel₀ (fun h0 => by have := norm_exponential p x; simp [h0] at this)
      (h1.trans h2.symm)
  have hGsq : (‖G‖ : ℂ) ^ 2 = (p : ℂ) := by
    have hnorm : (‖G‖ : ℂ) ^ 2 = G * starRingEnd ℂ G := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnorm]
    dsimp [G]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, hconj, ← exponential_add]
    have hsub : ∑ x : ZMod p, ∑ y : ZMod p,
        exponential p (α * x ^ 2 + β * x + -(α * y ^ 2 + β * y)) =
        ∑ h : ZMod p, ∑ y : ZMod p,
          exponential p (α * (y + h) ^ 2 + β * (y + h) + -(α * y ^ 2 + β * y)) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ =>
        (Equiv.sum_comp (Equiv.addLeft y) (fun x =>
          exponential p (α * x ^ 2 + β * x + -(α * y ^ 2 + β * y)))).symm
    rw [hsub]
    have hsimp : ∀ h : ZMod p,
        ∑ y : ZMod p, exponential p (α * (y + h) ^ 2 + β * (y + h) + -(α * y ^ 2 + β * y)) =
        exponential p (α * h ^ 2 + β * h) *
          ∑ y : ZMod p, exponential p ((2 * α * h) * y) := fun h => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← exponential_add]; congr 1; ring
    simp_rw [hsimp, sum_exponential]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp [exponential_zero]
    · intro h _ hh0
      rw [if_neg (mul_ne_zero (mul_ne_zero h2nz hα) hh0), mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hreal : ‖G‖ ^ 2 = (p : ℝ) := Complex.ofReal_injective (by push_cast; exact hGsq)
  rw [← Real.sqrt_sq (norm_nonneg G), hreal]

private lemma exp_prime_pow_shift (p : ℕ) [hp : Fact p.Prime] {r s : ℕ} (hs : s ≤ r) (x : ℤ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    let : NeZero (p ^ (r - s)) := ⟨pow_ne_zero (r - s) hp.out.ne_zero⟩
    exponential (p ^ r) ((((p ^ s : ℕ) : ℤ) * x : ℤ) : ZMod (p ^ r)) =
      exponential (p ^ (r - s)) (x : ZMod (p ^ (r - s))) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let : NeZero (p ^ (r - s)) := ⟨pow_ne_zero (r - s) hp.out.ne_zero⟩
  rw [exp_zmod_eq_int, exp_zmod_eq_int]
  congr 2
  have hpr : (p : ℝ) ^ r = (p : ℝ) ^ s * (p : ℝ) ^ (r - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have hps_nz : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hprs_nz : (p : ℝ) ^ (r - s) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hreal : 2 * Real.pi * ((p : ℝ) ^ s * (x : ℝ)) / (p : ℝ) ^ r =
      2 * Real.pi * (x : ℝ) / (p : ℝ) ^ (r - s) := by
    rw [hpr]; field_simp
  push_cast; exact_mod_cast hreal

private lemma units_lift_bij (p : ℕ) [hp : Fact p.Prime] {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (f : (ZMod (p ^ r))ˣ → ℂ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    let : NeZero (p ^ (r - k)) := ⟨pow_ne_zero (r - k) hp.out.ne_zero⟩
    ∑ u : (ZMod (p ^ r))ˣ, f u =
      ∑ v : (ZMod (p ^ k))ˣ, ∑ y : ZMod (p ^ (r - k)),
        let uval : ZMod (p ^ r) :=
          ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
            (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))
        if hu : IsUnit uval then f hu.unit else 0 := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  let : NeZero (p ^ (r - k)) := ⟨pow_ne_zero (r - k) hp.out.ne_zero⟩
  dsimp only
  have hmk_unit : ∀ (v : (ZMod (p ^ k))ˣ) (y : ZMod (p ^ (r - k))),
      IsUnit (((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
        (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r)))) := fun v y => by
    have hv_cop : Nat.Coprime (v : ZMod (p ^ k)).val p :=
      (ZMod.val_coe_unit_coprime v).coprime_dvd_right (dvd_pow_self p (by omega))
    have hv_u : IsUnit ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hv_cop.pow_right r)
    have hnil : IsNilpotent (((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r))) := by
      refine ⟨r, ?_⟩
      rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
      have hdvd : p ^ r ∣ p ^ (k * r) := pow_dvd_pow p (by nlinarith)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
    exact hv_u.mul hnil.isUnit_one_add
  symm
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij
    (fun q _ => (hmk_unit q.1 q.2).unit)
    (fun _ _ => Finset.mem_univ _)
    (fun q₁ _ q₂ _ heq => by
      have hval : ((q₁.1 : ZMod (p ^ k)).val : ZMod (p ^ r)) *
          (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (q₁.2.val : ZMod (p ^ r))) =
          ((q₂.1 : ZMod (p ^ k)).val : ZMod (p ^ r)) *
          (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (q₂.2.val : ZMod (p ^ r))) := by
        simpa using congrArg (Units.val : (ZMod (p ^ r))ˣ → ZMod (p ^ r)) heq
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k))) hval
      simp only [map_mul, map_add, map_one, map_natCast, ZMod.natCast_self, zero_mul,
        add_zero, mul_one, ZMod.natCast_zmod_val] at hcast
      have hv_eq : q₁.1 = q₂.1 := Units.ext hcast
      rcases q₁ with ⟨v₁, y₁⟩; rcases q₂ with ⟨v₂, y₂⟩
      simp only at hv_eq hval
      subst hv_eq
      have hv_cop : Nat.Coprime (v₁ : ZMod (p ^ k)).val (p ^ r) :=
        ((ZMod.val_coe_unit_coprime v₁).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right r
      have hv_u : IsUnit ((v₁ : ZMod (p ^ k)).val : ZMod (p ^ r)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hv_cop
      have h1 := hv_u.mul_left_cancel hval
      have h2 : ((p ^ k : ℕ) : ZMod (p ^ r)) * ((y₁.val : ZMod (p ^ r)) - (y₂.val : ZMod (p ^ r))) = 0 := by
        linear_combination h1
      have hdvd : (p ^ r : ℤ) ∣ (p ^ k : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
        change ((p ^ r : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa using h2
      have hdvd' : (p : ℤ) ^ k * (p : ℤ) ^ (r - k) ∣ (p : ℤ) ^ k * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
        rwa [← pow_add, Nat.add_sub_of_le hkr]
      have hd2 : (p : ℤ) ^ (r - k) ∣ ((y₁.val : ℤ) - (y₂.val : ℤ)) :=
        (mul_dvd_mul_iff_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mp hdvd'
      have hyz : (y₁ : ZMod (p ^ (r - k))) = y₂ := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub (y₂.val : ℤ) (y₁.val : ℤ) (p ^ (r - k))).mpr hd2
        simpa using this.symm
      exact Prod.ext rfl hyz)
    (fun u _ => by
      let proj : (ZMod (p ^ r))ˣ →* (ZMod (p ^ k))ˣ :=
        Units.map (ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k))).toMonoidHom
      let v : (ZMod (p ^ k))ˣ := proj u
      have hv_cop : Nat.Coprime (v : ZMod (p ^ k)).val (p ^ r) :=
        ((ZMod.val_coe_unit_coprime v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right r
      let uv : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime _ hv_cop
      let w : ZMod (p ^ r) := ((uv⁻¹ * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) - 1
      have hw_mod : ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k)) w = 0 := by
        have huv : ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k)) (uv : ZMod (p ^ r)) =
            (v : ZMod (p ^ k)) := by
          simp [uv, ZMod.coe_unitOfCoprime]
        have hu_c : ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k)) (u : ZMod (p ^ r)) =
            (v : ZMod (p ^ k)) := rfl
        have hinv : ZMod.castHom (pow_dvd_pow p hkr) (ZMod (p ^ k)) ((uv⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) =
            ((v⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
          refine v.isUnit.mul_left_cancel ?_
          rw [← huv, ← map_mul, Units.mul_inv, map_one, huv, Units.mul_inv]
        simp [w, map_sub, map_mul, map_one, hinv, hu_c]
      have hdvd_w : p ^ k ∣ w.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using hw_mod
      let y : ZMod (p ^ (r - k)) := ((w.val / p ^ k : ℕ) : ZMod (p ^ (r - k)))
      have hy_eq : y.val = w.val / p ^ k := by
        apply ZMod.val_natCast_of_lt
        have hlt : w.val < p ^ k * p ^ (r - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkr]; exact w.val_lt
        exact Nat.div_lt_of_lt_mul hlt
      refine ⟨(v, y), Finset.mem_univ _, ?_⟩
      ext
      change ((v : ZMod (p ^ k)).val : ZMod (p ^ r)) *
        (1 + ((p ^ k : ℕ) : ZMod (p ^ r)) * (y.val : ZMod (p ^ r))) = (u : ZMod (p ^ r))
      rw [hy_eq, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd_w, ZMod.natCast_zmod_val]
      have : 1 + w = ((uv⁻¹ * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by dsimp [w]; ring
      rw [this]
      change (uv : ZMod (p ^ r)) * (((uv⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))) = _
      rw [← mul_assoc, Units.mul_inv, one_mul])
    (fun q _ => dif_pos (hmk_unit q.1 q.2))

private lemma estermann_odd_prime_odd_pow (p : ℕ) [hp : Fact p.Prime] (hp_two : p ≠ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (ua : (ZMod (p ^ m))ˣ)
    (hua : (ua : ZMod (p ^ m)) = (a : ZMod (p ^ m))) :
    letI : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    ((p ^ m : ℕ) : ℝ) * ‖∑ v ∈ Finset.univ.filter (fun v : (ZMod (p ^ (m + 1)))ˣ =>
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
        let hv_cop : Nat.Coprime (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((ZMod.val_coe_unit_coprime v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))‖ ≤
      ((2 * m + 1 + 1 : ℕ) : ℝ) * (((p ^ m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
  let : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro c
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  let R := Finset.univ.filter (fun v₀ : (ZMod (p ^ m))ˣ => (v₀ : ZMod (p ^ m)) ^ 2 = c)
  have hR_le : R.card ≤ 2 := by
    have := card_sq_eq_prime_pow_le p m hm1 c
    rwa [if_neg hp_two] at this
  have hrewrite : (∑ v ∈ Finset.univ.filter (fun v : (ZMod (p ^ (m + 1)))ˣ =>
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
        let hv_cop : Nat.Coprime (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((ZMod.val_coe_unit_coprime v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))) =
      ∑ v₀ ∈ R, ∑ z : ZMod p,
        let hv0_cop : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
          ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv0_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2)) := by
    rw [Finset.sum_filter]
    have hl := units_lift_bij p hm1 (Nat.le_succ m) (fun v : (ZMod (p ^ (m + 1)))ˣ =>
      if (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
        (v : ZMod (p ^ (m + 1)))) ^ 2 = c then
        let hv_cop : Nat.Coprime (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
          ((ZMod.val_coe_unit_coprime v).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))
      else 0)
    rw [hl]
    have hsub_p : m + 1 - m = 1 := by omega
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    have hcast_eq : ∀ z : ZMod (p ^ (m + 1 - m)),
        let uval : ZMod (p ^ (m + 1)) :=
          ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (z.val : ZMod (p ^ (m + 1))))
        ∃ hu : IsUnit uval,
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
            (hu.unit : ZMod (p ^ (m + 1))) = (v₀ : ZMod (p ^ m)) := fun z => by
      have hv0_c : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ (m + 1)) :=
        ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      have hu1 : IsUnit (((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1)))) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hv0_c
      have hnil : IsNilpotent (((p ^ m : ℕ) : ZMod (p ^ (m + 1))) *
          (z.val : ZMod (p ^ (m + 1)))) := by
        refine ⟨2, ?_⟩
        rw [mul_pow, ← Nat.cast_pow, ← pow_mul,
          (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega)), zero_mul]
      refine ⟨hu1.mul hnil.isUnit_one_add, ?_⟩
      change ZMod.castHom _ _ (((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (m + 1))) *
        (1 + ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (z.val : ZMod (p ^ (m + 1))))) = _
      rw [map_mul, map_add, map_one, map_mul, map_natCast, map_natCast,
        ZMod.natCast_self, zero_mul, add_zero, mul_one, ZMod.natCast_zmod_val]
    by_cases hv₀ : (v₀ : ZMod (p ^ m)) ^ 2 = c
    · rw [if_pos hv₀]
      let eZ : ZMod (p ^ (m + 1 - m)) ≃ ZMod p :=
        (ZMod.ringEquivCongr (by rw [hsub_p, pow_one])).toEquiv
      refine Finset.sum_bij (fun z _ => eZ z) (fun _ _ => Finset.mem_univ _)
        (fun z₁ _ z₂ _ h => eZ.injective h)
        (fun w _ => ⟨eZ.symm w, Finset.mem_univ _, eZ.apply_symm_apply w⟩)
        (fun z _ => ?_)
      rcases hcast_eq z with ⟨hu, huc⟩
      rw [dif_pos hu, if_pos (by rw [huc, hv₀])]
      have hzval : (eZ z).val = z.val := by
        have hcongr : ∀ {k l : ℕ} (hkl : k = l) (x : ZMod k),
            (ZMod.ringEquivCongr hkl x).val = x.val := by
          intro k l hkl x; subst hkl; simp only [ZMod.ringEquivCongr_refl, RingEquiv.refl_apply]
        exact hcongr (by rw [hsub_p, pow_one]) z
      have hv0_cop : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
        ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv0_cop
      have hv_cop : Nat.Coprime (hu.unit : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
        ((ZMod.val_coe_unit_coprime hu.unit).coprime_dvd_right
          (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
      have hmod_m1 : ((hu.unit : ZMod (p ^ (m + 1))).val : ℤ) ≡
          ((v₀ : ZMod (p ^ m)).val : ℤ) * (1 + (p ^ m : ℤ) * (z.val : ℤ))
          [ZMOD (p ^ (m + 1) : ℤ)] := by
        change _ ≡ _ [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)]
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        rfl
      rcases hmod_m1.symm.dvd with ⟨q, hq⟩
      set pm : ZMod (p ^ (2 * m + 1)) := ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1)))
      set pm1 : ZMod (p ^ (2 * m + 1)) := ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1)))
      set zv : ZMod (p ^ (2 * m + 1)) := (z.val : ZMod (p ^ (2 * m + 1)))
      set t : ZMod (p ^ (2 * m + 1)) :=
        pm * zv + pm1 * (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      have huv_eq : (uv : ZMod (p ^ (2 * m + 1))) = (uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t) := by
        have hq' : ((hu.unit : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) =
            ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) * (1 + pm * zv) +
            pm1 * (q : ZMod (p ^ (2 * m + 1))) := by
          have := congrArg (Int.cast : ℤ → ZMod (p ^ (2 * m + 1))) hq
          push_cast [pm, pm1, zv] at this ⊢
          linear_combination this
        change ((hu.unit : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) = _
        rw [hq']
        have huv0_v : ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) =
            (uv0 : ZMod (p ^ (2 * m + 1))) := rfl
        have hmul : (uv0 : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 1 :=
          Units.mul_inv uv0
        dsimp [t]; rw [huv0_v]
        linear_combination -pm1 * (q : ZMod (p ^ (2 * m + 1))) * hmul
      have ht_sq : t ^ 2 = ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * zv ^ 2 := by
        have h1 : pm * pm1 = 0 := by
          dsimp [pm, pm1]; rw [← Nat.cast_mul, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega, ZMod.natCast_self]
        have h2 : pm1 * pm1 = 0 := by
          dsimp [pm1]; rw [← Nat.cast_mul, ← pow_add,
            (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))]
        have h3 : pm * pm = ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) := by
          dsimp [pm]; rw [← Nat.cast_mul, ← pow_add, ← two_mul]
        set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
        have hexp : (pm * zv + pm1 * r0) ^ 2 =
            (pm * pm) * zv ^ 2 + (pm * pm1) * (2 * zv * r0) + (pm1 * pm1) * r0 ^ 2 := by ring
        have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
        rw [hteq, hexp, h1, h2, h3]; ring
      have ht_cube : t ^ 3 = 0 := by
        have h3eq : t ^ 3 = t ^ 2 * t := by ring
        rw [h3eq, ht_sq]
        have h1 : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * pm = 0 := by
          dsimp [pm]; rw [← Nat.cast_mul, ← pow_add,
            (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))]
        have h2 : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) * pm1 = 0 := by
          dsimp [pm1]; rw [← Nat.cast_mul, ← pow_add,
            (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))]
        set p2m : ZMod (p ^ (2 * m + 1)) := ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1)))
        set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
        have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
        rw [hteq]
        have hexp : p2m * zv ^ 2 * (pm * zv + pm1 * r0) =
            (p2m * pm) * zv ^ 3 + (p2m * pm1) * (zv ^ 2 * r0) := by ring
        rw [hexp, h1, h2]; ring
      have huv_inv : ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - t + t ^ 2) := by
        refine uv.isUnit.mul_left_cancel ?_
        rw [Units.mul_inv, huv_eq]
        symm
        have hmul : (uv0 : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 1 :=
          Units.mul_inv uv0
        calc (uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t) *
            (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) * (1 - t + t ^ 2))
            = ((uv0 : ZMod (p ^ (2 * m + 1))) *
                ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
                (1 + t ^ 3) := by ring
          _ = 1 := by rw [hmul, ht_cube]; ring
      have hq_cancel :
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) -
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) * pm1 = 0 := by
        let d_int : ℤ := a * ((v₀ : ZMod (p ^ m)).val : ℤ) -
          b * (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℤ)
        have hd_dvd : (p ^ m : ℤ) ∣ d_int := by
          change ((p ^ m : ℕ) : ℤ) ∣ _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hinv_m : ((((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
              ZMod (p ^ (2 * m + 1))).val : ℕ) : ZMod (p ^ m)) =
              ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
            refine v₀.isUnit.mul_left_cancel ?_
            have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
              (ZMod (p ^ m))) (Units.mul_inv uv0)
            rw [map_mul, map_one] at h1
            have hc0 : ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega)) (ZMod (p ^ m))
                (uv0 : ZMod (p ^ (2 * m + 1))) = (v₀ : ZMod (p ^ m)) := by
              change ZMod.castHom _ _ ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) = _
              rw [map_natCast, ZMod.natCast_zmod_val]
            have hc1 : ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega)) (ZMod (p ^ m))
                ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
                ((((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℕ) :
                  ZMod (p ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
                ZMod (p ^ (2 * m + 1)))]
              rw [map_natCast]
            rw [hc0, hc1] at h1
            rw [h1, Units.mul_inv]
          have h1 : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            rw [← hua, hv₀]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          dsimp [d_int]; push_cast
          simp only [ZMod.natCast_zmod_val, hinv_m]
          exact sub_eq_zero.mpr h2
        rcases hd_dvd with ⟨k, hk⟩
        have hd_cast : (d_int : ZMod (p ^ (2 * m + 1))) =
            (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) -
            (b : ZMod (p ^ (2 * m + 1))) *
              ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) := by
          have : (uv0 : ZMod (p ^ (2 * m + 1))) =
              ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) := rfl
          dsimp [d_int]; push_cast; simp [this]
        rw [← hd_cast, hk]; dsimp [pm1]
        have : (((p ^ m : ℤ) * k : ℤ) : ZMod (p ^ (2 * m + 1))) *
            ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1))) =
            ((p ^ (2 * m + 1) : ℕ) : ZMod (p ^ (2 * m + 1))) * (k : ZMod (p ^ (2 * m + 1))) := by
          have hpow : p ^ m * p ^ (m + 1) = p ^ (2 * m + 1) := by rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
          rw [← hpow]; push_cast; ring
        rw [this, ZMod.natCast_self, zero_mul]
      dsimp only; rw [hzval, huv_eq, huv_inv]
      congr 1
      rw [← ht_sq]
      have h0eq : (ZMod.unitOfCoprime (v₀ : ZMod (p ^ m)).val hv0_cop) = uv0 := rfl
      rw [h0eq]
      set A0 : ZMod (p ^ (2 * m + 1)) := (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1)))
      set B0 : ZMod (p ^ (2 * m + 1)) := (b : ZMod (p ^ (2 * m + 1))) *
        ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      set r0 : ZMod (p ^ (2 * m + 1)) := (q : ZMod (p ^ (2 * m + 1))) *
        ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))
      have hteq : t = pm * zv + pm1 * r0 := by dsimp [t, r0]; ring
      have hL : (a : ZMod (p ^ (2 * m + 1))) * ((uv0 : ZMod (p ^ (2 * m + 1))) * (1 + t)) +
          (b : ZMod (p ^ (2 * m + 1))) *
            (((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) * (1 - t + t ^ 2)) =
          A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) := by
        rw [hteq]; dsimp [A0, B0]; ring
      rw [hL]
      change A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) =
        A0 * (1 + pm * zv) + B0 * (1 - pm * zv + t ^ 2)
      have hdiff : A0 * (1 + (pm * zv + pm1 * r0)) + B0 * (1 - (pm * zv + pm1 * r0) + t ^ 2) =
          (A0 * (1 + pm * zv) + B0 * (1 - pm * zv + t ^ 2)) + ((A0 - B0) * pm1) * r0 := by ring
      rw [hdiff, hq_cancel, zero_mul, add_zero]
    · rw [if_neg hv₀]
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases hcast_eq z with ⟨hu, huc⟩
      rw [dif_pos hu, if_neg (by rw [huc]; exact hv₀)]
  have hgauss_each : ∀ v₀ ∈ R,
      ‖∑ z : ZMod p,
        let hv0_cop : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
          ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
            (dvd_pow_self p (by omega))).pow_right _
        let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv0_cop
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2))‖ = Real.sqrt (p : ℝ) := fun v₀ hv₀ => by
    have hv₀_sq : (v₀ : ZMod (p ^ m)) ^ 2 = c := (Finset.mem_filter.mp hv₀).2
    have hv0_cop : Nat.Coprime (v₀ : ZMod (p ^ m)).val (p ^ (2 * m + 1)) :=
      ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
        (dvd_pow_self p (by omega))).pow_right _
    let uv0 : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv0_cop
    let inv_val : ℕ := ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val
    let d_int : ℤ := a * ((v₀ : ZMod (p ^ m)).val : ℤ) - b * (inv_val : ℤ)
    have hd_dvd : (p ^ m : ℤ) ∣ d_int := by
      change ((p ^ m : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hinv_m : ((inv_val : ℕ) : ZMod (p ^ m)) = ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
        refine v₀.isUnit.mul_left_cancel ?_
        have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
          (ZMod (p ^ m))) (Units.mul_inv uv0)
        simp only [map_mul, map_one, uv0, ZMod.coe_unitOfCoprime, map_natCast,
          ZMod.natCast_zmod_val] at h1
        rw [Units.mul_inv]; simpa [inv_val] using h1
      have h1 : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
        rw [← hua, hv₀_sq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
      have h2 := congrArg (· * ((v₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
      simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
      dsimp [d_int]; push_cast; simp [hinv_m, sub_eq_zero.mpr h2]
    rcases hd_dvd with ⟨k, hk⟩
    have hb_eq : (a : ZMod (p ^ m)) * (v₀ : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
      rw [← hua, hv₀_sq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
    have hα_nz : ((b * (inv_val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      refine mul_ne_zero ?_ ?_
      · have hbp := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hb_eq
        simp only [map_mul, map_pow, map_intCast] at hbp
        rw [← hbp]
        refine mul_ne_zero (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
          (pow_ne_zero 2 ?_)
        have hvp : IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
            (v₀ : ZMod (p ^ m))) :=
          v₀.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
        exact hvp.ne_zero
      · have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
          (Units.mul_inv uv0)
        simp only [map_mul, map_one] at h1
        intro h0
        have hc0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) = 0 := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) :
            ZMod (p ^ (2 * m + 1)))]
          rw [map_natCast]
          exact h0
        rw [hc0, mul_zero] at h1
        exact zero_ne_one h1
    have hterm_z : ∀ z : ZMod p,
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
            (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
           (b : ZMod (p ^ (2 * m + 1))) *
            ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
            (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
             ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
               (z.val : ZMod (p ^ (2 * m + 1))) ^ 2)) =
        exponential (p ^ (2 * m + 1))
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
        exponential p ((((b * (inv_val : ℤ) : ℤ) : ZMod p)) * z ^ 2 + (k : ZMod p) * z) := by
      intro z
      set q_int : ℤ := (b * (inv_val : ℤ)) * (z.val : ℤ) ^ 2 + k * (z.val : ℤ)
      have hsp : (a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) *
          (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1)))) +
          (b : ZMod (p ^ (2 * m + 1))) *
          ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
          (1 - ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * (z.val : ZMod (p ^ (2 * m + 1))) +
           ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) *
             (z.val : ZMod (p ^ (2 * m + 1))) ^ 2) =
          ((a : ZMod (p ^ (2 * m + 1))) * (uv0 : ZMod (p ^ (2 * m + 1))) +
           (b : ZMod (p ^ (2 * m + 1))) *
             ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) +
          ((((p ^ (2 * m) : ℕ) : ℤ) * q_int : ℤ) : ZMod (p ^ (2 * m + 1))) := by
        have huv0_v : (uv0 : ZMod (p ^ (2 * m + 1))) =
            ((v₀ : ZMod (p ^ m)).val : ZMod (p ^ (2 * m + 1))) := rfl
        have hinv_v : ((uv0⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
            ((inv_val : ℕ) : ZMod (p ^ (2 * m + 1))) := by simp [inv_val]
        have hpm_eq : ((p ^ (2 * m) : ℕ) : ZMod (p ^ (2 * m + 1))) =
            ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) * ((p ^ m : ℕ) : ZMod (p ^ (2 * m + 1))) := by
          rw [← Nat.cast_mul, ← pow_add, ← two_mul]
        have hk_cast := congrArg (Int.cast : ℤ → ZMod (p ^ (2 * m + 1))) hk
        dsimp [d_int] at hk_cast
        push_cast at hk_cast
        have hpm_eq' : (p : ZMod (p ^ (2 * m + 1))) ^ (2 * m) =
            (p : ZMod (p ^ (2 * m + 1))) ^ m * (p : ZMod (p ^ (2 * m + 1))) ^ m := by
          simpa using hpm_eq
        dsimp [q_int]; push_cast
        rw [huv0_v, hinv_v, hpm_eq']
        linear_combination (p : ZMod (p ^ (2 * m + 1))) ^ m *
          (z.val : ZMod (p ^ (2 * m + 1))) * hk_cast
      rw [hsp, exponential_add,
        exp_prime_pow_shift p (by omega : 2 * m ≤ 2 * m + 1) q_int]
      congr 1
      have hsub_1 : 2 * m + 1 - 2 * m = 1 := by omega
      have h1p : ∀ n : ℤ, exponential (p ^ 1) (n : ZMod (p ^ 1)) =
          exponential p (n : ZMod p) := fun n => by
        rw [exp_zmod_eq_int, exp_zmod_eq_int]; simp
      rw [hsub_1, h1p]
      congr 1
      dsimp [q_int]; push_cast; simp
    rw [Finset.sum_congr rfl fun z _ => hterm_z z, ← Finset.mul_sum, norm_mul, norm_exponential, one_mul]
    exact norm_quad_gauss_sum p hp3 _ _ hα_nz
  rw [hrewrite]
  have h2le : (2 : ℝ) ≤ ((2 * m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * m + 2 by omega)
  have hR_le' : (R.card : ℝ) ≤ 2 := by exact_mod_cast hR_le
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le R _).trans (le_trans (le_of_eq ((Finset.sum_congr rfl hgauss_each).trans
      (by simp))) (mul_le_mul_of_nonneg_right hR_le' (Real.sqrt_nonneg (p : ℝ)))))
    (Nat.cast_nonneg _)) ?_
  calc ((p ^ m : ℕ) : ℝ) * (2 * Real.sqrt (p : ℝ))
    _ ≤ ((p ^ m : ℕ) : ℝ) * (((2 * m + 1 + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    _ = ((2 * m + 1 + 1 : ℕ) : ℝ) * (((p ^ m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by ring

private lemma kloosterman_symm (a b : ℤ) (c : ℕ) [NeZero c] :
kloosterman a b c = kloosterman b a c := by
  unfold kloosterman
  refine (Equiv.sum_comp (Equiv.inv (ZMod c)ˣ) _).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ => by congr 1; simp [add_comm]

private lemma estermann_prime_pow_coprime (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    ‖kloosterman a b (p ^ r)‖ ≤ ((r + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ r : ℕ) : ℝ) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  by_cases hr1 : r = 1
  · subst hr1
    simpa using weil_prime_coprime p a b ha
  have hr2 : 2 ≤ r := by omega
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · -- Case `r = 2 * m`, `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    unfold kloosterman
    rw [units_lift_bij p hm1 (by omega)]
    have hsub : 2 * m - m = m := by omega
    have ha_cop : IsUnit (a : ZMod (p ^ m)) := by
      have ha_p : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
      have hcop : Nat.Coprime (a : ZMod (p ^ m)).val p := by
        by_contra hnc
        have hd : p ∣ (a : ZMod (p ^ m)).val := by
          rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, not_not] at hnc; exact hnc
        apply ha_p
        have hc : (((a : ZMod (p ^ m)).val : ℕ) : ZMod p) = (a : ZMod p) := by
          have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
            (ZMod.natCast_zmod_val (a : ZMod (p ^ m)))
          rwa [map_natCast, map_intCast] at h1
        rw [← hc, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
      simpa using (ZMod.isUnit_iff_coprime (a : ZMod (p ^ m)).val (p ^ m)).mpr (hcop.pow_right m)
    rcases ha_cop with ⟨ua, hua⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    have hinner : ∀ v : (ZMod (p ^ m))ˣ,
        ‖∑ y : ZMod (p ^ (2 * m - m)),
          let uval : ZMod (p ^ (2 * m)) :=
            ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) *
              (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m))) * (y.val : ZMod (p ^ (2 * m))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (hu.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) * ((hu.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))))
          else 0‖ ≤
          if (v : ZMod (p ^ m)) ^ 2 = c then ((p ^ m : ℕ) : ℝ) else 0 := fun v => by
      have hv_cop : Nat.Coprime (v : ZMod (p ^ m)).val (p ^ (2 * m)) :=
        ((ZMod.val_coe_unit_coprime v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m)))ˣ := ZMod.unitOfCoprime _ hv_cop
      have hterm : ∀ y : ZMod (p ^ (2 * m - m)),
          (let uval : ZMod (p ^ (2 * m)) :=
            ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) *
              (1 + ((p ^ m : ℕ) : ZMod (p ^ (2 * m))) * (y.val : ZMod (p ^ (2 * m))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (hu.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) * ((hu.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))))
          else 0) =
          exponential (p ^ (2 * m))
            ((a : ZMod (p ^ (2 * m))) * (uv : ZMod (p ^ (2 * m))) +
             (b : ZMod (p ^ (2 * m))) * ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) *
          exponential (p ^ (2 * m - m))
            (((a : ZMod (p ^ (2 * m - m))) * ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m - m))) -
              (b : ZMod (p ^ (2 * m - m))) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val :
                  ZMod (p ^ (2 * m - m)))) * y) := fun y => by
        set pm : ZMod (p ^ (2 * m)) := ((p ^ m : ℕ) : ZMod (p ^ (2 * m)))
        have hpm_sq : pm * pm = 0 := by
          dsimp [pm]; rw [← Nat.cast_mul, ← pow_add, ← two_mul, ZMod.natCast_self]
        have h1_inv : (1 + pm * (y.val : ZMod (p ^ (2 * m)))) *
            (1 - pm * (y.val : ZMod (p ^ (2 * m)))) = 1 := by
          calc (1 + pm * (y.val : ZMod (p ^ (2 * m)))) *
              (1 - pm * (y.val : ZMod (p ^ (2 * m))))
              = 1 - (pm * pm) * ((y.val : ZMod (p ^ (2 * m))) ^ 2) := by ring
            _ = 1 := by rw [hpm_sq, zero_mul, sub_zero]
        let u1 : (ZMod (p ^ (2 * m)))ˣ :=
          ⟨1 + pm * (y.val : ZMod (p ^ (2 * m))),
           1 - pm * (y.val : ZMod (p ^ (2 * m))), h1_inv, (mul_comm _ _).trans h1_inv⟩
        have hu : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m)))) :=
          (uv * u1).isUnit
        change (if h : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m)))) then _ else 0) = _
        have hbody : ∀ (h' : IsUnit ((uv : ZMod (p ^ (2 * m))) * (u1 : ZMod (p ^ (2 * m))))),
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) * (h'.unit : ZMod (p ^ (2 * m))) +
               (b : ZMod (p ^ (2 * m))) *
                 ((h'.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) =
            exponential (p ^ (2 * m))
              ((a : ZMod (p ^ (2 * m))) *
                 ((uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m))))) +
               (b : ZMod (p ^ (2 * m))) *
                 (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
                   (1 - pm * (y.val : ZMod (p ^ (2 * m)))))) := fun h' => by
          have heq : h'.unit = uv * u1 := Units.ext rfl
          have hinv' : ((h'.unit⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) =
              ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
                (1 - pm * (y.val : ZMod (p ^ (2 * m)))) := by
            rw [heq, mul_inv_rev, Units.val_mul]; exact mul_comm _ _
          have hval' : (h'.unit : ZMod (p ^ (2 * m))) =
              (uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m)))) := rfl
          rw [hval', hinv']
        rw [dif_pos hu]; refine (hbody hu).trans ?_
        set w_int : ℤ := (a * ((v : ZMod (p ^ m)).val : ℤ) -
          b * (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ℤ)) * (y.val : ℤ)
        have hsplit : (a : ZMod (p ^ (2 * m))) *
            ((uv : ZMod (p ^ (2 * m))) * (1 + pm * (y.val : ZMod (p ^ (2 * m))))) +
            (b : ZMod (p ^ (2 * m))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))) *
              (1 - pm * (y.val : ZMod (p ^ (2 * m))))) =
            ((a : ZMod (p ^ (2 * m))) * (uv : ZMod (p ^ (2 * m))) +
             (b : ZMod (p ^ (2 * m))) * ((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m)))) +
            ((((p ^ m : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (2 * m))) := by
          have huv_v : (uv : ZMod (p ^ (2 * m))) = ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m))) := rfl
          dsimp [w_int, pm]; push_cast
          simp only [ZMod.natCast_zmod_val, huv_v]
          ring
        rw [hsplit, exponential_add, exp_prime_pow_shift p (by omega : m ≤ 2 * m) w_int]
        congr 2
        dsimp [w_int]; push_cast; simp
      simp_rw [hterm, ← Finset.mul_sum, norm_mul, norm_exponential, one_mul, sum_exponential]
      have hcond : ((a : ZMod (p ^ (2 * m - m))) * ((v : ZMod (p ^ m)).val : ZMod (p ^ (2 * m - m))) -
          (b : ZMod (p ^ (2 * m - m))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val :
              ZMod (p ^ (2 * m - m))) = 0) ↔ (v : ZMod (p ^ m)) ^ 2 = c := by
        have hinv_c : ((((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ℕ) :
            ZMod (p ^ m)) = ((v⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
          refine v.isUnit.mul_left_cancel ?_
          have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m by omega)) (ZMod (p ^ m)))
            (Units.mul_inv uv)
          simp only [map_mul, map_one, uv, ZMod.coe_unitOfCoprime, map_natCast,
            ZMod.natCast_zmod_val] at h1
          rw [Units.mul_inv]
          simpa using h1
        have hcast_sub : ∀ {k : ℕ} (hk : k = m),
            ((a : ZMod (p ^ k)) * ((v : ZMod (p ^ m)).val : ZMod (p ^ k)) -
              (b : ZMod (p ^ k)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ZMod (p ^ k)) = 0) ↔
            ((a : ZMod (p ^ m)) * ((v : ZMod (p ^ m)).val : ZMod (p ^ m)) -
              (b : ZMod (p ^ m)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m)))ˣ) : ZMod (p ^ (2 * m))).val : ZMod (p ^ m)) = 0) := by
          rintro _ rfl; rfl
        rw [hcast_sub hsub]
        simp only [ZMod.natCast_zmod_val, hinv_c]
        constructor
        · intro h0
          have h1 := congrArg (· * (v : ZMod (p ^ m))) h0
          simp only [sub_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul, ← hua] at h1
          have h2 : (ua : ZMod (p ^ m)) * (v : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            simpa [sq, mul_assoc] using sub_eq_zero.mp h1
          dsimp [c]; rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
        · intro hsq
          have h1 : (ua : ZMod (p ^ m)) * ((v : ZMod (p ^ m)) ^ 2) = (b : ZMod (p ^ m)) := by
            rw [hsq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((v⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          rw [hua] at h2
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          exact sub_eq_zero.mpr h2
      by_cases hvc : (v : ZMod (p ^ m)) ^ 2 = c
      · rw [if_pos hvc, if_pos (hcond.mpr hvc), hsub, Complex.norm_natCast]
      · rw [if_neg hvc, if_neg (mt hcond.mp hvc), norm_zero]
    have hsqrt : Real.sqrt ((p ^ (2 * m) : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow, two_mul, pow_add, Real.sqrt_mul_self (by positivity), Nat.cast_pow]
    rw [hsqrt]
    calc ‖∑ v : (ZMod (p ^ m))ˣ, _‖
        ≤ ∑ v : (ZMod (p ^ m))ˣ, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ v : (ZMod (p ^ m))ˣ,
            if (v : ZMod (p ^ m)) ^ 2 = c then ((p ^ m : ℕ) : ℝ) else 0 :=
          Finset.sum_le_sum fun v _ => hinner v
      _ = ((Finset.univ.filter (fun v : (ZMod (p ^ m))ˣ =>
            (v : ZMod (p ^ m)) ^ 2 = c)).card : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          simp [Finset.sum_ite]
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast (card_sq_eq_prime_pow_le p m hm1 c).trans (by
            split_ifs <;> omega)
  · -- Case `r = 2 * m + 1`, `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    let : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.out.ne_zero⟩
    let : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    let : NeZero p := ⟨hp.out.ne_zero⟩
    by_cases hp2 : p = 2 ∧ m = 1
    · rcases hp2 with ⟨rfl, rfl⟩
      calc ‖kloosterman a b (2 ^ 3)‖
          ≤ ∑ u : (ZMod 8)ˣ, ‖exponential 8 ((a : ZMod 8) * (u : ZMod 8) +
              (b : ZMod 8) * (u⁻¹ : (ZMod 8)ˣ))‖ := norm_sum_le _ _
        _ = (Fintype.card (ZMod 8)ˣ : ℝ) := by simp [norm_exponential]
        _ = 4 := by
            have h8 : Fintype.card (ZMod (2 ^ 3))ˣ = 4 := by
              rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
              norm_num
            exact_mod_cast h8
        _ ≤ ((2 * 1 + 1 + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ (2 * 1 + 1) : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) ≤ Real.sqrt ((2 ^ (2 * 1 + 1) : ℕ) : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            have h4 : ((2 * 1 + 1 + 1 : ℕ) : ℝ) = 4 := by norm_num
            rw [h4]; linarith
    have ha_cop : IsUnit (a : ZMod (p ^ m)) := by
      have ha_p : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
      have hcop : Nat.Coprime (a : ZMod (p ^ m)).val p := by
        by_contra hnc
        have hd : p ∣ (a : ZMod (p ^ m)).val := by
          rwa [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, not_not] at hnc
        apply ha_p
        have hc : (((a : ZMod (p ^ m)).val : ℕ) : ZMod p) = (a : ZMod p) := by
          have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
            (ZMod.natCast_zmod_val (a : ZMod (p ^ m)))
          rwa [map_natCast, map_intCast] at h1
        rw [← hc, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
      simpa using (ZMod.isUnit_iff_coprime (a : ZMod (p ^ m)).val (p ^ m)).mpr (hcop.pow_right m)
    rcases ha_cop with ⟨ua, hua⟩
    let c : ZMod (p ^ m) := ((ua⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (b : ZMod (p ^ m))
    have hsub1 : 2 * m + 1 - (m + 1) = m := by omega
    have hstep1 : kloosterman a b (p ^ (2 * m + 1)) =
        ((p ^ m : ℕ) : ℂ) *
          ∑ v ∈ Finset.univ.filter (fun v : (ZMod (p ^ (m + 1)))ˣ =>
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
              (v : ZMod (p ^ (m + 1)))) ^ 2 = c),
            let hv_cop : Nat.Coprime (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
              ((ZMod.val_coe_unit_coprime v).coprime_dvd_right
                (dvd_pow_self p (by omega))).pow_right _
            let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) := by
      unfold kloosterman
      rw [units_lift_bij p (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv_cop : Nat.Coprime (v : ZMod (p ^ (m + 1))).val (p ^ (2 * m + 1)) :=
        ((ZMod.val_coe_unit_coprime v).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right _
      let uv : (ZMod (p ^ (2 * m + 1)))ˣ := ZMod.unitOfCoprime _ hv_cop
      set pm1 : ZMod (p ^ (2 * m + 1)) := ((p ^ (m + 1) : ℕ) : ZMod (p ^ (2 * m + 1)))
      have hpm1_sq : pm1 * pm1 = 0 := by
        dsimp [pm1]; rw [← Nat.cast_mul, ← pow_add,
          (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))]
      have hterm : ∀ y : ZMod (p ^ (2 * m + 1 - (m + 1))),
          (let uval : ZMod (p ^ (2 * m + 1)) :=
            ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) *
              (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))
          if hu : IsUnit uval then
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (hu.unit : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((hu.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))))
          else 0) =
          exponential (p ^ (2 * m + 1))
            ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
             (b : ZMod (p ^ (2 * m + 1))) *
               ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) *
          exponential (p ^ (2 * m + 1 - (m + 1)))
            (((a : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
                ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1 - (m + 1)))) -
              (b : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val :
                  ZMod (p ^ (2 * m + 1 - (m + 1))))) * y) := fun y => by
        have h1_inv : (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) *
            (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) = 1 := by
          calc _ = 1 - (pm1 * pm1) * ((y.val : ZMod (p ^ (2 * m + 1))) ^ 2) := by ring
            _ = 1 := by rw [hpm1_sq, zero_mul, sub_zero]
        let u1 : (ZMod (p ^ (2 * m + 1)))ˣ :=
          ⟨1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))),
           1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1))), h1_inv, (mul_comm _ _).trans h1_inv⟩
        have hu : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1)))) :=
          (uv * u1).isUnit
        change (if h : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1))))
          then _ else 0) = _
        have hbody : ∀ (h' : IsUnit ((uv : ZMod (p ^ (2 * m + 1))) * (u1 : ZMod (p ^ (2 * m + 1))))),
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) * (h'.unit : ZMod (p ^ (2 * m + 1))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 ((h'.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) =
            exponential (p ^ (2 * m + 1))
              ((a : ZMod (p ^ (2 * m + 1))) *
                 ((uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) +
               (b : ZMod (p ^ (2 * m + 1))) *
                 (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
                   (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))))) := fun h' => by
          have heq : h'.unit = uv * u1 := Units.ext rfl
          have hinv' : ((h'.unit⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) =
              ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
                (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) := by
            rw [heq, mul_inv_rev, Units.val_mul]; exact mul_comm _ _
          have hval' : (h'.unit : ZMod (p ^ (2 * m + 1))) =
              (uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1)))) := rfl
          rw [hval', hinv']
        rw [dif_pos hu]; refine (hbody hu).trans ?_
        set w_int : ℤ := (a * ((v : ZMod (p ^ (m + 1))).val : ℤ) -
          b * (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℤ)) * (y.val : ℤ)
        have hsplit : (a : ZMod (p ^ (2 * m + 1))) *
            ((uv : ZMod (p ^ (2 * m + 1))) * (1 + pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) +
            (b : ZMod (p ^ (2 * m + 1))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))) *
              (1 - pm1 * (y.val : ZMod (p ^ (2 * m + 1))))) =
            ((a : ZMod (p ^ (2 * m + 1))) * (uv : ZMod (p ^ (2 * m + 1))) +
             (b : ZMod (p ^ (2 * m + 1))) *
               ((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1)))) +
            ((((p ^ (m + 1) : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (2 * m + 1))) := by
          have huv_v : (uv : ZMod (p ^ (2 * m + 1))) =
              ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1))) := rfl
          dsimp [w_int, pm1]; push_cast
          simp only [ZMod.natCast_zmod_val, huv_v]; ring
        rw [hsplit, exponential_add,
          exp_prime_pow_shift p (by omega : m + 1 ≤ 2 * m + 1) w_int]
        congr 2; dsimp [w_int]; push_cast; simp
      simp_rw [hterm, ← Finset.mul_sum, sum_exponential]
      set vm : (ZMod (p ^ m))ˣ :=
        Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toMonoidHom v
      have hvm_val : (((v : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) = (vm : ZMod (p ^ m)) := by
        change (((v : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (v : ZMod (p ^ (m + 1)))
        simp
      have hinv_c : ((((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ℕ) :
          ZMod (p ^ m)) = ((vm⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
        refine vm.isUnit.mul_left_cancel ?_
        have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (show m ≤ 2 * m + 1 by omega))
          (ZMod (p ^ m))) (Units.mul_inv uv)
        simp only [map_mul, map_one, uv, ZMod.coe_unitOfCoprime, map_natCast, hvm_val] at h1
        rw [Units.mul_inv]; simpa using h1
      have hcond : ((a : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
            ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ (2 * m + 1 - (m + 1)))) -
          (b : ZMod (p ^ (2 * m + 1 - (m + 1)))) *
            (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val :
              ZMod (p ^ (2 * m + 1 - (m + 1)))) = 0) ↔
          (vm : ZMod (p ^ m)) ^ 2 = c := by
        have hcast_sub : ∀ {k : ℕ} (hk : k = m),
            ((a : ZMod (p ^ k)) * ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ k)) -
              (b : ZMod (p ^ k)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ZMod (p ^ k)) = 0) ↔
            ((a : ZMod (p ^ m)) * ((v : ZMod (p ^ (m + 1))).val : ZMod (p ^ m)) -
              (b : ZMod (p ^ m)) *
                (((uv⁻¹ : (ZMod (p ^ (2 * m + 1)))ˣ) : ZMod (p ^ (2 * m + 1))).val : ZMod (p ^ m)) = 0) := by
          rintro _ rfl; rfl
        rw [hcast_sub hsub1, hvm_val, hinv_c]
        constructor
        · intro h0
          have h1 := congrArg (· * (vm : ZMod (p ^ m))) h0
          simp only [sub_mul, mul_assoc, Units.inv_mul, mul_one, zero_mul, ← hua] at h1
          have h2 : (ua : ZMod (p ^ m)) * (vm : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            simpa [sq, mul_assoc] using sub_eq_zero.mp h1
          dsimp [c]; rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
        · intro hsq
          have h1 : (a : ZMod (p ^ m)) * (vm : ZMod (p ^ m)) ^ 2 = (b : ZMod (p ^ m)) := by
            rw [← hua, hsq]; dsimp [c]; rw [← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg (· * ((vm⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) h1
          simp only [sq, mul_assoc, Units.mul_inv, mul_one] at h2
          exact sub_eq_zero.mpr h2
      have hvm_coe : ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
          (v : ZMod (p ^ (m + 1))) = (vm : ZMod (p ^ m)) := rfl
      rw [hvm_coe]
      by_cases hvc : (vm : ZMod (p ^ m)) ^ 2 = c
      · rw [if_pos (hcond.mpr hvc), if_pos hvc, hsub1, mul_comm]
      · rw [if_neg (mt hcond.mp hvc), if_neg hvc, mul_zero]
    rw [hstep1, norm_mul, Complex.norm_natCast]
    have hsqrt_split : Real.sqrt ((p ^ (2 * m + 1) : ℕ) : ℝ) =
        ((p ^ m : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
      have : ((p ^ (2 * m + 1) : ℕ) : ℝ) = (((p ^ m : ℕ) : ℝ) ^ 2) * (p : ℝ) := by
        push_cast; rw [← pow_mul, ← pow_succ, mul_comm m 2]
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrt_split]
    by_cases hp_two : p = 2
    · -- `p = 2, m ≥ 2`: trivial bound on surviving `v`'s suffices!
      subst hp_two
      have hm2 : 2 ≤ m := by omega
      let R := Finset.univ.filter (fun v₀ : (ZMod (2 ^ m))ˣ => (v₀ : ZMod (2 ^ m)) ^ 2 = c)
      let S := Finset.univ.filter (fun v : (ZMod (2 ^ (m + 1)))ˣ =>
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
          (v : ZMod (2 ^ (m + 1)))) ^ 2 = c)
      have hScard : S.card ≤ 2 * R.card := by
        have hfib : ∀ v₀ ∈ R,
            (S.filter (fun v => Units.map
              (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).card ≤ 2 := fun v₀ _ => by
          let f : ZMod 2 → ZMod (2 ^ (m + 1)) := fun z =>
            ((v₀ : ZMod (2 ^ m)).val : ZMod (2 ^ (m + 1))) *
              (1 + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) * (z.val : ZMod (2 ^ (m + 1))))
          have hsub : (S.filter (fun v => Units.map
              (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).image (Units.val : (ZMod (2 ^ (m + 1)))ˣ → ZMod (2 ^ (m + 1))) ⊆
              Finset.univ.image f := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            have hpr : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
                (v : ZMod (2 ^ (m + 1))) = (v₀ : ZMod (2 ^ m)) :=
              congrArg Units.val (Finset.mem_filter.mp hv).2
            have hv0_cop : Nat.Coprime (v₀ : ZMod (2 ^ m)).val (2 ^ (m + 1)) :=
              ((ZMod.val_coe_unit_coprime v₀).coprime_dvd_right
                (dvd_pow_self 2 (by omega))).pow_right _
            let uv0 : (ZMod (2 ^ (m + 1)))ˣ := ZMod.unitOfCoprime _ hv0_cop
            let w : ZMod (2 ^ (m + 1)) :=
              ((uv0⁻¹ * v : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) - 1
            have hwm : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m)) w = 0 := by
              have h1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
                  (uv0 : ZMod (2 ^ (m + 1))) = (v₀ : ZMod (2 ^ m)) := by
                simp [uv0, ZMod.coe_unitOfCoprime]
              have hinv : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
                  ((uv0⁻¹ : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) =
                  ((v₀⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) := by
                refine v₀.isUnit.mul_left_cancel ?_
                rw [← h1, ← map_mul, Units.mul_inv, map_one, h1, Units.mul_inv]
              simp [w, map_sub, map_mul, map_one, hinv, hpr]
            have hdvd : 2 ^ m ∣ w.val := by
              rw [← ZMod.natCast_eq_zero_iff]; simpa using hwm
            let z : ZMod 2 := ((w.val / 2 ^ m : ℕ) : ZMod 2)
            have hz : z.val = w.val / 2 ^ m := ZMod.val_natCast_of_lt
              (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact w.val_lt))
            refine Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩
            dsimp [f]
            rw [hz, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
            have : 1 + w = ((uv0⁻¹ * v : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) := by
              dsimp [w]; ring
            rw [this]
            change (uv0 : ZMod (2 ^ (m + 1))) *
              (((uv0⁻¹ : (ZMod (2 ^ (m + 1)))ˣ) : ZMod (2 ^ (m + 1))) *
                (v : ZMod (2 ^ (m + 1)))) = _
            rw [← mul_assoc, Units.mul_inv, one_mul]
          calc _ = ((S.filter _).image Units.val).card :=
                (Finset.card_image_of_injective _ Units.val_injective).symm
            _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (ZMod 2)).card := Finset.card_image_le
            _ = 2 := by simp [ZMod.card]
        have hpart : S.card = ∑ v₀ ∈ R,
            (S.filter (fun v => Units.map
              (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).toMonoidHom v =
              v₀)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext v
            simp only [Finset.mem_biUnion, Finset.mem_filter, R, S, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨_, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro v₁ _ v₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro v h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        calc _ ≤ ∑ _v₀ ∈ R, 2 := Finset.sum_le_sum hfib
          _ = 2 * R.card := by simp [mul_comm]
      have hR : R.card ≤ if m = 1 then 1 else if m = 2 then 2 else 4 := by
        have := card_sq_eq_prime_pow_le 2 m hm1 c
        simpa only [if_true] using this
      have hnorm_S : ∀ g : (ZMod (2 ^ (m + 1)))ˣ → ℂ, (∀ v ∈ S, ‖g v‖ = 1) →
          ‖∑ v ∈ S, g v‖ ≤ (S.card : ℝ) := fun g hg =>
        (norm_sum_le S g).trans ((Finset.sum_le_sum fun v hv => le_of_eq (hg v hv)).trans (by simp))
      have hbound : (S.card : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) * Real.sqrt (2 : ℝ) := by
        have hsq2 : (2 : ℝ) = Real.sqrt (2 : ℝ) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        by_cases hm_eq2 : m = 2
        · subst hm_eq2
          have hS4 : (S.card : ℝ) ≤ 4 := by
            have : S.card ≤ 4 := by simp at hR; omega
            exact_mod_cast this
          have h1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          push_cast; nlinarith
        · have hS8 : (S.card : ℝ) ≤ 8 := by
            have : S.card ≤ 8 := by split_ifs at hR <;> omega
            exact_mod_cast this
          have hm3 : (8 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ 2 * m + 2 by omega)
          have h1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
      refine le_trans (mul_le_mul_of_nonneg_left
        ((hnorm_S _ (fun _ _ => norm_exponential _ _)).trans hbound) (Nat.cast_nonneg _))
        (le_of_eq (by push_cast; ring))
    · -- `p ≥ 3, m ≥ 1`: quadratic Gauss sum over lifts `v = v₀ (1 + p^m z)`!
      exact estermann_odd_prime_odd_pow p hp_two hm1 a b ha ua hua

private lemma weil_estermann_prime_pow (p : ℕ) [hp : Fact p.Prime] :
    ∀ (r : ℕ) (a b : ℤ),
      letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
      ‖kloosterman a b (p ^ r)‖ ≤
        ((r + 1 : ℕ) : ℝ) *
          Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) : ℕ) : ℝ) *
          Real.sqrt ((p ^ r : ℕ) : ℝ)
  | 0, a, b => by
    let : NeZero (p ^ 0) := ⟨by simp⟩
    have : ‖kloosterman a b 1‖ ≤ 1 :=
      (norm_sum_le _ _).trans (by simp [norm_exponential])
    simpa using this
  | r + 1, a, b => by
    let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.out.ne_zero⟩
    by_cases ha : ¬ (p : ℤ) ∣ a
    · have hgcd : (1 : ℝ) ≤
          Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.pow_pos hp.out.pos))
      have h := estermann_prime_pow_coprime p (Nat.succ_pos r) a b ha
      calc ‖kloosterman a b (p ^ (r + 1))‖
          ≤ ((r + 1 + 1 : ℕ) : ℝ) * 1 * Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ) := by simpa using h
        _ ≤ ((r + 1 + 1 : ℕ) : ℝ) *
              Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
              Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgcd (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    · push Not at ha
      by_cases hb : ¬ (p : ℤ) ∣ b
      · rw [kloosterman_symm]
        have h := estermann_prime_pow_coprime p (Nat.succ_pos r) b a hb
        have hgcd : (1 : ℝ) ≤
            Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by
            exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.pow_pos hp.out.pos))
        calc ‖kloosterman b a (p ^ (r + 1))‖
            ≤ ((r + 1 + 1 : ℕ) : ℝ) * 1 * Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ) := by simpa using h
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgcd (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      · push Not at hb
        rcases ha with ⟨a', rfl⟩
        rcases hb with ⟨b', rfl⟩
        have hgcd_eq : Nat.gcd (Nat.gcd ((p : ℤ) * a').natAbs ((p : ℤ) * b').natAbs) (p ^ (r + 1)) =
            p * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ r) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.gcd_mul_left,
            pow_succ', ← Nat.gcd_mul_left]
        cases r with
        | zero =>
          simp only [Nat.zero_add, pow_one, pow_zero, Nat.gcd_one_right, mul_one] at hgcd_eq ⊢
          rw [hgcd_eq, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_mul_self (Nat.cast_nonneg _)]
          calc ‖kloosterman ((p : ℤ) * a') ((p : ℤ) * b') p‖
              ≤ ∑ u : (ZMod p)ˣ, ‖exponential p _‖ := norm_sum_le _ _
            _ = (Fintype.card (ZMod p)ˣ : ℝ) := by simp only [norm_exponential, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            _ = ((p - 1 : ℕ) : ℝ) := by
                rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
            _ ≤ ((0 + 1 + 1 : ℕ) : ℝ) * (p : ℝ) := by
                exact_mod_cast (show p - 1 ≤ 2 * p by omega)
        | succ r =>
          let : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.out.ne_zero⟩
          have hred : kloosterman ((p : ℤ) * a') ((p : ℤ) * b') (p ^ (r + 2)) =
              (p : ℂ) * kloosterman a' b' (p ^ (r + 1)) := by
            unfold kloosterman
            rw [units_lift_bij p (Nat.succ_pos r) (Nat.le_succ (r + 1)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hsub : r + 2 - (r + 1) = 1 := by omega
            have hcongr : ∀ y : ZMod (p ^ (r + 2 - (r + 1))),
                (let uval : ZMod (p ^ (r + 2)) :=
                  ((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2))) *
                    (1 + ((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) * (y.val : ZMod (p ^ (r + 2))))
                if hu : IsUnit uval then
                  exponential (p ^ (r + 2))
                    ((((p : ℤ) * a' : ℤ) : ZMod (p ^ (r + 2))) * (hu.unit : ZMod (p ^ (r + 2))) +
                     (((p : ℤ) * b' : ℤ) : ZMod (p ^ (r + 2))) *
                       ((hu.unit⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))))
                else 0) =
                exponential (p ^ (r + 1))
                  ((a' : ZMod (p ^ (r + 1))) * (v : ZMod (p ^ (r + 1))) +
                   (b' : ZMod (p ^ (r + 1))) * ((v⁻¹ : (ZMod (p ^ (r + 1)))ˣ) : ZMod (p ^ (r + 1)))) := by
              intro y
              have hv_cop : Nat.Coprime (v : ZMod (p ^ (r + 1))).val (p ^ (r + 2)) :=
                ((ZMod.val_coe_unit_coprime v).coprime_dvd_right
                  (dvd_pow_self p (by omega))).pow_right _
              have hu1 : IsUnit (((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2)))) :=
                (ZMod.isUnit_iff_coprime _ _).mpr hv_cop
              have hnil : IsNilpotent (((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) *
                  (y.val : ZMod (p ^ (r + 2)))) := by
                refine ⟨2, ?_⟩
                rw [mul_pow, ← Nat.cast_pow, ← pow_mul,
                  (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega)), zero_mul]
              have hu := hu1.mul hnil.isUnit_one_add
              rw [dif_pos hu]
              set u := hu.unit
              let w_int : ℤ := a' * ((u : ZMod (p ^ (r + 2))).val : ℤ) +
                b' * (((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))).val : ℤ)
              have h1 : (((p : ℤ) * a' : ℤ) : ZMod (p ^ (r + 2))) * (u : ZMod (p ^ (r + 2))) +
                  (((p : ℤ) * b' : ℤ) : ZMod (p ^ (r + 2))) *
                    ((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))) =
                  ((((p ^ 1 : ℕ) : ℤ) * w_int : ℤ) : ZMod (p ^ (r + 2))) := by
                dsimp [w_int]; push_cast; simp; ring
              rw [h1, exp_prime_pow_shift p (by omega : 1 ≤ r + 2) w_int]
              have hsub2 : r + 2 - 1 = r + 1 := rfl
              change exponential (p ^ (r + 1)) (w_int : ZMod (p ^ (r + 1))) = _
              congr 1
              have hu_m : (((u : ZMod (p ^ (r + 2))).val : ℕ) : ZMod (p ^ (r + 1))) =
                  (v : ZMod (p ^ (r + 1))) := by
                have hc : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (r + 1))) (ZMod (p ^ (r + 1)))
                    (u : ZMod (p ^ (r + 2))) = (v : ZMod (p ^ (r + 1))) := by
                  change ZMod.castHom _ _
                    (((v : ZMod (p ^ (r + 1))).val : ZMod (p ^ (r + 2))) *
                      (1 + ((p ^ (r + 1) : ℕ) : ZMod (p ^ (r + 2))) * (y.val : ZMod (p ^ (r + 2))))) = _
                  simp only [map_mul, map_add, map_one, map_natCast, ZMod.natCast_self, zero_mul,
                    add_zero, mul_one, ZMod.natCast_zmod_val]
                simpa using hc
              have hinv_m : ((((u⁻¹ : (ZMod (p ^ (r + 2)))ˣ) : ZMod (p ^ (r + 2))).val : ℕ) :
                  ZMod (p ^ (r + 1))) = ((v⁻¹ : (ZMod (p ^ (r + 1)))ˣ) : ZMod (p ^ (r + 1))) := by
                refine v.isUnit.mul_left_cancel ?_
                have hc := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (r + 1)))
                  (ZMod (p ^ (r + 1)))) (Units.mul_inv u)
                simp only [map_mul, map_one] at hc
                have hc1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (r + 1))) (ZMod (p ^ (r + 1)))
                    (u : ZMod (p ^ (r + 2))) = (v : ZMod (p ^ (r + 1))) := by simpa using hu_m
                rw [hc1] at hc; rw [Units.mul_inv]; simpa using hc
              dsimp [w_int]; push_cast; rw [hu_m, hinv_m]
            simp_rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, hsub, pow_one,
              nsmul_eq_mul]
          rw [hred, norm_mul, Complex.norm_natCast, hgcd_eq]
          have ih := weil_estermann_prime_pow p (r + 1) a' b'
          have hsq1 : Real.sqrt (((p * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ)) =
              Real.sqrt (p : ℝ) *
                Real.sqrt ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          have hsq2 : Real.sqrt ((p ^ (r + 2) : ℕ) : ℝ) =
              Real.sqrt (p : ℝ) * Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ) := by
            rw [pow_succ', Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          have hpsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          rw [hsq1, hsq2]
          calc (p : ℝ) * ‖kloosterman a' b' (p ^ (r + 1))‖
              ≤ (p : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) *
                  Real.sqrt ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                  Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
            _ ≤ (p : ℝ) * (((r + 2 + 1 : ℕ) : ℝ) *
                  Real.sqrt ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                  Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _)
                      (Real.sqrt_nonneg _))
                    (Real.sqrt_nonneg _))
                  (Nat.cast_nonneg _)
            _ = ((r + 1 + 1 + 1 : ℕ) : ℝ) *
                  (Real.sqrt (p : ℝ) *
                    Real.sqrt ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ)) *
                  (Real.sqrt (p : ℝ) * Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ)) := by
                calc _ = ((r + 1 + 1 + 1 : ℕ) : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) *
                    Real.sqrt ((Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (r + 1)) : ℕ) : ℝ) *
                    Real.sqrt ((p ^ (r + 1) : ℕ) : ℝ) := by rw [hpsq]; ring
                  _ = _ := by ring

private lemma kloosterman_mul_coprime {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂]
    (hcop : Nat.Coprime c₁ c₂) (a b : ℤ) :
    letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
    ∃ r₁ r₂ : ℤ, IsCoprime r₂ (c₁ : ℤ) ∧ IsCoprime r₁ (c₂ : ℤ) ∧
      kloosterman a b (c₁ * c₂) = kloosterman (a * r₂) (b * r₂) c₁ *
        kloosterman (a * r₁) (b * r₁) c₂ := by
  let : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
  have hbez : IsCoprime (c₁ : ℤ) (c₂ : ℤ) := hcop.isCoprime
  rcases hbez with ⟨r₁, r₂, hr⟩
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · exact ⟨c₂, r₁, by linear_combination hr⟩
  · exact ⟨c₁, r₂, by linear_combination hr⟩
  · let e : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
    have he_fst : ∀ u : (ZMod (c₁ * c₂))ˣ,
        ((e u).1 : ZMod c₁) = ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) (u : ZMod (c₁ * c₂)) :=
      fun u => by
        change ((ZMod.chineseRemainder hcop) (u : ZMod (c₁ * c₂))).1 = _
        simp [ZMod.chineseRemainder]
    have he_snd : ∀ u : (ZMod (c₁ * c₂))ˣ,
        ((e u).2 : ZMod c₂) = ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) (u : ZMod (c₁ * c₂)) :=
      fun u => by
        change ((ZMod.chineseRemainder hcop) (u : ZMod (c₁ * c₂))).2 = _
        simp [ZMod.chineseRemainder]
    have hexp_crt : ∀ n : ℤ,
        exponential (c₁ * c₂) (n : ZMod (c₁ * c₂)) =
          exponential c₁ ((r₂ * n : ℤ) : ZMod c₁) *
          exponential c₂ ((r₁ * n : ℤ) : ZMod c₂) := fun n => by
      rw [exp_zmod_eq_int, exp_zmod_eq_int, exp_zmod_eq_int, ← Complex.exp_add]
      congr 1
      have hc1 : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
      have hc2 : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
      have hrR : (r₁ : ℝ) * (c₁ : ℝ) + (r₂ : ℝ) * (c₂ : ℝ) = 1 := by exact_mod_cast hr
      have hreal : 2 * Real.pi * (n : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ)) =
          2 * Real.pi * ((r₂ : ℝ) * (n : ℝ)) / (c₁ : ℝ) +
          2 * Real.pi * ((r₁ : ℝ) * (n : ℝ)) / (c₂ : ℝ) := by
        calc 2 * Real.pi * (n : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))
            = 2 * Real.pi * (n : ℝ) * ((r₁ : ℝ) * (c₁ : ℝ) + (r₂ : ℝ) * (c₂ : ℝ)) /
                ((c₁ : ℝ) * (c₂ : ℝ)) := by rw [hrR, mul_one]
          _ = 2 * Real.pi * ((r₂ : ℝ) * (n : ℝ)) / (c₁ : ℝ) +
              2 * Real.pi * ((r₁ : ℝ) * (n : ℝ)) / (c₂ : ℝ) := by field_simp; ring
      rw [← add_mul]
      exact congrArg (· * Complex.I) (by push_cast; exact_mod_cast hreal)
    unfold kloosterman
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine (Finset.sum_congr rfl fun u _ => ?_).trans (Equiv.sum_comp e.toEquiv _)
    let n : ℤ := a * ((u : ZMod (c₁ * c₂)).val : ℤ) +
      b * (((u⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)).val : ℤ)
    have hn_cast : (n : ZMod (c₁ * c₂)) =
        (a : ZMod (c₁ * c₂)) * (u : ZMod (c₁ * c₂)) +
        (b : ZMod (c₁ * c₂)) * ((u⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) := by
      dsimp [n]; push_cast; simp
    rw [← hn_cast, hexp_crt n]
    have hinv1 : ((e u).1⁻¹ : (ZMod c₁)ˣ) = (e u⁻¹).1 := by rw [map_inv]; rfl
    have hinv2 : ((e u).2⁻¹ : (ZMod c₂)ˣ) = (e u⁻¹).2 := by rw [map_inv]; rfl
    congr 2
    · dsimp [n]; push_cast
      rw [hinv1, he_fst u, he_fst u⁻¹]; simp; ring
    · dsimp [n]; push_cast
      rw [hinv2, he_snd u, he_snd u⁻¹]; simp; ring

private lemma weil_estermann_bound (c : ℕ) [hc : NeZero c] (a b : ℤ) :
    ‖kloosterman a b c‖ ≤
      (c.divisors.card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) c : ℕ) : ℝ) *
        Real.sqrt (c : ℝ) := by
  suffices hall : ∀ n : ℕ, ∀ (hn : NeZero n) (x y : ℤ),
      @norm ℂ _ (@kloosterman x y n hn) ≤
        (n.divisors.card : ℝ) *
          Real.sqrt ((Nat.gcd (Nat.gcd x.natAbs y.natAbs) n : ℕ) : ℝ) *
          Real.sqrt (n : ℝ) from hall c hc a b
  intro n
  refine Nat.strong_induction_on n fun c ih hc a b => ?_
  let : NeZero c := hc
  by_cases hc1 : c = 1
  · subst hc1
    have : ‖kloosterman a b 1‖ ≤ 1 := (norm_sum_le _ _).trans (by simp [norm_exponential])
    simpa using this
  · set p := c.minFac
    have hp : p.Prime := Nat.minFac_prime hc1
    have : Fact p.Prime := ⟨hp⟩
    set r := c.factorization p
    have hr_pos : 0 < r :=
      hp.factorization_pos_of_dvd (NeZero.ne c) (Nat.minFac_dvd c)
    have hdvd : p ^ r ∣ c := Nat.ordProj_dvd c p
    set m := c / p ^ r
    have hc_eq : c = p ^ r * m := (Nat.mul_div_cancel' hdvd).symm
    have hcop : Nat.Coprime (p ^ r) m := (Nat.coprime_ordCompl hp (NeZero.ne c)).pow_left r
    have hm_pos : 0 < m := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0
      rw [h0, mul_zero] at hc_eq; exact NeZero.ne c hc_eq
    let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let : NeZero m := ⟨hm_pos.ne'⟩
    have hkloost_congr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : NeZero n₁) (h2 : NeZero n₂),
        @kloosterman a b n₁ h1 = @kloosterman a b n₂ h2 := by
      rintro n₁ _ rfl _ _; rfl
    by_cases hm1 : m = 1
    · have hce : c = p ^ r := by rw [hc_eq, hm1, mul_one]
      rw [hkloost_congr hce hc ⟨pow_ne_zero r hp.ne_zero⟩]
      simp only [hce]
      have hdiv : (p ^ r).divisors.card = r + 1 := by simp [Nat.divisors_prime_pow hp]
      rw [hdiv]
      exact weil_estermann_prime_pow p r a b
    · have hm_lt : m < c := by
        have hpr_gt : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr_pos.ne'
        conv_rhs => rw [hc_eq]
        nlinarith
      let : NeZero (p ^ r * m) := ⟨mul_ne_zero (pow_ne_zero r hp.ne_zero) hm_pos.ne'⟩
      rw [hkloost_congr hc_eq hc ‹_›]
      simp only [hc_eq]
      rcases kloosterman_mul_coprime hcop a b with ⟨r₁, r₂, hcr₂, hcr₁, hmul⟩
      rw [hmul, norm_mul]
      have hgcd_cop : ∀ (k : ℤ) (n : ℕ), IsCoprime k (n : ℤ) →
          Nat.gcd (Nat.gcd (a * k).natAbs (b * k).natAbs) n =
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) n := fun k n hkn => by
        rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
        have hnc : Nat.Coprime k.natAbs n := Int.isCoprime_iff_gcd_eq_one.mp hkn
        rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel_right _ hnc, Nat.gcd_comm]
      have h1 := weil_estermann_prime_pow p r (a * r₂) (b * r₂)
      have h2 := ih m hm_lt ⟨hm_pos.ne'⟩ (a * r₁) (b * r₁)
      rw [hgcd_cop r₂ (p ^ r) hcr₂] at h1
      rw [hgcd_cop r₁ m hcr₁] at h2
      have hdiv_mul : (p ^ r * m).divisors.card = (r + 1) * m.divisors.card := by
        rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hgcd_mul : Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r * m) =
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) *
          Nat.gcd (Nat.gcd a.natAbs b.natAbs) m :=
        (hcop.gcd_mul _).trans rfl
      rw [hdiv_mul, hgcd_mul]
      calc ‖kloosterman (a * r₂) (b * r₂) (p ^ r)‖ * ‖kloosterman (a * r₁) (b * r₁) m‖
          ≤ (((r + 1 : ℕ) : ℝ) *
              Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) : ℕ) : ℝ) *
              Real.sqrt ((p ^ r : ℕ) : ℝ)) *
            ((m.divisors.card : ℝ) *
              Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) m : ℕ) : ℝ) *
              Real.sqrt (m : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (((r + 1) * m.divisors.card : ℕ) : ℝ) *
            Real.sqrt (((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ r) *
              Nat.gcd (Nat.gcd a.natAbs b.natAbs) m : ℕ) : ℝ)) *
            Real.sqrt (((p ^ r * m : ℕ) : ℝ)) := by
            simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
            ring

private lemma norm_normalizedSum_le (a b : ℤ) {c : ℕ} (hc : 1 ≤ c)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖normalizedSum a b c‖ ≤
      Real.sqrt ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℝ) *
        ((c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) := by
  have hc0 : c ≠ 0 := by omega
  let : NeZero c := ⟨hc0⟩
  unfold normalizedSum
  rw [dif_neg hc0, norm_div, Complex.norm_natCast]
  set g := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := by
    rcases hab with ha | hb
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hgcd_le : Nat.gcd g c ≤ g := Nat.le_of_dvd hg_pos (Nat.gcd_dvd_left g c)
  have hwb := weil_estermann_bound c a b
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsc_pos : (0 : ℝ) < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  have h1 : ‖kloosterman a b c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (g : ℝ) * Real.sqrt (c : ℝ) :=
    hwb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le))
        (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  calc ‖kloosterman a b c‖ / (c : ℝ)
      ≤ ((c.divisors.card : ℝ) * Real.sqrt (g : ℝ) * Real.sqrt (c : ℝ)) / (c : ℝ) :=
        div_le_div_of_nonneg_right h1 hc_pos.le
    _ = Real.sqrt (g : ℝ) * ((c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) := by
        have hcsq : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) :=
          Real.mul_self_sqrt hc_pos.le
        rw [div_eq_iff hc_pos.ne']
        calc (c.divisors.card : ℝ) * Real.sqrt (g : ℝ) * Real.sqrt (c : ℝ)
            = Real.sqrt (g : ℝ) * ((c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) *
                (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) := by field_simp
          _ = Real.sqrt (g : ℝ) * ((c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) * (c : ℝ) := by
              rw [hcsq]

/-! ### Section 4: Modified Bessel `I₁` bounds, divisor tail sum, and Abel summation -/

private noncomputable def besselTerm (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

private lemma fact_double_le (k : ℕ) :
    (2 * k + 1) * (2 * k).factorial ≤ 4 ^ k * (k.factorial * (k + 1).factorial) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), pow_succ,
      Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    calc (2 * k + 3) * ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial))
        ≤ (2 * k + 3) * (2 * (k + 1)) * (4 ^ k * (k.factorial * (k + 1).factorial)) := by
          have : (2 * k + 3) * ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial)) =
              (2 * k + 3) * (2 * (k + 1)) * ((2 * k + 1) * (2 * k).factorial) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ ih
      _ = (2 * (2 * k + 3)) * (4 ^ k * (k + 1) * k.factorial * (k + 1).factorial) := by ring
      _ ≤ (4 * (k + 2)) * (4 ^ k * (k + 1) * k.factorial * (k + 1).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ k * 4 * ((k + 1) * k.factorial * ((k + 2) * (k + 1).factorial)) := by ring

private lemma summable_exp_even (x : ℝ) :
    Summable (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  have hexp : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  exact hexp.comp_injective (fun a b h => by omega)

private lemma tsum_exp_even_le {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤ Real.exp x := by
  have hexp : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (summable_exp_even x).tsum_le_tsum_of_inj (fun k : ℕ => 2 * k) (fun a b h => by dsimp at h; omega)
    (fun n _ => div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _)) (fun _ => by simp [div_eq_inv_mul]) hexp

private lemma besselTerm_le_even {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    besselTerm x k ≤ (x / 2) * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  unfold besselTerm
  rw [pow_succ', div_pow, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by
    rw [pow_mul]; norm_num]
  have hden1 : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
  have hden2 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hrew : x / 2 * (x ^ (2 * k) / (4 : ℝ) ^ k) /
      ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) =
      (x / 2) * (x ^ (2 * k) / ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))) := by
    field_simp
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine div_le_div_of_nonneg_left (pow_nonneg hx _) hden2 ?_
  have hf : (2 * k).factorial ≤ 4 ^ k * (k.factorial * (k + 1).factorial) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (fact_double_le k)
  exact_mod_cast hf

private lemma summable_besselTerm {x : ℝ} (hx : 0 ≤ x) : Summable (besselTerm x) :=
  Summable.of_nonneg_of_le (fun k => by unfold besselTerm; positivity)
    (besselTerm_le_even hx) ((summable_exp_even x).mul_left (x / 2))

private lemma besselI₁_zero : besselI₁ 0 = 0 := by
  unfold besselI₁
  simp_rw [zero_div, zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero]

private lemma besselI₁_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI₁ x :=
  tsum_nonneg fun _ => div_nonneg (pow_nonneg (by linarith) _) (by positivity)

private lemma besselI₁_le {x : ℝ} (hx : 0 ≤ x) :
    besselI₁ x ≤ x / 2 * Real.exp x := by
  change (∑' k : ℕ, besselTerm x k) ≤ _
  calc (∑' k : ℕ, besselTerm x k)
      ≤ ∑' k : ℕ, (x / 2) * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (summable_besselTerm hx).tsum_le_tsum (besselTerm_le_even hx)
          ((summable_exp_even x).mul_left (x / 2))
    _ = (x / 2) * ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) := tsum_mul_left
    _ ≤ (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_left (tsum_exp_even_le hx) (by linarith)

private lemma pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (m : ℕ) :
    a ^ m - b ^ m ≤ (a - b) * ((m : ℝ) * a ^ (m - 1)) := by
  have ha : 0 ≤ a := hb.trans hba
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hsp : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by ring
      have hbm : b * (a ^ (m + 1) - b ^ (m + 1)) ≤
          a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
        calc b * (a ^ (m + 1) - b ^ (m + 1))
            ≤ b * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
              mul_le_mul_of_nonneg_left (by simpa using ih) hb
          _ ≤ a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) :=
              mul_le_mul_of_nonneg_right hba (mul_nonneg (sub_nonneg.mpr hba) (by positivity))
      rw [hsp]
      simp only [Nat.add_sub_cancel]
      calc (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1))
          ≤ (a - b) * a ^ (m + 1) + a * ((a - b) * (((m + 1 : ℕ) : ℝ) * a ^ m)) := by linarith
        _ = (a - b) * (((m + 2 : ℕ) : ℝ) * a ^ (m + 1)) := by push_cast; rw [pow_succ']; ring

private lemma besselI₁_sub_bounds {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ besselI₁ u - besselI₁ v ∧
      besselI₁ u - besselI₁ v ≤ (u - v) / 2 * Real.exp u := by
  have hu : 0 ≤ u := hv.trans hvu
  have hsu := summable_besselTerm hu
  have hsv := summable_besselTerm hv
  have hterm_nn : ∀ k : ℕ, 0 ≤ besselTerm u k - besselTerm v k := fun k => by
    unfold besselTerm
    refine sub_nonneg.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity))
  have hterm_le : ∀ k : ℕ, besselTerm u k - besselTerm v k ≤
      ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) := fun k => by
    unfold besselTerm
    rw [← sub_div]
    have hp := pow_sub_pow_le (a := u / 2) (b := v / 2) (by linarith) (by linarith) (2 * k + 1)
    simp only [Nat.add_sub_cancel, show u / 2 - v / 2 = (u - v) / 2 by ring] at hp
    have hden : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    calc ((u / 2) ^ (2 * k + 1) - (v / 2) ^ (2 * k + 1)) /
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
        ≤ ((u - v) / 2 * (((2 * k + 1 : ℕ) : ℝ) * (u / 2) ^ (2 * k))) /
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hp hden.le
      _ = ((u - v) / 2) *
          ((((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) /
            ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))) := by
          rw [div_pow, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
          field_simp
      _ ≤ ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_div_iff₀ (by positivity) hden2]
          have hf : ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) ≤
              (4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
            exact_mod_cast fact_double_le k
          calc (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) * ((2 * k).factorial : ℝ)
              = u ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) := by ring
            _ ≤ u ^ (2 * k) * ((4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left hf (pow_nonneg hu _)
  have hdiff : besselI₁ u - besselI₁ v = ∑' k : ℕ, (besselTerm u k - besselTerm v k) :=
    (hsu.tsum_sub hsv).symm
  rw [hdiff]
  refine ⟨tsum_nonneg hterm_nn, ?_⟩
  calc (∑' k : ℕ, (besselTerm u k - besselTerm v k))
      ≤ ∑' k : ℕ, ((u - v) / 2) * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (hsu.sub hsv).tsum_le_tsum hterm_le ((summable_exp_even u).mul_left _)
    _ = ((u - v) / 2) * ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) := tsum_mul_left
    _ ≤ ((u - v) / 2) * Real.exp u :=
        mul_le_mul_of_nonneg_left (tsum_exp_even_le hu) (by linarith)

/-! Explicit summatory divisor bound and divisor tail `∑_{c ≥ N} τ(c) / c^{3/2}` -/

private lemma harmonic_le_log_add_one :
    ∀ x : ℕ, 1 ≤ x → (∑ d ∈ Finset.Icc 1 x, (1 : ℝ) / (d : ℝ)) ≤ Real.log (x : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | x + 2, _ => by
    have ih := harmonic_le_log_add_one (x + 1) (by omega)
    have hsplit : Finset.Icc 1 (x + 2) = insert (x + 2) (Finset.Icc 1 (x + 1)) := by
      ext d; simp; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((x + 2 : ℕ) : ℝ) ≤
        Real.log ((x + 2 : ℕ) : ℝ) - Real.log ((x + 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((x + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      have hsub : ((x + 1 : ℕ) : ℝ) / ((x + 2 : ℕ) : ℝ) - 1 =
          -(1 / ((x + 2 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

private lemma sum_divisors_card_le (x : ℕ) :
    (∑ c ∈ Finset.Icc 1 x, (c.divisors.card : ℝ)) ≤
      if x = 0 then 0 else (x : ℝ) * (Real.log (x : ℝ) + 1) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [if_neg hx0]
    have hx1 : 1 ≤ x := by omega
    have hcount : (∑ c ∈ Finset.Icc 1 x, c.divisors.card) =
        ∑ d ∈ Finset.Icc 1 x, (x / d) := by
      calc ∑ c ∈ Finset.Icc 1 x, c.divisors.card
          = ∑ c ∈ Finset.Icc 1 x, ∑ d ∈ Finset.Icc 1 x, if d ∣ c then 1 else 0 := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.mem_Icc] at hc
            have hdeq : c.divisors = (Finset.Icc 1 x).filter (fun d => d ∣ c) := by
              ext d
              simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨fun ⟨hd, hcn⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hc.1,
                (Nat.le_of_dvd hc.1 hd).trans hc.2⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
            rw [hdeq, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
              mul_one]
        _ = ∑ d ∈ Finset.Icc 1 x, ((Finset.Icc 1 x).filter (fun c => d ∣ c)).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => by simp
        _ = ∑ d ∈ Finset.Icc 1 x, (x / d) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
            have hci : (Finset.Icc 1 (x / d)).card = x / d := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
            rw [← hci]
            refine Finset.card_bij (fun c _ => c / d)
              (fun c hc => by
                rcases Finset.mem_filter.mp hc with ⟨hci, q, rfl⟩
                rw [Finset.mem_Icc] at hci ⊢
                rw [Nat.mul_div_cancel_left q hd_pos]
                refine ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hci; omega),
                  Nat.le_div_iff_mul_le hd_pos |>.mpr (by linarith)⟩)
              (fun c₁ hc₁ c₂ hc₂ heq => by
                rcases (Finset.mem_filter.mp hc₁).2 with ⟨q₁, rfl⟩
                rcases (Finset.mem_filter.mp hc₂).2 with ⟨q₂, rfl⟩
                rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
                rw [heq])
              (fun q hq => by
                rw [Finset.mem_Icc] at hq
                refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
                  by have := (Nat.le_div_iff_mul_le hd_pos).mp hq.2; linarith⟩,
                  dvd_mul_right d q⟩, Nat.mul_div_cancel_left q hd_pos⟩)
    have hcast : (∑ c ∈ Finset.Icc 1 x, (c.divisors.card : ℝ)) =
        ∑ d ∈ Finset.Icc 1 x, ((x / d : ℕ) : ℝ) := by exact_mod_cast hcount
    rw [hcast]
    calc ∑ d ∈ Finset.Icc 1 x, ((x / d : ℕ) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 x, (x : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [mul_one_div, le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self x d
      _ = (x : ℝ) * ∑ d ∈ Finset.Icc 1 x, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (x : ℝ) * (Real.log (x : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one x hx1) (Nat.cast_nonneg x)

private lemma abel_sum_nat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → E) (b : ℕ → ℝ) (N L : ℕ) (hN : 1 ≤ N) :
    let P : ℕ → E := fun x => ∑ c ∈ Finset.Icc 1 x, a c
    (∑ k ∈ Finset.range (L + 1), b (N + k) • a (N + k)) =
      b (N + L) • P (N + L) - b N • P (N - 1) +
        ∑ k ∈ Finset.range L, (b (N + k) - b (N + k + 1)) • P (N + k) := by
  intro P
  have hP_step : ∀ m : ℕ, 1 ≤ m → a m = P m - P (m - 1) := fun m hm => by
    have : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by ext c; simp; omega
    dsimp [P]; rw [this, Finset.sum_insert (by simp; omega), add_sub_cancel_right]
  induction L with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
      Nat.add_zero, add_zero, hP_step N hN, smul_sub]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      hP_step (N + (L + 1)) (by omega)]
    simp only [show N + (L + 1) = N + L + 1 by ring, smul_sub, sub_smul]
    abel

private lemma divisor_step_le (c : ℕ) (hc : 1 ≤ c) :
    let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.sqrt (n : ℝ))
    let h : ℕ → ℝ := fun n => (3 * Real.log (n : ℝ) + 9) / Real.sqrt (n : ℝ)
    (c : ℝ) * (Real.log (c : ℝ) + 1) * (w c - w (c + 1)) ≤ h c - h (c + 1) := by
  intro w h
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let W : ℝ → ℝ := fun t => -t ^ (-(3 / 2 : ℝ))
  let H : ℝ → ℝ := fun t => -(3 * Real.log t + 9) * t ^ (-(1 / 2 : ℝ))
  let G : ℝ → ℝ := fun t => H t - (c : ℝ) * (Real.log (c : ℝ) + 1) * W t
  have hderiv : ∀ t ∈ Set.Icc (c : ℝ) ((c + 1 : ℕ) : ℝ),
      HasDerivAt G
        ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
          (t * (Real.log t + 1) - (c : ℝ) * (Real.log (c : ℝ) + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht.1
    have hdW : HasDerivAt W ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht_pos.ne')).neg
      have heq : -(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) = (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h1
    have hd1 : HasDerivAt (fun s => -(3 * Real.log s + 9)) (-(3 * t⁻¹)) t := by
      exact (((Real.hasDerivAt_log ht_pos.ne').const_mul 3).add_const 9).neg
    have hd2 : HasDerivAt (fun s => s ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
      have h1 := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht_pos.ne')
      rwa [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h1
    have hdH : HasDerivAt H ((3 / 2 : ℝ) * (Real.log t + 1) * t ^ (-(3 / 2 : ℝ))) t := by
      have h1 := hd1.mul hd2
      have hpow1 : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; norm_num
      have heq : -(3 * t⁻¹) * t ^ (-(1 / 2 : ℝ)) +
          -(3 * Real.log t + 9) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) =
          (3 / 2 : ℝ) * (Real.log t + 1) * t ^ (-(3 / 2 : ℝ)) := by
        calc _ = -(3 * (t⁻¹ * t ^ (-(1 / 2 : ℝ)))) +
            (-(3 * Real.log t + 9)) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by ring
          _ = _ := by rw [hpow1]; ring
      rwa [heq] at h1
    have h1 := hdH.sub (hdW.const_mul ((c : ℝ) * (Real.log (c : ℝ) + 1)))
    have hpow2 : t ^ (-(5 / 2 : ℝ)) * t = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one ht_pos.ne']; norm_num
    have heq : (3 / 2 : ℝ) * (Real.log t + 1) * t ^ (-(3 / 2 : ℝ)) -
        (c : ℝ) * (Real.log (c : ℝ) + 1) * ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) =
        (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
          (t * (Real.log t + 1) - (c : ℝ) * (Real.log (c : ℝ) + 1)) := by
      rw [← hpow2]; ring
    rwa [heq] at h1
  have hderiv_nn : ∀ t ∈ Set.Ioo (c : ℝ) ((c + 1 : ℕ) : ℝ),
      0 ≤ (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) *
        (t * (Real.log t + 1) - (c : ℝ) * (Real.log (c : ℝ) + 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht.1.le
    refine mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)) (sub_nonneg.mpr ?_)
    have hlog_c : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
    have hlog_le : Real.log (c : ℝ) ≤ Real.log t := Real.log_le_log hc_pos ht.1.le
    exact mul_le_mul ht.1.le (by linarith) (by linarith) ht_pos.le
  have hcont : ContinuousOn G (Set.Icc (c : ℝ) ((c + 1 : ℕ) : ℝ)) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : G (c : ℝ) ≤ G ((c + 1 : ℕ) : ℝ) := by
    have hlt : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
    exact monotoneOn_of_deriv_nonneg (convex_Icc (c : ℝ) ((c + 1 : ℕ) : ℝ))
      hcont (fun t ht => by rw [interior_Icc] at ht; exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (by
        intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact hderiv_nn t ht)
      (Set.left_mem_Icc.mpr hlt) (Set.right_mem_Icc.mpr hlt) hlt
  have hW_eq : ∀ n : ℕ, 1 ≤ n → W (n : ℝ) = -w n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [W, w]
    rw [Real.rpow_neg hn_pos.le, one_div, neg_inj, inv_inj]
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hn_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hH_eq : ∀ n : ℕ, 1 ≤ n → H (n : ℝ) = -h n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [H, h]
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]; ring
  dsimp [G] at hmono
  rw [hW_eq c hc, hW_eq (c + 1) (by omega), hH_eq c hc, hH_eq (c + 1) (by omega)] at hmono
  linarith

private lemma divisor_tail_partial_le {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    (∑ k ∈ Finset.range (L + 1),
      ((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * Real.sqrt ((N + k : ℕ) : ℝ))) ≤
      (3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ) := by
  let a : ℕ → ℝ := fun c => (c.divisors.card : ℝ)
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.sqrt (n : ℝ))
  let h : ℕ → ℝ := fun n => (3 * Real.log (n : ℝ) + 9) / Real.sqrt (n : ℝ)
  let P : ℕ → ℝ := fun x => ∑ c ∈ Finset.Icc 1 x, a c
  have hrew : (∑ k ∈ Finset.range (L + 1),
      ((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * Real.sqrt ((N + k : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range (L + 1), w (N + k) • a (N + k) := by
    refine Finset.sum_congr rfl fun k _ => by simp only [w, a, smul_eq_mul, one_div, inv_mul_eq_div]
  rw [hrew, abel_sum_nat a w N L hN]
  simp only [smul_eq_mul]
  have hw_sub_nn : ∀ c : ℕ, 1 ≤ c → 0 ≤ w c - w (c + 1) := fun c hc => by
    dsimp [w]
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
    have hle : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
    exact mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by positivity)
  have hP_nn : 0 ≤ w N * P (N - 1) :=
    mul_nonneg (by dsimp [w]; positivity) (Finset.sum_nonneg fun c _ => Nat.cast_nonneg _)
  have hP_le : ∀ c : ℕ, 1 ≤ c → P c ≤ (c : ℝ) * (Real.log (c : ℝ) + 1) := fun c hc => by
    have := sum_divisors_card_le c
    rwa [if_neg (by omega : c ≠ 0)] at this
  have htop : w (N + L) * P (N + L) ≤
      (Real.log ((N + L : ℕ) : ℝ) + 1) / Real.sqrt ((N + L : ℕ) : ℝ) := by
    have hNL : (0 : ℝ) < ((N + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc w (N + L) * P (N + L)
        ≤ w (N + L) * (((N + L : ℕ) : ℝ) * (Real.log ((N + L : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hP_le (N + L) (by omega)) (by dsimp [w]; positivity)
      _ = (Real.log ((N + L : ℕ) : ℝ) + 1) / Real.sqrt ((N + L : ℕ) : ℝ) := by
          dsimp [w]; field_simp
  have hsum_le : (∑ k ∈ Finset.range L, (w (N + k) - w (N + k + 1)) * P (N + k)) ≤
      h N - h (N + L) := by
    calc (∑ k ∈ Finset.range L, (w (N + k) - w (N + k + 1)) * P (N + k))
        ≤ ∑ k ∈ Finset.range L, (h (N + k) - h (N + k + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc (w (N + k) - w (N + k + 1)) * P (N + k)
              ≤ (w (N + k) - w (N + k + 1)) *
                  (((N + k : ℕ) : ℝ) * (Real.log ((N + k : ℕ) : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (hP_le (N + k) (by omega)) (hw_sub_nn (N + k) (by omega))
            _ = ((N + k : ℕ) : ℝ) * (Real.log ((N + k : ℕ) : ℝ) + 1) *
                  (w (N + k) - w (N + k + 1)) := by ring
            _ ≤ h (N + k) - h (N + k + 1) := divisor_step_le (N + k) (by omega)
      _ = h N - h (N + L) := by
          clear hrew htop
          induction L with
          | zero => simp
          | succ L ih => rw [Finset.sum_range_succ, ih]; ring
  have hrem : (Real.log ((N + L : ℕ) : ℝ) + 1) / Real.sqrt ((N + L : ℕ) : ℝ) ≤ h (N + L) := by
    dsimp [h]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : 0 ≤ Real.log ((N + L : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + L by omega))
    linarith
  linarith

private lemma rpow_tail_partial_le {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (L : ℕ) :
    (1 / 2 : ℝ) * (∑ k ∈ Finset.range L,
      ((N + k : ℕ) : ℝ) ^ θ / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ))) ≤
      (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hstep : ∀ c : ℕ, N + 1 ≤ c →
      (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) ≤
        (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := fun c hc => by
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcm_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) ≤ (c : ℝ) ^ (θ - 2) := by
      have hle : (c : ℝ) * (c : ℝ) ≤ (c : ℝ) * ((c + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ c) hc_pos.le
      calc (c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ))
          ≤ (c : ℝ) ^ θ / ((c : ℝ) * (c : ℝ)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hc_pos.le θ) (by positivity) hle
        _ = (c : ℝ) ^ (θ - 2) := by
            rw [show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ (2 : ℝ) by rw [← sq, ← Real.rpow_natCast]; norm_num,
              ← Real.rpow_sub hc_pos]
    refine h1.trans ?_
    let F : ℝ → ℝ := fun t => -t ^ (θ - 1) / (1 - θ) - (c : ℝ) ^ (θ - 2) * t
    have hdF : ∀ t ∈ Set.Icc ((c - 1 : ℕ) : ℝ) (c : ℝ),
        HasDerivAt F (t ^ (θ - 2) - (c : ℝ) ^ (θ - 2)) t := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le hcm_pos ht.1
      have hd1 := ((Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl ht_pos.ne')).neg).div_const (1 - θ)
      have hd2 := (hasDerivAt_id t).const_mul ((c : ℝ) ^ (θ - 2))
      have h1 := hd1.sub hd2
      have heq : -((θ - 1) * t ^ (θ - 1 - 1)) / (1 - θ) - (c : ℝ) ^ (θ - 2) * 1 =
          t ^ (θ - 2) - (c : ℝ) ^ (θ - 2) := by
        rw [show θ - 1 - 1 = θ - 2 by ring,
          show -((θ - 1) * t ^ (θ - 2)) = (1 - θ) * t ^ (θ - 2) by ring,
          mul_div_cancel_left₀ _ h1θ.ne', mul_one]
      rwa [heq] at h1
    have hle_cc : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
    have hmono : F ((c - 1 : ℕ) : ℝ) ≤ F (c : ℝ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc ((c - 1 : ℕ) : ℝ) (c : ℝ))
        (fun t ht => (hdF t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hdF t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hdF t ⟨ht.1.le, ht.2.le⟩).deriv]
          refine sub_nonneg.mpr ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hcm_pos ht.1.le
          exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (by linarith))
        (Set.left_mem_Icc.mpr hle_cc) (Set.right_mem_Icc.mpr hle_cc) hle_cc
    dsimp [F] at hmono
    have hdiff : (c : ℝ) - ((c - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]; ring
    have : (c : ℝ) ^ (θ - 2) * ((c : ℝ) - ((c - 1 : ℕ) : ℝ)) ≤
        (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := by
      have : -((c : ℝ) ^ (θ - 1)) / (1 - θ) - (-(((c - 1 : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ)) =
          (((c - 1 : ℕ) : ℝ) ^ (θ - 1) - (c : ℝ) ^ (θ - 1)) / (1 - θ) := by ring
      linarith
    rwa [hdiff, mul_one] at this
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  cases L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hN_pos.le _) (by positivity)
  | succ L =>
    rw [Finset.sum_range_succ', add_zero]
    have hfirst : (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1) := by
      have h2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 by omega)
      calc (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))
          = ((N : ℝ) ^ θ / (N : ℝ)) / ((N + 1 : ℕ) : ℝ) := by rw [div_div]
        _ = (N : ℝ) ^ (θ - 1) / ((N + 1 : ℕ) : ℝ) := by
            congr 1; rw [Real.rpow_sub_one hN_pos.ne', div_eq_mul_inv]
        _ ≤ (N : ℝ) ^ (θ - 1) / 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by norm_num) h2
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1) := by ring
    have hrest : (∑ k ∈ Finset.range L,
        ((N + (k + 1) : ℕ) : ℝ) ^ θ /
          (((N + (k + 1) : ℕ) : ℝ) * ((N + (k + 1) + 1 : ℕ) : ℝ))) ≤
        (N : ℝ) ^ (θ - 1) / (1 - θ) := by
      calc _ ≤ ∑ k ∈ Finset.range L,
            (((N + k : ℕ) : ℝ) ^ (θ - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            simpa [show N + (k + 1) - 1 = N + k by omega,
              show N + (k + 1) = N + k + 1 by ring] using hstep (N + (k + 1)) (by omega)
        _ = ((N : ℝ) ^ (θ - 1) - ((N + L : ℕ) : ℝ) ^ (θ - 1)) / (1 - θ) := by
            induction L with
            | zero => simp
            | succ L ih => rw [Finset.sum_range_succ, ih]; ring
        _ ≤ (N : ℝ) ^ (θ - 1) / (1 - θ) := by
            refine div_le_div_of_nonneg_right ?_ h1θ.le
            have : (0 : ℝ) ≤ ((N + L : ℕ) : ℝ) ^ (θ - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
    have hcoef : (1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / (1 - θ)) ≤ 1 / (1 - θ) := by
      have : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (1 - θ)) := by
        have h1le : (1 : ℝ) ≤ 1 / (1 - θ) := (one_le_div h1θ).mpr (by linarith)
        linarith
      linarith
    have hnn : 0 ≤ (N : ℝ) ^ (θ - 1) := Real.rpow_nonneg hN_pos.le _
    calc (1 / 2 : ℝ) * ((∑ k ∈ Finset.range L, _) + (N : ℝ) ^ θ / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))
        ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (θ - 1) / (1 - θ) + (1 / 2 : ℝ) * (N : ℝ) ^ (θ - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hrest hfirst) (by norm_num)
      _ = (N : ℝ) ^ (θ - 1) * ((1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / (1 - θ))) := by ring
      _ ≤ (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hcoef hnn

/-! ### Section 5: Assembly of the main theorem -/

theorem main_proof :
    ∀ (a b : ℤ) (N : ℕ), 1 ≤ N →
      let K := 4 * Real.pi * Real.sqrt (Int.natAbs (a * b) : ℝ)
      let g := Nat.gcd a.natAbs b.natAbs
      Summable (fun k : ℕ => term a b K (N + k)) ∧
      ‖∑' k : ℕ, term a b K (N + k)‖ ≤
        K / 2 * Real.exp (K / N) * Real.sqrt g *
          (3 * Real.log N + 9) / Real.sqrt N ∧
      ∀ M θ : ℝ, 0 ≤ M → 0 ≤ θ → θ < 1 →
        (∀ x : ℕ, 1 ≤ x → ‖partialSum a b x‖ ≤ M * (x : ℝ) ^ θ) →
        ‖∑' k : ℕ, term a b K (N + k)‖ ≤
          M * K * Real.exp (K / N) * (N : ℝ) ^ (θ - 1) * (1 / 2 + 1 / (1 - θ)) := by
  intro a b N hN K g
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hK0 : K = 0
  · have hterm0 : (fun k : ℕ => term a b K (N + k)) = 0 := by
      ext k; simp [term, hK0, besselI₁_zero]
    rw [hterm0]
    refine ⟨summable_zero, ?_, fun M θ hM hθ0 hθ1 _ => ?_⟩
    · have hz : (∑' _ : ℕ, (0 : ℂ)) = 0 := tsum_zero
      change ‖∑' _ : ℕ, (0 : ℂ)‖ ≤ _
      simp [hz, hK0]
    · have hz : (∑' _ : ℕ, (0 : ℂ)) = 0 := tsum_zero
      change ‖∑' _ : ℕ, (0 : ℂ)‖ ≤ _
      simp [hz, hK0]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hall; push Not at hall
    apply hK0; simp [K, hall.1]
  let C₀ : ℝ := K / 2 * Real.exp (K / (N : ℝ)) * Real.sqrt (g : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let maj : ℕ → ℝ := fun k =>
    C₀ * (((N + k).divisors.card : ℝ) / (((N + k : ℕ) : ℝ) * Real.sqrt ((N + k : ℕ) : ℝ)))
  have hterm_le : ∀ k : ℕ, ‖term a b K (N + k)‖ ≤ maj k := fun k => by
    have hc1 : 1 ≤ N + k := by omega
    have hc_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKc_nn : 0 ≤ K / ((N + k : ℕ) : ℝ) := div_nonneg hK_nn hc_pos.le
    have hKc_le : K / ((N + k : ℕ) : ℝ) ≤ K / (N : ℝ) :=
      div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast Nat.le_add_right N k)
    have hbes_nn : 0 ≤ besselI₁ (K / ((N + k : ℕ) : ℝ)) := besselI₁_nonneg hKc_nn
    have hbes_le : besselI₁ (K / ((N + k : ℕ) : ℝ)) ≤
        (K / 2) * Real.exp (K / (N : ℝ)) / ((N + k : ℕ) : ℝ) := by
      calc besselI₁ (K / ((N + k : ℕ) : ℝ))
          ≤ (K / ((N + k : ℕ) : ℝ)) / 2 * Real.exp (K / ((N + k : ℕ) : ℝ)) :=
            besselI₁_le hKc_nn
        _ ≤ (K / ((N + k : ℕ) : ℝ)) / 2 * Real.exp (K / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKc_le) (by positivity)
        _ = (K / 2) * Real.exp (K / (N : ℝ)) / ((N + k : ℕ) : ℝ) := by ring
    have hns := norm_normalizedSum_le a b hc1 hab
    unfold term
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbes_nn]
    calc ‖normalizedSum a b (N + k)‖ * besselI₁ (K / ((N + k : ℕ) : ℝ))
        ≤ (Real.sqrt (g : ℝ) *
            (((N + k).divisors.card : ℝ) / Real.sqrt ((N + k : ℕ) : ℝ))) *
          ((K / 2) * Real.exp (K / (N : ℝ)) / ((N + k : ℕ) : ℝ)) :=
          mul_le_mul hns hbes_le hbes_nn (by positivity)
      _ = maj k := by dsimp [maj, C₀]; field_simp
  have hmaj_sum : Summable maj := by
    refine summable_of_sum_range_le (fun k => by dsimp [maj]; positivity)
      (c := C₀ * ((3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ))) fun n => ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      positivity
    | succ L =>
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (divisor_tail_partial_le hN L) hC₀_nn
  have hnorm_sum : Summable (fun k : ℕ => ‖term a b K (N + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
  have hsum : Summable (fun k : ℕ => term a b K (N + k)) := hnorm_sum.of_norm
  have huncond : ‖∑' k : ℕ, term a b K (N + k)‖ ≤
      K / 2 * Real.exp (K / (N : ℝ)) * Real.sqrt (g : ℝ) *
        (3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ) := by
    have hmaj_tsum : (∑' k : ℕ, maj k) ≤
        C₀ * ((3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ)) := by
      refine hmaj_sum.tsum_le_of_sum_range_le fun n => ?_
      cases n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        positivity
      | succ L =>
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (divisor_tail_partial_le hN L) hC₀_nn
    calc ‖∑' k : ℕ, term a b K (N + k)‖
        ≤ ∑' k : ℕ, ‖term a b K (N + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, maj k := hnorm_sum.tsum_le_tsum hterm_le hmaj_sum
      _ ≤ C₀ * ((3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ)) := hmaj_tsum
      _ = K / 2 * Real.exp (K / (N : ℝ)) * Real.sqrt (g : ℝ) *
            (3 * Real.log (N : ℝ) + 9) / Real.sqrt (N : ℝ) := by dsimp [C₀]; ring
  refine ⟨hsum, huncond, fun M θ hM hθ0 hθ1 hpart => ?_⟩
  let β : ℕ → ℝ := fun c => besselI₁ (K / (c : ℝ))
  let B : ℝ := M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2 + 1 / (1 - θ))
  let topErr : ℕ → ℝ := fun L =>
    M * (K / 2) * Real.exp (K / (N : ℝ)) * ((N + L : ℕ) : ℝ) ^ (θ - 1)
  have hpartial_le : ∀ L : ℕ,
      ‖∑ k ∈ Finset.range (L + 1), term a b K (N + k)‖ ≤ topErr L + B := fun L => by
    have hrew : (∑ k ∈ Finset.range (L + 1), term a b K (N + k)) =
        ∑ k ∈ Finset.range (L + 1), β (N + k) • normalizedSum a b (N + k) := by
      refine Finset.sum_congr rfl fun k _ => by
        simp [term, β, Complex.real_smul, mul_comm]
    rw [hrew, abel_sum_nat (normalizedSum a b) β N L hN]
    change ‖β (N + L) • partialSum a b (N + L) - β N • partialSum a b (N - 1) +
        ∑ k ∈ Finset.range L, (β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤ _
    have htri : ‖β (N + L) • partialSum a b (N + L) - β N • partialSum a b (N - 1) +
        ∑ k ∈ Finset.range L, (β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤
        ‖β (N + L) • partialSum a b (N + L)‖ + ‖β N • partialSum a b (N - 1)‖ +
          ∑ k ∈ Finset.range L, ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    have hβ_le : ∀ c : ℕ, N ≤ c → 0 ≤ β c ∧ β c ≤ (K / 2) * Real.exp (K / (N : ℝ)) / (c : ℝ) := by
      intro c hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le hN_pos (by exact_mod_cast hc)
      have hKc : K / (c : ℝ) ≤ K / (N : ℝ) :=
        div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast hc)
      refine ⟨besselI₁_nonneg (div_nonneg hK_nn hc_pos.le), ?_⟩
      calc besselI₁ (K / (c : ℝ))
          ≤ (K / (c : ℝ)) / 2 * Real.exp (K / (c : ℝ)) := besselI₁_le (div_nonneg hK_nn hc_pos.le)
        _ ≤ (K / (c : ℝ)) / 2 * Real.exp (K / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKc) (by positivity)
        _ = (K / 2) * Real.exp (K / (N : ℝ)) / (c : ℝ) := by ring
    have h1 : ‖β (N + L) • partialSum a b (N + L)‖ ≤ topErr L := by
      have hNL_pos : (0 : ℝ) < ((N + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rcases hβ_le (N + L) (Nat.le_add_right N L) with ⟨hnn, hup⟩
      rw [norm_smul, Real.norm_of_nonneg hnn]
      calc β (N + L) * ‖partialSum a b (N + L)‖
          ≤ ((K / 2) * Real.exp (K / (N : ℝ)) / ((N + L : ℕ) : ℝ)) *
              (M * ((N + L : ℕ) : ℝ) ^ θ) :=
            mul_le_mul hup (hpart (N + L) (by omega)) (norm_nonneg _) (by positivity)
        _ = M * (K / 2) * Real.exp (K / (N : ℝ)) *
              (((N + L : ℕ) : ℝ) ^ θ / ((N + L : ℕ) : ℝ)) := by ring
        _ = topErr L := by
            dsimp [topErr]; congr 1
            rw [Real.rpow_sub_one hNL_pos.ne', div_eq_mul_inv]
    have h2 : ‖β N • partialSum a b (N - 1)‖ ≤
        M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) := by
      rcases hβ_le N le_rfl with ⟨hnn, hup⟩
      rw [norm_smul, Real.norm_of_nonneg hnn]
      by_cases hN1 : N = 1
      · subst hN1
        have hp0 : partialSum a b 0 = 0 := by simp [partialSum]
        simp only [Nat.sub_self, hp0, norm_zero, mul_zero]
        positivity
      · have hNm : ‖partialSum a b (N - 1)‖ ≤ M * (N : ℝ) ^ θ :=
          (hpart (N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) hθ0) hM)
        calc β N * ‖partialSum a b (N - 1)‖
            ≤ ((K / 2) * Real.exp (K / (N : ℝ)) / (N : ℝ)) * (M * (N : ℝ) ^ θ) :=
              mul_le_mul hup hNm (norm_nonneg _) (by positivity)
          _ = M * K * Real.exp (K / (N : ℝ)) * ((N : ℝ) ^ θ / (N : ℝ)) * (1 / 2) := by ring
          _ = M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) := by
              congr 2
              rw [Real.rpow_sub_one hN_pos.ne', div_eq_mul_inv]
    have h3 : (∑ k ∈ Finset.range L, ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖) ≤
        M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by
      have hterm_k : ∀ k ∈ Finset.range L,
          ‖(β (N + k) - β (N + k + 1)) • partialSum a b (N + k)‖ ≤
          M * K * Real.exp (K / (N : ℝ)) *
            ((1 / 2 : ℝ) * (((N + k : ℕ) : ℝ) ^ θ /
              (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)))) := fun k _ => by
        set c := N + k
        have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
        have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hvu : K / ((c + 1 : ℕ) : ℝ) ≤ K / (c : ℝ) :=
          div_le_div_of_nonneg_left hK_nn hc_pos (by exact_mod_cast Nat.le_succ c)
        have hKc : K / (c : ℝ) ≤ K / (N : ℝ) :=
          div_le_div_of_nonneg_left hK_nn hN_pos (by exact_mod_cast Nat.le_add_right N k)
        rcases besselI₁_sub_bounds (div_nonneg hK_nn hc1_pos.le) hvu with ⟨hsub_nn, hsub_le⟩
        have hdiff_eq : K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ) =
            K / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
          field_simp; push_cast; ring
        have hβ_sub : β c - β (c + 1) ≤
            (1 / 2 : ℝ) * K * Real.exp (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
          calc β c - β (c + 1)
              ≤ (K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ)) / 2 * Real.exp (K / (c : ℝ)) := hsub_le
            _ ≤ (K / (c : ℝ) - K / ((c + 1 : ℕ) : ℝ)) / 2 * Real.exp (K / (N : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKc) (by linarith)
            _ = (1 / 2 : ℝ) * K * Real.exp (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
                rw [hdiff_eq]; ring
        rw [norm_smul, Real.norm_of_nonneg hsub_nn]
        calc (β c - β (c + 1)) * ‖partialSum a b c‖
            ≤ ((1 / 2 : ℝ) * K * Real.exp (K / (N : ℝ)) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ))) *
                (M * (c : ℝ) ^ θ) :=
              mul_le_mul hβ_sub (hpart c (by omega)) (norm_nonneg _) (by positivity)
          _ = M * K * Real.exp (K / (N : ℝ)) *
                ((1 / 2 : ℝ) * ((c : ℝ) ^ θ / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)))) := by ring
      calc _ ≤ ∑ k ∈ Finset.range L,
            M * K * Real.exp (K / (N : ℝ)) *
              ((1 / 2 : ℝ) * (((N + k : ℕ) : ℝ) ^ θ /
                (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum hterm_k
        _ = M * K * Real.exp (K / (N : ℝ)) *
              ((1 / 2 : ℝ) * ∑ k ∈ Finset.range L,
                ((N + k : ℕ) : ℝ) ^ θ / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ M * K * Real.exp (K / (N : ℝ)) * ((N : ℝ) ^ (θ - 1) * (1 / (1 - θ))) :=
            mul_le_mul_of_nonneg_left (rpow_tail_partial_le hN hθ0 hθ1 L) (by positivity)
        _ = M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) := by ring
    have hB : M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / 2) +
        M * K * Real.exp (K / (N : ℝ)) * (N : ℝ) ^ (θ - 1) * (1 / (1 - θ)) = B := by
      dsimp [B]; ring
    linarith
  have hlhs_lim : Filter.Tendsto
      (fun L : ℕ => ‖∑ k ∈ Finset.range (L + 1), term a b K (N + k)‖)
      Filter.atTop (nhds ‖∑' k : ℕ, term a b K (N + k)‖) :=
    ((hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm)
  have hrhs_lim : Filter.Tendsto (fun L : ℕ => topErr L + B) Filter.atTop (nhds B) := by
    have h0 : Filter.Tendsto topErr Filter.atTop (nhds 0) := by
      dsimp [topErr]
      have hrp : Filter.Tendsto (fun L : ℕ => ((N + L : ℕ) : ℝ) ^ (θ - 1))
          Filter.atTop (nhds 0) :=
        (by
          have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
          have heq : (fun x : ℝ => x ^ (-(1 - θ))) = (fun x : ℝ => x ^ (θ - 1)) := by
            ext x; congr 1; ring
          rwa [heq] at ht : Filter.Tendsto (fun x : ℝ => x ^ (θ - 1)) Filter.atTop (nhds 0)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (by simpa only [add_comm] using Filter.tendsto_add_atTop_nat N))
      simpa using hrp.const_mul (M * (K / 2) * Real.exp (K / (N : ℝ)))
    simpa using h0.add_const B
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hpartial_le)

end MO377397Proof

theorem OMA.solution : type_of% @OMA.S_mo_377397.main := MO377397Proof.main_proof
