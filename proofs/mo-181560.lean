import OMAStatements.S_mo_181560

namespace OMA.X_mo_181560

open OMA.S_mo_181560
open Multiplicative Mathlib.Tactic.NoncommRing
open scoped Polynomial BigOperators

noncomputable section

abbrev A := QuantumSpace 2 2

def mk : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] A := RingQuot.mkAlgHom ℂ (QuantumRelations 2 2)

def x : A := mk (FreeAlgebra.ι ℂ 0)
def y : A := mk (FreeAlgebra.ι ℂ 1)

theorem xy : x * y = 2 * (y * x) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (s := QuantumRelations 2 2) (x := FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1)
    (y := (2 : ℂ) • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0))
    ⟨0, 1, by decide, rfl, rfl⟩
  change mk _ = mk _ at h
  have htwo : algebraMap ℂ A 2 = 2 := map_ofNat (algebraMap ℂ A) 2
  simpa [x, y, Algebra.smul_def, htwo] using h

def augment : A →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (fun _ => 0), by
    rintro _ _ ⟨i, j, _, rfl, rfl⟩
    simp⟩

instance : InvariantBasisNumber A := by
  refine invariantBasisNumber_iff_matrix.mpr fun n m f g hf hg => ?_
  let map := augment.toRingHom
  apply (invariantBasisNumber_iff_matrix.mp (inferInstance : InvariantBasisNumber ℂ)) n m
    (f.map map) (g.map map)
  · rw [← Matrix.map_mul, hf, Matrix.map_one map (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hg, Matrix.map_one map (map_zero _) (map_one _)]

def a : A := x - 1
def b : A := y - 1

/-- The defining relation rewritten for the shifted first generator. -/
theorem two_ya : 2 * y * a = (x - 2) * y := by
  calc
    2 * y * a = 2 * (y * x) - 2 * y := by
      unfold a
      simp only [mul_sub, mul_one, nat_lit_mul_eq_nsmul, smul_mul_assoc]
    _ = (x - 2) * y := by rw [← xy, sub_mul]

theorem four_yya : 4 * y ^ 2 * a = (x - 4) * y ^ 2 := by
  calc
    4 * y ^ 2 * a = 2 * y * (2 * y * a) := by
      simp only [mul_assoc, pow_succ, pow_zero, one_mul, nat_lit_mul_eq_nsmul,
        mul_smul_comm, smul_mul_assoc]
      abel
    _ = (2 * (y * x) - 4 * y) * y := by
      rw [two_ya]
      simp only [sub_mul, mul_sub, mul_assoc, nat_lit_mul_eq_nsmul, mul_smul_comm, smul_mul_assoc]
      abel
    _ = (x - 4) * y ^ 2 := by
      rw [← xy]
      simp only [sub_mul, mul_assoc, pow_succ, pow_zero,
        one_mul, nat_lit_mul_eq_nsmul, smul_mul_assoc]

/-- Right multiplication by the two shifted generators defines a left-linear map. -/
def row : (A × A) →ₗ[A] A where
  toFun p := p.1 * a + p.2 * b
  map_add' p q := by simp [add_mul]; abel
  map_smul' r p := by simp [smul_eq_mul, mul_add, mul_assoc]

theorem row_apply (p : A × A) : row p = p.1 * a + p.2 * b := rfl

def sectionVector : A × A := (1 - 2 * y, x - 2)

theorem row_sectionVector : row sectionVector = 1 := by
  rw [row_apply]
  change (1 - 2 * y) * a + (x - 2) * b = 1
  rw [sub_mul, one_mul, two_ya]
  unfold a b
  simp only [sub_mul, mul_sub, mul_one, nat_lit_mul_eq_nsmul]
  abel_nf
  norm_num [zsmul_one]

def sectionMap : A →ₗ[A] A × A where
  toFun r := r • sectionVector
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

theorem row_section (r : A) : row (sectionMap r) = r := by
  change row (r • sectionVector) = r
  rw [map_smul, row_sectionVector, smul_eq_mul, mul_one]

def project : (A × A) →ₗ[A] row.ker :=
  (LinearMap.id - sectionMap.comp row).codRestrict _ (by
    intro v
    simp [LinearMap.mem_ker, row_section])

theorem project_subtype : project.comp row.ker.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change (p : A × A) - sectionMap (row p) = p
  rw [LinearMap.mem_ker.mp p.property, map_zero, sub_zero]

theorem finiteKer : Module.Finite A row.ker :=
  Module.Finite.of_surjective project (fun p =>
    ⟨p, congrArg (fun f : row.ker →ₗ[A] row.ker => f p) project_subtype⟩)

theorem projectiveKer : Module.Projective A row.ker :=
  Module.Projective.of_split row.ker.subtype project project_subtype

def splitEquiv : (row.ker × A) ≃ₗ[A] (A × A) where
  toFun p := p.1.val + sectionMap p.2
  invFun p := (project p, row p)
  left_inv := by
    rintro ⟨p, r⟩
    have hp : row p = 0 := p.property
    have hpr : row (p.val + sectionMap r) = r := by simp [hp, row_section]
    apply Prod.ext
    · apply Subtype.ext
      change p.val + sectionMap r - sectionMap (row (p.val + sectionMap r)) = p.val
      simp [hpr]
    · exact hpr
  right_inv p := by
    change p - sectionMap (row p) + sectionMap (row p) = p
    exact sub_add_cancel _ _
  map_add' p q := by simp; abel
  map_smul' r p := by
    change r • p.1.val + sectionMap (r • p.2) = r • (p.1.val + sectionMap p.2)
    rw [map_smul, smul_add]

/-- The splitting forces any free basis of the kernel to have one element. -/
theorem cyclicKer (h : Module.Free A row.ker) :
    ∃ p : row.ker, ∀ w : row.ker, ∃ r : A, r • p = w := by
  let := finiteKer
  let c := Module.Free.chooseBasis A row.ker
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex A row.ker)
  have e := (((c.prod (Module.Basis.singleton (PUnit : Type) A)).map splitEquiv).equivFun).symm.trans
    (((Module.Basis.singleton (PUnit : Type) A).prod (Module.Basis.singleton (PUnit : Type) A)).equivFun)
  have hcard := card_eq_of_linearEquiv A e
  simp only [Fintype.card_sum, Fintype.card_punit] at hcard
  have one : Fintype.card (Module.Free.ChooseBasisIndex A row.ker) = 1 := by omega
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp one
  refine ⟨c i, fun w => ⟨c.repr w i, ?_⟩⟩
  apply c.repr.injective
  ext j
  rw [hi j]
  simp

def witnessOne : row.ker := ⟨((x - 2) - 2 * a * y, a * (x - 2)), by
  rw [LinearMap.mem_ker, row_apply]
  change ((x - 2) - 2 * a * y) * a + (a * (x - 2)) * b = 0
  calc
    _ = (x - 2) * a - a * (2 * y * a) + a * (x - 2) * b := by
      simp only [sub_mul, mul_sub, mul_assoc, nat_lit_mul_eq_nsmul,
        mul_nat_lit_eq_nsmul, mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [two_ya]
      unfold a b
      simp only [sub_mul, mul_sub, mul_assoc, one_mul, mul_one, nat_lit_mul_eq_nsmul,
        mul_nat_lit_eq_nsmul, mul_smul_comm, smul_mul_assoc]
      abel_nf
      norm_num [zsmul_one]⟩

def witnessTwo : row.ker := ⟨(4 * y ^ 2 - 6 * y + 2, 2 * a - (x - 4) * y), by
  rw [LinearMap.mem_ker, row_apply]
  change (4 * y ^ 2 - 6 * y + 2) * a + (2 * a - (x - 4) * y) * b = 0
  calc
    _ = 4 * y ^ 2 * a - 3 * (2 * y * a) + 2 * a + (2 * a - (x - 4) * y) * b := by
      simp only [add_mul, sub_mul, mul_assoc, pow_succ, pow_zero, one_mul,
        nat_lit_mul_eq_nsmul, smul_mul_assoc]
      abel
    _ = 0 := by
      rw [four_yya, two_ya]
      unfold a b
      simp only [sub_mul, mul_sub, mul_assoc, pow_succ, pow_zero, one_mul, mul_one,
        nat_lit_mul_eq_nsmul, smul_mul_assoc]
      abel⟩

/-- A skew-polynomial representation suffices to test the proposed generator. -/
abbrev P := ℂ[X]
abbrev S := SkewPolynomial P

def scaled (n : ℕ) : P := Polynomial.C ((1 / 2 : ℂ) ^ n) * Polynomial.X

def twist (n : ℕ) : P →+* P := Polynomial.compRingHom (scaled n)

theorem twist_apply (n : ℕ) (p : P) : twist n p = p.comp (scaled n) := rfl

theorem scaled_comp (m n : ℕ) : (scaled m).comp (scaled n) = scaled (m + n) := by
  simp [scaled, Polynomial.mul_comp, pow_add, mul_assoc]

instance : MulSemiringAction (Multiplicative ℕ) P where
  smul n p := twist n.toAdd p
  one_smul p := by
    change p.comp (scaled 0) = p
    simp [scaled]
  mul_smul n m p := by
    change p.comp (scaled (n.toAdd + m.toAdd)) = (p.comp (scaled m.toAdd)).comp (scaled n.toAdd)
    rw [Polynomial.comp_assoc, scaled_comp, Nat.add_comm]
  smul_zero n := map_zero (twist n.toAdd)
  smul_add n := map_add (twist n.toAdd)
  smul_one n := map_one (twist n.toAdd)
  smul_mul n := map_mul (twist n.toAdd)

theorem twist_eq_smul (n : ℕ) (p : P) : (ofAdd n) • p = twist n p := rfl

instance : SMulCommClass (Multiplicative ℕ) ℂ P where
  smul_comm n c p := by
    change twist n.toAdd (c • p) = c • twist n.toAdd p
    simp [twist_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp]

theorem scaled_degree (n : ℕ) : (scaled n).natDegree = 1 := by
  rw [scaled, Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num)), Polynomial.natDegree_X]

theorem twist_degree (n : ℕ) (p : P) : (twist n p).natDegree = p.natDegree := by
  rw [twist_apply, Polynomial.natDegree_comp, scaled_degree, mul_one]

theorem twist_injective (n : ℕ) : Function.Injective (twist n) := by
  intro p q h
  have hcomp := congrArg (fun p : P => p.comp (Polynomial.C (2 ^ n : ℂ) * Polynomial.X)) h
  simp only [twist_apply, Polynomial.comp_assoc] at hcomp
  have hc : (scaled n).comp (Polynomial.C (2 ^ n : ℂ) * Polynomial.X) = Polynomial.X := by
    rw [scaled, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, ← mul_pow]
    norm_num
  rw [hc, Polynomial.comp_X, Polynomial.comp_X] at hcomp
  exact hcomp

theorem skew_monomial_mul (m n : ℕ) (p q : P) :
    SkewPolynomial.monomial m p * SkewPolynomial.monomial n q =
      SkewPolynomial.monomial (m+n) (p * twist m q) := by
  rw [SkewPolynomial.monomial_mul_monomial, SkewPolynomial.φ_iterate_apply, twist_eq_smul]

def sx : S := SkewPolynomial.C Polynomial.X
def sy : S := SkewPolynomial.X

theorem skew_xy : sx * sy = 2 * (sy * sx) := by
  change SkewPolynomial.monomial 0 Polynomial.X * SkewPolynomial.monomial 1 1 =
    2 * (SkewPolynomial.monomial 1 1 * SkewPolynomial.monomial 0 Polynomial.X)
  rw [skew_monomial_mul, skew_monomial_mul, map_one, mul_one, one_mul]
  have h : (2 : S) = SkewPolynomial.monomial 0 2 :=
    (SkewPolynomial.C_eq_natCast (R := P) 2).symm
  rw [h, skew_monomial_mul]
  congr 1
  change Polynomial.X = 2 * ((Polynomial.X.comp (scaled 1)).comp (scaled 0))
  simp [scaled, ← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]

def generators : Fin 2 → S := ![sx, sy]

def represent : A →ₐ[ℂ] S :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ generators, by
    rintro _ _ ⟨i, j, hij, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num at hij
    have htwo : algebraMap ℂ S 2 = 2 := map_ofNat (algebraMap ℂ S) 2
    simp only [map_mul, FreeAlgebra.lift_ι_apply, Algebra.smul_def, AlgHom.commutes, htwo]
    change sx * sy = 2 * (sy * sx)
    exact skew_xy⟩

theorem represent_x : represent x = sx := by
  rw [x, mk, represent, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [generators]

theorem represent_y : represent y = sy := by
  rw [y, mk, represent, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [generators]

theorem coeff_sum (p : S) (f : ℕ → P → S) (k : ℕ) :
    (p.sum f).coeff k = p.sum (fun i a => (f i a).coeff k) :=
  SkewMonoidAlgebra.coeff_sum

theorem coeff_product (p q : S) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ p.support, ∑ j ∈ q.support,
      if i + j = k then p.coeff i * twist i (q.coeff j) else 0 := by
  rw [SkewPolynomial.mul_def, coeff_sum]
  simp only [coeff_sum]
  simp only [SkewPolynomial.sum_def, SkewPolynomial.coeff_monomial,
    SkewPolynomial.φ_iterate_apply, twist_eq_smul]

def deg (p : S) : ℕ := p.support.sup id

theorem le_deg {p : S} {k : ℕ} (hk : k ∈ p.support) : k ≤ deg p :=
  Finset.le_sup (f := id) hk

theorem coeff_above {p : S} {k : ℕ} (hk : deg p < k) : p.coeff k = 0 :=
  SkewPolynomial.notMem_support_iff.mp fun hm => (not_le_of_gt hk) (le_deg hm)

theorem deg_le {p : S} {k : ℕ} (h : ∀ i, k < i → p.coeff i = 0) : deg p ≤ k := by
  refine Finset.sup_le fun i hi => ?_
  by_contra! hj
  exact (SkewPolynomial.mem_support_iff.mp hi) (h i hj)

theorem top_mem {p : S} (hp : p ≠ 0) : deg p ∈ p.support := by
  have h : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp (SkewPolynomial.support_eq_empty.mp h))
  simpa [deg] using (Finset.sup_mem_of_nonempty (f := id) h)

theorem top_ne {p : S} (hp : p ≠ 0) : p.coeff (deg p) ≠ 0 :=
  SkewPolynomial.mem_support_iff.mp (top_mem hp)

theorem coeff_product_top {p q : S} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (deg p + deg q) = p.coeff (deg p) * twist (deg p) (q.coeff (deg q)) := by
  rw [coeff_product]
  rw [Finset.sum_eq_single_of_mem (deg p) (top_mem hp)]
  · rw [Finset.sum_eq_single_of_mem (deg q) (top_mem hq)]
    · simp
    · intro j hj hne
      have hj' := le_deg hj
      rw [if_neg (by omega)]
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := le_deg hi
    have hj' := le_deg hj
    rw [if_neg (by omega)]

theorem deg_product {p q : S} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p * q) = deg p + deg q := by
  apply le_antisymm
  · apply deg_le
    intro k hk
    rw [coeff_product]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := le_deg hi
    have hj' := le_deg hj
    rw [if_neg (by omega)]
  · apply le_deg
    apply SkewPolynomial.mem_support_iff.mpr
    rw [coeff_product_top hp hq]
    exact mul_ne_zero (top_ne hp) (fun he =>
      top_ne hq ((twist_injective _) (he.trans (map_zero _).symm)))

/-- Summing the coefficients kills every product with the second shifted generator on the right. -/
def sumCoeffs : S →+ P where
  toFun p := p.sum (fun _ a => a)
  map_zero' := SkewPolynomial.sum_zero
  map_add' p q := SkewPolynomial.sum_add_index p q (fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

theorem sumCoeffs_monomial (n : ℕ) (p : P) :
    sumCoeffs (SkewPolynomial.monomial n p) = p := by
  change (SkewPolynomial.monomial n p).sum (fun (_ : ℕ) (a : P) => a) = p
  rw [SkewPolynomial.sum_monomial_index rfl]

theorem sumCoeffs_mul_y (p : S) : sumCoeffs (p * sy) = sumCoeffs p := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha n a q _ _ ih =>
    rw [add_mul, map_add, map_add, ih]
    change sumCoeffs (SkewPolynomial.monomial n a * SkewPolynomial.X) + _ = _
    rw [SkewPolynomial.monomial_mul_X, sumCoeffs_monomial, sumCoeffs_monomial]

theorem sumCoeffs_mul_y_sub (p : S) : sumCoeffs (p * (sy - 1)) = 0 := by
  rw [mul_sub, mul_one, map_sub, sumCoeffs_mul_y, sub_self]

theorem sumCoeffs_mul_x_sub_monomial (n : ℕ) (p : P) :
    sumCoeffs (SkewPolynomial.monomial n p * (sx - 1)) =
      p * (scaled n - 1) := by
  rw [mul_sub, mul_one, map_sub]
  change sumCoeffs (SkewPolynomial.monomial n p * SkewPolynomial.monomial 0 Polynomial.X) -
    sumCoeffs (SkewPolynomial.monomial n p) = _
  rw [skew_monomial_mul, Nat.add_zero, sumCoeffs_monomial, sumCoeffs_monomial, mul_sub, mul_one]
  simp [twist_apply]

theorem low_degree_shape {p : S} (hp : deg p ≤ 1) :
    p = SkewPolynomial.monomial 0 (p.coeff 0) + SkewPolynomial.monomial 1 (p.coeff 1) := by
  apply SkewPolynomial.ext
  intro i
  rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  have hc := coeff_above (p := p) (k := i) (by omega)
  simp [Ne.symm h0, Ne.symm h1, hc]

theorem low_degree_constant_impossible {p : S} (hp : deg p ≤ 1)
    (he : sumCoeffs (p * (sx - 1)) = 0) (hc : (p.coeff 1).natDegree = 0) : p = 0 := by
  have hf := low_degree_shape hp
  rw [hf, add_mul, map_add, sumCoeffs_mul_x_sub_monomial, sumCoeffs_mul_x_sub_monomial] at he
  have hc' := Polynomial.eq_C_of_natDegree_eq_zero hc
  rw [hc'] at he
  have hEval := congrArg (Polynomial.evalRingHom (1 : ℂ)) he
  simp only [map_add, map_sub, map_mul, map_one, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hEval
  have hr : Polynomial.eval (1 : ℂ) (scaled 0) = 1 := by simp [scaled]
  have hs : Polynomial.eval (1 : ℂ) (scaled 1) = 1 / 2 := by simp [scaled]
  rw [hr, hs, sub_self, mul_zero, zero_add] at hEval
  have hz := (mul_eq_zero.mp hEval).resolve_right (by norm_num)
  have h1 : p.coeff 1 = 0 := by rw [hc', hz, map_zero]
  rw [← hc', h1, zero_mul, add_zero] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (fun h => by
    have h' := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [scaled] at h')
  rw [hf, h0, h1, SkewPolynomial.monomial_zero_right, SkewPolynomial.monomial_zero_right, zero_add]

theorem represent_a : represent a = sx - 1 := by simp only [a, map_sub, represent_x, map_one]
theorem represent_b : represent b = sy - 1 := by simp only [b, map_sub, represent_y, map_one]

theorem image_relation (p : row.ker) :
    sumCoeffs (represent p.val.1 * (sx - 1)) = 0 := by
  have hp : row p = 0 := p.property
  rw [row_apply] at hp
  have he := congrArg (fun z : A => sumCoeffs (represent z)) hp
  simp only [map_add, map_mul, map_zero, represent_a, represent_b,
    sumCoeffs_mul_y_sub, add_zero] at he
  exact he

def w1 : S := represent witnessOne.val.1
def w2 : S := represent witnessTwo.val.1

theorem skew_C_ofNat (n : ℕ) [n.AtLeastTwo] :
    SkewPolynomial.C (ofNat(n) : P) = (ofNat(n) : S) :=
  map_ofNat (SkewPolynomial.CRingHom : P →+* S) n

theorem w1_shape : w1 = SkewPolynomial.monomial 0 (Polynomial.X - 2) -
    SkewPolynomial.monomial 1 (2 * (Polynomial.X - 1)) := by
  change represent ((x - 2) - 2 * a * y) = _
  simp only [map_sub, map_mul, map_ofNat, represent_x, represent_y, represent_a]
  change (SkewPolynomial.C Polynomial.X - 2) -
      2 * (SkewPolynomial.C Polynomial.X - 1) * SkewPolynomial.X = _
  rw [← skew_C_ofNat 2, ← SkewPolynomial.C_1 (R := P),
    ← SkewPolynomial.C_sub, ← SkewPolynomial.C_sub, ← SkewPolynomial.C_mul,
    SkewPolynomial.C_mul_X_eq_monomial, SkewPolynomial.C_sub]
  simp only [SkewPolynomial.monomial_zero_left]

theorem w2_shape : w2 = SkewPolynomial.monomial 2 4 - SkewPolynomial.monomial 1 6 +
    SkewPolynomial.monomial 0 2 := by
  change represent (4 * y ^ 2 - 6 * y + 2) = _
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, represent_y]
  change 4 * (SkewPolynomial.X : S) ^ 2 - 6 * SkewPolynomial.X + 2 = _
  rw [← skew_C_ofNat 4, ← skew_C_ofNat 6,
    ← skew_C_ofNat 2, SkewPolynomial.C_mul_X_pow_eq_monomial,
    SkewPolynomial.C_mul_X_eq_monomial]
  rfl

theorem w1_degree : deg w1 = 1 := by
  apply le_antisymm
  · apply deg_le
    intro i hi
    rw [w1_shape, SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial,
      SkewPolynomial.coeff_monomial, if_neg (by omega), if_neg (by omega), sub_zero]
  · apply le_deg
    rw [SkewPolynomial.mem_support_iff, w1_shape, SkewPolynomial.coeff_sub,
      SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
    simp only [Nat.reduceEqDiff, if_false, if_true, zero_sub, neg_ne_zero]
    exact mul_ne_zero (by norm_num) (fun h => by
      have h' := congrArg (Polynomial.eval (0 : ℂ)) h
      simp at h')

theorem w2_degree : deg w2 = 2 := by
  apply le_antisymm
  · apply deg_le
    intro i hi
    rw [w2_shape, SkewPolynomial.coeff_add, SkewPolynomial.coeff_sub,
      SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial,
      SkewPolynomial.coeff_monomial, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), sub_zero, add_zero]
  · apply le_deg
    norm_num [SkewPolynomial.mem_support_iff, w2_shape, SkewPolynomial.coeff_sub,
      SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial]

theorem w1_ne : w1 ≠ 0 := by
  intro h
  have ht := w1_degree
  rw [h] at ht
  contradiction

theorem w2_ne : w2 ≠ 0 := by
  intro h
  have ht := w2_degree
  rw [h] at ht
  contradiction

theorem w2_top : w2.coeff (deg w2) = 4 := by
  rw [w2_degree, w2_shape]
  norm_num [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_add,
    SkewPolynomial.coeff_monomial]

theorem no_free : ¬ Module.Free A row.ker := by
  intro h
  obtain ⟨p, hp⟩ := cyclicKer h
  obtain ⟨r, hr⟩ := hp witnessOne
  obtain ⟨s, hs⟩ := hp witnessTwo
  let u := represent p.val.1
  have hr' : represent r * u = w1 := by
    have he := congrArg (fun p : row.ker => represent p.val.1) hr
    change represent (r * p.val.1) = w1 at he
    simpa only [map_mul, u] using he
  have hs' : represent s * u = w2 := by
    have he := congrArg (fun p : row.ker => represent p.val.1) hs
    change represent (s * p.val.1) = w2 at he
    simpa only [map_mul, u] using he
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hr'
    exact w1_ne hr'.symm
  have hnr : represent r ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hr'
    exact w1_ne hr'.symm
  have hns : represent s ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hs'
    exact w2_ne hs'.symm
  have hd1 := deg_product hnr hu
  rw [hr', w1_degree] at hd1
  have hu1 : deg u ≤ 1 := by omega
  have he := image_relation p
  have hud : deg u = 1 := by
    by_contra h
    have hzero : u.coeff 1 = 0 := coeff_above (by omega)
    exact hu (low_degree_constant_impossible hu1 he (by simp [hzero]))
  have ht := coeff_product_top hns hu
  rw [← deg_product hns hu, hs', w2_top, hud] at ht
  have hm : (represent s).coeff (deg (represent s)) *
      twist (deg (represent s)) (u.coeff 1) ≠ 0 := by rw [← ht]; norm_num
  have hdegree := congrArg Polynomial.natDegree ht
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), twist_degree] at hdegree
  have hconstant : (u.coeff 1).natDegree = 0 := by
    have hzero : (4 : P).natDegree = 0 := by norm_num
    omega
  exact hu (low_degree_constant_impossible hu1 he hconstant)

end

end OMA.X_mo_181560

open OMA.X_mo_181560 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181560.main) := by
  intro h
  exact no_free (h 2 2 (by norm_num) (by norm_num) row.ker finiteKer projectiveKer)
