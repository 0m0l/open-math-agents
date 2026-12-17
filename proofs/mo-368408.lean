import OMAStatements.S_mo_368408

/-!
Disproof of MathOverflow 368408.

We take p = 3, E = F = Q_3, n = 2, and construct phi : Gal(Q_3bar / Q_3) -> GL_2(Q_3)
from the 3-adic Tate module of the CM elliptic curve W : y^2 = x^3 - x over Q_3.
-/

namespace MO368408Proof

noncomputable section

open WeierstrassCurve Filter Topology

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev Q3 := ℚ_[3]
abbrev A3 := PadicAlgCl 3
abbrev G3 := A3 ≃ₐ[Q3] A3

local instance instDecidableEqA3 : DecidableEq A3 := Classical.decEq A3

/-! ### Section 1: 3-adic basics, i in Q_3bar, and K = Q_3(i) -/

private lemma padic3_norm_int_le_one (k : ℤ) : ‖(k : Q3)‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := 3) k)

private lemma Q3_isNonarchimedean (x y : Q3) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [← PadicAlgCl.norm_extends 3 (x + y), ← PadicAlgCl.norm_extends 3 x,
      ← PadicAlgCl.norm_extends 3 y, map_add]
  exact PadicAlgCl.isNonarchimedean 3 _ _

private lemma padic3_norm_three : ‖(3 : Q3)‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

private lemma A3_norm_three : ‖(3 : A3)‖ = (3 : ℝ)⁻¹ := by
  have h : (3 : A3) = ((3 : Q3) : A3) := by norm_cast
  rw [h, PadicAlgCl.norm_extends, padic3_norm_three]

private lemma A3_norm_nat_eq_one {m : ℕ} (hdvd : ¬ (3 ∣ m)) : ‖(m : A3)‖ = 1 := by
  have h : (m : A3) = ((m : Q3) : A3) := by norm_cast
  rw [h, PadicAlgCl.norm_extends]
  have hmod : PadicInt.toZMod (m : ℤ_[3]) ≠ 0 := by
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hunit : IsUnit (m : ℤ_[3]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmod
  exact PadicInt.isUnit_iff.mp hunit

private lemma A3_norm_two : ‖(2 : A3)‖ = 1 :=
  A3_norm_nat_eq_one (by decide)

private lemma A3_norm_six : ‖(6 : A3)‖ = (3 : ℝ)⁻¹ := by
  have h : (6 : A3) = 2 * 3 := by norm_num
  rw [h, norm_mul, A3_norm_two, A3_norm_three, one_mul]

private lemma A3_norm_nine : ‖(9 : A3)‖ = (9 : ℝ)⁻¹ := by
  have h : (9 : A3) = 3 * 3 := by norm_num
  rw [h, norm_mul, A3_norm_three]
  norm_num

private lemma A3_norm_twelve : ‖(12 : A3)‖ = (3 : ℝ)⁻¹ := by
  have h : (12 : A3) = 2 * 2 * 3 := by norm_num
  rw [h, norm_mul, norm_mul, A3_norm_two, A3_norm_three]
  norm_num

private lemma A3_norm_thirty : ‖(30 : A3)‖ = (3 : ℝ)⁻¹ := by
  have h5 : ‖(5 : A3)‖ = 1 := A3_norm_nat_eq_one (by decide)
  have h : (30 : A3) = 2 * 5 * 3 := by norm_num
  rw [h, norm_mul, norm_mul, A3_norm_two, h5, A3_norm_three]
  norm_num

private lemma A3_norm_thirtysix : ‖(36 : A3)‖ = (9 : ℝ)⁻¹ := by
  have h : (36 : A3) = 2 * 2 * 9 := by norm_num
  rw [h, norm_mul, norm_mul, A3_norm_two, A3_norm_nine]
  norm_num

private lemma A3_norm_add_eq_left {x y : A3} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (PadicAlgCl.isNonarchimedean 3 x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hle : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      simpa [add_sub_cancel_right] using PadicAlgCl.isNonarchimedean 3 (x + y) (-y)
    rw [norm_neg] at hle
    exact (max_lt hlt h).not_ge hle

private lemma A3_norm_sub_eq_left {x y : A3} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact A3_norm_add_eq_left (by simpa using h)

private lemma neg_one_not_sq_Q3 (x : Q3) : x ^ 2 ≠ -1 := by
  intro hx
  have hnx : ‖x‖ = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by
      rw [← norm_pow, hx, norm_neg, norm_one]
    nlinarith [norm_nonneg x]
  let z : ℤ_[3] := ⟨x, le_of_eq hnx⟩
  have hz : z ^ 2 = -1 := by
    apply Subtype.ext
    change x ^ 2 = -1
    exact hx
  have hmod : (PadicInt.toZMod z) ^ 2 = -1 := by
    rw [← map_pow, hz, map_neg, map_one]
  revert hmod
  generalize PadicInt.toZMod z = u
  fin_cases u <;> decide

private lemma norm_sq_add_one_eq_one_of_norm_le_one {x : Q3} (hx : ‖x‖ ≤ 1) :
    ‖x ^ 2 + 1‖ = 1 := by
  let z : ℤ_[3] := ⟨x, hx⟩
  have hmod : PadicInt.toZMod (z ^ 2 + 1) ≠ 0 := by
    rw [map_add, map_pow, map_one]
    generalize PadicInt.toZMod z = u
    fin_cases u <;> decide
  have hunit : IsUnit (z ^ 2 + 1) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmod
  exact PadicInt.isUnit_iff.mp hunit

private lemma exists_i3 : ∃ z : A3, z ^ 2 = -1 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial A3).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · simp
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial A3) hdeg
  refine ⟨z, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hz
  linear_combination hz

private def i3 : A3 := Classical.choose exists_i3

private lemma i3_sq : i3 ^ 2 = -1 := Classical.choose_spec exists_i3

private lemma i3_ne_zero : i3 ≠ 0 := by
  intro h
  have := i3_sq
  rw [h] at this
  norm_num at this

private lemma i3_norm : ‖i3‖ = 1 := by
  have h : ‖i3‖ ^ 2 = 1 := by rw [← norm_pow, i3_sq, norm_neg, norm_one]
  nlinarith [norm_nonneg i3]

private lemma gal_i3_eq (g : G3) : g i3 = i3 ∨ g i3 = -i3 := by
  have h : (g i3) ^ 2 = i3 ^ 2 := by
    rw [← map_pow, i3_sq, map_neg, map_one]
  have h' : (g i3 - i3) * (g i3 + i3) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

private lemma minpoly_i3 : minpoly Q3 i3 = Polynomial.X ^ 2 + 1 := by
  have hp : Polynomial.Monic (Polynomial.X ^ 2 + 1 : Polynomial Q3) := by
    apply Polynomial.monic_X_pow_add_C; norm_num
  have hroot : Polynomial.aeval i3 (Polynomial.X ^ 2 + 1 : Polynomial Q3) = 0 := by
    simp [i3_sq]
  have hnat : (Polynomial.X ^ 2 + 1 : Polynomial Q3).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial Q3) := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    rw [Polynomial.mem_roots hp.ne_zero] at ha
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at ha
    exact neg_one_not_sq_Q3 a (by linear_combination ha)
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hp).symm

private lemma exists_conj_i3 : ∃ τ : G3, τ i3 = -i3 := by
  have hint : IsIntegral Q3 i3 := Algebra.IsIntegral.isIntegral i3
  let pb := IntermediateField.adjoin.powerBasis hint
  have hroot : Polynomial.aeval (-i3) (minpoly Q3 i3) = 0 := by
    rw [minpoly_i3]; simp [i3_sq]
  have hgen : minpoly Q3 pb.gen = minpoly Q3 i3 := by
    have h1 := minpoly.algHom_eq (IntermediateField.adjoin Q3 ({i3} : Set A3)).val
      (IntermediateField.adjoin Q3 ({i3} : Set A3)).val.injective pb.gen
    have hval : (IntermediateField.adjoin Q3 ({i3} : Set A3)).val pb.gen = i3 := rfl
    rw [hval] at h1
    exact h1.symm
  have hroot' : Polynomial.aeval (-i3) (minpoly Q3 pb.gen) = 0 := by
    rw [hgen]; exact hroot
  let f : IntermediateField.adjoin Q3 ({i3} : Set A3) →ₐ[Q3] A3 := pb.lift (-i3) hroot'
  let g : A3 →ₐ[Q3] A3 := f.liftNormal A3
  have hbij : Function.Bijective g := AlgHom.normal_bijective Q3 A3 A3 g
  refine ⟨AlgEquiv.ofBijective g hbij, ?_⟩
  change g i3 = -i3
  have hc := f.liftNormal_commutes A3 pb.gen
  have hval : algebraMap (IntermediateField.adjoin Q3 ({i3} : Set A3)) A3 pb.gen = i3 := rfl
  rw [hval] at hc
  rw [hc]
  exact pb.lift_gen (-i3) hroot'

private def K3 : IntermediateField Q3 A3 :=
  IntermediateField.adjoin Q3 ({i3} : Set A3)

private def H3 : Subgroup G3 := K3.fixingSubgroup

private lemma mem_K3_iff (z : A3) :
    z ∈ K3 ↔ ∃ a b : Q3, z = algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3 := by
  constructor
  · intro hz
    have hint : IsIntegral Q3 i3 := Algebra.IsIntegral.isIntegral i3
    let pb := IntermediateField.adjoin.powerBasis hint
    let v : K3 := ⟨z, hz⟩
    have hdim : pb.dim = 2 := by
      have hnat : (minpoly Q3 i3).natDegree = 2 := by
        rw [minpoly_i3, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
        simp
      simpa [pb] using hnat
    have hv := pb.basis.sum_repr v
    have h01 : ∑ j : Fin pb.dim, pb.basis.repr v j • pb.basis j =
        pb.basis.repr v ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
        pb.basis.repr v ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      have heq : Finset.univ = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin pb.dim)) := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
          true_iff]
        omega
      rw [heq, Finset.sum_pair]
      simp
    rw [h01] at hv
    refine ⟨pb.basis.repr v ⟨0, by omega⟩, pb.basis.repr v ⟨1, by omega⟩, ?_⟩
    have hval := congr_arg Subtype.val hv.symm
    have hgen : (pb.gen : A3) = i3 := rfl
    simpa [v, pb, Algebra.smul_def, hgen] using hval
  · rintro ⟨a, b, rfl⟩
    exact K3.add_mem (K3.algebraMap_mem a)
      (K3.mul_mem (K3.algebraMap_mem b) (IntermediateField.subset_adjoin Q3 {i3} rfl))

private lemma mem_H3_iff (g : G3) : g ∈ H3 ↔ g i3 = i3 := by
  rw [H3, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg
    exact hg i3 (IntermediateField.subset_adjoin Q3 {i3} rfl)
  · intro hg x hx
    obtain ⟨a, b, rfl⟩ := (mem_K3_iff x).mp hx
    simp [hg]

private lemma H3_isOpen : IsOpen (H3 : Set G3) := by
  have hfin : FiniteDimensional Q3 K3 :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i3)
  exact IntermediateField.fixingSubgroup_isOpen K3

private lemma H3_finiteIndex : H3.FiniteIndex := by
  obtain ⟨τ, hτ⟩ := exists_conj_i3
  have hfin : Finite (G3 ⧸ H3) := by
    let f : Bool → G3 ⧸ H3 := fun b => if b then (1 : G3) else τ
    refine Finite.of_surjective f ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rcases gal_i3_eq g with hg | hg
      · refine ⟨true, ?_⟩
        simp only [f, ↓reduceIte, QuotientGroup.eq, inv_one, one_mul]
        exact (mem_H3_iff g).mpr hg
      · refine ⟨false, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq]
        rw [mem_H3_iff]
        change τ.symm (g i3) = i3
        rw [hg, map_neg, show τ.symm i3 = -i3 by
          apply τ.injective; rw [AlgEquiv.apply_symm_apply, map_neg, hτ, neg_neg]]
        simp
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma norm_K3_eq_zpow {z : A3} (hz : z ∈ K3) (h0 : z ≠ 0) :
    ∃ k : ℤ, ‖z‖ = (3 : ℝ) ^ k := by
  obtain ⟨a, b, rfl⟩ := (mem_K3_iff z).mp hz
  have hprod : (algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3) *
      (algebraMap Q3 A3 a - algebraMap Q3 A3 b * i3) =
      algebraMap Q3 A3 (a ^ 2 + b ^ 2) := by
    have hi := i3_sq
    rw [map_add, map_pow, map_pow]
    linear_combination -(algebraMap Q3 A3 b) ^ 2 * hi
  have hle1 : ‖algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3‖ ≤ max ‖a‖ ‖b‖ := by
    calc ‖algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3‖
        ≤ max ‖algebraMap Q3 A3 a‖ ‖algebraMap Q3 A3 b * i3‖ :=
          PadicAlgCl.isNonarchimedean 3 _ _
      _ = max ‖a‖ ‖b‖ := by
          rw [norm_mul, i3_norm, mul_one, PadicAlgCl.norm_extends, PadicAlgCl.norm_extends]
  have hle2 : ‖algebraMap Q3 A3 a - algebraMap Q3 A3 b * i3‖ ≤ max ‖a‖ ‖b‖ := by
    rw [sub_eq_add_neg]
    calc ‖algebraMap Q3 A3 a + -(algebraMap Q3 A3 b * i3)‖
        ≤ max ‖algebraMap Q3 A3 a‖ ‖-(algebraMap Q3 A3 b * i3)‖ :=
          PadicAlgCl.isNonarchimedean 3 _ _
      _ = max ‖a‖ ‖b‖ := by
          rw [norm_neg, norm_mul, i3_norm, mul_one,
            PadicAlgCl.norm_extends, PadicAlgCl.norm_extends]
  have hsq : ‖a ^ 2 + b ^ 2‖ = (max ‖a‖ ‖b‖) ^ 2 := by
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · rw [max_eq_right hab]
      by_cases hb0 : b = 0
      · subst hb0
        have ha0 : a = 0 := norm_le_zero_iff.mp (by simpa using hab)
        subst ha0
        simp at h0
      · have hdiv : ‖a / b‖ ≤ 1 := by
          rw [norm_div]
          exact div_le_one_of_le₀ hab (norm_nonneg b)
        have h1 := norm_sq_add_one_eq_one_of_norm_le_one hdiv
        have heq : a ^ 2 + b ^ 2 = ((a / b) ^ 2 + 1) * b ^ 2 := by field_simp [hb0]
        rw [heq, norm_mul, h1, one_mul, norm_pow]
    · rw [max_eq_left hba]
      by_cases ha0 : a = 0
      · subst ha0
        have hb0 : b = 0 := norm_le_zero_iff.mp (by simpa using hba)
        subst hb0
        simp at h0
      · have hdiv : ‖b / a‖ ≤ 1 := by
          rw [norm_div]
          exact div_le_one_of_le₀ hba (norm_nonneg a)
        have h1 := norm_sq_add_one_eq_one_of_norm_le_one hdiv
        have heq : a ^ 2 + b ^ 2 = ((b / a) ^ 2 + 1) * a ^ 2 := by field_simp [ha0]; ring
        rw [heq, norm_mul, h1, one_mul, norm_pow]
  have hnorm_eq : ‖algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3‖ = max ‖a‖ ‖b‖ := by
    have hmul : ‖algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3‖ *
        ‖algebraMap Q3 A3 a - algebraMap Q3 A3 b * i3‖ = (max ‖a‖ ‖b‖) ^ 2 := by
      rw [← norm_mul, hprod, PadicAlgCl.norm_extends, hsq]
    have hpos : 0 < max ‖a‖ ‖b‖ := lt_of_lt_of_le (norm_pos_iff.mpr h0) hle1
    nlinarith [norm_nonneg (algebraMap Q3 A3 a + algebraMap Q3 A3 b * i3),
               norm_nonneg (algebraMap Q3 A3 a - algebraMap Q3 A3 b * i3)]
  rw [hnorm_eq]
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · rw [max_eq_right hab]
    have hb0 : b ≠ 0 := by
      intro hb
      subst hb
      have ha0 : a = 0 := norm_le_zero_iff.mp (by simpa using hab)
      subst ha0
      simp at h0
    exact ⟨-Padic.valuation b, by rw [Padic.norm_eq_zpow_neg_valuation hb0]; norm_cast⟩
  · rw [max_eq_left hba]
    have ha0 : a ≠ 0 := by
      intro ha
      subst ha
      have hb0 : b = 0 := norm_le_zero_iff.mp (by simpa using hba)
      subst hb0
      simp at h0
    exact ⟨-Padic.valuation a, by rw [Padic.norm_eq_zpow_neg_valuation ha0]; norm_cast⟩

/-! ### Section 2: The elliptic curve W : y^2 = x^3 - x, CM endomorphism [i], and Galois action -/

private def W0 : WeierstrassCurve.Affine Q3 :=
  ⟨0, 0, 0, -1, 0⟩

private abbrev WA : WeierstrassCurve.Affine A3 :=
  W0.baseChange A3

private lemma WA_a1 : WA.a₁ = 0 := by simp [WA, W0]
private lemma WA_a2 : WA.a₂ = 0 := by simp [WA, W0]
private lemma WA_a3 : WA.a₃ = 0 := by simp [WA, W0]
private lemma WA_a4 : WA.a₄ = -1 := by simp [WA, W0]
private lemma WA_a6 : WA.a₆ = 0 := by simp [WA, W0]

private lemma WA_Δ : WA.Δ = 64 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WA, W0]
  norm_num

private lemma WA_Δ_ne_zero : WA.Δ ≠ 0 := by
  rw [WA_Δ]; norm_num

private lemma WA_equation_iff (x y : A3) : WA.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WA_a1, WA_a2, WA_a3, WA_a4, WA_a6]
  constructor <;> intro h <;> linear_combination h

private lemma WA_nonsingular_iff (x y : A3) : WA.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero WA_Δ_ne_zero, WA_equation_iff]

private lemma WA_negY (x y : A3) : WA.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, WA, W0]

private lemma WA_addX (x₁ x₂ l : A3) : WA.addX x₁ x₂ l = l ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, WA, W0]

private lemma WA_addY (x₁ x₂ y₁ l : A3) :
    WA.addY x₁ x₂ y₁ l = -(l * (WA.addX x₁ x₂ l - x₁) + y₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WA, W0]

private lemma WA_slope_eq_tangent {x y : A3} (hy : y ≠ 0) :
    WA.slope x x y y = (3 * x ^ 2 - 1) / (2 * y) := by
  have hy' : y ≠ WA.negY x y := by
    rw [WA_negY]
    intro h
    apply hy
    have h2 : (2 : A3) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
  simp [WA, W0]
  ring

private lemma WA_slope_eq_secant {x₁ x₂ y₁ y₂ : A3} (hx : x₁ ≠ x₂) :
    WA.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
  WeierstrassCurve.Affine.slope_of_X_ne hx

private lemma WA_mulI_nonsingular {x y : A3} (h : WA.Nonsingular x y) :
    WA.Nonsingular (-x) (i3 * y) := by
  rw [WA_nonsingular_iff] at h ⊢
  have hi := i3_sq
  calc (i3 * y) ^ 2 = i3 ^ 2 * y ^ 2 := by ring
    _ = -1 * (x ^ 3 - x) := by rw [hi, h]
    _ = (-x) ^ 3 - (-x) := by ring

private def mulI : WA.Point →+ WA.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y h => .some (-x) (i3 * y) (WA_mulI_nonsingular h)
  map_zero' := rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
    by_cases hxy : x₁ = x₂ ∧ y₁ = WA.negY x₂ y₂
    · have hxy' : -x₁ = -x₂ ∧ i3 * y₁ = WA.negY (-x₂) (i3 * y₂) := by
        rw [WA_negY] at hxy ⊢
        exact ⟨congrArg Neg.neg hxy.1, by rw [hxy.2]; ring⟩
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
    · have hxy' : ¬(-x₁ = -x₂ ∧ i3 * y₁ = WA.negY (-x₂) (i3 * y₂)) := by
        intro ⟨hx', hy'⟩
        apply hxy
        rw [WA_negY] at hy' ⊢
        refine ⟨neg_inj.mp hx', ?_⟩
        have : i3 * (y₁ + y₂) = 0 := by linear_combination hy'
        have h0 := (mul_eq_zero.mp this).resolve_left i3_ne_zero
        linear_combination h0
      rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hxy']
      dsimp only
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      have hsl : WA.slope (-x₁) (-x₂) (i3 * y₁) (i3 * y₂) = -i3 * WA.slope x₁ x₂ y₁ y₂ := by
        by_cases hx : x₁ = x₂
        · subst hx
          have hy : y₁ ≠ WA.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
          have hy' : i3 * y₁ ≠ WA.negY (-x₁) (i3 * y₂) := fun h => hxy' ⟨rfl, h⟩
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
          rw [WA_negY, WA_negY]
          simp only [WA, W0, WeierstrassCurve.Affine.baseChange_a₁,
            WeierstrassCurve.Affine.baseChange_a₂,
            WeierstrassCurve.Affine.baseChange_a₄, map_zero, map_neg, map_one]
          have hden : y₁ - -y₁ ≠ 0 := by
            have hy12 : y₁ = y₂ := by
              have h1 := (WA_nonsingular_iff x₁ y₁).mp h₁
              have h2 := (WA_nonsingular_iff x₁ y₂).mp h₂
              have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h1 - h2
              rcases mul_eq_zero.mp hsq with hsub | hadd
              · linear_combination hsub
              · exfalso; rw [WA_negY] at hy; exact hy (by linear_combination hadd)
            subst hy12
            rw [WA_negY] at hy
            intro h; exact hy (by linear_combination h)
          have hden' : i3 * y₁ - -(i3 * y₁) ≠ 0 := by
            rw [show i3 * y₁ - -(i3 * y₁) = i3 * (y₁ - -y₁) by ring]
            exact mul_ne_zero i3_ne_zero hden
          have hi := i3_sq
          rw [mul_div_assoc', div_eq_div_iff hden' hden]
          linear_combination (3 * x₁ ^ 2 - 1) * (y₁ - -y₁) * hi
        · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_inj.mp h)
          rw [WA_slope_eq_secant hx, WA_slope_eq_secant hx']
          have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
          have hsub' : -x₁ - -x₂ ≠ 0 := by
            rw [show -x₁ - -x₂ = -(x₁ - x₂) by ring]; exact neg_ne_zero.mpr hsub
          rw [mul_div_assoc', div_eq_div_iff hsub' hsub]
          ring
      have haddx : WA.addX (-x₁) (-x₂) (WA.slope (-x₁) (-x₂) (i3 * y₁) (i3 * y₂)) =
          -WA.addX x₁ x₂ (WA.slope x₁ x₂ y₁ y₂) := by
        rw [WA_addX, WA_addX, hsl]
        have hi := i3_sq
        linear_combination (WA.slope x₁ x₂ y₁ y₂) ^ 2 * hi
      refine ⟨haddx.symm, ?_⟩
      rw [WA_addY, WA_addY, haddx, hsl]
      ring

private lemma mulI_mulI (P : WA.Point) : mulI (mulI P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero, neg_zero]
  · change WeierstrassCurve.Affine.Point.some (- -x) (i3 * (i3 * y)) _ =
      -WeierstrassCurve.Affine.Point.some x y h
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq, WA_negY]
    have hi := i3_sq
    refine ⟨neg_neg x, ?_⟩
    linear_combination y * hi

private def galAct (g : G3) : WA.Point →+ WA.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W0) g.toAlgHom

private lemma galAct_one (P : WA.Point) : galAct 1 P = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private lemma galAct_mul (g₁ g₂ : G3) (P : WA.Point) :
    galAct (g₁ * g₂) P = galAct g₁ (galAct g₂ P) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private lemma galAct_mulI_of_eq (g : G3) (hg : g i3 = i3) (P : WA.Point) :
    galAct g (mulI P) = mulI (galAct g P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
  · dsimp only [mulI, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [galAct, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
    dsimp only [mulI, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨map_neg g x, by simp [hg]⟩

private lemma galAct_mulI_of_neg (g : G3) (hg : g i3 = -i3) (P : WA.Point) :
    galAct g (mulI P) = -(mulI (galAct g P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero, neg_zero]
  · dsimp only [mulI, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [galAct, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
    dsimp only [mulI, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq, WA_negY]
    exact ⟨map_neg g x, by simp [hg]⟩

/-! ### Section 3: Explicit multiplication-by-3 formula and 3-adic norms -/

private def psi3 (x : A3) : A3 := 3 * x ^ 4 - 6 * x ^ 2 - 1

private def phi3 (x : A3) : A3 :=
  x ^ 9 + 12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3 + 9 * x

private lemma three_nsmul_eq (P : WA.Point) : (3 : ℕ) • P = (P + P) + P := by
  rw [succ_nsmul, two_smul]

private lemma three_smul_eq_zero_iff {x y : A3} (h : WA.Nonsingular x y) :
    (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ psi3 x = 0 := by
  have heq : y ^ 2 = x ^ 3 - x := (WA_nonsingular_iff x y).mp h
  rw [three_nsmul_eq]
  by_cases hy : y = 0
  · subst hy
    have h2 : WeierstrassCurve.Affine.Point.some x 0 h +
        WeierstrassCurve.Affine.Point.some x 0 h = 0 := by
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [WA_negY]; simp)]
    rw [h2, zero_add]
    constructor
    · intro h0; exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · intro hpsi
      exfalso
      have hx3 : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hx3 with hx01 | hxm1
      · rcases mul_eq_zero.mp hx01 with rfl | hx1
        · norm_num [psi3] at hpsi
        · have hx : x = 1 := by linear_combination hx1
          subst hx; norm_num [psi3] at hpsi
      · have hx : x = -1 := by linear_combination hxm1
        subst hx; norm_num [psi3] at hpsi
  · have hny : ¬(x = x ∧ y = WA.negY x y) := by
      rw [WA_negY]
      rintro ⟨_, hneg⟩
      apply hy
      have : (2 : A3) * y = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [WeierstrassCurve.Affine.Point.add_some hny]
    have hx2 : WA.addX x x (WA.slope x x y y) = (x ^ 2 + 1) ^ 2 / (4 * y ^ 2) := by
      rw [WA_addX, WA_slope_eq_tangent hy, div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
      have h4y2 : (4 : A3) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
      rw [sub_sub, ← two_mul, div_sub' h4y2, div_eq_div_iff h4y2 h4y2]
      linear_combination -8 * x * (4 * y ^ 2) * heq
    have hdiff : WA.addX x x (WA.slope x x y y) - x = -psi3 x / (4 * y ^ 2) := by
      rw [hx2]
      have h4y2 : (4 : A3) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
      rw [div_sub' h4y2, div_eq_div_iff h4y2 h4y2]
      unfold psi3
      linear_combination -4 * x * (4 * y ^ 2) * heq
    constructor
    · intro h0
      have hneg := eq_neg_of_add_eq_zero_left h0
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
      have hzero : -psi3 x / (4 * y ^ 2) = 0 := by rw [← hdiff, hneg.1, sub_self]
      have hy2 : (4 : A3) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
      have := (div_eq_zero_iff.mp hzero).resolve_right hy2
      linear_combination -this
    · intro hpsi
      have hx2eq : WA.addX x x (WA.slope x x y y) = x := by
        have : WA.addX x x (WA.slope x x y y) - x = 0 := by rw [hdiff, hpsi]; simp
        linear_combination this
      have hy2eq : WA.addY x x y (WA.slope x x y y) = WA.negY x y := by
        rw [WA_addY, hx2eq, sub_self, mul_zero, zero_add, WA_negY]
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx2eq hy2eq

private lemma three_smul_some_x {x y : A3} (h : WA.Nonsingular x y)
    (hy : y ≠ 0) (hpsi : psi3 x ≠ 0) :
    ∃ (y₃ : A3) (h₃ : WA.Nonsingular (phi3 x / (psi3 x) ^ 2) y₃),
      (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some (phi3 x / (psi3 x) ^ 2) y₃ h₃ := by
  have heq : y ^ 2 = x ^ 3 - x := (WA_nonsingular_iff x y).mp h
  rw [three_nsmul_eq]
  have hny : ¬(x = x ∧ y = WA.negY x y) := by
    rw [WA_negY]
    rintro ⟨_, hneg⟩
    apply hy
    have : (2 : A3) * y = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [WeierstrassCurve.Affine.Point.add_some hny]
  set l := WA.slope x x y y
  set x₂ := WA.addX x x l
  set y₂ := WA.addY x x y l
  have hl : l = (3 * x ^ 2 - 1) / (2 * y) := WA_slope_eq_tangent hy
  have hu : x ^ 3 - x ≠ 0 := by rw [← heq]; exact pow_ne_zero 2 hy
  have h4u : (4 : A3) * (x ^ 3 - x) ≠ 0 := mul_ne_zero (by norm_num) hu
  have hx2 : x₂ = (x ^ 2 + 1) ^ 2 / (4 * (x ^ 3 - x)) := by
    change WA.addX x x l = _
    rw [WA_addX, hl, div_pow, show (2 * y) ^ 2 = 4 * (x ^ 3 - x) by linear_combination 4 * heq]
    rw [sub_sub, ← two_mul, div_sub' h4u, div_eq_div_iff h4u h4u]
    ring
  have hdiff : x₂ - x = -psi3 x / (4 * (x ^ 3 - x)) := by
    rw [hx2, div_sub' h4u, div_eq_div_iff h4u h4u]
    unfold psi3
    ring
  have hx2ne : x₂ ≠ x := by
    intro hxx
    have h0 : -psi3 x / (4 * (x ^ 3 - x)) = 0 := by rw [← hdiff, hxx, sub_self]
    have := (div_eq_zero_iff.mp h0).resolve_right h4u
    exact hpsi (by linear_combination -this)
  have hny2 : ¬(x₂ = x ∧ y₂ = WA.negY x y) := fun hc => hx2ne hc.1
  rw [WeierstrassCurve.Affine.Point.add_some hny2]
  have hx3 : WA.addX x₂ x (WA.slope x₂ x y₂ y) = phi3 x / (psi3 x) ^ 2 := by
    rw [WA_addX, WA_slope_eq_secant hx2ne]
    have hy2sub : y₂ - y = (-l * (x₂ - x) - 2 * y) := by
      change WA.addY x x y l - y = _
      rw [WA_addY]
      ring
    have hmu : (y₂ - y) / (x₂ - x) =
        ((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) / (-2 * y * psi3 x) := by
      rw [hy2sub, hdiff, hl]
      have h2y : (2 : A3) * y ≠ 0 := mul_ne_zero (by norm_num) hy
      have h8yu : (2 * y) * (4 * (x ^ 3 - x)) ≠ 0 := mul_ne_zero h2y h4u
      have hden1 : -psi3 x / (4 * (x ^ 3 - x)) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr hpsi) h4u
      have hden2 : -2 * y * psi3 x ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hy) hpsi
      rw [div_eq_div_iff hden1 hden2]
      have hnum : -((3 * x ^ 2 - 1) / (2 * y)) * (-psi3 x / (4 * (x ^ 3 - x))) - 2 * y =
          ((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) / ((2 * y) * (4 * (x ^ 3 - x))) := by
        rw [neg_mul, div_mul_div_comm, mul_neg, neg_div, neg_neg, div_sub' h8yu]
        congr 1
        linear_combination -16 * (x ^ 3 - x) * heq
      rw [hnum, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff h8yu h4u]
      ring
    have hmu2 : ((y₂ - y) / (x₂ - x)) ^ 2 =
        ((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) ^ 2 /
          (4 * (x ^ 3 - x) * (psi3 x) ^ 2) := by
      rw [hmu, div_pow]
      congr 1
      calc (-2 * y * psi3 x) ^ 2 = 4 * y ^ 2 * (psi3 x) ^ 2 := by ring
        _ = 4 * (x ^ 3 - x) * (psi3 x) ^ 2 := by rw [heq]
    rw [hmu2, hx2]
    have hpsi2 : (psi3 x) ^ 2 ≠ 0 := pow_ne_zero 2 hpsi
    have hden : 4 * (x ^ 3 - x) * (psi3 x) ^ 2 ≠ 0 := mul_ne_zero h4u hpsi2
    rw [eq_div_iff hpsi2]
    apply mul_left_cancel₀ h4u
    have h1 : 4 * (x ^ 3 - x) *
        ((((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) ^ 2 /
          (4 * (x ^ 3 - x) * psi3 x ^ 2) - (x ^ 2 + 1) ^ 2 / (4 * (x ^ 3 - x)) - x) *
          psi3 x ^ 2) =
        ((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) ^ 2 -
          (x ^ 2 + 1) ^ 2 * psi3 x ^ 2 - 4 * (x ^ 3 - x) * x * psi3 x ^ 2 := by
      rw [sub_mul, sub_mul, mul_sub, mul_sub]
      have t1 : 4 * (x ^ 3 - x) *
          (((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) ^ 2 /
            (4 * (x ^ 3 - x) * psi3 x ^ 2) * psi3 x ^ 2) =
          ((3 * x ^ 2 - 1) * psi3 x - 16 * (x ^ 3 - x) ^ 2) ^ 2 := by
        rw [mul_left_comm, ← mul_assoc, mul_assoc (_ / _), div_mul_cancel₀ _ hden]
      have t2 : 4 * (x ^ 3 - x) * ((x ^ 2 + 1) ^ 2 / (4 * (x ^ 3 - x)) * psi3 x ^ 2) =
          (x ^ 2 + 1) ^ 2 * psi3 x ^ 2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ h4u]
      rw [t1, t2]
      ring
    rw [h1]
    unfold phi3 psi3
    ring
  refine ⟨WA.addY x₂ x y₂ (WA.slope x₂ x y₂ y), ?_, ?_⟩
  · rw [← hx3]
    exact WeierstrassCurve.Affine.nonsingular_add
      (WeierstrassCurve.Affine.nonsingular_add h h hny) h hny2
  · congr 1

/-! ### 3-adic norm theorems for psi3, phi3, and 3^n-torsion points -/

private lemma norm_psi3_eq_one_of_norm_le_one {x : A3} (hx : ‖x‖ ≤ 1) :
    ‖psi3 x‖ = 1 := by
  unfold psi3
  have h1 : ‖3 * x ^ 4‖ ≤ (3 : ℝ)⁻¹ := by
    rw [norm_mul, A3_norm_three, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg x) hx (n := 4)]
  have h2 : ‖6 * x ^ 2‖ ≤ (3 : ℝ)⁻¹ := by
    rw [norm_mul, A3_norm_six, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg x) hx (n := 2)]
  have h12 : ‖3 * x ^ 4 - 6 * x ^ 2‖ ≤ (3 : ℝ)⁻¹ := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean 3 _ _).trans (by rw [norm_neg]; exact max_le h1 h2)
  have hlt : ‖3 * x ^ 4 - 6 * x ^ 2‖ < ‖(-1 : A3)‖ := by
    rw [norm_neg, norm_one]; linarith
  have heq : 3 * x ^ 4 - 6 * x ^ 2 - 1 = (-1 : A3) + (3 * x ^ 4 - 6 * x ^ 2) := by ring
  rw [heq, A3_norm_add_eq_left hlt, norm_neg, norm_one]

private lemma norm_phi3_le_one_of_norm_le_one {x : A3} (hx : ‖x‖ ≤ 1) :
    ‖phi3 x‖ ≤ 1 := by
  unfold phi3
  have h9 : ‖x ^ 9‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
  have h7 : ‖12 * x ^ 7‖ ≤ 1 := by
    rw [norm_mul, A3_norm_twelve, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg x) hx (n := 7)]
  have h5 : ‖30 * x ^ 5‖ ≤ 1 := by
    rw [norm_mul, A3_norm_thirty, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg x) hx (n := 5)]
  have h3 : ‖36 * x ^ 3‖ ≤ 1 := by
    rw [norm_mul, A3_norm_thirtysix, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg x) hx (n := 3)]
  have h1 : ‖9 * x‖ ≤ 1 := by
    rw [norm_mul, A3_norm_nine]
    nlinarith [norm_nonneg x]
  have s1 : ‖x ^ 9 + 12 * x ^ 7‖ ≤ 1 :=
    (PadicAlgCl.isNonarchimedean 3 _ _).trans (max_le h9 h7)
  have s2 : ‖x ^ 9 + 12 * x ^ 7 + 30 * x ^ 5‖ ≤ 1 :=
    (PadicAlgCl.isNonarchimedean 3 _ _).trans (max_le s1 h5)
  have s3 : ‖x ^ 9 + 12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean 3 _ _).trans (by rw [norm_neg]; exact max_le s2 h3)
  exact (PadicAlgCl.isNonarchimedean 3 _ _).trans (max_le s3 h1)

private lemma norm_phi3_eq_pow_nine_of_one_lt_norm {x : A3} (hx : 1 < ‖x‖) :
    ‖phi3 x‖ = ‖x‖ ^ 9 := by
  unfold phi3
  have hx0 : 0 < ‖x‖ := by linarith
  have hlt7 : ‖12 * x ^ 7‖ < ‖x ^ 9‖ := by
    rw [norm_mul, A3_norm_twelve, norm_pow, norm_pow]
    have h79 : ‖x‖ ^ 7 < ‖x‖ ^ 9 := pow_lt_pow_right₀ hx (by decide)
    nlinarith [pow_pos hx0 7]
  have hlt5 : ‖30 * x ^ 5‖ < ‖x ^ 9‖ := by
    rw [norm_mul, A3_norm_thirty, norm_pow, norm_pow]
    have h59 : ‖x‖ ^ 5 < ‖x‖ ^ 9 := pow_lt_pow_right₀ hx (by decide)
    nlinarith [pow_pos hx0 5]
  have hlt3 : ‖36 * x ^ 3‖ < ‖x ^ 9‖ := by
    rw [norm_mul, A3_norm_thirtysix, norm_pow, norm_pow]
    have h39 : ‖x‖ ^ 3 < ‖x‖ ^ 9 := pow_lt_pow_right₀ hx (by decide)
    nlinarith [pow_pos hx0 3]
  have hlt1 : ‖9 * x‖ < ‖x ^ 9‖ := by
    rw [norm_mul, A3_norm_nine, norm_pow]
    have h19 : ‖x‖ ^ 1 < ‖x‖ ^ 9 := pow_lt_pow_right₀ hx (by decide)
    rw [pow_one] at h19
    nlinarith
  have hrest : ‖12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3 + 9 * x‖ < ‖x ^ 9‖ := by
    have a1 : ‖12 * x ^ 7 + 30 * x ^ 5‖ < ‖x ^ 9‖ :=
      (PadicAlgCl.isNonarchimedean 3 _ _).trans_lt (max_lt hlt7 hlt5)
    have a2 : ‖12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3‖ < ‖x ^ 9‖ := by
      rw [sub_eq_add_neg]
      exact (PadicAlgCl.isNonarchimedean 3 _ _).trans_lt (by rw [norm_neg]; exact max_lt a1 hlt3)
    exact (PadicAlgCl.isNonarchimedean 3 _ _).trans_lt (max_lt a2 hlt1)
  have heq : x ^ 9 + 12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3 + 9 * x =
      x ^ 9 + (12 * x ^ 7 + 30 * x ^ 5 - 36 * x ^ 3 + 9 * x) := by ring
  rw [heq, A3_norm_add_eq_left hrest, norm_pow]

private lemma norm_pow_four_of_psi3_eq_zero {x : A3} (h : psi3 x = 0) : ‖x‖ ^ 4 = 3 := by
  have hgt : 1 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have h1 := norm_psi3_eq_one_of_norm_le_one hle
    rw [h, norm_zero] at h1
    norm_num at h1
  have hfact : 3 * x ^ 2 * (x ^ 2 - 2) = 1 := by
    unfold psi3 at h
    linear_combination h
  have hx2gt : ‖(2 : A3)‖ < ‖x ^ 2‖ := by
    rw [A3_norm_two, norm_pow]
    nlinarith
  have hsub : ‖x ^ 2 - 2‖ = ‖x‖ ^ 2 := by
    rw [A3_norm_sub_eq_left hx2gt, norm_pow]
  have hnorm : ‖3 * x ^ 2 * (x ^ 2 - 2)‖ = 1 := by rw [hfact, norm_one]
  rw [norm_mul, norm_mul, A3_norm_three, norm_pow, hsub] at hnorm
  nlinarith

private lemma norm_three_smul_step {x y xQ yQ : A3}
    (h : WA.Nonsingular x y) (hQ : WA.Nonsingular xQ yQ)
    (h3 : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some xQ yQ hQ)
    {k : ℕ} (hxQ : ‖xQ‖ ^ (4 * 9 ^ k) = 3) :
    ‖x‖ ^ (4 * 9 ^ (k + 1)) = 3 := by
  have hxQ_gt1 : 1 < ‖xQ‖ := by
    by_contra hle
    push Not at hle
    have hpow : ‖xQ‖ ^ (4 * 9 ^ k) ≤ 1 := pow_le_one₀ (norm_nonneg xQ) hle
    linarith
  have hxQ_le3 : ‖xQ‖ ^ 4 ≤ 3 := by
    have hge : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by decide)
    have hpow : ‖xQ‖ ^ 4 ≤ (‖xQ‖ ^ 4) ^ (9 ^ k) :=
      le_self_pow₀ (one_le_pow₀ hxQ_gt1.le) (by omega)
    rw [← pow_mul] at hpow
    linarith
  have hy : y ≠ 0 := by
    intro hy0
    subst hy0
    have heq : (0 : A3) ^ 2 = x ^ 3 - x := (WA_nonsingular_iff x 0).mp h
    have h2 : WeierstrassCurve.Affine.Point.some x 0 h +
        WeierstrassCurve.Affine.Point.some x 0 h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [WA_negY]; simp)
    have h3eq : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x 0 h =
        WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [three_nsmul_eq, h2, zero_add]
    rw [h3eq, WeierstrassCurve.Affine.Point.some.injEq] at h3
    obtain ⟨rfl, _⟩ := h3
    have hx3 : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hx3 with hx01 | hxm1
    · rcases mul_eq_zero.mp hx01 with rfl | hx1
      · norm_num at hxQ_gt1
      · have : x = 1 := by linear_combination hx1
        subst this; norm_num at hxQ_gt1
    · have : x = -1 := by linear_combination hxm1
      subst this; norm_num at hxQ_gt1
  have hpsi : psi3 x ≠ 0 := by
    intro h0
    have hzero := (three_smul_eq_zero_iff h).mpr h0
    rw [h3] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hQ hzero
  obtain ⟨y₃, h₃, heq3⟩ := three_smul_some_x h hy hpsi
  rw [h3, WeierstrassCurve.Affine.Point.some.injEq] at heq3
  have hxQ_eq : xQ = phi3 x / (psi3 x) ^ 2 := heq3.1
  have hx_gt1 : 1 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have h1 := norm_psi3_eq_one_of_norm_le_one hle
    have h2 := norm_phi3_le_one_of_norm_le_one hle
    have : ‖xQ‖ ≤ 1 := by
      rw [hxQ_eq, norm_div, norm_pow, h1, one_pow, div_one]
      exact h2
    linarith
  have hphi : ‖phi3 x‖ = ‖x‖ ^ 9 := norm_phi3_eq_pow_nine_of_one_lt_norm hx_gt1
  have hx4_lt3 : ‖x‖ ^ 4 < 3 := by
    by_contra hge
    push Not at hge
    have hpsi_le : ‖psi3 x‖ ≤ (3 : ℝ)⁻¹ * ‖x‖ ^ 4 := by
      unfold psi3
      have t1 : ‖3 * x ^ 4‖ = (3 : ℝ)⁻¹ * ‖x‖ ^ 4 := by
        rw [norm_mul, A3_norm_three, norm_pow]
      have t2 : ‖6 * x ^ 2‖ ≤ (3 : ℝ)⁻¹ * ‖x‖ ^ 4 := by
        rw [norm_mul, A3_norm_six, norm_pow]
        have h24 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx_gt1.le (by decide)
        linarith
      have t3 : ‖(-1 : A3)‖ ≤ (3 : ℝ)⁻¹ * ‖x‖ ^ 4 := by
        rw [norm_neg, norm_one]; linarith
      have s1 : ‖3 * x ^ 4 - 6 * x ^ 2‖ ≤ (3 : ℝ)⁻¹ * ‖x‖ ^ 4 := by
        rw [sub_eq_add_neg]
        exact (PadicAlgCl.isNonarchimedean 3 _ _).trans (by rw [norm_neg, t1]; exact max_le le_rfl t2)
      rw [show 3 * x ^ 4 - 6 * x ^ 2 - 1 = (3 * x ^ 4 - 6 * x ^ 2) + (-1) by ring]
      exact (PadicAlgCl.isNonarchimedean 3 _ _).trans (max_le s1 t3)
    have hpsi_pos : 0 < ‖psi3 x‖ := norm_pos_iff.mpr hpsi
    have hxQ_big : 9 * ‖x‖ ≤ ‖xQ‖ := by
      rw [hxQ_eq, norm_div, hphi, norm_pow]
      rw [le_div_iff₀ (pow_pos hpsi_pos 2)]
      have hsq : ‖psi3 x‖ ^ 2 ≤ ((3 : ℝ)⁻¹ * ‖x‖ ^ 4) ^ 2 :=
        pow_le_pow_left₀ hpsi_pos.le hpsi_le 2
      have h9x : 0 < 9 * ‖x‖ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsq h9x.le]
    have : ‖xQ‖ ≤ 3 := by
      have : ‖xQ‖ ≤ ‖xQ‖ ^ 4 := le_self_pow₀ hxQ_gt1.le (by decide)
      linarith
    nlinarith
  have hpsi1 : ‖psi3 x‖ = 1 := by
    unfold psi3
    have t1 : ‖3 * x ^ 4‖ < 1 := by
      rw [norm_mul, A3_norm_three, norm_pow]; linarith
    have t2 : ‖6 * x ^ 2‖ < 1 := by
      rw [norm_mul, A3_norm_six, norm_pow]
      have : ‖x‖ ^ 2 < ‖x‖ ^ 4 := pow_lt_pow_right₀ hx_gt1 (by decide)
      linarith
    have s1 : ‖3 * x ^ 4 - 6 * x ^ 2‖ < ‖(-1 : A3)‖ := by
      rw [sub_eq_add_neg, norm_neg, norm_one]
      exact (PadicAlgCl.isNonarchimedean 3 _ _).trans_lt (by rw [norm_neg]; exact max_lt t1 t2)
    rw [show 3 * x ^ 4 - 6 * x ^ 2 - 1 = (-1 : A3) + (3 * x ^ 4 - 6 * x ^ 2) by ring,
      A3_norm_add_eq_left s1, norm_neg, norm_one]
  have hxQ_pow9 : ‖xQ‖ = ‖x‖ ^ 9 := by
    rw [hxQ_eq, norm_div, hphi, norm_pow, hpsi1, one_pow, div_one]
  calc ‖x‖ ^ (4 * 9 ^ (k + 1))
      = (‖x‖ ^ 9) ^ (4 * 9 ^ k) := by rw [← pow_mul]; congr 1; ring
    _ = ‖xQ‖ ^ (4 * 9 ^ k) := by rw [hxQ_pow9]
    _ = 3 := hxQ

private lemma norm_y_div_x_of_norm_x {x y : A3} (h : WA.Nonsingular x y)
    {k : ℕ} (hx : ‖x‖ ^ (4 * 9 ^ k) = 3) :
    ‖y / x‖ ^ (8 * 9 ^ k) = 3 := by
  have hx_gt1 : 1 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have : ‖x‖ ^ (4 * 9 ^ k) ≤ 1 := pow_le_one₀ (norm_nonneg x) hle
    linarith
  have heq : y ^ 2 = x ^ 3 - x := (WA_nonsingular_iff x y).mp h
  have hlt : ‖x‖ < ‖x ^ 3‖ := by
    rw [norm_pow]; exact lt_self_pow₀ hx_gt1 (by decide)
  have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, heq, A3_norm_sub_eq_left hlt, norm_pow]
  have hx0 : ‖x‖ ≠ 0 := by linarith
  have hsq : ‖y / x‖ ^ 2 = ‖x‖ := by
    rw [norm_div, div_pow, hy2]
    field_simp [hx0]
  calc ‖y / x‖ ^ (8 * 9 ^ k)
      = (‖y / x‖ ^ 2) ^ (4 * 9 ^ k) := by rw [← pow_mul]; congr 1; ring
    _ = ‖x‖ ^ (4 * 9 ^ k) := by rw [hsq]
    _ = 3 := hx

/-! ### Section 4: Existence and structure of the 3^n-torsion tower -/

private def psi3Poly : Polynomial A3 :=
  Polynomial.C 3 * Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 2 - 1

private lemma eval_psi3Poly (x : A3) : psi3Poly.eval x = psi3 x := by
  simp [psi3Poly, psi3]

private lemma psi3Poly_coeff_four : psi3Poly.coeff 4 = 3 := by
  simp [psi3Poly, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma psi3Poly_ne_zero : psi3Poly ≠ 0 := by
  intro h
  have h4 := congrArg (fun p : Polynomial A3 => p.coeff 4) h
  rw [psi3Poly_coeff_four, Polynomial.coeff_zero] at h4
  norm_num at h4

private lemma psi3Poly_natDegree_le : psi3Poly.natDegree ≤ 4 := by
  unfold psi3Poly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private lemma exists_P0 :
    ∃ (x y : A3) (h : WA.Nonsingular x y),
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 ∧ ‖x‖ ^ (4 * 9 ^ 0) = 3 := by
  have hdeg : psi3Poly.degree ≠ 0 := by
    intro h0
    have hlt : psi3Poly.degree < (4 : ℕ) := by rw [h0]; decide
    have hc := Polynomial.coeff_eq_zero_of_degree_lt hlt
    rw [psi3Poly_coeff_four] at hc
    norm_num at hc
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root psi3Poly hdeg
  rw [Polynomial.IsRoot, eval_psi3Poly] at hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) (by decide : 0 < 2)
  have hns : WA.Nonsingular x y := (WA_nonsingular_iff x y).mpr hy
  refine ⟨x, y, hns, (three_smul_eq_zero_iff hns).mpr hx, ?_⟩
  simpa using norm_pow_four_of_psi3_eq_zero hx

private lemma nsmul_neg_pt (n : ℕ) (Q : WA.Point) : n • (-Q) = -(n • Q) := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]

private lemma exists_div3_step {k : ℕ} {xQ yQ : A3} (hQ : WA.Nonsingular xQ yQ)
    (hxQ : ‖xQ‖ ^ (4 * 9 ^ k) = 3) :
    ∃ (x y : A3) (h : WA.Nonsingular x y),
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some xQ yQ hQ ∧
      ‖x‖ ^ (4 * 9 ^ (k + 1)) = 3 := by
  have hxQ_gt1 : 1 < ‖xQ‖ := by
    by_contra hle
    push Not at hle
    have : ‖xQ‖ ^ (4 * 9 ^ k) ≤ 1 := pow_le_one₀ (norm_nonneg xQ) hle
    linarith
  let phi3Poly : Polynomial A3 :=
    Polynomial.X ^ 9 + Polynomial.C 12 * Polynomial.X ^ 7 +
    Polynomial.C 30 * Polynomial.X ^ 5 - Polynomial.C 36 * Polynomial.X ^ 3 +
    Polynomial.C 9 * Polynomial.X
  let qPoly : Polynomial A3 := phi3Poly - Polynomial.C xQ * psi3Poly ^ 2
  have hpsi2_deg : (Polynomial.C xQ * psi3Poly ^ 2).natDegree ≤ 8 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_pow_le).trans (by have := psi3Poly_natDegree_le; omega)
  have hq9 : qPoly.coeff 9 = 1 := by
    have hphi9 : phi3Poly.coeff 9 = 1 := by
      simp [phi3Poly, Polynomial.coeff_X_pow]
    have hr9 : (Polynomial.C xQ * psi3Poly ^ 2).coeff 9 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [qPoly, hphi9, hr9]
  have hdeg : qPoly.degree ≠ 0 := by
    intro h0
    have hlt : qPoly.degree < (9 : ℕ) := by rw [h0]; decide
    have hc := Polynomial.coeff_eq_zero_of_degree_lt hlt
    rw [hq9] at hc
    norm_num at hc
  obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root qPoly hdeg
  have hxeval : phi3 x - xQ * (psi3 x) ^ 2 = 0 := by
    rw [Polynomial.IsRoot] at hxroot
    simpa [qPoly, phi3Poly, phi3, eval_psi3Poly] using hxroot
  have hpsi : psi3 x ≠ 0 := by
    intro h0
    have hphi0 : phi3 x = 0 := by
      rw [h0] at hxeval; linear_combination hxeval
    have hn4 : ‖x‖ ^ 4 = 3 := norm_pow_four_of_psi3_eq_zero h0
    have hx_gt1 : 1 < ‖x‖ := by
      by_contra hle
      push Not at hle
      have : ‖x‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg x) hle
      linarith
    have hphin := norm_phi3_eq_pow_nine_of_one_lt_norm hx_gt1
    rw [hphi0, norm_zero] at hphin
    have : (0 : ℝ) < ‖x‖ ^ 9 := pow_pos (by linarith) 9
    linarith
  have hxdiv : phi3 x / (psi3 x) ^ 2 = xQ := by
    rw [div_eq_iff (pow_ne_zero 2 hpsi)]
    linear_combination hxeval
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) (by decide : 0 < 2)
  have hns : WA.Nonsingular x y := (WA_nonsingular_iff x y).mpr hy
  have hyne : y ≠ 0 := by
    intro hy0
    subst hy0
    have hx3 : x * (x - 1) * (x + 1) = 0 := by linear_combination -hy
    have hxle : ‖x‖ ≤ 1 := by
      rcases mul_eq_zero.mp hx3 with hx01 | hxm1
      · rcases mul_eq_zero.mp hx01 with rfl | hx1
        · simp
        · have : x = 1 := by linear_combination hx1
          subst this; simp
      · have : x = -1 := by linear_combination hxm1
        subst this; simp
    have h1 := norm_psi3_eq_one_of_norm_le_one hxle
    have h2 := norm_phi3_le_one_of_norm_le_one hxle
    have : ‖xQ‖ ≤ 1 := by
      rw [← hxdiv, norm_div, norm_pow, h1, one_pow, div_one]
      exact h2
    linarith
  obtain ⟨y₃, h₃, h3eq⟩ := three_smul_some_x hns hyne hpsi
  have hy3sq : y₃ ^ 2 = yQ ^ 2 := by
    have h1 := (WA_nonsingular_iff _ _).mp h₃
    have h2 := (WA_nonsingular_iff _ _).mp hQ
    rw [hxdiv] at h1
    rw [h1, h2]
  have hy3or : y₃ = yQ ∨ y₃ = -yQ := by
    have hfac : (y₃ - yQ) * (y₃ + yQ) = 0 := by linear_combination hy3sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  rcases hy3or with rfl | rfl
  · have h3eq' : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
        WeierstrassCurve.Affine.Point.some xQ y₃ hQ := by
      rw [h3eq]
      simp only [hxdiv]
    exact ⟨x, y, hns, h3eq', norm_three_smul_step hns hQ h3eq' hxQ⟩
  · have hns' : WA.Nonsingular x (-y) := by
      rw [WA_nonsingular_iff] at hns ⊢; linear_combination hns
    have hnegP : WeierstrassCurve.Affine.Point.some x (-y) hns' =
        -(WeierstrassCurve.Affine.Point.some x y hns) := by
      simp only [WeierstrassCurve.Affine.Point.neg_some, WA_negY]
    have h3neg : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x (-y) hns' =
        WeierstrassCurve.Affine.Point.some xQ yQ hQ := by
      rw [hnegP, nsmul_neg_pt, h3eq]
      simp only [WeierstrassCurve.Affine.Point.neg_some, WA_negY, neg_neg, hxdiv]
    exact ⟨x, -y, hns', h3neg, norm_three_smul_step hns' hQ h3neg hxQ⟩

private structure TowerData (n : ℕ) where
  x : A3
  y : A3
  ns : WA.Nonsingular x y
  normx : ‖x‖ ^ (4 * 9 ^ n) = 3

private def tower : (n : ℕ) → TowerData n
  | 0 =>
    let x := Classical.choose exists_P0
    let y := Classical.choose (Classical.choose_spec exists_P0)
    let h := Classical.choose (Classical.choose_spec (Classical.choose_spec exists_P0))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_P0))
    ⟨x, y, h, hspec.2⟩
  | n + 1 =>
    let prev := tower n
    let hex := exists_div3_step prev.ns prev.normx
    let x := Classical.choose hex
    let y := Classical.choose (Classical.choose_spec hex)
    let h := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    ⟨x, y, h, hspec.2⟩

private def P (n : ℕ) : WA.Point :=
  WeierstrassCurve.Affine.Point.some (tower n).x (tower n).y (tower n).ns

private lemma P_zero_three_smul : (3 : ℕ) • P 0 = 0 := by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_P0))).1

private lemma P_zero_ne_zero : P 0 ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma P_succ_three_smul (n : ℕ) : (3 : ℕ) • P (n + 1) = P n := by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_div3_step (tower n).ns (tower n).normx)))).1

private lemma P_pow_smul (n : ℕ) : (3 ^ n : ℕ) • P n = P 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, P_succ_three_smul, ih]

private lemma P_pow_succ_smul (n : ℕ) : (3 ^ (n + 1) : ℕ) • P n = 0 := by
  rw [pow_succ', mul_smul, P_pow_smul, P_zero_three_smul]

private lemma exact_order_norm :
    ∀ (n : ℕ) (Q : WA.Point),
      (3 ^ (n + 1) : ℕ) • Q = 0 → (3 ^ n : ℕ) • Q ≠ 0 →
      ∃ (x y : A3) (h : WA.Nonsingular x y),
        Q = WeierstrassCurve.Affine.Point.some x y h ∧ ‖x‖ ^ (4 * 9 ^ n) = 3 := by
  intro n
  induction n with
  | zero =>
    intro Q h3 hne
    rcases Q with _ | ⟨x, y, h⟩
    · exfalso; apply hne
      have hz : (WeierstrassCurve.Affine.Point.zero : WA.Point) = 0 := rfl
      rw [hz, nsmul_zero]
    · refine ⟨x, y, h, rfl, ?_⟩
      rw [zero_add, pow_one] at h3
      have hpsi := (three_smul_eq_zero_iff h).mp h3
      simpa using norm_pow_four_of_psi3_eq_zero hpsi
  | succ k ih =>
    intro Q h3 hne
    have h3Q0 : (3 ^ (k + 1) : ℕ) • ((3 : ℕ) • Q) = 0 := by
      rw [← mul_smul, ← pow_succ]; exact h3
    have h3Qne : (3 ^ k : ℕ) • ((3 : ℕ) • Q) ≠ 0 := by
      rw [← mul_smul, ← pow_succ]; exact hne
    obtain ⟨xQ, yQ, hQ, h3Qeq, hxQ⟩ := ih ((3 : ℕ) • Q) h3Q0 h3Qne
    rcases Q with _ | ⟨x, y, h⟩
    · exfalso; apply h3Qne
      have hz : (WeierstrassCurve.Affine.Point.zero : WA.Point) = 0 := rfl
      rw [hz, nsmul_zero, nsmul_zero]
    · exact ⟨x, y, h, rfl, norm_three_smul_step h hQ h3Qeq hxQ⟩

private lemma smul_mod_eq {m : ℕ} {Q : WA.Point} (hm : m • Q = 0) (k : ℕ) :
    (k % m) • Q = k • Q := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [add_smul, mul_comm, mul_smul, hm, nsmul_zero, zero_add]

private def basisMap (n : ℕ) : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) →+ WA.Point where
  toFun p := p.1.val • P n + p.2.val • mulI (P n)
  map_zero' := by simp
  map_add' p q := by
    have hP : (3 ^ (n + 1) : ℕ) • P n = 0 := P_pow_succ_smul n
    have hIP : (3 ^ (n + 1) : ℕ) • mulI (P n) = 0 := by rw [← map_nsmul, hP, map_zero]
    have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
    change (p.1 + q.1).val • P n + (p.2 + q.2).val • mulI (P n) =
      (p.1.val • P n + p.2.val • mulI (P n)) + (q.1.val • P n + q.2.val • mulI (P n))
    rw [ZMod.val_add, ZMod.val_add, smul_mod_eq hP, smul_mod_eq hIP, add_smul, add_smul]
    abel

private lemma basisMap_zero_inj_aux {a b : ZMod 3}
    (h : a.val • P 0 + b.val • mulI (P 0) = 0) : a = 0 ∧ b = 0 := by
  have h1 : a.val • (a.val • P 0 + b.val • mulI (P 0)) = 0 := by rw [h, nsmul_zero]
  have h2 : b.val • mulI (a.val • P 0 + b.val • mulI (P 0)) = 0 := by rw [h, map_zero, nsmul_zero]
  rw [nsmul_add, ← mul_smul, ← mul_smul] at h1
  rw [map_add, map_nsmul, map_nsmul, mulI_mulI, nsmul_add, nsmul_neg_pt, nsmul_neg_pt,
      ← mul_smul, ← mul_smul] at h2
  have hcomb : (a.val * a.val + b.val * b.val) • P 0 = 0 := by
    rw [add_smul]
    have hsub : (a.val * a.val) • P 0 + (a.val * b.val) • mulI (P 0) -
        ((b.val * a.val) • mulI (P 0) + -((b.val * b.val) • P 0)) = 0 := by
      rw [h1, h2, sub_self]
    rw [mul_comm b.val a.val] at hsub
    abel_nf at hsub ⊢
    exact hsub
  have hP0 := P_zero_three_smul
  have hP0ne := P_zero_ne_zero
  rw [← smul_mod_eq hP0] at hcomb
  have hm : (a.val * a.val + b.val * b.val) % 3 = 0 := by
    by_contra hne
    have h12 : (a.val * a.val + b.val * b.val) % 3 = 1 ∨
        (a.val * a.val + b.val * b.val) % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, one_nsmul] at hcomb; exact hP0ne hcomb
    · rw [h2] at hcomb
      have h3 : (2 : ℕ) • P 0 + P 0 = 0 := by rw [← succ_nsmul]; exact hP0
      rw [hcomb, zero_add] at h3
      exact hP0ne h3
  have ha_lt : a.val < 3 := a.val_lt
  have hb_lt : b.val < 3 := b.val_lt
  have hab0 : a.val = 0 ∧ b.val = 0 := by
    interval_cases ha : a.val <;> interval_cases hb : b.val <;> simp_all
  exact ⟨ZMod.val_injective 3 (by simpa using hab0.1),
         ZMod.val_injective 3 (by simpa using hab0.2)⟩

private lemma basisMap_injective (n : ℕ) : Function.Injective (basisMap n) := by
  rw [injective_iff_map_eq_zero]
  induction n with
  | zero =>
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := basisMap_zero_inj_aux h
    exact Prod.ext ha hb
  | succ k ih =>
    rintro ⟨a, b⟩ h
    have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
    have : NeZero (3 ^ (k + 2)) := ⟨by positivity⟩
    have h' : a.val • P (k + 1) + b.val • mulI (P (k + 1)) = 0 := h
    have h3 : (3 : ℕ) • (a.val • P (k + 1) + b.val • mulI (P (k + 1))) = 0 := by
      rw [h', nsmul_zero]
    rw [nsmul_add, smul_comm 3 a.val, P_succ_three_smul,
        smul_comm 3 b.val, ← map_nsmul, P_succ_three_smul] at h3
    have hP := P_pow_succ_smul k
    have hIP : (3 ^ (k + 1) : ℕ) • mulI (P k) = 0 := by rw [← map_nsmul, hP, map_zero]
    have hmod : basisMap k ((a.val : ZMod (3 ^ (k + 1))), (b.val : ZMod (3 ^ (k + 1)))) = 0 := by
      change ((a.val : ZMod (3 ^ (k + 1))).val • P k +
        (b.val : ZMod (3 ^ (k + 1))).val • mulI (P k)) = 0
      rw [ZMod.val_natCast, ZMod.val_natCast, smul_mod_eq hP, smul_mod_eq hIP]
      exact h3
    have hzero := ih _ hmod
    have ha0 : (a.val : ZMod (3 ^ (k + 1))) = 0 := congrArg Prod.fst hzero
    have hb0 : (b.val : ZMod (3 ^ (k + 1))) = 0 := congrArg Prod.snd hzero
    rw [ZMod.natCast_eq_zero_iff] at ha0 hb0
    obtain ⟨a', ha'⟩ := ha0
    obtain ⟨b', hb'⟩ := hb0
    have ha'_lt : a' < 3 := by
      have hlt : a.val < 3 ^ (k + 2) := a.val_lt
      rw [ha', pow_succ] at hlt
      exact (Nat.mul_lt_mul_left (by positivity)).mp hlt
    have hb'_lt : b' < 3 := by
      have hlt : b.val < 3 ^ (k + 2) := b.val_lt
      rw [hb', pow_succ] at hlt
      exact (Nat.mul_lt_mul_left (by positivity)).mp hlt
    have h0eq : (a' : ZMod 3).val • P 0 + (b' : ZMod 3).val • mulI (P 0) = 0 := by
      rw [ZMod.val_natCast_of_lt ha'_lt, ZMod.val_natCast_of_lt hb'_lt]
      have h1 : a.val • P (k + 1) = a' • P 0 := by
        rw [ha', mul_comm, mul_smul, P_pow_smul (k + 1)]
      have h2 : b.val • mulI (P (k + 1)) = b' • mulI (P 0) := by
        rw [hb', mul_comm, mul_smul, ← map_nsmul, P_pow_smul (k + 1)]
      rw [← h1, ← h2]
      exact h'
    obtain ⟨ha'0, hb'0⟩ := basisMap_zero_inj_aux h0eq
    have ha'z : a' = 0 := by
      have := congrArg ZMod.val ha'0
      rwa [ZMod.val_natCast_of_lt ha'_lt, ZMod.val_zero] at this
    have hb'z : b' = 0 := by
      have := congrArg ZMod.val hb'0
      rwa [ZMod.val_natCast_of_lt hb'_lt, ZMod.val_zero] at this
    apply Prod.ext
    · apply ZMod.val_injective
      change a.val = (0 : ZMod (3 ^ (k + 2))).val
      rw [ha', ha'z, mul_zero, ZMod.val_zero]
    · apply ZMod.val_injective
      change b.val = (0 : ZMod (3 ^ (k + 2))).val
      rw [hb', hb'z, mul_zero, ZMod.val_zero]

private lemma basisMap_zero_surj {Q : WA.Point} (hQ : (3 : ℕ) • Q = 0) :
    ∃ p : ZMod 3 × ZMod 3, basisMap 0 p = Q := by
  classical
  let yPts (x : A3) : Finset WA.Point :=
    ((Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x) : Polynomial A3).roots.toFinset).image
      (fun y => if h : WA.Nonsingular x y then WeierstrassCurve.Affine.Point.some x y h else 0)
  let S0 : Finset WA.Point := insert 0 (psi3Poly.roots.toFinset.biUnion yPts)
  have hmemS0 : ∀ R : WA.Point, (3 : ℕ) • R = 0 → R ∈ S0 := by
    intro R hR
    rcases R with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hpsi : psi3 x = 0 := (three_smul_eq_zero_iff h).mp hR
      refine ⟨x, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots psi3Poly_ne_zero, Polynomial.IsRoot,
            eval_psi3Poly]
        exact hpsi
      · rw [Finset.mem_image]
        refine ⟨y, ?_, dif_pos h⟩
        have hpoly_ne : (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x) : Polynomial A3) ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : Polynomial A3 => p.coeff 2) h0
          have hC2 : (Polynomial.C (x ^ 3 - x) : Polynomial A3).coeff 2 = 0 := by
            rw [Polynomial.coeff_C]
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hC2, Polynomial.coeff_zero] at hc
          norm_num at hc
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
        have heq := (WA_nonsingular_iff x y).mp h
        simp [heq]
  have hcardS0 : S0.card ≤ 9 := by
    have h1 : S0.card ≤ (psi3Poly.roots.toFinset.biUnion yPts).card + 1 :=
      Finset.card_insert_le 0 (psi3Poly.roots.toFinset.biUnion yPts)
    have h2 : (psi3Poly.roots.toFinset.biUnion yPts).card ≤
        ∑ x ∈ psi3Poly.roots.toFinset, (yPts x).card := Finset.card_biUnion_le
    have hycard : ∀ x : A3, (yPts x).card ≤ 2 := by
      intro x
      refine Finset.card_image_le.trans ?_
      refine (Multiset.toFinset_card_le _).trans ?_
      refine (Polynomial.card_roots' _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h3 : ∑ x ∈ psi3Poly.roots.toFinset, (yPts x).card ≤
        psi3Poly.roots.toFinset.card * 2 := by
      calc ∑ x ∈ psi3Poly.roots.toFinset, (yPts x).card
          ≤ ∑ _x ∈ psi3Poly.roots.toFinset, 2 := Finset.sum_le_sum (fun x _ => hycard x)
        _ = psi3Poly.roots.toFinset.card * 2 := by simp
    have hxcard : psi3Poly.roots.toFinset.card ≤ 4 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans psi3Poly_natDegree_le)
    omega
  let img : Finset WA.Point := Finset.univ.image (basisMap 0)
  have hsub : img ⊆ S0 := by
    intro R hR
    rw [Finset.mem_image] at hR
    obtain ⟨p, _, rfl⟩ := hR
    apply hmemS0
    change (3 : ℕ) • (p.1.val • P 0 + p.2.val • mulI (P 0)) = 0
    rw [nsmul_add, smul_comm 3 p.1.val, P_zero_three_smul, nsmul_zero,
        smul_comm 3 p.2.val, ← map_nsmul, P_zero_three_smul, map_zero, nsmul_zero, add_zero]
  have himg_card : img.card = 9 := by
    rw [Finset.card_image_of_injective _ (basisMap_injective 0), Finset.card_univ]
    decide
  have heq : img = S0 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hQmem : Q ∈ img := heq ▸ hmemS0 Q hQ
  rw [Finset.mem_image] at hQmem
  obtain ⟨p, _, hp⟩ := hQmem
  exact ⟨p, hp⟩

private lemma basisMap_surjective (n : ℕ) {Q : WA.Point} (hQ : (3 ^ (n + 1) : ℕ) • Q = 0) :
    ∃ p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)), basisMap n p = Q := by
  induction n generalizing Q with
  | zero =>
    exact basisMap_zero_surj (by simpa using hQ)
  | succ k ih =>
    have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
    have : NeZero (3 ^ (k + 2)) := ⟨by positivity⟩
    have h3Q : (3 ^ (k + 1) : ℕ) • ((3 : ℕ) • Q) = 0 := by
      rw [← mul_smul, ← pow_succ]; exact hQ
    obtain ⟨⟨a, b⟩, hab⟩ := ih h3Q
    let Q₁ : WA.Point := a.val • P (k + 1) + b.val • mulI (P (k + 1))
    have h3Q₁ : (3 : ℕ) • Q₁ = (3 : ℕ) • Q := by
      rw [← hab]
      change (3 : ℕ) • (a.val • P (k + 1) + b.val • mulI (P (k + 1))) =
        a.val • P k + b.val • mulI (P k)
      rw [nsmul_add, smul_comm 3 a.val, P_succ_three_smul,
          smul_comm 3 b.val, ← map_nsmul, P_succ_three_smul]
    have hR : (3 : ℕ) • (Q - Q₁) = 0 := by
      rw [nsmul_sub, h3Q₁, sub_self]
    obtain ⟨⟨c, d⟩, hcd⟩ := basisMap_zero_surj hR
    refine ⟨((a.val + c.val * 3 ^ (k + 1) : ℕ), (b.val + d.val * 3 ^ (k + 1) : ℕ)), ?_⟩
    have hP := P_pow_succ_smul (k + 1)
    have hIP : (3 ^ (k + 2) : ℕ) • mulI (P (k + 1)) = 0 := by rw [← map_nsmul, hP, map_zero]
    change ((a.val + c.val * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))).val • P (k + 1) +
        ((b.val + d.val * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))).val • mulI (P (k + 1)) = Q
    rw [ZMod.val_natCast, ZMod.val_natCast, smul_mod_eq hP, smul_mod_eq hIP, add_smul, add_smul,
        mul_smul, P_pow_smul (k + 1), mul_smul]
    have hmulI : (3 ^ (k + 1) : ℕ) • mulI (P (k + 1)) = mulI (P 0) := by
      rw [← map_nsmul, P_pow_smul (k + 1)]
    rw [hmulI]
    have hQeq : Q = Q₁ + (Q - Q₁) := (add_sub_cancel Q₁ Q).symm
    rw [hQeq, ← hcd]
    change (a.val • P (k + 1) + c.val • P 0) +
        (b.val • mulI (P (k + 1)) + d.val • mulI (P 0)) =
      (a.val • P (k + 1) + b.val • mulI (P (k + 1))) + (c.val • P 0 + d.val • mulI (P 0))
    abel

/-! ### Section 5: Continuous Galois representation phi : G3 -> GL_2(Q3) -/

private lemma exists_abMod (g : G3) (n : ℕ) :
    ∃ p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)), basisMap n p = galAct g (P n) := by
  apply basisMap_surjective
  rw [← map_nsmul, P_pow_succ_smul, map_zero]

private def abMod (g : G3) (n : ℕ) : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) :=
  Classical.choose (exists_abMod g n)

private lemma abMod_spec (g : G3) (n : ℕ) :
    (abMod g n).1.val • P n + (abMod g n).2.val • mulI (P n) = galAct g (P n) :=
  Classical.choose_spec (exists_abMod g n)

private lemma zmod_val_cast_of_dvd {a b : ℕ} [NeZero a] [NeZero b] (h : a ∣ b) (x : ZMod b) :
    (ZMod.cast x : ZMod a).val = x.val % a := by
  have hx : (ZMod.cast x : ZMod a) = (x.val : ZMod a) := by
    calc (ZMod.cast x : ZMod a)
        = ZMod.castHom h (ZMod a) x := rfl
      _ = ZMod.castHom h (ZMod a) (x.val : ZMod b) := by rw [ZMod.natCast_zmod_val]
      _ = (x.val : ZMod a) := map_natCast _ _
  rw [hx, ZMod.val_natCast]

private lemma abMod_compat (g : G3) (n : ℕ) :
    (ZMod.cast (abMod g (n + 1)).1 : ZMod (3 ^ (n + 1))) = (abMod g n).1 ∧
    (ZMod.cast (abMod g (n + 1)).2 : ZMod (3 ^ (n + 1))) = (abMod g n).2 := by
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ (n + 2)) := ⟨by positivity⟩
  have h1 := abMod_spec g (n + 1)
  have h3 := congrArg (fun R : WA.Point => (3 : ℕ) • R) h1
  rw [nsmul_add, smul_comm 3 _, P_succ_three_smul,
      smul_comm 3 _, ← map_nsmul mulI, P_succ_three_smul,
      ← map_nsmul (galAct g), P_succ_three_smul] at h3
  have hP := P_pow_succ_smul n
  have hIP : (3 ^ (n + 1) : ℕ) • mulI (P n) = 0 := by rw [← map_nsmul, hP, map_zero]
  have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := pow_dvd_pow 3 (by omega)
  have heq : basisMap n (ZMod.cast (abMod g (n + 1)).1, ZMod.cast (abMod g (n + 1)).2) =
      basisMap n (abMod g n) := by
    change (ZMod.cast (abMod g (n + 1)).1 : ZMod (3 ^ (n + 1))).val • P n +
        (ZMod.cast (abMod g (n + 1)).2 : ZMod (3 ^ (n + 1))).val • mulI (P n) =
      (abMod g n).1.val • P n + (abMod g n).2.val • mulI (P n)
    rw [zmod_val_cast_of_dvd hdvd, zmod_val_cast_of_dvd hdvd,
        smul_mod_eq hP, smul_mod_eq hIP, h3, abMod_spec]
  have hinj := basisMap_injective n heq
  exact ⟨congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩

private def eps (g : G3) : ℤ := if g i3 = i3 then 1 else -1

private lemma eps_one : eps 1 = 1 := by simp [eps]

private lemma eps_mul (g₁ g₂ : G3) : eps (g₁ * g₂) = eps g₁ * eps g₂ := by
  unfold eps
  rcases gal_i3_eq g₁ with h1 | h1 <;> rcases gal_i3_eq g₂ with h2 | h2
  · have h12 : (g₁ * g₂) i3 = i3 := by change g₁ (g₂ i3) = i3; rw [h2, h1]
    simp [h1, h2, h12]
  · have h12 : (g₁ * g₂) i3 = -i3 := by change g₁ (g₂ i3) = -i3; rw [h2, map_neg, h1]
    have hne : -i3 ≠ i3 := by
      intro h; apply i3_ne_zero
      have : (2 : A3) * i3 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [h1, h2, h12, hne]
  · have h12 : (g₁ * g₂) i3 = -i3 := by change g₁ (g₂ i3) = -i3; rw [h2, h1]
    have hne : -i3 ≠ i3 := by
      intro h; apply i3_ne_zero
      have : (2 : A3) * i3 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [h1, h2, h12, hne]
  · have h12 : (g₁ * g₂) i3 = i3 := by change g₁ (g₂ i3) = i3; rw [h2, map_neg, h1, neg_neg]
    have hne : -i3 ≠ i3 := by
      intro h; apply i3_ne_zero
      have : (2 : A3) * i3 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [h1, h2, h12, hne]

private lemma eps_sq (g : G3) : eps g * eps g = 1 := by
  unfold eps; split_ifs <;> norm_num

private lemma galAct_mulI_eq_eps (g : G3) (Q : WA.Point) :
    galAct g (mulI Q) = (eps g) • mulI (galAct g Q) := by
  unfold eps
  rcases gal_i3_eq g with h | h
  · simp [h, galAct_mulI_of_eq g h]
  · have hne : -i3 ≠ i3 := by
      intro hc; apply i3_ne_zero
      have : (2 : A3) * i3 = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [h, hne, galAct_mulI_of_neg g h]

private lemma zsmul_basisMap {n : ℕ} (k : ℤ) (p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :
    k • basisMap n p = basisMap n ((k : ZMod (3 ^ (n + 1))) * p.1, (k : ZMod (3 ^ (n + 1))) * p.2) := by
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  induction k using Int.induction_on with
  | zero => simp [basisMap]
  | succ m ih =>
    rw [add_zsmul, one_zsmul, ih, ← map_add]
    congr 1
    ext <;> simp [add_mul]
  | pred m ih =>
    rw [sub_zsmul, one_zsmul, ih, sub_eq_add_neg, ← map_neg, ← map_add]
    congr 1
    ext <;> simp <;> ring

private lemma mulI_basisMap (n : ℕ) (p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :
    mulI (basisMap n p) = basisMap n (-p.2, p.1) := by
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  change mulI (p.1.val • P n + p.2.val • mulI (P n)) =
    (-p.2).val • P n + p.1.val • mulI (P n)
  rw [map_add, map_nsmul, map_nsmul, mulI_mulI, nsmul_neg_pt]
  have hneg : -(p.2.val • P n) = (-p.2).val • P n := by
    have hsum : (-p.2).val • P n + p.2.val • P n = 0 := by
      have hP := P_pow_succ_smul n
      rw [← add_smul, ← smul_mod_eq hP, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, zero_nsmul]
    exact (eq_neg_of_add_eq_zero_right (by rwa [add_comm] at hsum)).symm
  rw [hneg, add_comm]

private lemma abMod_one (n : ℕ) : abMod 1 n = (1, 0) := by
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  apply basisMap_injective n
  change (abMod 1 n).1.val • P n + (abMod 1 n).2.val • mulI (P n) =
    (1 : ZMod (3 ^ (n + 1))).val • P n + (0 : ZMod (3 ^ (n + 1))).val • mulI (P n)
  rw [abMod_spec, galAct_one, ZMod.val_zero, zero_nsmul, add_zero]
  have h1 : (1 : ZMod (3 ^ (n + 1))).val = 1 :=
    ZMod.val_one'' (by have : 3 ≤ 3 ^ (n + 1) := Nat.le_self_pow (by omega) 3; omega)
  rw [h1, one_nsmul]

private lemma abMod_mul (g₁ g₂ : G3) (n : ℕ) :
    (abMod (g₁ * g₂) n).1 =
      (abMod g₁ n).1 * (abMod g₂ n).1 - (eps g₁ : ZMod (3 ^ (n + 1))) * (abMod g₁ n).2 * (abMod g₂ n).2 ∧
    (abMod (g₁ * g₂) n).2 =
      (abMod g₁ n).2 * (abMod g₂ n).1 + (eps g₁ : ZMod (3 ^ (n + 1))) * (abMod g₁ n).1 * (abMod g₂ n).2 := by
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have h := abMod_spec (g₁ * g₂) n
  rw [galAct_mul, ← abMod_spec g₂ n, map_add, map_nsmul, map_nsmul,
      galAct_mulI_eq_eps, ← abMod_spec g₁ n] at h
  change basisMap n (abMod (g₁ * g₂) n) =
    (abMod g₂ n).1.val • basisMap n (abMod g₁ n) +
    (abMod g₂ n).2.val • ((eps g₁) • mulI (basisMap n (abMod g₁ n))) at h
  rw [mulI_basisMap, zsmul_basisMap] at h
  have hns1 : (abMod g₂ n).1.val • basisMap n (abMod g₁ n) =
      basisMap n ((abMod g₂ n).1 * (abMod g₁ n).1, (abMod g₂ n).1 * (abMod g₁ n).2) := by
    have := zsmul_basisMap (n := n) ((abMod g₂ n).1.val : ℤ) (abMod g₁ n)
    simpa only [natCast_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val] using this
  have hns2 : (abMod g₂ n).2.val •
        basisMap n ((eps g₁ : ZMod (3 ^ (n + 1))) * -(abMod g₁ n).2,
                    (eps g₁ : ZMod (3 ^ (n + 1))) * (abMod g₁ n).1) =
      basisMap n ((abMod g₂ n).2 * ((eps g₁ : ZMod (3 ^ (n + 1))) * -(abMod g₁ n).2),
                  (abMod g₂ n).2 * ((eps g₁ : ZMod (3 ^ (n + 1))) * (abMod g₁ n).1)) := by
    have := zsmul_basisMap (n := n) ((abMod g₂ n).2.val : ℤ)
      ((eps g₁ : ZMod (3 ^ (n + 1))) * -(abMod g₁ n).2,
       (eps g₁ : ZMod (3 ^ (n + 1))) * (abMod g₁ n).1)
    simpa only [natCast_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val] using this
  rw [hns1, hns2, ← map_add] at h
  have hinj := basisMap_injective n h
  constructor
  · have h1 := congrArg Prod.fst hinj
    dsimp only [Prod.fst_add] at h1
    rw [h1]; ring
  · have h2 := congrArg Prod.snd hinj
    dsimp only [Prod.snd_add] at h2
    rw [h2]; ring

/-! ### Passing from compatible ZMod (3^(n+1)) sequences to Q3 -/

private lemma cast_compat_le {f : ∀ n : ℕ, ZMod (3 ^ (n + 1))}
    (hf : ∀ n, (ZMod.cast (f (n + 1)) : ZMod (3 ^ (n + 1))) = f n)
    {n m : ℕ} (hnm : n ≤ m) :
    (ZMod.cast (f m) : ZMod (3 ^ (n + 1))) = f n := by
  induction hnm with
  | refl => simp
  | @step k hnk ih =>
    have hd1 : 3 ^ (n + 1) ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (Nat.add_le_add_right hnk 1)
    have hd2 : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := pow_dvd_pow 3 (by omega)
    have hcomp : (ZMod.cast (f (k + 1)) : ZMod (3 ^ (n + 1))) =
        ZMod.cast (ZMod.cast (f (k + 1)) : ZMod (3 ^ (k + 1))) := by
      have := ZMod.castHom_comp hd1 hd2
      exact (RingHom.congr_fun this (f (k + 1))).symm
    rw [hcomp, hf k, ih]

private lemma norm_int_sub_le_of_dvd {n : ℕ} {a b : ℤ} (h : (3 : ℤ) ^ (n + 1) ∣ a - b) :
    ‖(a : Q3) - (b : Q3)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
  obtain ⟨k, hk⟩ := h
  have heq : (a : Q3) - (b : Q3) = (3 : Q3) ^ (n + 1) * (k : Q3) := by
    exact_mod_cast hk
  rw [heq, norm_mul, norm_pow, padic3_norm_three]
  have hk1 := padic3_norm_int_le_one k
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (n + 1)]

private lemma exists_padicLim (f : ∀ n : ℕ, ZMod (3 ^ (n + 1)))
    (hf : ∀ n, (ZMod.cast (f (n + 1)) : ZMod (3 ^ (n + 1))) = f n) :
    ∃ x : Q3, Tendsto (fun n => ((f n).val : Q3)) atTop (nhds x) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (3 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hle : ∀ {a b : ℕ}, N ≤ a → a ≤ b → ‖((f b).val : Q3) - ((f a).val : Q3)‖ < ε := by
    intro a b hNa hab
    have : NeZero (3 ^ (a + 1)) := ⟨by positivity⟩
    have : NeZero (3 ^ (b + 1)) := ⟨by positivity⟩
    have hcast := cast_compat_le hf hab
    have hdvd : 3 ^ (a + 1) ∣ 3 ^ (b + 1) := pow_dvd_pow 3 (by omega)
    have hrem : (f b).val % 3 ^ (a + 1) = (f a).val := by
      rw [← zmod_val_cast_of_dvd hdvd, hcast]
    have hdiv : (3 : ℤ) ^ (a + 1) ∣ ((f b).val : ℤ) - ((f a).val : ℤ) := by
      refine ⟨((f b).val / 3 ^ (a + 1) : ℤ), ?_⟩
      have hdivmod := Nat.div_add_mod (f b).val (3 ^ (a + 1))
      rw [hrem] at hdivmod
      zify at hdivmod
      linarith
    have h1 := norm_int_sub_le_of_dvd hdiv
    rw [Int.cast_natCast, Int.cast_natCast] at h1
    have h2 : (3 : ℝ)⁻¹ ^ (a + 1) ≤ (3 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]
    exact hle hm hmn
  · exact hle hn hnm

private def padicLim (f : ∀ n : ℕ, ZMod (3 ^ (n + 1)))
    (hf : ∀ n, (ZMod.cast (f (n + 1)) : ZMod (3 ^ (n + 1))) = f n) : Q3 :=
  Classical.choose (exists_padicLim f hf)

private lemma tendsto_padicLim (f : ∀ n : ℕ, ZMod (3 ^ (n + 1)))
    (hf : ∀ n, (ZMod.cast (f (n + 1)) : ZMod (3 ^ (n + 1))) = f n) :
    Tendsto (fun n => ((f n).val : Q3)) atTop (nhds (padicLim f hf)) :=
  Classical.choose_spec (exists_padicLim f hf)

private lemma norm_padicLim_sub_le (f : ∀ n : ℕ, ZMod (3 ^ (n + 1)))
    (hf : ∀ n, (ZMod.cast (f (n + 1)) : ZMod (3 ^ (n + 1))) = f n) (n : ℕ) :
    ‖padicLim f hf - ((f n).val : Q3)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
  have ht : Tendsto (fun m => ‖((f m).val : Q3) - ((f n).val : Q3)‖) atTop
      (nhds ‖padicLim f hf - ((f n).val : Q3)‖) :=
    ((tendsto_padicLim f hf).sub tendsto_const_nhds).norm
  refine le_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  refine ⟨n, fun m hm => ?_⟩
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ (m + 1)) := ⟨by positivity⟩
  have hcast := cast_compat_le hf hm
  have hdvd : 3 ^ (n + 1) ∣ 3 ^ (m + 1) := pow_dvd_pow 3 (by omega)
  have hrem : (f m).val % 3 ^ (n + 1) = (f n).val := by
    rw [← zmod_val_cast_of_dvd hdvd, hcast]
  have hdiv : (3 : ℤ) ^ (n + 1) ∣ ((f m).val : ℤ) - ((f n).val : ℤ) := by
    refine ⟨((f m).val / 3 ^ (n + 1) : ℤ), ?_⟩
    have hdivmod := Nat.div_add_mod (f m).val (3 ^ (n + 1))
    rw [hrem] at hdivmod
    zify at hdivmod
    linarith
  have h1 := norm_int_sub_le_of_dvd hdiv
  simpa using h1

private def aVal (g : G3) : Q3 :=
  padicLim (fun n => (abMod g n).1) (fun n => (abMod_compat g n).1)

private def bVal (g : G3) : Q3 :=
  padicLim (fun n => (abMod g n).2) (fun n => (abMod_compat g n).2)

private lemma norm_aVal_sub (g : G3) (n : ℕ) :
    ‖aVal g - ((abMod g n).1.val : Q3)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) :=
  norm_padicLim_sub_le _ _ n

private lemma norm_bVal_sub (g : G3) (n : ℕ) :
    ‖bVal g - ((abMod g n).2.val : Q3)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) :=
  norm_padicLim_sub_le _ _ n

private lemma norm_aVal_le_one (g : G3) : ‖aVal g‖ ≤ 1 := by
  have h := norm_aVal_sub g 0
  have h0 : ‖((abMod g 0).1.val : Q3)‖ ≤ 1 := by
    simpa using padic3_norm_int_le_one ((abMod g 0).1.val : ℤ)
  have heq : aVal g - ((abMod g 0).1.val : Q3) + ((abMod g 0).1.val : Q3) = aVal g := by ring
  have hult : ‖aVal g‖ ≤ max ‖aVal g - ((abMod g 0).1.val : Q3)‖ ‖((abMod g 0).1.val : Q3)‖ := by
    simpa [heq] using Q3_isNonarchimedean
      (aVal g - ((abMod g 0).1.val : Q3)) ((abMod g 0).1.val : Q3)
  exact hult.trans (max_le (h.trans (by norm_num)) h0)

private lemma norm_bVal_le_one (g : G3) : ‖bVal g‖ ≤ 1 := by
  have h := norm_bVal_sub g 0
  have h0 : ‖((abMod g 0).2.val : Q3)‖ ≤ 1 := by
    simpa using padic3_norm_int_le_one ((abMod g 0).2.val : ℤ)
  have heq : bVal g - ((abMod g 0).2.val : Q3) + ((abMod g 0).2.val : Q3) = bVal g := by ring
  have hult : ‖bVal g‖ ≤ max ‖bVal g - ((abMod g 0).2.val : Q3)‖ ‖((abMod g 0).2.val : Q3)‖ := by
    simpa [heq] using Q3_isNonarchimedean
      (bVal g - ((abMod g 0).2.val : Q3)) ((abMod g 0).2.val : Q3)
  exact hult.trans (max_le (h.trans (by norm_num)) h0)

private lemma aVal_one : aVal 1 = 1 := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (3 : ℝ)⁻¹ < 1 by norm_num)
  have h := norm_aVal_sub 1 n
  rw [abMod_one] at h
  have h1 : (1 : ZMod (3 ^ (n + 1))).val = 1 :=
    ZMod.val_one'' (by have : 3 ≤ 3 ^ (n + 1) := Nat.le_self_pow (by omega) 3; omega)
  rw [h1, Nat.cast_one] at h
  rw [dist_eq_norm]
  have hpow : (3 : ℝ)⁻¹ ^ (n + 1) ≤ (3 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma bVal_one : bVal 1 = 0 := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (3 : ℝ)⁻¹ < 1 by norm_num)
  have h := norm_bVal_sub 1 n
  rw [abMod_one] at h
  simp only [ZMod.val_zero, Nat.cast_zero] at h
  rw [dist_eq_norm]
  have hpow : (3 : ℝ)⁻¹ ^ (n + 1) ≤ (3 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma eq_of_norm_le_pow {x y : Q3}
    (h : ∀ n : ℕ, ‖x - y‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1)) : x = y := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (3 : ℝ)⁻¹ < 1 by norm_num)
  rw [dist_eq_norm]
  have hpow : (3 : ℝ)⁻¹ ^ (n + 1) ≤ (3 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith [h n]

private lemma aVal_mul (g₁ g₂ : G3) :
    aVal (g₁ * g₂) = aVal g₁ * aVal g₂ - (eps g₁ : Q3) * bVal g₁ * bVal g₂ := by
  apply eq_of_norm_le_pow
  intro n
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  set A1 : Q3 := ((abMod g₁ n).1.val : Q3)
  set B1 : Q3 := ((abMod g₁ n).2.val : Q3)
  set A2 : Q3 := ((abMod g₂ n).1.val : Q3)
  set B2 : Q3 := ((abMod g₂ n).2.val : Q3)
  set A12 : Q3 := ((abMod (g₁ * g₂) n).1.val : Q3)
  set E1 : Q3 := (eps g₁ : Q3)
  have hE1 : ‖E1‖ = 1 := by
    unfold E1 eps; split_ifs <;> simp
  have hA1 : ‖aVal g₁ - A1‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_aVal_sub g₁ n
  have hB1 : ‖bVal g₁ - B1‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_bVal_sub g₁ n
  have hA2 : ‖aVal g₂ - A2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_aVal_sub g₂ n
  have hB2 : ‖bVal g₂ - B2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_bVal_sub g₂ n
  have hA12 : ‖aVal (g₁ * g₂) - A12‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_aVal_sub (g₁ * g₂) n
  let diffZ : ℤ := ((abMod (g₁ * g₂) n).1.val : ℤ) -
      (((abMod g₁ n).1.val : ℤ) * ((abMod g₂ n).1.val : ℤ) -
        eps g₁ * ((abMod g₁ n).2.val : ℤ) * ((abMod g₂ n).2.val : ℤ))
  have hmod : (3 : ℤ) ^ (n + 1) ∣ diffZ := by
    have hz : (diffZ : ZMod (3 ^ (n + 1))) = 0 := by
      dsimp only [diffZ]
      push_cast
      simp only [ZMod.natCast_zmod_val, (abMod_mul g₁ g₂ n).1, sub_self]
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat] at hz
  have h12 : ‖A12 - (A1 * A2 - E1 * B1 * B2)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    simpa [diffZ, A12, A1, A2, B1, B2, E1] using norm_int_sub_le_of_dvd hmod
  have hA2n : ‖A2‖ ≤ 1 := by simpa [A2] using padic3_norm_int_le_one ((abMod g₂ n).1.val : ℤ)
  have hB2n : ‖B2‖ ≤ 1 := by simpa [B2] using padic3_norm_int_le_one ((abMod g₂ n).2.val : ℤ)
  have hprod1 : ‖aVal g₁ * aVal g₂ - A1 * A2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    have heq : aVal g₁ * aVal g₂ - A1 * A2 =
        aVal g₁ * (aVal g₂ - A2) + (aVal g₁ - A1) * A2 := by ring
    rw [heq]
    refine (Q3_isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_aVal_le_one g₁) (norm_nonneg _)).trans
        (by rwa [one_mul])
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hA2n (norm_nonneg _)).trans (by rwa [mul_one])
  have hprod2 : ‖E1 * bVal g₁ * bVal g₂ - E1 * B1 * B2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    have heq : E1 * bVal g₁ * bVal g₂ - E1 * B1 * B2 =
        E1 * (bVal g₁ * (bVal g₂ - B2) + (bVal g₁ - B1) * B2) := by ring
    rw [heq, norm_mul, hE1, one_mul]
    refine (Q3_isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_bVal_le_one g₁) (norm_nonneg _)).trans
        (by rwa [one_mul])
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hB2n (norm_nonneg _)).trans (by rwa [mul_one])
  have hdiff : aVal (g₁ * g₂) - (aVal g₁ * aVal g₂ - E1 * bVal g₁ * bVal g₂) =
      (aVal (g₁ * g₂) - A12) + ((A12 - (A1 * A2 - E1 * B1 * B2)) +
        (-(aVal g₁ * aVal g₂ - A1 * A2) + (E1 * bVal g₁ * bVal g₂ - E1 * B1 * B2))) := by ring
  rw [hdiff]
  refine (Q3_isNonarchimedean _ _).trans (max_le hA12 ?_)
  refine (Q3_isNonarchimedean _ _).trans (max_le h12 ?_)
  refine (Q3_isNonarchimedean _ _).trans (max_le ?_ hprod2)
  rwa [norm_neg]

private lemma bVal_mul (g₁ g₂ : G3) :
    bVal (g₁ * g₂) = bVal g₁ * aVal g₂ + (eps g₁ : Q3) * aVal g₁ * bVal g₂ := by
  apply eq_of_norm_le_pow
  intro n
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  set A1 : Q3 := ((abMod g₁ n).1.val : Q3)
  set B1 : Q3 := ((abMod g₁ n).2.val : Q3)
  set A2 : Q3 := ((abMod g₂ n).1.val : Q3)
  set B2 : Q3 := ((abMod g₂ n).2.val : Q3)
  set B12 : Q3 := ((abMod (g₁ * g₂) n).2.val : Q3)
  set E1 : Q3 := (eps g₁ : Q3)
  have hE1 : ‖E1‖ = 1 := by
    unfold E1 eps; split_ifs <;> simp
  have hA1 : ‖aVal g₁ - A1‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_aVal_sub g₁ n
  have hB1 : ‖bVal g₁ - B1‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_bVal_sub g₁ n
  have hA2 : ‖aVal g₂ - A2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_aVal_sub g₂ n
  have hB2 : ‖bVal g₂ - B2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_bVal_sub g₂ n
  have hB12 : ‖bVal (g₁ * g₂) - B12‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := norm_bVal_sub (g₁ * g₂) n
  let diffZ : ℤ := ((abMod (g₁ * g₂) n).2.val : ℤ) -
      (((abMod g₁ n).2.val : ℤ) * ((abMod g₂ n).1.val : ℤ) +
        eps g₁ * ((abMod g₁ n).1.val : ℤ) * ((abMod g₂ n).2.val : ℤ))
  have hmod : (3 : ℤ) ^ (n + 1) ∣ diffZ := by
    have hz : (diffZ : ZMod (3 ^ (n + 1))) = 0 := by
      dsimp only [diffZ]
      push_cast
      simp only [ZMod.natCast_zmod_val, (abMod_mul g₁ g₂ n).2, sub_self]
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat] at hz
  have h12 : ‖B12 - (B1 * A2 + E1 * A1 * B2)‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    simpa [diffZ, B12, A1, A2, B1, B2, E1] using norm_int_sub_le_of_dvd hmod
  have hA2n : ‖A2‖ ≤ 1 := by simpa [A2] using padic3_norm_int_le_one ((abMod g₂ n).1.val : ℤ)
  have hB2n : ‖B2‖ ≤ 1 := by simpa [B2] using padic3_norm_int_le_one ((abMod g₂ n).2.val : ℤ)
  have hprod1 : ‖bVal g₁ * aVal g₂ - B1 * A2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    have heq : bVal g₁ * aVal g₂ - B1 * A2 =
        bVal g₁ * (aVal g₂ - A2) + (bVal g₁ - B1) * A2 := by ring
    rw [heq]
    refine (Q3_isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_bVal_le_one g₁) (norm_nonneg _)).trans
        (by rwa [one_mul])
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hA2n (norm_nonneg _)).trans (by rwa [mul_one])
  have hprod2 : ‖E1 * aVal g₁ * bVal g₂ - E1 * A1 * B2‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
    have heq : E1 * aVal g₁ * bVal g₂ - E1 * A1 * B2 =
        E1 * (aVal g₁ * (bVal g₂ - B2) + (aVal g₁ - A1) * B2) := by ring
    rw [heq, norm_mul, hE1, one_mul]
    refine (Q3_isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_aVal_le_one g₁) (norm_nonneg _)).trans
        (by rwa [one_mul])
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hB2n (norm_nonneg _)).trans (by rwa [mul_one])
  have hdiff : bVal (g₁ * g₂) - (bVal g₁ * aVal g₂ + E1 * aVal g₁ * bVal g₂) =
      (bVal (g₁ * g₂) - B12) + ((B12 - (B1 * A2 + E1 * A1 * B2)) +
        (-(bVal g₁ * aVal g₂ - B1 * A2) + -(E1 * aVal g₁ * bVal g₂ - E1 * A1 * B2))) := by ring
  rw [hdiff]
  refine (Q3_isNonarchimedean _ _).trans (max_le hB12 ?_)
  refine (Q3_isNonarchimedean _ _).trans (max_le h12 ?_)
  refine (Q3_isNonarchimedean _ _).trans (max_le ?_ ?_)
  · rwa [norm_neg]
  · rwa [norm_neg]

private def matQ3 (g : G3) : Matrix (Fin 2) (Fin 2) Q3 :=
  ![![aVal g, -(eps g : Q3) * bVal g], ![bVal g, (eps g : Q3) * aVal g]]

private lemma matQ3_one : matQ3 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ3, aVal_one, bVal_one, eps_one]

private lemma matQ3_mul (g₁ g₂ : G3) : matQ3 (g₁ * g₂) = matQ3 g₁ * matQ3 g₂ := by
  ext i j
  have heps : (eps (g₁ * g₂) : Q3) = (eps g₁ : Q3) * (eps g₂ : Q3) := by
    exact_mod_cast eps_mul g₁ g₂
  have hsq : (eps g₁ : Q3) * (eps g₁ : Q3) = 1 := by
    exact_mod_cast eps_sq g₁
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [matQ3, aVal_mul, bVal_mul, heps]; ring
  · simp [matQ3, aVal_mul, bVal_mul, heps]
    linear_combination -aVal g₁ * bVal g₂ * (eps g₂ : Q3) * hsq
  · simp [matQ3, aVal_mul, bVal_mul, heps]
  · simp [matQ3, aVal_mul, bVal_mul, heps]
    linear_combination -bVal g₁ * bVal g₂ * (eps g₂ : Q3) * hsq

private def phi : G3 →* Matrix.GeneralLinearGroup (Fin 2) Q3 where
  toFun g := ⟨matQ3 g, matQ3 g⁻¹,
    by rw [← matQ3_mul, mul_inv_cancel, matQ3_one],
    by rw [← matQ3_mul, inv_mul_cancel, matQ3_one]⟩
  map_one' := by ext i j; exact congrFun (congrFun matQ3_one i) j
  map_mul' g₁ g₂ := by ext i j; exact congrFun (congrFun (matQ3_mul g₁ g₂) i) j

private lemma continuous_eps : Continuous (fun g : G3 => (eps g : Q3)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hopen : IsOpen ((fun g : G3 => g₀ * g) '' (H3 : Set G3)) :=
    (Homeomorph.mulLeft g₀).isOpenMap _ H3_isOpen
  have hmem : g₀ ∈ (fun g : G3 => g₀ * g) '' (H3 : Set G3) :=
    ⟨1, H3.one_mem, mul_one g₀⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(fun g : G3 => g₀ * g) '' (H3 : Set G3), hopen.mem_nhds hmem, ?_⟩
  rintro g ⟨h, hh, rfl⟩
  have he : eps (g₀ * h) = eps g₀ := by
    rw [eps_mul]
    have hh1 : eps h = 1 := by simp [eps, (mem_H3_iff h).mp hh]
    rw [hh1, mul_one]
  rw [he, dist_self]
  exact hδ

private lemma continuous_aVal : Continuous aVal := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (3 : ℝ)⁻¹ < 1 by norm_num)
  let L : IntermediateField Q3 A3 :=
    IntermediateField.adjoin Q3 ({(tower n).x, (tower n).y} : Set A3)
  have hfin : FiniteDimensional Q3 L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z _
    exact Algebra.IsIntegral.isIntegral z
  have hopen : IsOpen ((fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3)) :=
    (Homeomorph.mulLeft g₀).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen L)
  have hmem : g₀ ∈ (fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3) :=
    ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3), hopen.mem_nhds hmem, ?_⟩
  rintro g ⟨h, hh, rfl⟩
  have hfix_x : h (tower n).x = (tower n).x :=
    (IntermediateField.mem_fixingSubgroup_iff L h).mp hh _
      (IntermediateField.subset_adjoin Q3 _ (by simp))
  have hfix_y : h (tower n).y = (tower n).y :=
    (IntermediateField.mem_fixingSubgroup_iff L h).mp hh _
      (IntermediateField.subset_adjoin Q3 _ (by simp))
  have hact : galAct (g₀ * h) (P n) = galAct g₀ (P n) := by
    rw [galAct_mul]
    congr 1
    dsimp only [P, galAct]
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hfix_x, hfix_y⟩
  have hab : abMod (g₀ * h) n = abMod g₀ n := by
    apply basisMap_injective n
    change (abMod (g₀ * h) n).1.val • P n + (abMod (g₀ * h) n).2.val • mulI (P n) =
      (abMod g₀ n).1.val • P n + (abMod g₀ n).2.val • mulI (P n)
    rw [abMod_spec, abMod_spec, hact]
  rw [dist_eq_norm]
  have h1 := norm_aVal_sub (g₀ * h) n
  have h2 := norm_aVal_sub g₀ n
  rw [hab] at h1
  have hdiff : aVal (g₀ * h) - aVal g₀ =
      (aVal (g₀ * h) - ((abMod g₀ n).1.val : Q3)) +
        -(aVal g₀ - ((abMod g₀ n).1.val : Q3)) := by ring
  rw [hdiff]
  have hle := (Q3_isNonarchimedean _ _).trans (max_le h1 (by rwa [norm_neg]))
  have hpow : (3 : ℝ)⁻¹ ^ (n + 1) ≤ (3 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma continuous_bVal : Continuous bVal := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (3 : ℝ)⁻¹ < 1 by norm_num)
  let L : IntermediateField Q3 A3 :=
    IntermediateField.adjoin Q3 ({(tower n).x, (tower n).y} : Set A3)
  have hfin : FiniteDimensional Q3 L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z _
    exact Algebra.IsIntegral.isIntegral z
  have hopen : IsOpen ((fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3)) :=
    (Homeomorph.mulLeft g₀).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen L)
  have hmem : g₀ ∈ (fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3) :=
    ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(fun g : G3 => g₀ * g) '' (L.fixingSubgroup : Set G3), hopen.mem_nhds hmem, ?_⟩
  rintro g ⟨h, hh, rfl⟩
  have hfix_x : h (tower n).x = (tower n).x :=
    (IntermediateField.mem_fixingSubgroup_iff L h).mp hh _
      (IntermediateField.subset_adjoin Q3 _ (by simp))
  have hfix_y : h (tower n).y = (tower n).y :=
    (IntermediateField.mem_fixingSubgroup_iff L h).mp hh _
      (IntermediateField.subset_adjoin Q3 _ (by simp))
  have hact : galAct (g₀ * h) (P n) = galAct g₀ (P n) := by
    rw [galAct_mul]
    congr 1
    dsimp only [P, galAct]
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hfix_x, hfix_y⟩
  have hab : abMod (g₀ * h) n = abMod g₀ n := by
    apply basisMap_injective n
    change (abMod (g₀ * h) n).1.val • P n + (abMod (g₀ * h) n).2.val • mulI (P n) =
      (abMod g₀ n).1.val • P n + (abMod g₀ n).2.val • mulI (P n)
    rw [abMod_spec, abMod_spec, hact]
  rw [dist_eq_norm]
  have h1 := norm_bVal_sub (g₀ * h) n
  have h2 := norm_bVal_sub g₀ n
  rw [hab] at h1
  have hdiff : bVal (g₀ * h) - bVal g₀ =
      (bVal (g₀ * h) - ((abMod g₀ n).2.val : Q3)) +
        -(bVal g₀ - ((abMod g₀ n).2.val : Q3)) := by ring
  rw [hdiff]
  have hle := (Q3_isNonarchimedean _ _).trans (max_le h1 (by rwa [norm_neg]))
  have hpow : (3 : ℝ)⁻¹ ^ (n + 1) ≤ (3 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma continuous_matQ3 : Continuous matQ3 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_aVal
  · exact continuous_eps.neg.mul continuous_bVal
  · exact continuous_bVal
  · exact continuous_eps.mul continuous_aVal

private lemma continuous_phi : Continuous phi := by
  rw [Units.continuous_iff]
  exact ⟨continuous_matQ3, continuous_matQ3.comp continuous_inv⟩

/-! ### Section 6: Orbit lower bound, irreducibility, absolute irreducibility, and disproof -/

private def ptSlope (Q : WA.Point) : A3 :=
  match Q with
  | 0 => 0
  | .some x y _ => y / x

private lemma ptSlope_galAct (g : G3) (n : ℕ) :
    ptSlope (galAct g (P n)) = g ((tower n).y / (tower n).x) := by
  dsimp only [P, galAct]
  rw [WeierstrassCurve.Affine.Point.map_some]
  simp [ptSlope, map_div₀]

private lemma card_abMod_H3_ge (n : ℕ) :
    8 * 9 ^ n ≤ (Set.range (fun h : H3 => abMod h.1 n)).ncard := by
  classical
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  let imH : Finset (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :=
    Finset.univ.filter (fun p => ∃ h : H3, abMod h.1 n = p)
  have himH_coe : (imH : Set (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)))) =
      Set.range (fun h : H3 => abMod h.1 n) := by
    ext p
    simp [imH]
  rw [← himH_coe, Set.ncard_coe_finset]
  let s : A3 := (tower n).y / (tower n).x
  let S : Finset A3 := imH.image (fun p => ptSlope (basisMap n p))
  have hmemS : ∀ h : H3, h.1 s ∈ S := by
    intro h
    rw [Finset.mem_image]
    refine ⟨abMod h.1 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩, ?_⟩
    change ptSlope ((abMod h.1 n).1.val • P n + (abMod h.1 n).2.val • mulI (P n)) = h.1 s
    rw [abMod_spec, ptSlope_galAct]
  have hS_from_H : ∀ z ∈ S, ∃ h : H3, h.1 s = z := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨h, ?_⟩
    change h.1 s = ptSlope ((abMod h.1 n).1.val • P n + (abMod h.1 n).2.val • mulI (P n))
    rw [abMod_spec, ptSlope_galAct]
  have hS_nonempty : S.Nonempty := ⟨s, by simpa using hmemS 1⟩
  let w : A3 := ∏ z ∈ S, z
  have hw_fixed : ∀ h : H3, h.1 w = w := by
    intro h
    change h.1 (∏ z ∈ S, z) = ∏ z ∈ S, z
    rw [map_prod]
    have himg : S.image h.1 = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨h', rfl⟩ := hS_from_H u hu
        have hmul : (h * h').1 s = h.1 (h'.1 s) := rfl
        rw [← hmul]
        exact hmemS (h * h')
      · rw [Finset.card_image_of_injective _ h.1.injective]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun x _ y _ hxy => h.1.injective hxy)]
  have hw_mem_K3 : w ∈ K3 := by
    have hff := InfiniteGalois.fixedField_fixingSubgroup K3
    rw [← hff, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact hw_fixed ⟨g, hg⟩
  have hz_norm : ∀ z ∈ S, ‖z‖ ^ (8 * 9 ^ n) = 3 := by
    intro z hz
    obtain ⟨h, rfl⟩ := hS_from_H z hz
    have hord1 : (3 ^ (n + 1) : ℕ) • galAct h.1 (P n) = 0 := by
      rw [← map_nsmul, P_pow_succ_smul, map_zero]
    have hord2 : (3 ^ n : ℕ) • galAct h.1 (P n) ≠ 0 := by
      rw [← map_nsmul, P_pow_smul]
      intro h0
      have hinj : Function.Injective (galAct h.1) := by
        intro Q₁ Q₂ hQ
        have := congrArg (galAct h.1⁻¹) hQ
        rwa [← galAct_mul, ← galAct_mul, inv_mul_cancel, galAct_one, galAct_one] at this
      exact P_zero_ne_zero (hinj (by rwa [map_zero]))
    obtain ⟨x, y, hns, hQeq, hxnorm⟩ := exact_order_norm n (galAct h.1 (P n)) hord1 hord2
    have hzeq : h.1 s = y / x := by
      rw [← ptSlope_galAct h.1 n, hQeq]
      rfl
    rw [hzeq]
    exact norm_y_div_x_of_norm_x hns hxnorm
  have hw_ne_zero : w ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz h0
    have hn := hz_norm z hz
    rw [h0, norm_zero, zero_pow (by positivity)] at hn
    norm_num at hn
  obtain ⟨k, hk⟩ := norm_K3_eq_zpow hw_mem_K3 hw_ne_zero
  have hw_pow : ‖w‖ ^ (8 * 9 ^ n) = (3 : ℝ) ^ S.card := by
    change ‖∏ z ∈ S, z‖ ^ (8 * 9 ^ n) = (3 : ℝ) ^ S.card
    rw [norm_prod, ← Finset.prod_pow]
    calc ∏ z ∈ S, ‖z‖ ^ (8 * 9 ^ n)
        = ∏ _z ∈ S, (3 : ℝ) := Finset.prod_congr rfl (fun z hz => hz_norm z hz)
      _ = (3 : ℝ) ^ S.card := by simp
  have hzpow : (3 : ℝ) ^ (k * (8 * 9 ^ n : ℤ)) = (3 : ℝ) ^ (S.card : ℤ) := by
    rw [zpow_mul, ← hk, zpow_natCast]
    exact hw_pow
  have hkeq : k * (8 * 9 ^ n : ℤ) = (S.card : ℤ) :=
    StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)) hzpow
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
  have hkpos : 1 ≤ k := by
    have h8pos : (0 : ℤ) < (8 * 9 ^ n : ℤ) := by positivity
    nlinarith
  have h8le : 8 * 9 ^ n ≤ S.card := by
    have : (8 * 9 ^ n : ℤ) ≤ (S.card : ℤ) := by nlinarith
    exact_mod_cast this
  exact h8le.trans Finset.card_image_le

private lemma exists_H3_bVal_ne_zero : ∃ g ∈ H3, bVal g ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hcard := card_abMod_H3_ge 0
  let imH : Finset (ZMod 3 × ZMod 3) :=
    Finset.univ.filter (fun p => ∃ h : H3, abMod h.1 0 = p)
  have himH_coe : (imH : Set (ZMod 3 × ZMod 3)) = Set.range (fun h : H3 => abMod h.1 0) := by
    ext p; simp [imH]
  rw [← himH_coe, Set.ncard_coe_finset] at hcard
  have hsub : imH ⊆ Finset.univ.image (fun a : ZMod 3 => (a, (0 : ZMod 3))) := by
    intro p hp
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_image]
    have hb0 : bVal h.1 = 0 := hall h.1 h.2
    have hbn : ‖((abMod h.1 0).2.val : Q3)‖ ≤ (3 : ℝ)⁻¹ := by
      have h0 := norm_bVal_sub h.1 0
      rw [hb0, zero_sub, norm_neg] at h0
      simpa using h0
    have hmod0 : (abMod h.1 0).2 = 0 := by
      have hv := (abMod h.1 0).2.val_lt
      have h3dvd : 3 ∣ (abMod h.1 0).2.val := by
        by_contra hndvd
        have h1 : ‖((abMod h.1 0).2.val : A3)‖ = 1 := A3_norm_nat_eq_one hndvd
        have h1' : ‖((abMod h.1 0).2.val : Q3)‖ = 1 := by
          have : (((abMod h.1 0).2.val : Q3) : A3) = ((abMod h.1 0).2.val : A3) := by norm_cast
          rwa [← PadicAlgCl.norm_extends, this]
        linarith
      have hz : (abMod h.1 0).2.val = 0 := Nat.eq_zero_of_dvd_of_lt h3dvd hv
      exact ZMod.val_injective 3 (by simpa using hz)
    exact ⟨(abMod h.1 0).1, Finset.mem_univ _, Prod.ext rfl hmod0.symm⟩
  have hle : imH.card ≤ 3 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

private lemma phi_absolutely_irreducible : OMA.S_mo_368408.IsAbsolutelyIrreducibleRep phi := by
  refine ⟨by decide, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hne : ∃ v ∈ W, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨fun hv => h v hv, fun hv => hv ▸ W.zero_mem⟩
  obtain ⟨g₀, hg₀H, hb₀⟩ := exists_H3_bVal_ne_zero
  obtain ⟨τ, hτ⟩ := exists_conj_i3
  have hact_mat : ∀ (g : G3) (v : Fin 2 → A3), v ∈ W →
      ((matQ3 g).map (algebraMap Q3 A3)).mulVec v ∈ W := by
    intro g v hv
    simpa [phi, Matrix.GeneralLinearGroup.map] using hW g v hv
  let e1 : Fin 2 → A3 := ![1, i3]
  let e2 : Fin 2 → A3 := ![1, -i3]
  have hspan : ∀ (c1 c2 : A3), c1 • e1 + c2 • e2 ∈ W →
      (c1 ≠ 0 → e1 ∈ W) ∧ (c2 ≠ 0 → e2 ∈ W) := by
    intro c1 c2 hmem
    have heps : eps g₀ = 1 := by simp [eps, (mem_H3_iff g₀).mp hg₀H]
    set a := algebraMap Q3 A3 (aVal g₀)
    set b := algebraMap Q3 A3 (bVal g₀)
    have hbA : b ≠ 0 := (map_ne_zero (algebraMap Q3 A3)).mpr hb₀
    have hmap0 : (matQ3 g₀).map (algebraMap Q3 A3) = ![![a, -b], ![b, a]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        exact (by change algebraMap Q3 A3 (matQ3 g₀ _ _) = _; simp [matQ3, heps, a, b])
    have hM1 : ((matQ3 g₀).map (algebraMap Q3 A3)).mulVec e1 = (a - b * i3) • e1 := by
      rw [hmap0]
      ext k
      have hi := i3_sq
      fin_cases k
      · simp [e1, Matrix.mulVec, dotProduct]; ring
      · simp [e1, Matrix.mulVec, dotProduct]; linear_combination b * hi
    have hM2 : ((matQ3 g₀).map (algebraMap Q3 A3)).mulVec e2 = (a + b * i3) • e2 := by
      rw [hmap0]
      ext k
      have hi := i3_sq
      fin_cases k
      · simp [e2, Matrix.mulVec, dotProduct]
      · simp [e2, Matrix.mulVec, dotProduct]; linear_combination b * hi
    have hMv : ((matQ3 g₀).map (algebraMap Q3 A3)).mulVec (c1 • e1 + c2 • e2) =
        (c1 * (a - b * i3)) • e1 + (c2 * (a + b * i3)) • e2 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hM1, hM2, smul_smul, smul_smul]
    have hMvW : (c1 * (a - b * i3)) • e1 + (c2 * (a + b * i3)) • e2 ∈ W := by
      rw [← hMv]; exact hact_mat g₀ _ hmem
    have h2bi : (2 : A3) * b * i3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hbA) i3_ne_zero
    constructor
    · intro hc1
      have hcomb : (a + b * i3) • (c1 • e1 + c2 • e2) -
          ((c1 * (a - b * i3)) • e1 + (c2 * (a + b * i3)) • e2) =
          (c1 * (2 * b * i3)) • e1 := by
        ext k; fin_cases k <;> simp [e1, e2] <;> ring
      have hW1 : (c1 * (2 * b * i3)) • e1 ∈ W := by
        rw [← hcomb]; exact W.sub_mem (W.smul_mem _ hmem) hMvW
      have hne0 : c1 * (2 * b * i3) ≠ 0 := mul_ne_zero hc1 h2bi
      have hW1' := W.smul_mem (c1 * (2 * b * i3))⁻¹ hW1
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hW1'
    · intro hc2
      have hcomb : ((c1 * (a - b * i3)) • e1 + (c2 * (a + b * i3)) • e2) -
          (a - b * i3) • (c1 • e1 + c2 • e2) =
          (c2 * (2 * b * i3)) • e2 := by
        ext k; fin_cases k <;> simp [e1, e2] <;> ring
      have hW2 : (c2 * (2 * b * i3)) • e2 ∈ W := by
        rw [← hcomb]; exact W.sub_mem hMvW (W.smul_mem _ hmem)
      have hne0 : c2 * (2 * b * i3) ≠ 0 := mul_ne_zero hc2 h2bi
      have hW2' := W.smul_mem (c2 * (2 * b * i3))⁻¹ hW2
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hW2'
  obtain ⟨v, hvW, hv0⟩ := hne
  let c1 : A3 := (v 0 + v 1 / i3) / 2
  let c2 : A3 := (v 0 - v 1 / i3) / 2
  have hv_eq : v = c1 • e1 + c2 • e2 := by
    ext k
    fin_cases k
    · change v 0 = c1 * 1 + c2 * 1
      dsimp only [c1, c2]; ring
    · change v 1 = c1 * i3 + c2 * (-i3)
      dsimp only [c1, c2]
      have hi0 := i3_ne_zero
      field_simp [hi0]
      ring
  have hc12 : c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    rw [hv_eq, h.1, h.2, zero_smul, zero_smul, add_zero]
  have he1_or_e2 : e1 ∈ W ∨ e2 ∈ W := by
    rw [hv_eq] at hvW
    rcases hc12 with hc1 | hc2
    · exact Or.inl ((hspan c1 c2 hvW).1 hc1)
    · exact Or.inr ((hspan c1 c2 hvW).2 hc2)
  have hepsτ : eps τ = -1 := by
    have hne : -i3 ≠ i3 := by
      intro hc; apply i3_ne_zero
      have : (2 : A3) * i3 = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    simp [eps, hτ, hne]
  set c := algebraMap Q3 A3 (aVal τ)
  set d := algebraMap Q3 A3 (bVal τ)
  have hdet_ne : c ^ 2 + d ^ 2 ≠ 0 := by
    have hdetQ : (matQ3 τ).det ≠ 0 := by
      have hu : IsUnit (matQ3 τ) := (phi τ).isUnit
      exact (Matrix.isUnit_iff_isUnit_det (matQ3 τ)).mp hu |>.ne_zero
    have hdet_val : (matQ3 τ).det = -(aVal τ ^ 2 + bVal τ ^ 2) := by
      rw [Matrix.det_fin_two]
      simp [matQ3, hepsτ]
      ring
    have hsumQ : aVal τ ^ 2 + bVal τ ^ 2 ≠ 0 := by
      intro h0; apply hdetQ; rw [hdet_val, h0, neg_zero]
    have hmap : algebraMap Q3 A3 (aVal τ ^ 2 + bVal τ ^ 2) = c ^ 2 + d ^ 2 := by
      simp [c, d]
    rw [← hmap]
    exact (map_ne_zero (algebraMap Q3 A3)).mpr hsumQ
  have hfac : (c + d * i3) * (c - d * i3) = c ^ 2 + d ^ 2 := by
    have hi := i3_sq
    linear_combination -d ^ 2 * hi
  have hcd1 : c + d * i3 ≠ 0 := fun h0 => hdet_ne (by rw [← hfac, h0, zero_mul])
  have hcd2 : c - d * i3 ≠ 0 := fun h0 => hdet_ne (by rw [← hfac, h0, mul_zero])
  have hmapτ : (matQ3 τ).map (algebraMap Q3 A3) = ![![c, d], ![d, -c]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      exact (by change algebraMap Q3 A3 (matQ3 τ _ _) = _; simp [matQ3, hepsτ, c, d])
  have hτ1 : ((matQ3 τ).map (algebraMap Q3 A3)).mulVec e1 = (c + d * i3) • e2 := by
    rw [hmapτ]
    ext k
    have hi := i3_sq
    fin_cases k
    · simp [e1, e2, Matrix.mulVec, dotProduct]
    · simp [e1, e2, Matrix.mulVec, dotProduct]; linear_combination d * hi
  have hτ2 : ((matQ3 τ).map (algebraMap Q3 A3)).mulVec e2 = (c - d * i3) • e1 := by
    rw [hmapτ]
    ext k
    have hi := i3_sq
    fin_cases k
    · simp [e1, e2, Matrix.mulVec, dotProduct]; ring
    · simp [e1, e2, Matrix.mulVec, dotProduct]; linear_combination d * hi
  have hboth : e1 ∈ W ∧ e2 ∈ W := by
    rcases he1_or_e2 with h1 | h2
    · refine ⟨h1, ?_⟩
      have hm := hact_mat τ e1 h1
      rw [hτ1] at hm
      have hm' := W.smul_mem (c + d * i3)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hcd1, one_smul] at hm'
    · refine ⟨?_, h2⟩
      have hm := hact_mat τ e2 h2
      rw [hτ2] at hm
      have hm' := W.smul_mem (c - d * i3)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hcd2, one_smul] at hm'
  rw [eq_top_iff]
  intro u _
  have hu : u = ((u 0 + u 1 / i3) / 2) • e1 + ((u 0 - u 1 / i3) / 2) • e2 := by
    ext k
    fin_cases k
    · change u 0 = ((u 0 + u 1 / i3) / 2) * 1 + ((u 0 - u 1 / i3) / 2) * 1
      ring
    · change u 1 = ((u 0 + u 1 / i3) / 2) * i3 + ((u 0 - u 1 / i3) / 2) * (-i3)
      have hi0 := i3_ne_zero
      field_simp [hi0]
      ring
  rw [hu]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)

private lemma phi_restrict_irreducible (U : Subgroup G3)
    (_hopen : IsOpen (U : Set G3)) (hfin : U.FiniteIndex) :
    OMA.S_mo_368408.IsIrreducibleRep (phi.comp U.subtype) := by
  classical
  refine ⟨by decide, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  by_contra hnot
  push Not at hnot
  have htop : W ≠ ⊤ := hnot.2
  have hv_ex : ∃ v ∈ W, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨fun hv => h v hv, fun hv => hv ▸ W.zero_mem⟩
  obtain ⟨v, hvW, hv0⟩ := hv_ex
  have hW_span : ∀ w ∈ W, ∃ r : Q3, w = r • v := by
    intro w hwW
    by_contra hno
    push Not at hno
    have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      intro h0
      by_cases hv00 : v 0 = 0
      · have hv10 : v 1 ≠ 0 := by
          intro h1; apply hv0; ext k; fin_cases k <;> assumption
        have hw00 : w 0 = 0 := by
          rw [hv00, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hv10
        apply hno (w 1 / v 1)
        ext k; fin_cases k
        · change w 0 = (w 1 / v 1) * v 0; simp [hv00, hw00]
        · change w 1 = (w 1 / v 1) * v 1; simp [div_mul_cancel₀ _ hv10]
      · apply hno (w 0 / v 0)
        ext k; fin_cases k
        · change w 0 = (w 0 / v 0) * v 0; simp [div_mul_cancel₀ _ hv00]
        · change w 1 = (w 0 / v 0) * v 1
          rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hv00]
          linear_combination -h0
    apply htop
    rw [eq_top_iff]
    intro u _
    set d := v 0 * w 1 - v 1 * w 0
    have hu : u = ((u 0 * w 1 - u 1 * w 0) / d) • v + ((v 0 * u 1 - v 1 * u 0) / d) • w := by
      ext k
      fin_cases k
      · change u 0 = ((u 0 * w 1 - u 1 * w 0) / d) * v 0 + ((v 0 * u 1 - v 1 * u 0) / d) * w 0
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]
        simp only [d]; ring
      · change u 1 = ((u 0 * w 1 - u 1 * w 0) / d) * v 1 + ((v 0 * u 1 - v 1 * u 0) / d) * w 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]
        simp only [d]; ring
    rw [hu]
    exact W.add_mem (W.smul_mem _ hvW) (W.smul_mem _ hwW)
  have hb_zero : ∀ g : G3, g ∈ U → g ∈ H3 → bVal g = 0 := by
    intro g hgU hgH
    have hMv : (matQ3 g).mulVec v ∈ W := hW ⟨g, hgU⟩ v hvW
    obtain ⟨r, hr⟩ := hW_span _ hMv
    have heps : eps g = 1 := by simp [eps, (mem_H3_iff g).mp hgH]
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp only [matQ3, heps, Int.cast_one, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hsq : ((aVal g - r) ^ 2 + bVal g ^ 2) * v 0 = 0 ∧
        ((aVal g - r) ^ 2 + bVal g ^ 2) * v 1 = 0 := by
      constructor
      · linear_combination (aVal g - r) * h0 + bVal g * h1
      · linear_combination -bVal g * h0 + (aVal g - r) * h1
    have hsum0 : (aVal g - r) ^ 2 + bVal g ^ 2 = 0 := by
      by_cases hv00 : v 0 = 0
      · have hv10 : v 1 ≠ 0 := by
          intro hc; apply hv0; ext k; fin_cases k <;> assumption
        exact (mul_eq_zero.mp hsq.2).resolve_right hv10
      · exact (mul_eq_zero.mp hsq.1).resolve_right hv00
    by_contra hbne
    apply neg_one_not_sq_Q3 ((aVal g - r) / bVal g)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hbne)]
    linear_combination hsum0
  have : Finite (G3 ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G3 ⧸ U) := Fintype.ofFinite (G3 ⧸ U)
  let m : ℕ := Fintype.card (G3 ⧸ U)
  let n : ℕ := m + 2
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  let imH : Finset (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :=
    Finset.univ.filter (fun p => ∃ h : H3, abMod h.1 n = p)
  have hge := card_abMod_H3_ge n
  have himH_coe : (imH : Set (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)))) =
      Set.range (fun h : H3 => abMod h.1 n) := by
    ext p; simp [imH]
  rw [← himH_coe, Set.ncard_coe_finset] at hge
  let rep (q : G3 ⧸ U) : H3 :=
    if h : ∃ x : H3, (x.1 : G3 ⧸ U) = q then Classical.choose h else 1
  let cover : (G3 ⧸ U) × ZMod (3 ^ (n + 1)) → ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) :=
    fun qa => ((abMod (rep qa.1).1 n).1 * qa.2, (abMod (rep qa.1).1 n).2 * qa.2)
  have hsub : imH ⊆ Finset.univ.image cover := by
    intro p hp
    obtain ⟨h, rfl⟩ := (Finset.mem_filter.mp hp).2
    let q : G3 ⧸ U := (h.1 : G3 ⧸ U)
    have hq_ex : ∃ x : H3, (x.1 : G3 ⧸ U) = q := ⟨h, rfl⟩
    have hrep_eq : ((rep q).1 : G3 ⧸ U) = q := by
      simp only [rep, hq_ex, ↓reduceDIte]
      exact Classical.choose_spec hq_ex
    let v : H3 := (rep q)⁻¹ * h
    have hvU : v.1 ∈ U := by
      have : ((rep q).1 : G3 ⧸ U) = (h.1 : G3 ⧸ U) := hrep_eq
      rwa [QuotientGroup.eq] at this
    have hvb0 : bVal v.1 = 0 := hb_zero v.1 hvU v.2
    have hvmod0 : (abMod v.1 n).2 = 0 := by
      have hbn := norm_bVal_sub v.1 n
      rw [hvb0, zero_sub, norm_neg] at hbn
      have hdvd : 3 ^ (n + 1) ∣ (abMod v.1 n).2.val := by
        by_cases hz : (abMod v.1 n).2.val = 0
        · rw [hz]; exact dvd_zero _
        · have hne : ((abMod v.1 n).2.val : Q3) ≠ 0 := Nat.cast_ne_zero.mpr hz
          rw [Padic.norm_eq_zpow_neg_valuation hne] at hbn
          have hval : Padic.valuation ((abMod v.1 n).2.val : Q3) =
              (padicValNat 3 (abMod v.1 n).2.val : ℤ) :=
            Padic.valuation_natCast (p := 3) (abMod v.1 n).2.val
          have hge_n : n + 1 ≤ padicValNat 3 (abMod v.1 n).2.val := by
            by_contra hlt
            push Not at hlt
            have h1 : (3 : ℝ) ^ (-(padicValNat 3 (abMod v.1 n).2.val : ℤ)) >
                (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
              zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3) (by omega)
            rw [hval] at hbn
            have hpow_eq : (3 : ℝ)⁻¹ ^ (n + 1) = (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
              rw [inv_pow, ← zpow_natCast, ← zpow_neg]
            norm_cast at hbn
            linarith
          exact (padicValNat_dvd_iff_le hz).mpr hge_n
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd (abMod v.1 n).2.val_lt
      exact ZMod.val_injective (3 ^ (n + 1)) (by simpa using hz)
    rw [Finset.mem_image]
    refine ⟨(q, (abMod v.1 n).1), Finset.mem_univ _, ?_⟩
    have hprod : (rep q).1 * v.1 = h.1 := by
      change (rep q).1 * ((rep q).1⁻¹ * h.1) = h.1
      group
    have hmul := abMod_mul (rep q).1 v.1 n
    rw [hprod, hvmod0, mul_zero, sub_zero, mul_zero, add_zero] at hmul
    exact Prod.ext hmul.1.symm hmul.2.symm
  have hle : imH.card ≤ m * 3 ^ (n + 1) := by
    calc imH.card
        ≤ (Finset.univ.image cover).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((G3 ⧸ U) × ZMod (3 ^ (n + 1)))).card := Finset.card_image_le
      _ = m * 3 ^ (n + 1) := by simp [m, ZMod.card]
  have hcontr : m * 3 ^ (n + 1) < 8 * 9 ^ n := by
    have h9 : 9 ^ n = 3 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    have h3n : m < 3 ^ n := by
      have : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
      omega
    have hstep : m * 3 ^ (n + 1) < 8 * (3 ^ n * 3 ^ n) := by
      rw [pow_succ]
      nlinarith [Nat.one_le_pow n 3 (by decide)]
    linarith
  omega

private lemma phi_restrict_H3_not_abs_irred :
    ¬ OMA.S_mo_368408.IsAbsolutelyIrreducibleRep (phi.comp H3.subtype) := by
  rintro ⟨_, hirr⟩
  let e1 : Fin 2 → A3 := ![1, i3]
  let W0_sub : Submodule A3 (Fin 2 → A3) := Submodule.span A3 {e1}
  have hinv : ∀ (g : H3), ∀ v ∈ W0_sub,
      (((Matrix.GeneralLinearGroup.map (algebraMap Q3 A3)).comp (phi.comp H3.subtype)) g :
        Matrix (Fin 2) (Fin 2) A3).mulVec v ∈ W0_sub := by
    intro g v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨r, rfl⟩ := hv
    have heps : eps g.1 = 1 := by simp [eps, (mem_H3_iff g.1).mp g.2]
    refine ⟨r * (algebraMap Q3 A3 (aVal g.1) - algebraMap Q3 A3 (bVal g.1) * i3), ?_⟩
    change (r * (algebraMap Q3 A3 (aVal g.1) - algebraMap Q3 A3 (bVal g.1) * i3)) • e1 =
      ((matQ3 g.1).map (algebraMap Q3 A3)).mulVec (r • e1)
    have hmapg : (matQ3 g.1).map (algebraMap Q3 A3) =
        ![![algebraMap Q3 A3 (aVal g.1), -algebraMap Q3 A3 (bVal g.1)],
          ![algebraMap Q3 A3 (bVal g.1), algebraMap Q3 A3 (aVal g.1)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        exact (by change algebraMap Q3 A3 (matQ3 g.1 _ _) = _; simp [matQ3, heps])
    rw [hmapg]
    ext k
    have hi := i3_sq
    fin_cases k
    · simp [e1, Matrix.mulVec, dotProduct]; ring
    · simp [e1, Matrix.mulVec, dotProduct]
      linear_combination -r * algebraMap Q3 A3 (bVal g.1) * hi
  rcases hirr W0_sub hinv with hbot | htop
  · have h1 : e1 ∈ W0_sub := Submodule.subset_span (Set.mem_singleton e1)
    rw [hbot, Submodule.mem_bot] at h1
    have h10 := congrFun h1 0
    simp [e1] at h10
  · have h2 : (![1, -i3] : Fin 2 → A3) ∈ W0_sub := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have hr0 := congrFun hr 0
    have hr1 := congrFun hr 1
    simp [e1] at hr0 hr1
    subst hr0
    apply i3_ne_zero
    have : (2 : A3) * i3 = 0 := by linear_combination hr1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

end

end MO368408Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368408.main) := by
  intro hmain
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hmain 3 ℚ_[3] ℚ_[3] 2 MO368408Proof.phi
    MO368408Proof.continuous_phi
    MO368408Proof.phi_absolutely_irreducible
    MO368408Proof.phi_restrict_irreducible
    MO368408Proof.H3
    MO368408Proof.H3_isOpen
    MO368408Proof.H3_finiteIndex
  exact MO368408Proof.phi_restrict_H3_not_abs_irred h

