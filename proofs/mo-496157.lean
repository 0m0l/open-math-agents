import OMAStatements.S_mo_496157
import Mathlib

open Polynomial NumberField
open scoped NumberField

private noncomputable def qPoly : Polynomial ℚ :=
  X ^ 3 + C 7 * X ^ 2 + C 14 * X + C 7

private lemma qPoly_natDegree : qPoly.natDegree = 3 := by
  unfold qPoly
  compute_degree!

private lemma qPoly_ne_zero : qPoly ≠ 0 := by
  intro h
  have hd := qPoly_natDegree
  simp [h] at hd

private lemma qPoly_not_isRoot (r : ℚ) : ¬ qPoly.IsRoot r := by
  intro hr
  rw [Polynomial.IsRoot, qPoly] at hr
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : (r.num : ℚ) / (r.den : ℚ) = r := r.num_div_den
  rw [← hnum] at hr
  have hq0 : (r.num : ℚ) ^ 3 + 7 * (r.num : ℚ) ^ 2 * (r.den : ℚ) +
      14 * (r.num : ℚ) * (r.den : ℚ) ^ 2 + 7 * (r.den : ℚ) ^ 3 = 0 := by
    field_simp [hden] at hr
    linarith
  have hz : r.num ^ 3 + 7 * r.num ^ 2 * (r.den : ℤ) +
      14 * r.num * (r.den : ℤ) ^ 2 + 7 * (r.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hq0
  have hz3 : (r.num : ZMod 3) ^ 3 + 7 * (r.num : ZMod 3) ^ 2 * (r.den : ZMod 3) +
      14 * (r.num : ZMod 3) * (r.den : ZMod 3) ^ 2 + 7 * (r.den : ZMod 3) ^ 3 = 0 := by
    have h := congr_arg (Int.cast (R := ZMod 3)) hz
    push_cast at h
    exact h
  have hdec : ∀ x y : ZMod 3,
      x ^ 3 + 7 * x ^ 2 * y + 14 * x * y ^ 2 + 7 * y ^ 3 = 0 → x = 0 ∧ y = 0 := by decide
  have hboth : (r.num : ZMod 3) = 0 ∧ (r.den : ZMod 3) = 0 := hdec _ _ hz3
  have h3num : (3 : ℤ) ∣ r.num := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num 3).mp hboth.1
  have h3den : 3 ∣ r.den := (ZMod.natCast_eq_zero_iff r.den 3).mp hboth.2
  have h3abs : 3 ∣ r.num.natAbs := Int.natCast_dvd.mp h3num
  have h3gcd : 3 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h3abs h3den
  rw [r.reduced.gcd_eq_one] at h3gcd
  omega

private lemma qPoly_irreducible : Irreducible qPoly :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [qPoly_natDegree]; decide) qPoly_not_isRoot

private instance : Fact (Irreducible qPoly) := ⟨qPoly_irreducible⟩

private abbrev K0 := AdjoinRoot qPoly

private noncomputable def y0 : K0 := AdjoinRoot.root qPoly

private lemma y0_eq : y0 ^ 3 + 7 * y0 ^ 2 + 14 * y0 + 7 = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of qPoly) y0 (X ^ 3 + C 7 * X ^ 2 + C 14 * X + C 7) = 0 :=
    AdjoinRoot.eval₂_root qPoly
  simpa using h

private noncomputable def pb0 : PowerBasis ℚ K0 := AdjoinRoot.powerBasis qPoly_ne_zero

private lemma K0_finrank : Module.finrank ℚ K0 = 3 := by
  rw [pb0.finrank, pb0, AdjoinRoot.powerBasis_dim, qPoly_natDegree]

private lemma qPoly_map_eq :
    qPoly.map (algebraMap ℚ K0) =
      (X - C y0) * (X - C (y0 ^ 2 + 4 * y0)) * (X - C (-y0 ^ 2 - 5 * y0 - 7)) := by
  have hsum : y0 + (y0 ^ 2 + 4 * y0) + (-y0 ^ 2 - 5 * y0 - 7) = -7 := by ring
  have he2 : y0 * (y0 ^ 2 + 4 * y0) + y0 * (-y0 ^ 2 - 5 * y0 - 7) +
      (y0 ^ 2 + 4 * y0) * (-y0 ^ 2 - 5 * y0 - 7) = 14 := by
    linear_combination (-y0 - 2) * y0_eq
  have hprod : y0 * (y0 ^ 2 + 4 * y0) * (-y0 ^ 2 - 5 * y0 - 7) = -7 := by
    linear_combination (-y0 ^ 2 - 2 * y0 + 1) * y0_eq
  have hmap : qPoly.map (algebraMap ℚ K0) =
      X ^ 3 + C (7 : K0) * X ^ 2 + C (14 : K0) * X + C (7 : K0) := by
    simp [qPoly]
  rw [hmap]
  have hexp : (X - C y0) * (X - C (y0 ^ 2 + 4 * y0)) * (X - C (-y0 ^ 2 - 5 * y0 - 7)) =
      X ^ 3 - C (y0 + (y0 ^ 2 + 4 * y0) + (-y0 ^ 2 - 5 * y0 - 7)) * X ^ 2 +
      C (y0 * (y0 ^ 2 + 4 * y0) + y0 * (-y0 ^ 2 - 5 * y0 - 7) +
        (y0 ^ 2 + 4 * y0) * (-y0 ^ 2 - 5 * y0 - 7)) * X -
      C (y0 * (y0 ^ 2 + 4 * y0) * (-y0 ^ 2 - 5 * y0 - 7)) := by
    simp only [map_add, map_mul, map_sub, map_neg]
    ring
  rw [hexp, hsum, he2, hprod]
  simp only [map_neg]
  ring

private lemma K0_isSplittingField : qPoly.IsSplittingField ℚ K0 := by
  refine ⟨?_, ?_⟩
  · rw [qPoly_map_eq]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)
  · have hy_mem : y0 ∈ qPoly.rootSet K0 := by
      rw [Polynomial.mem_rootSet]
      refine ⟨qPoly_ne_zero, ?_⟩
      rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root qPoly
    rw [eq_top_iff, ← pb0.adjoin_gen_eq_top]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hy_mem)

private lemma K0_isGalois : IsGalois ℚ K0 := by
  haveI := K0_isSplittingField
  exact IsGalois.of_separable_splitting_field qPoly_irreducible.separable

private noncomputable def b0 : Module.Basis (Fin 3) ℚ K0 :=
  pb0.basis.reindex (finCongr qPoly_natDegree)

private lemma b0_apply (i : Fin 3) : b0 i = y0 ^ (i : ℕ) := by
  rw [b0, Module.Basis.reindex_apply, pb0.basis_eq_pow]
  rfl

private def mulMatY : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, 0, -7], ![1, 0, -14], ![0, 1, -7]]

private lemma leftMulMatrix_y0 : Algebra.leftMulMatrix b0 y0 = mulMatY := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change b0.repr (y0 * b0 0) i = mulMatY i 0
    have h : y0 * b0 0 = b0 1 := by simp [b0_apply]
    rw [h, b0.repr_self]
    fin_cases i <;> simp [mulMatY]
  · change b0.repr (y0 * b0 1) i = mulMatY i 1
    have h : y0 * b0 1 = b0 2 := by simp [b0_apply, sq]
    rw [h, b0.repr_self]
    fin_cases i <;> simp [mulMatY]
  · change b0.repr (y0 * b0 2) i = mulMatY i 2
    have h : y0 * b0 2 = (-7 : ℚ) • b0 0 + (-14 : ℚ) • b0 1 + (-7 : ℚ) • b0 2 := by
      simp only [b0_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Algebra.smul_def, map_neg, map_ofNat]
      linear_combination y0_eq
    rw [h, map_add, map_add, map_smul, map_smul, map_smul,
      b0.repr_self, b0.repr_self, b0.repr_self]
    fin_cases i <;> simp [mulMatY]

private lemma trace_y0_pow (k : ℕ) :
    Algebra.trace ℚ K0 (y0 ^ k) = Matrix.trace (mulMatY ^ k) := by
  rw [Algebra.trace_eq_matrix_trace b0, map_pow, leftMulMatrix_y0]

private lemma trace_y0_0 : Algebra.trace ℚ K0 (1 : K0) = 3 := by
  simpa using trace_y0_pow 0

private lemma trace_y0_1 : Algebra.trace ℚ K0 y0 = -7 := by
  have h := trace_y0_pow 1
  rw [pow_one, pow_one, Matrix.trace_fin_three] at h
  simp [mulMatY] at h
  norm_num at h
  exact h

private def mulMatY2 : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, -7, 49], ![0, -14, 91], ![1, -7, 35]]

private lemma mulMatY_sq : mulMatY ^ 2 = mulMatY2 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [mulMatY, mulMatY2] <;> norm_num

private lemma trace_y0_2 : Algebra.trace ℚ K0 (y0 ^ 2) = 21 := by
  have h := trace_y0_pow 2
  rw [mulMatY_sq, Matrix.trace_fin_three] at h
  simp [mulMatY2] at h
  norm_num at h
  exact h

private lemma trace_y0_3 : Algebra.trace ℚ K0 (y0 ^ 3) = -70 := by
  have h : y0 ^ 3 = (-7 : ℚ) • y0 ^ 2 + (-14 : ℚ) • y0 + (-7 : ℚ) • (1 : K0) := by
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    linear_combination y0_eq
  rw [h, map_add, map_add, map_smul, map_smul, map_smul,
    trace_y0_2, trace_y0_1, trace_y0_0]
  simp only [smul_eq_mul]
  norm_num

private lemma trace_y0_4 : Algebra.trace ℚ K0 (y0 ^ 4) = 245 := by
  have h : y0 ^ 4 = (-7 : ℚ) • y0 ^ 3 + (-14 : ℚ) • y0 ^ 2 + (-7 : ℚ) • y0 := by
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    linear_combination y0 * y0_eq
  rw [h, map_add, map_add, map_smul, map_smul, map_smul,
    trace_y0_3, trace_y0_2, trace_y0_1]
  simp only [smul_eq_mul]
  norm_num

private def normQ (a b c : ℤ) : ℤ :=
  a ^ 3 - 7 * a ^ 2 * b + 21 * a ^ 2 * c + 14 * a * b ^ 2 - 77 * a * b * c +
    98 * a * c ^ 2 - 7 * b ^ 3 + 49 * b ^ 2 * c - 98 * b * c ^ 2 + 49 * c ^ 3

private lemma norm_linear_comb (c0 c1 c2 : ℚ) :
    Algebra.norm ℚ (c0 • (1 : K0) + c1 • y0 + c2 • y0 ^ 2) =
      c0 ^ 3 - 7 * c0 ^ 2 * c1 + 21 * c0 ^ 2 * c2 + 14 * c0 * c1 ^ 2 - 77 * c0 * c1 * c2 +
        98 * c0 * c2 ^ 2 - 7 * c1 ^ 3 + 49 * c1 ^ 2 * c2 - 98 * c1 * c2 ^ 2 + 49 * c2 ^ 3 := by
  rw [Algebra.norm_eq_matrix_det b0, map_add, map_add, map_smul, map_smul, map_smul,
    map_one, map_pow, leftMulMatrix_y0, mulMatY_sq, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [mulMatY, mulMatY2]
  ring

private lemma isIntegral_y0 : IsIntegral ℤ y0 := by
  refine ⟨X ^ 3 + C (7 : ℤ) * X ^ 2 + C 14 * X + C 7, ?_, ?_⟩
  · have hdeg : (X ^ 3 + C (7 : ℤ) * X ^ 2 + C 14 * X + C 7).natDegree = 3 := by
      compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
  · simp [y0_eq]

private noncomputable def y0Int : 𝓞 K0 := ⟨y0, isIntegral_y0⟩

private lemma algebraMap_y0Int : algebraMap (𝓞 K0) K0 y0Int = y0 := rfl

private lemma dvd_seven_of_neg_cube (n : ℤ) (h : (0 : ZMod 7) = -(n : ZMod 7) ^ 3) :
    (7 : ℤ) ∣ n := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp ?_
  have hdec : ∀ x : ZMod 7, (0 : ZMod 7) = -x ^ 3 → x = 0 := by decide
  exact hdec _ h

private lemma dvd_seven_of_cube (n : ℤ) (h : (0 : ZMod 7) = (n : ZMod 7) ^ 3) :
    (7 : ℤ) ∣ n := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp ?_
  have hdec : ∀ x : ZMod 7, (0 : ZMod 7) = x ^ 3 → x = 0 := by decide
  exact hdec _ h

private lemma ringOfIntegers_mem (v : 𝓞 K0) :
    ∃ a b c : ℤ, (v : K0) = (a : ℚ) • (1 : K0) + (b : ℚ) • y0 + (c : ℚ) • y0 ^ 2 := by
  set c0 : ℚ := b0.repr (v : K0) 0
  set c1 : ℚ := b0.repr (v : K0) 1
  set c2 : ℚ := b0.repr (v : K0) 2
  have hv : (v : K0) = c0 • (1 : K0) + c1 • y0 + c2 • y0 ^ 2 := by
    have hs := (b0.sum_repr (v : K0)).symm
    rw [Fin.sum_univ_three] at hs
    simpa [b0_apply, c0, c1, c2] using hs
  have ht0_int : IsIntegral ℤ (Algebra.trace ℚ K0 (v : K0)) :=
    Algebra.isIntegral_trace v.2
  have ht1_int : IsIntegral ℤ (Algebra.trace ℚ K0 ((v : K0) * y0)) :=
    Algebra.isIntegral_trace (v.2.mul isIntegral_y0)
  have ht2_int : IsIntegral ℤ (Algebra.trace ℚ K0 ((v : K0) * y0 ^ 2)) :=
    Algebra.isIntegral_trace (v.2.mul (isIntegral_y0.pow 2))
  obtain ⟨t0, ht0⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht0_int
  obtain ⟨t1, ht1⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht1_int
  obtain ⟨t2, ht2⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht2_int
  have htr0 : (t0 : ℚ) = 3 * c0 - 7 * c1 + 21 * c2 := by
    rw [show (t0 : ℚ) = algebraMap ℤ ℚ t0 from rfl, ht0, hv]
    simp only [map_add, map_smul, smul_eq_mul, trace_y0_0, trace_y0_1, trace_y0_2]
    ring
  have htr1 : (t1 : ℚ) = -7 * c0 + 21 * c1 - 70 * c2 := by
    rw [show (t1 : ℚ) = algebraMap ℤ ℚ t1 from rfl, ht1, hv]
    have hmul : (c0 • (1 : K0) + c1 • y0 + c2 • y0 ^ 2) * y0 =
        c0 • y0 + c1 • y0 ^ 2 + c2 • y0 ^ 3 := by
      simp only [Algebra.smul_def]
      ring
    rw [hmul]
    simp only [map_add, map_smul, smul_eq_mul, trace_y0_1, trace_y0_2, trace_y0_3]
    ring
  have htr2 : (t2 : ℚ) = 21 * c0 - 70 * c1 + 245 * c2 := by
    rw [show (t2 : ℚ) = algebraMap ℤ ℚ t2 from rfl, ht2, hv]
    have hmul : (c0 • (1 : K0) + c1 • y0 + c2 • y0 ^ 2) * y0 ^ 2 =
        c0 • y0 ^ 2 + c1 • y0 ^ 3 + c2 • y0 ^ 4 := by
      simp only [Algebra.smul_def]
      ring
    rw [hmul]
    simp only [map_add, map_smul, smul_eq_mul, trace_y0_2, trace_y0_3, trace_y0_4]
    ring
  set a : ℤ := 5 * t0 + 5 * t1 + t2
  set bz : ℤ := 35 * t0 + 42 * t1 + 9 * t2
  set cz : ℤ := 7 * t0 + 9 * t1 + 2 * t2
  have ha_eq : c0 = (a : ℚ) := by push_cast [a]; linarith
  have hb_eq : 7 * c1 = (bz : ℚ) := by push_cast [bz]; linarith
  have hc_eq : 7 * c2 = (cz : ℚ) := by push_cast [cz]; linarith
  let v1 : 𝓞 K0 := v - (a : 𝓞 K0)
  have hv1_coe : (v1 : K0) = c1 • y0 + c2 • y0 ^ 2 := by
    simp only [v1, RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast]
    rw [← RingOfIntegers.coe_eq_algebraMap, hv, ha_eq, Algebra.smul_def, mul_one, map_intCast]
    ring
  have h7v1 : (7 : ℚ) • (v1 : K0) = (0 : ℚ) • (1 : K0) + (bz : ℚ) • y0 + (cz : ℚ) • y0 ^ 2 := by
    rw [hv1_coe, smul_add, smul_smul, smul_smul, hb_eq, hc_eq, zero_smul, zero_add]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ v1.2)
  have hnorm_lhs : Algebra.norm ℚ ((7 : ℚ) • (v1 : K0)) = (343 * m : ℤ) := by
    have h7 : (7 : ℚ) • (v1 : K0) =
        ((7 : ℚ) • (1 : K0) + (0 : ℚ) • y0 + (0 : ℚ) • y0 ^ 2) * (v1 : K0) := by
      simp [Algebra.smul_def]
    have hm' : Algebra.norm ℚ (v1 : K0) = (m : ℚ) := by
      convert hm.symm <;> (try rfl) <;> simp [RingOfIntegers.coe_eq_algebraMap]
    rw [h7, map_mul, norm_linear_comb, hm']
    push_cast
    ring
  have hnorm_rhs : Algebra.norm ℚ ((7 : ℚ) • (v1 : K0)) = (normQ 0 bz cz : ℤ) := by
    rw [h7v1, norm_linear_comb]
    simp only [normQ]
    push_cast
    ring
  have heq_z : 343 * m = normQ 0 bz cz := by
    exact_mod_cast hnorm_lhs.symm.trans hnorm_rhs
  have heq1 : 49 * m = -bz ^ 3 + 7 * bz ^ 2 * cz - 14 * bz * cz ^ 2 + 7 * cz ^ 3 := by
    unfold normQ at heq_z
    linarith
  have hbz7 : (7 : ℤ) ∣ bz := by
    refine dvd_seven_of_neg_cube bz ?_
    have h7 := congr_arg (Int.cast (R := ZMod 7)) heq1
    push_cast at h7
    have h49 : (49 : ZMod 7) = 0 := by decide
    have h7z : (7 : ZMod 7) = 0 := by decide
    have h14 : (14 : ZMod 7) = 0 := by decide
    simpa [h49, h7z, h14] using h7
  obtain ⟨b', hb'⟩ := hbz7
  have heq2 : 7 * m = -49 * b' ^ 3 + 49 * b' ^ 2 * cz - 14 * b' * cz ^ 2 + cz ^ 3 := by
    rw [hb'] at heq1
    linarith
  have hcz7 : (7 : ℤ) ∣ cz := by
    refine dvd_seven_of_cube cz ?_
    have h7 := congr_arg (Int.cast (R := ZMod 7)) heq2
    push_cast at h7
    have h49 : (49 : ZMod 7) = 0 := by decide
    have h7z : (7 : ZMod 7) = 0 := by decide
    have h14 : (14 : ZMod 7) = 0 := by decide
    simpa [h49, h7z, h14] using h7
  obtain ⟨c', hc'⟩ := hcz7
  refine ⟨a, b', c', ?_⟩
  have hb'q : c1 = (b' : ℚ) := by
    rw [hb'] at hb_eq
    push_cast at hb_eq
    linarith
  have hc'q : c2 = (c' : ℚ) := by
    rw [hc'] at hc_eq
    push_cast at hc_eq
    linarith
  rw [hv, ha_eq, hb'q, hc'q]

private noncomputable def basis0 : Module.Basis (Fin 3) ℤ (𝓞 K0) :=
  Module.Basis.mk
    (v := fun i : Fin 3 => y0Int ^ (i : ℕ))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hK : ∑ j : Fin 3, (g j : ℚ) • b0 j = 0 := by
        have h := congr_arg (algebraMap (𝓞 K0) K0) hg
        simp only [map_sum, map_zsmul, map_pow, map_zero] at h
        convert h using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [b0_apply, Int.cast_smul_eq_zsmul]
        rfl
      have hq := Fintype.linearIndependent_iff.mp b0.linearIndependent (fun j => (g j : ℚ)) hK i
      exact_mod_cast hq)
    (by
      intro v _
      obtain ⟨a, b, c, hv⟩ := ringOfIntegers_mem v
      have hvO : v = a • y0Int ^ 0 + b • y0Int ^ 1 + c • y0Int ^ 2 := by
        apply NumberField.RingOfIntegers.ext
        simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_zsmul, map_pow,
          ← Int.cast_smul_eq_zsmul ℚ, algebraMap_y0Int, pow_zero, pow_one]
        exact hv
      rw [hvO]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private lemma basis0_zero : basis0 0 = 1 := by
  simp [basis0, Module.Basis.mk_apply]

private lemma normForm_basis0 (x : Fin 3 → ℤ) :
    OMA.S_mo_496157.normForm basis0 x = (normQ (x 0) (x 1) (x 2) : ℚ) := by
  unfold OMA.S_mo_496157.normForm
  have hval : ((basis0.equivFun.symm x : 𝓞 K0) : K0) =
      (x 0 : ℚ) • (1 : K0) + (x 1 : ℚ) • y0 + (x 2 : ℚ) • y0 ^ 2 := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp only [basis0, Module.Basis.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      map_add, map_zsmul, map_pow, ← Int.cast_smul_eq_zsmul ℚ, algebraMap_y0Int,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, map_one]
  rw [hval, norm_linear_comb]
  simp only [normQ]
  push_cast
  ring

private lemma normQ_dvd_three (a b c : ℤ) (h : (3 : ℤ) ∣ normQ a b c) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  have h0 : (normQ a b c : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (normQ a b c) 3).mpr h
  unfold normQ at h0
  push_cast at h0
  have hdec : ∀ x y z : ZMod 3,
      x ^ 3 - 7 * x ^ 2 * y + 21 * x ^ 2 * z + 14 * x * y ^ 2 - 77 * x * y * z +
        98 * x * z ^ 2 - 7 * y ^ 3 + 49 * y ^ 2 * z - 98 * y * z ^ 2 + 49 * z ^ 3 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by decide
  have h3 := hdec (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h3.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h3.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h3.2.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) := by
  intro hmain
  let e : ULift K0 ≃ₐ[ℚ] K0 :=
    AlgEquiv.ofRingEquiv (f := (ULift.ringEquiv : ULift K0 ≃+* K0)) fun r => by simp
  haveI : NumberField (ULift K0) :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (ULift K0)).injective
      to_finiteDimensional := Module.Finite.equiv e.symm.toLinearEquiv }
  haveI : IsGalois ℚ K0 := K0_isGalois
  haveI : IsGalois ℚ (ULift K0) := IsGalois.of_algEquiv e.symm
  have hfin : Module.finrank ℚ (ULift K0) = 3 :=
    e.toLinearEquiv.finrank_eq.trans K0_finrank
  let eO_ring : 𝓞 K0 ≃+* 𝓞 (ULift K0) :=
    NumberField.RingOfIntegers.mapRingEquiv e.symm.toRingEquiv
  let eO : 𝓞 K0 ≃ₗ[ℤ] 𝓞 (ULift K0) := eO_ring.toAddEquiv.toIntLinearEquiv
  let basis' : Module.Basis (Fin 3) ℤ (𝓞 (ULift K0)) := basis0.map eO
  have h0 : basis' 0 = 1 := by
    change eO_ring (basis0 0) = 1
    rw [basis0_zero, map_one]
  obtain ⟨a, b, T, hT⟩ := hmain (ULift K0) hfin basis' h0
  let target : Fin 3 → ℤ := ![0, 1, -1]
  let x : Fin 3 → ℤ := T.symm target
  have hTx : T x = target := T.apply_symm_apply target
  have hnorm_eq : OMA.S_mo_496157.normForm basis' x = OMA.S_mo_496157.normForm basis0 x := by
    unfold OMA.S_mo_496157.normForm
    have hcoe : ((basis'.equivFun.symm x : 𝓞 (ULift K0)) : ULift K0) =
        e.symm ((basis0.equivFun.symm x : 𝓞 K0) : K0) := by
      have hmap : basis'.equivFun.symm x = eO (basis0.equivFun.symm x) := by
        simp only [basis', Module.Basis.equivFun_symm_apply, Module.Basis.map_apply, map_sum,
          map_smul]
      rw [hmap]
      rfl
    rw [hcoe]
    convert Algebra.norm_eq_of_algEquiv e.symm ((basis0.equivFun.symm x : 𝓞 K0) : K0)
    · rfl
    · exact Subsingleton.elim _ _
  have hval := hT x
  rw [hnorm_eq, normForm_basis0, hTx] at hval
  have hcubic : OMA.S_mo_496157.cubic a b target = 9 * b * (a ^ 2 - a * b + b ^ 2) := by
    simp [OMA.S_mo_496157.cubic, target]
    ring
  rw [hcubic] at hval
  have hint : normQ (x 0) (x 1) (x 2) = 9 * b * (a ^ 2 - a * b + b ^ 2) := by
    exact_mod_cast hval
  have hdvd : (3 : ℤ) ∣ normQ (x 0) (x 1) (x 2) := by
    rw [hint]
    exact ⟨3 * b * (a ^ 2 - a * b + b ^ 2), by ring⟩
  obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := normQ_dvd_three (x 0) (x 1) (x 2) hdvd
  let z : Fin 3 → ℤ := ![k0, k1, k2]
  have hxz : x = (3 : ℤ) • z := by
    ext i
    fin_cases i
    · simp [z, hk0]
    · simp [z, hk1]
    · simp [z, hk2]
  have hTz : target = (3 : ℤ) • T z := by
    rw [← hTx, hxz, map_smul]
  have h1 : (1 : ℤ) = 3 * T z 1 := by
    have := congr_fun hTz 1
    simpa [target] using this
  omega
