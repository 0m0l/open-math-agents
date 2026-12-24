import OMAStatements.S_mo_87805
import Mathlib

open OMA.S_mo_87805 in
theorem OMA.solution : type_of% @OMA.S_mo_87805.main := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hphi_pos : 0 < goldenPhi := by unfold goldenPhi; linarith
  have hphi_inv : goldenPhi⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    unfold goldenPhi; nlinarith [hsq5]
  have hcat_det : catMat.det = 1 := by
    simp [catMat, Matrix.det_fin_two_of]
  have hcat_tr : catMat.trace = 3 := by
    simp [catMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hmul1 : catMat * catMatInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [catMat, catMatInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul2 : catMatInv * catMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [catMat, catMatInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hirr5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  have hsub_det : (catMat - 1).det = -1 := by
    rw [Matrix.det_fin_two]; simp [catMat]
  have hlam :
      1 < lamPlus ∧ 0 < lamMinus ∧ lamMinus < 1 ∧ lamPlus * lamMinus = 1 ∧
      lamPlus + lamMinus = 3 ∧ lamPlus = goldenPhi ^ 2 ∧ lamMinus = (goldenPhi⁻¹) ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold lamPlus; linarith
    · unfold lamMinus; linarith
    · unfold lamMinus; linarith
    · unfold lamPlus lamMinus; nlinarith [hsq5]
    · unfold lamPlus lamMinus; ring
    · unfold lamPlus goldenPhi; nlinarith [hsq5]
    · unfold lamMinus; rw [hphi_inv]; nlinarith [hsq5]
  have hv_plus : catMatR.mulVec vecPlus = lamPlus • vecPlus := by
    ext i; fin_cases i <;>
      simp [catMatR, vecPlus, lamPlus, goldenPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [hsq5]
  have hv_minus : catMatR.mulVec vecMinus = lamMinus • vecMinus := by
    ext i; fin_cases i <;>
      simp [catMatR, vecMinus, lamMinus, hphi_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [hsq5]
  have htorus_eq : ∀ x y : ℝ, (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) →
      ∃ m : ℤ, x - y = m := by
    intro x y h
    have h0 : ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have := congrArg (· - (y : AddCircle (1 : ℝ))) h
      simpa using this
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩
  refine ⟨⟨hcat_det, hcat_tr, hmul1, hmul2⟩, ?_, ?_, ⟨hsub_det, ?_⟩,
    ⟨hlam, hv_plus, hv_minus, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.det_fin_two]; simp [catMatR]; ring
  · set P : Polynomial ℚ := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
    have hdeg : P.natDegree = 2 := by
      have hP : P = Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 1 := by
        dsimp only [P]
        rw [show (3 : Polynomial ℚ) = Polynomial.C 3 by simp [Polynomial.C_ofNat],
            show (1 : Polynomial ℚ) = Polynomial.C 1 by simp]
      rw [hP]
      apply le_antisymm
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp [Polynomial.natDegree_X_pow]
        · exact (Polynomial.natDegree_C_mul_le 3 Polynomial.X).trans (by
            simp [Polynomial.natDegree_X])
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      by_cases ha0 : a.natDegree = 0
      · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          have hna : a ≠ 0 := fun h => by
            rw [h, zero_mul] at hab
            have := congrArg Polynomial.natDegree hab; simp [hdeg] at this
          rw [Polynomial.degree_eq_natDegree hna, ha0]; rfl)
      · by_cases hb0 : b.natDegree = 0
        · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
            have hnb : b ≠ 0 := fun h => by
              rw [h, mul_zero] at hab
              have := congrArg Polynomial.natDegree hab; simp [hdeg] at this
            rw [Polynomial.degree_eq_natDegree hnb, hb0]; rfl)
        · exfalso
          have hna : a ≠ 0 := fun h => by
            rw [h, zero_mul] at hab
            have := congrArg Polynomial.natDegree hab; simp [hdeg] at this
          have hnb : b ≠ 0 := fun h => by
            rw [h, mul_zero] at hab
            have := congrArg Polynomial.natDegree hab; simp [hdeg] at this
          have hsum : a.natDegree + b.natDegree = 2 := by
            rw [← Polynomial.natDegree_mul hna hnb, ← hab, hdeg]
          have ha1 : a.natDegree = 1 := by omega
          have hr : ∃ r : ℚ, a.eval r = 0 := by
            refine ⟨-a.coeff 0 / a.coeff 1, ?_⟩
            have ha_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
            have hc1 : a.coeff 1 ≠ 0 := by
              rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr hna
            have hev := congrArg (Polynomial.eval (-a.coeff 0 / a.coeff 1)) ha_eq
            rw [hev]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            field_simp [hc1]; ring
          rcases hr with ⟨r, hra⟩
          have hrP : r ^ 2 - 3 * r + 1 = 0 := by
            have := congrArg (Polynomial.eval r) hab
            simp [P, hra] at this
            exact this
          have h5q : ((2 * r - 3 : ℚ) : ℝ) ^ 2 = 5 := by
            have hq : (2 * r - 3) ^ 2 = 5 := by linarith
            exact_mod_cast hq
          have h5eq : Real.sqrt 5 = |(2 * r - 3 : ℚ)| := by
            have := Real.sqrt_sq_eq_abs ((2 * r - 3 : ℚ) : ℝ)
            rw [h5q] at this
            simpa using this
          exact hirr5 ⟨|2 * r - 3|, by simpa [Rat.cast_abs] using h5eq.symm⟩
  · intro v
    refine ⟨![v 1, v 0 - v 1], ?_⟩
    have h1 : (catMat - 1).mulVec ![v 1, v 0 - v 1] = v := by
      ext i; fin_cases i <;>
        simp [catMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact h1
  · rw [Fintype.linearIndependent_iff]
    intro f hf
    have h0 := congrFun hf 0
    have h1 := congrFun hf 1
    simp [Fin.sum_univ_two, vecPlus, vecMinus] at h0 h1
    have hdet_ne : goldenPhi + goldenPhi⁻¹ ≠ 0 := by linarith [hphi_pos, inv_pos.mpr hphi_pos]
    have hf0 : f 0 = 0 := by
      have : f 0 * (goldenPhi + goldenPhi⁻¹) = 0 := by linear_combination h0 + goldenPhi⁻¹ * h1
      exact (mul_eq_zero.mp this).resolve_right hdet_ne
    have hf1 : f 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  · refine ⟨?_, ?_, ?_, ?_, map_zero catTorus, ?_⟩
    · refine Continuous.prodMk ?_ ?_
      · exact ((continuous_fst.add continuous_fst).add continuous_snd).congr
          fun ⟨x, y⟩ => by simp [catTorus, two_zsmul]
      · exact continuous_fst.add continuous_snd
    · refine Continuous.prodMk ?_ ?_
      · exact continuous_fst.sub continuous_snd
      · exact (continuous_fst.neg.add (continuous_snd.add continuous_snd)).congr
          fun ⟨x, y⟩ => by simp [catTorusInv, two_zsmul]
    · rintro ⟨x, y⟩
      refine Prod.ext ?_ ?_ <;> simp only [catTorus, catTorusInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        two_zsmul] <;> abel
    · rintro ⟨x, y⟩
      refine Prod.ext ?_ ?_ <;> simp only [catTorus, catTorusInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        two_zsmul] <;> abel
    · intro v
      refine Prod.ext ?_ ?_ <;>
        simp [catTorus, toTorus2, catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, two_zsmul, two_mul]
  · intro p t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_minus, smul_smul, mul_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_plus, smul_smul, mul_comm]
    · intro s1 s2 h
      have h0 := htorus_eq (p 0 + s1 * -goldenPhi⁻¹) (p 0 + s2 * -goldenPhi⁻¹) (congrArg Prod.fst h)
      have h1 := htorus_eq (p 1 + s1 * 1) (p 1 + s2 * 1) (congrArg Prod.snd h)
      rcases h0 with ⟨m0, hm0⟩; rcases h1 with ⟨m1, hm1⟩
      by_contra hne
      have hm1_ne : (m1 : ℝ) ≠ 0 := by
        intro hz; have : s1 = s2 := by linarith
        exact hne this
      have hm1_eq : s1 - s2 = m1 := by linarith
      have hphi_eq : (m1 : ℝ) * goldenPhi⁻¹ = -(m0 : ℝ) := by
        rw [← hm1_eq]; linarith
      have hq : Real.sqrt 5 = ((-2 * (m0 : ℚ) / m1 + 1 : ℚ) : ℝ) := by
        rw [hphi_inv] at hphi_eq
        have hm1q : (m1 : ℝ) ≠ 0 := hm1_ne
        push_cast; field_simp [hm1q]; linarith
      exact hirr5 ⟨-2 * (m0 : ℚ) / m1 + 1, hq.symm⟩
    · intro s1 s2 h
      have h0 := htorus_eq (p 0 + s1 * goldenPhi) (p 0 + s2 * goldenPhi) (congrArg Prod.fst h)
      have h1 := htorus_eq (p 1 + s1 * 1) (p 1 + s2 * 1) (congrArg Prod.snd h)
      rcases h0 with ⟨m0, hm0⟩; rcases h1 with ⟨m1, hm1⟩
      by_contra hne
      have hm1_ne : (m1 : ℝ) ≠ 0 := by
        intro hz; have : s1 = s2 := by linarith
        exact hne this
      have hm1_eq : s1 - s2 = m1 := by linarith
      have hphi_eq : (m1 : ℝ) * goldenPhi = (m0 : ℝ) := by
        rw [← hm1_eq]; linarith
      have hq : Real.sqrt 5 = ((2 * (m0 : ℚ) / m1 - 1 : ℚ) : ℝ) := by
        unfold goldenPhi at hphi_eq
        push_cast; field_simp [hm1_ne]; nlinarith
      exact hirr5 ⟨2 * (m0 : ℚ) / m1 - 1, hq.symm⟩
  · intro v hv
    constructor
    · rintro ⟨c, _, hc⟩
      have h0 : 2 * v 0 + v 1 = c * v 0 := by
        simpa [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      have h1 : v 0 + v 1 = c * v 1 := by
        simpa [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
      have hy : v 1 ≠ 0 := by
        intro hy0; have hx0 : v 0 = 0 := by rw [hy0] at h1; linarith
        apply hv; ext i; fin_cases i <;> assumption
      have hquad : c ^ 2 - 3 * c + 1 = 0 := by
        have hmul : (c ^ 2 - 3 * c + 1) * v 1 = 0 := by
          have : v 0 = (c - 1) * v 1 := by linarith
          rw [this] at h0; linear_combination -h0
        exact (mul_eq_zero.mp hmul).resolve_right hy
      have hc_cases : c = lamPlus ∨ c = lamMinus := by
        have hfac : (c - lamPlus) * (c - lamMinus) = 0 := by
          rw [show (c - lamPlus) * (c - lamMinus) =
                c ^ 2 - (lamPlus + lamMinus) * c + lamPlus * lamMinus by ring,
              hlam.2.2.2.2.1, hlam.2.2.2.1, hquad]
        rcases mul_eq_zero.mp hfac with hp | hm
        · left; linarith
        · right; linarith
      refine ⟨v 1, hy, ?_⟩
      rcases hc_cases with rfl | rfl
      · left; ext i; fin_cases i
        · simp [vecPlus, lamPlus, goldenPhi] at h1 ⊢; linarith
        · simp [vecPlus]
      · right; ext i; fin_cases i
        · simp [vecMinus, lamMinus, hphi_inv] at h1 ⊢; linarith
        · simp [vecMinus]
    · rintro ⟨a, _, rfl | rfl⟩
      · exact ⟨lamPlus, by linarith [hlam.1], by rw [Matrix.mulVec_smul, hv_plus, smul_comm]⟩
      · exact ⟨lamMinus, hlam.2.1, by rw [Matrix.mulVec_smul, hv_minus, smul_comm]⟩
  · intro v hv
    rcases hv with h | h
    · have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i; fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one] <;> linarith
    · have h0 := congrFun h 0; have h1 := congrFun h 1
      simp [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i; fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one] <;> linarith
  · rw [Matrix.det_fin_two]; simp [catMat]
