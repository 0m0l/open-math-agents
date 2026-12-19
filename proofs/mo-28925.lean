import OMAStatements.S_mo_28925

open OMA.S_mo_28925 Matrix ComplexOrder
open scoped MatrixOrder

namespace MO28925

variable {n : ℕ}

lemma hs_sq (C : Matrix (Fin n) (Fin n) ℂ) : hs C ^ 2 = (trace (Cᴴ * C)).re := by
  unfold hs
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)]
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

lemma trace_mul_psd {P Y : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (trace (P * Y)).re := by
  have hP0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ P := hP.nonneg
  have hR : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ CFC.sqrt P := CFC.sqrt_nonneg P
  have hRh : (CFC.sqrt P)ᴴ = CFC.sqrt P := hR.isSelfAdjoint
  have hPR : P = CFC.sqrt P * CFC.sqrt P := (CFC.sqrt_mul_sqrt_self P hP0).symm
  have h1 : trace (P * Y) = trace (CFC.sqrt P * Y * (CFC.sqrt P)ᴴ) := by
    rw [hRh]
    conv_lhs => rw [hPR]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.1 (hY.mul_mul_conjTranspose_same _).trace_nonneg).1


lemma trace_nonneg_re {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) : 0 ≤ (trace M).re :=
  (Complex.nonneg_iff.1 hM.trace_nonneg).1

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma pe_posDef {P : Mat n} (hP : P.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (P + (ε : ℂ) • (1 : Mat n)).PosDef := by
  have h1 : (((ε : ℂ)) • (1 : Mat n)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hε)
  exact Matrix.PosDef.posSemidef_add hP h1

lemma XA_bound {A P Pe Pi : Mat n} {ε : ℝ} (hε : 0 < ε) (hP : P.PosSemidef)
    (hPA : P * P = Aᴴ * A) (hPe : Pe = P + (ε : ℂ) • 1) (hPePi : Pe * Pi = 1)
    (hPiPe : Pi * Pe = 1) (hPiH : Piᴴ = Pi) :
    (trace ((A * Pi * Aᴴ) * (A * Pi * Aᴴ))).re ≤ (trace (P * P)).re := by
  have hD : Pe * Pe - P * P = ((2 * ε : ℝ) : ℂ) • P + (((ε : ℝ) : ℂ) * (ε : ℂ)) • (1 : Mat n) := by
    rw [hPe]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    module
  have hDpsd : (Pe * Pe - P * P).PosSemidef := by
    rw [hD]
    refine Matrix.PosSemidef.add (hP.smul ?_) (Matrix.PosSemidef.one.smul ?_)
    · exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * ε)
    · exact_mod_cast (by positivity : (0 : ℝ) ≤ ε * ε)
  have hid : (A * Pi) * (Pe * Pe - P * P) * (A * Pi)ᴴ
      = A * Aᴴ - (A * Pi * Aᴴ) * (A * Pi * Aᴴ) := by
    have e1 : A * Pi * (Pe * Pe) * (Pi * Aᴴ) = A * Aᴴ := by
      calc A * Pi * (Pe * Pe) * (Pi * Aᴴ) = A * (Pi * Pe) * (Pe * Pi) * Aᴴ := by
            simp only [Matrix.mul_assoc]
        _ = A * Aᴴ := by rw [hPiPe, hPePi]; simp
    have e2 : A * Pi * (P * P) * (Pi * Aᴴ) = (A * Pi * Aᴴ) * (A * Pi * Aᴴ) := by
      rw [hPA]; simp only [Matrix.mul_assoc]
    rw [Matrix.conjTranspose_mul, hPiH, Matrix.mul_sub, Matrix.sub_mul, e1, e2]
  have h := trace_nonneg_re (hDpsd.mul_mul_conjTranspose_same (A * Pi))
  rw [hid, trace_sub, Complex.sub_re] at h
  have h2 : trace (A * Aᴴ) = trace (P * P) := by
    rw [trace_mul_comm, hPA]
  rw [h2] at h
  linarith


lemma tr_cs {X Y : Mat n} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    2 * (trace (X * Y)).re ≤ (trace (X * X)).re + (trace (Y * Y)).re := by
  have h := trace_nonneg_re (Matrix.posSemidef_conjTranspose_mul_self (X - Y))
  rw [Matrix.conjTranspose_sub, hX, hY, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub,
    trace_sub, trace_sub, trace_mul_comm Y X] at h
  simp only [Complex.sub_re] at h
  linarith

lemma mix {A B Pe Qe Pi Qi : Mat n} (hPe : Pe.PosSemidef) (hQe : Qe.PosSemidef)
    (hPePi : Pe * Pi = 1) (hPiPe : Pi * Pe = 1) (hQeQi : Qe * Qi = 1) (hQiQe : Qi * Qe = 1)
    (hPiH : Piᴴ = Pi) (hQiH : Qiᴴ = Qi) {α : ℝ} :
    2 * α * (trace (Aᴴ * B)).re ≤ α ^ 2 * (trace (Pe * Qe)).re
      + (trace ((A * Pi * Aᴴ) * (B * Qi * Bᴴ))).re := by
  set V : Mat n := Pi * Aᴴ * B * Qi with hV
  have hVH : Vᴴ = Qi * Bᴴ * A * Pi := by
    rw [hV]; simp only [Matrix.conjTranspose_mul, hPiH, hQiH, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hPVQ : Pe * V * Qe = Aᴴ * B := by
    calc Pe * V * Qe = (Pe * Pi) * Aᴴ * B * (Qi * Qe) := by rw [hV]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * B := by rw [hPePi, hQiQe]; simp
  have hPQV : trace (Pe * Qe * Vᴴ) = star (trace (Aᴴ * B)) := by
    have : Pe * Qe * Vᴴ = Pe * Bᴴ * A * Pi := by
      calc Pe * Qe * Vᴴ = Pe * (Qe * Qi) * Bᴴ * A * Pi := by rw [hVH]; simp only [Matrix.mul_assoc]
        _ = Pe * Bᴴ * A * Pi := by rw [hQeQi]; simp
    rw [this, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc trace (Pe * Bᴴ * A * Pi) = trace (Pi * (Pe * Bᴴ * A)) := trace_mul_comm _ _
      _ = trace ((Pi * Pe) * Bᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = trace (Bᴴ * A) := by rw [hPiPe]; simp
  have hT : trace (Pe * V * Qe * Vᴴ) = trace ((A * Pi * Aᴴ) * (B * Qi * Bᴴ)) := by
    rw [hPVQ, hVH]
    calc trace (Aᴴ * B * (Qi * Bᴴ * A * Pi)) = trace ((Aᴴ * B * Qi * Bᴴ) * (A * Pi)) := by
          simp only [Matrix.mul_assoc]
      _ = trace ((A * Pi) * (Aᴴ * B * Qi * Bᴴ)) := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hM := hQe.mul_mul_conjTranspose_same ((α : ℂ) • (1 : Mat n) - V)
  have h0 := trace_mul_psd hPe hM
  have hexp : Pe * (((α : ℂ) • (1 : Mat n) - V) * Qe * ((α : ℂ) • (1 : Mat n) - V)ᴴ)
      = (((α : ℂ) * (α : ℂ))) • (Pe * Qe) - (α : ℂ) • (Pe * V * Qe)
        - (α : ℂ) • (Pe * Qe * Vᴴ) + Pe * V * Qe * Vᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, Complex.star_def, Complex.conj_ofReal]
    module
  rw [hexp, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, hT, hPVQ, hPQV]
    at h0
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.mul_im, Complex.conj_im,
    mul_zero, zero_mul, sub_zero, add_zero] at h0
  nlinarith [h0]


lemma le_of_forall_eps {F G H : ℝ} (hH : 0 ≤ H) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → F ≤ G + H * ε) :
    F ≤ G := by
  by_contra hc
  push Not at hc
  have hδ : 0 < F - G := by linarith
  set ε : ℝ := min 1 ((F - G) / (2 * (H + 1))) with hεdef
  have hpos : 0 < ε := lt_min one_pos (by positivity)
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ (F - G) / (2 * (H + 1)) := min_le_right _ _
  have h3 : H * ε ≤ H * ((F - G) / (2 * (H + 1))) := mul_le_mul_of_nonneg_left h2 hH
  have h4 : H * ((F - G) / (2 * (H + 1))) < F - G := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have := h ε hpos h1
  linarith

lemma herm_X {A Pi : Mat n} (hPiH : Piᴴ = Pi) : (A * Pi * Aᴴ)ᴴ = A * Pi * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, hPiH, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma core_eps {A B P Q : Mat n} (hP : P.PosSemidef) (hPA : P * P = Aᴴ * A) (hQ : Q.PosSemidef)
    (hQB : Q * Q = Bᴴ * B) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (trace (P * P)).re + (trace (Q * Q)).re + 2 * (trace (Aᴴ * B)).re
      ≤ (1 + Real.sqrt 2) / 2 * ((trace (P * P)).re + (trace (Q * Q)).re
          + 2 * (trace (P * Q)).re)
        + (1 + Real.sqrt 2) * ((trace P).re + (trace Q).re + n) * ε := by
  have hPD := pe_posDef hP hε
  have hQD := pe_posDef hQ hε
  set Pe : Mat n := P + (ε : ℂ) • 1 with hPe
  set Qe : Mat n := Q + (ε : ℂ) • 1 with hQe
  have hPePi : Pe * Pe⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hPD.isUnit)
  have hPiPe : Pe⁻¹ * Pe = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hPD.isUnit)
  have hQeQi : Qe * Qe⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQD.isUnit)
  have hQiQe : Qe⁻¹ * Qe = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hQD.isUnit)
  have hPiH : (Pe⁻¹)ᴴ = Pe⁻¹ := hPD.isHermitian.inv
  have hQiH : (Qe⁻¹)ᴴ = Qe⁻¹ := hQD.isHermitian.inv
  have hα : 0 < 1 + Real.sqrt 2 := by positivity
  have h1 := mix (A := A) (B := B) hPD.posSemidef hQD.posSemidef hPePi hPiPe hQeQi hQiQe hPiH hQiH
    (α := 1 + Real.sqrt 2)
  have h2 := tr_cs (herm_X (A := A) hPiH) (herm_X (A := B) hQiH)
  have h3 := XA_bound (A := A) hε hP hPA hPe hPePi hPiPe hPiH
  have h4 := XA_bound (A := B) hε hQ hQB hQe hQeQi hQiQe hQiH
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hPeQe : trace (Pe * Qe) = trace (P * Q) + (ε : ℂ) * trace P + (ε : ℂ) * trace Q
      + ((ε : ℂ) * ε) * (n : ℂ) := by
    rw [hPe, hQe]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_smul, trace_add, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin]
    ring
  have hse : (trace (Pe * Qe)).re = (trace (P * Q)).re + ε * (trace P).re + ε * (trace Q).re
      + ε * ε * n := by
    rw [hPeQe]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_mul]
  have hτP := trace_nonneg_re hP
  have hτQ := trace_nonneg_re hQ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hse2 : (trace (Pe * Qe)).re ≤ (trace (P * Q)).re + ε * ((trace P).re + (trace Q).re + n) := by
    rw [hse]
    nlinarith [mul_nonneg hn (mul_nonneg hε.le (sub_nonneg.2 hε1))]
  set x := (trace (Aᴴ * B)).re
  set se := (trace (Pe * Qe)).re
  set a := (trace (P * P)).re
  set b := (trace (Q * Q)).re
  set s := (trace (P * Q)).re
  set T := (trace ((A * Pe⁻¹ * Aᴴ) * (B * Qe⁻¹ * Bᴴ))).re
  have hα2 : (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) / 2 - 1) = 1 / 2 := by nlinarith
  have key : 2 * x ≤ (1 + Real.sqrt 2) * se + ((1 + Real.sqrt 2) / 2 - 1) * (a + b) := by
    refine le_of_mul_le_mul_left ?_ hα
    have e : (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) * se + ((1 + Real.sqrt 2) / 2 - 1) * (a + b))
        = (1 + Real.sqrt 2) ^ 2 * se + ((1 + Real.sqrt 2) * ((1 + Real.sqrt 2) / 2 - 1)) * (a + b) := by
      ring
    rw [e, hα2]
    linarith
  have hse3 : (1 + Real.sqrt 2) * se ≤ (1 + Real.sqrt 2) * (s + ε * ((trace P).re + (trace Q).re + n)) :=
    mul_le_mul_of_nonneg_left hse2 hα.le
  nlinarith

lemma main_ineq {A B P Q : Mat n} (hP : P.PosSemidef) (hPA : P * P = Aᴴ * A) (hQ : Q.PosSemidef)
    (hQB : Q * Q = Bᴴ * B) :
    hs (A + B) ^ 2 ≤ (1 + Real.sqrt 2) / 2 * hs (P + Q) ^ 2 := by
  rw [hs_sq, hs_sq]
  have hPh : Pᴴ = P := hP.isHermitian
  have hQh : Qᴴ = Q := hQ.isHermitian
  have e1 : (trace ((A + B)ᴴ * (A + B))).re
      = (trace (P * P)).re + (trace (Q * Q)).re + 2 * (trace (Aᴴ * B)).re := by
    have : trace (Bᴴ * A) = star (trace (Aᴴ * B)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, this,
      hPA, hQB]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have e2 : (trace ((P + Q)ᴴ * (P + Q))).re
      = (trace (P * P)).re + (trace (Q * Q)).re + 2 * (trace (P * Q)).re := by
    rw [Matrix.conjTranspose_add, hPh, hQh, add_mul, mul_add, mul_add, trace_add, trace_add,
      trace_add, trace_mul_comm Q P]
    simp only [Complex.add_re]
    ring
  rw [e1, e2]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_of_forall_eps ?_ fun ε hε hε1 => core_eps hP hPA hQ hQB hε hε1
  have := trace_nonneg_re hP
  have := trace_nonneg_re hQ
  positivity

lemma c0_sq : Real.sqrt (2 * Real.sqrt 2 - 2) ^ 2 = 2 * Real.sqrt 2 - 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact Real.sq_sqrt (by linarith)

lemma upper {A B P Q : Mat n} (hP : P.PosSemidef) (hPA : P * P = Aᴴ * A) (hQ : Q.PosSemidef)
    (hQB : Q * Q = Bᴴ * B) :
    Real.sqrt (2 * Real.sqrt 2 - 2) * hs (A + B) ≤ hs (P + Q) := by
  have h := main_ineq hP hPA hQ hQB
  have hg : 0 ≤ hs (P + Q) := Real.sqrt_nonneg _
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := c0_sq
  by_contra hlt
  push Not at hlt
  have hsq : hs (P + Q) ^ 2 < (Real.sqrt (2 * Real.sqrt 2 - 2) * hs (A + B)) ^ 2 := by
    nlinarith
  rw [mul_pow, hc] at hsq
  have h3 : (2 * Real.sqrt 2 - 2) * ((1 + Real.sqrt 2) / 2 * hs (P + Q) ^ 2) = hs (P + Q) ^ 2 := by
    nlinarith
  have h4 : 0 ≤ 2 * Real.sqrt 2 - 2 := by rw [← hc]; positivity
  nlinarith [mul_le_mul_of_nonneg_left h h4]


lemma hs_cast2 (a b c d : ℝ) :
    hs (!![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] : Mat 2) = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  unfold hs
  congr 1
  simp [Fin.sum_univ_two]
  ring

lemma sharp : ∃ A B P Q : Mat 2, P.PosSemidef ∧ P * P = Aᴴ * A ∧ Q.PosSemidef ∧
    Q * Q = Bᴴ * B ∧ hs (P + Q) = Real.sqrt (2 * Real.sqrt 2 - 2) * hs (A + B) ∧
    0 < hs (A + B) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hc := c0_sq
  have hc0 : 0 ≤ 2 * Real.sqrt 2 - 2 := by linarith
  set t : ℝ := Real.sqrt 2 - 1 with ht
  set c : ℝ := Real.sqrt (2 * Real.sqrt 2 - 2) with hcdef
  have htc : t ^ 2 + c ^ 2 = 1 := by rw [hc, ht]; nlinarith
  have htcC : (t : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast htc
  have hPsd : (!![(1 : ℂ), 0; 0, 0]).PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (![(1 : ℂ), 0])
    convert this using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]
  have hQsd : (!![((t ^ 2 : ℝ) : ℂ), ((t * c : ℝ) : ℂ); ((t * c : ℝ) : ℂ), ((c ^ 2 : ℝ) : ℂ)]).PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (![((t : ℝ) : ℂ), ((c : ℝ) : ℂ)])
    convert this using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, sq, mul_comm]
  have hAB : (!![(1 : ℂ), 0; 0, 0] + !![((t : ℝ) : ℂ), ((c : ℝ) : ℂ); 0, 0] : Mat 2)
      = !![((1 + t : ℝ) : ℂ), ((c : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hPQ : (!![(1 : ℂ), 0; 0, 0] + !![((t ^ 2 : ℝ) : ℂ), ((t * c : ℝ) : ℂ); ((t * c : ℝ) : ℂ), ((c ^ 2 : ℝ) : ℂ)] : Mat 2)
      = !![((1 + t ^ 2 : ℝ) : ℂ), ((t * c : ℝ) : ℂ); ((t * c : ℝ) : ℂ), ((c ^ 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hY : (1 + t) ^ 2 + c ^ 2 + 0 ^ 2 + 0 ^ 2 = 2 * Real.sqrt 2 := by
    rw [ht, hc]; nlinarith
  have hX : (1 + t ^ 2) ^ 2 + (t * c) ^ 2 + (t * c) ^ 2 + (c ^ 2) ^ 2
      = (2 * Real.sqrt 2 - 2) * (2 * Real.sqrt 2) := by
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith
    have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith
    have e : (1 + t ^ 2) ^ 2 + (t * c) ^ 2 + (t * c) ^ 2 + (c ^ 2) ^ 2
        = (1 + t ^ 2) ^ 2 + 2 * t ^ 2 * c ^ 2 + (c ^ 2) ^ 2 := by ring
    rw [e, hc, ht]
    nlinarith
  refine ⟨!![(1 : ℂ), 0; 0, 0], !![((t : ℝ) : ℂ), ((c : ℝ) : ℂ); 0, 0],
    !![(1 : ℂ), 0; 0, 0],
    !![((t ^ 2 : ℝ) : ℂ), ((t * c : ℝ) : ℂ); ((t * c : ℝ) : ℂ), ((c ^ 2 : ℝ) : ℂ)],
    hPsd, ?_, hQsd, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first
      | linear_combination ((t : ℂ) ^ 2) * htcC
      | linear_combination ((t : ℂ) * (c : ℂ)) * htcC
      | linear_combination ((c : ℂ) ^ 2) * htcC
  · rw [hAB, hPQ, hs_cast2, hs_cast2, hX, hY, ← Real.sqrt_mul hc0]
  · rw [hAB, hs_cast2, hY]
    positivity

end MO28925





theorem OMA.solution : type_of% @OMA.S_mo_28925.main := by
  intro c
  constructor
  · intro h
    obtain ⟨A, B, P, Q, hP, hPA, hQ, hQB, heq, hpos⟩ := MO28925.sharp
    have := h 2 A B P Q hP hPA hQ hQB
    rw [heq] at this
    exact le_of_mul_le_mul_right this hpos
  · intro hc n A B P Q hP hPA hQ hQB
    calc c * hs (A + B) ≤ Real.sqrt (2 * Real.sqrt 2 - 2) * hs (A + B) :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ ≤ hs (P + Q) := MO28925.upper hP hPA hQ hQB
