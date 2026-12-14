import OMAStatements.S_mo_53065
import Mathlib

namespace OMA.S_mo_53065_Proof

open Polynomial MvPolynomial

abbrev K := QuadraticAlgebra ℚ (2 : ℚ) 0

private def omegaK : K := ⟨0, 1⟩

private def alphaK : K := ⟨0, -1 / 4⟩

private def conjK : K →+* K where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by
    change (⟨1, -(0 : ℚ)⟩ : K) = ⟨1, 0⟩
    simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

private lemma conjK_conjK (x : K) : conjK (conjK x) = x := by
  ext <;> simp [conjK]

private lemma conjK_injective : Function.Injective conjK :=
  Function.LeftInverse.injective conjK_conjK

private lemma conjK_omegaK : conjK omegaK = -omegaK := by
  ext <;> simp [conjK, omegaK]

private lemma sqrt2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private noncomputable def phiK : K →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1
    simp
  map_mul' x y := by
    have hre : (x * y).re = x.re * y.re + 2 * (x.im * y.im) := by simp; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by simp
    rw [hre, him]
    push_cast
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      simpa [sq] using sqrt2_sq
    linear_combination -(x.im : ℂ) * (y.im : ℂ) * hs
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℚ) : ℂ) + ((x.im + y.im : ℚ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = _
    push_cast
    ring

private lemma phiK_injective : Function.Injective phiK := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hreal : ((x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2 : ℝ) = 0 := by
    have h1 : (((x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2 : ℝ) : ℂ) = 0 := by
      simpa [phiK] using hx
    exact Complex.ofReal_eq_zero.mp h1
  have him : x.im = 0 := by
    by_contra hne
    have himR : (x.im : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsq : Real.sqrt 2 = ((-x.re / x.im : ℚ) : ℝ) := by
      push_cast
      field_simp [himR]
      linarith
    exact irrational_sqrt_two ⟨-x.re / x.im, hsq.symm⟩
  have hre : x.re = 0 := by
    rw [him] at hreal
    simp at hreal
    exact Rat.cast_eq_zero.mp hreal
  ext
  · exact hre
  · exact him

private lemma phiK_algebraMap (q : ℚ) : phiK (algebraMap ℚ K q) = (q : ℂ) := by
  simp [phiK, QuadraticAlgebra.algebraMap_eq]

private lemma eval_map_phiK_ne_zero {r : ℂ} (hr : Transcendental ℚ r)
    {q : Polynomial K} (hq : q ≠ 0) : (q.map phiK).eval r ≠ 0 := by
  intro heval
  let q' : Polynomial K := q.map conjK
  have hqphi : q.map phiK ≠ 0 := by
    intro h0
    apply hq
    exact Polynomial.map_injective phiK phiK_injective (by simpa using h0)
  have hq'ne : q' ≠ 0 := by
    intro h0
    apply hq
    exact Polynomial.map_injective conjK conjK_injective (by simpa [q'] using h0)
  have hq'phi : q'.map phiK ≠ 0 := by
    intro h0
    apply hq'ne
    exact Polynomial.map_injective phiK phiK_injective (by simpa using h0)
  have hprod_ne : q * q' ≠ 0 := by
    intro h0
    have h1 : (q * q').map phiK = 0 := by rw [h0, Polynomial.map_zero]
    rw [Polynomial.map_mul] at h1
    exact mul_ne_zero hqphi hq'phi h1
  have hconj_prod : (q * q').map conjK = q * q' := by
    rw [Polynomial.map_mul, Polynomial.map_map]
    have hcomp : conjK.comp conjK = RingHom.id K := by
      apply RingHom.ext
      intro x
      exact conjK_conjK x
    rw [hcomp, Polynomial.map_id, mul_comm]
  have him_zero : ∀ n, ((q * q').coeff n).im = 0 := by
    intro n
    have hcn : conjK ((q * q').coeff n) = (q * q').coeff n := by
      rw [← Polynomial.coeff_map, hconj_prod]
    have h2 : -((q * q').coeff n).im = ((q * q').coeff n).im := congrArg QuadraticAlgebra.im hcn
    linarith
  let p : Polynomial ℚ := ∑ i ∈ (q * q').support, Polynomial.monomial i ((q * q').coeff i).re
  have hp_map : p.map (algebraMap ℚ K) = q * q' := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · ext
      · simp [QuadraticAlgebra.algebraMap_eq]
      · simp [QuadraticAlgebra.algebraMap_eq, him_zero n]
    · have h0 : (q * q').coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, map_zero]
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hprod_ne
    rw [← hp_map, h0, Polynomial.map_zero]
  have haeval : Polynomial.aeval r p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hmap : p.map (algebraMap ℚ ℂ) = (q * q').map phiK := by
      rw [← hp_map, Polynomial.map_map]
      congr 1
      ext q0
      exact (phiK_algebraMap q0).symm
    rw [hmap, Polynomial.map_mul, Polynomial.eval_mul, heval, zero_mul]
  exact hr ⟨p, hp_ne, haeval⟩

private lemma eval_map_phiK_c_ne_zero {r : ℂ} (hr : Transcendental ℚ r)
    {q : Polynomial K} (hq : q ≠ 0) : (q.map phiK).eval (phiK alphaK * r) ≠ 0 := by
  let q1 : Polynomial K := q.comp (Polynomial.C alphaK * Polynomial.X)
  have hinv : alphaK * (⟨0, -2⟩ : K) = 1 := by
    change alphaK * (⟨0, -2⟩ : K) = ⟨1, 0⟩
    ext
    · simp [alphaK]; norm_num
    · simp [alphaK]
  have hq1_ne : q1 ≠ 0 := by
    intro h0
    have hcomp : q1.comp (Polynomial.C (⟨0, -2⟩ : K) * Polynomial.X) = q := by
      simp only [q1, Polynomial.comp_assoc]
      have h1 : (Polynomial.C alphaK * Polynomial.X).comp
          (Polynomial.C (⟨0, -2⟩ : K) * Polynomial.X) = Polynomial.X := by
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
          ← Polynomial.C_mul, hinv]
      rw [h1, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hq hcomp.symm
  have hev : (q1.map phiK).eval r = (q.map phiK).eval (phiK alphaK * r) := by
    simp [q1, Polynomial.map_comp, Polynomial.eval_comp]
  rw [← hev]
  exact eval_map_phiK_ne_zero hr hq1_ne

private noncomputable def Phi : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) K))
    ![MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.C omegaK * (MvPolynomial.X 0 - MvPolynomial.X 1)]

private noncomputable def evalC (r : ℂ) : MvPolynomial (Fin 2) K →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp phiK)
    ![Polynomial.X - Polynomial.C (phiK alphaK * r), Polynomial.C (phiK alphaK * r)]

private lemma evalC_Phi (r : ℂ) (h : MvPolynomial (Fin 2) ℤ) :
    evalC r (Phi h) =
      MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
        ![Polynomial.X, Polynomial.C ((Real.sqrt 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C r] h := by
  have hhom : (evalC r).comp Phi =
      MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℂ))
        ![Polynomial.X, Polynomial.C ((Real.sqrt 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C r] := by
    apply MvPolynomial.ringHom_ext'
    · ext n
      simp [evalC, Phi]
    · intro i
      fin_cases i
      · simp [evalC, Phi]
      · simp only [RingHom.coe_comp, Function.comp_apply, Fin.mk_one, evalC, Phi,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, map_mul, map_sub,
          MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero]
        have h1 : omegaK * alphaK = ⟨-1 / 2, 0⟩ := by
          ext
          · simp [omegaK, alphaK]; norm_num
          · simp [omegaK, alphaK]
        have hphi_w : phiK omegaK = ((Real.sqrt 2 : ℝ) : ℂ) := by
          simp [phiK, omegaK]
        have h2 : phiK omegaK * (-(2 * (phiK alphaK * r))) = r := by
          calc phiK omegaK * (-(2 * (phiK alphaK * r)))
              = (-(2 * (phiK omegaK * phiK alphaK))) * r := by ring
            _ = (-(2 * phiK (omegaK * alphaK))) * r := by rw [← map_mul]
            _ = r := by
                rw [h1]
                simp [phiK]
                ring
        conv_rhs => rw [← h2]
        rw [hphi_w]
        simp only [map_mul, map_neg, map_ofNat]
        ring
  exact congrArg (fun f => f h) hhom

private noncomputable def toPolyU : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X]

private lemma coeff_coeff_toPolyU (P : MvPolynomial (Fin 2) K) (d e : ℕ) :
    ((toPolyU P).coeff d).coeff e = P.coeff (Finsupp.single 0 d + Finsupp.single 1 e) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext i
      fin_cases i <;> simp
    have hval : toPolyU (MvPolynomial.monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ m 0 := by
      rw [MvPolynomial.monomial_eq, map_mul, toPolyU, MvPolynomial.eval₂Hom_C,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp [map_mul, map_pow]
      ring
    rw [hval, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hd
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with he
      · rw [MvPolynomial.coeff_monomial, if_pos]
        rw [hm, hd, he]
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        apply he
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
        simpa using this.symm
    · rw [Polynomial.coeff_zero, MvPolynomial.coeff_monomial, if_neg]
      intro hEq
      apply hd
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      simpa using this.symm
  | add p q hp hq =>
    simp [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private lemma evalC_eq_comp_toPolyU (r : ℂ) (P : MvPolynomial (Fin 2) K) :
    evalC r P =
      ((toPolyU P).map (Polynomial.eval₂RingHom phiK (phiK alphaK * r))).comp
        (Polynomial.X - Polynomial.C (phiK alphaK * r)) := by
  let evV : Polynomial K →+* ℂ := Polynomial.eval₂RingHom phiK (phiK alphaK * r)
  let rhs : MvPolynomial (Fin 2) K →+* Polynomial ℂ :=
    (Polynomial.compRingHom (Polynomial.X - Polynomial.C (phiK alphaK * r))).comp
      ((Polynomial.mapRingHom evV).comp toPolyU)
  have hhom : evalC r = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext a
      simp [evalC, rhs, toPolyU, evV]
    · intro i
      fin_cases i <;> simp [evalC, rhs, toPolyU, evV]
  exact congrArg (fun f => f P) hhom

private lemma degree_zero_le_natDegree_evalC {r : ℂ} (hr : Transcendental ℚ r)
    (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 ≤ (evalC r P).natDegree := by
  have hcoeff_ne : ((toPolyU P).coeff (m 0)) ≠ 0 := by
    intro h0
    have h1 : ((toPolyU P).coeff (m 0)).coeff (m 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeff_coeff_toPolyU] at h1
    have hmeq : Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m := by
      ext i
      fin_cases i <;> simp
    rw [hmeq] at h1
    exact (MvPolynomial.mem_support_iff.mp hm) h1
  have hm0_le : m 0 ≤ (toPolyU P).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  let evV : Polynomial K →+* ℂ := Polynomial.eval₂RingHom phiK (phiK alphaK * r)
  have hQ_ne : toPolyU P ≠ 0 := by
    intro h0
    exact hcoeff_ne (by rw [h0, Polynomial.coeff_zero])
  have hlead_ne : evV (toPolyU P).leadingCoeff ≠ 0 := by
    have hl : (toPolyU P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    simpa [evV, Polynomial.eval₂_eq_eval_map] using eval_map_phiK_c_ne_zero hr hl
  have hdeg_map : (toPolyU P).natDegree ≤ ((toPolyU P).map evV).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]
    exact hlead_ne
  rw [evalC_eq_comp_toPolyU, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  exact le_trans hm0_le hdeg_map

private lemma map_conjK_Phi (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map conjK (Phi h) = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Phi h) := by
  have hhom : (MvPolynomial.map conjK).comp Phi =
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp Phi := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro n
      simp [Phi]
    · intro i
      fin_cases i
      · simp [Phi, add_comm]
      · simp [Phi, conjK_omegaK]
        ring
  exact congrArg (fun f => f h) hhom

private lemma support_degree_le {r : ℂ} (hr : Transcendental ℚ r) {k : ℕ}
    {h : MvPolynomial (Fin 2) ℤ} (hh : h ∈ OMA.S_mo_53065.M_k r k) :
    (Phi h).totalDegree ≤ 2 * k := by
  have hdeg : (evalC r (Phi h)).natDegree ≤ k := by
    rw [evalC_Phi]
    exact hh
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hm0 : m 0 ≤ k := le_trans (degree_zero_le_natDegree_evalC hr (Phi h) m hm) hdeg
  let m' : Fin 2 →₀ ℕ := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m
  have hm'_mem : m' ∈ (Phi h).support := by
    rw [MvPolynomial.mem_support_iff]
    have hcoeff : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Phi h)).coeff m' =
        (Phi h).coeff m := by
      simpa [m'] using MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
        (Equiv.injective _) (Phi h) m
    rw [← map_conjK_Phi, MvPolynomial.coeff_map] at hcoeff
    intro h0
    have h1 : conjK ((Phi h).coeff m') = 0 := by rw [h0, map_zero]
    rw [hcoeff] at h1
    exact (MvPolynomial.mem_support_iff.mp hm) h1
  have hm'0 : m' 0 ≤ k := le_trans (degree_zero_le_natDegree_evalC hr (Phi h) m' hm'_mem) hdeg
  have hm1 : m 1 = m' 0 := by
    have h1 : m' (Equiv.swap (0 : Fin 2) 1 1) = m 1 :=
      Finsupp.mapDomain_apply (Equiv.injective _) m 1
    simpa using h1.symm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm1]
  omega

private noncomputable def Psi : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C (⟨1 / 2, 0⟩ : K) * MvPolynomial.X 0 +
        MvPolynomial.C (⟨0, 1 / 4⟩ : K) * MvPolynomial.X 1,
      MvPolynomial.C (⟨1 / 2, 0⟩ : K) * MvPolynomial.X 0 -
        MvPolynomial.C (⟨0, 1 / 4⟩ : K) * MvPolynomial.X 1]

private lemma Psi_Phi (h : MvPolynomial (Fin 2) ℤ) :
    Psi (Phi h) = MvPolynomial.map (Int.castRingHom K) h := by
  have hhom : Psi.comp Phi = MvPolynomial.map (Int.castRingHom K) := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro n
      simp [Psi, Phi]
    · intro i
      fin_cases i
      · simp [Psi, Phi]
        rw [← add_mul, ← map_add]
        have hhalf : (⟨2⁻¹, 0⟩ : K) + ⟨2⁻¹, 0⟩ = 1 := by
          change (⟨2⁻¹, 0⟩ : K) + ⟨2⁻¹, 0⟩ = ⟨1, 0⟩
          ext
          · simp; norm_num
          · simp
        rw [hhalf, map_one, one_mul]
      · simp [Psi, Phi]
        rw [← add_mul, ← map_add, ← mul_assoc, ← map_mul]
        have hinv : omegaK * ((⟨0, 4⁻¹⟩ : K) + ⟨0, 4⁻¹⟩) = 1 := by
          change omegaK * ((⟨0, 4⁻¹⟩ : K) + ⟨0, 4⁻¹⟩) = ⟨1, 0⟩
          ext
          · simp [omegaK]; norm_num
          · simp [omegaK]
        rw [hinv, map_one, one_mul]
  exact congrArg (fun f => f h) hhom

private lemma totalDegree_linear_eval₂ (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.eval₂ MvPolynomial.C f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro m hm
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i ∈ Finset.univ, (f i ^ m i).totalDegree
      ≤ ∑ i ∈ Finset.univ, m i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ Finset.univ, m i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hf i)
    _ = m.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

private lemma totalDegree_le_two_mul_k {r : ℂ} (hr : Transcendental ℚ r) {k : ℕ}
    {h : MvPolynomial (Fin 2) ℤ} (hh : h ∈ OMA.S_mo_53065.M_k r k) :
    h.totalDegree ≤ 2 * k := by
  have h1 : h.totalDegree ≤ (MvPolynomial.map (Int.castRingHom K) h).totalDegree := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro m hm
    apply MvPolynomial.le_totalDegree
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    have hre : ((h.coeff m : ℤ) : ℚ) = 0 := by
      have := congrArg QuadraticAlgebra.re h0
      simpa [QuadraticAlgebra.algebraMap_eq] using this
    exact (MvPolynomial.mem_support_iff.mp hm) (Int.cast_eq_zero.mp hre)
  have h2 : (Psi (Phi h)).totalDegree ≤ (Phi h).totalDegree := by
    apply totalDegree_linear_eval₂
    intro i
    fin_cases i
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
  rw [← Psi_Phi] at h1
  exact le_trans h1 (le_trans h2 (support_degree_le hr hh))

end OMA.S_mo_53065_Proof

theorem OMA.solution : type_of% @OMA.S_mo_53065.main := by
  intro r hr k
  let S : Finset (MvPolynomial (Fin 2) ℤ) :=
    (Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1)).image
      (fun p => MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2)
  let N : Submodule ℤ (MvPolynomial (Fin 2) ℤ) := Submodule.span ℤ (S : Set _)
  have hN_fg : N.FG := ⟨S, rfl⟩
  have : IsNoetherian ℤ N := isNoetherian_of_fg_of_noetherian N hN_fg
  let Msub : Submodule ℤ (MvPolynomial (Fin 2) ℤ) := (OMA.S_mo_53065.M_k r k).toIntSubmodule
  have hle : Msub ≤ N := by
    intro h hh
    have hdeg : h.totalDegree ≤ 2 * k := OMA.S_mo_53065_Proof.totalDegree_le_two_mul_k hr hh
    rw [h.as_sum]
    apply Submodule.sum_mem
    intro m hm
    have hm_sum : m 0 + m 1 ≤ 2 * k := by
      have hle_tot : m.sum (fun _ e => e) ≤ 2 * k :=
        le_trans (MvPolynomial.le_totalDegree hm) hdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle_tot
      exact hle_tot
    have hmon : MvPolynomial.monomial m (h.coeff m) =
        (h.coeff m) • (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two, MvPolynomial.smul_eq_C_mul]
    rw [hmon]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hM_fg : Msub.FG := by
    have hcomap : (Msub.comap N.subtype).FG := IsNoetherian.noetherian _
    have hmap : ((Msub.comap N.subtype).map N.subtype).FG := hcomap.map N.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at hmap
  exact (Submodule.fg_iff_addSubgroup_fg Msub).mp hM_fg
