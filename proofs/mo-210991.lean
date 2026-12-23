import OMAStatements.S_mo_210991
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_210991

namespace OMA.P_mo_210991

lemma quatToMat_injective : Function.Injective quatToMat := by
  intro a b h
  have h00 : quatToMat a 0 0 = quatToMat b 0 0 := congr_fun (congr_fun h 0) 0
  have h10 : quatToMat a 1 0 = quatToMat b 1 0 := congr_fun (congr_fun h 1) 0
  simp only [quatToMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00 h10
  have hre : a.re = b.re := by
    have := congr_arg Complex.re h00
    simpa using this
  have himI : a.imI = b.imI := by
    have := congr_arg Complex.im h00
    simpa using this
  have himJ : a.imJ = b.imJ := by
    have := congr_arg Complex.re h10
    simpa using this
  have himK : a.imK = b.imK := by
    have := congr_arg Complex.im h10
    simpa using this
  ext <;> assumption

lemma quatToMat_one : quatToMat 1 = 1 := by
  change quatToMat ⟨1, 0, 0, 0⟩ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatToMat]

lemma quatToMat_mul (a b : Quaternion ℝ) :
    quatToMat (a * b) = quatToMat a * quatToMat b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [quatToMat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    apply Complex.ext <;> simp <;> ring

noncomputable def Z0 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1

noncomputable def Z1 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3

noncomputable def psi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval ![Z0, Z1]

noncomputable def piAlg : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1, 0]

lemma psi_X0 : psi (MvPolynomial.X 0) = Z0 := by
  simp [psi]

lemma psi_X1 : psi (MvPolynomial.X 1) = Z1 := by
  simp [psi]

lemma piAlg_psi (P : MvPolynomial (Fin 2) ℂ) : piAlg (psi P) = P := by
  have hcomp : piAlg.comp psi = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [piAlg, psi, Z0, Z1]
  exact AlgHom.congr_fun hcomp P

lemma psi_injective : Function.Injective psi :=
  Function.LeftInverse.injective piAlg_psi

lemma Z0_isHomogeneous : Z0.IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 4)).add
    (MvPolynomial.isHomogeneous_C_mul_X Complex.I (1 : Fin 4))

lemma Z1_isHomogeneous : Z1.IsHomogeneous 1 := by
  unfold Z1
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4)).add
    (MvPolynomial.isHomogeneous_C_mul_X (-Complex.I) (3 : Fin 4))

lemma psi_isHomogeneous {j : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous j) :
    (psi P).IsHomogeneous j := by
  have hhom : ∀ i : Fin 2, (![Z0, Z1] i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact Z0_isHomogeneous
    · exact Z1_isHomogeneous
  simpa [psi, one_mul] using hP.aeval ![Z0, Z1] hhom

lemma pderiv_zero_psi (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 0 (psi P) = psi (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [psi]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 0 (psi (p * MvPolynomial.X 0)) =
        psi (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))
      simp only [map_mul, psi_X0, Derivation.leibniz, hp, MvPolynomial.pderiv_X_self, smul_eq_mul,
        map_add, map_one]
      have hZ0 : MvPolynomial.pderiv 0 Z0 = 1 := by simp [Z0]
      rw [hZ0]
    · change MvPolynomial.pderiv 0 (psi (p * MvPolynomial.X 1)) =
        psi (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))
      simp only [map_mul, psi_X1, Derivation.leibniz, hp,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, map_add, map_zero]
      have hZ1 : MvPolynomial.pderiv 0 Z1 = 0 := by simp [Z1]
      rw [hZ1]

lemma pderiv_one_psi (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 1 (psi P) = MvPolynomial.C Complex.I * psi (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [psi]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (psi (p * MvPolynomial.X 0)) =
        MvPolynomial.C Complex.I * psi (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))
      simp only [map_mul, psi_X0, Derivation.leibniz, hp, MvPolynomial.pderiv_X_self, smul_eq_mul,
        map_add, map_one]
      have hZ0 : MvPolynomial.pderiv 1 Z0 = MvPolynomial.C Complex.I := by simp [Z0]
      rw [hZ0]
      ring
    · change MvPolynomial.pderiv 1 (psi (p * MvPolynomial.X 1)) =
        MvPolynomial.C Complex.I * psi (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))
      simp only [map_mul, psi_X1, Derivation.leibniz, hp,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, map_add, map_zero]
      have hZ1 : MvPolynomial.pderiv 1 Z1 = 0 := by simp [Z1]
      rw [hZ1]
      ring

lemma pderiv_two_psi (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 2 (psi P) = psi (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [psi]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 2 (psi (p * MvPolynomial.X 0)) =
        psi (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      simp only [map_mul, psi_X0, Derivation.leibniz, hp,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, map_add, map_zero]
      have hZ0 : MvPolynomial.pderiv 2 Z0 = 0 := by simp [Z0]
      rw [hZ0]
    · change MvPolynomial.pderiv 2 (psi (p * MvPolynomial.X 1)) =
        psi (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      simp only [map_mul, psi_X1, Derivation.leibniz, hp, MvPolynomial.pderiv_X_self, smul_eq_mul,
        map_add, map_one]
      have hZ1 : MvPolynomial.pderiv 2 Z1 = 1 := by simp [Z1]
      rw [hZ1]

lemma pderiv_three_psi (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 3 (psi P) = -(MvPolynomial.C Complex.I) * psi (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [psi]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 3 (psi (p * MvPolynomial.X 0)) =
        -(MvPolynomial.C Complex.I) * psi (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      simp only [map_mul, psi_X0, Derivation.leibniz, hp,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, map_add, map_zero]
      have hZ0 : MvPolynomial.pderiv 3 Z0 = 0 := by simp [Z0]
      rw [hZ0]
      ring
    · change MvPolynomial.pderiv 3 (psi (p * MvPolynomial.X 1)) =
        -(MvPolynomial.C Complex.I) * psi (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      simp only [map_mul, psi_X1, Derivation.leibniz, hp, MvPolynomial.pderiv_X_self, smul_eq_mul,
        map_add, map_one]
      have hZ1 : MvPolynomial.pderiv 3 Z1 = -(MvPolynomial.C Complex.I) := by simp [Z1]
      rw [hZ1]
      ring

lemma laplacian_psi (P : MvPolynomial (Fin 2) ℂ) : laplacian (psi P) = 0 := by
  unfold laplacian
  rw [pderiv_zero_psi, pderiv_zero_psi, pderiv_one_psi, MvPolynomial.pderiv_C_mul, pderiv_one_psi,
    pderiv_two_psi, pderiv_two_psi, pderiv_three_psi, ← map_neg, MvPolynomial.pderiv_C_mul,
    pderiv_three_psi, map_neg]
  have hI : MvPolynomial.C Complex.I * MvPolynomial.C Complex.I = (-1 : MvPolynomial (Fin 4) ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  calc
    psi (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) +
        MvPolynomial.C Complex.I *
          (MvPolynomial.C Complex.I * psi (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P))) +
        psi (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
        -MvPolynomial.C Complex.I *
          (-MvPolynomial.C Complex.I * psi (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)))
      = (1 + MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) *
          psi (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) +
        (1 + MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) *
          psi (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by ring
    _ = 0 := by rw [hI]; ring

noncomputable def Phi (j : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j →ₗ[ℂ] HarmonicHomogeneous j where
  toFun P := ⟨psi P.1, psi_isHomogeneous P.2, laplacian_psi P.1⟩
  map_add' P Q := by apply Subtype.ext; exact map_add psi P.1 Q.1
  map_smul' c P := by ext; simp [MvPolynomial.smul_eq_C_mul]

lemma Phi_injective (j : ℕ) : Function.Injective (Phi j) := by
  intro P Q h
  apply Subtype.ext
  apply psi_injective
  exact congr_arg Subtype.val h

lemma actPoly4_psi (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ) :
    actPoly4 g (psi P) = psi (actV g P) := by
  have hcomp : (actPoly4 g).comp psi = psi.comp (actV g) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 4) ℂ) ^ 2 = -1 := by
      rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    fin_cases i
    · change actPoly4 g (psi (MvPolynomial.X 0)) = psi (actV g (MvPolynomial.X 0))
      simp only [psi, actV, actPoly4, Z0, Z1, quatToMat, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_neg,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring_nf
      rw [hI]
      ring
    · change actPoly4 g (psi (MvPolynomial.X 1)) = psi (actV g (MvPolynomial.X 1))
      simp only [psi, actV, actPoly4, Z0, Z1, quatToMat, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_neg,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring_nf
      rw [hI]
      ring
  exact AlgHom.congr_fun hcomp P

noncomputable def mono2 (j : ℕ) (k : Fin (j + 1)) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (j - k.1)

noncomputable def degVec (j : ℕ) (k : Fin (j + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k.1 + Finsupp.single 1 (j - k.1)

lemma mono2_eq_monomial (j : ℕ) (k : Fin (j + 1)) :
    mono2 j k = MvPolynomial.monomial (degVec j k) 1 := by
  simp [mono2, degVec, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]

lemma degVec_injective (j : ℕ) : Function.Injective (degVec j) := by
  intro k l h
  have h0 : (degVec j k) 0 = (degVec j l) 0 := congr_fun (congr_arg DFunLike.coe h) 0
  simp [degVec] at h0
  exact Fin.ext h0

lemma mono2_isHomogeneous (j : ℕ) (k : Fin (j + 1)) : (mono2 j k).IsHomogeneous j := by
  have h0 : (MvPolynomial.X (0 : Fin 2) ^ k.1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous k.1 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow k.1
  have h1 : (MvPolynomial.X (1 : Fin 2) ^ (j - k.1) : MvPolynomial (Fin 2) ℂ).IsHomogeneous (j - k.1) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (j - k.1)
  have hmul := h0.mul h1
  have hadd : k.1 + (j - k.1) = j := Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)
  rwa [hadd] at hmul

noncomputable def homEquiv (j : ℕ) :
    (Fin (j + 1) → ℂ) ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j where
  toFun v := ⟨∑ k : Fin (j + 1), MvPolynomial.C (v k) * mono2 j k, by
    apply Submodule.sum_mem
    intro k _
    exact (mono2_isHomogeneous j k).C_mul (v k)⟩
  map_add' v w := by
    ext
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c v := by
    ext
    simp [Finset.mul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]
  invFun P := fun k => MvPolynomial.coeff (degVec j k) P.1
  left_inv v := by
    ext k
    simp only [mono2_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [degVec_injective j |>.ne hlk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  right_inv P := by
    ext d
    simp only [mono2_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hd : d 0 + d 1 = j
    · let k : Fin (j + 1) := ⟨d 0, by omega⟩
      have hdk : degVec j k = d := by
        ext i
        fin_cases i
        · simp [degVec, k]
        · simp [degVec, k]; omega
      rw [Finset.sum_eq_single k]
      · simp [hdk]
      · intro l _ hlk
        have hne : degVec j l ≠ d := by
          rw [← hdk]
          exact (degVec_injective j).ne hlk
        simp [hne]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    · have hzero_lhs : ∀ k : Fin (j + 1), degVec j k ≠ d := by
        intro k hkd
        have h0 : (degVec j k) 0 = d 0 := congr_fun (congr_arg DFunLike.coe hkd) 0
        have h1 : (degVec j k) 1 = d 1 := congr_fun (congr_arg DFunLike.coe hkd) 1
        simp [degVec] at h0 h1
        omega
      have hsum : ∑ k : Fin (j + 1), (if degVec j k = d then MvPolynomial.coeff (degVec j k) P.1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [hzero_lhs k]
      rw [hsum]
      symm
      by_contra hne
      have hdeg := P.2 hne
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hdeg
      exact hd hdeg

lemma finrank_range_Phi (j : ℕ) : Module.finrank ℂ (LinearMap.range (Phi j)) = j + 1 := by
  let e1 : (Fin (j + 1) → ℂ) ≃ₗ[ℂ] LinearMap.range (Phi j) :=
    (homEquiv j).trans (LinearEquiv.ofInjective (Phi j) (Phi_injective j))
  rw [← e1.finrank_eq, Module.finrank_fin_fun]

noncomputable def gDiag (j : ℕ) : (Quaternion ℝ)ˣ :=
  let θ : ℝ := 1 / ((j : ℝ) + 1)
  let a : Quaternion ℝ := ⟨Real.cos θ, -Real.sin θ, 0, 0⟩
  let b : Quaternion ℝ := ⟨Real.cos θ, Real.sin θ, 0, 0⟩
  { val := a
    inv := b
    val_inv := by
      apply quatToMat_injective
      rw [quatToMat_mul, quatToMat_one]
      ext i k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;> simp [a, b, quatToMat] <;>
        linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ) - Complex.sin (θ : ℂ) ^ 2 * Complex.I_sq
    inv_val := by
      apply quatToMat_injective
      rw [quatToMat_mul, quatToMat_one]
      ext i k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;> simp [a, b, quatToMat] <;>
        linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ) - Complex.sin (θ : ℂ) ^ 2 * Complex.I_sq }

noncomputable def lam (j : ℕ) (k : Fin (j + 1)) : ℂ :=
  Complex.exp ((((2 * (k.1 : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)

lemma actV_gDiag_mono2 (j : ℕ) (k : Fin (j + 1)) :
    actV (gDiag j) (mono2 j k) = MvPolynomial.C (lam j k) * mono2 j k := by
  let θ : ℝ := 1 / ((j : ℝ) + 1)
  have hinv : ((gDiag j)⁻¹ : (Quaternion ℝ)ˣ).val = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := rfl
  have hX0 : actV (gDiag j) (MvPolynomial.X 0) =
      MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * MvPolynomial.X 0 := by
    simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      zero_mul, add_zero, neg_zero, map_zero]
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hX1 : actV (gDiag j) (MvPolynomial.X 1) =
      MvPolynomial.C (Complex.exp (-((θ : ℂ) * Complex.I))) * MvPolynomial.X 1 := by
    simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      zero_mul, sub_zero, map_zero, zero_add]
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    simp [sub_eq_add_neg]
  unfold mono2
  rw [map_mul, map_pow, map_pow, hX0, hX1, mul_pow, mul_pow]
  have hC : (MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) : MvPolynomial (Fin 2) ℂ) ^ k.1 *
      (MvPolynomial.C (Complex.exp (-((θ : ℂ) * Complex.I))) : MvPolynomial (Fin 2) ℂ) ^ (j - k.1) =
      MvPolynomial.C (lam j k) := by
    rw [← map_pow, ← map_pow, ← map_mul]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold lam
    congr 1
    have hkj : ((j - k.1 : ℕ) : ℂ) = (j : ℂ) - (k.1 : ℂ) :=
      Nat.cast_sub (Nat.le_of_lt_succ k.2)
    rw [hkj]
    push_cast [θ]
    ring
  rw [← hC]
  ring

lemma lam_injective (j : ℕ) : Function.Injective (lam j) := by
  intro k l h
  unfold lam at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hdiff : ((k.1 : ℝ) - (l.1 : ℝ)) / ((j : ℝ) + 1) = (n : ℝ) * Real.pi := by
    have h1 : (2 * (k.1 : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) -
        (2 * (l.1 : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) = 2 * ((n : ℝ) * Real.pi) := by
      linarith
    have h2 : (2 * (k.1 : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) -
        (2 * (l.1 : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) = 2 * (((k.1 : ℝ) - (l.1 : ℝ)) / ((j : ℝ) + 1)) := by
      ring
    linarith
  have hk_le : (k.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)
  have hl_le : (l.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ l.2)
  have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hl_nn : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg l.1
  have hlt1 : ((k.1 : ℝ) - (l.1 : ℝ)) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one hpos]
    linarith
  have hgt1 : -1 < ((k.1 : ℝ) - (l.1 : ℝ)) / ((j : ℝ) + 1) := by
    rw [lt_div_iff₀ hpos]
    linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : (n : ℝ) * Real.pi ≤ -2 := by nlinarith
      linarith
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      have : (2 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith
      linarith
  rw [hn0] at hdiff
  simp only [Int.cast_zero, zero_mul, div_eq_zero_iff] at hdiff
  rcases hdiff with hkl | h0
  · have : (k.1 : ℝ) = (l.1 : ℝ) := sub_eq_zero.mp hkl
    exact Fin.ext (Nat.cast_injective this)
  · linarith

lemma actV_C (g : (Quaternion ℝ)ˣ) (c : ℂ) :
    actV g (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [actV]

lemma mono2_mem_of_sum_mem (j : ℕ) (U : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (hT : ∀ P ∈ U, actV (gDiag j) P ∈ U) :
    ∀ (s : Finset (Fin (j + 1))) (c : Fin (j + 1) → ℂ),
      (∑ k ∈ s, MvPolynomial.C (c k) * mono2 j k) ∈ U →
      ∀ k ∈ s, c k ≠ 0 → mono2 j k ∈ U := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ k hk
    simp at hk
  | @insert a s ha ih =>
    intro c hsum k hk hck
    rw [Finset.sum_insert ha] at hsum
    have hQ_mem : actV (gDiag j) (MvPolynomial.C (c a) * mono2 j a +
        ∑ l ∈ s, MvPolynomial.C (c l) * mono2 j l) -
        lam j a • (MvPolynomial.C (c a) * mono2 j a +
        ∑ l ∈ s, MvPolynomial.C (c l) * mono2 j l) ∈ U :=
      U.sub_mem (hT _ hsum) (U.smul_mem (lam j a) hsum)
    have hQ_eq : actV (gDiag j) (MvPolynomial.C (c a) * mono2 j a +
        ∑ l ∈ s, MvPolynomial.C (c l) * mono2 j l) -
        lam j a • (MvPolynomial.C (c a) * mono2 j a +
        ∑ l ∈ s, MvPolynomial.C (c l) * mono2 j l) =
        ∑ l ∈ s, MvPolynomial.C ((lam j l - lam j a) * c l) * mono2 j l := by
      simp only [map_add, map_sum, map_mul, actV_C, actV_gDiag_mono2, MvPolynomial.smul_eq_C_mul,
        mul_add, Finset.mul_sum]
      have ha0 : MvPolynomial.C (c a) * (MvPolynomial.C (lam j a) * mono2 j a) -
          MvPolynomial.C (lam j a) * (MvPolynomial.C (c a) * mono2 j a) = 0 := by ring
      calc
        MvPolynomial.C (c a) * (MvPolynomial.C (lam j a) * mono2 j a) +
            ∑ x ∈ s, MvPolynomial.C (c x) * (MvPolynomial.C (lam j x) * mono2 j x) -
            (MvPolynomial.C (lam j a) * (MvPolynomial.C (c a) * mono2 j a) +
              ∑ x ∈ s, MvPolynomial.C (lam j a) * (MvPolynomial.C (c x) * mono2 j x))
          = (MvPolynomial.C (c a) * (MvPolynomial.C (lam j a) * mono2 j a) -
              MvPolynomial.C (lam j a) * (MvPolynomial.C (c a) * mono2 j a)) +
            ∑ x ∈ s, (MvPolynomial.C (c x) * (MvPolynomial.C (lam j x) * mono2 j x) -
              MvPolynomial.C (lam j a) * (MvPolynomial.C (c x) * mono2 j x)) := by
              rw [Finset.sum_sub_distrib]; ring
        _ = ∑ l ∈ s, MvPolynomial.C (lam j l - lam j a) * MvPolynomial.C (c l) * mono2 j l := by
              rw [ha0, zero_add]
              apply Finset.sum_congr rfl
              intro l _
              simp only [map_sub]
              ring
    rw [hQ_eq] at hQ_mem
    have hs_mem : ∀ l ∈ s, c l ≠ 0 → mono2 j l ∈ U := by
      intro l hl hcl
      apply ih (fun x => (lam j x - lam j a) * c x) hQ_mem l hl
      apply mul_ne_zero
      · exact sub_ne_zero.mpr ((lam_injective j).ne (fun h => ha (h ▸ hl)))
      · exact hcl
    rcases Finset.mem_insert.mp hk with rfl | hks
    · have htail : (∑ l ∈ s, MvPolynomial.C (c l) * mono2 j l) ∈ U := by
        apply Submodule.sum_mem
        intro l hl
        by_cases hcl : c l = 0
        · simp [hcl]
        · rw [← MvPolynomial.smul_eq_C_mul]
          exact U.smul_mem (c l) (hs_mem l hl hcl)
      have hhead : MvPolynomial.C (c k) * mono2 j k ∈ U := by
        have := U.sub_mem hsum htail
        simpa using this
      have hsmul := U.smul_mem (c k)⁻¹ hhead
      rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hck, map_one,
        one_mul] at hsmul
      exact hsmul
    · exact hs_mem k hks hck

noncomputable def gMix : (Quaternion ℝ)ˣ :=
  let a : Quaternion ℝ := ⟨(1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 0⟩
  let b : Quaternion ℝ := ⟨1, 0, 1, 0⟩
  { val := a
    inv := b
    val_inv := by
      apply quatToMat_injective
      rw [quatToMat_mul, quatToMat_one]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [a, b, quatToMat] <;> norm_num
    inv_val := by
      apply quatToMat_injective
      rw [quatToMat_mul, quatToMat_one]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [a, b, quatToMat] <;> norm_num }

lemma actV_gMix_X0 : actV gMix (MvPolynomial.X 0) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
  have hinv : (gMix⁻¹ : (Quaternion ℝ)ˣ).val = ⟨1, 0, 1, 0⟩ := rfl
  simp [actV, hinv, quatToMat, sub_eq_add_neg]

lemma actV_gMix_X1 : actV gMix (MvPolynomial.X 1) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have hinv : (gMix⁻¹ : (Quaternion ℝ)ˣ).val = ⟨1, 0, 1, 0⟩ := rfl
  simp [actV, hinv, quatToMat]

lemma irreducibility_V (j : ℕ) (U : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j)
    (hU_inv : ∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ), P ∈ U → actV g P ∈ U) :
    U = ⊥ ∨ U = MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j := by
  rw [or_iff_not_imp_left]
  intro hU_ne
  have hT : ∀ P ∈ U, actV (gDiag j) P ∈ U := fun P hP => hU_inv (gDiag j) P hP
  obtain ⟨P, hP_mem, hP_ne⟩ : ∃ P ∈ U, P ≠ 0 := by
    by_contra h
    push Not at h
    apply hU_ne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ U.zero_mem⟩
  let c : Fin (j + 1) → ℂ := (homEquiv j).symm ⟨P, hU_le hP_mem⟩
  have hP_eq : ∑ k : Fin (j + 1), MvPolynomial.C (c k) * mono2 j k = P :=
    congr_arg Subtype.val ((homEquiv j).apply_symm_apply ⟨P, hU_le hP_mem⟩)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (j + 1), c k₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hP_ne
    rw [← hP_eq]
    apply Finset.sum_eq_zero
    intro k _
    simp [h k]
  have hmono_k0 : mono2 j k₀ ∈ U :=
    mono2_mem_of_sum_mem j U hT Finset.univ c (hP_eq.symm ▸ hP_mem) k₀ (Finset.mem_univ k₀) hk₀
  have hQ_mem : actV gMix (mono2 j k₀) ∈ U := hU_inv gMix (mono2 j k₀) hmono_k0
  let d : Fin (j + 1) → ℂ := (homEquiv j).symm ⟨actV gMix (mono2 j k₀), hU_le hQ_mem⟩
  have hQ_eq : ∑ k : Fin (j + 1), MvPolynomial.C (d k) * mono2 j k = actV gMix (mono2 j k₀) :=
    congr_arg Subtype.val ((homEquiv j).apply_symm_apply ⟨actV gMix (mono2 j k₀), hU_le hQ_mem⟩)
  have hd_top : d ⟨j, Nat.lt_succ_self j⟩ = 1 := by
    have heval := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) hQ_eq
    have hrhs : MvPolynomial.eval (![1, 0] : Fin 2 → ℂ) (actV gMix (mono2 j k₀)) = 1 := by
      simp [mono2, actV_gMix_X0, actV_gMix_X1]
    have hlhs : MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)
        (∑ k : Fin (j + 1), MvPolynomial.C (d k) * mono2 j k) = d ⟨j, Nat.lt_succ_self j⟩ := by
      rw [map_sum, Finset.sum_eq_single ⟨j, Nat.lt_succ_self j⟩]
      · simp [mono2]
      · intro k _ hk
        have hlt : k.1 < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h => hk (Fin.ext h))
        have hpos : j - k.1 ≠ 0 := by omega
        simp [mono2, zero_pow hpos]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hlhs, hrhs] at heval
    exact heval
  have hX0j : mono2 j ⟨j, Nat.lt_succ_self j⟩ ∈ U :=
    mono2_mem_of_sum_mem j U hT Finset.univ d (hQ_eq.symm ▸ hQ_mem) ⟨j, Nat.lt_succ_self j⟩
      (Finset.mem_univ _) (by rw [hd_top]; exact one_ne_zero)
  have hR_mem : actV gMix (mono2 j ⟨j, Nat.lt_succ_self j⟩) ∈ U := hU_inv gMix _ hX0j
  have hR_eq : actV gMix (mono2 j ⟨j, Nat.lt_succ_self j⟩) =
      ∑ k : Fin (j + 1),
        MvPolynomial.C ((-1 : ℂ) ^ (j - k.1) * (j.choose k.1 : ℂ)) * mono2 j k := by
    have h1 : actV gMix (mono2 j ⟨j, Nat.lt_succ_self j⟩) =
        (MvPolynomial.X 0 + (-MvPolynomial.X 1)) ^ j := by
      simp [mono2, actV_gMix_X0, sub_eq_add_neg]
    rw [h1, add_pow]
    simp only [mono2]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      MvPolynomial.C ((-1 : ℂ) ^ (j - k) * (j.choose k : ℂ)) *
        (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (j - k))) (j + 1)]
    apply Finset.sum_congr rfl
    intro k _
    rw [neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hall : ∀ k : Fin (j + 1), mono2 j k ∈ U := by
    intro k
    apply mono2_mem_of_sum_mem j U hT Finset.univ
      (fun l => (-1 : ℂ) ^ (j - l.1) * (j.choose l.1 : ℂ)) (hR_eq ▸ hR_mem) k (Finset.mem_univ k)
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.2)).ne'
  apply le_antisymm hU_le
  intro Q hQ
  let e : Fin (j + 1) → ℂ := (homEquiv j).symm ⟨Q, hQ⟩
  have hQ_sum : ∑ k : Fin (j + 1), MvPolynomial.C (e k) * mono2 j k = Q :=
    congr_arg Subtype.val ((homEquiv j).apply_symm_apply ⟨Q, hQ⟩)
  rw [← hQ_sum]
  apply Submodule.sum_mem
  intro k _
  rw [← MvPolynomial.smul_eq_C_mul]
  exact U.smul_mem (e k) (hall k)

end OMA.P_mo_210991

theorem OMA.solution : type_of% @OMA.S_mo_210991.main := by
  refine ⟨⟨OMA.P_mo_210991.quatToMat_injective, OMA.P_mo_210991.quatToMat_one,
    OMA.P_mo_210991.quatToMat_mul⟩, ?_⟩
  intro j
  refine ⟨OMA.P_mo_210991.Phi j, OMA.P_mo_210991.Phi_injective j,
    OMA.P_mo_210991.finrank_range_Phi j, ?_, ?_⟩
  · intro g P
    exact OMA.P_mo_210991.actPoly4_psi g P.1
  · intro W hW_le hW_inv
    let U : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := W.comap OMA.P_mo_210991.psi.toLinearMap
    have hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j := by
      intro P hP
      have hmem : OMA.P_mo_210991.psi P ∈ (LinearMap.range (OMA.P_mo_210991.Phi j)).map
          (HarmonicHomogeneous j).subtype := hW_le hP
      rcases hmem with ⟨y, ⟨Q, rfl⟩, hy⟩
      have hPQ : Q.1 = P := OMA.P_mo_210991.psi_injective hy
      exact hPQ ▸ Q.2
    have hU_inv : ∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ), P ∈ U → actV g P ∈ U := by
      intro g P hP
      show OMA.P_mo_210991.psi (actV g P) ∈ W
      rw [← OMA.P_mo_210991.actPoly4_psi]
      exact hW_inv g _ hP
    rcases OMA.P_mo_210991.irreducibility_V j U hU_le hU_inv with hbot | htop
    · left
      ext F
      simp only [Submodule.mem_bot]
      constructor
      · intro hF
        rcases hW_le hF with ⟨y, ⟨Q, rfl⟩, hy⟩
        have hQ : Q.1 ∈ U := by
          show OMA.P_mo_210991.psi Q.1 ∈ W
          exact hy.symm ▸ hF
        rw [hbot, Submodule.mem_bot] at hQ
        rw [← hy]
        change OMA.P_mo_210991.psi Q.1 = 0
        rw [hQ, map_zero]
      · intro hF
        rw [hF]
        exact W.zero_mem
    · right
      apply le_antisymm hW_le
      rintro F ⟨y, ⟨Q, rfl⟩, rfl⟩
      have hQ : Q.1 ∈ U := htop.symm ▸ Q.2
      exact hQ
