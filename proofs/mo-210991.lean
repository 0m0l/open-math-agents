import OMAStatements.S_mo_210991
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Proof for `mo-210991`: Embedding `V_j` into Harmonic Homogeneous Polynomials `P_j`

Source: https://mathoverflow.net/questions/210991

We prove that the explicit `ℂ`-algebra homomorphism
`embedAlg : ℂ[X₀, X₁] →ₐ[ℂ] ℂ[x₀, x₁, x₂, x₃]` sending
`X₀ ↦ x₀ + i x₁` and `X₁ ↦ x₂ - i x₃` restricts for every `j : ℕ` to an injective,
`ℍˣ`-equivariant `ℂ`-linear map from `V_j = ℂ[X₀, X₁]_j` into the space `P_j` of
harmonic homogeneous polynomials of degree `j` in four real variables, and that its image
is an irreducible `(j + 1)`-dimensional `ℍˣ`-subrepresentation of `P_j`.
-/

namespace OMA.P_mo_210991

open OMA.S_mo_210991

/-! ### Section 1: Faithfulness and multiplicativity of `quatToMat : ℍ → M₂(ℂ)` -/

private lemma quatToMat_one : quatToMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToMat, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

private lemma qmul_re (a b : Quaternion ℝ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK :=
  Quaternion.re_mul a b

private lemma qmul_imI (a b : Quaternion ℝ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ :=
  Quaternion.imI_mul a b

private lemma qmul_imJ (a b : Quaternion ℝ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI :=
  Quaternion.imJ_mul a b

private lemma qmul_imK (a b : Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re :=
  Quaternion.imK_mul a b

private lemma q_mul_eq_one {x y : Quaternion ℝ}
    (h1 : x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK = 1)
    (h2 : x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ = 0)
    (h3 : x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI = 0)
    (h4 : x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re = 0) :
    x * y = 1 := by
  apply QuaternionAlgebra.ext
  · rw [qmul_re, Quaternion.re_one]; exact h1
  · rw [qmul_imI, Quaternion.imI_one]; exact h2
  · rw [qmul_imJ, Quaternion.imJ_one]; exact h3
  · rw [qmul_imK, Quaternion.imK_one]; exact h4

private lemma quatToMat_mul (a b : Quaternion ℝ) :
    quatToMat (a * b) = quatToMat a * quatToMat b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp [quatToMat, qmul_re, qmul_imI, qmul_imJ, qmul_imK];
     apply Complex.ext <;> simp <;> ring)

private lemma quatToMat_injective : Function.Injective quatToMat := by
  intro a b h
  have h00 : (a.re : ℂ) + (a.imI : ℂ) * Complex.I = (b.re : ℂ) + (b.imI : ℂ) * Complex.I := by
    simpa [quatToMat] using congrFun (congrFun h 0) 0
  have h11 : (a.re : ℂ) - (a.imI : ℂ) * Complex.I = (b.re : ℂ) - (b.imI : ℂ) * Complex.I := by
    simpa [quatToMat] using congrFun (congrFun h 1) 1
  have h01 : -((a.imJ : ℂ) + (a.imK : ℂ) * Complex.I) =
      -((b.imJ : ℂ) + (b.imK : ℂ) * Complex.I) := by
    simpa [quatToMat] using congrFun (congrFun h 0) 1
  have h10 : (a.imJ : ℂ) - (a.imK : ℂ) * Complex.I = (b.imJ : ℂ) - (b.imK : ℂ) * Complex.I := by
    simpa [quatToMat] using congrFun (congrFun h 1) 0
  have h01' : (a.imJ : ℂ) + (a.imK : ℂ) * Complex.I = (b.imJ : ℂ) + (b.imK : ℂ) * Complex.I :=
    neg_inj.mp h01
  have hre : a.re = b.re := by
    apply Complex.ofReal_injective
    have hsum : (2 : ℂ) * (a.re : ℂ) = (2 : ℂ) * (b.re : ℂ) := by
      calc (2 : ℂ) * (a.re : ℂ)
          = ((a.re : ℂ) + (a.imI : ℂ) * Complex.I) + ((a.re : ℂ) - (a.imI : ℂ) * Complex.I) := by ring
        _ = ((b.re : ℂ) + (b.imI : ℂ) * Complex.I) + ((b.re : ℂ) - (b.imI : ℂ) * Complex.I) := by
            rw [h00, h11]
        _ = (2 : ℂ) * (b.re : ℂ) := by ring
    exact mul_left_cancel₀ (two_ne_zero) hsum
  have himI : a.imI = b.imI := by
    apply Complex.ofReal_injective
    have hdiff : ((a.imI : ℂ) * Complex.I) = ((b.imI : ℂ) * Complex.I) := by
      rw [hre] at h00
      exact add_left_cancel h00
    exact mul_right_cancel₀ Complex.I_ne_zero hdiff
  have himJ : a.imJ = b.imJ := by
    apply Complex.ofReal_injective
    have hsum : (2 : ℂ) * (a.imJ : ℂ) = (2 : ℂ) * (b.imJ : ℂ) := by
      calc (2 : ℂ) * (a.imJ : ℂ)
          = ((a.imJ : ℂ) + (a.imK : ℂ) * Complex.I) + ((a.imJ : ℂ) - (a.imK : ℂ) * Complex.I) := by ring
        _ = ((b.imJ : ℂ) + (b.imK : ℂ) * Complex.I) + ((b.imJ : ℂ) - (b.imK : ℂ) * Complex.I) := by
            rw [h01', h10]
        _ = (2 : ℂ) * (b.imJ : ℂ) := by ring
    exact mul_left_cancel₀ (two_ne_zero) hsum
  have himK : a.imK = b.imK := by
    apply Complex.ofReal_injective
    have hdiff : ((a.imK : ℂ) * Complex.I) = ((b.imK : ℂ) * Complex.I) := by
      rw [himJ] at h01'
      exact add_left_cancel h01'
    exact mul_right_cancel₀ Complex.I_ne_zero hdiff
  exact QuaternionAlgebra.ext hre himI himJ himK

/-! ### Section 2: Explicit embedding `embedAlg : ℂ[X₀, X₁] →ₐ[ℂ] ℂ[x₀, x₁, x₂, x₃]` -/

private noncomputable def embedAlg : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
    | ⟨1, _⟩ => MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3

private noncomputable def retractAlg : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => MvPolynomial.X 1
    | ⟨3, _⟩ => 0

private lemma retractAlg_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    retractAlg (embedAlg P) = P := by
  have hcomp : retractAlg.comp embedAlg = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [retractAlg, embedAlg]
  exact AlgHom.congr_fun hcomp P

private lemma embedAlg_injective : Function.Injective embedAlg := by
  intro P Q h
  have := congrArg retractAlg h
  simpa only [retractAlg_embedAlg] using this

private lemma embedAlg_isHomogeneous {j : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsHomogeneous j) : (embedAlg P).IsHomogeneous j := by
  have hg : ∀ i : Fin 2,
      (match i with
        | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
        | ⟨1, _⟩ => MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3 :
          MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 4)).add
        (MvPolynomial.isHomogeneous_C_mul_X Complex.I (1 : Fin 4))
    · exact (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4)).sub
        (MvPolynomial.isHomogeneous_C_mul_X Complex.I (3 : Fin 4))
  simpa [embedAlg, one_mul] using hP.aeval _ hg

private lemma embedAlg_X0 :
    embedAlg (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 := by
  simp [embedAlg]

private lemma embedAlg_X1 :
    embedAlg (MvPolynomial.X 1) =
      MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3 := by
  simp [embedAlg]

private lemma pderiv_zero_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 0 (embedAlg P) = embedAlg (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embedAlg]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 0 (embedAlg (p * MvPolynomial.X 0)) =
          embedAlg (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X0,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
        mul_zero, add_zero, map_one]
    · change MvPolynomial.pderiv 0 (embedAlg (p * MvPolynomial.X 1)) =
          embedAlg (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X1, map_sub,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero, sub_zero, map_zero]

private lemma pderiv_one_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 1 (embedAlg P) =
      MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embedAlg]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (embedAlg (p * MvPolynomial.X 0)) =
          MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X0,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
        zero_add, mul_one, map_one]
      ring
    · change MvPolynomial.pderiv 1 (embedAlg (p * MvPolynomial.X 1)) =
          MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X1, map_sub,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero, sub_zero, map_zero]
      ring

private lemma pderiv_two_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 2 (embedAlg P) = embedAlg (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embedAlg]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 2 (embedAlg (p * MvPolynomial.X 0)) =
          embedAlg (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X0,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, add_zero, map_zero]
    · change MvPolynomial.pderiv 2 (embedAlg (p * MvPolynomial.X 1)) =
          embedAlg (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X1, map_sub,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2),
        mul_zero, sub_zero, map_one]

private lemma pderiv_three_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 3 (embedAlg P) =
      -(MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 1 P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embedAlg]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]; ring
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 3 (embedAlg (p * MvPolynomial.X 0)) =
          -(MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0)))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X0,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 3),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, add_zero, map_zero]
      ring
    · change MvPolynomial.pderiv 3 (embedAlg (p * MvPolynomial.X 1)) =
          -(MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1)))
      simp only [map_mul, MvPolynomial.pderiv_mul, hp, map_add, embedAlg_X1, map_sub,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_C_mul, zero_mul, zero_add, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 3),
        zero_sub, mul_one, map_one]
      ring

private lemma laplacian_embedAlg (P : MvPolynomial (Fin 2) ℂ) :
    laplacian (embedAlg P) = 0 := by
  have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 4) ℂ) * MvPolynomial.C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [laplacian, pderiv_zero_embedAlg, pderiv_one_embedAlg, pderiv_two_embedAlg,
    pderiv_three_embedAlg, MvPolynomial.pderiv_C_mul, map_neg]
  calc
    embedAlg (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) +
        MvPolynomial.C Complex.I *
          (MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P))) +
        embedAlg (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
        -(MvPolynomial.C Complex.I *
          -(MvPolynomial.C Complex.I * embedAlg (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))))
        = (1 + MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) *
            embedAlg (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) +
          (1 + MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) *
            embedAlg (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by ring
    _ = 0 := by rw [hI2]; ring

private lemma actPoly4_embedAlg (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ) :
    actPoly4 g (embedAlg P) = embedAlg (actV g P) := by
  have hcomp : (actPoly4 g).comp embedAlg = embedAlg.comp (actV g) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 4) ℂ) ^ 2 = -1 := by
      rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hC : ∀ c : ℂ, embedAlg (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
      simp [embedAlg]
    fin_cases i
    · change actPoly4 g (embedAlg (MvPolynomial.X 0)) = embedAlg (actV g (MvPolynomial.X 0))
      simp only [embedAlg_X0, embedAlg_X1, hC, actPoly4, actV, quatToMat, MvPolynomial.aeval_X,
        map_add, map_sub, map_mul, map_neg, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).re = r0
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imI = r1
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imJ = r2
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imK = r3
      rw [← sub_eq_zero]
      ring_nf
      try simp only [hI2, Complex.I_sq, map_neg, map_one]
      ring
    · change actPoly4 g (embedAlg (MvPolynomial.X 1)) = embedAlg (actV g (MvPolynomial.X 1))
      simp only [embedAlg_X0, embedAlg_X1, hC, actPoly4, actV, quatToMat, MvPolynomial.aeval_X,
        map_add, map_sub, map_mul, map_neg, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).re = r0
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imI = r1
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imJ = r2
      generalize ((g⁻¹ : (Quaternion ℝ)ˣ).val).imK = r3
      rw [← sub_eq_zero]
      ring_nf
      try simp only [hI2, Complex.I_sq, map_neg, map_one]
      ring
  exact AlgHom.congr_fun hcomp P

/-! ### Section 3: Monomial basis and dimension `j + 1` of `V_j` -/

private noncomputable def monomExp (j : ℕ) (k : Fin (j + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (j - k.1) + Finsupp.single 1 k.1

private noncomputable def monom (j : ℕ) (k : Fin (j + 1)) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ (j - k.1) * MvPolynomial.X 1 ^ k.1

private lemma monom_eq_monomial (j : ℕ) (k : Fin (j + 1)) :
    monom j k = MvPolynomial.monomial (monomExp j k) (1 : ℂ) := by
  simp only [monom, monomExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]

private lemma monom_mem (j : ℕ) (k : Fin (j + 1)) :
    monom j k ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h1 := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (j - k.1)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) k.1)
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] at h1

private lemma monomExp_apply_zero (j : ℕ) (k : Fin (j + 1)) :
    monomExp j k 0 = j - k.1 := by
  simp [monomExp]

private lemma monomExp_apply_one (j : ℕ) (k : Fin (j + 1)) :
    monomExp j k 1 = k.1 := by
  simp [monomExp]

private lemma monomExp_injective (j : ℕ) : Function.Injective (monomExp j) := by
  intro k₁ k₂ h
  have h1 : monomExp j k₁ 1 = monomExp j k₂ 1 := congrFun (congrArg DFunLike.coe h) 1
  simp only [monomExp_apply_one] at h1
  exact Fin.ext h1

private lemma coeff_monom (j : ℕ) (k₁ k₂ : Fin (j + 1)) :
    MvPolynomial.coeff (monomExp j k₁) (monom j k₂) = if k₂ = k₁ then 1 else 0 := by
  rw [monom_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : k₂ = k₁
  · subst h; simp
  · have hne : monomExp j k₂ ≠ monomExp j k₁ := fun heq => h (monomExp_injective j heq)
    simp [h, hne]

private lemma fin2_finsupp_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma homogeneous_eq_sum {j : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsHomogeneous j) :
    P = ∑ k : Fin (j + 1), P.coeff (monomExp j k) • monom j k := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d 0 + d 1 = j
  · let k₀ : Fin (j + 1) := ⟨d 1, Nat.lt_succ_of_le (by omega)⟩
    have hd_eq : d = monomExp j k₀ := by
      ext i
      fin_cases i
      · change d 0 = monomExp j k₀ 0
        rw [monomExp_apply_zero]; dsimp [k₀]; omega
      · change d 1 = monomExp j k₀ 1
        rw [monomExp_apply_one]
    rw [hd_eq]
    have hterm : ∀ k : Fin (j + 1),
        MvPolynomial.coeff (monomExp j k₀) (P.coeff (monomExp j k) • monom j k) =
          if k = k₀ then P.coeff (monomExp j k₀) else 0 := by
      intro k
      rw [MvPolynomial.coeff_smul, coeff_monom]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hdeg : d.degree ≠ j := by rw [fin2_finsupp_degree]; exact hd
    rw [hP.coeff_eq_zero hdeg]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [MvPolynomial.coeff_smul, monom_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : monomExp j k ≠ d := by
      intro heq
      apply hd
      rw [← heq, monomExp_apply_zero, monomExp_apply_one]
      exact Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    simp [hne]

private noncomputable def monomSub (j : ℕ) (k : Fin (j + 1)) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j :=
  ⟨monom j k, monom_mem j k⟩

private lemma monomSub_linearIndependent (j : ℕ) : LinearIndependent ℂ (monomSub j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hval : (∑ k ∈ s, g k • monom j k) = 0 := by
    have := congrArg Subtype.val hg
    simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
      monomSub] using this
  have hc := congrArg (MvPolynomial.coeff (monomExp j i)) hval
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
  have hterm : ∀ k ∈ s,
      MvPolynomial.coeff (monomExp j i) (g k • monom j k) = if k = i then g i else 0 := by
    intro k _
    rw [MvPolynomial.coeff_smul, coeff_monom]
    split_ifs with hk
    · subst hk; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hi] at hc
  exact hc

private lemma monomSub_span_top (j : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (monomSub j)) := by
  intro P _
  have hP : P = ∑ k : Fin (j + 1), P.1.coeff (monomExp j k) • monomSub j k := by
    apply Subtype.ext
    simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, monomSub] using
      homogeneous_eq_sum P.2
  rw [hP]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma finrank_V (j : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j) = j + 1 := by
  let b : Module.Basis (Fin (j + 1)) ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j) :=
    Module.Basis.mk (monomSub_linearIndependent j) (monomSub_span_top j)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-! ### Section 4: Irreducibility of `V_j` under `actV` -/

private noncomputable def rotQuat (θ : ℝ) : (Quaternion ℝ)ˣ where
  val := (⟨Real.cos θ, Real.sin θ, 0, 0⟩ : Quaternion ℝ)
  inv := (⟨Real.cos θ, -Real.sin θ, 0, 0⟩ : Quaternion ℝ)
  val_inv := q_mul_eq_one
    (by dsimp; have h := Real.sin_sq_add_cos_sq θ; nlinarith)
    (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)
  inv_val := q_mul_eq_one
    (by dsimp; have h := Real.sin_sq_add_cos_sq θ; nlinarith)
    (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)

private noncomputable def rotEig (j : ℕ) (θ : ℝ) (k : Fin (j + 1)) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) ^ (j - k.1) * Complex.exp ((θ : ℂ) * Complex.I) ^ k.1

private lemma actV_rotQuat_monom (j : ℕ) (θ : ℝ) (k : Fin (j + 1)) :
    actV (rotQuat θ) (monom j k) = rotEig j θ k • monom j k := by
  have hinv : ((rotQuat θ)⁻¹ : (Quaternion ℝ)ˣ).val = ⟨Real.cos θ, -Real.sin θ, 0, 0⟩ := rfl
  have h0 : actV (rotQuat θ) (MvPolynomial.X 0) =
      MvPolynomial.C (Complex.exp (-(θ : ℂ) * Complex.I)) * MvPolynomial.X 0 := by
    simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.ofReal_zero,
      Complex.ofReal_neg, zero_mul, add_zero, neg_zero, map_zero]
    apply congrArg (· * MvPolynomial.X 0)
    apply congrArg MvPolynomial.C
    rw [neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  have h1 : actV (rotQuat θ) (MvPolynomial.X 1) =
      MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * MvPolynomial.X 1 := by
    simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.ofReal_zero,
      Complex.ofReal_neg, zero_mul, sub_zero, map_zero, zero_add]
    apply congrArg (· * MvPolynomial.X 1)
    apply congrArg MvPolynomial.C
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [monom, map_mul, map_pow, map_pow, h0, h1, mul_pow, mul_pow,
    MvPolynomial.smul_eq_C_mul, rotEig, map_mul, map_pow, map_pow]
  ring

private lemma coeff_actV_rotQuat {j : ℕ} (θ : ℝ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsHomogeneous j) (k : Fin (j + 1)) :
    MvPolynomial.coeff (monomExp j k) (actV (rotQuat θ) P) =
      rotEig j θ k * P.coeff (monomExp j k) := by
  conv_lhs => rw [homogeneous_eq_sum hP]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m : Fin (j + 1),
      MvPolynomial.coeff (monomExp j k) (actV (rotQuat θ) (P.coeff (monomExp j m) • monom j m)) =
        if m = k then rotEig j θ k * P.coeff (monomExp j k) else 0 := by
    intro m
    rw [map_smul, actV_rotQuat_monom, smul_comm, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      coeff_monom]
    split_ifs with hm
    · subst hm; simp [smul_eq_mul, mul_comm]
    · simp
  rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]

private lemma rotEig_ne_zero (j : ℕ) (θ : ℝ) (k : Fin (j + 1)) :
    rotEig j θ k ≠ 0 := by
  unfold rotEig
  exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.exp_ne_zero _))

private lemma exists_rotEig_ne {j : ℕ} {k₁ k₂ : Fin (j + 1)} (hne : k₁ ≠ k₂) :
    ∃ θ : ℝ, rotEig j θ k₁ ≠ rotEig j θ k₂ := by
  have hne_val : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · let m : ℕ := k₂.1 - k₁.1
    let θ : ℝ := Real.pi / (2 * (m : ℝ))
    refine ⟨θ, ?_⟩
    have hrel : rotEig j θ k₂ = -rotEig j θ k₁ := by
      have hk1 : j - k₁.1 = (j - k₂.1) + m := by omega
      have hk2 : k₂.1 = k₁.1 + m := by omega
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ m *
          (Complex.exp (-(θ : ℂ) * Complex.I) ^ m)⁻¹ = -1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
        have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) + -((m : ℂ) * (-(θ : ℂ) * Complex.I)) =
            (Real.pi : ℂ) * Complex.I := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hlt).ne'
          simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          field_simp [hm0]
          ring
        rw [harg, Complex.exp_pi_mul_I]
      have hmul : rotEig j θ k₂ =
          (Complex.exp ((θ : ℂ) * Complex.I) ^ m *
            (Complex.exp (-(θ : ℂ) * Complex.I) ^ m)⁻¹) * rotEig j θ k₁ := by
        unfold rotEig
        rw [hk1, hk2, pow_add, pow_add]
        have hne0 : Complex.exp (-(θ : ℂ) * Complex.I) ^ m ≠ 0 :=
          pow_ne_zero _ (Complex.exp_ne_zero _)
        field_simp [hne0]
      rw [hmul, hexp, neg_one_mul]
    intro heq
    rw [← heq] at hrel
    have h2 : (2 : ℂ) * rotEig j θ k₁ = 0 := by
      calc (2 : ℂ) * rotEig j θ k₁ = rotEig j θ k₁ + rotEig j θ k₁ := by ring
        _ = rotEig j θ k₁ + -rotEig j θ k₁ := by nth_rw 2 [hrel]
        _ = 0 := add_neg_cancel _
    exact rotEig_ne_zero j θ k₁ ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  · let m : ℕ := k₁.1 - k₂.1
    let θ : ℝ := Real.pi / (2 * (m : ℝ))
    refine ⟨θ, ?_⟩
    have hrel : rotEig j θ k₁ = -rotEig j θ k₂ := by
      have hk2 : j - k₂.1 = (j - k₁.1) + m := by omega
      have hk1 : k₁.1 = k₂.1 + m := by omega
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ m *
          (Complex.exp (-(θ : ℂ) * Complex.I) ^ m)⁻¹ = -1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
        have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) + -((m : ℂ) * (-(θ : ℂ) * Complex.I)) =
            (Real.pi : ℂ) * Complex.I := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hgt).ne'
          simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          field_simp [hm0]
          ring
        rw [harg, Complex.exp_pi_mul_I]
      have hmul : rotEig j θ k₁ =
          (Complex.exp ((θ : ℂ) * Complex.I) ^ m *
            (Complex.exp (-(θ : ℂ) * Complex.I) ^ m)⁻¹) * rotEig j θ k₂ := by
        unfold rotEig
        rw [hk2, hk1, pow_add, pow_add]
        have hne0 : Complex.exp (-(θ : ℂ) * Complex.I) ^ m ≠ 0 :=
          pow_ne_zero _ (Complex.exp_ne_zero _)
        field_simp [hne0]
      rw [hmul, hexp, neg_one_mul]
    intro heq
    rw [← heq] at hrel
    have h2 : (2 : ℂ) * rotEig j θ k₁ = 0 := by
      calc (2 : ℂ) * rotEig j θ k₁ = rotEig j θ k₁ + rotEig j θ k₁ := by ring
        _ = rotEig j θ k₁ + -rotEig j θ k₁ := by nth_rw 2 [hrel]
        _ = 0 := add_neg_cancel _
    exact rotEig_ne_zero j θ k₁ ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

private lemma monom_mem_of_coeff_ne_zero {j : ℕ}
    {U : Submodule ℂ (MvPolynomial (Fin 2) ℂ)}
    (hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j)
    (hU_inv : ∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ), P ∈ U → actV g P ∈ U) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      P ∈ U →
      (Finset.univ.filter fun k : Fin (j + 1) => P.coeff (monomExp j k) ≠ 0).card ≤ n →
      ∀ k : Fin (j + 1), P.coeff (monomExp j k) ≠ 0 → monom j k ∈ U := by
  classical
  intro n
  induction n with
  | zero =>
    intro P _ hcard k hk
    have hmem : k ∈ Finset.univ.filter fun m : Fin (j + 1) => P.coeff (monomExp j m) ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hpos : 0 < (Finset.univ.filter fun m : Fin (j + 1) => P.coeff (monomExp j m) ≠ 0).card :=
      Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  | succ n ih =>
    intro P hP hcard k hk
    let S := Finset.univ.filter fun m : Fin (j + 1) => P.coeff (monomExp j m) ≠ 0
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    by_cases h1 : S.card ≤ 1
    · have hS_eq : S = {k} := by
        have hle : ∀ a ∈ S, ∀ b ∈ S, a = b := fun a ha b hb => Finset.card_le_one.mp h1 a ha b hb
        ext m
        simp only [Finset.mem_singleton]
        exact ⟨fun hm => hle m hm k hkS, fun hm => hm ▸ hkS⟩
      have hP_eq : P = P.coeff (monomExp j k) • monom j k := by
        conv_lhs => rw [homogeneous_eq_sum (hU_le hP)]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [hS_eq, Finset.sum_singleton]
        · intro m _ hm
          have h0 : P.coeff (monomExp j m) = 0 := by
            by_contra hne
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
          rw [h0, zero_smul]
      have hsmul : (P.coeff (monomExp j k))⁻¹ • (P.coeff (monomExp j k) • monom j k) ∈ U := by
        rw [← hP_eq]
        exact U.smul_mem _ hP
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at hsmul
      exact hsmul
    · have hgt1 : 1 < S.card := Nat.lt_of_not_ge h1
      obtain ⟨k', hk'S, hk'ne⟩ : ∃ k' ∈ S, k' ≠ k := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        by_cases hak : a = k
        · exact ⟨b, hb, hak ▸ hab.symm⟩
        · exact ⟨a, ha, hak⟩
      obtain ⟨θ, hθ⟩ := exists_rotEig_ne hk'ne
      let Q : MvPolynomial (Fin 2) ℂ := actV (rotQuat θ) P - rotEig j θ k' • P
      have hQ_mem : Q ∈ U := U.sub_mem (hU_inv (rotQuat θ) P hP) (U.smul_mem _ hP)
      have hQ_coeff : ∀ m : Fin (j + 1),
          Q.coeff (monomExp j m) = (rotEig j θ m - rotEig j θ k') * P.coeff (monomExp j m) := by
        intro m
        simp only [Q, MvPolynomial.coeff_sub, coeff_actV_rotQuat θ (hU_le hP), MvPolynomial.coeff_smul,
          smul_eq_mul]
        ring
      have hQ_k : Q.coeff (monomExp j k) ≠ 0 := by
        rw [hQ_coeff]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hθ)) hk
      have hSQ_sub : (Finset.univ.filter fun m : Fin (j + 1) => Q.coeff (monomExp j m) ≠ 0) ⊆
          S.erase k' := by
        intro m hm
        have hmQ : Q.coeff (monomExp j m) ≠ 0 := (Finset.mem_filter.mp hm).2
        rw [hQ_coeff] at hmQ
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ m, right_ne_zero_of_mul hmQ⟩⟩
        intro hmk'
        subst hmk'
        exact hmQ (by simp)
      have hSQ_card : (Finset.univ.filter fun m : Fin (j + 1) => Q.coeff (monomExp j m) ≠ 0).card ≤ n := by
        have hle1 := Finset.card_le_card hSQ_sub
        have hS_le : S.card ≤ n + 1 := hcard
        rw [Finset.card_erase_of_mem hk'S] at hle1
        omega
      exact ih Q hQ_mem hSQ_card k hQ_k

private noncomputable def mixQuat : (Quaternion ℝ)ˣ where
  val := (⟨1, 0, 1, 0⟩ : Quaternion ℝ)
  inv := (⟨(1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 0⟩ : Quaternion ℝ)
  val_inv := q_mul_eq_one
    (by dsimp; norm_num) (by dsimp; norm_num) (by dsimp; norm_num) (by dsimp; norm_num)
  inv_val := q_mul_eq_one
    (by dsimp; norm_num) (by dsimp; norm_num) (by dsimp; norm_num) (by dsimp; norm_num)

private lemma actV_mixQuat_X0 :
    actV mixQuat (MvPolynomial.X 0) =
      MvPolynomial.C ((1 / 2 : ℝ) : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have hinv : (mixQuat⁻¹ : (Quaternion ℝ)ˣ).val = ⟨(1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 0⟩ := rfl
  simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.ofReal_zero,
    Complex.ofReal_neg, zero_mul, add_zero, neg_neg]
  ring

private lemma actV_mixQuat_X1 :
    actV mixQuat (MvPolynomial.X 1) =
      MvPolynomial.C ((1 / 2 : ℝ) : ℂ) * (-MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have hinv : (mixQuat⁻¹ : (Quaternion ℝ)ˣ).val = ⟨(1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 0⟩ := rfl
  simp only [actV, hinv, quatToMat, MvPolynomial.aeval_X, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.ofReal_zero,
    Complex.ofReal_neg, zero_mul, sub_zero, map_neg]
  ring

private lemma eval_one_zero_eq_coeff_zero {j : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsHomogeneous j) :
    MvPolynomial.eval ![1, 0] P = P.coeff (monomExp j 0) := by
  conv_lhs => rw [homogeneous_eq_sum hP]
  rw [map_sum]
  have hterm : ∀ k : Fin (j + 1),
      MvPolynomial.eval ![1, 0] (P.coeff (monomExp j k) • monom j k) =
        if k = 0 then P.coeff (monomExp j 0) else 0 := by
    intro k
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    simp only [monom, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      simp [hk, zero_pow hk0]
  simp [hterm]

private lemma actV_irreducible (j : ℕ)
    (U : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j)
    (hU_inv : ∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ), P ∈ U → actV g P ∈ U) :
    U = ⊥ ∨ U = MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j := by
  classical
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm hU_le
    have hex : ∃ P ∈ U, P ≠ 0 := by
      by_contra hall
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro P hP
      by_contra hne
      exact hall ⟨P, hP, hne⟩
    obtain ⟨P, hP_mem, hP_ne⟩ := hex
    have hex_k : ∃ k : Fin (j + 1), P.coeff (monomExp j k) ≠ 0 := by
      by_contra hall
      apply hP_ne
      rw [homogeneous_eq_sum (hU_le hP_mem)]
      apply Finset.sum_eq_zero
      intro k _
      have hk0 : P.coeff (monomExp j k) = 0 := by
        by_contra hne
        exact hall ⟨k, hne⟩
      rw [hk0, zero_smul]
    obtain ⟨k₀, hk₀⟩ := hex_k
    have hmon_k0 : monom j k₀ ∈ U :=
      monom_mem_of_coeff_ne_zero hU_le hU_inv (j + 1) P hP_mem
        ((Finset.card_le_univ _).trans (by simp)) k₀ hk₀
    let Q := actV mixQuat (monom j k₀)
    have hQ_mem : Q ∈ U := hU_inv mixQuat (monom j k₀) hmon_k0
    have hQ_c0 : Q.coeff (monomExp j 0) ≠ 0 := by
      rw [← eval_one_zero_eq_coeff_zero (hU_le hQ_mem)]
      simp only [Q, monom, map_mul, map_pow, actV_mixQuat_X0, actV_mixQuat_X1,
        map_add, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
      exact mul_ne_zero
        (pow_ne_zero _ (mul_ne_zero hhalf (by norm_num)))
        (pow_ne_zero _ (mul_ne_zero hhalf (by norm_num)))
    have hmon_0 : monom j 0 ∈ U :=
      monom_mem_of_coeff_ne_zero hU_le hU_inv (j + 1) Q hQ_mem
        ((Finset.card_le_univ _).trans (by simp)) 0 hQ_c0
    let R := actV mixQuat (monom j 0)
    have hR_mem : R ∈ U := hU_inv mixQuat _ hmon_0
    have hR_eq : R = ∑ m : Fin (j + 1),
        (((1 / 2 : ℝ) : ℂ) ^ j * (j.choose m.1 : ℂ)) • monom j m := by
      have h1 : R = MvPolynomial.C (((1 / 2 : ℝ) : ℂ) ^ j) *
          (MvPolynomial.X 1 + MvPolynomial.X 0) ^ j := by
        have hm0 : monom j 0 = MvPolynomial.X 0 ^ j := by
          simp [monom]
        rw [show R = actV mixQuat (monom j 0) from rfl, hm0, map_pow, actV_mixQuat_X0,
          mul_pow, ← map_pow, add_comm (MvPolynomial.X 0) (MvPolynomial.X 1)]
      rw [h1, add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_natCast, monom]
      ring
    have hall_mon : ∀ m : Fin (j + 1), monom j m ∈ U := by
      intro m
      have hRm : R.coeff (monomExp j m) ≠ 0 := by
        rw [hR_eq, MvPolynomial.coeff_sum]
        have hterm : ∀ k : Fin (j + 1),
            MvPolynomial.coeff (monomExp j m)
              ((((1 / 2 : ℝ) : ℂ) ^ j * (j.choose k.1 : ℂ)) • monom j k) =
              if k = m then ((1 / 2 : ℝ) : ℂ) ^ j * (j.choose m.1 : ℂ) else 0 := by
          intro k
          rw [MvPolynomial.coeff_smul, coeff_monom]
          split_ifs with hk
          · subst hk; simp
          · simp
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq', if_pos (Finset.mem_univ m)]
        have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
        have hch : (j.choose m.1 : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ m.2)).ne'
        exact mul_ne_zero (pow_ne_zero _ hhalf) hch
      exact monom_mem_of_coeff_ne_zero hU_le hU_inv (j + 1) R hR_mem
        ((Finset.card_le_univ _).trans (by simp)) m hRm
    intro F hF
    rw [homogeneous_eq_sum hF]
    exact U.sum_mem fun m _ => U.smul_mem _ (hall_mon m)

end OMA.P_mo_210991

/-! ### Section 5: Main Theorem -/

open OMA.S_mo_210991 OMA.P_mo_210991 in
theorem OMA.solution : type_of% @OMA.S_mo_210991.main := by
  refine ⟨⟨quatToMat_injective, quatToMat_one, quatToMat_mul⟩, fun j => ?_⟩
  let Φ : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j →ₗ[ℂ] HarmonicHomogeneous j :=
    { toFun := fun P => ⟨embedAlg P.1, embedAlg_isHomogeneous P.2, laplacian_embedAlg P.1⟩
      map_add' := fun P Q => by apply Subtype.ext; exact map_add embedAlg P.1 Q.1
      map_smul' := fun c P => by apply Subtype.ext; exact map_smul embedAlg c P.1 }
  have hΦ_inj : Function.Injective Φ := by
    intro P Q h
    apply Subtype.ext
    exact embedAlg_injective (congrArg Subtype.val h)
  have hΦ_finrank : Module.finrank ℂ (LinearMap.range Φ) = j + 1 := by
    let e : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j ≃ₗ[ℂ] LinearMap.range Φ :=
      LinearEquiv.ofBijective Φ.rangeRestrict
        ⟨fun P Q h => hΦ_inj (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict Φ⟩
    rw [← e.finrank_eq, finrank_V j]
  refine ⟨Φ, hΦ_inj, hΦ_finrank, fun g P => actPoly4_embedAlg g P.1, ?_⟩
  intro W hW_le hW_inv
  have hImg_eq : (LinearMap.range Φ).map (HarmonicHomogeneous j).subtype =
      (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j).map embedAlg.toLinearMap := by
    ext F
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨P.1, P.2, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨Φ ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, rfl⟩
  let U : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := W.comap embedAlg.toLinearMap
  have hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j := by
    intro P hP
    have hmem : embedAlg P ∈ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j).map
        embedAlg.toLinearMap := hImg_eq ▸ hW_le hP
    rcases Submodule.mem_map.mp hmem with ⟨Q, hQ, hQP⟩
    rwa [← embedAlg_injective hQP]
  have hU_inv : ∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial (Fin 2) ℂ), P ∈ U → actV g P ∈ U := by
    intro g P hP
    change embedAlg (actV g P) ∈ W
    rw [← actPoly4_embedAlg g P]
    exact hW_inv g (embedAlg P) hP
  have hW_eq_map : W = U.map embedAlg.toLinearMap := by
    ext F
    constructor
    · intro hF
      have hmem : F ∈ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j).map embedAlg.toLinearMap :=
        hImg_eq ▸ hW_le hF
      rcases Submodule.mem_map.mp hmem with ⟨P, _, rfl⟩
      exact Submodule.mem_map.mpr ⟨P, hF, rfl⟩
    · intro hF
      rcases Submodule.mem_map.mp hF with ⟨P, hP, rfl⟩
      exact hP
  rcases actV_irreducible j U hU_le hU_inv with hbot | htop
  · left
    rw [hW_eq_map, hbot, Submodule.map_bot]
  · right
    rw [hW_eq_map, htop, hImg_eq]

