import OMAStatements.S_mo_382757
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Linarith

open Matrix OMA.S_mo_382757
open scoped ComplexOrder MatrixOrder
namespace RosatiProof
variable {g : ℕ}

lemma form (P : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    hermitianForm P u v = star v ⬝ᵥ (P *ᵥ u) := by
  simp [hermitianForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma coeff (hg : 0 < g) (A : Matrix (Fin g) (Fin g) ℂ) :
    intersectionForm A = A.trace := by
  letI : NeZero g := ⟨hg.ne'⟩
  have h : intersectionPoly A = (-A).charpoly := by
    unfold intersectionPoly Matrix.charpoly
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [charmatrix, sub_eq_add_neg, one_apply, diagonal_apply, hij]
  unfold intersectionForm
  rw [h]
  simpa using congrArg Neg.neg (trace_eq_neg_charpoly_coeff (-A)).symm

lemma realTrace (A : Matrix (Fin g) (Fin g) ℂ)
    (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ))
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hm : ∀ j, A.mulVec (b j) = ∑ i, (M i j : ℂ) • b i) :
    (M.trace : ℝ) = 2 * A.trace.re := by
  let f := A.mulVecLin.restrictScalars ℝ
  let c := Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin g))
  have he : LinearMap.toMatrix b b f = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (A.mulVec (b j)) i = _
    rw [hm]
    have hs (k : Fin (2 * g)) : (M k j : ℂ) • b k = (M k j : ℝ) • b k := by
      simp only [Int.cast_smul_eq_zsmul]
    simp only [hs, map_sum, map_smul, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have ht := LinearMap.trace_eq_matrix_trace ℝ b f
  rw [he, LinearMap.trace_eq_matrix_trace ℝ c] at ht
  have h : (M.trace : ℝ) = (LinearMap.toMatrix c c f).trace := by
    simpa [trace] using ht.symm
  rw [h]
  simp [trace, LinearMap.toMatrix_apply, c, f, Module.Basis.smulTower_repr,
    Module.Basis.smulTower_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.coe_basisOneI_repr, Complex.coe_basisOneI, mulVec_smul, two_mul]

lemma imZero {z : ℂ} (h : star z = z) : z.im = 0 := by
  have e := congrArg Complex.im h
  simp at e
  linarith

lemma positive (P Q A : Matrix (Fin g) (Fin g) ℂ)
    (hp : IsPosDefHermitian P) (hl : Q * P = 1)
    (hq : Qᴴ = Q) (ha : A ≠ 0) :
    0 < (rosati P Q A * A).trace.re := by
  have ps : P.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg hp.1 fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    apply Complex.nonneg_iff.mpr
    refine ⟨le_of_lt (by rw [← form]; exact hp.2 x hx), Eq.symm (imZero ?_)⟩
    rw [← star_dotProduct, star_mulVec, hp.1, ← dotProduct_mulVec]
  have qs := ps.conjTranspose_mul_mul_same Q
  rw [hq, hl, one_mul] at qs
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ps.nonneg
  obtain ⟨D, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp qs.nonneg
  change P = Bᴴ * B at hb
  change Q = Dᴴ * D at hd
  let C := B * A * Dᴴ
  have hc : C ≠ 0 := by
    intro h
    have e : Q * Bᴴ * C * D * P = A := by
      unfold C
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Q Bᴴ, ← hb, hl, one_mul, Matrix.mul_assoc A Dᴴ,
        ← hd, Matrix.mul_assoc, hl, mul_one]
    apply ha
    rw [← e, h, mul_zero, zero_mul, zero_mul]
  have ht : (rosati P Q A * A).trace = (Cᴴ * C).trace := by
    unfold rosati C
    rw [hb, hd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm Dᴴ]
    simp only [Matrix.mul_assoc]
  rw [ht]
  have hn := (posSemidef_conjTranspose_mul_self C).trace_nonneg
  exact (Complex.pos_iff.mp (lt_of_le_of_ne hn (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp hc)))).1

end RosatiProof

open RosatiProof

theorem OMA.solution : type_of% @OMA.S_mo_382757.main := by
  intro g hg P Q hp hl hr
  have hq : Qᴴ = Q := by
    have e := congrArg Matrix.conjTranspose hr
    rw [conjTranspose_mul, hp.1, conjTranspose_one] at e
    calc
      Qᴴ = Qᴴ * (P * Q) := by rw [hr, mul_one]
      _ = Q := by rw [← Matrix.mul_assoc, e, one_mul]
  have inv (A : Matrix (Fin g) (Fin g) ℂ) : rosati P Q (rosati P Q A) = A := by
    unfold rosati
    rw [conjTranspose_mul, conjTranspose_mul, hp.1, hq, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Q P, hl, one_mul, Matrix.mul_assoc, hl, mul_one]
  have anti (A B : Matrix (Fin g) (Fin g) ℂ) :
      rosati P Q (A * B) = rosati P Q B * rosati P Q A := by
    unfold rosati
    rw [conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ P Q, hr, mul_one]
  have symm (A : Matrix (Fin g) (Fin g) ℂ) :
      IsRosatiSymmetric P Q A ↔ (P * A)ᴴ = P * A := by
    rw [conjTranspose_mul, hp.1]
    unfold IsRosatiSymmetric rosati
    constructor
    · intro h
      have he := congrArg (fun X => P * X) h
      simpa only [← Matrix.mul_assoc, hr, one_mul] using he
    · intro h
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hl, one_mul]
  have realQ (A : Matrix (Fin g) (Fin g) ℂ) (h : IsRosatiSymmetric P Q A) :
      (intersectionForm A).im = 0 := by
    rw [coeff hg]
    apply imZero
    rw [← trace_conjTranspose]
    calc
      Aᴴ.trace = (rosati P Q A).trace := by
        unfold rosati
        rw [trace_mul_comm _ P, ← Matrix.mul_assoc, hr, one_mul]
      _ = A.trace := congrArg Matrix.trace h
  refine ⟨fun A B => ⟨inv A, anti A B⟩, ?_, symm, ?_, coeff hg, ?_, ?_, ?_, ?_⟩
  · intro A u v
    rw [form, form, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    unfold rosati
    rw [conjTranspose_mul, conjTranspose_mul, hp.1, hq, conjTranspose_conjTranspose,
      Matrix.mul_assoc P (A * Q), Matrix.mul_assoc A Q, hl, mul_one]
  · intro H h
    have e : P * (Q * H) = H := by rw [← Matrix.mul_assoc, hr, one_mul]
    exact ⟨(symm _).mpr (by rw [e, h]), e⟩
  · intro m
    simp [coeff hg]
  · intro A b M hm
    have ht := realTrace A b M hm
    refine ⟨ht, fun h => ⟨realQ A h, ?_⟩⟩
    have hi := realQ A h
    rw [coeff hg] at hi ⊢
    apply Complex.ext <;> simp [hi, ht]
  · intro A ha
    have hs : IsRosatiSymmetric P Q (rosati P Q A * A) := by
      unfold IsRosatiSymmetric
      rw [anti, inv]
    exact ⟨hs, realQ _ hs, by rw [coeff hg]; exact positive P Q A hp hl hq ha⟩
  · intro K _ _ e α A S T hTS hA
    rw [coeff hg, hA, trace_mul_comm _ T, ← Matrix.mul_assoc, hTS, one_mul,
      Algebra.trace_eq_matrix_trace e]
    simp [trace]
