import OMAStatements.S_mo_373573
import Mathlib
-- Credit: @pankajarm

open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace X135w8F
open OMA.S_mo_373573 Matrix

noncomputable def Am (z v : Vec) : Mat :=
  vecMulVec z (star v) - vecMulVec v (star z) + (hermitian z v / 2) • (vecMulVec z (star z) + 1)

noncomputable def Bm (z v w : Vec) : Mat :=
  vecMulVec v (star w) - vecMulVec w (star v) + (hermitian v w / 2) • (vecMulVec z (star z) + 1) +
    (hermitian z w / 2) • (vecMulVec v (star z) + vecMulVec z (star v))

noncomputable def Cm (z v w : Vec) : Mat :=
  (hermitian v w / 2) • (vecMulVec v (star z) + vecMulVec z (star v)) +
    (hermitian z w / 2) • vecMulVec v (star v)

noncomputable def Dm (v w : Vec) : Mat := (hermitian v w / 2) • vecMulVec v (star v)

lemma expand (z v w : Vec) (t : ℝ) :
    Am (z + t • v) w = Am z w + t • Bm z v w + t ^ 2 • Cm z v w + t ^ 3 • Dm v w := by
  ext i j
  simp only [Am, Bm, Cm, Dm, hermitian, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
    star_add, Complex.real_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

lemma deriv_eq (z v w : Vec) :
    deriv (fun t : ℝ => Am (z + t • v) w) 0 = Bm z v w := by
  simp only [expand]
  have h : HasDerivAt (fun t : ℝ => Am z w + t • Bm z v w + t ^ 2 • Cm z v w + t ^ 3 • Dm v w)
      ((1 : ℝ) • Bm z v w + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) • Cm z v w +
        ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) • Dm v w) 0 := by
    refine (((hasDerivAt_const _ _).add ((hasDerivAt_id (0 : ℝ)).smul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _)).add ((hasDerivAt_pow 3 (0 : ℝ)).smul_const _) |>.congr_deriv ?_
    simp
  exact h.deriv.trans (by simp)

lemma curv_eq (z v w : Vec) :
    curvature (fun a b => Am a b) z v w = Bm z v w - Bm z w v + Am z v * Am z w - Am z w * Am z v := by
  simp only [curvature, deriv_eq]

noncomputable def Fm (z a b : Vec) : Mat := Bm z a b - Bm z b a + Am z a * Am z b - Am z b * Am z a

set_option maxHeartbeats 1000000 in
lemma curv_id (z u v : Vec)
    (hzz : star z ⬝ᵥ z = 1) (huu : star u ⬝ᵥ u = 1) (hvv : star v ⬝ᵥ v = 1)
    (hzu : star z ⬝ᵥ u = 0) (huz : star u ⬝ᵥ z = 0) (hzv : star z ⬝ᵥ v = 0)
    (hvz : star v ⬝ᵥ z = 0) (huv : star u ⬝ᵥ v = 0) (hvu : star v ⬝ᵥ u = 0)
    (hI : (1 : Mat) = vecMulVec z (star z) + vecMulVec u (star u) + vecMulVec v (star v)) :
    Fm z (Complex.I • z) u = 0 ∧ Fm z (Complex.I • z) (Complex.I • u) = 0 ∧
    Fm z (Complex.I • z) v = 0 ∧ Fm z (Complex.I • z) (Complex.I • v) = 0 ∧
    Fm z u (Complex.I • u) + Fm z v (Complex.I • v) = 0 ∧
    Fm z u v = Fm z (Complex.I • u) (Complex.I • v) ∧
    Fm z u (Complex.I • v) + Fm z (Complex.I • u) v = 0 := by
  simp only [Fm, Am, Bm, hermitian]
  rw [hI]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
    star_smul, smul_dotProduct, dotProduct_smul, vecMulVec_smul, smul_vecMulVec, hzz, huu, hvv, hzu, huz,
    hzv, hvz, huv, hvu, smul_eq_mul, mul_zero, mul_one, zero_smul, one_smul, Complex.star_def,
    Complex.conj_I, smul_smul, smul_add, smul_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Matrix.zero_apply, Complex.star_def, Pi.zero_apply]
    ring_nf
    try simp only [Complex.I_sq, Complex.I_pow_four, Complex.I_pow_three]
    try ring_nf

lemma add_v (z v w : Vec) : Am z (v + w) = Am z v + Am z w := by
  ext i j
  simp only [Am, hermitian, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add, smul_eq_mul]
  ring

lemma smul_v (z v : Vec) (r : ℝ) : Am z (r • v) = r • Am z v := by
  ext i j
  simp only [Am, hermitian, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

lemma skew (z v : Vec) (hzz : hermitian z z = 1) (hre : (hermitian z v).re = 0) :
    (Am z v)ᴴ = - Am z v ∧ Am z v *ᵥ z = -v := by
  have hc : star (hermitian z v) = - hermitian z v := by
    apply Complex.ext
    · simp [hre]
    · simp
  constructor
  · ext i j
    simp only [Am, conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.neg_apply, star_add, star_sub, star_mul',
      star_div₀, star_star, Matrix.one_apply, hc]
    by_cases h : i = j
    · subst h; simp only [if_pos rfl, star_one, star_ofNat, star_inv₀, if_true]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp only [star_zero, star_ofNat, star_inv₀]; ring
  · have h1 : star v ⬝ᵥ z = - hermitian z v := by
      rw [Matrix.star_dotProduct]; exact hc
    have h2 : star z ⬝ᵥ z = 1 := hzz
    simp only [Am, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
      Matrix.one_mulVec, h1, h2, op_smul_eq_smul]
    module

lemma conj_cd : ContDiff ℝ ∞ (fun x : ℂ => (starRingEnd ℂ) x) :=
  Complex.conjCLE.contDiff

lemma smooth : ContDiff ℝ ∞ (Function.uncurry Am) := by
  have hc := conj_cd
  change @ContDiff ℝ _ (Vec × Vec) _ _ (Fin 3 → Fin 3 → ℂ) _ _ ∞ (Function.uncurry Am)
  rw [contDiff_pi]; intro i
  rw [contDiff_pi]; intro j
  have h2 : ContDiff ℝ ∞ (fun p : Vec × Vec =>
      p.1 i * (starRingEnd ℂ) (p.2 j) - p.2 i * (starRingEnd ℂ) (p.1 j) +
        (((starRingEnd ℂ) (p.1 0) * p.2 0 + (starRingEnd ℂ) (p.1 1) * p.2 1 +
          (starRingEnd ℂ) (p.1 2) * p.2 2) / 2) *
          (p.1 i * (starRingEnd ℂ) (p.1 j) + (1 : Mat) i j)) := by fun_prop
  convert h2 using 1
  funext p
  simp only [Function.uncurry, Am, hermitian, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.star_def]

lemma frame_facts (U : Mat) (hU : Uᴴ * U = 1) (a b : Fin 3) :
    star (frameColumn U a) ⬝ᵥ frameColumn U b = if a = b then 1 else 0 := by
  have := congrFun (congrFun hU a) b
  rw [Matrix.one_apply] at this
  rw [← this]
  simp [Matrix.mul_apply, dotProduct, frameColumn, conjTranspose_apply]

lemma frame_complete (U : Mat) (hU : Uᴴ * U = 1) :
    (1 : Mat) = vecMulVec (frameColumn U 0) (star (frameColumn U 0)) +
      vecMulVec (frameColumn U 1) (star (frameColumn U 1)) +
      vecMulVec (frameColumn U 2) (star (frameColumn U 2)) := by
  have h : U * Uᴴ = 1 := _root_.mul_eq_one_comm.mp hU
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_three, frameColumn, conjTranspose_apply, vecMulVec_apply]

end X135w8F

theorem OMA.solution : type_of% @OMA.S_mo_373573.main := by
  refine ⟨X135w8F.Am, X135w8F.smooth, X135w8F.add_v, X135w8F.smul_v,
    fun z v hzz hre => X135w8F.skew z v hzz hre, ?_⟩
  intro U hU
  have hF : ∀ z a b, OMA.S_mo_373573.curvature X135w8F.Am z a b = X135w8F.Fm z a b :=
    fun z a b => X135w8F.curv_eq z a b
  have f := X135w8F.frame_facts U hU
  simp only [hF]
  exact X135w8F.curv_id _ _ _ (by simpa using f 0 0) (by simpa using f 1 1) (by simpa using f 2 2)
    (by simpa using f 0 1) (by simpa using f 1 0) (by simpa using f 0 2) (by simpa using f 2 0)
    (by simpa using f 1 2) (by simpa using f 2 1) (X135w8F.frame_complete U hU)
