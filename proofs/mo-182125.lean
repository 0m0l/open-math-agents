import OMAStatements.S_mo_182125
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_182125 Matrix
open scoped Matrix
private lemma square {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (hq : Q.PosDef) (m d x : V p) (t : ℝ) : Real.exp (t * (Q.mulVec d ⬝ᵥ x)) * kernel Q m x = Real.exp (t * (Q.mulVec d ⬝ᵥ m) + t^2 * (Q.mulVec d ⬝ᵥ d) / 2) * kernel Q (m+t • d) x := by
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsym : Q.transpose = Q := by
    simpa [Matrix.IsHermitian] using hq.isHermitian.eq
  have sym (v w : V p) : v ⬝ᵥ Q.mulVec w = Q.mulVec v ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hdx : d ⬝ᵥ Q.mulVec x = Q.mulVec d ⬝ᵥ x := sym d x
  have hdm : d ⬝ᵥ Q.mulVec m = Q.mulVec d ⬝ᵥ m := sym d m
  have hxd : x ⬝ᵥ Q.mulVec d = Q.mulVec d ⬝ᵥ x := by
    exact dotProduct_comm _ _
  have hmd : m ⬝ᵥ Q.mulVec d = Q.mulVec d ⬝ᵥ m := by
    exact dotProduct_comm _ _
  rw [hdx, hdm, hxd, hmd]
  have hdd : d ⬝ᵥ Q.mulVec d = Q.mulVec d ⬝ᵥ d := sym d d
  rw [hdd]
  ring
 theorem OMA.solution : type_of% @OMA.S_mo_182125.main := by
  intro p n hn hp b hb Q hq a c m d P hP hd hz
  dsimp only
  let X := fun x : V p => Q.mulVec d ⬝ᵥ x
  let H := fun t : ℝ => Real.exp (t * X m + t^2 * X d / 2) * Z Q b a c (m+t • d) / Z Q b a c m
  have eqn : mgf X P = H := by
    funext t
    unfold mgf
    rw [hd]
    unfold H Z
    rw [← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    dsimp [X]
    rw [← mul_assoc, square Q hq, mul_assoc]
  have hi : integrableExpSet X P = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    by_contra hh
    have z := integral_undef hh
    change mgf X P t = 0 at z
    rw [eqn] at z
    exact (ne_of_gt (div_pos (mul_pos (Real.exp_pos _) (hz _)) (hz _))) z
  have ht : (0:ℝ) ∈ interior (integrableExpSet X P) := by simp [hi]
  have h1 := iteratedDeriv_mgf ht 1
  have h2 := iteratedDeriv_mgf ht 2
  rw [eqn] at h1 h2
  simp only [iteratedDeriv_one, pow_one, zero_mul, Real.exp_zero, mul_one] at h1 h2
  exact ⟨h1.symm, by rw [h1,h2]⟩
