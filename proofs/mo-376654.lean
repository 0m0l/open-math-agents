import OMAStatements.S_mo_376654
import Mathlib.Tactic

open OMA.S_mo_376654

theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ k r R t lam T dT lapT Q lapNormSq gradNormSq hne hlam hT
  have hinv : HasDerivAt (fun s => (lam s)⁻¹) ((R - r) * (lam t)⁻¹) t := by
    refine (hlam.inv hne).congr_deriv ?_
    field_simp
    <;> ring
  have hpow : HasDerivAt (fun s => (lam s)⁻¹ ^ k)
      ((k : ℝ) * (R - r) * (lam t)⁻¹ ^ k) t := by
    refine (hinv.pow k).congr_deriv ?_
    cases k with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hnorm := hpow.mul (HasDerivAt.inner ℝ hT hT)
  have hfirst : HasDerivAt (fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s))
      ((k : ℝ) * (R - r) * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
        2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ dT (T t))) t := by
    refine hnorm.congr_deriv ?_
    rw [real_inner_comm dT (T t)]
    ring
  refine ⟨hfirst, ?_⟩
  intro hd hlap
  refine hfirst.congr_deriv ?_
  rw [hd, hlap, inner_add_left, inner_sub_left, real_inner_smul_left]
  ring
