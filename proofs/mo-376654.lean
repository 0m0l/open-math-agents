import OMAStatements.S_mo_376654
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ k r R t lam T dT lapT Q lapNormSq gradNormSq hlam hdl hdT
  have hinv : HasDerivAt (fun s => (lam s)⁻¹) (-((r - R) * lam t) / (lam t) ^ 2) t :=
    hdl.inv hlam
  have hpow : HasDerivAt (fun s => (lam s)⁻¹ ^ k)
      ((k : ℝ) * (lam t)⁻¹ ^ (k - 1) * (-((r - R) * lam t) / (lam t) ^ 2)) t :=
    hinv.pow k
  have hpow' : HasDerivAt (fun s => (lam s)⁻¹ ^ k) ((k : ℝ) * (R - r) * (lam t)⁻¹ ^ k) t := by
    refine hpow.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hlam]
      ring
  have hinn : HasDerivAt (fun s => @inner ℝ E _ (T s) (T s))
      (2 * @inner ℝ E _ dT (T t)) t := by
    have h1 := hdT.inner ℝ hdT
    refine h1.congr_deriv ?_
    rw [real_inner_comm (T t) dT]
    ring
  have hprod : HasDerivAt (fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s))
      ((k : ℝ) * (R - r) * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
        2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ dT (T t))) t := by
    have hm := hpow'.mul hinn
    refine hm.congr_deriv ?_
    ring
  refine ⟨hprod, ?_⟩
  intro hdTeq hboch
  refine hprod.congr_deriv ?_
  rw [hdTeq, inner_add_left, inner_sub_left, real_inner_smul_left, hboch]
  ring
