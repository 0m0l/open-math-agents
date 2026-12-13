import OMAStatements.S_mo_248372
import Mathlib

open MeasureTheory in
open scoped Matrix.Norms.Elementwise in
theorem D248372 {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : Differentiable ℝ (OMA.S_mo_248372.J G) := by
  let φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X => (G.conjTranspose * X).trace
      map_add' := by intro X Y; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro c X; simp [Matrix.mul_smul, Matrix.trace_smul] }
  have hφ : Differentiable ℝ (fun X : Matrix (Fin n) (Fin n) ℂ => (G.conjTranspose * X).trace) :=
    (LinearMap.toContinuousLinearMap φ).differentiable
  have e : OMA.S_mo_248372.J G = fun X => ((G.conjTranspose * X).trace).re ^ 2 + ((G.conjTranspose * X).trace).im ^ 2 := by
    funext X; simp only [OMA.S_mo_248372.J, Complex.normSq_apply]; ring
  rw [e]
  exact ((Complex.reCLM.differentiable.comp hφ).pow 2).add ((Complex.imCLM.differentiable.comp hφ).pow 2)

open MeasureTheory in
open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_248372.main := by
  intro n G A B _ a b U w _ hODE hint ha hb
  have P1 : ∀ s, (∫ t in a..b, OMA.S_mo_248372.L G (U s t) ((A + w s t • B) * U s t)) =
      OMA.S_mo_248372.J G (U s b) - OMA.S_mo_248372.J G (U s a) := by
    intro s
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => OMA.S_mo_248372.J G (U s t)) (fun t _ => ?_) (hint s)
    exact ((D248372 G (U s t)).hasFDerivAt).comp_hasDerivAt t (hODE s t)
  refine ⟨P1, ?_⟩
  refine (hasDerivAt_const (0 : ℝ) (OMA.S_mo_248372.J G (U 0 b) - OMA.S_mo_248372.J G (U 0 a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [P1, ha, hb]
