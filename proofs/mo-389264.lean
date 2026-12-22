import OMAStatements.S_mo_389264

namespace OMA.P_mo_389264

open OMA.S_mo_389264 Filter Matrix
open scoped Topology

noncomputable def base (z : ℝ) := Real.sqrt (1 + z ^ 2)
noncomputable def slope (z : ℝ) := z / base z
noncomputable def curvature (z : ℝ) := 1 / (base z) ^ 3

private lemma base_pos (z : ℝ) : 0 < base z := Real.sqrt_pos.mpr (by positivity)
private lemma base_sq (z : ℝ) : base z ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)

private lemma dbase (z : ℝ) : HasDerivAt base (slope z) z := by
  have hn : 1 + (id ^ 2) z ≠ (0:ℝ) := by change 1 + z^2 ≠ 0; positivity
  have h := (((hasDerivAt_id z).pow 2).const_add 1).sqrt hn
  convert h using 1
  · rfl
  · simp [slope, base, Pi.pow_apply]
    ring

private lemma dslope (z : ℝ) : HasDerivAt slope (curvature z) z := by
  have h := (hasDerivAt_id z).div (dbase z) (base_pos z).ne'
  have e : curvature z = (1 * base z - id z * slope z) / base z ^ 2 := by
    dsimp only [curvature, slope, id_eq]
    field_simp [(base_pos z).ne']
    nlinarith [base_sq z]
  rw [e]
  exact h

noncomputable def obj (x : Vec 2) := base (x 0) + (x 1)^2 / 2
def cons (x : Vec 2) : Vec 1 := fun _ => x 1
noncomputable def grad (x : Vec 2) (p : Vec 1) : Vec 2 :=
  ![slope (x 0), p 0 + 2 * x 1]
noncomputable def hess (x : Vec 2) (_ : Vec 1) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![curvature (x 0), 2]
def jac (_ : Vec 2) : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![0,1]

private lemma lag_value (x : Vec 2) (p : Vec 1) :
    lagrangian obj cons 1 x p = base (x 0) + p 0 * x 1 + (x 1)^2 := by
  simp [lagrangian, obj, cons]
  ring

private lemma dshift (z : ℝ) : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
  simpa using (hasDerivAt_id (0:ℝ)).const_add z

private lemma data : derivatives obj cons 1 grad hess jac := by
  refine ⟨?_, ?_, ?_⟩
  · intro x p i
    fin_cases i
    · simp [lag_value, shift, grad]
      have h := (dbase (x 0)).comp_of_eq 0 (dshift (x 0)) (add_zero _).symm
      simpa [Function.comp_def] using (h.add_const (p 0 * x 1)).add_const ((x 1)^2)
    · simp [lag_value, shift, grad]
      have h := ((dshift (x 1)).const_mul (p 0)).const_add (base (x 0))
      convert h.add ((dshift (x 1)).pow 2) using 1 <;> first | rfl | simp_all
  · intro x p i j
    fin_cases i <;> fin_cases j <;> simp [shift, grad, hess, diagonal]
    · simpa [Function.comp_def] using (dslope (x 0)).comp_of_eq 0 (dshift (x 0)) (add_zero _).symm
    · exact hasDerivAt_const ..
    · exact hasDerivAt_const ..
    · simpa using (((dshift (x 1)).const_mul 2).const_add (p 0))
  · intro x j i
    fin_cases i <;> simp [cons, shift, jac]
    · exact hasDerivAt_const ..
    · exact dshift _

private lemma pd (x : Vec 2) (p : Vec 1) :
    (hess x p).PosDef ∧ (jac x * hess x p * (jac x).transpose).PosDef := by
  constructor
  · apply PosDef.diagonal
    intro i
    fin_cases i <;> simp [curvature, (base_pos _)]
  · have h : jac x * hess x p * (jac x).transpose = diagonal (fun _ : Fin 1 => (2 : ℝ)) := by
      ext i j
      fin_cases i; fin_cases j
      simp [jac, hess, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
    exact PosDef.diagonal (by norm_num)

private lemma noGlobal : ¬ (type_of% @OMA.S_mo_389264.main) := by
  classical
  intro hmain
  have hf : ContDiff ℝ 2 obj := by unfold obj base; fun_prop (disch := (intros; positivity))
  have hh : ContDiff ℝ 2 cons := by unfold cons; fun_prop
  have hk : ∃ x p, cons x = 0 ∧ grad x p = 0 ∧ ∀ y, cons y = 0 → obj x ≤ obj y := by
    refine ⟨0,0,rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [grad, slope]
    · intro y _
      have h : 1 ≤ base (y 0) := by
        simpa [base] using (Real.sqrt_le_sqrt (show 1 ≤ 1 + (y 0)^2 by nlinarith [sq_nonneg (y 0)]))
      change base 0 + (0:ℝ)^2 / 2 ≤ base (y 0) + (y 1)^2 / 2
      have hz : base 0 = 1 := by norm_num [base]
      rw [hz]
      nlinarith [sq_nonneg (y 1)]
  obtain ⟨α,hα,global⟩ := hmain 2 1 obj cons 1 (by norm_num) hf hh grad hess jac data pd hk
  let X := 1 + 2 / α
  have hX : 1 ≤ X := by dsimp [X]; linarith [show (0:ℝ) < 2 / α by positivity]
  have hscale : 2 ≤ α * X := by dsimp [X]; field_simp; nlinarith
  obtain ⟨x,p,hx,_,hsteps,u,v,_,hstation,_,hlim,_⟩ := global ![X,1] ![1]
  have recur (k : ℕ) : x (k+1) 0 = (1 - α * (1 + (x k 0)^2)) * x k 0 := by
    have e := congrFun (hsteps k).1 0
    simp [hess, grad, curvature, slope, Matrix.mulVec, dotProduct, diagonal] at e
    field_simp [(base_pos _).ne'] at e
    rw [base_sq] at e
    linarith only [e]
  have large (k : ℕ) : X ≤ |x k 0| := by
    induction k with
    | zero => simp [hx, abs_of_nonneg (by linarith : 0 ≤ X)]
    | succ k ih =>
      have hone : 1 ≤ |x k 0| := hX.trans ih
      have hsq : |x k 0| ≤ (x k 0)^2 := by
        nlinarith [mul_nonneg (abs_nonneg (x k 0)) (sub_nonneg.mpr hone), sq_abs (x k 0)]
      have h2 : 2 ≤ α * (1 + (x k 0)^2) :=
        hscale.trans (mul_le_mul_of_nonneg_left (by linarith) hα.le)
      rw [recur, abs_mul, abs_of_nonpos (by linarith : 1 - α * (1 + (x k 0)^2) ≤ 0)]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
  have hu : u 0 = 0 := by
    have hz := congrFun hstation 0
    simpa [grad, slope, (base_pos _).ne'] using hz
  have ht : Tendsto (fun k => |x k 0|) atTop (𝓝 |u 0|) :=
    ((tendsto_pi_nhds.mp hlim) 0).abs
  have := ge_of_tendsto' ht large
  rw [hu,abs_zero] at this
  linarith

end OMA.P_mo_389264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389264.main) := by
  exact OMA.P_mo_389264.noGlobal
