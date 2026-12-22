import OMAStatements.S_mo_449460
import Mathlib
open MeasureTheory OMA.S_mo_449460 Function
 theorem OMA.solution : type_of% @OMA.S_mo_449460.main := by
  intro f g hf hg
  let G := fun z => ∫ y in (0 : ℝ)..z, g y
  have hG (z) : HasDerivAt G (g z) z := (hg.continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
  let A := fun z => f z + G z
  let B := fun z => f z - G z
  let a := fun z => deriv f z + g z
  let b := fun z => deriv f z - g z
  have hf' (z) := (hf.differentiable (by norm_num) z).hasDerivAt
  have hA (z) : HasDerivAt A (a z) z := (hf' z).add (hG z)
  have hB (z) : HasDerivAt B (b z) z := (hf' z).sub (hG z)
  have hdf : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by simpa only [one_add_one_eq_two] using hf)
  have hd := hdf.differentiable (by simp)
  have hg' := hg.differentiable (by simp)
  have ha : Differentiable ℝ a := hd.add hg'
  have hb : Differentiable ℝ b := hd.sub hg'
  have W (t x) : wave f g t x = (A (x+t) + B (x-t))/2 := by
    unfold wave rays
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [rightRay,leftRay,A,B,G,sub_eq_add_neg]
  have T (t x : ℝ) : deriv (fun r => wave f g r x) t = (a (x+t) - b (x-t))/2 := by
    simp_rw [W]
    convert ((((hA _).comp t ((hasDerivAt_id t).const_add x)).add ((hB _).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))).div_const 2).deriv using 1 <;> simp [comp_def] <;> ring
  have X (t x : ℝ) : deriv (wave f g t) x = (a (x+t) + b (x-t))/2 := by
    change deriv (fun y => wave f g t y) x = _
    simp_rw [W]
    convert ((((hA _).comp x ((hasDerivAt_id x).add_const t)).add ((hB _).comp x ((hasDerivAt_id x).sub_const t))).div_const 2).deriv using 1 <;> simp [comp_def]
  constructor
  · intro x
    rw [W,T]; simp [A,B,a,b]
  · intro t x
    simp_rw [T]
    simp_rw [funext (X t)]
    have h₁ := ((((ha _).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)).sub ((hb _).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))).div_const 2).deriv
    have h₂ := ((((ha _).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)).add ((hb _).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t))).div_const 2).deriv
    simp [comp_def] at h₁ h₂
    simpa [sub_eq_add_neg] using h₁.trans h₂.symm
