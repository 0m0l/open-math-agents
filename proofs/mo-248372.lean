import OMAStatements.S_mo_248372
import Mathlib
open MeasureTheory
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_248372
namespace Solution
lemma diffJ {n : ℕ} (G : M n) : Differentiable ℝ (J G) := by
  unfold J
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Complex.normSq_apply]
  fun_prop
end Solution

theorem OMA.solution : type_of% @OMA.S_mo_248372.main := by
  intro n G A B hG a b U w hSU hODE hint ha hb
  have hd (s t : ℝ) : HasDerivAt (fun t => J G (U s t))
      (L G (U s t) ((A + w s t • B) * U s t)) t := by
    exact ((Solution.diffJ G (U s t)).hasFDerivAt.comp_hasDerivAt t (hODE s t))
  have hi (s : ℝ) : (∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) =
      J G (U s b) - J G (U s a) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd s t) (hint s)
  refine ⟨hi, ?_⟩
  have he : (fun s => ∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) =
      (fun _ : ℝ => J G (U 0 b) - J G (U 0 a)) := by
    funext s
    rw [hi s, ha s, hb s]
  rw [he]
  exact hasDerivAt_const 0 _
