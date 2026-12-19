import OMAStatements.S_mo_369492
import Mathlib

open OMA.S_mo_369492 in
theorem kill_369492 (a b c d : ℝ) :
    killing !![a,b;b,-a] !![c,d;d,-c] = 8 * (a * c + b * d) := by
  simp [killing, adMatrix, slBasis, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

open OMA.S_mo_369492 in
theorem killH_369492 : killing H H = 8 := by
  have : H = !![1,0;0,-1] := rfl
  rw [this]
  have h := kill_369492 1 0 1 0
  rw [h]; norm_num

theorem d2_369492 (g : ℝ → ℂ) : deriv (fun x => g (2 * x)) = fun x => (2 : ℂ) * deriv g (2 * x) := by
  funext x
  have := deriv_comp_mul_left (f := g) (c := (2 : ℝ)) x
  rw [this, Complex.real_smul]
  push_cast; rfl

open OMA.S_mo_369492 in
theorem OMA.solution : type_of% @OMA.S_mo_369492.main := by
  refine ⟨?_, killH_369492, ?_, ?_, ?_⟩
  · intro a b c d
    rw [kill_369492]
    simp [hyperbolicAtI, orbitTangent]
    ring
  · intro f t
    unfold killRadial hypRadial
    rw [killH_369492, d2_369492 f, deriv_const_mul_field, d2_369492 (deriv f)]
    push_cast
    ring
  · intro l
    unfold killEigen
    rw [killH_369492]
    constructor <;> ring
  · intro t
    unfold killEigen
    rw [killH_369492]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
