import OMAStatements.S_mo_438502
import Mathlib
namespace OMA.S_mo_438502
open Matrix
private abbrev R := ZMod 8
private abbrev G := SpecialLinearGroup (Fin 2) R
private def A : G := ⟨!![1,1;0,1], by norm_num [det_fin_two]⟩
private def D : G := ⟨!![1,0;-1,1], by norm_num [det_fin_two]⟩
private def f (i : Fin 2) : G := if i = 0 then A else D
private def rep : B3 →* G := PresentedGroup.toGroup (f := f) (by
  intro r hr
  obtain rfl : r = _ := hr
  simp [f]
  decide)
private lemma repA : rep s1 = A := by simp [rep,s1,f]
private lemma repD : rep s2 = D := by simp [rep,s2,f]
private def valid (a b c d : R) : Prop :=
  a*d-b*c=1 ∧ (a+d=1 ∨ a+d=3 ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a+d=2 ∧ (b=0 ∨ b=1 ∨ b=4 ∨ b=7) ∧ (c=0 ∨ c=1 ∨ c=4 ∨ c=7) ∧ (b=1 ∨ b=7 ∨ c=1 ∨ c=7)))
private abbrev good (m : G) := valid (m.1 0 0) (m.1 0 1) (m.1 1 0) (m.1 1 1)
private instance vDec (a b c d : R) : Decidable (valid a b c d) := by unfold valid; infer_instance
private instance allDec (p : R → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7) (by
    constructor
    · intro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ x
      change Fin 8 at x
      fin_cases x <;> assumption
    · intro h; exact ⟨h _,h _,h _,h _,h _,h _,h _,h _⟩)
set_option maxHeartbeats 0 in
private lemma chk : ∀ a b c d : R, ¬ (valid a b c d ∧ valid (5*a+3*b) (5*b) (5*c+3*d) (5*d)) := by decide
private def test (u v w z a b c d : R) := valid ((a*u+b*w)*d-(a*v+b*z)*c) ((a*v+b*z)*a-(a*u+b*w)*b) ((c*u+d*w)*d-(c*v+d*z)*c) ((c*v+d*z)*a-(c*u+d*w)*b)
set_option maxHeartbeats 0 in
private lemma conjchk : ∀ a b c d : R, a*d-b*c=1 → test 1 0 0 1 a b c d ∧ test 1 1 0 1 a b c d ∧ test 1 (-1) 0 1 a b c d ∧ test 0 1 (-1) 1 a b c d ∧ test 0 (-1) 1 1 a b c d ∧ test 2 1 1 1 a b c d := by unfold test; decide
private lemma cg (g m : G) {u v w z : R} (hm : m.1 = !![u,v;w,z]) (h : test u v w z (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)) : good (g*m*g⁻¹) := by
  unfold good
  simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hm, Matrix.mul_apply, Fin.sum_univ_two, test, sub_eq_add_neg, mul_neg, add_comm, add_left_comm, add_assoc] at *
  exact h
private lemma closure {x} (h : TrivialClosure x) : good (rep x) := by
  obtain ⟨g,a,ha,rfl⟩ := h
  have H := conjchk _ _ _ _ (show (rep g).1 0 0 * (rep g).1 1 1 - (rep g).1 0 1 * (rep g).1 1 0 = 1 from (Matrix.det_fin_two _).symm.trans (rep g).2)
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := H
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [map_mul,map_inv,map_one,repA,repD] <;> first | exact cg _ _ (by decide) h0 | exact cg _ _ (by decide) h1 | exact cg _ _ (by decide) h2 | exact cg _ _ (by decide) h3 | exact cg _ _ (by decide) h4 | exact cg _ _ (by decide) h5
end OMA.S_mo_438502
open OMA.S_mo_438502 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_438502.main := by
  rintro ⟨c,h,k⟩
  have H := closure k
  simp only [map_mul,map_inv,repA,repD] at H
  have he : (A*D⁻¹*A*D⁻¹*A).1 = !![5,0;3,5] := by decide
  apply chk _ _ _ _ ⟨closure h,?_⟩
  unfold good at H
  simpa [he, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using H
