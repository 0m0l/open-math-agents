import OMAStatements.S_mo_281364
import Mathlib
open OMA.S_mo_281364
namespace Work
lemma diag (n t : ℕ) (a : Cell n) : survive t a a = 0 := by
  cases t <;> simp [survive]
lemma avg {n} (a : Cell n) (f : Cell n → ℚ) :
    (∑ x, P a x * f x) = ∑ d : Bool × Bool, f (move a d) / 4 := by
  classical
  simp only [P, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [ite_mul, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
lemma step {n} (t : ℕ) (a b : Cell n) :
    (∑ s : Live n, P a s.val.1 * P b s.val.2 * survive t s.val.1 s.val.2) =
    ∑ d : Bool × Bool, ∑ e : Bool × Bool, survive t (move a d) (move b e) / 16 := by
  classical
  have h : (∑ s : Live n, P a s.val.1 * P b s.val.2 * survive t s.val.1 s.val.2) =
      ∑ p : Cell n × Cell n, P a p.1 * P b p.2 * survive t p.1 p.2 := by
    let f : Cell n × Cell n → ℚ := fun p => P a p.1 * P b p.2 * survive t p.1 p.2
    change (∑ s : Live n, f s.val) = ∑ p, f p
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Cell n × Cell n => p.1 ≠ p.2))
      (by intro x; simp) f, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 = p.2
    · simp [hp, f, diag]
    · simp [hp]
  rw [h, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [avg]
  apply Finset.sum_congr rfl
  intro d _
  rw [avg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring
end Work

theorem OMA.solution : type_of% @OMA.S_mo_281364.main := by
  classical
  intro n t
  induction t with
  | zero =>
    intro s
    simp [survive, s.property]
  | succ t ih =>
    intro s
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change survive (t+1) s.val.1 s.val.2 =
      ∑ r : Live n, Q n s r * ((Q n ^ t).mulVec (fun _ => 1)) r
    simp_rw [← ih]
    rw [survive, if_neg s.property]
    exact (Work.step t s.val.1 s.val.2).symm
