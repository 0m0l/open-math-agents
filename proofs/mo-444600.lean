import OMAStatements.S_mo_444600
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_444600 intervalIntegral MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b fa fb q hq
  have hs u v : robinForm a b fa fb q u v = robinForm a b fa fb q v u := by
    simp only [robinForm, mul_comm, mul_left_comm]
  have hp u v : RegularOn a b u → RegularOn a b v → RobinBC a b fa fb u →
      ∫ x in a..b, schrodingerOp q u x * v x = robinForm a b fa fb q u v := by
    rintro ⟨-, h1, h2, h3, h4⟩ ⟨g1, -, g2, g3, -⟩ ⟨e1, e2⟩
    have i1 : IntervalIntegrable (fun x => deriv (deriv u) x * v x) volume a b :=
      (h4.mul g2).intervalIntegrable
    have i2 : IntervalIntegrable (fun x => deriv u x * deriv v x) volume a b :=
      (h3.mul g3).intervalIntegrable
    have i3 : IntervalIntegrable (fun x => q x * u x * v x) volume a b :=
      ((hq.mul h2).mul g2).intervalIntegrable
    have := integral_eq_sub_of_hasDerivAt
      (fun x hx => (h1 x hx).hasDerivAt.mul (g1 x hx).hasDerivAt) (i1.add i2)
    rw [integral_add i1 i2, Pi.mul_apply, Pi.mul_apply] at this
    simp only [schrodingerOp, robinForm, neg_add_eq_sub, sub_mul]
    rw [integral_sub i3 i1, integral_add i2 i3]
    linear_combination -this - v b * e1 - v a * e2
  have he u l (e : ∀ x ∈ Set.uIcc a b, schrodingerOp q u x = l * u x) (v : ℝ → ℝ) :
      ∫ x in a..b, schrodingerOp q u x * v x = l * ∫ x in a..b, u x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x hx => by rw [e x hx]; ring
  refine ⟨hs, hp, fun u l h b e n => ?_, fun u v l m h1 h2 b1 b2 e1 e2 n => ?_⟩
  · rw [eq_div_iff n, ← hp u u h h b, he u l e]
    simp [sq]
  · have k1 := hp u v h1 h2 b1
    have k2 := hp v u h2 h1 b2
    rw [he u l e1] at k1
    rw [he v m e2, hs, integral_congr fun x _ => mul_comm (v x) (u x)] at k2
    exact (mul_eq_zero.1 (by linear_combination k1 - k2 :
      (l - m) * ∫ x in a..b, u x * v x = 0)).resolve_left (sub_ne_zero.2 n)
