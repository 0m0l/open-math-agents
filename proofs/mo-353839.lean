import OMAStatements.S_mo_353839
import Mathlib

/-!
Differentiate the boundary expression after cancelling the common factor of v.
The resulting derivative is the difference of the two integrands.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353839.main := by
  intro a b u du v dv ddv p dp hab hv hu h₁ h₂ hp cu cv cc cp γ w ψ
  let F := fun x => dv x * (u x / v x) * p x
  let A := fun x => du x * dp x + ddv x / v x * u x * p x
  let B := fun x => γ x * deriv w x * deriv ψ x
  have hn (x) (hx : x ∈ Set.Icc a b) := (hv x hx).ne'
  have he (x) (hx : x ∈ Set.Icc a b) :
      1 / 2 * (γ x)⁻¹ * deriv γ x * u x * p x = F x := by
    unfold γ F
    rw [show (fun y => v y ^ 2) = v ^ 2 from rfl, ((h₁ x hx).pow 2).deriv]
    have := hn x hx
    field_simp
    ring
  rw [he b (Set.right_mem_Icc.mpr hab), he a (Set.left_mem_Icc.mpr hab)]
  have hw (x) (hx : x ∈ Set.Icc a b) := (hu x hx).div (h₁ x hx) (hn x hx)
  have hs (x) (hx : x ∈ Set.Icc a b) := (hp x hx).div (h₁ x hx) (hn x hx)
  have hd (x) (hx : x ∈ Set.Icc a b) : HasDerivAt F (A x - B x) x := by
    convert! ((h₂ x hx).mul (hw x hx)).mul (hp x hx) using 1
    unfold A B γ w ψ
    rw [show (fun y => u y / v y) = u / v from rfl, show (fun y => p y / v y) = p / v from rfl,
      (hw x hx).deriv, (hs x hx).deriv]
    simp only [Pi.mul_apply, Pi.div_apply]
    have := hn x hx
    field_simp
    ring
  have U : ContinuousOn u (Set.Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have V : ContinuousOn v (Set.Icc a b) := fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  have P : ContinuousOn p (Set.Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have ca : ContinuousOn A (Set.Icc a b) :=
    (cu.mul cp).add ((((cc.div V hn).mul U).mul P))
  have cw : ContinuousOn (deriv w) (Set.Icc a b) :=
    (((cu.mul V).sub (U.mul cv)).div (V.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))).congr
      (fun x hx => (hw x hx).deriv)
  have cs : ContinuousOn (deriv ψ) (Set.Icc a b) :=
    (((cp.mul V).sub (P.mul cv)).div (V.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))).congr
      (fun x hx => (hs x hx).deriv)
  have cb : ContinuousOn B (Set.Icc a b) := ((V.pow 2).mul cw).mul cs
  rw [← Set.uIcc_of_le hab] at ca cb hd
  have ia : IntervalIntegrable A MeasureTheory.volume a b := ca.intervalIntegrable
  have ib : IntervalIntegrable B MeasureTheory.volume a b := cb.intervalIntegrable
  change (∫ x in a..b, A x) = (∫ x in a..b, B x) + (F b - F a)
  rw [add_comm, ← sub_eq_iff_eq_add, ← intervalIntegral.integral_sub ia ib]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ia.sub ib)
