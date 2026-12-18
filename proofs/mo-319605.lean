import OMAStatements.S_mo_319605

namespace OMA.X_mo_319605

open OMA.S_mo_319605 Polynomial

variable {A : Type*} [CommRing A]

private theorem polyEval (p : OMA.S_mo_319605.Cubic A) (x : A) :
    p.poly.eval x = p.a * x^3 + p.b * x^2 + p.c*x + p.d := by
  simp [S_mo_319605.Cubic.poly]

private theorem derivEval (p : OMA.S_mo_319605.Cubic A) (x : A) :
    p.poly.derivative.eval x = 3*p.a*x^2 + 2*p.b*x + p.c := by
  simp [S_mo_319605.Cubic.poly]
  ring

private theorem cover (p : OMA.S_mo_319605.Cubic A) (x : A)
    (h : IsUnit (p.poly.derivative.eval x)) :
    Ideal.span (Set.range (fun i => (chartData p i).g.eval x)) = ⊤ := by
  let I := Ideal.span (Set.range (fun i => (chartData p i).g.eval x))
  have hi (i : Chart) : (chartData p i).g.eval x ∈ I := Ideal.subset_span ⟨i, rfl⟩
  apply I.eq_top_of_isUnit_mem _ h
  have eq : p.poly.derivative.eval x =
      (1-x) * (chartData p .atZero).g.eval x + x * (chartData p .atOne).g.eval x +
      (x^2-x) * (chartData p .leading).g.eval x := by
    simp [derivEval, chartData, shiftedData, S_mo_319605.Cubic.shift]
    ring
  rw [eq]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ (hi .atZero))
    (I.mul_mem_left _ (hi .atOne))) (I.mul_mem_left _ (hi .leading))

private theorem leading (p : OMA.S_mo_319605.Cubic A)
    (hp : ∀ x, p.poly.eval x = 0 → IsUnit (p.poly.derivative.eval x)) :
    ChartWorks p (chartData p .leading) := by
  constructor
  · dsimp [chartData]
    monicity <;> decide
  constructor
  · intro x hx hu
    simp only [chartData, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hu ⊢
    rw [polyEval] at hx
    exact ⟨by linear_combination p.a ^ 2 * hx, hu, mul_comm _ _⟩
  · intro y hy hu
    simp only [chartData, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hu hy ⊢
    let x := y * Ring.inverse p.a
    have hax : p.a * x = y := by
      dsimp [x]
      rw [mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
    have hx : p.poly.eval x = 0 := by
      apply (hu.pow 2).mul_left_cancel
      rw [mul_zero, polyEval]
      rw [← hax] at hy
      linear_combination hy
    refine ⟨hx, hu, hax, ?_⟩
    have he : (chartData p .leading).h.derivative.eval y = p.a * p.poly.derivative.eval x := by
      rw [← hax]
      simp only [chartData, derivEval, derivative_add, derivative_X_pow, derivative_C_mul_X_pow,
        derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        Nat.reduceSub, Nat.cast_ofNat, pow_one, add_zero]
      ring
    change IsUnit ((chartData p .leading).h.derivative.eval y)
    rw [he]
    exact hu.mul (hp x hx)

private theorem shiftEval (p : OMA.S_mo_319605.Cubic A) (r x : A) :
    (p.shift r).poly.eval (x-r) = p.poly.eval x := by
  simp [polyEval, S_mo_319605.Cubic.shift]
  ring

private theorem shiftDeriv (p : OMA.S_mo_319605.Cubic A) (r x : A) :
    (p.shift r).poly.derivative.eval (x-r) = p.poly.derivative.eval x := by
  simp [derivEval, S_mo_319605.Cubic.shift]
  ring

private theorem shifted (p : OMA.S_mo_319605.Cubic A) (r : A)
    (hp : ∀ x, p.poly.eval x = 0 → IsUnit (p.poly.derivative.eval x)) :
    ChartWorks p (shiftedData p r) := by
  let q := p.shift r
  let t (u : A) := q.a*u^2 + q.b*u + q.c
  have ft (u : A) : q.poly.eval u = u*t u + q.d := by rw [polyEval]; dsimp [t]; ring
  have evalH (y : A) : (shiftedData p r).h.eval y =
      y^3 - q.c*y^2 + q.b*q.d*y - q.a*q.d^2 := by simp [shiftedData, q]
  have evalT (x : A) : (shiftedData p r).g.eval x = t (x-r) := by simp [shiftedData, t, q]
  constructor
  · dsimp [shiftedData]
    monicity <;> decide
  constructor
  · intro x hx hu
    let u := x-r
    have hd : q.d = -u*t u := by
      have h : q.poly.eval u = 0 := (shiftEval p r x).trans hx
      rw [ft] at h
      linear_combination h
    change (shiftedData p r).h.eval ((shiftedData p r).g.eval x) = 0 ∧ _
    rw [evalT, evalH]
    refine ⟨?_, ?_, ?_⟩
    · change (t u)^3 - q.c*(t u)^2 + q.b*q.d*t u - q.a*q.d^2 = 0
      rw [hd]
      dsimp [t]
      ring
    · simpa only [shiftedData, eval_X] using hu
    · change ((C r * X - C q.d : A[X]).eval ((shiftedData p r).g.eval x)) =
          x * (X : A[X]).eval ((shiftedData p r).g.eval x)
      rw [evalT]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [hd]
      dsimp [u]
      ring
  · intro y hy hu
    rw [evalH] at hy
    change IsUnit ((X : A[X]).eval y) at hu
    rw [eval_X] at hu
    let x := (r*y-q.d)*Ring.inverse y
    let u := x-r
    have hxy : x*y = r*y-q.d := Ring.inverse_mul_cancel_right _ _ hu
    have huy : u*y = -q.d := by dsimp [u]; linear_combination hxy
    have ht : t u = y := by
      apply (hu.pow 2).mul_right_cancel
      dsimp [t]
      calc
        (q.a * u ^ 2 + q.b * u + q.c) * y ^ 2 =
            q.a * (u*y)^2 + q.b*(u*y)*y + q.c*y^2 := by ring
        _ = y * y ^ 2 := by rw [huy]; linear_combination -hy
    have hx : p.poly.eval x = 0 := by
      rw [← shiftEval p r x, ft]
      change u*t u + q.d = 0
      rw [ht, huy, neg_add_cancel]
    have dh : (shiftedData p r).h.derivative.eval y = y * p.poly.derivative.eval x := by
      simp only [shiftedData, derivative_sub, derivative_add, derivative_X_pow,
        derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, eval_sub, eval_add,
        eval_mul, eval_pow, eval_X, eval_C, Nat.reduceSub, pow_one, Nat.cast_ofNat, sub_zero]
      rw [← shiftDeriv p r x, derivEval]
      change 3*y^2 - q.c*2*y + q.b*q.d = y*(3*q.a*u^2+2*q.b*u+q.c)
      have hd : q.d = -(u*y) := by linear_combination huy
      rw [hd]
      change q.a*u^2 + q.b*u + q.c = y at ht
      linear_combination -3*y*ht
    change p.poly.eval ((C r * X - C q.d : A[X]).eval y * Ring.inverse ((X : A[X]).eval y)) = 0 ∧ _
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    have ex : (shiftedData p r).num.eval y * Ring.inverse ((shiftedData p r).k.eval y) = x := by
      simp [shiftedData, x, q]
    rw [ex]
    refine ⟨hx, ?_, ?_, ?_⟩
    ·
      rw [evalT, show t (x-r) = y from ht]
      exact hu
    · change (shiftedData p r).g.eval x = y
      rw [evalT]; exact ht
    · rw [dh]; exact hu.mul (hp x hx)

end OMA.X_mo_319605

open OMA.S_mo_319605 OMA.X_mo_319605 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_319605.main := by
  intro R _ p _ hc A _ φ
  let q := p.map φ
  have hq : q.poly = p.poly.map φ := by simp [q, S_mo_319605.Cubic.poly, S_mo_319605.Cubic.map]
  have hp (x : A) (hx : q.poly.eval x = 0) : IsUnit (q.poly.derivative.eval x) := by
    obtain ⟨u,v,huv⟩ := hc
    have he := congrArg ((evalRingHom x).comp (Polynomial.mapRingHom φ)) huv
    simp only [RingHom.comp_apply, map_add, map_mul, map_one, coe_evalRingHom,
      Polynomial.coe_mapRingHom, ← derivative_map, ← hq, hx, mul_zero, zero_add] at he
    exact isUnit_iff_exists_inv'.2 ⟨_, he⟩
  exact ⟨fun x hx => cover q x (hp x hx), fun i => by
    cases i with
    | leading => exact leading q hp
    | atZero => exact shifted q 0 hp
    | atOne => exact shifted q 1 hp⟩
