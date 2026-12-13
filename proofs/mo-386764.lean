import OMAStatements.S_mo_386764

open scoped BigOperators commutatorElement

namespace OMA.P_mo_386764

open OMA.S_mo_386764

variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [Group G]

private theorem degree_pos (w : LieWord) : 0 < w.degree := by
  cases w <;> simp [LieWord.degree]

private theorem eval_smul (w : LieWord) (t : k) (x y : L) :
    w.eval (t • x) (t • y) = t ^ w.degree • w.eval x y := by
  induction w with
  | atom b => cases b <;> simp [LieWord.eval, LieWord.degree]
  | bracket b w ih =>
    cases b <;> simp [LieWord.eval, LieWord.degree, ih, pow_succ', mul_smul] <;>
      exact smul_comm _ _ _

private theorem eval_zero_of_lie_zero (w : LieWord) {x y : L} (h : ⁅x, y⁆ = 0)
    (hw : 2 ≤ w.degree) : w.eval x y = 0 := by
  have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew y x, h, neg_zero]
  induction w with
  | atom b => simp [LieWord.degree] at hw
  | bracket b w ih =>
    cases w with
    | atom c => cases b <;> cases c <;> simp [LieWord.eval, h, hyx]
    | bracket c v =>
      have hp := degree_pos v
      have hd : 2 ≤ (LieWord.bracket c v).degree := by
        simp only [LieWord.degree]
        omega
      change ⁅(if b then y else x), (LieWord.bracket c v).eval x y⁆ = 0
      rw [ih hd, lie_zero]

private theorem eval_zero_of_triple_zero (w : LieWord)
    (h : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (hw : 3 ≤ w.degree) (x y : L) :
    w.eval x y = 0 := by
  cases w with
  | atom b => simp [LieWord.degree] at hw
  | bracket b w =>
    cases w with
    | atom c => simp [LieWord.degree] at hw
    | bracket c v => exact h _ _ _

omit [LieRing L] in
private theorem mul_comm_mul_rev (e : L ≃ G) (x y : L) :
    bchMul e (bchComm e x y) (bchMul e y x) = bchMul e x y := by
  apply e.injective
  simp only [bchMul, bchComm, Equiv.apply_symm_apply, commutatorElement_def]
  group

private theorem comm_zero_iff (e : L ≃ G) (hzero : e 0 = 1) (x y : L) :
    bchComm e x y = 0 ↔ Commute (e x) (e y) := by
  rw [← commutatorElement_eq_one_iff_commute, ← hzero, ← e.injective.eq_iff]
  simp [bchComm]

variable (e : L ≃ G) {n : ℕ} (word : Fin n → LieWord) (coeff : Fin n → k)
  (hdegree : ∀ i, 3 ≤ (word i).degree)
  (hexpand : ∀ x y : L, bchMul e x y = x + y + (2 : k)⁻¹ • ⁅x, y⁆ +
    ∑ i, coeff i • (word i).eval x y)

include hdegree hexpand in
omit [CharZero k] in
private theorem mul_of_lie_zero {x y : L} (h : ⁅x, y⁆ = 0) :
    bchMul e x y = x + y := by
  have hterm (i : Fin n) : (word i).eval x y = 0 :=
    eval_zero_of_lie_zero _ h (by have := hdegree i; omega)
  simp [hexpand, h, hterm]

include hdegree hexpand in
private theorem apply_nat_smul (hzero : e 0 = 1) (x : L) (m : ℕ) :
    e ((m : k) • x) = (e x) ^ m := by
  induction m with
  | zero => simpa using hzero
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul, ← mul_of_lie_zero e word coeff hdegree hexpand
      (x := (m : k) • x) (y := x) (by simp)]
    simp [bchMul, pow_succ, ih]

include hdegree hexpand in
/-- The quadratic coefficient of the antisymmetric part of the BCH law is the bracket. -/
private theorem bracket_of_scaled_swap (x y : L) (f : L →ₗ[k] k)
    (h : ∀ m : ℕ, f (bchMul e ((m : k) • x) ((m : k) • y)) =
      f (bchMul e ((m : k) • y) ((m : k) • x))) : f ⁅x, y⁆ = 0 := by
  classical
  let p (a b : L) : Polynomial k :=
    Polynomial.monomial 1 (f (a + b)) +
      Polynomial.monomial 2 (f ((2 : k)⁻¹ • ⁅a, b⁆)) +
      ∑ i, Polynomial.monomial (word i).degree (f (coeff i • (word i).eval a b))
  have heval (a b : L) (t : k) : (p a b).eval t = f (bchMul e (t • a) (t • b)) := by
    rw [hexpand]
    simp only [p, Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_finsetSum,
      map_add, map_sum, map_smul, smul_eq_mul, smul_lie, lie_smul, eval_smul, pow_one, pow_two]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hpoly : p x y = p y x := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_
    rintro _ ⟨m, rfl⟩
    exact (heval x y (m : k)).trans ((h m).trans (heval y x (m : k)).symm)
  have hcoeff (a b : L) : (p a b).coeff 2 = f ((2 : k)⁻¹ • ⁅a, b⁆) := by
    have hterm (i : Fin n) : (word i).degree ≠ 2 := by have := hdegree i; omega
    simp [p, Polynomial.coeff_monomial, hterm]
  have hc := congrArg (fun q : Polynomial k => q.coeff 2) hpoly
  rw [hcoeff, hcoeff, ← lie_skew y x] at hc
  simp only [map_smul, map_neg, smul_eq_mul, mul_neg] at hc
  have ht : (2 : k) * ((2 : k)⁻¹ * f ⁅x, y⁆) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hc
  rcases mul_eq_zero.mp ht with htwo | hprod
  · norm_num at htwo
  · exact (mul_eq_zero.mp hprod).resolve_left (inv_ne_zero (by norm_num))

include hdegree hexpand in
private theorem lie_of_group_commute (hzero : e 0 = 1) {x y : L}
    (h : Commute (e x) (e y)) : ⁅x, y⁆ = 0 := by
  let b := Module.Free.chooseBasis k L
  apply b.forall_coord_eq_zero_iff.mp
  intro i
  apply bracket_of_scaled_swap e word coeff hdegree hexpand x y
  intro m
  have hm := (h.pow_pow m m).eq
  rw [← apply_nat_smul e word coeff hdegree hexpand hzero x m,
    ← apply_nat_smul e word coeff hdegree hexpand hzero y m] at hm
  exact congrArg (fun g => b.coord i (e.symm g)) hm

include hdegree hexpand in
private theorem bracket_eq_comm_of_triple_zero
    (h : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (x y : L) : ⁅x, y⁆ = bchComm e x y := by
  have hcentral (z : L) : ⁅⁅x, y⁆, z⁆ = 0 := by
    rw [← lie_skew, h, neg_zero]
  have hquad (a b : L) : bchMul e a b = a + b + (2 : k)⁻¹ • ⁅a, b⁆ := by
    have hterm (i : Fin n) : (word i).eval a b = 0 :=
      eval_zero_of_triple_zero _ h (hdegree i) a b
    simp [hexpand, hterm]
  have hmul : bchMul e ⁅x, y⁆ (bchMul e y x) = bchMul e x y := by
    rw [mul_of_lie_zero e word coeff hdegree hexpand (hcentral _), hquad y x, hquad x y,
      ← lie_skew y x, smul_neg]
    let a : L := (2 : k)⁻¹ • ⁅x, y⁆
    have hhalf : a + a = ⁅x, y⁆ := by
      change (2 : k)⁻¹ • ⁅x, y⁆ + (2 : k)⁻¹ • ⁅x, y⁆ = ⁅x, y⁆
      rw [← add_smul, show (2 : k)⁻¹ + (2 : k)⁻¹ = 1 by norm_num, one_smul]
    change ⁅x, y⁆ + (y + x + -a) = x + y + a
    calc
      _ = (a + a) + (y + x + -a) := congrArg (· + (y + x + -a)) hhalf.symm
      _ = _ := by abel
  have he := congrArg e (hmul.trans (mul_comm_mul_rev e x y).symm)
  simp only [bchMul, Equiv.apply_symm_apply] at he
  exact e.injective (mul_right_cancel he)

include hdegree hexpand in
private theorem triple_zero_of_bracket_eq_comm (hzero : e 0 = 1)
    (hinv : ∀ x : L, e (-x) = (e x)⁻¹) (h : ∀ x y : L, ⁅x, y⁆ = bchComm e x y) :
    ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0 := by
  have he (x y : L) : e ⁅x, y⁆ = ⁅e x, e y⁆ := by rw [h]; simp [bchComm]
  have hrepeat (x y : L) : ⁅y, ⁅x, y⁆⁆ = 0 := by
    have hi : ⁅e x, (e y)⁻¹⁆ = (⁅e x, e y⁆)⁻¹ := by
      rw [← hinv, ← he, ← he, lie_neg, hinv]
    have hc := commutatorElement_inv_right (e x) (e y)
    rw [hi, ← commutatorElement_inv (e x) (e y)] at hc
    have hc' : Commute (e y) (⁅e x, e y⁆)⁻¹ := by
      show e y * (⁅e x, e y⁆)⁻¹ = (⁅e x, e y⁆)⁻¹ * e y
      rw [congrArg (fun t => e y * t) hc]
      group
    have hc'' := hc'.inv_right
    rw [inv_inv, ← he] at hc''
    exact lie_of_group_commute e word coeff hdegree hexpand hzero hc''
  have hdiag (x z : L) : ⁅x, ⁅x, z⁆⁆ = 0 := by
    rw [← lie_skew x z, lie_neg, hrepeat, neg_zero]
  have halt (x y z : L) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅x, z⁆⁆ = 0 := by
    rw [add_comm]
    simpa [hdiag] using hdiag (x + y) z
  intro x y z
  have ha : ⁅y, ⁅x, z⁆⁆ = -⁅x, ⁅y, z⁆⁆ :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact halt x y z)
  have hb : ⁅z, ⁅x, y⁆⁆ = ⁅x, ⁅y, z⁆⁆ := by
    have h := halt x z y
    rw [← lie_skew z y, lie_neg] at h
    calc
      _ = ⁅x, ⁅y, z⁆⁆ + (-⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = _ := by rw [h, add_zero]
  have hc : ⁅⁅x, y⁆, z⁆ = -⁅x, ⁅y, z⁆⁆ := by rw [← lie_skew, hb]
  have hj := leibniz_lie x y z
  rw [ha, hc] at hj
  have ht : (3 : k) • ⁅x, ⁅y, z⁆⁆ = 0 := calc
    _ = ⁅x, ⁅y, z⁆⁆ + (⁅x, ⁅y, z⁆⁆ + ⁅x, ⁅y, z⁆⁆) := by
      simp only [show (3 : k) = 1 + (1 + 1) by norm_num, add_smul, one_smul]
    _ = (-⁅x, ⁅y, z⁆⁆ + -⁅x, ⁅y, z⁆⁆) + (⁅x, ⁅y, z⁆⁆ + ⁅x, ⁅y, z⁆⁆) :=
      congrArg (· + (⁅x, ⁅y, z⁆⁆ + ⁅x, ⁅y, z⁆⁆)) hj
    _ = 0 := by abel
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

include hdegree hexpand in
private theorem triple_zero_of_iterated_comm_zero (hzero : e 0 = 1)
    (h : ∀ x y z : L, bchComm e x (bchComm e y z) = 0) :
    ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0 := by
  have hcentral (x y z : L) : ⁅x, bchComm e y z⁆ = 0 :=
    lie_of_group_commute e word coeff hdegree hexpand hzero ((comm_zero_iff e hzero _ _).mp (h x y z))
  have hdiff (y z : L) : bchComm e y z + bchMul e z y = bchMul e y z := by
    have hc : ⁅bchComm e y z, bchMul e z y⁆ = 0 := by
      rw [← lie_skew, hcentral, neg_zero]
    simpa only [mul_of_lie_zero e word coeff hdegree hexpand hc] using mul_comm_mul_rev e y z
  intro x y z
  let b := Module.Free.chooseBasis k L
  apply b.forall_coord_eq_zero_iff.mp
  intro i
  let f : L →ₗ[k] k := b.coord i ∘ₗ (LieAlgebra.ad k L x)
  change f ⁅y, z⁆ = 0
  apply bracket_of_scaled_swap e word coeff hdegree hexpand y z f
  intro m
  rw [← hdiff ((m : k) • y) ((m : k) • z), map_add]
  have hf (u v : L) : f (bchComm e u v) = 0 := by
    change b.coord i ⁅x, bchComm e u v⁆ = 0
    rw [hcentral, map_zero]
  rw [hf, zero_add]

end OMA.P_mo_386764

theorem OMA.solution : type_of% @OMA.S_mo_386764.main := by
  intro k L G _ _ _ _ _ e hzero hinv n word coeff hdegree hexpand
  open OMA.P_mo_386764 in
  refine ⟨bracket_eq_comm_of_triple_zero e word coeff hdegree hexpand, ?_,
    triple_zero_of_iterated_comm_zero e word coeff hdegree hexpand hzero⟩
  intro h x y z
  rw [← h y z, ← h x ⁅y, z⁆]
  exact triple_zero_of_bracket_eq_comm e word coeff hdegree hexpand hzero hinv h x y z
