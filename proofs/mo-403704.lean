import OMAStatements.S_mo_403704
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open OMA.S_mo_403704
open Polynomial

namespace OMA.P_mo_403704

noncomputable def F : List ℚ → ℚ[X]
  | [] => 0
  | a :: p => C a + X * F p

@[simp] lemma fe (p : List ℚ) (x : ℚ) : (F p).eval x = eval p x := by
  induction p <;> simp_all [F, OMA.S_mo_403704.eval]

@[simp] lemma fa (p q : List ℚ) : F (polyAdd p q) = F p + F q := by
  induction p generalizing q with
  | nil => simp [polyAdd, F]
  | cons a p ih => cases q <;> simp [polyAdd, F, ih, map_add] <;> ring

@[simp] lemma fs (a : ℚ) (p : List ℚ) : F (polySmul a p) = C a * F p := by
  induction p <;> simp_all [polySmul, F, map_mul] <;> ring

@[simp] lemma fm (p q : List ℚ) : F (polyMul p q) = F p * F q := by
  induction p <;> simp_all [polyMul, F] <;> ring

@[simp] lemma ft (s : ℚ) (p : List ℚ) :
    F (polyShift s p) = (F p).comp (X + C s) := by
  induction p <;> simp_all [polyShift, F, add_comp, mul_comp] <;> ring <;> simp

@[simp] lemma fdAux (k : ℕ) (p : List ℚ) :
    F (derivAux k p) = C (k : ℚ) * F p + X * derivative (F p) := by
  induction p generalizing k <;>
    simp_all [derivAux, F, derivative_mul, Nat.cast_add, map_add, map_mul] <;> ring

@[simp] lemma fd (p : List ℚ) : F (deriv p) = derivative (F p) := by
  cases p <;> simp [deriv, F, derivative_mul, add_comm]

lemma antiAux (k : ℕ) (p : List ℚ) : derivAux (k + 1) (antiDerivAux k p) = p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    simp only [antiDerivAux, derivAux, ih, div_mul_cancel₀ _ (show ((k + 1 : ℕ) : ℚ) ≠ 0 by positivity)]

@[simp] lemma da (p : List ℚ) : derivative (F (antiDeriv p)) = F p := by
  rw [← fd]
  exact congrArg F (antiAux 0 p)

@[simp] lemma ae (p : List ℚ) : (F (antiDeriv p)).eval 0 = 0 := by
  simp only [antiDeriv, F, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]

lemma reconstruct {p q : ℚ[X]} (h : derivative p = derivative q) :
    p = C (p.eval 0 - q.eval 0) + q := by
  have hc : derivative (p - q) = 0 := by simp [h]
  have := eq_C_of_derivative_eq_zero hc
  rw [coeff_zero_eq_eval_zero, eval_sub] at this
  linear_combination this

@[simp] lemma fb (n : ℕ) : F (bernoulliPoly n) = Polynomial.bernoulli n := by
  induction n with
  | zero => simp [bernoulliPoly, F, Polynomial.bernoulli_zero]
  | succ n ih =>
    let q := polySmul ((n + 1 : ℕ) : ℚ) (antiDeriv (bernoulliPoly n))
    let b := Polynomial.bernoulli (n + 1)
    have hq : derivative (F q) = derivative b := by
      simp [q, b, derivative_mul, ih, derivative_bernoulli_add_one, Nat.cast_add]
    have hq0 : (F q).eval 0 = 0 := by simp only [q, fs, eval_mul, ae, mul_zero]
    have hb : F q = C (-b.eval 0) + b := by simpa [hq0] using reconstruct hq
    let r : ℚ := ((n + 2 : ℕ) : ℚ)⁻¹
    let a := C r * Polynomial.bernoulli (n + 2) - C (b.eval 0) * X
    have ha : derivative a = F q := by
      rw [hb]
      simp only [a, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, derivative_bernoulli_add_one]
      have hn : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hm : C r * ((n + 1 : ℕ) + 1 : ℚ[X]) = 1 := by
        rw [show ((n + 1 : ℕ) : ℚ[X]) + 1 = ((n + 2 : ℕ) : ℚ[X]) by push_cast; ring,
          ← C_eq_natCast, ← map_mul]
        change C ((((n + 2 : ℕ) : ℚ)⁻¹) * ((n + 2 : ℕ) : ℚ)) = 1
        rw [inv_mul_cancel₀ hn, C_1]
      rw [← mul_assoc, hm, one_mul, sub_eq_add_neg, map_neg, add_comm]
    have hz := reconstruct (show derivative (F (antiDeriv q)) = derivative a by simp [ha])
    have hone : (Polynomial.bernoulli (n + 2)).eval 1 =
        (Polynomial.bernoulli (n + 2)).eval 0 := by
      simpa using bernoulli_eval_one_add (n + 2) 0
    have hint : eval (antiDeriv q) 1 = -b.eval 0 := by
      rw [← fe, hz]
      simp only [ae]
      simp [a, hone] <;> ring
    change F (polyAdd [-eval (antiDeriv q) 1] q) = b
    rw [fa, hint, neg_neg, hb]
    simp [F, ← map_add, ← add_assoc]

noncomputable def shift (s : ℚ) (p : ℚ[X]) := p.comp (X + C s)
noncomputable def delta (p : ℚ[X]) := shift (1 / 2) p - shift (-1 / 2) p

@[simp] lemma fdelta (p : List ℚ) : F (centralDiff p) = delta (F p) := by
  simp [centralDiff, delta, shift, sub_eq_add_neg]

@[simp] lemma ed (p : ℚ[X]) (x : ℚ) :
    (delta p).eval x = p.eval (x + 1 / 2) - p.eval (x - 1 / 2) := by
  simp only [delta, shift, eval_sub, eval_comp, eval_add, eval_X, eval_C]
  rw [show x + (-1 / 2) = x - 1 / 2 by ring]

lemma db (n : ℕ) (x : ℚ) :
    (Polynomial.bernoulli (n + 1)).eval (x + 1) -
      (Polynomial.bernoulli (n + 1)).eval x = (n + 1 : ℚ) * x ^ n := by
  rw [add_comm x 1, bernoulli_eval_one_add]
  simp

lemma invRight (k : ℕ) (p : List ℚ) (x : ℚ) :
    (delta (F (centralDiffInvAux k p))).eval x = x ^ k * (F p).eval x := by
  induction p generalizing k with
  | nil => simp [centralDiffInvAux, F]
  | cons a p ih =>
    have step := db k x
    simp only [centralDiffInvAux, fa, fs, ft, fb, ed, eval_add, eval_mul, eval_C, eval_comp,
      eval_X, F, show x + 1 / 2 + 1 / 2 = x + 1 by ring,
      show x - 1 / 2 + 1 / 2 = x by ring]
    rw [show x ^ k * (a + x * (F p).eval x) =
      x ^ k * a + x ^ (k + 1) * (F p).eval x by rw [pow_succ]; ring, ← ih (k + 1), ed]
    push_cast
    have hc : a / ((k : ℚ) + 1) *
        ((Polynomial.bernoulli (k + 1)).eval (x + 1) -
          (Polynomial.bernoulli (k + 1)).eval x) = x ^ k * a := by
      rw [step, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    linear_combination hc

@[simp] lemma fmon (n : ℕ) : F (OMA.S_mo_403704.monomial n) = X ^ n := by
  induction n <;> simp_all [OMA.S_mo_403704.monomial, F, pow_succ, mul_comm]

lemma antiPow {p : List ℚ} {n : ℕ} {a : ℚ} (h : F p = C a * X ^ n) :
    F (antiDeriv p) = C (a / (n + 1)) * X ^ (n + 1) := by
  have hd : derivative (F (antiDeriv p)) =
      derivative (C (a / (n + 1)) * X ^ (n + 1)) := by
    rw [da, h]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow_succ]
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (by positivity)]
  simpa only [ae, eval_mul, eval_C, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n),
    mul_zero, sub_zero, C_0, zero_add] using reconstruct hd

lemma dmon (k n : ℕ) :
    derivative (F (centralDiffInvAux k (OMA.S_mo_403704.monomial n))) =
      shift (1 / 2) (Polynomial.bernoulli (k + n)) := by
  induction n generalizing k with
  | zero =>
    simp only [OMA.S_mo_403704.monomial, centralDiffInvAux, fa, fs, ft, fb, F, add_zero,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, derivative_add,
      derivative_X, derivative_bernoulli_add_one, mul_comp, add_comp, natCast_comp, one_comp,
      mul_one, one_mul, shift]
    have hc : C (1 / ((k + 1 : ℕ) : ℚ)) * ((k : ℚ[X]) + 1) = 1 := by
      rw [← Nat.cast_succ (R := ℚ[X]) k, ← C_eq_natCast, ← map_mul,
        div_mul_cancel₀ _ (by positivity), C_1]
    rw [← mul_assoc, hc, one_mul]
  | succ n ih =>
    simpa only [OMA.S_mo_403704.monomial, centralDiffInvAux, fa, fs, zero_div, C_0, zero_mul,
      zero_add, Nat.add_right_comm, Nat.add_assoc] using ih (k + 1)

lemma deltaBase (a : ℚ) (p : ℚ[X]) :
    delta (C a * X + p) = C a + delta p := by
  apply Polynomial.funext
  intro x
  simp only [ed, eval_add, eval_mul, eval_C, eval_X]
  ring

lemma deltaConst (a : ℚ) (p : ℚ[X]) : delta (C a + p) = delta p := by
  apply Polynomial.funext
  intro x
  simp only [ed, eval_add, eval_C]
  ring

lemma phiF (c : ℚ) (f : List ℚ) :
    F (phi c f) = delta (C c * X + F (antiDeriv (antiDeriv f))) := by
  simp [phi, F, deltaBase]

lemma psiPhiRight (P : List ℚ) : F (phi (psi P).1 (psi P).2) = F P := by
  let q := centralDiffInv P
  have h₁ : derivative (F q) = C ((derivative (F q)).eval 0) +
      F (antiDeriv (deriv (deriv q))) := by
    have h := reconstruct (p := derivative (F q)) (q := F (antiDeriv (deriv (deriv q))))
      (by simp only [da, fd])
    simpa only [ae, sub_zero] using h
  have h₂ : F q = C ((F q).eval 0) +
      (C ((derivative (F q)).eval 0) * X + F (antiDeriv (antiDeriv (deriv (deriv q))))) := by
    have h := reconstruct (p := F q)
      (q := C ((derivative (F q)).eval 0) * X + F (antiDeriv (antiDeriv (deriv (deriv q)))))
      (by simpa only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, da] using h₁)
    simpa only [eval_add, eval_mul, eval_C, eval_X, ae, mul_zero, add_zero, sub_zero] using h
  change F (phi (eval (deriv q) 0) (deriv (deriv q))) = F P
  rw [phiF, ← fe, fd, ← deltaConst ((F q).eval 0), ← h₂]
  apply Polynomial.funext
  intro x
  simpa only [q, centralDiffInv, pow_zero, one_mul] using invRight 0 P x

lemma deltaKernel {p : ℚ[X]} (h : delta p = 0) : p = C (p.eval 0) := by
  have hs (x : ℚ) : p.eval (x + 1) = p.eval x := by
    have he := congrArg (Polynomial.eval (x + 1 / 2)) h
    simpa only [ed, eval_zero, sub_eq_zero,
      show x + 1 / 2 + 1 / 2 = x + 1 by ring,
      show x + 1 / 2 - 1 / 2 = x by ring] using he
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro x ⟨n, rfl⟩
  change p.eval (n : ℚ) = (C (p.eval 0)).eval (n : ℚ)
  rw [eval_C]
  induction n with
  | zero => simp
  | succ n ih => simpa only [Nat.cast_succ, hs] using ih

lemma deltaSub (p q : ℚ[X]) : delta (p - q) = delta p - delta q := by
  apply Polynomial.funext
  intro x
  simp only [ed, eval_sub]
  ring

lemma eqv (p q : List ℚ) : polyEq p q ↔ F p = F q :=
  ⟨fun h => Polynomial.funext fun x => by simpa only [fe] using h x,
    fun h x => by rw [← fe, ← fe, h]⟩

lemma left (c : ℚ) (f : List ℚ) : extEq (psi (phi c f)) (c, f) := by
  let u := psi (phi c f)
  let p := C u.1 * X + F (antiDeriv (antiDeriv u.2))
  let q := C c * X + F (antiDeriv (antiDeriv f))
  have hd : delta p = delta q := by simpa only [p, q, u, ← phiF] using psiPhiRight (phi c f)
  have hk := deltaKernel (p := p - q) (by rw [deltaSub, hd, sub_self])
  have h := congrArg derivative hk
  simp only [derivative_sub, derivative_C, sub_eq_zero, p, q, derivative_add, derivative_mul,
    zero_mul, zero_add, derivative_X, mul_one, da] at h
  refine ⟨?_, (eqv _ _).2 ?_⟩
  · simpa only [eval_add, eval_C, ae, add_zero] using congrArg (Polynomial.eval 0) h
  · simpa only [derivative_add, derivative_C, da, zero_add] using congrArg derivative h

lemma psiEq {p q : List ℚ} (h : F p = F q) : extEq (psi p) (psi q) := by
  have hh : delta (F (centralDiffInv p) - F (centralDiffInv q)) = 0 := by
    rw [deltaSub, sub_eq_zero]
    apply Polynomial.funext
    intro x
    simpa only [centralDiffInv, invRight, pow_zero, one_mul, h]
  have hd := congrArg derivative (deltaKernel hh)
  simp only [derivative_sub, derivative_C, sub_eq_zero] at hd
  exact ⟨by simpa only [psi, ← fe, fd] using congrArg (Polynomial.eval 0) hd,
    (eqv _ _).2 (by simpa only [psi, fd] using congrArg derivative hd)⟩

end OMA.P_mo_403704

open OMA.P_mo_403704

theorem OMA.solution : type_of% @OMA.S_mo_403704.main := by
  refine ⟨fun n x => ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, left⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [← fe, fd, fb, derivative_bernoulli_add_one, eval_mul,
      eval_add, eval_natCast, eval_one, Nat.cast_add, Nat.cast_one]
  · simpa only [fe, fb, ← fe, Nat.cast_add, Nat.cast_one] using db n x
  · intro n t
    have h := antiPow (a := 1) (n := n) (p := OMA.S_mo_403704.monomial n) (by simp)
    have hh := antiPow h
    rw [← fe, phiF, C_0, zero_mul, zero_add, hh, ed]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  · intro n
    simp only [psi, centralDiffInv, ← fe, fd, dmon, zero_add, fb, shift, eval_comp,
      eval_add, eval_X, eval_C]
  · intro n x
    simp only [psi, centralDiffInv, ← fe, fd, dmon, zero_add, fb, shift, derivative_comp,
      derivative_add, derivative_X, derivative_C, add_zero, mul_one, one_mul,
      derivative_bernoulli_add_one, mul_comp, natCast_comp, eval_mul, eval_comp,
      eval_add, eval_X, eval_C, eval_natCast, eval_one, Nat.cast_add, Nat.cast_one]
  · intro P x
    simpa only [centralDiffInv, ← fe, fdelta, pow_zero, one_mul] using invRight 0 P x
  · exact fun P => (eqv _ _).2 (psiPhiRight P)
  · intro u v
    apply psiEq
    simp only [fm, mul_comm]
  · intro u v w
    apply psiEq
    simp only [fm, umbralMul, psiPhiRight, mul_assoc]
  · intro u
    have h : F (phi 1 []) = 1 := by
      apply Polynomial.funext
      intro x
      norm_num [phiF, deltaBase, antiDeriv, antiDerivAux, F, ed]
    refine ⟨?_, ?_⟩
    · exact (psiEq (by rw [fm]; simpa only [h, one_mul] :
        F (polyMul (phi 1 []) (phi u.1 u.2)) = F (phi u.1 u.2))).1.trans (left u.1 u.2).1
    · exact fun x => ((psiEq (by rw [fm]; simpa only [h, one_mul] :
        F (polyMul (phi 1 []) (phi u.1 u.2)) = F (phi u.1 u.2))).2 x).trans
          ((left u.1 u.2).2 x)
  · exact fun u v => (eqv _ _).2 (psiPhiRight _)
  · constructor
    · decide +kernel
    · intro x
      have h : (umbralMul (0, [0, 1]) (0, [0, 1])).2 =
          [0, -1 / 6, 0, 1, 0, 0, 0, 0, 0] := by decide +kernel
      rw [h]
      simp [OMA.S_mo_403704.eval]
  · constructor
    · decide +kernel
    · intro x
      have h : (umbralMul (0, [-4, 1, -3, 2]) (0, [1, -3, 2])).2 =
          [-113 / 120, -63 / 10, 1007 / 60, -41 / 3, 10, -17 / 2, 7 / 3, 0, 0, 0, 0, 0] := by
        decide +kernel
      rw [h]
      simp [OMA.S_mo_403704.eval]
