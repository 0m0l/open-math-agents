import OMAStatements.S_mo_180636
import Mathlib
open OMA.S_mo_180636
private theorem T (n k : ℕ) (c : ℕ → ℕ → ZMod 2) (s t : R) :
 (s*t*(s+t))^k * bj n k c s t = (s*t*(s+t))^n * bm n k c t s := by
 unfold bj bm
 rw [Finset.mul_sum, Finset.mul_sum]
 refine Finset.sum_congr rfl fun j hj => ?_
 simp only [terms, Finset.mem_filter, Finset.mem_range] at hj
 rw [show t^2+t*s = t*(s+t) by ring, show s*t*(s+t) = s*(t*(s+t)) by ring]
 generalize t*(s+t) = u
 simp only [mul_pow, ← pow_mul]
 have e1 : k+(n+j-(k-j)) = n+2*j := by omega
 have e2 : k+(n-j) = n+(k-j) := by omega
 rw [show ∀ p q : ℕ, s^k*u^k*(u^q*s^p*MvPolynomial.C (c (k-j) j)) = s^(k+p)*u^(k+q)*MvPolynomial.C (c (k-j) j) by intros; simp only [pow_add]; ring, e1, e2]
 simp only [pow_add]; ring

theorem OMA.solution : type_of% @OMA.S_mo_180636.main := by
 intro n k c
 dsimp only
 have hd : (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) : R) ≠ 0 := by
  refine mul_ne_zero (by simp) fun hz => ?_
  simpa using congrArg (MvPolynomial.eval fun i : Fin 2 => if i=0 then (1 : ZMod 2) else 0) hz
 have h1 := T n k c (.X 0) (.X 1)
 have h2 := T n k c (.X 1) (.X 0)
 rw [mul_comm (MvPolynomial.X 1), add_comm (MvPolynomial.X 1)] at h2
 constructor <;> intro h
 · exact mul_left_cancel₀ (pow_ne_zero k hd) (by rw [h1, h2, h])
 · exact mul_left_cancel₀ (pow_ne_zero n hd) (by rw [← h2, ← h1, h])
