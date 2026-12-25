import OMAStatements.S_mo_280144
import Mathlib

namespace OMA_Helpers

lemma doubling {R : Type} [CommRing R] (x y : R) (hx : x^2 = 0) (k : ℕ) :
    (y+x+x)^k + y^k = (y+x)^k + (y+x)^k := by
  have aux (i : ℕ) : x * (y+x)^i = x * y^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih]
      linear_combination y^i * hx
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination (y+x+x) * ih + 2 * aux k

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_280144.main := by
  intro n m hn hm C R V _ _ _ target source f ι q c degree A B a b
    hA hB ht hd hf ha hb hc hq hp
  have hm' : 1 < m := by omega
  have hia : (ι a)^2 = 0 := by rw [← ha, ← map_pow, hA, map_zero]
  have hib : (ι b)^(2*m) = 0 := by rw [← hb, ← map_pow, hm, hB, map_zero]
  have vanishes (v : V) (hv : (ι v)^(2*m) = 0) : q v = 0 := by
    by_contra hv'
    have h := hq v
    rw [hv, map_zero] at h
    exact mul_ne_zero hc (pow_ne_zero m hv') h.symm
  have qa : q a = 0 := vanishes a (by
    rw [pow_mul, hia, zero_pow (by omega : m ≠ 0)])
  have hne : source ((ι (b+a))^(2*m)) ≠ 0 := by
    rw [map_add, ← hb, ← ha, add_comm (f B), ← map_add, ← map_pow, hm, hf]
    exact mul_ne_zero hd ht
  have qne : c * q (b+a)^m ≠ 0 := by rwa [← hq]
  have hdouble := hp (b+a) a
  rw [add_sub_cancel_right, vanishes b hib, add_zero, qa, mul_zero, add_zero] at hdouble
  have h := congrArg source (OMA_Helpers.doubling (ι a) (ι b) hia (2*m))
  rw [hib, add_zero, map_add, ← map_add ι b a, ← map_add ι, hq, hq,
    hdouble, mul_pow] at h
  have heq : (2 : ℚ)^m = 2 := by
    apply mul_right_cancel₀ qne
    linear_combination h
  have hlt : (2 : ℚ)^1 < 2^m := pow_lt_pow_right₀ (by norm_num) hm'
  rw [pow_one, heq] at hlt
  exact lt_irrefl _ hlt
