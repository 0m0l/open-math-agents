import OMAStatements.S_mo_59088
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  have h1 : ∀ x y : K, OMA.S_mo_59088.onCurve x y →
      OMA.S_mo_59088.onCurve (x^5) (y^5) := by
    intro x y h
    unfold OMA.S_mo_59088.onCurve at *
    have : (y^2)^5 = (x^5 - x)^5 := by rw [h]
    rw [sub_pow_expChar] at this
    rw [← pow_mul, mul_comm, pow_mul, this, ← pow_mul]
  refine ⟨h1, ?_⟩
  intro J _ aj F hne hinj hF
  have h00 : OMA.S_mo_59088.onCurve (0:K) 0 := by
    unfold OMA.S_mo_59088.onCurve; ring
  have hit : ∀ n : ℕ, ∀ x y, OMA.S_mo_59088.onCurve x y →
      F^[n] (aj x y) = aj (x^(5^n)) (y^(5^n)) ∧
        OMA.S_mo_59088.onCurve (x^(5^n)) (y^(5^n)) := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h
    | succ n ih =>
      intro x y h
      obtain ⟨e, c⟩ := ih x y h
      have ex : x^(5^(n+1)) = (x^(5^n))^5 := by rw [pow_succ, pow_mul]
      have ey : y^(5^(n+1)) = (y^(5^n))^5 := by rw [pow_succ, pow_mul]
      rw [Function.iterate_succ_apply', e, hF _ _ c, ex, ey]
      exact ⟨rfl, h1 _ _ c⟩
  refine ⟨⟨aj 0 0, ?_⟩, fun x y h => ⟨_, _, h1 x y h, hF x y h⟩, ?_⟩
  · rw [hF _ _ h00]
    have := h1 0 0 h00
    simpa using hne _ _ this
  intro n hn
  by_contra hall
  push_neg at hall
  have hx : ∀ x : K, x^(5^n) = x := by
    intro x
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x^5 - x) (by norm_num : 0 < 2)
    have c : OMA.S_mo_59088.onCurve x z := hz
    obtain ⟨e, c'⟩ := hit n x z c
    exact hinj _ _ _ _ c' c (e ▸ hall x z c)
  have hp : (X^(5^n) : K[X]) = X := Polynomial.funext (by intro r; simp [hx])
  have := congrArg natDegree hp
  rw [natDegree_X_pow, natDegree_X] at this
  have : 1 < 5^n := Nat.one_lt_pow (by omega) (by norm_num)
  omega
