import OMAStatements.S_mo_133947
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA.P_mo_133947
open Polynomial

theorem poly_key {K : Type} [Field K] (q : ℕ) (hp : ((q + 3 : ℕ) : K) = 0)
    (f g h k : K[X]) (hfg : IsCoprime f g) (hk : k ≠ 0)
    (e : h ^ (q + 3) * g ^ (q + 3) = k ^ (q + 3) * (f * g ^ (q + 2) - X * f ^ (q + 3))) :
    f = 0 := by
  have d0 : ∀ a : K[X], derivative (a ^ (q + 3)) = 0 := by
    intro a; rw [derivative_pow, hp]; simp
  have hq2 : ((q + 2 : ℕ) : K) = -1 := by
    have h1 := hp; push_cast at h1 ⊢; linear_combination h1
  have e' := congrArg derivative e
  rw [← mul_pow, d0, derivative_mul, d0, zero_mul, zero_add] at e'
  have hQ : derivative (f * g ^ (q + 2) - X * f ^ (q + 3)) = 0 := by
    rcases mul_eq_zero.mp e'.symm with h0 | h0
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h0) hk
    · exact h0
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_pow, derivative_X, d0, hq2,
    show q + 2 - 1 = q + 1 by omega] at hQ
  simp only [map_neg, map_one, mul_zero, add_zero, one_mul, neg_one_mul] at hQ
  have hdvd : g ∣ f ^ (q + 3) :=
    ⟨g ^ q * (derivative f * g - f * derivative g), by linear_combination -hQ⟩
  have hu : IsUnit g := (hfg.pow_left (m := q + 3)).isUnit_of_dvd' hdvd dvd_rfl
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [derivative_C] at hQ
  have hf : f ^ (q + 3) = C c ^ (q + 2) * derivative f := by linear_combination -hQ
  by_contra hf0
  by_cases hd : derivative f = 0
  · rw [hd, mul_zero] at hf
    exact hf0 (pow_eq_zero_iff (by omega) |>.mp hf)
  · have hn : f.natDegree ≠ 0 := by
      intro hn
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, derivative_C] at hd
      exact hd rfl
    have hlt := Polynomial.natDegree_derivative_lt hn
    have h1 : (f ^ (q + 3)).natDegree = (q + 3) * f.natDegree := natDegree_pow f (q + 3)
    have h2 : (C c ^ (q + 2) * derivative f).natDegree = (derivative f).natDegree := by
      rw [← C_pow, natDegree_C_mul (pow_ne_zero _ hc.ne_zero)]
    rw [hf, h2] at h1
    have : f.natDegree ≤ (q + 3) * f.natDegree := Nat.le_mul_of_pos_left _ (by omega)
    omega

end OMA.P_mo_133947

open Polynomial in
/-- (1) clear denominators, differentiate (p-th powers die) and use coprimality/degrees;
(2) u ↦ (u^p, u - α u^p) with inverse (x, y) ↦ y + α x by Frobenius additivity. -/
theorem OMA.solution : type_of% @OMA.S_mo_133947.main := by
  intro k₀ _ p _ _ hp2
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  haveI : CharP (RatFunc k₀) (q + 3) :=
    charP_of_injective_algebraMap (algebraMap k₀ (RatFunc k₀)).injective (q + 3)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hxeq := RatFunc.num_div_denom x
    have hyeq := RatFunc.num_div_denom y
    set f := x.num
    set g := x.denom
    set h := y.num
    set k := y.denom
    have hg : (algebraMap k₀[X] (RatFunc k₀) g) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k₀)).mpr (RatFunc.denom_ne_zero x)
    have hk : (algebraMap k₀[X] (RatFunc k₀) k) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k₀)).mpr (RatFunc.denom_ne_zero y)
    have e : h ^ (q + 3) * g ^ (q + 3) = k ^ (q + 3) * (f * g ^ (q + 2) - X * f ^ (q + 3)) := by
      apply RatFunc.algebraMap_injective k₀
      simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
      rw [← hxeq, ← hyeq] at hxy
      rw [div_pow, div_pow] at hxy
      field_simp at hxy
      apply mul_left_cancel₀ hg
      linear_combination hxy
    have hf0 : f = 0 := OMA.P_mo_133947.poly_key q (CharP.cast_eq_zero k₀ (q + 3)) f g h k
      (RatFunc.isCoprime_num_denom x) (RatFunc.denom_ne_zero y) e
    have hx0 : x = 0 := RatFunc.num_eq_zero_iff.mp hf0
    refine ⟨hx0, ?_⟩
    rw [hx0] at hxy
    simp at hxy
    exact hxy
  · intro L _ _ α hα
    haveI : CharP L (q + 3) :=
      charP_of_injective_algebraMap (algebraMap (RatFunc k₀) L).injective (q + 3)
    haveI : Fact (q + 3).Prime := ‹_›
    set T := algebraMap (RatFunc k₀) L RatFunc.X
    refine ⟨{
      toFun := fun z => ⟨(z ^ (q + 3), z - α * z ^ (q + 3)), by
        show (z - α * z ^ (q + 3)) ^ (q + 3) = z ^ (q + 3) - T * (z ^ (q + 3)) ^ (q + 3)
        rw [sub_pow_char, mul_pow, hα]⟩
      invFun := fun r => r.1.2 + α * r.1.1
      left_inv := fun z => by simp
      right_inv := fun r => by
        obtain ⟨⟨x, y⟩, hr⟩ := r
        have hr' : y ^ (q + 3) = x - T * x ^ (q + 3) := hr
        have hz : (y + α * x) ^ (q + 3) = x := by
          rw [add_pow_char, mul_pow, hα, hr']; ring
        apply Subtype.ext
        simp only [hz]
        ext <;> simp }⟩
