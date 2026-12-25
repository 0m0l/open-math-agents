import OMAStatements.S_mo_432791
import Mathlib

namespace OMA.P_mo_432791

open OMA.S_mo_432791

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_eq_one_iff (r : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = 1 ↔ ∃ n : ℤ, r = n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc : (r : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi (by linear_combination hn)
    exact_mod_cast hc
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

private lemma iter_mul (f : ℂ) {m : ℕ} (c : Fin m → ℂ) (k : ℕ) (z : Fin m → ℂ) :
    (fun w : Fin m → ℂ => fun i => c i * w i)^[k] z = fun i => c i ^ k * z i := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i; rw [pow_succ']; ring

private lemma sum_nontriv_roots (a : ℕ) (ha : 2 ≤ a) :
    ∑ j : Fin (a - 1), Complex.exp (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℂ) / (a : ℂ))) = -1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 / (a : ℝ) : ℝ) : ℂ))
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := (exp_two_pi_I_eq_one_iff (1 / (a : ℝ))).mp h
    have hpos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hmul : (n : ℝ) * (a : ℝ) = 1 := by field_simp [hpos.ne'] at hn; linarith
    have hz : n * (a : ℤ) = 1 := by exact_mod_cast hmul
    have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast ha
    by_cases hn0 : n ≤ 0 <;> nlinarith
  have hζ_pow : ζ ^ a = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have heq : (a : ℂ) * (2 * Real.pi * Complex.I * ((1 / (a : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) := by
      push_cast; field_simp [ha0]
    rw [heq]
    exact (exp_two_pi_I_eq_one_iff 1).mpr ⟨1, by norm_num⟩
  have hgeom : ∑ k ∈ Finset.range a, ζ ^ k = 0 := by
    have h := geom_sum_mul ζ a
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hpow : ∀ k : ℕ, ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (a : ℂ))) := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsplit : ∑ k ∈ Finset.range a, ζ ^ k =
      1 + ∑ j : Fin (a - 1), Complex.exp (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℂ) / (a : ℂ))) := by
    have ha_eq : a = (a - 1) + 1 := by omega
    rw [show (∑ k ∈ Finset.range a, ζ ^ k) = ∑ k ∈ Finset.range ((a - 1) + 1), ζ ^ k by
      rw [← ha_eq], Finset.sum_range_succ']
    simp only [pow_zero, add_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * Real.pi * Complex.I * (((k + 1 : ℕ) : ℂ) / (a : ℂ))))]
    apply Finset.sum_congr rfl; intro k _
    rw [hpow (k + 1)]
  rw [hsplit] at hgeom
  linear_combination hgeom

end OMA.P_mo_432791

open OMA.P_mo_432791 OMA.S_mo_432791 in
theorem OMA.solution : type_of% @OMA.S_mo_432791.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sum_nontriv_roots, ?_⟩
  · intro m P z hne
    unfold milnorMap
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hne)]
  · intro m w d t z
    apply Finset.sum_congr rfl; intro i _
    unfold monodromyFlow
    have heq : (w i : ℂ) * (t : ℂ) / (d : ℂ) = (((w i : ℝ) * t / (d : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, heq, norm_exp_two_pi_I_mul_real, one_mul]
  · intro m w d P hd hhom t z
    let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) / (d : ℂ)))
    have hflow : monodromyFlow w d t z = fun i => c ^ w i * z i := by
      funext i; unfold monodromyFlow; dsimp only [c]
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hcd : c ^ d = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      dsimp only [c]; rw [← Complex.exp_nat_mul]; congr 1; field_simp [hd0]
    have hP : P (monodromyFlow w d t z) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * P z := by
      rw [hflow, hhom c z, hcd]
    refine ⟨hP, fun hne => ?_⟩
    unfold milnorMap
    rw [hP, norm_mul, norm_exp_two_pi_I_mul_real, one_mul, mul_div_assoc]
  · intro m w d hd z
    have h := iter_mul 1 (fun i : Fin m => Complex.exp (2 * Real.pi * Complex.I * ((w i : ℂ) * (1 : ℂ) / (d : ℂ)))) d z
    change (fun w0 : Fin m → ℂ => fun i => Complex.exp (2 * Real.pi * Complex.I * ((w i : ℂ) * (1 : ℂ) / (d : ℂ))) * w0 i)^[d] z = z
    rw [h]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    funext i
    rw [← Complex.exp_nat_mul]
    have heq : (d : ℂ) * (2 * Real.pi * Complex.I * ((w i : ℂ) * 1 / (d : ℂ))) =
        2 * Real.pi * Complex.I * ((w i : ℝ) : ℂ) := by
      push_cast; field_simp [hd0]
    rw [heq, (exp_two_pi_I_eq_one_iff (w i : ℝ)).mpr ⟨w i, by push_cast; rfl⟩, one_mul]
  · intro m a ha c z
    unfold brieskornFun
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_pow, ← pow_mul]
    have hdvd : a i ∣ ∏ j : Fin m, a j := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [Nat.div_mul_cancel hdvd]
  · intro m a k ha
    let ζ : Fin m → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I / (a i : ℂ))
    have hiter : ∀ z : Fin m → ℂ, (fun w : Fin m → ℂ => fun i => ζ i * w i)^[k] z = fun i => ζ i ^ k * z i :=
      fun z => iter_mul 1 ζ k z
    constructor
    · intro h i
      have hi := congrFun (h (Pi.single i 1)) i
      rw [hiter] at hi
      simp only [Pi.single_eq_same, mul_one] at hi
      dsimp only [ζ] at hi
      rw [← Complex.exp_nat_mul] at hi
      have heq : (k : ℂ) * (2 * Real.pi * Complex.I / (a i : ℂ)) =
          2 * Real.pi * Complex.I * (((k : ℝ) / (a i : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, exp_two_pi_I_eq_one_iff] at hi
      obtain ⟨n, hn⟩ := hi
      have hapos : (0 : ℝ) < a i := by exact_mod_cast (by have := ha i; omega : 0 < a i)
      have hmul : (k : ℝ) = (n : ℝ) * (a i : ℝ) := by field_simp [hapos.ne'] at hn; linarith
      have hz : (k : ℤ) = n * (a i : ℤ) := by exact_mod_cast hmul
      have hdiv : (a i : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
      exact_mod_cast hdiv
    · intro hdvd z
      rw [hiter]
      funext i
      rcases hdvd i with ⟨q, hq⟩
      have ha0 : (a i : ℂ) ≠ 0 := by exact_mod_cast (by have := ha i; omega : a i ≠ 0)
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have heq : (k : ℂ) * (2 * Real.pi * Complex.I / (a i : ℂ)) =
          2 * Real.pi * Complex.I * ((q : ℝ) : ℂ) := by
        rw [hq]; push_cast; field_simp [ha0]
      rw [heq, (exp_two_pi_I_eq_one_iff (q : ℝ)).mpr ⟨q, by push_cast; rfl⟩, one_mul]
  · intro m a hm ha
    have htr : brieskornMonodromyTrace a = (-1 : ℂ) ^ m := by
      unfold brieskornMonodromyTrace
      have hf := (Fintype.prod_sum (fun (i : Fin m) (j : Fin (a i - 1)) =>
        Complex.exp (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℂ) / (a i : ℂ))))).symm
      rw [hf]
      have hfact : ∀ i : Fin m,
          ∑ j : Fin (a i - 1), Complex.exp (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℂ) / (a i : ℂ))) = -1 :=
        fun i => sum_nontriv_roots (a i) (ha i)
      simp_rw [hfact, Finset.prod_const, Finset.card_fin]
    refine ⟨htr, ?_⟩
    rw [htr, ← pow_add, show m - 1 + m = 2 * (m - 1) + 1 by omega, pow_add, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
    norm_num
