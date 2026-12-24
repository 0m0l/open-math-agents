import OMAStatements.S_mo_303557
import Mathlib

namespace OMA_H_S
open OMA.S_mo_303557

theorem cs (N : ℕ) (hN : 0 < N) (j : ℤ) (h1 : -(2 * (N:ℤ)) < j) (h2 : j < 2 * N) (h0 : j ≠ 0) :
    ∑ n ∈ Finset.range N, Real.cos (n * (Real.pi * j / N)) = (1 - Real.cos (j * Real.pi)) / 2 := by
  set θ := Real.pi * j / N with hθ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : Real.sin (θ/2) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
    have : (j:ℝ) = m * (2 * N) := by
      rw [hθ] at hm
      field_simp at hm
      have := Real.pi_pos
      nlinarith [hm]
    have : j = m * (2 * N) := by exact_mod_cast this
    have hm1 : -1 < m := by nlinarith
    have hm2 : m < 1 := by nlinarith
    have : m = 0 := by omega
    subst this; simp at *; contradiction
  have tel : ∀ M : ℕ, 2 * Real.sin (θ/2) * ∑ n ∈ Finset.range M, Real.cos (n * θ)
      = Real.sin (M * θ - θ/2) + Real.sin (θ/2) := by
    intro M
    induction M with
    | zero => simp [Real.sin_neg]
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have e1 : ((M+1 : ℕ) : ℝ) * θ - θ/2 = M * θ + θ/2 := by push_cast; ring
      rw [e1, Real.sin_add, Real.sin_sub]
      ring
  have h := tel N
  have e : (N:ℝ) * θ - θ/2 = j * Real.pi - θ/2 := by rw [hθ]; field_simp
  rw [e, Real.sin_sub, Real.sin_int_mul_pi] at h
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [h]; ring

theorem orth (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    ∑ n ∈ Finset.range (k + 1), su2S k a n * su2S k n b = if a = b then 1 else 0 := by
  set N := k + 2 with hN
  have hN0 : 0 < N := by omega
  have hNr : ((k:ℝ) + 2) = (N:ℝ) := by rw [hN]; push_cast; ring
  have hNp : (0:ℝ) < N := by exact_mod_cast hN0
  let C : ℤ → ℝ := fun j => ∑ n ∈ Finset.range N, Real.cos (n * (Real.pi * j / N))
  have key : ∑ n ∈ Finset.range (k + 1), su2S k a n * su2S k n b
      = (C ((a:ℤ) - b) - C ((a:ℤ)+b+2)) / N := by
    have : (C ((a:ℤ) - b) - C ((a:ℤ)+b+2)) / N = ∑ n ∈ Finset.range N,
        (2 / (N:ℝ)) * (Real.sin (Real.pi * ((a:ℝ)+1) * n / N) * Real.sin (Real.pi * ((b:ℝ)+1) * n / N)) := by
      simp only [C, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      have e1 : (n:ℝ) * (Real.pi * (((a:ℤ) - b : ℤ):ℝ) / N) = Real.pi * ((a:ℝ)+1) * n / N - Real.pi * ((b:ℝ)+1) * n / N := by
        push_cast; ring
      have e2 : (n:ℝ) * (Real.pi * (((a:ℤ) + b + 2 : ℤ):ℝ) / N) = Real.pi * ((a:ℝ)+1) * n / N + Real.pi * ((b:ℝ)+1) * n / N := by
        push_cast; ring
      rw [e1, e2, Real.cos_sub, Real.cos_add]
      ring
    rw [this, show N = (k+1)+1 from rfl, Finset.sum_range_succ' _ (k+1)]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold su2S
    rw [hNr, show (k+1+1 : ℕ) = N from rfl]
    have hs := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 / N by positivity)
    have e1 : Real.pi * ((a:ℝ)+1) * ((n:ℝ)+1) / N = Real.pi * ((a:ℝ)+1) * ((n+1 : ℕ):ℝ) / N := by push_cast; ring
    have e2 : Real.pi * ((n:ℝ)+1) * ((b:ℝ)+1) / N = Real.pi * ((b:ℝ)+1) * ((n+1 : ℕ):ℝ) / N := by push_cast; ring
    rw [e1, e2]
    linear_combination (Real.sin (Real.pi * ((a:ℝ)+1) * ((n+1 : ℕ):ℝ) / N) * Real.sin (Real.pi * ((b:ℝ)+1) * ((n+1 : ℕ):ℝ) / N)) * hs
  rw [key]
  have h2 : C ((a:ℤ)+b+2) = (1 - Real.cos ((((a:ℤ)+b+2 : ℤ):ℝ) * Real.pi)) / 2 :=
    cs N hN0 _ (by omega) (by omega) (by omega)
  split_ifs with h
  · subst h
    have h1 : C ((a:ℤ) - a) = N := by simp [C]
    have hc : Real.cos ((((a:ℤ)+a+2 : ℤ):ℝ) * Real.pi) = 1 := by
      rw [show ((((a:ℤ)+a+2 : ℤ):ℝ) * Real.pi) = ((a+1 : ℕ):ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_nat_mul_two_pi _
    rw [h1, h2, hc]
    field_simp
    ring
  · have h1 : C ((a:ℤ)-b) = (1 - Real.cos ((((a:ℤ)-b : ℤ):ℝ) * Real.pi)) / 2 :=
      cs N hN0 _ (by omega) (by omega) (by omega)
    have hc : Real.cos ((((a:ℤ)+b+2 : ℤ):ℝ) * Real.pi) = Real.cos ((((a:ℤ)-b : ℤ):ℝ) * Real.pi) := by
      rw [show ((((a:ℤ)+b+2 : ℤ):ℝ) * Real.pi) = (((a:ℤ)-b : ℤ):ℝ) * Real.pi + ((b+1 : ℕ):ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_add_nat_mul_two_pi _ _
    rw [h1, h2, hc]; simp

theorem cur (k l m : ℕ) (h : l ≤ k) : su2S k (k - l) m = (-1 : ℝ) ^ m * su2S k l m := by
  unfold su2S
  have e : Real.pi * (((k-l : ℕ):ℝ) + 1) * ((m:ℝ) + 1) / ((k:ℝ) + 2)
     = ((m+1 : ℕ):ℝ) * Real.pi - Real.pi * ((l:ℝ) + 1) * ((m:ℝ) + 1) / ((k:ℝ) + 2) := by
    rw [Nat.cast_sub h]; push_cast
    have : (k:ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

end OMA_H_S

open OMA.S_mo_303557 in
theorem OMA.solution : type_of% @OMA.S_mo_303557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ W _ _ eps act B r D h ρ lam mu hB hinv h1 hmul heps
    have hinvr : ∀ w : W, eps w⁻¹ = eps w := by
      intro w
      have : eps w * eps w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rcases heps w with h' | h' <;> rw [h'] at this ⊢ <;> omega
    have sym : ∀ l m : V, kacPetersonS (fun w ↦ eps w) act B r D h ρ l m =
        kacPetersonS (fun w ↦ eps w) act B r D h ρ m l := by
      intro l m
      unfold kacPetersonS
      congr 1
      refine Fintype.sum_equiv (Equiv.inv W) _ _ fun w => ?_
      have : B (l + ρ) (act w (m + ρ)) = B (m + ρ) (act w⁻¹ (l + ρ)) := by
        rw [← hinv w⁻¹ (l + ρ), ← hmul, inv_mul_cancel, h1, hB]
      simp only [Equiv.inv_apply, hinvr, this]
    have anti : ∀ (l m : V) (w₀ : W),
        kacPetersonS (fun w ↦ eps w) act B r D h ρ l (act w₀ (m + ρ) - ρ) =
          (eps w₀ : ℂ) * kacPetersonS (fun w ↦ eps w) act B r D h ρ l m := by
      intro l m w₀
      unfold kacPetersonS
      rw [mul_left_comm (eps w₀ : ℂ), Finset.mul_sum Finset.univ _ (eps w₀ : ℂ)]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight w₀) _ _ fun w => ?_
      simp only [Equiv.coe_mulRight, sub_add_cancel, ← hmul, map_mul]
      have : (eps w₀ : ℂ) * eps w₀ = 1 := by
        rcases heps w₀ with h' | h' <;> simp [h']
      push_cast
      linear_combination (-(eps w : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((B (l + ρ) (act (w * w₀) (m + ρ)) : ℂ) / h))) * this
    have anti1 : ∀ (l m : V) (w₀ : W),
        kacPetersonS (fun w ↦ eps w) act B r D h ρ (act w₀ (l + ρ) - ρ) m =
          (eps w₀ : ℂ) * kacPetersonS (fun w ↦ eps w) act B r D h ρ l m := by
      intro l m w₀
      rw [sym, anti, sym]
    refine ⟨sym _ _, fun w₀ => ⟨anti1 _ _ _, anti _ _ _⟩, ?_, ?_⟩
    · intro w₀ he hf
      have := anti1 lam mu w₀
      rw [hf, add_sub_cancel_right, he] at this
      push_cast at this
      linear_combination (1/2 : ℂ) * this
    · intro w₀ hneg
      unfold kacPetersonS
      have hstar : ∀ x : ℝ, star (Complex.exp (-2 * Real.pi * Complex.I * (x:ℂ))) = Complex.exp (-2 * Real.pi * Complex.I * ((-x : ℝ):ℂ)) := by
        intro x
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]
        push_cast; ring
      have hsum : star (∑ w : W, (eps w : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ)))
          = (eps w₀ : ℂ) * ∑ w : W, (eps w : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ)) := by
        rw [star_sum, Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft w₀) _ _ fun w => ?_
        rw [star_mul', hstar]
        simp only [Equiv.coe_mulLeft, hmul, hneg, map_neg, map_mul, neg_div, star_intCast]
        have : (eps w₀ : ℂ) * eps w₀ = 1 := by
          rcases heps w₀ with h' | h' <;> simp [h']
        push_cast
        linear_combination (-(eps w : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (-((B (lam + ρ) (act w (mu + ρ)) : ℂ) / h)))) * this
      rw [star_mul', hsum, star_mul', star_pow, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_pow]
      ring
  · intro k lam mu hk
    intro act2 eps2 B2
    refine ⟨?_, ?_, fun h => OMA_H_S.cur k lam mu h⟩
    · have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
      unfold kacPetersonS su2S
      rw [hu, Finset.sum_pair hne]
      simp only [eps2, act2, B2, if_true, if_neg hne.symm, map_one, Equiv.Perm.sign_swap (show (0:Fin 2) ≠ 1 by decide),
        LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, Units.val_one, Units.val_neg, pow_one]
      set θ := Real.pi * ((lam : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2) with hθ
      have hk2 : (k:ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      have e1 : -2 * Real.pi * Complex.I * ((1 / 2 * (((lam:ℝ) + 1) * ((mu:ℝ) + 1)) / ((k:ℝ)+2) : ℝ) : ℂ) = (-θ : ℂ) * Complex.I := by
        rw [hθ]; push_cast; field_simp
      have e2 : -2 * Real.pi * Complex.I * ((1 / 2 * (((lam:ℝ) + 1) * -((mu:ℝ) + 1)) / ((k:ℝ)+2) : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
        rw [hθ]; push_cast; field_simp
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have hc : (2 * ((k:ℝ)+2)) ^ (-(1/2) : ℝ) * 2 = Real.sqrt (2 / ((k:ℝ)+2)) := by
        have hp : (0:ℝ) < 2 * ((k:ℝ)+2) := by positivity
        rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, show (2 / ((k:ℝ)+2)) = 2^2 / (2 * ((k:ℝ)+2)) by field_simp,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
        ring
      rw [← hc]
      push_cast [Complex.ofReal_sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    · unfold su2S
      congr 2
      ring
  · intro k lam mu _ hl hm
    refine ⟨OMA_H_S.orth k lam mu hl hm, ?_⟩
    rw [Finset.sum_filter, ← OMA_H_S.orth k lam mu hl hm, ← OMA_H_S.orth k (k-lam) mu (by omega) hm,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [OMA_H_S.cur k lam n hl]
    split_ifs with he
    · rw [he.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
  · set s : ℝ := Real.sqrt (1/3) with hs
    have h13 : Real.sqrt (2 / (((4:ℕ):ℝ) + 2)) = s := by rw [hs]; norm_num
    have a : su2S 4 0 0 = s / 2 := by
      unfold su2S; rw [h13]
      rw [show Real.pi * (((0:ℕ):ℝ) + 1) * (((0:ℕ):ℝ) + 1) / (((4:ℕ):ℝ) + 2) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]
      ring
    have b : su2S 4 0 2 = s := by
      unfold su2S; rw [h13]
      rw [show Real.pi * (((0:ℕ):ℝ) + 1) * (((2:ℕ):ℝ) + 1) / (((4:ℕ):ℝ) + 2) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two, mul_one]
    have c : su2S 4 2 2 = -s := by
      unfold su2S; rw [h13]
      rw [show Real.pi * (((2:ℕ):ℝ) + 1) * (((2:ℕ):ℝ) + 1) / (((4:ℕ):ℝ) + 2) = Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
      ring
    have hss : (s:ℂ) * s = 1/3 := by
      rw [← Complex.ofReal_mul, hs, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hM : so3Level4S = !![(s:ℂ), s, s; s, (-s + Complex.I)/2, (-s - Complex.I)/2; s, (-s - Complex.I)/2, (-s + Complex.I)/2] := by
      unfold so3Level4S
      rw [a, b, c]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hC : so3Level4C = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := rfl
    rw [hM, hC]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, map_ofNat] <;> ring_nf <;> simp [Complex.I_sq, sq, hss] <;> ring_nf
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq, sq, hss] <;> ring_nf
