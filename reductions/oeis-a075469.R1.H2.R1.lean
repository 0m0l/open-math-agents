import OMAReductions.R_oeis_a075469_R1

/-! A one-sided Fourier estimate for Goldbach at twice a self-power.

For N = 2 n^n, subtract the zero frequency in the sum of the real parts of the
squares of the discrete Fourier coefficients of the von Mangoldt function.
A lower bound of -N²/4 suffices. The zero frequency contributes at least
4 N²/9 and the error from higher prime powers is at most N²/8.
The square here is the complex square, with no conjugation. -/

-- Reduction oeis-a075469.R1.H2.R1 of step oeis-a075469.R1.H2
-- Credit: @connoranderson

namespace OMA.R_oeis_a075469_R1_H2_R1

open Finset ArithmeticFunction Chebyshev

/-- Bilinear Fourier inversion on a cyclic group, with an unnormalized transform. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℝ),
    (∑ a : ZMod N, ((ZMod.dft (fun x => (f x : ℂ)) a) ^ 2).re) =
      (N : ℝ) * ∑ x : ZMod N, f x * f (-x)

/-- A signed estimate on nonzero frequencies only. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ (N : ℕ) [NeZero N], N = 2 * n ^ n →
    -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re

theorem elementary_log {x : ℝ} (hx : 33554432 ≤ x) :
    Real.log x ≤ Real.sqrt x / 288 := by
  have hx' : 0 < x := by linarith
  have hs : 5700 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx'.le]
    linarith
  have he := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 2 ^ 12 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hx'.le,
    Real.log_pow] at he
  norm_num at he
  linarith [Real.log_two_lt_d9]

theorem higher_powers {x : ℝ} (hx : 33554432 ≤ x) :
    2 * (psi x - theta x) * Real.log x ≤ x / 8 := by
  have h1 : 1 ≤ x := by linarith
  have h0 : 0 ≤ x := by linarith
  have hb (n : ℕ) (hn : 2 ≤ n) :
      psi (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt x := by
    grw [psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow x]
    gcongr
    norm_cast
  have hl : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hh : psi x - theta x ≤ 18 * Real.sqrt x := by
    have ha := psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 := hb 2 (by norm_num)
    have h3 := hb 3 (by norm_num)
    have h5 := hb 5 (by norm_num)
    norm_num only [Nat.cast_ofNat, one_div] at h2 h3 h5
    linarith only [ha,h2,h3,h5,mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg x)]
  calc
    _ ≤ 2 * (18 * Real.sqrt x) * Real.log x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (Real.log_nonneg h1)
    _ ≤ 2 * (18 * Real.sqrt x) * (Real.sqrt x / 288) :=
      mul_le_mul_of_nonneg_left (elementary_log hx) (by positivity)
    _ = _ := by nlinarith only [Real.sq_sqrt h0]

theorem psi_lower {N : ℕ} (hN : 33554432 ≤ N) :
    2 * (N : ℝ) / 3 ≤ psi ((N - 1 : ℕ) : ℝ) := by
  have hl : (33554432 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ N := by omega
  refine le_trans ?_ (psi_ge (N - 1))
  rw [Nat.cast_sub h1, Nat.cast_one,sub_add_cancel]
  have hs : Real.sqrt N ≤ N := by
    have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    nlinarith [sq_nonneg (Real.sqrt N - 1)]
  linarith only [hl,hs,elementary_log hl,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0:ℝ) ≤ N-1 by linarith)]

theorem residues (N : ℕ) [NeZero N] (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ x : ZMod N, f x.val = ∑ i ∈ Ioc 0 (N-1), f i := by
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod N)), ZMod.val_zero, hf, add_zero]
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    have h0 := (ZMod.val_eq_zero x).not.mpr (mem_erase.mp hx).1
    have h1 := ZMod.val_lt x
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · exact fun x _ y _ h => ZMod.val_injective N h
  · intro i hi
    obtain ⟨h0,h1⟩ := mem_Ioc.mp hi
    have hn := NeZero.pos N
    have hh := ZMod.val_natCast_of_lt (show i < N by omega)
    exact ⟨(i : ZMod N),mem_erase.mpr ⟨(ZMod.val_eq_zero _).not.mp (by rw [hh];exact h0.ne'),mem_univ _⟩,hh⟩

theorem mass (N : ℕ) [NeZero N] :
    ∑ x : ZMod N, vonMangoldt x.val = psi ((N - 1 : ℕ) : ℝ) := by
  rw [residues N vonMangoldt (by simp), psi, Nat.floor_natCast]

theorem bad_mass (N : ℕ) [NeZero N] :
    (∑ x : ZMod N, if x.val.Prime then (0 : ℝ) else vonMangoldt x.val) ≤
      psi N - theta N := by
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,
    residues N (fun i => if i.Prime then 0 else vonMangoldt i) (by simp),sum_filter]
  simp only [ite_not]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)⟩
  · intro i _ _
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

theorem bound_weight {N : ℕ} [NeZero N] (x : ZMod N) :
    vonMangoldt x.val ≤ Real.log N := by
  rcases x.val.eq_zero_or_pos with h|h
  · rw [h]
    simpa using Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast NeZero.pos N)
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (ZMod.val_lt x).le))

theorem correlation_upper (N : ℕ) [NeZero N] (hn : 33554432 ≤ N) :
    (∑ x : ZMod N, vonMangoldt x.val * vonMangoldt (-x).val) ≤
      (N : ℝ) / 8 +
        (((univ : Finset (ZMod N)).filter (fun x => x.val.Prime ∧ (-x).val.Prime)).card : ℝ)
        * (Real.log N)^2 := by
  let b := fun x : ZMod N => if x.val.Prime then (0 : ℝ) else vonMangoldt x.val
  have hb : ∑ x, b (-x) = ∑ x, b x := Equiv.sum_comp (Equiv.neg (ZMod N)) b
  have hh (x : ZMod N) : vonMangoldt x.val * vonMangoldt (-x).val ≤
      (b x + b (-x)) * Real.log N +
        (if x.val.Prime ∧ (-x).val.Prime then (Real.log N)^2 else 0) := by
    have hx := bound_weight x
    have hy := bound_weight (-x)
    have h1 : 0 ≤ vonMangoldt x.val := vonMangoldt_nonneg
    have h2 : 0 ≤ vonMangoldt (-x).val := vonMangoldt_nonneg
    have hl := h1.trans hx
    by_cases h : x.val.Prime ∧ (-x).val.Prime
    · rw [if_pos h, sq]
      have hbx : b x = 0 := if_pos h.1
      have hby : b (-x) = 0 := if_pos h.2
      rw [hbx,hby,zero_add,zero_mul,zero_add]
      exact mul_le_mul hx hy h2 hl
    rw [if_neg h,add_zero]
    by_cases hp : x.val.Prime
    · have hn' : ¬ (-x).val.Prime := fun f => h ⟨hp,f⟩
      simp only [b,if_pos hp,if_neg hn',zero_add]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hx h2
    · have hh : 0 ≤ b (-x) := by unfold b; split <;> linarith
      have heq : b x = vonMangoldt x.val := if_neg hp
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hy h1).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh) hl)
  have he := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,hb,← two_mul,← sum_filter,sum_const,nsmul_eq_mul] at he
  have hn' : (33554432 : ℝ) ≤ N := by exact_mod_cast hn
  refine he.trans (add_le_add_left (le_trans ?_ (higher_powers hn')) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bad_mass N) (by norm_num))
    (Real.log_nonneg (by linarith))

theorem count_pairs (h₁ : H1) (N : ℕ) [NeZero N] (hn : 33554432 ≤ N)
    (hfreq : -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re) :
    5 * (N : ℝ) / 72 ≤
      (((univ : Finset (ZMod N)).filter (fun x => x.val.Prime ∧ (-x).val.Prime)).card : ℝ)
        * (Real.log N)^2 := by
  have he := h₁ N (fun x => vonMangoldt x.val)
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod N)), ZMod.dft_apply_zero,
    ← Complex.ofReal_sum, ← Complex.ofReal_pow,Complex.ofReal_re,mass] at he
  have hpos : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hmain := pow_le_pow_left₀ (by positivity) (psi_lower hn) 2
  have hbound := mul_le_mul_of_nonneg_left (correlation_upper N hn) hpos.le
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, hfreq, hmain, hbound]

theorem extract_pair (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 8 ≤ n) :
    ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m) := by
  let N := 2 * n ^ n
  have hN : 33554432 ≤ N := by
    have h : 8 ^ 8 ≤ n ^ n :=
      (Nat.pow_le_pow_left hn 8).trans (Nat.pow_le_pow_right (by omega) hn)
    unfold N
    omega
  let _ : NeZero N := ⟨by omega⟩
  have hpos : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  let P := (univ : Finset (ZMod N)).filter fun x => x.val.Prime ∧ (-x).val.Prime
  have hP : P.Nonempty := by
    by_contra he
    have hc := count_pairs h₁ N hN (h₂ n hn N rfl)
    change 5 * (N : ℝ) / 72 ≤ (P.card : ℝ) * (Real.log N)^2 at hc
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at hc
    linarith
  obtain ⟨x,hx⟩ := hP
  obtain ⟨_,hp,hq⟩ := mem_filter.mp hx
  let _ : NeZero x := ⟨(ZMod.val_eq_zero x).not.mp hp.ne_zero⟩
  rw [ZMod.val_neg_of_ne_zero] at hq
  have hi := hp.pos
  have hj := ZMod.val_lt x
  have he : N = 2 * n ^ n := rfl
  by_cases h : x.val ≤ n ^ n
  · refine ⟨n ^ n - x.val,by omega,?_,?_⟩
    · rwa [show n ^ n - (n ^ n - x.val) = x.val by omega]
    · rwa [show n ^ n + (n ^ n - x.val) = N - x.val by omega]
  · refine ⟨x.val - n ^ n,by omega,?_,?_⟩
    · rwa [show n ^ n - (x.val - n ^ n) = N - x.val by omega]
    · rwa [show n ^ n + (x.val - n ^ n) = x.val by omega]

set_option maxHeartbeats 2000000 in
theorem seven_check :
    ∃ m : ℕ, m < 7 ^ 7 ∧ Nat.Prime (7 ^ 7 - m) ∧ Nat.Prime (7 ^ 7 + m) := by
  refine ⟨186,by decide,?_,?_⟩ <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a075469_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases h : n = 7
  · subst n
    exact seven_check
  · exact extract_pair h₁ h₂ n (by omega)

end OMA.R_oeis_a075469_R1_H2_R1
