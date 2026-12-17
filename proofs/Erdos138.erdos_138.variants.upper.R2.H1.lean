import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2
import Mathlib

/-!
# Local two-colour counting for a balanced indicator (Generalized von Neumann)

We prove `OMA.R_Erdos138_erdos_138_variants_upper_R2.H1`:
over `ZMod (P + 1)` with `P + 1` prime, `2 * M < P + 1 ≤ 4 * M`, and `1024 * k * 2^k ≤ P + 1`,
if the balanced color-0 indicator `F` on `[1, M]` has Gowers `U^s` cube sum below threshold
(`s = max 2 (if Odd k then k - 2 else k - 1)`), then `[1, M]` contains a monochromatic
`k`-term arithmetic progression.

Proof structure:
1. Elementary Cauchy-Schwarz / power-mean inequalities and `2 ≤ (1 + x)^k + (1 - x)^k`.
2. Additive characters `eChar`, orthogonality, Fourier inversion, Plancherel, convolution,
   and the `U^2` Fourier fourth-moment identity `‖fhat f η‖^4 ≤ q * (cubeSum 2 f).re`.
3. Gowers `cubeSum`, recursive peeling `cubeSum_succ`, linear-phase invariance for `s ≥ 2`,
   and the inductive Generalized von Neumann theorem (`gen_von_neumann`).
4. Smoothed interval weight `φ = (1_{[1, M - L]} * 1_{[0, L - 1]}) / L` (`L = M / 4`)
   with `0 ≤ φ ≤ 1_I`, `φ = 1` on `[L, M - L]`, and `∑ ‖fhat φ ξ‖ ≤ 2 * q`.
5. Telescoping identities: `2 * k` terms for even `k`, and `4 * (k - 1)` terms for odd `k`
   (using the exact cancellation `∏ F' + ∏ (-F') = 0` so every surviving term carries both
   a `φ` factor and a `φ * F` factor, resolved by Fourier expansion + linear-phase absorption).
6. Wraparound elimination from `2 * M < P + 1` and final main-term vs error comparison.
-/

namespace OMA.Erdos138R2H1

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Elementary Cauchy-Schwarz, power means, and convexity -/

private lemma norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    simpa using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma sum_pow_two_pow_le {ι : Type*} (s : Finset ι) :
    ∀ (r : ℕ) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) →
      (∑ i ∈ s, a i) ^ (2 ^ r) ≤ (s.card : ℝ) ^ (2 ^ r - 1) * ∑ i ∈ s, a i ^ (2 ^ r)
  | 0, a, _ => by simp
  | r + 1, a, ha => by
      have ih := sum_pow_two_pow_le s r a ha
      have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => a i ^ (2 ^ r))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq : ((∑ i ∈ s, a i) ^ (2 ^ r)) ^ 2 ≤
          ((s.card : ℝ) ^ (2 ^ r - 1) * ∑ i ∈ s, a i ^ (2 ^ r)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hsum_nn _) ih 2
      have hpow_exp : 2 ^ (r + 1) = 2 ^ r * 2 := by ring
      have hsub_exp : (2 ^ r - 1) * 2 + 1 = 2 ^ (r + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        omega
      calc
        (∑ i ∈ s, a i) ^ (2 ^ (r + 1))
            = ((∑ i ∈ s, a i) ^ (2 ^ r)) ^ 2 := by rw [hpow_exp, pow_mul]
        _ ≤ ((s.card : ℝ) ^ (2 ^ r - 1) * ∑ i ∈ s, a i ^ (2 ^ r)) ^ 2 := hsq
        _ = (s.card : ℝ) ^ ((2 ^ r - 1) * 2) * (∑ i ∈ s, a i ^ (2 ^ r)) ^ 2 := by
              rw [mul_pow, ← pow_mul]
        _ ≤ (s.card : ℝ) ^ ((2 ^ r - 1) * 2) * ((s.card : ℝ) * ∑ i ∈ s, (a i ^ (2 ^ r)) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (s.card : ℝ) ^ (2 ^ (r + 1) - 1) * ∑ i ∈ s, a i ^ (2 ^ (r + 1)) := by
              rw [← mul_assoc, ← pow_succ, hsub_exp]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [← pow_mul, ← hpow_exp]

private lemma two_le_one_add_pow_add_one_sub_pow (x : ℝ) (k : ℕ) :
    (2 : ℝ) ≤ (1 + x) ^ k + (1 - x) ^ k := by
  have h1 : (1 + x) ^ k = ∑ j ∈ Finset.range (k + 1), x ^ j * (Nat.choose k j : ℝ) := by
    simpa [add_comm] using add_pow x (1 : ℝ) k
  have h2 : (1 - x) ^ k = ∑ j ∈ Finset.range (k + 1), (-x) ^ j * (Nat.choose k j : ℝ) := by
    rw [sub_eq_add_neg]
    simpa [add_comm] using add_pow (-x) (1 : ℝ) k
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm_nn : ∀ j ∈ Finset.range (k + 1),
      (0 : ℝ) ≤ x ^ j * (Nat.choose k j : ℝ) + (-x) ^ j * (Nat.choose k j : ℝ) := by
    intro j _
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : (-x) ^ (m + m) = x ^ (m + m) := by
        rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
      have hnn : 0 ≤ x ^ (m + m) := by
        rw [← two_mul, pow_mul]
        exact pow_nonneg (sq_nonneg x) m
      rw [hev]
      positivity
    · have hodd : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
        ring
      rw [hodd]
      linarith
  have h0 := Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at h0
  linarith

private lemma pow_add_one_sub_pow_ge (δ : ℝ) (k : ℕ) :
    (2 : ℝ) / (2 : ℝ) ^ k ≤ δ ^ k + (1 - δ) ^ k := by
  have h := two_le_one_add_pow_add_one_sub_pow (2 * δ - 1) k
  have h1 : 1 + (2 * δ - 1) = 2 * δ := by ring
  have h2 : 1 - (2 * δ - 1) = 2 * (1 - δ) := by ring
  rw [h1, h2, mul_pow, mul_pow, ← mul_add] at h
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  linarith

private lemma prod_sub_prod_eq_sum {α : Type*} [CommRing α] :
    ∀ (m : ℕ) (a b : Fin m → α),
      (∏ i : Fin m, a i) - (∏ i : Fin m, b i) =
        ∑ r : Fin m, ∏ i : Fin m,
          if i < r then b i else if i = r then a i - b i else a i
  | 0, _, _ => by simp
  | m + 1, a, b => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have h0 : (∏ i : Fin (m + 1), if i < (0 : Fin (m + 1)) then b i
          else if i = 0 then a i - b i else a i) = (a 0 - b 0) * ∏ i : Fin m, a i.succ := by
        rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, Fin.succ_ne_zero]
        congr 1
      have hsucc : ∀ r : Fin m,
          (∏ i : Fin (m + 1), if i < r.succ then b i
            else if i = r.succ then a i - b i else a i) =
          b 0 * ∏ i : Fin m, if i < r then b i.succ else if i = r then a i.succ - b i.succ else a i.succ := by
        intro r
        rw [Fin.prod_univ_succ]
        have h0lt : (0 : Fin (m + 1)) < r.succ := Nat.zero_lt_succ r.val
        simp only [h0lt, ↓reduceIte]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
      rw [h0]
      simp_rw [hsucc, ← Finset.mul_sum, ← prod_sub_prod_eq_sum m (fun i => a i.succ) (fun i => b i.succ)]
      ring

/-! ### Part 2: Additive characters and discrete Fourier analysis on `ZMod (P + 1)` -/

private def finToZMod (P : ℕ) : Fin (P + 1) ≃+ ZMod (P + 1) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def eChar {P : ℕ} (ξ x : ZMod (P + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ * x).val : ℝ) / ((P + 1 : ℕ) : ℝ))

private lemma norm_eChar {P : ℕ} (ξ x : ZMod (P + 1)) : ‖eChar ξ x‖ = 1 := by
  unfold eChar
  have hrew : (2 : ℂ) * Real.pi * Complex.I * ((ξ * x).val : ℝ) / ((P + 1 : ℕ) : ℝ) =
      ((2 * Real.pi * ((ξ * x).val : ℝ) / ((P + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eChar_zero_left {P : ℕ} (x : ZMod (P + 1)) : eChar (0 : ZMod (P + 1)) x = 1 := by
  simp [eChar]

private lemma eChar_zero_right {P : ℕ} (ξ : ZMod (P + 1)) : eChar ξ (0 : ZMod (P + 1)) = 1 := by
  simp [eChar]

private lemma eChar_mul {P : ℕ} (a ξ x : ZMod (P + 1)) : eChar (a * ξ) x = eChar ξ (a * x) := by
  unfold eChar
  have h : (a * ξ) * x = ξ * (a * x) := by ring
  rw [h]

private lemma eChar_add {P : ℕ} (ξ x y : ZMod (P + 1)) :
    eChar ξ (x + y) = eChar ξ x * eChar ξ y := by
  unfold eChar
  rw [← Complex.exp_add]
  have hval : (ξ * (x + y)).val = ((ξ * x).val + (ξ * y).val) % (P + 1) := by
    rw [mul_add, ZMod.val_add]
  let m : ℕ := ((ξ * x).val + (ξ * y).val) / (P + 1)
  have hdiv : (P + 1) * m + (ξ * (x + y)).val = (ξ * x).val + (ξ * y).val := by
    rw [hval]
    exact Nat.div_add_mod ((ξ * x).val + (ξ * y).val) (P + 1)
  have hdivC : (((P + 1 : ℕ) : ℂ)) * (m : ℂ) + (((ξ * (x + y)).val : ℕ) : ℂ) =
      (((ξ * x).val : ℕ) : ℂ) + (((ξ * y).val : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hq0 : ((P + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero P)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (((ξ * (x + y)).val : ℝ) : ℂ) / (((P + 1 : ℕ) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * (((ξ * x).val : ℝ) : ℂ) / (((P + 1 : ℕ) : ℝ) : ℂ) +
       2 * (Real.pi : ℂ) * Complex.I * (((ξ * y).val : ℝ) : ℂ) / (((P + 1 : ℕ) : ℝ) : ℂ)) +
       ((- (m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hc : (((ξ * (x + y)).val : ℕ) : ℂ) =
        (((ξ * x).val : ℕ) : ℂ) + (((ξ * y).val : ℕ) : ℂ) - ((P + 1 : ℕ) : ℂ) * (m : ℂ) := by
      linear_combination hdivC
    push_cast at hq0 hc ⊢
    rw [hc]
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eChar_add_left {P : ℕ} (ξ₁ ξ₂ x : ZMod (P + 1)) :
    eChar (ξ₁ + ξ₂) x = eChar ξ₁ x * eChar ξ₂ x := by
  have h1 : eChar (ξ₁ + ξ₂) x = eChar x (ξ₁ + ξ₂) := by unfold eChar; rw [mul_comm (ξ₁ + ξ₂) x]
  have h2 : eChar ξ₁ x = eChar x ξ₁ := by unfold eChar; rw [mul_comm ξ₁ x]
  have h3 : eChar ξ₂ x = eChar x ξ₂ := by unfold eChar; rw [mul_comm ξ₂ x]
  rw [h1, h2, h3, eChar_add]

private lemma eChar_neg_right {P : ℕ} (ξ x : ZMod (P + 1)) :
    eChar ξ (-x) = star (eChar ξ x) := by
  have h1 : eChar ξ x * eChar ξ (-x) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero_right]
  have h2 : eChar ξ x * star (eChar ξ x) = 1 := by
    change eChar ξ x * (starRingEnd ℂ) (eChar ξ x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]
    simp
  have hne : eChar ξ x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma eChar_neg_left {P : ℕ} (ξ x : ZMod (P + 1)) :
    eChar (-ξ) x = star (eChar ξ x) := by
  have h : eChar (-ξ) x = eChar ξ (-x) := by unfold eChar; congr 4; ring
  rw [h, eChar_neg_right]

private lemma eChar_sub_right {P : ℕ} (ξ x y : ZMod (P + 1)) :
    eChar ξ (x - y) = eChar ξ x * star (eChar ξ y) := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg_right]

private lemma eChar_one_ne_one {P : ℕ} (ξ : ZMod (P + 1)) (hξ : ξ ≠ 0) :
    eChar ξ 1 ≠ 1 := by
  intro heq
  unfold eChar at heq
  rw [mul_one, Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hq0 : ((P + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero P)
  have hmul : (((ξ.val : ℝ) : ℂ)) = (m : ℂ) * ((P + 1 : ℕ) : ℂ) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (((ξ.val : ℝ) : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * ((P + 1 : ℕ) : ℂ)) := by
      have h2 := congrArg (fun z : ℂ => z * ((P + 1 : ℕ) : ℂ)) hm
      rw [show ((((P + 1 : ℕ) : ℝ) : ℂ)) = ((P + 1 : ℕ) : ℂ) by push_cast; rfl] at h2
      rw [div_mul_cancel₀ _ hq0] at h2
      linear_combination h2
    exact mul_left_cancel₀ h2pi h1
  have hre : (ξ.val : ℝ) = (m : ℝ) * ((P + 1 : ℕ) : ℝ) := by
    have := congrArg Complex.re hmul
    simpa using this
  have hval_pos : 0 < ξ.val := Nat.pos_of_ne_zero (fun h => hξ ((ZMod.val_eq_zero ξ).mp h))
  have hval_lt : ξ.val < P + 1 := ZMod.val_lt ξ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h1 : (0 : ℝ) < (ξ.val : ℝ) := by exact_mod_cast hval_pos
    have h2 : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hm_lt : (m : ℝ) < 1 := by
    have h1 : (ξ.val : ℝ) < ((P + 1 : ℕ) : ℝ) := by exact_mod_cast hval_lt
    have h2 : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

private lemma sum_eChar {P : ℕ} (ξ : ZMod (P + 1)) :
    ∑ x : ZMod (P + 1), eChar ξ x = if ξ = 0 then ((P + 1 : ℕ) : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [eChar_zero_left, ZMod.card]
  · rw [if_neg hξ]
    have hshift : eChar ξ 1 * ∑ x : ZMod (P + 1), eChar ξ x = ∑ x : ZMod (P + 1), eChar ξ x := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod (P + 1), eChar ξ 1 * eChar ξ x = eChar ξ (x + 1) := fun x => by
        rw [eChar_add, mul_comm]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (P + 1))) (fun x => eChar ξ x)
    have hmul : (eChar ξ 1 - 1) * ∑ x : ZMod (P + 1), eChar ξ x = 0 := by
      linear_combination hshift
    have hne : eChar ξ 1 - 1 ≠ 0 := sub_ne_zero.mpr (eChar_one_ne_one ξ hξ)
    exact (mul_eq_zero.mp hmul).resolve_left hne

private noncomputable def fhat {P : ℕ} (f : ZMod (P + 1) → ℂ) (ξ : ZMod (P + 1)) : ℂ :=
  ∑ x : ZMod (P + 1), f x * star (eChar ξ x)

private lemma fourier_inv {P : ℕ} (f : ZMod (P + 1) → ℂ) (x : ZMod (P + 1)) :
    ((P + 1 : ℕ) : ℂ) * f x = ∑ ξ : ZMod (P + 1), fhat f ξ * eChar ξ x := by
  unfold fhat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hper : ∀ y : ZMod (P + 1),
      (∑ ξ : ZMod (P + 1), f y * star (eChar ξ y) * eChar ξ x) =
      if y = x then ((P + 1 : ℕ) : ℂ) * f x else 0 := by
    intro y
    have hrew : ∀ ξ : ZMod (P + 1),
        f y * star (eChar ξ y) * eChar ξ x = f y * eChar (x - y) ξ := fun ξ => by
      rw [mul_assoc, ← eChar_neg_right, mul_comm (eChar ξ (-y)), ← eChar_add, ← sub_eq_add_neg]
      unfold eChar
      rw [mul_comm ξ (x - y)]
    simp_rw [hrew, ← Finset.mul_sum, sum_eChar]
    by_cases hyx : y = x
    · subst hyx
      simp [mul_comm]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]
  simp_rw [hper]
  simp

private lemma plancherel {P : ℕ} (f : ZMod (P + 1) → ℂ) :
    ∑ ξ : ZMod (P + 1), ‖fhat f ξ‖ ^ 2 = ((P + 1 : ℕ) : ℝ) * ∑ x : ZMod (P + 1), ‖f x‖ ^ 2 := by
  have hC : ((∑ ξ : ZMod (P + 1), ‖fhat f ξ‖ ^ 2 : ℝ) : ℂ) =
      ((P + 1 : ℕ) : ℂ) * ((∑ x : ZMod (P + 1), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [hnorm, fhat, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod (P + 1),
        (∑ ξ : ZMod (P + 1), ∑ y : ZMod (P + 1), f x * star (eChar ξ x) * (star (f y) * eChar ξ y)) =
        ((P + 1 : ℕ) : ℂ) * (f x * star (f x)) := by
      intro x
      rw [Finset.sum_comm]
      have hper : ∀ y : ZMod (P + 1),
          (∑ ξ : ZMod (P + 1), f x * star (eChar ξ x) * (star (f y) * eChar ξ y)) =
          if y = x then ((P + 1 : ℕ) : ℂ) * (f x * star (f x)) else 0 := by
        intro y
        have hrew : ∀ ξ : ZMod (P + 1),
            f x * star (eChar ξ x) * (star (f y) * eChar ξ y) =
            (f x * star (f y)) * eChar (y - x) ξ := fun ξ => by
          have hc : star (eChar ξ x) * eChar ξ y = eChar (y - x) ξ := by
            rw [← eChar_neg_right, mul_comm, ← eChar_add, ← sub_eq_add_neg]
            unfold eChar
            rw [mul_comm ξ (y - x)]
          calc
            f x * star (eChar ξ x) * (star (f y) * eChar ξ y)
                = (f x * star (f y)) * (star (eChar ξ x) * eChar ξ y) := by ring
            _ = (f x * star (f y)) * eChar (y - x) ξ := by rw [hc]
        simp_rw [hrew, ← Finset.mul_sum, sum_eChar]
        by_cases hyx : y = x
        · subst hyx
          simp [mul_comm]
        · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
          simp [hyx, hne]
      simp_rw [hper]
      simp
    simp_rw [hswap]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

private lemma fhat_conv {P : ℕ} (f g : ZMod (P + 1) → ℂ) (ξ : ZMod (P + 1)) :
    fhat (fun x => ∑ y : ZMod (P + 1), f y * g (x - y)) ξ = fhat f ξ * fhat g ξ := by
  unfold fhat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hper : ∀ y : ZMod (P + 1),
      (∑ x : ZMod (P + 1), f y * g (x - y) * star (eChar ξ x)) =
      (f y * star (eChar ξ y)) * ∑ z : ZMod (P + 1), g z * star (eChar ξ z) := by
    intro y
    rw [Finset.mul_sum]
    have hshift : (∑ x : ZMod (P + 1), f y * g (x - y) * star (eChar ξ x)) =
        ∑ z : ZMod (P + 1), f y * g z * star (eChar ξ (z + y)) := by
      let e : ZMod (P + 1) ≃ ZMod (P + 1) := Equiv.addRight y
      have hc := Equiv.sum_comp e (fun x => f y * g (x - y) * star (eChar ξ x))
      simpa [e] using hc.symm
    rw [hshift]
    apply Finset.sum_congr rfl
    intro z _
    rw [eChar_add, star_mul']
    ring
  simp_rw [hper]

/-! ### Part 3: Gowers cube sums, phase invariance, and Generalized von Neumann -/

private noncomputable def cubeSum {P : ℕ} (s : ℕ) (f : ZMod (P + 1) → ℂ) : ℂ :=
  ∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
    ∏ J : Finset (Fin s),
      if Even J.card then f (x + ∑ j ∈ J, h j) else star (f (x + ∑ j ∈ J, h j))

private lemma cubeSum_ofReal {P : ℕ} (s : ℕ) (F : ZMod (P + 1) → ℝ) :
    cubeSum s (fun x => (F x : ℂ)) =
      ((∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
        ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j) : ℝ) : ℂ) := by
  unfold cubeSum
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro J _
  split_ifs <;> simp

private lemma cubeSum_one {P : ℕ} (f : ZMod (P + 1) → ℂ) :
    cubeSum 1 f = ((‖∑ x : ZMod (P + 1), f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold cubeSum
  have h1 : ∀ x : ZMod (P + 1),
      (∑ h : Fin 1 → ZMod (P + 1),
        ∏ J : Finset (Fin 1), if Even J.card then f (x + ∑ j ∈ J, h j) else star (f (x + ∑ j ∈ J, h j))) =
      ∑ y : ZMod (P + 1), f x * star (f y) := by
    intro x
    let eH : ZMod (P + 1) ≃ (Fin 1 → ZMod (P + 1)) :=
      { toFun := fun v _ => v
        invFun := fun h => h 0
        left_inv := fun _ => rfl
        right_inv := fun h => funext fun i => by fin_cases i; rfl }
    rw [← Equiv.sum_comp eH]
    have hprod : ∀ v : ZMod (P + 1),
        (∏ J : Finset (Fin 1),
          if Even J.card then f (x + ∑ j ∈ J, eH v j) else star (f (x + ∑ j ∈ J, eH v j))) =
        f x * star (f (x + v)) := by
      intro v
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, ({0} : Finset (Fin 1))} := by
        ext J
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : (0 : Fin 1) ∈ J
        · right
          ext i
          fin_cases i
          simp [h0]
        · left
          ext i
          fin_cases i
          simp [h0]
      rw [huniv, Finset.prod_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
      simp [eH]
    simp_rw [hprod]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun y => f x * star (f y))
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  change (∑ x : ZMod (P + 1), f x) * (starRingEnd ℂ) (∑ x : ZMod (P + 1), f x) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def finSnocEquiv {α : Type*} (s : ℕ) : ((Fin s → α) × α) ≃ (Fin (s + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun h := (Fin.init h, h (Fin.last s))
  left_inv p := by
    apply Prod.ext
    · ext i; simp [Fin.init]
    · simp
  right_inv h := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]

private lemma cubeSum_succ {P : ℕ} (s : ℕ) (f : ZMod (P + 1) → ℂ) :
    cubeSum (s + 1) f =
      ∑ hl : ZMod (P + 1), cubeSum s (fun x => f x * star (f (x + hl))) := by
  unfold cubeSum
  have hinner : ∀ (x : ZMod (P + 1)) (h' : Fin s → ZMod (P + 1)) (hl : ZMod (P + 1)),
      (∏ J : Finset (Fin (s + 1)),
        if Even J.card then f (x + ∑ j ∈ J, Fin.snoc h' hl j)
        else star (f (x + ∑ j ∈ J, Fin.snoc h' hl j))) =
      ∏ J₀ : Finset (Fin s),
        if Even J₀.card then f (x + ∑ j ∈ J₀, h' j) * star (f ((x + ∑ j ∈ J₀, h' j) + hl))
        else star (f (x + ∑ j ∈ J₀, h' j) * star (f ((x + ∑ j ∈ J₀, h' j) + hl))) := by
    intro x h' hl
    let g (J : Finset (Fin (s + 1))) : ℂ :=
      if Even J.card then f (x + ∑ j ∈ J, Fin.snoc h' hl j)
      else star (f (x + ∑ j ∈ J, Fin.snoc h' hl j))
    change ∏ J ∈ Finset.univ, g J = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun J : Finset (Fin (s + 1)) => Fin.last s ∉ J)]
    let e₀ (J₀ : Finset (Fin s)) : Finset (Fin (s + 1)) := J₀.map Fin.castSuccEmb
    let e₁ (J₀ : Finset (Fin s)) : Finset (Fin (s + 1)) := insert (Fin.last s) (J₀.map Fin.castSuccEmb)
    have hp₀ : ∏ J ∈ Finset.univ.filter (fun J : Finset (Fin (s + 1)) => Fin.last s ∉ J), g J =
        ∏ J₀ : Finset (Fin s), g (e₀ J₀) := by
      symm
      apply Finset.prod_nbij e₀
      · intro J₀ _
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp [e₀]
      · intro J₁ _ J₂ _ heq
        ext i
        have hmem := congrArg (fun S => i.castSucc ∈ S) heq
        simpa [e₀] using hmem
      · intro J hJ
        have hnot : Fin.last s ∉ J := (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
        refine ⟨Finset.univ.filter (fun i : Fin s => i.castSucc ∈ J), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [e₀, hnot]
        · intro j
          simp [e₀]
      · intro _ _; rfl
    have hp₁ : ∏ J ∈ Finset.univ.filter (fun J : Finset (Fin (s + 1)) => ¬ Fin.last s ∉ J), g J =
        ∏ J₀ : Finset (Fin s), g (e₁ J₀) := by
      symm
      apply Finset.prod_nbij e₁
      · intro J₀ _
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp [e₁]
      · intro J₁ _ J₂ _ heq
        ext i
        have hmem := congrArg (fun S => i.castSucc ∈ S) heq
        simp only [e₁, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right] at hmem
        exact eq_iff_iff.mp hmem
      · intro J hJ
        have hmem : Fin.last s ∈ J := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
        refine ⟨Finset.univ.filter (fun i : Fin s => i.castSucc ∈ J), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [e₁, hmem]
        · intro j
          simp [e₁, Fin.castSucc_ne_last]
      · intro _ _; rfl
    rw [hp₀, hp₁, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro J₀ _
    have hs₀ : ∑ j ∈ e₀ J₀, Fin.snoc h' hl j = ∑ j ∈ J₀, h' j := by
      simp [e₀]
    have hnot : Fin.last s ∉ e₀ J₀ := by simp [e₀]
    have hs₁ : ∑ j ∈ e₁ J₀, Fin.snoc h' hl j = hl + ∑ j ∈ J₀, h' j := by
      dsimp only [e₁]
      rw [Finset.sum_insert hnot, Fin.snoc_last]
      simpa [e₀] using congrArg (hl + ·) hs₀
    have hc₀ : (e₀ J₀).card = J₀.card := Finset.card_map _
    have hc₁ : (e₁ J₀).card = J₀.card + 1 := by
      dsimp only [e₁]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    have hev₁ : Even (e₁ J₀).card ↔ ¬ Even J₀.card := by
      rw [hc₁, Nat.even_add_one]
    have hadd : x + (hl + ∑ j ∈ J₀, h' j) = (x + ∑ j ∈ J₀, h' j) + hl := by ring
    dsimp only [g]
    rw [hs₀, hs₁, hc₀, hadd]
    by_cases hev : Even J₀.card
    · have hne : ¬ Even (e₁ J₀).card := fun h => (hev₁.mp h) hev
      simp [hev, hne]
    · have he : Even (e₁ J₀).card := hev₁.mpr hev
      simp [hev, he, star_mul']
  have hsum_h : ∀ x : ZMod (P + 1),
      (∑ h : Fin (s + 1) → ZMod (P + 1),
        ∏ J : Finset (Fin (s + 1)),
          if Even J.card then f (x + ∑ j ∈ J, h j) else star (f (x + ∑ j ∈ J, h j))) =
      ∑ hl : ZMod (P + 1), ∑ h' : Fin s → ZMod (P + 1),
        ∏ J₀ : Finset (Fin s),
          if Even J₀.card then f (x + ∑ j ∈ J₀, h' j) * star (f ((x + ∑ j ∈ J₀, h' j) + hl))
          else star (f (x + ∑ j ∈ J₀, h' j) * star (f ((x + ∑ j ∈ J₀, h' j) + hl))) := by
    intro x
    rw [← Equiv.sum_comp (finSnocEquiv s), Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro hl _
    apply Finset.sum_congr rfl
    intro h' _
    exact hinner x h' hl
  simp_rw [hsum_h]
  rw [Finset.sum_comm]

private lemma cubeSum_nonneg {P : ℕ} :
    ∀ (s : ℕ), 1 ≤ s → ∀ f : ZMod (P + 1) → ℂ, 0 ≤ (cubeSum s f).re
  | 0, hs, _ => by omega
  | 1, _, f => by
      rw [cubeSum_one, Complex.ofReal_re]
      exact sq_nonneg _
  | s + 2, _, f => by
      rw [cubeSum_succ]
      rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun hl _ => cubeSum_nonneg (s + 1) (by omega) _)

private lemma cubeSum_phase_invariant {P : ℕ} (s : ℕ) (hs : 2 ≤ s) (η : ZMod (P + 1))
    (f : ZMod (P + 1) → ℂ) :
    cubeSum s (fun x => eChar η x * f x) = cubeSum s f := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  rw [cubeSum_succ, cubeSum_succ]
  apply Finset.sum_congr rfl
  intro h₁ _
  rw [cubeSum_succ, cubeSum_succ]
  apply Finset.sum_congr rfl
  intro h₂ _
  congr 1
  ext x
  have hc1 : ∀ y : ZMod (P + 1),
      (eChar η y * f y) * star (eChar η (y + h₁) * f (y + h₁)) =
      star (eChar η h₁) * (f y * star (f (y + h₁))) := fun y => by
    rw [eChar_add, star_mul', star_mul']
    have hunit : eChar η y * star (eChar η y) = 1 := by
      change eChar η y * (starRingEnd ℂ) (eChar η y) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]
      simp
    linear_combination (star (eChar η h₁) * (f y * star (f (y + h₁)))) * hunit
  rw [hc1 x, hc1 (x + h₂), star_mul', star_star]
  have hunit1 : star (eChar η h₁) * eChar η h₁ = 1 := by
    rw [mul_comm]
    change eChar η h₁ * (starRingEnd ℂ) (eChar η h₁) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]
    simp
  linear_combination (f x * star (f (x + h₁)) * star (f (x + h₂) * star (f (x + h₂ + h₁)))) * hunit1

private lemma fhat_pow_four_le_cubeSum_two {P : ℕ} (f : ZMod (P + 1) → ℂ) (η : ZMod (P + 1)) :
    ‖fhat f η‖ ^ 4 ≤ ((P + 1 : ℕ) : ℝ) * (cubeSum 2 f).re := by
  have hsum_eq :
      ((∑ ξ : ZMod (P + 1), ‖fhat f ξ‖ ^ 4 : ℝ) : ℂ) =
      ((P + 1 : ℕ) : ℂ) * cubeSum 2 f := by
    have hnorm4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * star z * star z * z := fun z => by
      have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
        change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        _ = (z * star z) * (z * star z) := by rw [h2]
        _ = z * star z * star z * z := by ring
    rw [Complex.ofReal_sum]
    simp_rw [hnorm4, fhat, star_sum, star_mul', star_star]
    have hexpand : ∀ ξ : ZMod (P + 1),
        (∑ x₁ : ZMod (P + 1), f x₁ * star (eChar ξ x₁)) *
        (∑ x₂ : ZMod (P + 1), star (f x₂) * eChar ξ x₂) *
        (∑ x₃ : ZMod (P + 1), star (f x₃) * eChar ξ x₃) *
        (∑ x₄ : ZMod (P + 1), f x₄ * star (eChar ξ x₄)) =
        ∑ x₁ : ZMod (P + 1), ∑ x₂ : ZMod (P + 1), ∑ x₃ : ZMod (P + 1), ∑ x₄ : ZMod (P + 1),
          (f x₁ * star (f x₂) * star (f x₃) * f x₄) * eChar (x₂ + x₃ - x₁ - x₄) ξ := by
      intro ξ
      have h12 : (∑ x₁ : ZMod (P + 1), f x₁ * star (eChar ξ x₁)) *
          (∑ x₂ : ZMod (P + 1), star (f x₂) * eChar ξ x₂) =
          ∑ x₁ : ZMod (P + 1), ∑ x₂ : ZMod (P + 1),
            (f x₁ * star (eChar ξ x₁)) * (star (f x₂) * eChar ξ x₂) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum]
      rw [h12, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₃ _
      apply Finset.sum_congr rfl; intro x₄ _
      have he : star (eChar ξ x₁) * eChar ξ x₂ * eChar ξ x₃ * star (eChar ξ x₄) =
          eChar (x₂ + x₃ - x₁ - x₄) ξ := by
        rw [← eChar_neg_right, ← eChar_neg_right, ← eChar_add, ← eChar_add, ← eChar_add]
        have harg : -x₁ + x₂ + x₃ + -x₄ = x₂ + x₃ - x₁ - x₄ := by ring
        rw [harg]
        unfold eChar
        rw [mul_comm ξ (x₂ + x₃ - x₁ - x₄)]
      calc
        f x₁ * star (eChar ξ x₁) * (star (f x₂) * eChar ξ x₂) *
            (star (f x₃) * eChar ξ x₃) * (f x₄ * star (eChar ξ x₄))
            = (f x₁ * star (f x₂) * star (f x₃) * f x₄) *
                (star (eChar ξ x₁) * eChar ξ x₂ * eChar ξ x₃ * star (eChar ξ x₄)) := by ring
        _ = (f x₁ * star (f x₂) * star (f x₃) * f x₄) * eChar (x₂ + x₃ - x₁ - x₄) ξ := by rw [he]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hstep1 : ∀ x₁ : ZMod (P + 1),
        (∑ ξ : ZMod (P + 1), ∑ x₂ : ZMod (P + 1), ∑ x₃ : ZMod (P + 1), ∑ x₄ : ZMod (P + 1),
          (f x₁ * star (f x₂) * star (f x₃) * f x₄) * eChar (x₂ + x₃ - x₁ - x₄) ξ) =
        ∑ x₂ : ZMod (P + 1), ∑ x₃ : ZMod (P + 1),
          ((P + 1 : ℕ) : ℂ) * (f x₁ * star (f x₂) * star (f x₃) * f (x₂ + x₃ - x₁)) := by
      intro x₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₃ _
      rw [Finset.sum_comm]
      have hper : ∀ x₄ : ZMod (P + 1),
          (∑ ξ : ZMod (P + 1),
            (f x₁ * star (f x₂) * star (f x₃) * f x₄) * eChar (x₂ + x₃ - x₁ - x₄) ξ) =
          if x₄ = x₂ + x₃ - x₁ then
            ((P + 1 : ℕ) : ℂ) * (f x₁ * star (f x₂) * star (f x₃) * f (x₂ + x₃ - x₁))
          else 0 := by
        intro x₄
        rw [← Finset.mul_sum, sum_eChar]
        by_cases h4 : x₄ = x₂ + x₃ - x₁
        · subst h4
          simp [mul_comm]
        · have hne : x₂ + x₃ - x₁ - x₄ ≠ 0 := sub_ne_zero.mpr (Ne.symm h4)
          simp [h4, hne]
      simp_rw [hper]
      simp
    simp_rw [hstep1, ← Finset.mul_sum]
    congr 1
    rw [cubeSum_succ]
    simp_rw [cubeSum_one]
    have hcube2 :
        (∑ h₁ : ZMod (P + 1), ((‖∑ x : ZMod (P + 1), f x * star (f (x + h₁))‖ ^ 2 : ℝ) : ℂ)) =
        ∑ x₁ : ZMod (P + 1), ∑ x₂ : ZMod (P + 1), ∑ x₃ : ZMod (P + 1),
          f x₁ * star (f x₂) * star (f x₃) * f (x₂ + x₃ - x₁) := by
      have h2 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h2, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_comm]
      have hswap2 : ∀ x₃ : ZMod (P + 1),
          (∑ h₁ : ZMod (P + 1), f x₁ * star (f (x₁ + h₁)) * (star (f x₃) * f (x₃ + h₁))) =
          ∑ x₂ : ZMod (P + 1), f x₁ * star (f x₂) * star (f x₃) * f (x₂ + x₃ - x₁) := by
        intro x₃
        have hcomp := Equiv.sum_comp (Equiv.addLeft x₁)
          (fun x₂ => f x₁ * star (f x₂) * star (f x₃) * f (x₂ + x₃ - x₁))
        rw [← hcomp]
        apply Finset.sum_congr rfl
        intro h₁ _
        have harg : x₁ + h₁ + x₃ - x₁ = x₃ + h₁ := by ring
        change f x₁ * star (f (x₁ + h₁)) * (star (f x₃) * f (x₃ + h₁)) =
          f x₁ * star (f (x₁ + h₁)) * star (f x₃) * f (x₁ + h₁ + x₃ - x₁)
        rw [harg]
        ring
      simp_rw [hswap2]
      rw [Finset.sum_comm]
    exact hcube2.symm
  have hre : ∑ ξ : ZMod (P + 1), ‖fhat f ξ‖ ^ 4 = ((P + 1 : ℕ) : ℝ) * (cubeSum 2 f).re := by
    have h := congrArg Complex.re hsum_eq
    rw [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] at h
    exact h
  rw [← hre]
  exact Finset.single_le_sum (f := fun ξ : ZMod (P + 1) => ‖fhat f ξ‖ ^ 4)
    (fun _ _ => by positivity) (Finset.mem_univ η)

private lemma gen_von_neumann {P : ℕ} [Fact (P + 1).Prime] :
    ∀ (r : ℕ), 1 ≤ r →
    ∀ (c : Fin (r + 1) → ZMod (P + 1)), Function.Injective c →
    ∀ (g : Fin (r + 1) → ZMod (P + 1) → ℂ),
      (∀ i : Fin (r + 1), i ≠ 0 → ∀ x, ‖g i x‖ ≤ 1) →
      ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (r + 1), g i (x + c i * d)‖ ^ (2 ^ r) ≤
        ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1)) * (cubeSum r (g 0)).re
  | 0, hr, _, _, _, _ => by omega
  | 1, _, c, hc, g, hg => by
      have hne : c 1 - c 0 ≠ 0 := sub_ne_zero.mpr (hc.ne (by decide))
      let e : (ZMod (P + 1) × ZMod (P + 1)) ≃ (ZMod (P + 1) × ZMod (P + 1)) :=
        { toFun := fun p => (p.1 + c 0 * p.2, p.1 + c 1 * p.2)
          invFun := fun q =>
            let d := (q.2 - q.1) * (c 1 - c 0)⁻¹
            (q.1 - c 0 * d, d)
          left_inv := fun p => by
            apply Prod.ext
            · dsimp only
              have hd : (p.1 + c 1 * p.2 - (p.1 + c 0 * p.2)) * (c 1 - c 0)⁻¹ = p.2 := by
                have h1 : p.1 + c 1 * p.2 - (p.1 + c 0 * p.2) = p.2 * (c 1 - c 0) := by ring
                rw [h1, mul_assoc, mul_inv_cancel₀ hne, mul_one]
              rw [hd]; ring
            · dsimp only
              have h1 : p.1 + c 1 * p.2 - (p.1 + c 0 * p.2) = p.2 * (c 1 - c 0) := by ring
              rw [h1, mul_assoc, mul_inv_cancel₀ hne, mul_one]
          right_inv := fun q => by
            apply Prod.ext
            · dsimp only; ring
            · dsimp only
              have h1 : q.1 - c 0 * ((q.2 - q.1) * (c 1 - c 0)⁻¹) +
                  c 1 * ((q.2 - q.1) * (c 1 - c 0)⁻¹) =
                  q.1 + (q.2 - q.1) * ((c 1 - c 0) * (c 1 - c 0)⁻¹) := by ring
              rw [h1, mul_inv_cancel₀ hne, mul_one]; ring }
      have hsum :
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin 2, g i (x + c i * d)) =
          (∑ u : ZMod (P + 1), g 0 u) * (∑ v : ZMod (P + 1), g 1 v) := by
        simp_rw [Fin.prod_univ_two]
        rw [← Fintype.sum_prod_type', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        exact Equiv.sum_comp e (fun q => g 0 q.1 * g 1 q.2)
      rw [hsum, norm_mul, mul_pow, show 2 ^ 1 = 2 by decide, show 2 ^ (1 + 1) - (1 + 1) = 2 by decide]
      have h1 : ‖∑ v : ZMod (P + 1), g 1 v‖ ≤ ((P + 1 : ℕ) : ℝ) := by
        calc
          ‖∑ v : ZMod (P + 1), g 1 v‖ ≤ ∑ v : ZMod (P + 1), ‖g 1 v‖ := norm_sum_le _ _
          _ ≤ ∑ _v : ZMod (P + 1), (1 : ℝ) :=
                Finset.sum_le_sum (fun v _ => hg 1 (by decide) v)
          _ = ((P + 1 : ℕ) : ℝ) := by simp [ZMod.card]
      have h1sq : ‖∑ v : ZMod (P + 1), g 1 v‖ ^ 2 ≤ ((P + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcube1 : (cubeSum 1 (g 0)).re = ‖∑ u : ZMod (P + 1), g 0 u‖ ^ 2 := by
        rw [cubeSum_one, Complex.ofReal_re]
      rw [hcube1, mul_comm]
      exact mul_le_mul_of_nonneg_right h1sq (sq_nonneg _)
  | r + 2, _, c, hc, g, hg => by
      let cLast := c (Fin.last (r + 2))
      let b : Fin (r + 2) → ZMod (P + 1) := fun i => c i.castSucc - cLast
      have hb_inj : Function.Injective b := fun i j hij =>
        Fin.castSucc_injective _ (hc (sub_left_inj.mp hij))
      have hb0 : b 0 ≠ 0 := sub_ne_zero.mpr (hc.ne (Fin.castSucc_ne_last 0))
      let H : ZMod (P + 1) → ℂ := fun y =>
        ∑ d : ZMod (P + 1), ∏ i : Fin (r + 2), g i.castSucc (y + b i * d)
      have hS_eq :
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin (r + 3), g i (x + c i * d)) =
          ∑ y : ZMod (P + 1), g (Fin.last (r + 2)) y * H y := by
        rw [Finset.sum_comm]
        have hper : ∀ d : ZMod (P + 1),
            (∑ x : ZMod (P + 1), ∏ i : Fin (r + 3), g i (x + c i * d)) =
            ∑ y : ZMod (P + 1), g (Fin.last (r + 2)) y *
              ∏ i : Fin (r + 2), g i.castSucc (y + b i * d) := by
          intro d
          rw [← Equiv.sum_comp (Equiv.subRight (cLast * d))]
          apply Finset.sum_congr rfl
          intro y _
          rw [Equiv.subRight_apply, Fin.prod_univ_castSucc, mul_comm]
          have hlast : y - cLast * d + cLast * d = y := by ring
          dsimp only [cLast] at hlast ⊢
          rw [hlast]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          have harg : y - c (Fin.last (r + 2)) * d + c i.castSucc * d = y + b i * d := by
            dsimp only [b, cLast]; ring
          rw [harg]
        simp_rw [hper]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum]
      have hCS : ‖∑ y : ZMod (P + 1), g (Fin.last (r + 2)) y * H y‖ ^ 2 ≤
          ((P + 1 : ℕ) : ℝ) * ∑ y : ZMod (P + 1), ‖H y‖ ^ 2 := by
        have h1 : ‖∑ y : ZMod (P + 1), g (Fin.last (r + 2)) y * H y‖ ≤
            ∑ y : ZMod (P + 1), ‖g (Fin.last (r + 2)) y‖ * ‖H y‖ := by
          calc
            _ ≤ ∑ y : ZMod (P + 1), ‖g (Fin.last (r + 2)) y * H y‖ := norm_sum_le _ _
            _ = _ := by simp_rw [norm_mul]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun y : ZMod (P + 1) => ‖g (Fin.last (r + 2)) y‖) (fun y => ‖H y‖)
        have hgl : ∑ y : ZMod (P + 1), ‖g (Fin.last (r + 2)) y‖ ^ 2 ≤ ((P + 1 : ℕ) : ℝ) := by
          calc
            ∑ y : ZMod (P + 1), ‖g (Fin.last (r + 2)) y‖ ^ 2
                ≤ ∑ _y : ZMod (P + 1), (1 : ℝ) := by
                  apply Finset.sum_le_sum
                  intro y _
                  have hle := hg (Fin.last (r + 2))
                    (by intro h; have := congrArg Fin.val h; simp at this) y
                  nlinarith [norm_nonneg (g (Fin.last (r + 2)) y)]
            _ = ((P + 1 : ℕ) : ℝ) := by simp [ZMod.card]
        exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
          (mul_le_mul_of_nonneg_right hgl (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      let Δ (h : ZMod (P + 1)) (i : Fin (r + 2)) (z : ZMod (P + 1)) : ℂ :=
        g i.castSucc z * star (g i.castSucc (z + b i * h))
      have hH_expand :
          ∑ y : ZMod (P + 1), ‖H y‖ ^ 2 ≤
          ∑ h : ZMod (P + 1),
            ‖∑ y : ZMod (P + 1), ∑ d₁ : ZMod (P + 1),
              ∏ i : Fin (r + 2), Δ h i (y + b i * d₁)‖ := by
        have hC : ((∑ y : ZMod (P + 1), ‖H y‖ ^ 2 : ℝ) : ℂ) =
            ∑ h : ZMod (P + 1), ∑ y : ZMod (P + 1), ∑ d₁ : ZMod (P + 1),
              ∏ i : Fin (r + 2), Δ h i (y + b i * d₁) := by
          have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
            change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Complex.ofReal_sum]
          simp_rw [hnorm]
          have hper : ∀ y : ZMod (P + 1),
              H y * star (H y) =
              ∑ h : ZMod (P + 1), ∑ d₁ : ZMod (P + 1),
                ∏ i : Fin (r + 2), Δ h i (y + b i * d₁) := by
            intro y
            dsimp only [H]
            rw [star_sum, Finset.sum_mul]
            have hinner : ∀ d₁ : ZMod (P + 1),
                (∏ i : Fin (r + 2), g i.castSucc (y + b i * d₁)) *
                (∑ d₂ : ZMod (P + 1), star (∏ i : Fin (r + 2), g i.castSucc (y + b i * d₂))) =
                ∑ h : ZMod (P + 1), ∏ i : Fin (r + 2), Δ h i (y + b i * d₁) := by
              intro d₁
              rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft d₁)]
              apply Finset.sum_congr rfl
              intro h _
              change (∏ i : Fin (r + 2), g i.castSucc (y + b i * d₁)) *
                  star (∏ i : Fin (r + 2), g i.castSucc (y + b i * (d₁ + h))) = _
              rw [star_prod, ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro i _
              dsimp only [Δ]
              have harg : y + b i * (d₁ + h) = y + b i * d₁ + b i * h := by ring
              rw [harg]
            simp_rw [hinner]
            rw [Finset.sum_comm]
          simp_rw [hper]
          rw [Finset.sum_comm]
        have hre := congrArg Complex.re hC
        rw [Complex.ofReal_re, Complex.re_sum] at hre
        rw [hre]
        exact Finset.sum_le_sum (fun h _ => Complex.re_le_norm _)
      let A (h : ZMod (P + 1)) : ℝ :=
        ‖∑ y : ZMod (P + 1), ∑ d₁ : ZMod (P + 1), ∏ i : Fin (r + 2), Δ h i (y + b i * d₁)‖
      have hS2 : ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin (r + 3), g i (x + c i * d)‖ ^ 2 ≤
          ((P + 1 : ℕ) : ℝ) * ∑ h : ZMod (P + 1), A h := by
        rw [hS_eq]
        exact hCS.trans (mul_le_mul_of_nonneg_left hH_expand (by positivity))
      have hpow_main :
          ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin (r + 3), g i (x + c i * d)‖ ^ (2 ^ (r + 2)) ≤
          ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1)) *
            (((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - 1) * ∑ h : ZMod (P + 1), A h ^ (2 ^ (r + 1))) := by
        have h1 := pow_le_pow_left₀ (sq_nonneg _) hS2 (2 ^ (r + 1))
        have hexp : 2 * 2 ^ (r + 1) = 2 ^ (r + 2) := by ring
        rw [← pow_mul, hexp, mul_pow] at h1
        have h2 := sum_pow_two_pow_le (Finset.univ : Finset (ZMod (P + 1))) (r + 1) A
          (fun _ _ => norm_nonneg _)
        rw [Finset.card_univ, ZMod.card] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hih_sum :
          ∑ h : ZMod (P + 1), A h ^ (2 ^ (r + 1)) ≤
          ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) * (cubeSum (r + 2) (g 0)).re := by
        have hper : ∀ h : ZMod (P + 1),
            A h ^ (2 ^ (r + 1)) ≤
            ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) * (cubeSum (r + 1) (Δ h 0)).re := by
          intro h
          apply gen_von_neumann (r + 1) (by omega) b hb_inj (Δ h)
          intro i hi z
          have hne0 : i.castSucc ≠ 0 := fun he => hi (by
            apply Fin.ext
            simpa using congrArg Fin.val he)
          dsimp only [Δ]
          rw [norm_mul, norm_star]
          have h1 := hg i.castSucc hne0 z
          have h2 := hg i.castSucc hne0 (z + b i * h)
          nlinarith [norm_nonneg (g i.castSucc z), norm_nonneg (g i.castSucc (z + b i * h))]
        calc
          ∑ h : ZMod (P + 1), A h ^ (2 ^ (r + 1))
              ≤ ∑ h : ZMod (P + 1),
                  ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) * (cubeSum (r + 1) (Δ h 0)).re :=
                Finset.sum_le_sum (fun h _ => hper h)
          _ = ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) *
                ∑ h : ZMod (P + 1), (cubeSum (r + 1) (fun z => g 0 z * star (g 0 (z + b 0 * h)))).re := by
                rw [← Finset.mul_sum]
                rfl
          _ = ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) * (cubeSum (r + 2) (g 0)).re := by
                congr 1
                have hcomp := Equiv.sum_comp (Equiv.mulLeft₀ (b 0) hb0)
                  (fun hl => (cubeSum (r + 1) (fun z => g 0 z * star (g 0 (z + hl)))).re)
                simp only [Equiv.mulLeft₀_apply] at hcomp
                rw [hcomp, ← Complex.re_sum, ← cubeSum_succ]
      have hexp_total :
          2 ^ (r + 1) + (2 ^ (r + 1) - 1) + (2 ^ (r + 2) - (r + 2)) = 2 ^ (r + 3) - (r + 3) := by
        have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by decide)
        have h2 : r + 2 ≤ 2 ^ (r + 2) := (Nat.lt_two_pow_self (n := r + 2)).le
        have h3 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
        have h4 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
        omega
      calc
        ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin (r + 3), g i (x + c i * d)‖ ^ (2 ^ (r + 2))
            ≤ ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1)) *
                (((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - 1) *
                  (((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 2) - (r + 2)) * (cubeSum (r + 2) (g 0)).re)) :=
              hpow_main.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hih_sum (by positivity)) (by positivity))
        _ = ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 3) - (r + 3)) * (cubeSum (r + 2) (g 0)).re := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp_total]

private lemma gen_von_neumann_at {P : ℕ} [Fact (P + 1).Prime] {r : ℕ} (hr : 1 ≤ r)
    (c : Fin (r + 1) → ZMod (P + 1)) (hc : Function.Injective c)
    (g : Fin (r + 1) → ZMod (P + 1) → ℂ) (i₀ : Fin (r + 1))
    (hg : ∀ i : Fin (r + 1), i ≠ i₀ → ∀ x, ‖g i x‖ ≤ 1) :
    ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin (r + 1), g i (x + c i * d)‖ ^ (2 ^ r) ≤
      ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1)) * (cubeSum r (g i₀)).re := by
  let σ := Equiv.swap (0 : Fin (r + 1)) i₀
  have hprod : ∀ x d : ZMod (P + 1),
      (∏ i : Fin (r + 1), g i (x + c i * d)) =
      ∏ i : Fin (r + 1), g (σ i) (x + c (σ i) * d) := fun x d =>
    (Equiv.prod_comp σ (fun i => g i (x + c i * d))).symm
  simp_rw [hprod]
  have h0 : g (σ 0) = g i₀ := by simp [σ]
  rw [← h0]
  apply gen_von_neumann r hr (fun i => c (σ i)) (hc.comp σ.injective) (fun i => g (σ i))
  intro i hi x
  apply hg (σ i)
  intro heq
  apply hi
  exact σ.injective (by simpa [σ] using heq)

private lemma bound_k_ap_even {P k : ℕ} [Fact (P + 1).Prime] (hk : 2 ≤ k) (hklt : k ≤ P + 1)
    (g : Fin k → ZMod (P + 1) → ℂ) (i₀ : Fin k)
    (hg : ∀ i : Fin k, i ≠ i₀ → ∀ x, ‖g i x‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcube : (cubeSum (k - 1) (g i₀)).re ≤ ((P + 1 : ℕ) : ℝ) ^ k * ε ^ (2 ^ (k - 1))) :
    ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d)‖ ≤
      ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  have hc_inj : Function.Injective (fun i : Fin (r + 1) => (i.val : ZMod (P + 1))) := by
    intro i j hij
    have hi : i.val < P + 1 := lt_of_lt_of_le i.isLt hklt
    have hj : j.val < P + 1 := lt_of_lt_of_le j.isLt hklt
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval
  have hgvn := gen_von_neumann_at hr (fun i : Fin (r + 1) => (i.val : ZMod (P + 1))) hc_inj g i₀ hg
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub] at hcube
  have hpow_le :
      ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (r + 1), g i (x + (i.val : ZMod (P + 1)) * d)‖ ^ (2 ^ r) ≤
        (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ (2 ^ r) := by
    have hexp : 2 ^ (r + 1) - (r + 1) + (r + 1) = 2 * 2 ^ r := by
      have hle : r + 1 ≤ 2 ^ (r + 1) := (Nat.lt_two_pow_self (n := r + 1)).le
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    calc
      _ ≤ ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1)) *
            (((P + 1 : ℕ) : ℝ) ^ (r + 1) * ε ^ (2 ^ r)) :=
          hgvn.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
      _ = ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1) + (r + 1)) * ε ^ (2 ^ r) := by
            rw [← mul_assoc, ← pow_add]
      _ = (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ (2 ^ r) := by
            rw [hexp, mul_pow, ← pow_mul]
  exact le_of_pow_le_pow_left₀ (pow_ne_zero r (by decide)) (by positivity) hpow_le

private lemma bound_k_ap_with_char {P k : ℕ} [Fact (P + 1).Prime] (hk : 3 ≤ k) (hklt : k ≤ P + 1)
    (F : ZMod (P + 1) → ℂ) (g : Fin k → ZMod (P + 1) → ℂ)
    (jI jF : Fin k) (hIF : jI ≠ jF)
    (ξ₁ ξ₂ : ZMod (P + 1))
    (hgI : g jI = fun y => eChar ξ₁ y)
    (hgF : g jF = fun y => eChar ξ₂ y * F y)
    (hg_bdd : ∀ j : Fin k, j ≠ jI → j ≠ jF → ∀ y, ‖g j y‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcube : (cubeSum (max 2 (k - 2)) F).re ≤
      ((P + 1 : ℕ) : ℝ) ^ (max 2 (k - 2) + 1) * ε ^ (2 ^ (max 2 (k - 2)))) :
    ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d)‖ ≤
      ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hr : 1 ≤ r := by omega
  -- Pick another index j2 distinct from both jI and jF (possible since r + 2 >= 3).
  have hj2_ex : ∃ j₂ : Fin (r + 2), j₂ ≠ jI ∧ j₂ ≠ jF := by
    have hc : ((Finset.univ : Finset (Fin (r + 2))) \ ({jI, jF} : Finset (Fin (r + 2)))).card > 0 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hIF]
      omega
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hc
    have hnot := (Finset.mem_sdiff.mp hj₂).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨j₂, hnot.1, hnot.2⟩
  obtain ⟨j₂, hj2I, hj2F⟩ := hj2_ex
  let c : Fin (r + 2) → ZMod (P + 1) := fun i => (i.val : ZMod (P + 1))
  have hc_inj : Function.Injective c := by
    intro i j hij
    have hi : i.val < P + 1 := lt_of_lt_of_le i.isLt hklt
    have hj : j.val < P + 1 := lt_of_lt_of_le j.isLt hklt
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval
  have hdiff : c jF - c j₂ ≠ 0 := sub_ne_zero.mpr (hc_inj.ne hj2F.symm)
  let α : ZMod (P + 1) := (c jI - c j₂) * (c jF - c j₂)⁻¹
  let β : ZMod (P + 1) := (c jF - c jI) * (c jF - c j₂)⁻¹
  have hαβ1 : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_mul, show c jI - c j₂ + (c jF - c jI) = c jF - c j₂ by ring, mul_inv_cancel₀ hdiff]
  have hαβc : α * c jF + β * c j₂ = c jI := by
    dsimp only [α, β]
    have h1 : (c jI - c j₂) * (c jF - c j₂)⁻¹ * c jF + (c jF - c jI) * (c jF - c j₂)⁻¹ * c j₂ =
        c jI * ((c jF - c j₂) * (c jF - c j₂)⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hdiff, mul_one]
  have hchar_split : ∀ x d : ZMod (P + 1),
      eChar ξ₁ (x + c jI * d) =
      eChar (α * ξ₁) (x + c jF * d) * eChar (β * ξ₁) (x + c j₂ * d) := by
    intro x d
    rw [eChar_mul, eChar_mul, ← eChar_add]
    congr 1
    calc
      x + c jI * d = (α + β) * x + (α * c jF + β * c j₂) * d := by rw [hαβ1, hαβc, one_mul]
      _ = α * (x + c jF * d) + β * (x + c j₂ * d) := by ring
  let emb : Fin (r + 1) → Fin (r + 2) := jI.succAbove
  have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
  have hjF_in : ∃ iF : Fin (r + 1), emb iF = jF := Fin.exists_succAbove_eq hIF.symm
  obtain ⟨iF, hiF⟩ := hjF_in
  have hj2_in : ∃ i₂ : Fin (r + 1), emb i₂ = j₂ := Fin.exists_succAbove_eq hj2I
  obtain ⟨i₂, hi₂⟩ := hj2_in
  have hi2F : i₂ ≠ iF := fun h => hj2F (by rw [← hi₂, ← hiF, h])
  let g' : Fin (r + 1) → ZMod (P + 1) → ℂ := fun i y =>
    if i = iF then eChar (α * ξ₁ + ξ₂) y * F y
    else if i = i₂ then eChar (β * ξ₁) y * g j₂ y
    else g (emb i) y
  have hprod_eq : ∀ x d : ZMod (P + 1),
      (∏ i : Fin (r + 2), g i (x + c i * d)) =
      ∏ i : Fin (r + 1), g' i (x + c (emb i) * d) := by
    intro x d
    rw [Fin.prod_univ_succAbove _ jI, hgI]
    dsimp only
    rw [hchar_split x d]
    have hsplit_pair :
        (∏ i : Fin (r + 1), g' i (x + c (emb i) * d)) =
        eChar (α * ξ₁) (x + c jF * d) * eChar (β * ξ₁) (x + c j₂ * d) *
          ∏ i : Fin (r + 1), g (emb i) (x + c (emb i) * d) := by
      have hfactor : ∀ i : Fin (r + 1),
          g' i (x + c (emb i) * d) =
          (if i = iF then eChar (α * ξ₁) (x + c jF * d)
           else if i = i₂ then eChar (β * ξ₁) (x + c j₂ * d) else 1) *
            g (emb i) (x + c (emb i) * d) := by
        intro i
        dsimp only [g']
        by_cases h1 : i = iF
        · subst h1
          rw [if_pos rfl, if_pos rfl, hiF, hgF]
          dsimp only
          rw [eChar_add_left]
          ring
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : i = i₂
          · subst h2
            rw [if_pos rfl, if_pos rfl, hi₂]
          · rw [if_neg h2, if_neg h2, one_mul]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iF)]
      rw [if_pos rfl]
      congr 1
      have hi2_mem : i₂ ∈ Finset.univ.erase iF := Finset.mem_erase.mpr ⟨hi2F, Finset.mem_univ i₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase iF) _ hi2_mem]
      rw [if_neg hi2F, if_pos rfl]
      have hrest : ∏ i ∈ (Finset.univ.erase iF).erase i₂,
          (if i = iF then eChar (α * ξ₁) (x + c jF * d)
           else if i = i₂ then eChar (β * ξ₁) (x + c j₂ * d) else (1 : ℂ)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hneF : i ≠ iF := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [if_neg hneF, if_neg hne2]
      rw [hrest, mul_one]
    exact hsplit_pair.symm
  have hsum_eq :
      (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin (r + 2), g i (x + (i.val : ZMod (P + 1)) * d)) =
      ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin (r + 1), g' i (x + c (emb i) * d) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    exact hprod_eq x d
  rw [hsum_eq]
  have hg'_bdd : ∀ i : Fin (r + 1), i ≠ iF → ∀ y, ‖g' i y‖ ≤ 1 := by
    intro i hi y
    dsimp only [g']
    rw [if_neg hi]
    by_cases h2 : i = i₂
    · rw [if_pos h2, norm_mul, norm_eChar, one_mul]
      exact hg_bdd j₂ hj2I hj2F y
    · rw [if_neg h2]
      have hneI : emb i ≠ jI := Fin.succAbove_ne jI i
      have hneF : emb i ≠ jF := fun h => hi (hemb_inj (h.trans hiF.symm))
      exact hg_bdd (emb i) hneI hneF y
  have hgvn := gen_von_neumann_at hr (fun i => c (emb i)) (hc_inj.comp hemb_inj) g' iF hg'_bdd
  have hg'iF : g' iF = fun y => eChar (α * ξ₁ + ξ₂) y * F y := by
    ext y; simp [g']
  rw [hg'iF] at hgvn
  by_cases hr1 : r = 1
  · subst hr1
    have hmax : max 2 (1 + 2 - 2) = 2 := by decide
    rw [hmax] at hcube
    have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hgvn 2
    have hcube1_eq : (cubeSum 1 (fun y => eChar (α * ξ₁ + ξ₂) y * F y)).re =
        ‖fhat F (-(α * ξ₁ + ξ₂))‖ ^ 2 := by
      rw [cubeSum_one]
      simp only [Complex.ofReal_re]
      congr 2
      unfold fhat
      apply Finset.sum_congr rfl
      intro y _
      rw [eChar_neg_left, star_star, mul_comm]
    rw [hcube1_eq, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq
    have hf4 := fhat_pow_four_le_cubeSum_two F (-(α * ξ₁ + ξ₂))
    have hpow4 :
        ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin 2, g' i (x + c (emb i) * d)‖ ^ 4 ≤
        (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ 4 := by
      have h21 : 2 ^ 1 * 2 = 4 := by decide
      have h22 : (2 ^ (1 + 1) - (1 + 1)) * 2 = 4 := by decide
      have h23 : 2 * 2 = 4 := by decide
      rw [h21, h22, h23] at hsq
      calc
        _ ≤ ((P + 1 : ℕ) : ℝ) ^ 4 * (((P + 1 : ℕ) : ℝ) * (cubeSum 2 F).re) :=
            hsq.trans (mul_le_mul_of_nonneg_left hf4 (by positivity))
        _ ≤ ((P + 1 : ℕ) : ℝ) ^ 4 * (((P + 1 : ℕ) : ℝ) * (((P + 1 : ℕ) : ℝ) ^ 3 * ε ^ 4)) := by
            have h3 : 2 + 1 = 3 := by decide
            have h4 : 2 ^ 2 = 4 := by decide
            rw [h3, h4] at hcube
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
        _ = (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4
  · have hr2 : 2 ≤ r := by omega
    have hmax : max 2 (r + 2 - 2) = r := by omega
    rw [hmax] at hcube
    rw [cubeSum_phase_invariant r hr2 (α * ξ₁ + ξ₂) F] at hgvn
    have hpow_le :
        ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∏ i : Fin (r + 1), g' i (x + c (emb i) * d)‖ ^ (2 ^ r) ≤
        (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ (2 ^ r) := by
      have hexp : 2 ^ (r + 1) - (r + 1) + (r + 1) = 2 * 2 ^ r := by
        have hle : r + 1 ≤ 2 ^ (r + 1) := (Nat.lt_two_pow_self (n := r + 1)).le
        have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      calc
        _ ≤ ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1)) *
              (((P + 1 : ℕ) : ℝ) ^ (r + 1) * ε ^ (2 ^ r)) :=
            hgvn.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
        _ = ((P + 1 : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 1) + (r + 1)) * ε ^ (2 ^ r) := by
              rw [← mul_assoc, ← pow_add]
        _ = (((P + 1 : ℕ) : ℝ) ^ 2 * ε) ^ (2 ^ r) := by
              rw [hexp, mul_pow, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (pow_ne_zero r (by decide)) (by positivity) hpow_le

/-! ### Part 4: Smoothed interval weight `φ` and its Fourier `L¹` bound -/

private noncomputable def smoothWeight {P : ℕ} (M : ℕ) (x : ZMod (P + 1)) : ℝ :=
  let L := M / 4
  (∑ y : ZMod (P + 1),
    (if 1 ≤ y.val ∧ y.val ≤ M - L then (1 : ℝ) else 0) *
    (if (x - y).val < L then (1 : ℝ) else 0)) / (L : ℝ)

private lemma smoothWeight_nonneg {P : ℕ} (M : ℕ) (x : ZMod (P + 1)) :
    0 ≤ smoothWeight M x := by
  unfold smoothWeight
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> norm_num

private lemma smoothWeight_le_one {P : ℕ} {M : ℕ} (hM : 4 ≤ M) (hMq : M ≤ P + 1)
    (x : ZMod (P + 1)) : smoothWeight M x ≤ 1 := by
  unfold smoothWeight
  set L := M / 4
  have hLpos : 0 < L := by omega
  rw [div_le_one (by positivity : (0 : ℝ) < (L : ℝ))]
  have hsum :
      (∑ y : ZMod (P + 1),
        (if 1 ≤ y.val ∧ y.val ≤ M - L then (1 : ℝ) else 0) *
        (if (x - y).val < L then (1 : ℝ) else 0)) ≤
      ∑ y : ZMod (P + 1), if (x - y).val < L then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro y _
    split_ifs <;> norm_num
  have hcard : (∑ y : ZMod (P + 1), if (x - y).val < L then (1 : ℝ) else 0) = (L : ℝ) := by
    have hshift :
        (∑ y : ZMod (P + 1), if (x - y).val < L then (1 : ℝ) else 0) =
        ∑ z : ZMod (P + 1), if z.val < L then (1 : ℝ) else 0 := by
      let e : ZMod (P + 1) ≃ ZMod (P + 1) :=
        { toFun := fun y => x - y
          invFun := fun z => x - z
          left_inv := fun y => by ring
          right_inv := fun z => by ring }
      exact Equiv.sum_comp e (fun z => if z.val < L then (1 : ℝ) else 0)
    rw [hshift, Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun z : ZMod (P + 1) => z.val < L)).card = (Finset.range L).card := by
      apply Finset.card_nbij (fun z : ZMod (P + 1) => z.val)
      · intro z hz
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2)
      · intro z₁ _ z₂ _ heq
        exact Fin.ext heq
      · intro a ha
        have haL : a < L := Finset.mem_range.mp (Finset.mem_coe.mp ha)
        have haq : a < P + 1 := by omega
        refine ⟨(a : ZMod (P + 1)), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt haq]; exact haL⟩), ?_⟩
        exact ZMod.val_natCast_of_lt haq
    rw [Finset.card_range] at hfilt
    exact_mod_cast hfilt
  linarith

private lemma smoothWeight_eq_zero_of_not_mem {P : ℕ} {M : ℕ} (hM : 4 ≤ M) (hMq : M ≤ P + 1)
    {x : ZMod (P + 1)} (hx : ¬ (1 ≤ x.val ∧ x.val ≤ M)) : smoothWeight M x = 0 := by
  unfold smoothWeight
  set L := M / 4
  have hzero : ∀ y : ZMod (P + 1),
      (if 1 ≤ y.val ∧ y.val ≤ M - L then (1 : ℝ) else 0) *
      (if (x - y).val < L then (1 : ℝ) else 0) = 0 := by
    intro y
    by_cases hy : 1 ≤ y.val ∧ y.val ≤ M - L
    · by_cases hxy : (x - y).val < L
      · exfalso
        have hsum_val : (y + (x - y)).val = y.val + (x - y).val := by
          rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
        have hxy_eq : y + (x - y) = x := by ring
        rw [hxy_eq] at hsum_val
        omega
      · simp [hxy]
    · simp [hy]
  simp [hzero]

private lemma smoothWeight_eq_one_of_mem {P : ℕ} {M : ℕ} (hM : 4 ≤ M) (hMq : M ≤ P + 1)
    {x : ZMod (P + 1)} (hxlo : M / 4 ≤ x.val) (hxhi : x.val ≤ M - M / 4) :
    smoothWeight M x = 1 := by
  unfold smoothWeight
  set L := M / 4
  have hLpos : 0 < L := by omega
  rw [div_eq_one_iff_eq (by positivity : (L : ℝ) ≠ 0)]
  have hterm : ∀ y : ZMod (P + 1),
      (if 1 ≤ y.val ∧ y.val ≤ M - L then (1 : ℝ) else 0) *
      (if (x - y).val < L then (1 : ℝ) else 0) =
      if (x - y).val < L then (1 : ℝ) else 0 := by
    intro y
    by_cases hxy : (x - y).val < L
    · have hy_val : y.val = x.val - (x - y).val := by
        let z : ZMod (P + 1) := ((x.val - (x - y).val : ℕ) : ZMod (P + 1))
        have hzx : z.val = x.val - (x - y).val := ZMod.val_natCast_of_lt (by omega)
        have hadd : z + (x - y) = x := by
          apply Fin.ext
          change (z + (x - y)).val = x.val
          rw [ZMod.val_add, hzx, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (ZMod.val_lt x)]
        have hyz : y = z := by linear_combination -hadd
        conv_lhs => rw [hyz]
        exact hzx
      have hy : 1 ≤ y.val ∧ y.val ≤ M - L := by omega
      simp [hy, hxy]
    · simp [hxy]
  simp_rw [hterm]
  have hshift :
      (∑ y : ZMod (P + 1), if (x - y).val < L then (1 : ℝ) else 0) =
      ∑ z : ZMod (P + 1), if z.val < L then (1 : ℝ) else 0 := by
    let e : ZMod (P + 1) ≃ ZMod (P + 1) :=
      { toFun := fun y => x - y
        invFun := fun z => x - z
        left_inv := fun y => by ring
        right_inv := fun z => by ring }
    exact Equiv.sum_comp e (fun z => if z.val < L then (1 : ℝ) else 0)
  rw [hshift, Finset.sum_boole]
  have hfilt : (Finset.univ.filter (fun z : ZMod (P + 1) => z.val < L)).card = (Finset.range L).card := by
    apply Finset.card_nbij (fun z : ZMod (P + 1) => z.val)
    · intro z hz
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2)
    · intro z₁ _ z₂ _ heq
      exact Fin.ext heq
    · intro a ha
      have haL : a < L := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have haq : a < P + 1 := by omega
      refine ⟨(a : ZMod (P + 1)), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt haq]; exact haL⟩), ?_⟩
      exact ZMod.val_natCast_of_lt haq
  rw [Finset.card_range] at hfilt
  exact_mod_cast hfilt

private lemma smoothWeight_fourier_l1 {P : ℕ} {M : ℕ} (hM : 12 ≤ M) (hMq : M ≤ P + 1) :
    ∑ ξ : ZMod (P + 1), ‖fhat (fun x => (smoothWeight M x : ℂ)) ξ‖ ≤
      2 * ((P + 1 : ℕ) : ℝ) := by
  set L := M / 4
  have hL3 : 3 ≤ L := by omega
  let indA : ZMod (P + 1) → ℂ := fun y => if 1 ≤ y.val ∧ y.val ≤ M - L then 1 else 0
  let indB : ZMod (P + 1) → ℂ := fun z => if z.val < L then 1 else 0
  have hphi_eq : (fun x : ZMod (P + 1) => (smoothWeight M x : ℂ)) =
      fun x => ((L : ℂ)⁻¹) * ∑ y : ZMod (P + 1), indA y * indB (x - y) := by
    ext x
    unfold smoothWeight
    push_cast
    rw [div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [indA, indB]
    split_ifs <;> simp
  have hfhat_eq : ∀ ξ : ZMod (P + 1),
      fhat (fun x => (smoothWeight M x : ℂ)) ξ = ((L : ℂ)⁻¹) * (fhat indA ξ * fhat indB ξ) := by
    intro ξ
    rw [hphi_eq]
    unfold fhat
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact fhat_conv indA indB ξ
  have hnormA : ∑ x : ZMod (P + 1), ‖indA x‖ ^ 2 ≤ (M - L : ℝ) := by
    have hterm : ∀ x : ZMod (P + 1), ‖indA x‖ ^ 2 = if 1 ≤ x.val ∧ x.val ≤ M - L then (1 : ℝ) else 0 := by
      intro x; dsimp only [indA]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M - L)).card ≤ M - L := by
      have hinj : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M - L)).card ≤
          (Finset.Icc 1 (M - L)).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod (P + 1) => x.val)
        · intro x hx
          have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr h)
        · intro x₁ _ x₂ _ heq
          exact Fin.ext heq
      rw [Nat.card_Icc] at hinj
      omega
    have hcast : ((M - L : ℕ) : ℝ) = (M : ℝ) - (L : ℝ) := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast hcard
  have hnormB : ∑ x : ZMod (P + 1), ‖indB x‖ ^ 2 ≤ (L : ℝ) := by
    have hterm : ∀ x : ZMod (P + 1), ‖indB x‖ ^ 2 = if x.val < L then (1 : ℝ) else 0 := by
      intro x; dsimp only [indB]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun x : ZMod (P + 1) => x.val < L)).card ≤ L := by
      have hinj : (Finset.univ.filter (fun x : ZMod (P + 1) => x.val < L)).card ≤
          (Finset.range L).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod (P + 1) => x.val)
        · intro x hx
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        · intro x₁ _ x₂ _ heq
          exact Fin.ext heq
      rw [Finset.card_range] at hinj
      exact hinj
    exact_mod_cast hcard
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (P + 1)))
    (fun ξ => ‖fhat indA ξ‖) (fun ξ => ‖fhat indB ξ‖)
  rw [plancherel indA, plancherel indB] at hcs
  have hML : (M : ℝ) - (L : ℝ) ≤ 4 * (L : ℝ) := by
    have : M ≤ 5 * L := by omega
    have hcast : (M : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast this
    linarith
  have hprod_bound :
      (∑ ξ : ZMod (P + 1), ‖fhat indA ξ‖ * ‖fhat indB ξ‖) ^ 2 ≤
      (2 * ((P + 1 : ℕ) : ℝ) * (L : ℝ)) ^ 2 := by
    have h1 : ((P + 1 : ℕ) : ℝ) * ∑ x : ZMod (P + 1), ‖indA x‖ ^ 2 ≤
        ((P + 1 : ℕ) : ℝ) * ((M : ℝ) - (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hnormA (by positivity)
    have h2 : ((P + 1 : ℕ) : ℝ) * ∑ x : ZMod (P + 1), ‖indB x‖ ^ 2 ≤
        ((P + 1 : ℕ) : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hnormB (by positivity)
    have hML0 : (0 : ℝ) ≤ (M : ℝ) - (L : ℝ) := by
      have : L ≤ M := by omega
      have hcast : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have h3 : (((P + 1 : ℕ) : ℝ) * ∑ x : ZMod (P + 1), ‖indA x‖ ^ 2) *
        (((P + 1 : ℕ) : ℝ) * ∑ x : ZMod (P + 1), ‖indB x‖ ^ 2) ≤
        (((P + 1 : ℕ) : ℝ) * ((M : ℝ) - (L : ℝ))) * (((P + 1 : ℕ) : ℝ) * (L : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity) hML0)
    have h4 : (((P + 1 : ℕ) : ℝ) * ((M : ℝ) - (L : ℝ))) * (((P + 1 : ℕ) : ℝ) * (L : ℝ)) ≤
        (2 * ((P + 1 : ℕ) : ℝ) * (L : ℝ)) ^ 2 := by
      have hL_eq : (((P + 1 : ℕ) : ℝ) * ((M : ℝ) - (L : ℝ))) * (((P + 1 : ℕ) : ℝ) * (L : ℝ)) =
          ((P + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) * ((M : ℝ) - (L : ℝ)) := by ring
      have hR_eq : ((P + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) * (4 * (L : ℝ)) =
          (2 * ((P + 1 : ℕ) : ℝ) * (L : ℝ)) ^ 2 := by ring
      rw [hL_eq, ← hR_eq]
      exact mul_le_mul_of_nonneg_left hML (by positivity)
    exact (hcs.trans h3).trans h4
  have hsum_AB : ∑ ξ : ZMod (P + 1), ‖fhat indA ξ‖ * ‖fhat indB ξ‖ ≤
      2 * ((P + 1 : ℕ) : ℝ) * (L : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hprod_bound
  have hnorm_sum :
      ∑ ξ : ZMod (P + 1), ‖fhat (fun x => (smoothWeight M x : ℂ)) ξ‖ =
      (L : ℝ)⁻¹ * ∑ ξ : ZMod (P + 1), ‖fhat indA ξ‖ * ‖fhat indB ξ‖ := by
    simp_rw [hfhat_eq, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
  rw [hnorm_sum]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  calc
    (L : ℝ)⁻¹ * ∑ ξ : ZMod (P + 1), ‖fhat indA ξ‖ * ‖fhat indB ξ‖
        ≤ (L : ℝ)⁻¹ * (2 * ((P + 1 : ℕ) : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_AB (by positivity)
    _ = 2 * ((P + 1 : ℕ) : ℝ) := by field_simp [hLpos.ne']

private lemma bound_k_ap_odd_smooth {P k M : ℕ} [Fact (P + 1).Prime] (hk : 3 ≤ k) (hklt : k ≤ P + 1)
    (hM : 12 ≤ M) (hMq : M ≤ P + 1)
    (F : ZMod (P + 1) → ℝ) (g : Fin k → ZMod (P + 1) → ℝ)
    (jI jF : Fin k) (hIF : jI ≠ jF)
    (hgI : g jI = smoothWeight M)
    (hgF : g jF = fun y => smoothWeight M y * F y)
    (hg_bdd : ∀ j : Fin k, j ≠ jI → j ≠ jF → ∀ y, |g j y| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcube : (cubeSum (max 2 (k - 2)) (fun y => (F y : ℂ))).re ≤
      ((P + 1 : ℕ) : ℝ) ^ (max 2 (k - 2) + 1) * ε ^ (2 ^ (max 2 (k - 2)))) :
    |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d)| ≤
      4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
  let q : ℂ := ((P + 1 : ℕ) : ℂ)
  have hq_pos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := by positivity
  let phiC : ZMod (P + 1) → ℂ := fun y => (smoothWeight M y : ℂ)
  let FC : ZMod (P + 1) → ℂ := fun y => (F y : ℂ)
  let gC (ξ₁ ξ₂ : ZMod (P + 1)) (i : Fin k) (y : ZMod (P + 1)) : ℂ :=
    if i = jI then eChar ξ₁ y
    else if i = jF then eChar ξ₂ y * FC y
    else (g i y : ℂ)
  have hS_eq :
      q ^ 2 * ((∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d) : ℝ) : ℂ) =
      ∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
        fhat phiC ξ₁ * fhat phiC ξ₂ *
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d) := by
    have hinner : ∀ x d : ZMod (P + 1),
        q ^ 2 * ∏ i : Fin k, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ) =
        ∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
          fhat phiC ξ₁ * fhat phiC ξ₂ *
            ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d) := by
      intro x d
      have hprod_real :
          (∏ i : Fin k, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ)) =
          phiC (x + (jI.val : ZMod (P + 1)) * d) *
          (phiC (x + (jF.val : ZMod (P + 1)) * d) * FC (x + (jF.val : ZMod (P + 1)) * d)) *
          ∏ i ∈ (Finset.univ.erase jI).erase jF, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jI)]
        have hjF_mem : jF ∈ Finset.univ.erase jI := Finset.mem_erase.mpr ⟨hIF.symm, Finset.mem_univ jF⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase jI) _ hjF_mem, ← mul_assoc]
        rw [hgI, hgF]
        simp [phiC, FC]
      have hprod_ξ : ∀ ξ₁ ξ₂ : ZMod (P + 1),
          (∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)) =
          eChar ξ₁ (x + (jI.val : ZMod (P + 1)) * d) *
          (eChar ξ₂ (x + (jF.val : ZMod (P + 1)) * d) * FC (x + (jF.val : ZMod (P + 1)) * d)) *
          ∏ i ∈ (Finset.univ.erase jI).erase jF, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ) := by
        intro ξ₁ ξ₂
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jI)]
        have hjF_mem : jF ∈ Finset.univ.erase jI := Finset.mem_erase.mpr ⟨hIF.symm, Finset.mem_univ jF⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase jI) _ hjF_mem, ← mul_assoc]
        dsimp only [gC]
        rw [if_pos rfl, if_neg hIF.symm, if_pos rfl]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hneF : i ≠ jF := (Finset.mem_erase.mp hi).1
        have hneI : i ≠ jI := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [if_neg hneI, if_neg hneF]
      rw [hprod_real]
      simp_rw [hprod_ξ]
      have hinv1 := fourier_inv phiC (x + (jI.val : ZMod (P + 1)) * d)
      have hinv2 := fourier_inv phiC (x + (jF.val : ZMod (P + 1)) * d)
      have hl :
          q ^ 2 * (phiC (x + (jI.val : ZMod (P + 1)) * d) *
            (phiC (x + (jF.val : ZMod (P + 1)) * d) * FC (x + (jF.val : ZMod (P + 1)) * d)) *
            ∏ i ∈ (Finset.univ.erase jI).erase jF, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ)) =
          (q * phiC (x + (jI.val : ZMod (P + 1)) * d)) *
            (q * phiC (x + (jF.val : ZMod (P + 1)) * d)) *
            (FC (x + (jF.val : ZMod (P + 1)) * d) *
              ∏ i ∈ (Finset.univ.erase jI).erase jF, (g i (x + (i.val : ZMod (P + 1)) * d) : ℂ)) := by
        ring
      rw [hl]
      dsimp only [q]
      rw [hinv1, hinv2, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ξ₁ _
      apply Finset.sum_congr rfl; intro ξ₂ _
      ring
    push_cast
    simp_rw [Finset.mul_sum, hinner]
    have hL :
        (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
          fhat phiC ξ₁ * fhat phiC ξ₂ *
            ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)) =
        ∑ p : ZMod (P + 1) × ZMod (P + 1), ∑ r : ZMod (P + 1) × ZMod (P + 1),
          fhat phiC r.1 * fhat phiC r.2 *
            ∏ i : Fin k, gC r.1 r.2 i (p.1 + (i.val : ZMod (P + 1)) * p.2) := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p _ => (Fintype.sum_prod_type' _).symm
    have hR :
        (∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1), ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          fhat phiC ξ₁ * fhat phiC ξ₂ *
            ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)) =
        ∑ r : ZMod (P + 1) × ZMod (P + 1), ∑ p : ZMod (P + 1) × ZMod (P + 1),
          fhat phiC r.1 * fhat phiC r.2 *
            ∏ i : Fin k, gC r.1 r.2 i (p.1 + (i.val : ZMod (P + 1)) * p.2) := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun r _ => (Fintype.sum_prod_type' _).symm
    rw [hL, hR]
    exact Finset.sum_comm
  have hnorm_eq := congrArg norm hS_eq
  dsimp only [q] at hnorm_eq
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hper : ∀ ξ₁ ξ₂ : ZMod (P + 1),
      ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)‖ ≤
        ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
    intro ξ₁ ξ₂
    apply bound_k_ap_with_char hk hklt FC (gC ξ₁ ξ₂) jI jF hIF ξ₁ ξ₂
    · ext y; simp [gC]
    · ext y; simp [gC, hIF.symm]
    · intro j hjI hjF y
      dsimp only [gC]
      rw [if_neg hjI, if_neg hjF, Complex.norm_real, Real.norm_eq_abs]
      exact hg_bdd j hjI hjF y
    · exact hε
    · exact hcube
  have hl1 : ∑ ξ : ZMod (P + 1), ‖fhat phiC ξ‖ ≤ 2 * ((P + 1 : ℕ) : ℝ) :=
    smoothWeight_fourier_l1 hM hMq
  have hbound :
      ((P + 1 : ℕ) : ℝ) ^ 2 *
        |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d)| ≤
      (2 * ((P + 1 : ℕ) : ℝ)) * (2 * ((P + 1 : ℕ) : ℝ)) * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
    rw [hnorm_eq]
    calc
      ‖∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
          fhat phiC ξ₁ * fhat phiC ξ₂ *
            ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)‖
          ≤ ∑ ξ₁ : ZMod (P + 1), ‖∑ ξ₂ : ZMod (P + 1),
              fhat phiC ξ₁ * fhat phiC ξ₂ *
                ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
                  ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)‖ := norm_sum_le _ _
      _ ≤ ∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
            ‖fhat phiC ξ₁ * fhat phiC ξ₂ *
              ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
                ∏ i : Fin k, gC ξ₁ ξ₂ i (x + (i.val : ZMod (P + 1)) * d)‖ :=
            Finset.sum_le_sum (fun ξ₁ _ => norm_sum_le _ _)
      _ ≤ ∑ ξ₁ : ZMod (P + 1), ∑ ξ₂ : ZMod (P + 1),
            ‖fhat phiC ξ₁‖ * ‖fhat phiC ξ₂‖ * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
            apply Finset.sum_le_sum; intro ξ₁ _
            apply Finset.sum_le_sum; intro ξ₂ _
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hper ξ₁ ξ₂) (by positivity)
      _ = (∑ ξ₁ : ZMod (P + 1), ‖fhat phiC ξ₁‖) * (∑ ξ₂ : ZMod (P + 1), ‖fhat phiC ξ₂‖) *
            (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
      _ ≤ (2 * ((P + 1 : ℕ) : ℝ)) * (2 * ((P + 1 : ℕ) : ℝ)) * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
            have hnn : 0 ≤ ∑ ξ : ZMod (P + 1), ‖fhat phiC ξ‖ :=
              Finset.sum_nonneg (fun _ _ => norm_nonneg _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hl1 hl1 hnn (by positivity)) (by positivity)
  have hmul : ((P + 1 : ℕ) : ℝ) ^ 2 *
      |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin k, g i (x + (i.val : ZMod (P + 1)) * d)| ≤
      ((P + 1 : ℕ) : ℝ) ^ 2 * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by linarith
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hq_pos)

/-! ### Part 5: Wraparound elimination and main-term AP lower bound -/

private lemma no_wrap_of_pos_step {P M k : ℕ} (h2M : 2 * M < P + 1)
    {x d : ZMod (P + 1)} (hd_le : d.val ≤ M)
    (hin : ∀ j : Fin k, 1 ≤ (x + (j.val : ZMod (P + 1)) * d).val ∧
      (x + (j.val : ZMod (P + 1)) * d).val ≤ M) :
    ∀ j : Fin k, (x + (j.val : ZMod (P + 1)) * d).val = x.val + j.val * d.val := by
  intro j
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => simp
  | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_lt hm
      have hprev := ih hm_lt
      have hprev_le : (x + ((m : ℕ) : ZMod (P + 1)) * d).val ≤ M := (hin ⟨m, hm_lt⟩).2
      have hstep : x + (((m + 1 : ℕ) : ZMod (P + 1)) * d) =
          (x + ((m : ℕ) : ZMod (P + 1)) * d) + d := by
        push_cast; ring
      change (x + (((m + 1 : ℕ) : ZMod (P + 1)) * d)).val = x.val + (m + 1) * d.val
      rw [hstep, ZMod.val_add, Nat.mod_eq_of_lt (by omega), hprev]
      ring

private lemma monoAP_of_zmod_ap {P M k : ℕ} (hk : 2 ≤ k) (h2M : 2 * M < P + 1)
    (χ : ℕ → Fin 2) (c : Fin 2) {x d : ZMod (P + 1)} (hd0 : d ≠ 0)
    (hmem : ∀ j : Fin k,
      (1 ≤ (x + (j.val : ZMod (P + 1)) * d).val ∧ (x + (j.val : ZMod (P + 1)) * d).val ≤ M) ∧
      χ (x + (j.val : ZMod (P + 1)) * d).val = c) :
    ∃ b r : ℕ, 0 < r ∧ ∀ j < k, (1 ≤ b + j * r ∧ b + j * r ≤ M) ∧ χ (b + j * r) = χ b := by
  by_cases hd_le : d.val ≤ M
  · have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
    have hval := no_wrap_of_pos_step h2M hd_le (fun j => (hmem j).1)
    have h0c : χ x.val = c := by
      have := (hmem ⟨0, by omega⟩).2
      simpa using this
    refine ⟨x.val, d.val, hpos, fun j hj => ?_⟩
    have hv := hval ⟨j, hj⟩
    have hm := hmem ⟨j, hj⟩
    rw [hv] at hm
    exact ⟨hm.1, hm.2.trans h0c.symm⟩
  · have hneg_ne : -d ≠ 0 := neg_ne_zero.mpr hd0
    have hneg_pos : 0 < (-d).val := Nat.pos_of_ne_zero (fun h => hneg_ne ((ZMod.val_eq_zero (-d)).mp h))
    have hneg_le : (-d).val ≤ M := by
      have h0 : 1 ≤ x.val ∧ x.val ≤ M := by
        simpa using (hmem ⟨0, by omega⟩).1
      have h1 : 1 ≤ (x + d).val ∧ (x + d).val ≤ M := by
        simpa using (hmem ⟨1, by omega⟩).1
      have hadd := ZMod.val_add x d
      have hneg_val : (-d).val = (P + 1) - d.val := by
        have hsum : d + (-d) = 0 := add_neg_cancel d
        have hv := congrArg ZMod.val hsum
        rw [ZMod.val_add, ZMod.val_zero] at hv
        have hd_lt : d.val < P + 1 := ZMod.val_lt d
        have hnd_lt : (-d).val < P + 1 := ZMod.val_lt (-d)
        have hsum_pos : 0 < d.val + (-d).val := by omega
        have hsum_lt : d.val + (-d).val < 2 * (P + 1) := by omega
        have hdiv : (P + 1) ∣ (d.val + (-d).val) := Nat.dvd_of_mod_eq_zero hv
        obtain ⟨t, ht⟩ := hdiv
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        omega
      have hd_lt : d.val < P + 1 := ZMod.val_lt d
      have hxd_ge : P + 1 ≤ x.val + d.val := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at hadd
        omega
      have hxd_mod : (x.val + d.val) % (P + 1) = x.val + d.val - (P + 1) := by
        have hrew : x.val + d.val = (P + 1) + (x.val + d.val - (P + 1)) := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hxd_mod] at hadd
      omega
    let x' : ZMod (P + 1) := x + ((k - 1 : ℕ) : ZMod (P + 1)) * d
    have hmem' : ∀ j : Fin k,
        (1 ≤ (x' + (j.val : ZMod (P + 1)) * (-d)).val ∧
          (x' + (j.val : ZMod (P + 1)) * (-d)).val ≤ M) ∧
        χ (x' + (j.val : ZMod (P + 1)) * (-d)).val = c := by
      intro j
      have heq : x' + (j.val : ZMod (P + 1)) * (-d) =
          x + (((k - 1 - j.val : ℕ) : ZMod (P + 1)) * d) := by
        dsimp only [x']
        have hsub : ((k - 1 - j.val : ℕ) : ZMod (P + 1)) =
            ((k - 1 : ℕ) : ZMod (P + 1)) - (j.val : ZMod (P + 1)) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        ring
      rw [heq]
      exact hmem ⟨k - 1 - j.val, by omega⟩
    have hval := no_wrap_of_pos_step h2M hneg_le (fun j => (hmem' j).1)
    have h0c : χ x'.val = c := by
      have := (hmem' ⟨0, by omega⟩).2
      simpa using this
    refine ⟨x'.val, (-d).val, hneg_pos, fun j hj => ?_⟩
    have hv := hval ⟨j, hj⟩
    have hm := hmem' ⟨j, hj⟩
    rw [hv] at hm
    exact ⟨hm.1, hm.2.trans h0c.symm⟩

private lemma main_term_smooth_ge {P M k : ℕ} (hk : 3 ≤ k) (hM : 12 ≤ M) (h2M : 2 * M < P + 1) :
    (((M / 4) * ((M / 4) / (k - 1)) : ℕ) : ℝ) ≤
      ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
        ∏ i : Fin k, smoothWeight M (x + (i.val : ZMod (P + 1)) * d) := by
  set L := M / 4
  set R := L / (k - 1)
  let S : Finset (ZMod (P + 1) × ZMod (P + 1)) :=
    (Finset.Ico L (L + L) ×ˢ Finset.Icc 1 R).image
      (fun p => ((p.1 : ZMod (P + 1)), (p.2 : ZMod (P + 1))))
  have hS_card : S.card = L * R := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Nat.card_Ico, Nat.card_Icc]
      have h1 : L + L - L = L := Nat.add_sub_cancel L L
      have h2 : R + 1 - 1 = R := Nat.add_sub_cancel R 1
      rw [h1, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      have hp1_1 : p₁.1 < P + 1 := by
        have := (Finset.mem_Ico.mp h1.1).2; omega
      have hp2_1 : p₂.1 < P + 1 := by
        have := (Finset.mem_Ico.mp h2.1).2; omega
      have hp1_2 : p₁.2 < P + 1 := by
        have hle : R ≤ L := Nat.div_le_self L (k - 1)
        have := (Finset.mem_Icc.mp h1.2).2; omega
      have hp2_2 : p₂.2 < P + 1 := by
        have hle : R ≤ L := Nat.div_le_self L (k - 1)
        have := (Finset.mem_Icc.mp h2.2).2; omega
      have he1 := congrArg (fun q : ZMod (P + 1) × ZMod (P + 1) => q.1.val) heq
      have he2 := congrArg (fun q : ZMod (P + 1) × ZMod (P + 1) => q.2.val) heq
      rw [ZMod.val_natCast_of_lt hp1_1, ZMod.val_natCast_of_lt hp2_1] at he1
      rw [ZMod.val_natCast_of_lt hp1_2, ZMod.val_natCast_of_lt hp2_2] at he2
      exact Prod.ext he1 he2
  have hS_one : ∀ q ∈ S, ∏ i : Fin k, smoothWeight M (q.1 + (i.val : ZMod (P + 1)) * q.2) = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have h1 := Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    apply Finset.prod_eq_one
    intro i _
    have hmul_le : i.val * p.2 ≤ L := by
      have hi : i.val ≤ k - 1 := by omega
      have hR : (k - 1) * R ≤ L := Nat.mul_div_le L (k - 1)
      have h1' : i.val * p.2 ≤ (k - 1) * R := Nat.mul_le_mul hi h2.2
      omega
    have hsum_le : p.1 + i.val * p.2 ≤ M - L := by omega
    have hsum_lt : p.1 + i.val * p.2 < P + 1 := by omega
    have hval : ((p.1 : ZMod (P + 1)) + (i.val : ZMod (P + 1)) * (p.2 : ZMod (P + 1))).val =
        p.1 + i.val * p.2 := by
      have hcast : (p.1 : ZMod (P + 1)) + (i.val : ZMod (P + 1)) * (p.2 : ZMod (P + 1)) =
          ((p.1 + i.val * p.2 : ℕ) : ZMod (P + 1)) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
    apply smoothWeight_eq_one_of_mem (by omega) (by omega)
    · rw [hval]; omega
    · rw [hval]; omega
  rw [← Fintype.sum_prod_type']
  have hle : (∑ q ∈ S, ∏ i : Fin k, smoothWeight M (q.1 + (i.val : ZMod (P + 1)) * q.2)) ≤
      ∑ q ∈ (Finset.univ : Finset (ZMod (P + 1) × ZMod (P + 1))),
        ∏ i : Fin k, smoothWeight M (q.1 + (i.val : ZMod (P + 1)) * q.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun q _ _ => Finset.prod_nonneg (fun i _ => smoothWeight_nonneg M _))
  have hS_sum : (∑ q ∈ S, ∏ i : Fin k, smoothWeight M (q.1 + (i.val : ZMod (P + 1)) * q.2)) =
      ((L * R : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl hS_one, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
  linarith

/-! ### Part 6: Assembly of `OMA.R_Erdos138_erdos_138_variants_upper_R2.H1` -/

theorem main_solution : OMA.R_Erdos138_erdos_138_variants_upper_R2.H1 := by
  intro k M P hk hprime h2M h4M hbig χ δ hδ0 hδ1 hcube_lt
  haveI : Fact (P + 1).Prime := ⟨hprime⟩
  set q : ℕ := P + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h2k_ge : 8 ≤ 2 ^ k := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)
  have hq_ge : 24576 ≤ q := by
    have : 1024 * 3 * 8 ≤ 1024 * k * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hk) h2k_ge
    omega
  have hM_ge : 6144 ≤ M := by omega
  have hk_lt_q : k ≤ P + 1 := by
    have : k ≤ 1024 * k * 2 ^ k := by
      calc k = 1 * k * 1 := by ring
      _ ≤ 1024 * k * 2 ^ k := Nat.mul_le_mul (Nat.mul_le_mul_right k (by decide)) (by omega)
    omega
  let s : ℕ := max 2 (if Odd k then k - 2 else k - 1)
  let F : ZMod (P + 1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
  let ε : ℝ := 1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hcube_zmod : (cubeSum s (fun x => (F x : ℂ))).re <
      ((P + 1 : ℕ) : ℝ) ^ (s + 1) * ε ^ (2 ^ s) := by
    rw [cubeSum_ofReal, Complex.ofReal_re]
    have heq_cube :
        (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
          ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)) =
        ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
          ∏ J : Finset (Fin s),
            (if 1 ≤ (x + ∑ j ∈ J, h j).val ∧ (x + ∑ j ∈ J, h j).val ≤ M
              then (if χ (x + ∑ j ∈ J, h j).val = 0 then (1 : ℝ) else 0) - δ else 0) := by
      rw [← Equiv.sum_comp (finToZMod P).toEquiv]
      apply Finset.sum_congr rfl; intro x _
      let eH : (Fin s → Fin (P + 1)) ≃ (Fin s → ZMod (P + 1)) :=
        Equiv.piCongrRight (fun _ => (finToZMod P).toEquiv)
      rw [← Equiv.sum_comp eH]
      apply Finset.sum_congr rfl; intro h _
      apply Finset.prod_congr rfl; intro J _
      have harg : (finToZMod P).toEquiv x + ∑ j ∈ J, eH h j = finToZMod P (x + ∑ j ∈ J, h j) := by
        change finToZMod P x + ∑ j ∈ J, finToZMod P (h j) = _
        rw [map_add, map_sum]
      rw [harg]
      rfl
    rw [heq_cube]
    exact hcube_lt
  by_contra hnoAP
  let f0 : ZMod (P + 1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) else 0
  let f1 : ZMod (P + 1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 0 else 1) else 0
  let indI : ZMod (P + 1) → ℝ := fun x => if 1 ≤ x.val ∧ x.val ≤ M then 1 else 0
  have hf0_eq : ∀ x, f0 x = δ * indI x + F x := by
    intro x; dsimp only [f0, indI, F]; split_ifs <;> ring
  have hf1_eq : ∀ x, f1 x = (1 - δ) * indI x - F x := by
    intro x; dsimp only [f1, indI, F]; split_ifs <;> ring
  have hf0_abs : ∀ x, |f0 x| ≤ 1 := by
    intro x; dsimp only [f0]; split_ifs <;> norm_num
  have hf1_abs : ∀ x, |f1 x| ≤ 1 := by
    intro x; dsimp only [f1]; split_ifs <;> norm_num
  have hF_abs : ∀ x, |F x| ≤ 1 := by
    intro x; dsimp only [F]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hindI_abs : ∀ x, |indI x| ≤ 1 := by
    intro x; dsimp only [indI]; split_ifs <;> norm_num
  have hno_nontriv : ∀ x d : ZMod (P + 1), d ≠ 0 →
      (∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) = 0 ∧
      (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)) = 0 := by
    intro x d hd0
    constructor
    · by_contra hne
      have hall : ∀ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d) ≠ 0 :=
        fun i hi => hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hmem : ∀ i : Fin k,
          (1 ≤ (x + (i.val : ZMod (P + 1)) * d).val ∧
            (x + (i.val : ZMod (P + 1)) * d).val ≤ M) ∧
          χ (x + (i.val : ZMod (P + 1)) * d).val = 0 := by
        intro i
        have hi := hall i
        dsimp only [f0] at hi
        split_ifs at hi with h1 h2
        · exact ⟨h1, h2⟩
        · exact (hi rfl).elim
        · exact (hi rfl).elim
      exact hnoAP (monoAP_of_zmod_ap (by omega) h2M χ 0 hd0 hmem)
    · by_contra hne
      have hall : ∀ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d) ≠ 0 :=
        fun i hi => hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hmem : ∀ i : Fin k,
          (1 ≤ (x + (i.val : ZMod (P + 1)) * d).val ∧
            (x + (i.val : ZMod (P + 1)) * d).val ≤ M) ∧
          χ (x + (i.val : ZMod (P + 1)) * d).val = 1 := by
        intro i
        have hi := hall i
        dsimp only [f1] at hi
        split_ifs at hi with h1 h2
        · exact (hi rfl).elim
        · refine ⟨h1, ?_⟩
          have hfin := χ (x + (i.val : ZMod (P + 1)) * d).val
          have h01 : χ (x + (i.val : ZMod (P + 1)) * d).val = 0 ∨
              χ (x + (i.val : ZMod (P + 1)) * d).val = 1 := by
            generalize χ (x + (i.val : ZMod (P + 1)) * d).val = c
            fin_cases c <;> simp
          exact h01.resolve_left h2
        · exact (hi rfl).elim
      exact hnoAP (monoAP_of_zmod_ap (by omega) h2M χ 1 hd0 hmem)
  -- Common main-term vs error arithmetic once we have main_ge and total_le:
  have hmain_num :
      ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) ≤
      (δ ^ k + (1 - δ) ^ k) * (((M / 4) * ((M / 4) / (k - 1)) : ℕ) : ℝ) := by
    have hL_ge : ((P + 1 : ℕ) : ℝ) / 20 ≤ ((M / 4 : ℕ) : ℝ) := by
      have h1 : M ≤ 5 * (M / 4) := by omega
      have h2 : P + 1 ≤ 20 * (M / 4) := by omega
      have h2R : ((P + 1 : ℕ) : ℝ) ≤ 20 * ((M / 4 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hR_ge : ((P + 1 : ℕ) : ℝ) / (40 * (k : ℝ)) ≤ (((M / 4) / (k - 1) : ℕ) : ℝ) := by
      have hMk : 256 * k * 8 ≤ M := by
        have : 1024 * k * 8 ≤ 4 * M := by
          have h1 := Nat.mul_le_mul_left (1024 * k) h2k_ge
          omega
        omega
      have hdiv : M / 4 ≤ 2 * (k - 1) * ((M / 4) / (k - 1)) := by
        have hrem := Nat.lt_mul_div_succ (M / 4) (show 0 < k - 1 by omega)
        have hge1 : 1 ≤ (M / 4) / (k - 1) := by
          apply Nat.div_pos _ (by omega)
          omega
        have hstep : (k - 1) * ((M / 4) / (k - 1) + 1) ≤ 2 * (k - 1) * ((M / 4) / (k - 1)) := by
          have : (M / 4) / (k - 1) + 1 ≤ 2 * ((M / 4) / (k - 1)) := by omega
          have hm := Nat.mul_le_mul_left (k - 1) this
          have hrew : (k - 1) * (2 * ((M / 4) / (k - 1))) = 2 * (k - 1) * ((M / 4) / (k - 1)) := by ring
          omega
        omega
      have h20 : P + 1 ≤ 40 * k * ((M / 4) / (k - 1)) := by
        have h1 : P + 1 ≤ 20 * (M / 4) := by omega
        have h2 : 20 * (M / 4) ≤ 20 * (2 * (k - 1) * ((M / 4) / (k - 1))) :=
          Nat.mul_le_mul_left 20 hdiv
        have h3 : 20 * (2 * (k - 1) * ((M / 4) / (k - 1))) ≤ 40 * k * ((M / 4) / (k - 1)) := by
          have hk1 : k - 1 ≤ k := by omega
          have hm := Nat.mul_le_mul_right ((M / 4) / (k - 1)) (Nat.mul_le_mul_left 40 hk1)
          have hrew : 20 * (2 * (k - 1) * ((M / 4) / (k - 1))) = 40 * (k - 1) * ((M / 4) / (k - 1)) := by ring
          omega
        omega
      have h20R : ((P + 1 : ℕ) : ℝ) ≤ 40 * (k : ℝ) * (((M / 4) / (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast h20
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 40 * (k : ℝ))]
      simpa [mul_comm] using h20R
    have hcnt : ((P + 1 : ℕ) : ℝ) ^ 2 / (800 * (k : ℝ)) ≤
        (((M / 4) * ((M / 4) / (k - 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hL_ge hR_ge (by positivity) (by positivity)
      have hrew : ((P + 1 : ℕ) : ℝ) / 20 * (((P + 1 : ℕ) : ℝ) / (40 * (k : ℝ))) =
          ((P + 1 : ℕ) : ℝ) ^ 2 / (800 * (k : ℝ)) := by ring
      rw [hrew] at hm
      exact hm
    have hδ := pow_add_one_sub_pow_ge δ k
    have hm := mul_le_mul hδ hcnt (by positivity) (by positivity)
    have hrew : (2 : ℝ) / (2 : ℝ) ^ k * (((P + 1 : ℕ) : ℝ) ^ 2 / (800 * (k : ℝ))) =
        ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) := by ring
    rw [hrew] at hm
    exact hm
  have htriv_plus_err :
      (M : ℝ) + 16 * (k : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 * ε <
      ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) := by
    have hq_pos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := by positivity
    have hbigR : 1024 * (k : ℝ) * (2 : ℝ) ^ k ≤ ((P + 1 : ℕ) : ℝ) := by exact_mod_cast hbig
    have hM_le : (M : ℝ) ≤ ((P + 1 : ℕ) : ℝ) ^ 2 / (2048 * (k : ℝ) * (2 : ℝ) ^ k) := by
      have h1 : 2 * (M : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by exact_mod_cast h2M.le
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2048 * (k : ℝ) * (2 : ℝ) ^ k)]
      have hmul := mul_le_mul h1 hbigR (by positivity) (by positivity)
      have hL : (M : ℝ) * (2048 * (k : ℝ) * (2 : ℝ) ^ k) =
          (2 * (M : ℝ)) * (1024 * (k : ℝ) * (2 : ℝ) ^ k) := by ring
      have hR : ((P + 1 : ℕ) : ℝ) * ((P + 1 : ℕ) : ℝ) = ((P + 1 : ℕ) : ℝ) ^ 2 := by ring
      linarith
    have herr_le : 16 * (k : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 * ε ≤
        ((P + 1 : ℕ) : ℝ) ^ 2 / (1280 * (k : ℝ) * (2 : ℝ) ^ k) := by
      dsimp only [ε]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden : 16 * (k : ℝ) * (1280 * (k : ℝ) * (2 : ℝ) ^ k) ≤
          4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k := by
        have hk_poly : 5 * (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
          have hcub : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) - 2) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        have hmul := mul_le_mul_of_nonneg_right hk_poly (by positivity : (0 : ℝ) ≤ 4096 * (2 : ℝ) ^ k)
        linarith
      have h1 : 16 * (k : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 *
          (1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)) =
          ((P + 1 : ℕ) : ℝ) ^ 2 * (16 * (k : ℝ) / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)) := by
        ring
      rw [h1, div_eq_mul_inv (((P + 1 : ℕ) : ℝ) ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)]
      have hinv : (1280 * (k : ℝ) * (2 : ℝ) ^ k)⁻¹ * (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k) =
          (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k) / (1280 * (k : ℝ) * (2 : ℝ) ^ k) := by
        ring
      rw [hinv, le_div_iff₀ (by positivity : (0 : ℝ) < 1280 * (k : ℝ) * (2 : ℝ) ^ k)]
      exact hden
    have hcoeff :
        ((P + 1 : ℕ) : ℝ) ^ 2 / (2048 * (k : ℝ) * (2 : ℝ) ^ k) +
        ((P + 1 : ℕ) : ℝ) ^ 2 / (1280 * (k : ℝ) * (2 : ℝ) ^ k) <
        ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) := by
      have hpos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ k) := by positivity
      have h1 : ((P + 1 : ℕ) : ℝ) ^ 2 / (2048 * (k : ℝ) * (2 : ℝ) ^ k) =
          (1 / 2048) * (((P + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ k)) := by ring
      have h2 : ((P + 1 : ℕ) : ℝ) ^ 2 / (1280 * (k : ℝ) * (2 : ℝ) ^ k) =
          (1 / 1280) * (((P + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ k)) := by ring
      have h3 : ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) =
          (1 / 400) * (((P + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ k)) := by ring
      rw [h1, h2, h3]
      linarith
    linarith
  -- Split into Odd k vs Even k!
  by_cases hodd : Odd k
  · have hs_eq : s = max 2 (k - 2) := by simp [s, hodd]
    rw [hs_eq] at hcube_zmod
    let φ : ZMod (P + 1) → ℝ := smoothWeight M
    let g0 : ZMod (P + 1) → ℝ := fun x => φ x * f0 x
    let g1 : ZMod (P + 1) → ℝ := fun x => φ x * f1 x
    let u : ZMod (P + 1) → ℝ := fun x => δ * φ x
    let v : ZMod (P + 1) → ℝ := fun x => (1 - δ) * φ x
    let F' : ZMod (P + 1) → ℝ := fun x => φ x * F x
    have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x =>
      abs_le.mpr ⟨by linarith [smoothWeight_nonneg M x], smoothWeight_le_one (by omega) (by omega) x⟩
    have hg0_eq : ∀ x, g0 x = u x + F' x := by
      intro x
      dsimp only [g0, u, F']
      by_cases hx : 1 ≤ x.val ∧ x.val ≤ M
      · rw [hf0_eq x]; dsimp only [indI]; rw [if_pos hx]; ring
      · have h0 : φ x = 0 := smoothWeight_eq_zero_of_not_mem (by omega) (by omega) hx
        simp [h0]
    have hg1_eq : ∀ x, g1 x = v x - F' x := by
      intro x
      dsimp only [g1, v, F']
      by_cases hx : 1 ≤ x.val ∧ x.val ≤ M
      · rw [hf1_eq x]; dsimp only [indI]; rw [if_pos hx]; ring
      · have h0 : φ x = 0 := smoothWeight_eq_zero_of_not_mem (by omega) (by omega) hx
        simp [h0]
    have hg0_abs : ∀ x, |g0 x| ≤ 1 := fun x => by
      dsimp only [g0]; rw [abs_mul]
      exact (mul_le_mul (hφ_abs x) (hf0_abs x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hg1_abs : ∀ x, |g1 x| ≤ 1 := fun x => by
      dsimp only [g1]; rw [abs_mul]
      exact (mul_le_mul (hφ_abs x) (hf1_abs x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hu_abs : ∀ x, |u x| ≤ 1 := fun x => by
      dsimp only [u]; rw [abs_mul, abs_of_nonneg hδ0]
      exact (mul_le_mul (by linarith : δ ≤ 1) (hφ_abs x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hv_abs : ∀ x, |v x| ≤ 1 := fun x => by
      dsimp only [v]; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
      exact (mul_le_mul (by linarith : 1 - δ ≤ 1) (hφ_abs x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hF'_abs : ∀ x, |F' x| ≤ 1 := fun x => by
      dsimp only [F']; rw [abs_mul]
      exact (mul_le_mul (hφ_abs x) (hF_abs x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    -- Upper bound on total S_φ = T(g0) + T(g1) <= M (only d = 0 survives!)
    have hS_upper :
        (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin k, g0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin k, g1 (x + (i.val : ZMod (P + 1)) * d)))) ≤ (M : ℝ) := by
      have hper : ∀ x : ZMod (P + 1),
          (∑ d : ZMod (P + 1),
            ((∏ i : Fin k, g0 (x + (i.val : ZMod (P + 1)) * d)) +
             (∏ i : Fin k, g1 (x + (i.val : ZMod (P + 1)) * d)))) ≤
          if 1 ≤ x.val ∧ x.val ≤ M then (1 : ℝ) else 0 := by
        intro x
        have hzero : ∀ d : ZMod (P + 1), d ≠ 0 →
            (∏ i : Fin k, g0 (x + (i.val : ZMod (P + 1)) * d)) +
            (∏ i : Fin k, g1 (x + (i.val : ZMod (P + 1)) * d)) = 0 := by
          intro d hd0
          have h01 := hno_nontriv x d hd0
          dsimp only [g0, g1]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h01.1, h01.2]
          ring
        rw [Finset.sum_eq_single (0 : ZMod (P + 1)) (fun d _ hd => hzero d hd)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        by_cases hx : 1 ≤ x.val ∧ x.val ≤ M
        · rw [if_pos hx]
          have hφ0 : 0 ≤ φ x := smoothWeight_nonneg M x
          have hφ1 : φ x ≤ 1 := smoothWeight_le_one (by omega) (by omega) x
          dsimp only [g0, g1, f0, f1]
          rw [if_pos hx, if_pos hx]
          split_ifs
          · have h1 : (φ x * 1) ^ k ≤ 1 := by
              rw [mul_one]; exact pow_le_one₀ hφ0 hφ1
            have h0 : (φ x * 0) ^ k = 0 := by rw [mul_zero, zero_pow (by omega)]
            linarith
          · have h1 : (φ x * 1) ^ k ≤ 1 := by
              rw [mul_one]; exact pow_le_one₀ hφ0 hφ1
            have h0 : (φ x * 0) ^ k = 0 := by rw [mul_zero, zero_pow (by omega)]
            linarith
        · rw [if_neg hx]
          have hφ0 : φ x = 0 := smoothWeight_eq_zero_of_not_mem (by omega) (by omega) hx
          dsimp only [g0, g1]
          simp [hφ0, zero_pow (by omega : k ≠ 0)]
      calc
        _ ≤ ∑ x : ZMod (P + 1), if 1 ≤ x.val ∧ x.val ≤ M then (1 : ℝ) else 0 :=
              Finset.sum_le_sum (fun x _ => hper x)
        _ ≤ (M : ℝ) := by
              rw [Finset.sum_boole]
              have hcard : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M)).card ≤ M := by
                have hinj : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M)).card ≤
                    (Finset.Icc 1 M).card := by
                  apply Finset.card_le_card_of_injOn (fun x : ZMod (P + 1) => x.val)
                  · intro x hx
                    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
                  · intro x₁ _ x₂ _ heq; exact Fin.ext heq
                rw [Nat.card_Icc] at hinj; omega
              exact_mod_cast hcard
    -- Pointwise 4*(k-1)-term telescoping for odd k!
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hodd_neg : ∀ x d : ZMod (P + 1),
        (∏ i : Fin (k' + 1), F' (x + (i.val : ZMod (P + 1)) * d)) +
        (∏ i : Fin (k' + 1), (-F' (x + (i.val : ZMod (P + 1)) * d))) = 0 := by
      intro x d
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [hodd.neg_one_pow]
      ring
    have hdiff_id :
        (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin (k' + 1), g0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin (k' + 1), g1 (x + (i.val : ZMod (P + 1)) * d)))) -
        (δ ^ (k' + 1) + (1 - δ) ^ (k' + 1)) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d)) =
        (∑ r : Fin k',
          δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i < r.succ then F' else if i = r.succ then φ else g0)
                (x + (i.val : ZMod (P + 1)) * d)) +
        (∑ r : Fin k',
          (1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i < r.succ then (fun y => -F' y) else if i = r.succ then φ else g1)
                (x + (i.val : ZMod (P + 1)) * d)) +
        (∑ m : Fin k',
          δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i = (0 : Fin (k' + 1)) then φ
               else if i < m.succ then u
               else if i = m.succ then F' else g0)
                (x + (i.val : ZMod (P + 1)) * d)) +
        (∑ m : Fin k',
          (1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i = (0 : Fin (k' + 1)) then φ
               else if i < m.succ then v
               else if i = m.succ then (fun y => -F' y) else g1)
                (x + (i.val : ZMod (P + 1)) * d)) := by
      have hpull : ∀ (f : Fin k' → ZMod (P + 1) → ZMod (P + 1) → ℝ) (c : ℝ),
          (∑ r : Fin k', c * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), f r x d) =
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∑ r : Fin k', c * f r x d := by
        intro f c
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
      rw [hpull, hpull, hpull, hpull]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro d _
      let a0 : Fin (k' + 1) → ℝ := fun i => g0 (x + (i.val : ZMod (P + 1)) * d)
      let a1 : Fin (k' + 1) → ℝ := fun i => g1 (x + (i.val : ZMod (P + 1)) * d)
      let b0 : Fin (k' + 1) → ℝ := fun i => u (x + (i.val : ZMod (P + 1)) * d)
      let b1 : Fin (k' + 1) → ℝ := fun i => v (x + (i.val : ZMod (P + 1)) * d)
      let e0 : Fin (k' + 1) → ℝ := fun i => F' (x + (i.val : ZMod (P + 1)) * d)
      let e1 : Fin (k' + 1) → ℝ := fun i => -F' (x + (i.val : ZMod (P + 1)) * d)
      have ha0_sub : ∀ i, a0 i - e0 i = b0 i := fun i => by
        dsimp only [a0, e0, b0]; rw [hg0_eq]; ring
      have ha1_sub : ∀ i, a1 i - e1 i = b1 i := fun i => by
        dsimp only [a1, e1, b1]; rw [hg1_eq]; ring
      have ht0 := prod_sub_prod_eq_sum (k' + 1) a0 e0
      have ht1 := prod_sub_prod_eq_sum (k' + 1) a1 e1
      have hcan : (∏ i : Fin (k' + 1), e0 i) + (∏ i : Fin (k' + 1), e1 i) = 0 := hodd_neg x d
      have hu_prod : (∏ i : Fin (k' + 1), b0 i) =
          δ ^ (k' + 1) * ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d) := by
        dsimp only [b0, u]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hv_prod : (∏ i : Fin (k' + 1), b1 i) =
          (1 - δ) ^ (k' + 1) * ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d) := by
        dsimp only [b1, v]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Fin.sum_univ_succ] at ht0 ht1
      have hr0_0 : (∏ i : Fin (k' + 1), if i < 0 then e0 i else if i = 0 then a0 i - e0 i else a0 i) =
          b0 0 * ∏ i : Fin k', a0 i.succ := by
        rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, ha0_sub]
        congr 1
      have hr0_1 : (∏ i : Fin (k' + 1), if i < 0 then e1 i else if i = 0 then a1 i - e1 i else a1 i) =
          b1 0 * ∏ i : Fin k', a1 i.succ := by
        rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, ha1_sub]
        congr 1
      have htail0 := prod_sub_prod_eq_sum k' (fun i => a0 i.succ) (fun i => b0 i.succ)
      have htail1 := prod_sub_prod_eq_sum k' (fun i => a1 i.succ) (fun i => b1 i.succ)
      have hS1 : ∀ r : Fin k',
          (∏ i : Fin (k' + 1), if i < r.succ then e0 i else if i = r.succ then a0 i - e0 i else a0 i) =
          δ * ∏ i : Fin (k' + 1),
            (if i < r.succ then F' else if i = r.succ then φ else g0)
              (x + (i.val : ZMod (P + 1)) * d) := by
        intro r
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r.succ)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r.succ), ← mul_assoc]
        have hself :
            (if r.succ < r.succ then e0 r.succ else if r.succ = r.succ then a0 r.succ - e0 r.succ else a0 r.succ) =
            δ * (if r.succ < r.succ then F' else if r.succ = r.succ then φ else g0)
              (x + (r.succ.val : ZMod (P + 1)) * d) := by
          simp [ha0_sub, b0, u]
        rw [hself]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ r.succ := (Finset.mem_erase.mp hi).1
        split_ifs <;> simp [e0, a0, hne]
      have hS2 : ∀ r : Fin k',
          (∏ i : Fin (k' + 1), if i < r.succ then e1 i else if i = r.succ then a1 i - e1 i else a1 i) =
          (1 - δ) * ∏ i : Fin (k' + 1),
            (if i < r.succ then (fun y => -F' y) else if i = r.succ then φ else g1)
              (x + (i.val : ZMod (P + 1)) * d) := by
        intro r
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r.succ)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r.succ), ← mul_assoc]
        have hself :
            (if r.succ < r.succ then e1 r.succ else if r.succ = r.succ then a1 r.succ - e1 r.succ else a1 r.succ) =
            (1 - δ) * (if r.succ < r.succ then (fun y => -F' y) else if r.succ = r.succ then φ else g1)
              (x + (r.succ.val : ZMod (P + 1)) * d) := by
          simp [ha1_sub, b1, v]
        rw [hself]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        have hne : i ≠ r.succ := (Finset.mem_erase.mp hi).1
        split_ifs <;> simp [e1, a1, hne]
      have hS3 : ∀ m : Fin k',
          b0 0 * (∏ i : Fin k', if i < m then b0 i.succ else if i = m then a0 i.succ - b0 i.succ else a0 i.succ) =
          δ * ∏ i : Fin (k' + 1),
            (if i = (0 : Fin (k' + 1)) then φ
             else if i < m.succ then u
             else if i = m.succ then F' else g0)
              (x + (i.val : ZMod (P + 1)) * d) := by
        intro m
        rw [Fin.prod_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero, Fin.succ_lt_succ_iff, Fin.succ_inj]
        have hb0_0 : b0 0 = δ * φ (x + ((0 : Fin (k' + 1)).val : ZMod (P + 1)) * d) := rfl
        rw [hb0_0, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl; intro i _
        have hdiff_i : a0 i.succ - b0 i.succ = F' (x + (i.succ.val : ZMod (P + 1)) * d) := by
          dsimp only [a0, b0, u]; rw [hg0_eq]; dsimp only [u]; ring
        split_ifs
        · rfl
        · exact hdiff_i
        · rfl
      have hS4 : ∀ m : Fin k',
          b1 0 * (∏ i : Fin k', if i < m then b1 i.succ else if i = m then a1 i.succ - b1 i.succ else a1 i.succ) =
          (1 - δ) * ∏ i : Fin (k' + 1),
            (if i = (0 : Fin (k' + 1)) then φ
             else if i < m.succ then v
             else if i = m.succ then (fun y => -F' y) else g1)
              (x + (i.val : ZMod (P + 1)) * d) := by
        intro m
        rw [Fin.prod_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero, Fin.succ_lt_succ_iff, Fin.succ_inj]
        have hb1_0 : b1 0 = (1 - δ) * φ (x + ((0 : Fin (k' + 1)).val : ZMod (P + 1)) * d) := rfl
        rw [hb1_0, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl; intro i _
        have hdiff_i : a1 i.succ - b1 i.succ = -F' (x + (i.succ.val : ZMod (P + 1)) * d) := by
          dsimp only [a1, b1, v]; rw [hg1_eq]; dsimp only [v]; ring
        split_ifs
        · rfl
        · exact hdiff_i
        · rfl
      have hb0_split : (∏ i : Fin (k' + 1), b0 i) = b0 0 * ∏ i : Fin k', b0 i.succ := Fin.prod_univ_succ _
      have hb1_split : (∏ i : Fin (k' + 1), b1 i) = b1 0 * ∏ i : Fin k', b1 i.succ := Fin.prod_univ_succ _
      rw [hr0_0] at ht0
      rw [hr0_1] at ht1
      simp_rw [hS1] at ht0
      simp_rw [hS2] at ht1
      have hmul0 := congrArg (b0 0 * ·) htail0
      have hmul1 := congrArg (b1 0 * ·) htail1
      rw [Finset.mul_sum] at hmul0 hmul1
      simp_rw [hS3] at hmul0
      simp_rw [hS4] at hmul1
      change (∏ i : Fin (k' + 1), a0 i) + (∏ i : Fin (k' + 1), a1 i) -
          (δ ^ (k' + 1) + (1 - δ) ^ (k' + 1)) * ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d) = _
      simp only [Finset.sum_add_distrib]
      linear_combination ht0 + ht1 + hcan + hmul0 + hmul1 + hu_prod + hv_prod - hb0_split - hb1_split
    -- Helper: flipping sign at a single index jF preserves the absolute AP sum!
    have habs_neg_at : ∀ (g : Fin (k' + 1) → ZMod (P + 1) → ℝ) (jF : Fin (k' + 1)),
        |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1), g i (x + (i.val : ZMod (P + 1)) * d)| =
        |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1),
            (if i = jF then fun y => -g jF y else g i) (x + (i.val : ZMod (P + 1)) * d)| := by
      intro g jF
      have hpt : ∀ x d : ZMod (P + 1),
          (∏ i : Fin (k' + 1),
            (if i = jF then fun y => -g jF y else g i) (x + (i.val : ZMod (P + 1)) * d)) =
          -(∏ i : Fin (k' + 1), g i (x + (i.val : ZMod (P + 1)) * d)) := by
        intro x d
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jF)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jF), ← neg_mul]
        rw [if_pos rfl]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        rw [if_neg (Finset.mem_erase.mp hi).1]
      simp_rw [hpt, Finset.sum_neg_distrib, abs_neg]
    -- Bound each of the 4 sums using bound_k_ap_odd_smooth!
    have hB1 : |∑ r : Fin k',
        δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1),
            (if i < r.succ then F' else if i = r.succ then φ else g0)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ r : Fin k',
          |δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i < r.succ then F' else if i = r.succ then φ else g0)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro r
        rw [abs_mul, abs_of_nonneg hδ0]
        have hterm := bound_k_ap_odd_smooth (M := M) hk hk_lt_q (by omega) (by omega) F
          (fun i => if i < r.succ then F' else if i = r.succ then φ else g0)
          r.succ 0 (Fin.succ_ne_zero r)
          (by ext y; simp [φ])
          (by ext y; simp [Fin.succ_pos r, F', φ])
          (by intro j hjr _ y
              by_cases hjlt : j < r.succ
              · rw [if_pos hjlt]; exact hF'_abs y
              · rw [if_neg hjlt, if_neg hjr]; exact hg0_abs y)
          hε_pos.le hcube_zmod.le
        calc
          δ * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin (k' + 1), (if i < r.succ then F' else if i = r.succ then φ else g0)
                (x + (i.val : ZMod (P + 1)) * d)|
              ≤ 1 * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) :=
                mul_le_mul hδ1 hterm (abs_nonneg _) (by norm_num)
          _ = 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := one_mul _
      exact (Finset.sum_le_sum (fun r _ => hle r)).trans (by simp)
    have hB2 : |∑ r : Fin k',
        (1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1),
            (if i < r.succ then (fun y => -F' y) else if i = r.succ then φ else g1)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ r : Fin k',
          |(1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i < r.succ then (fun y => -F' y) else if i = r.succ then φ else g1)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro r
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
        let gr : Fin (k' + 1) → ZMod (P + 1) → ℝ :=
          fun i => if i < r.succ then (fun y => -F' y) else if i = r.succ then φ else g1
        change (1 - δ) * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1), gr i (x + (i.val : ZMod (P + 1)) * d)| ≤ _
        rw [habs_neg_at gr 0]
        have hterm := bound_k_ap_odd_smooth (M := M) hk hk_lt_q (by omega) (by omega) F
          (fun i => if i = 0 then fun y => -gr 0 y else gr i)
          r.succ 0 (Fin.succ_ne_zero r)
          (by ext y; simp [gr, Fin.succ_ne_zero r, φ])
          (by ext y; simp [gr, Fin.succ_pos r, F', φ])
          (by intro j hjr hj0 y
              rw [if_neg hj0]; dsimp only [gr]
              by_cases hjlt : j < r.succ
              · rw [if_pos hjlt]; rw [abs_neg]; exact hF'_abs y
              · rw [if_neg hjlt, if_neg hjr]; exact hg1_abs y)
          hε_pos.le hcube_zmod.le
        calc
          (1 - δ) * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin (k' + 1), (if i = 0 then fun y => -gr 0 y else gr i)
                (x + (i.val : ZMod (P + 1)) * d)|
              ≤ 1 * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) :=
                mul_le_mul (by linarith) hterm (abs_nonneg _) (by norm_num)
          _ = 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := one_mul _
      exact (Finset.sum_le_sum (fun r _ => hle r)).trans (by simp)
    have hB3 : |∑ m : Fin k',
        δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1),
            (if i = (0 : Fin (k' + 1)) then φ
             else if i < m.succ then u
             else if i = m.succ then F' else g0)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ m : Fin k',
          |δ * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i = (0 : Fin (k' + 1)) then φ
               else if i < m.succ then u
               else if i = m.succ then F' else g0)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro m
        rw [abs_mul, abs_of_nonneg hδ0]
        have hterm := bound_k_ap_odd_smooth (M := M) hk hk_lt_q (by omega) (by omega) F
          (fun i => if i = 0 then φ else if i < m.succ then u else if i = m.succ then F' else g0)
          0 m.succ (Fin.succ_ne_zero m).symm
          (by ext y; simp [φ])
          (by ext y; simp [Fin.succ_ne_zero m, F', φ])
          (by intro j hj0 hjm y
              rw [if_neg hj0]
              by_cases hjlt : j < m.succ
              · rw [if_pos hjlt]; exact hu_abs y
              · rw [if_neg hjlt, if_neg hjm]; exact hg0_abs y)
          hε_pos.le hcube_zmod.le
        calc
          δ * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin (k' + 1),
                (if i = (0 : Fin (k' + 1)) then φ
                 else if i < m.succ then u
                 else if i = m.succ then F' else g0)
                  (x + (i.val : ZMod (P + 1)) * d)|
              ≤ 1 * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) :=
                mul_le_mul hδ1 hterm (abs_nonneg _) (by norm_num)
          _ = 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := one_mul _
      exact (Finset.sum_le_sum (fun m _ => hle m)).trans (by simp)
    have hB4 : |∑ m : Fin k',
        (1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1),
            (if i = (0 : Fin (k' + 1)) then φ
             else if i < m.succ then v
             else if i = m.succ then (fun y => -F' y) else g1)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ m : Fin k',
          |(1 - δ) * ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1),
              (if i = (0 : Fin (k' + 1)) then φ
               else if i < m.succ then v
               else if i = m.succ then (fun y => -F' y) else g1)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro m
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
        let gm : Fin (k' + 1) → ZMod (P + 1) → ℝ :=
          fun i => if i = (0 : Fin (k' + 1)) then φ
            else if i < m.succ then v
            else if i = m.succ then (fun y => -F' y) else g1
        change (1 - δ) * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin (k' + 1), gm i (x + (i.val : ZMod (P + 1)) * d)| ≤ _
        rw [habs_neg_at gm m.succ]
        have hterm := bound_k_ap_odd_smooth (M := M) hk hk_lt_q (by omega) (by omega) F
          (fun i => if i = m.succ then fun y => -gm m.succ y else gm i)
          0 m.succ (Fin.succ_ne_zero m).symm
          (by ext y; simp [gm, (Fin.succ_ne_zero m).symm, φ])
          (by ext y; simp [gm, Fin.succ_ne_zero m, F', φ])
          (by intro j _ hjm y
              rw [if_neg hjm]
              dsimp only [gm]
              rw [if_neg hjm]
              by_cases hj0 : j = 0
              · rw [if_pos hj0]; exact hφ_abs y
              · rw [if_neg hj0]
                by_cases hjlt : j < m.succ
                · rw [if_pos hjlt]; exact hv_abs y
                · rw [if_neg hjlt]; exact hg1_abs y)
          hε_pos.le hcube_zmod.le
        calc
          (1 - δ) * |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin (k' + 1), (if i = m.succ then fun y => -gm m.succ y else gm i)
                (x + (i.val : ZMod (P + 1)) * d)|
              ≤ 1 * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) :=
                mul_le_mul (by linarith) hterm (abs_nonneg _) (by norm_num)
          _ = 4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := one_mul _
      exact (Finset.sum_le_sum (fun m _ => hle m)).trans (by simp)
    have herr_total :
        |(∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin (k' + 1), g0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin (k' + 1), g1 (x + (i.val : ZMod (P + 1)) * d)))) -
        (δ ^ (k' + 1) + (1 - δ) ^ (k' + 1)) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d))| ≤
        16 * ((k' + 1 : ℕ) : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
      rw [hdiff_id]
      have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
        (abs_add_le (a + b + c) d).trans
          (add_le_add ((abs_add_le (a + b) c).trans
            (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
      refine (htri _ _ _ _).trans ?_
      have hk_le : (k' : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k'
      have hnn : 0 ≤ 16 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by positivity
      have hcomb :
          (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) +
          (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) +
          (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) +
          (k' : ℝ) * (4 * ((P + 1 : ℕ) : ℝ) ^ 2 * ε) ≤
          16 * ((k' + 1 : ℕ) : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        have hm := mul_le_mul_of_nonneg_right hk_le hnn
        linarith
      linarith
    have hmain_ge :
        ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * ((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k' + 1)) ≤
        (δ ^ (k' + 1) + (1 - δ) ^ (k' + 1)) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin (k' + 1), φ (x + (i.val : ZMod (P + 1)) * d)) := by
      have hge := main_term_smooth_ge (P := P) (M := M) (k := k' + 1) hk (by omega) h2M
      have hδnn : 0 ≤ δ ^ (k' + 1) + (1 - δ) ^ (k' + 1) := by
        have : 0 ≤ 1 - δ := by linarith
        positivity
      exact hmain_num.trans (mul_le_mul_of_nonneg_left hge hδnn)
    have hneg_err := (abs_le.mp herr_total).1
    linarith
  · -- Even k: direct 2k-term telescoping on f0, f1 without needing φ!
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hk3 : k = 3 := by omega
      exact hodd (hk3 ▸ ⟨1, by decide⟩)
    have hs_eq : s = k - 1 := by
      dsimp only [s]
      rw [if_neg hodd]
      omega
    rw [hs_eq] at hcube_zmod
    let u0 : ZMod (P + 1) → ℝ := fun x => δ * indI x
    let u1 : ZMod (P + 1) → ℝ := fun x => (1 - δ) * indI x
    have hu0_abs : ∀ x, |u0 x| ≤ 1 := fun x => by
      dsimp only [u0]; rw [abs_mul, abs_of_nonneg hδ0]
      calc
        δ * |indI x| ≤ 1 * 1 := mul_le_mul hδ1 (hindI_abs x) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hu1_abs : ∀ x, |u1 x| ≤ 1 := fun x => by
      dsimp only [u1]; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
      calc
        (1 - δ) * |indI x| ≤ 1 * 1 := mul_le_mul (by linarith) (hindI_abs x) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hS_upper :
        (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)))) ≤ (M : ℝ) := by
      have hper : ∀ x : ZMod (P + 1),
          (∑ d : ZMod (P + 1),
            ((∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) +
             (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)))) ≤
          if 1 ≤ x.val ∧ x.val ≤ M then (1 : ℝ) else 0 := by
        intro x
        have hzero : ∀ d : ZMod (P + 1), d ≠ 0 →
            (∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) +
            (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)) = 0 := by
          intro d hd0
          have h01 := hno_nontriv x d hd0
          rw [h01.1, h01.2, add_zero]
        rw [Finset.sum_eq_single (0 : ZMod (P + 1)) (fun d _ hd => hzero d hd)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [f0, f1]
        by_cases hx : 1 ≤ x.val ∧ x.val ≤ M
        · rw [if_pos hx, if_pos hx, if_pos hx]
          split_ifs <;> simp [zero_pow (by omega : k ≠ 0)]
        · rw [if_neg hx, if_neg hx, if_neg hx]
          simp [zero_pow (by omega : k ≠ 0)]
      calc
        _ ≤ ∑ x : ZMod (P + 1), if 1 ≤ x.val ∧ x.val ≤ M then (1 : ℝ) else 0 :=
              Finset.sum_le_sum (fun x _ => hper x)
        _ ≤ (M : ℝ) := by
              rw [Finset.sum_boole]
              have hcard : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M)).card ≤ M := by
                have hinj : (Finset.univ.filter (fun x : ZMod (P + 1) => 1 ≤ x.val ∧ x.val ≤ M)).card ≤
                    (Finset.Icc 1 M).card := by
                  apply Finset.card_le_card_of_injOn (fun x : ZMod (P + 1) => x.val)
                  · intro x hx
                    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
                  · intro x₁ _ x₂ _ heq; exact Fin.ext heq
                rw [Nat.card_Icc] at hinj; omega
              exact_mod_cast hcard
    have hdiff_id :
        (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)))) -
        (δ ^ k + (1 - δ) ^ k) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d)) =
        (∑ r : Fin k,
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k,
              (if i < r then u0 else if i = r then F else f0)
                (x + (i.val : ZMod (P + 1)) * d)) +
        (∑ r : Fin k,
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k,
              (if i < r then u1 else if i = r then (fun y => -F y) else f1)
                (x + (i.val : ZMod (P + 1)) * d)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hpull : ∀ (f : Fin k → ZMod (P + 1) → ZMod (P + 1) → ℝ),
          (∑ r : Fin k, ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), f r x d) =
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1), ∑ r : Fin k, f r x d := by
        intro f
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]
      rw [hpull, hpull]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro d _
      have ht0 := prod_sub_prod_eq_sum k
        (fun i => f0 (x + (i.val : ZMod (P + 1)) * d))
        (fun i => u0 (x + (i.val : ZMod (P + 1)) * d))
      have ht1 := prod_sub_prod_eq_sum k
        (fun i => f1 (x + (i.val : ZMod (P + 1)) * d))
        (fun i => u1 (x + (i.val : ZMod (P + 1)) * d))
      have hu0_prod : (∏ i : Fin k, u0 (x + (i.val : ZMod (P + 1)) * d)) =
          δ ^ k * ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d) := by
        dsimp only [u0]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hu1_prod : (∏ i : Fin k, u1 (x + (i.val : ZMod (P + 1)) * d)) =
          (1 - δ) ^ k * ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d) := by
        dsimp only [u1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have heq0 : ∀ r : Fin k,
          (∏ i : Fin k,
            if i < r then u0 (x + (i.val : ZMod (P + 1)) * d)
            else if i = r then f0 (x + (i.val : ZMod (P + 1)) * d) - u0 (x + (i.val : ZMod (P + 1)) * d)
            else f0 (x + (i.val : ZMod (P + 1)) * d)) =
          ∏ i : Fin k,
            (if i < r then u0 else if i = r then F else f0) (x + (i.val : ZMod (P + 1)) * d) := by
        intro r
        apply Finset.prod_congr rfl; intro i _
        have hsub : f0 (x + (i.val : ZMod (P + 1)) * d) - u0 (x + (i.val : ZMod (P + 1)) * d) =
            F (x + (i.val : ZMod (P + 1)) * d) := by
          rw [hf0_eq]; dsimp only [u0]; ring
        split_ifs <;> simp [hsub]
      have heq1 : ∀ r : Fin k,
          (∏ i : Fin k,
            if i < r then u1 (x + (i.val : ZMod (P + 1)) * d)
            else if i = r then f1 (x + (i.val : ZMod (P + 1)) * d) - u1 (x + (i.val : ZMod (P + 1)) * d)
            else f1 (x + (i.val : ZMod (P + 1)) * d)) =
          ∏ i : Fin k,
            (if i < r then u1 else if i = r then (fun y => -F y) else f1)
              (x + (i.val : ZMod (P + 1)) * d) := by
        intro r
        apply Finset.prod_congr rfl; intro i _
        have hsub : f1 (x + (i.val : ZMod (P + 1)) * d) - u1 (x + (i.val : ZMod (P + 1)) * d) =
            -F (x + (i.val : ZMod (P + 1)) * d) := by
          rw [hf1_eq]; dsimp only [u1]; ring
        split_ifs <;> simp [hsub]
      simp_rw [heq0] at ht0
      simp_rw [heq1] at ht1
      rw [Finset.sum_add_distrib]
      linear_combination ht0 + ht1 + hu0_prod + hu1_prod
    have hE0 : |∑ r : Fin k,
        ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin k,
            (if i < r then u0 else if i = r then F else f0)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k : ℝ) * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ r : Fin k,
          |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k,
              (if i < r then u0 else if i = r then F else f0)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro r
        let gr : Fin k → ZMod (P + 1) → ℂ := fun i y =>
          ((if i < r then u0 else if i = r then F else f0) y : ℂ)
        have hnorm : |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, (if i < r then u0 else if i = r then F else f0)
              (x + (i.val : ZMod (P + 1)) * d)| =
            ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin k, gr i (x + (i.val : ZMod (P + 1)) * d)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast
          rfl
        rw [hnorm]
        have hgr_eq : gr r = fun y => (F y : ℂ) := by
          ext y; simp [gr]
        apply bound_k_ap_even (by omega) hk_lt_q gr r
        · intro i hi y
          dsimp only [gr]
          rw [Complex.norm_real, Real.norm_eq_abs, if_neg hi]
          by_cases hlt : i < r
          · rw [if_pos hlt]; exact hu0_abs y
          · rw [if_neg hlt]; exact hf0_abs y
        · exact hε_pos.le
        · rw [hgr_eq]
          have hsub : k - 1 + 1 = k := by omega
          simpa [hsub] using hcube_zmod.le
      exact (Finset.sum_le_sum (fun r _ => hle r)).trans (by simp)
    have hE1 : |∑ r : Fin k,
        ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ∏ i : Fin k,
            (if i < r then u1 else if i = r then (fun y => -F y) else f1)
              (x + (i.val : ZMod (P + 1)) * d)| ≤
        (k : ℝ) * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ r : Fin k,
          |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k,
              (if i < r then u1 else if i = r then (fun y => -F y) else f1)
                (x + (i.val : ZMod (P + 1)) * d)| ≤ ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
        intro r
        have hflip : ∀ x d : ZMod (P + 1),
            (∏ i : Fin k,
              (if i < r then u1 else if i = r then (fun y => -F y) else f1)
                (x + (i.val : ZMod (P + 1)) * d)) =
            -(∏ i : Fin k,
              (if i < r then u1 else if i = r then F else f1)
                (x + (i.val : ZMod (P + 1)) * d)) := by
          intro x d
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          symm
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ← neg_mul]
          simp only [lt_self_iff_false, ↓reduceIte]
          congr 1
          apply Finset.prod_congr rfl; intro i hi
          have hne : i ≠ r := (Finset.mem_erase.mp hi).1
          by_cases hlt : i < r <;> simp [hlt, hne]
        simp_rw [hflip, Finset.sum_neg_distrib, abs_neg]
        let gr : Fin k → ZMod (P + 1) → ℂ := fun i y =>
          ((if i < r then u1 else if i = r then F else f1) y : ℂ)
        have hnorm : |∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, (if i < r then u1 else if i = r then F else f1)
              (x + (i.val : ZMod (P + 1)) * d)| =
            ‖∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
              ∏ i : Fin k, gr i (x + (i.val : ZMod (P + 1)) * d)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast
          rfl
        rw [hnorm]
        have hgr_eq : gr r = fun y => (F y : ℂ) := by
          ext y; simp [gr]
        apply bound_k_ap_even (by omega) hk_lt_q gr r
        · intro i hi y
          dsimp only [gr]
          rw [Complex.norm_real, Real.norm_eq_abs, if_neg hi]
          by_cases hlt : i < r
          · rw [if_pos hlt]; exact hu1_abs y
          · rw [if_neg hlt]; exact hf1_abs y
        · exact hε_pos.le
        · rw [hgr_eq]
          have hsub : k - 1 + 1 = k := by omega
          simpa [hsub] using hcube_zmod.le
      exact (Finset.sum_le_sum (fun r _ => hle r)).trans (by simp)
    have herr_total :
        |(∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
          ((∏ i : Fin k, f0 (x + (i.val : ZMod (P + 1)) * d)) +
           (∏ i : Fin k, f1 (x + (i.val : ZMod (P + 1)) * d)))) -
        (δ ^ k + (1 - δ) ^ k) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d))| ≤
        16 * (k : ℝ) * ((P + 1 : ℕ) : ℝ) ^ 2 * ε := by
      rw [hdiff_id]
      have htri := (abs_add_le _ _).trans (add_le_add hE0 hE1)
      have hnn : 0 ≤ (k : ℝ) * (((P + 1 : ℕ) : ℝ) ^ 2 * ε) := by positivity
      linarith
    have hphi_le_indI : ∀ y : ZMod (P + 1), smoothWeight M y ≤ indI y := by
      intro y
      dsimp only [indI]
      by_cases hy : 1 ≤ y.val ∧ y.val ≤ M
      · rw [if_pos hy]
        exact smoothWeight_le_one (by omega) (by omega) y
      · rw [if_neg hy]
        rw [smoothWeight_eq_zero_of_not_mem (by omega) (by omega) hy]
    have hmain_ge :
        ((P + 1 : ℕ) : ℝ) ^ 2 / (400 * (k : ℝ) * (2 : ℝ) ^ k) ≤
        (δ ^ k + (1 - δ) ^ k) *
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d)) := by
      have hge1 := main_term_smooth_ge (P := P) (M := M) (k := k) hk (by omega) h2M
      have hge2 :
          (∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, smoothWeight M (x + (i.val : ZMod (P + 1)) * d)) ≤
          ∑ x : ZMod (P + 1), ∑ d : ZMod (P + 1),
            ∏ i : Fin k, indI (x + (i.val : ZMod (P + 1)) * d) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro d _
        apply Finset.prod_le_prod
        · intro i _; exact smoothWeight_nonneg M _
        · intro i _; exact hphi_le_indI _
      have hδnn : 0 ≤ δ ^ k + (1 - δ) ^ k := by
        have : 0 ≤ 1 - δ := by linarith
        positivity
      exact hmain_num.trans (mul_le_mul_of_nonneg_left (hge1.trans hge2) hδnn)
    have hneg_err := (abs_le.mp herr_total).1
    linarith

end OMA.Erdos138R2H1

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2.H1 := OMA.Erdos138R2H1.main_solution

