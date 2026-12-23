import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2`
(Large-frequency prime-cosine sum lower bound, `(log X)^20 < |α| ≤ 2 * X`)

Using the degree-`M` Taylor polynomial `P_M(t) = 1 - ∑_{m=1}^M binC m * t^m` of `√(1 - t)` at
`t = sin^2(θ)` with `M = 50000000`, we prove `0 ≤ P_M(t) - √(1 - t) ≤ bMid M ≤ 10^{-4}` on
`[0, 1]`, expand `sin^{2m}(θ)` into `exp(2 i k θ)` via the binomial theorem, and partition
`[2^{r₀}, 2^{r₁}]` into exact pairwise-disjoint dyadic prime blocks `[2^r, 2^{r+1}]`, reducing to:
1. (`H1`) Dyadic Vinogradov–Korobov prime exponential sum `‖∑_{p ∈ [Z, 2Z]} p^{-(1+it)}‖ ≤ C / (log Z)^2`
   for `log Z ≥ (log |t|)^{6667/10000}`.
2. (`H2`) Mertens' second theorem lower bound `∑_{p ∈ [A, B]} 1/p ≥ log(log B / log A) - C`.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-- Dyadic Vinogradov–Korobov prime exponential sum bound. -/
def H1 : Prop :=
  ∃ C Z₀ : ℝ, 0 < C ∧ ∀ Z t : ℝ, Z₀ ≤ Z → Real.log Z ^ (3 : ℕ) ≤ |t| →
    Real.log |t| ^ (6667 / 10000 : ℝ) ≤ Real.log Z →
    ‖∑ p ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter Nat.Prime,
        (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ C / Real.log Z ^ (2 : ℕ)

/-- Mertens' second theorem lower bound on `[A, B]`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 4 ≤ A → A ≤ B →
    Real.log (Real.log B / Real.log A) - C ≤
      ∑ p ∈ (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

section Helpers

/-! ### Part 1: Elementary Taylor polynomial bound for `√(1 - t)` -/

/-- Normalized central binomial `bMid m = (2m choose m) / 4^m`. -/
private noncomputable def bMid (m : ℕ) : ℝ :=
  ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m

private lemma bMid_zero : bMid 0 = 1 := by simp [bMid]

private lemma bMid_pos (m : ℕ) : 0 < bMid m := by
  unfold bMid
  have h : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  positivity

private lemma bMid_succ (m : ℕ) :
    bMid (m + 1) = bMid m * (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by
  unfold bMid
  have hcb : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    have hnat : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom_eq_two_mul_choose] at h1
      linarith
    exact_mod_cast hnat
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ m * 4 := pow_succ 4 m
  rw [h4]
  have hcb' : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) / ((m : ℝ) + 1) := by
    rw [eq_div_iff hm1]; push_cast at hcb; linarith
  rw [hcb']; field_simp; ring

private lemma bMid_sq_le (m : ℕ) : bMid m ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp [bMid]
  | succ m ih =>
    rw [bMid_succ, div_pow, mul_pow]
    have h1 : (2 * (m : ℝ) + 1) > 0 := by positivity
    have h2 : (2 * ((m : ℝ) + 1)) > 0 := by positivity
    have h3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) > 0 := by positivity
    calc bMid m ^ 2 * (2 * (m : ℝ) + 1) ^ 2 / (2 * ((m : ℝ) + 1)) ^ 2
        ≤ (1 / (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) + 1) ^ 2 / (2 * ((m : ℝ) + 1)) ^ 2 := by
          gcongr
      _ = (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) ^ 2 := by field_simp
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) h3]
          push_cast; nlinarith

/-- Taylor coefficients `binC m = bMid (m - 1) - bMid m` for `m ≥ 1`. -/
private noncomputable def binC (m : ℕ) : ℝ :=
  if m = 0 then 0 else bMid (m - 1) - bMid m

private lemma binC_one : binC 1 = 1 / 2 := by
  simp only [binC, one_ne_zero, ite_false, Nat.sub_self, bMid_succ, bMid_zero]
  norm_num

private lemma binC_succ_eq (m : ℕ) : binC (m + 1) = bMid m / (2 * ((m : ℝ) + 1)) := by
  simp only [binC, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bMid_succ]
  field_simp; ring

private lemma binC_pos {m : ℕ} (hm : 1 ≤ m) : 0 < binC m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [binC_succ_eq]
  exact div_pos (bMid_pos k) (by positivity)

private lemma binC_recurrence (m : ℕ) (hm : 1 ≤ m) :
    2 * ((m : ℝ) + 1) * binC (m + 1) = (2 * (m : ℝ) - 1) * binC m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [binC_succ_eq (k + 1), binC_succ_eq k, bMid_succ k]
  have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  push_cast; field_simp; ring

private lemma sum_binC (M : ℕ) : ∑ m ∈ Finset.Icc 1 M, binC m = 1 - bMid M := by
  induction M with
  | zero => simp [bMid_zero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    simp only [binC, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    ring

private noncomputable def taylorP (M : ℕ) (t : ℝ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 M, binC m * t ^ m

private noncomputable def taylorQ (M : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * binC m * t ^ (m - 1)

private lemma taylorP_hasDerivAt (M : ℕ) (t : ℝ) :
    HasDerivAt (taylorP M) (-taylorQ M t) t := by
  unfold taylorP taylorQ
  have hsum : HasDerivAt (fun x : ℝ => ∑ m ∈ Finset.Icc 1 M, binC m * x ^ m)
      (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * binC m * t ^ (m - 1)) t := by
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 M)
      (A := fun m x => binC m * x ^ m) (A' := fun m => (m : ℝ) * binC m * t ^ (m - 1))
      fun m _ => ((hasDerivAt_pow m t).const_mul (binC m)).congr_deriv (by ring)
  exact ((hasDerivAt_const t (1 : ℝ)).sub hsum).congr_deriv (by ring)

private lemma taylorQ_le_inv_two_sqrt {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    taylorQ M t ≤ 1 / (2 * Real.sqrt (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.sqrt (1 - x) * taylorQ M x
  let Q' : ℝ → ℝ := fun x => ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((m - 1 : ℕ) : ℝ) * binC m * x ^ (m - 2)
  have hQ'_deriv : ∀ x : ℝ, HasDerivAt (taylorQ M) (Q' x) x := fun x => by
    unfold taylorQ
    refine HasDerivAt.fun_sum fun m _ => ?_
    exact ((hasDerivAt_pow (m - 1) x).const_mul ((m : ℝ) * binC m)).congr_deriv (by
      have : m - 1 - 1 = m - 2 := by omega
      rw [this]; ring)
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g ((2 * (1 - x) * Q' x - taylorQ M x) / (2 * Real.sqrt (1 - x))) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hs : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact (h1.sqrt hx1.ne').congr_deriv (by ring)
    refine (hs.mul (hQ'_deriv x)).congr_deriv ?_
    have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hx1.le
    have hsn : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.2 hx1).ne'
    field_simp [hsn]
    rw [hsq]
    ring
  have hpoly_nonpos : ∀ x : ℝ, 0 ≤ x → 2 * (1 - x) * Q' x - taylorQ M x ≤ 0 := by
    intro x hx0
    have hid : 2 * (1 - x) * Q' x - taylorQ M x = -(M : ℝ) * (2 * (M : ℝ) - 1) * binC M * x ^ (M - 1) := by
      dsimp only [Q', taylorQ]
      clear ht0 ht1 hg_deriv g hQ'_deriv Q'
      induction M, hM using Nat.le_induction with
      | base =>
        simp [binC_one]; ring
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hrec := binC_recurrence k hk
        have hpow : x ^ (k + 1 - 1) = x * x ^ (k - 1) := by
          rw [Nat.add_sub_cancel]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hpow2 : x ^ (k + 1 - 2) = x ^ (k - 1) := rfl
        rw [hpow, hpow2, Nat.add_sub_cancel]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linear_combination ih + (k : ℝ) * x ^ (k - 1) * hrec
    rw [hid]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hc : 0 < binC M := binC_pos hM
    have hxp : 0 ≤ x ^ (M - 1) := pow_nonneg hx0 _
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ (M : ℝ) * (2 * (M : ℝ) - 1) by nlinarith) hc.le) hxp]
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun x _ => ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        (continuous_finset_sum _ fun _ _ => by fun_prop)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x ⟨hx.1.le, hx.2.trans ht1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x ⟨hx.1.le, hx.2.trans ht1⟩).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hpoly_nonpos x hx.1.le) (by positivity)
  have hle : g t ≤ g 0 := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 1 / 2 := by
    have hsum0 : taylorQ M 0 = 1 / 2 := by
      unfold taylorQ
      rw [Finset.sum_eq_single 1]
      · simp [binC_one]
      · intro m hm hm1
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.1 hm).1; omega
        rw [zero_pow (by omega : m - 1 ≠ 0), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hM⟩) h
    simp [g, hsum0]
  rw [hg0] at hle
  rw [le_div_iff₀ (by positivity)]
  simp only [g] at hle
  linarith

private lemma taylorP_bounds {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 - t) ≤ taylorP M t ∧ taylorP M t ≤ Real.sqrt (1 - t) + bMid M := by
  let f : ℝ → ℝ := fun x => taylorP M x - Real.sqrt (1 - x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have h1 : Continuous (taylorP M) := by unfold taylorP; exact continuous_const.sub (continuous_finset_sum _ fun _ _ => by fun_prop)
    exact (h1.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).continuousOn
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (1 / (2 * Real.sqrt (1 - x)) - taylorQ M x) x := fun x hx => by
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hs : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact (h1.sqrt hx1.ne').congr_deriv (by ring)
    exact ((taylorP_hasDerivAt M x).sub hs).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont
    · intro x hx; rw [interior_Icc] at hx
      exact (hf_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hf_deriv x hx).deriv]
      linarith [taylorQ_le_inv_two_sqrt hM hx.1.le hx.2]
  have hf0 : f 0 = 0 := by
    have hsum0 : ∑ m ∈ Finset.Icc 1 M, binC m * (0 : ℝ) ^ m = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [zero_pow (by have := (Finset.mem_Icc.1 hm).1; omega), mul_zero]
    simp [f, taylorP, hsum0]
  have hf1 : f 1 = bMid M := by
    simp only [f, taylorP, sub_self, Real.sqrt_zero, sub_zero, one_pow, mul_one, sum_binC]
    ring
  have hlo : f 0 ≤ f t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hhi : f t ≤ f 1 := hmono ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  rw [hf0] at hlo; rw [hf1] at hhi
  simp only [f] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Binomial Fourier expansion of `sin^{2m}(θ)` and its constant term -/

private lemma sin_sq_pow_eq_sum (m : ℕ) (θ : ℝ) :
    ((Real.sin θ ^ 2) ^ m : ℝ) =
      bMid m + (1 / (4 : ℝ) ^ m) *
        (∑ j ∈ (Finset.range (2 * m + 1)).erase m,
          ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
            (Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ))).re) := by
  have hC : (((Real.sin θ ^ 2) ^ m : ℝ) : ℂ) =
      ((1 / (4 : ℝ) ^ m : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (2 * m + 1),
          (((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ)) := by
    have hsin : (Real.sin θ : ℂ) ^ 2 = (-(1 : ℂ) / 4) * (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^ 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : (θ : ℂ) * Complex.I = Complex.I * θ := mul_comm _ _
      have h2 : -(θ : ℂ) * Complex.I = -Complex.I * θ := by ring
      rw [h1, h2]
      calc ((Complex.exp (-Complex.I * θ) - Complex.exp (Complex.I * θ)) * Complex.I / 2) ^ 2
          = (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^ 2 * Complex.I ^ 2 / 4 := by ring
        _ = (-(1 : ℂ) / 4) * (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) ^ 2 := by rw [hI2]; ring
    have hpow : (((Real.sin θ ^ 2) ^ m : ℝ) : ℂ) =
        ((-(1 : ℂ)) ^ m / (4 : ℂ) ^ m) * (Complex.exp (Complex.I * θ) + (-Complex.exp (-Complex.I * θ))) ^ (2 * m) := by
      rw [Complex.ofReal_pow, Complex.ofReal_pow, hsin, mul_pow, div_pow, ← pow_mul, mul_comm 2 m, sub_eq_add_neg]
    rw [hpow, add_pow, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hexp_j : Complex.exp (Complex.I * θ) ^ j * (-Complex.exp (-Complex.I * θ)) ^ (2 * m - j) =
        (-1 : ℂ) ^ (2 * m - j) * Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      have hsub : ((2 * m - j : ℕ) : ℂ) = 2 * (m : ℂ) - (j : ℂ) := by
        rw [Nat.cast_sub hj_le]; push_cast; ring
      rw [hsub]; push_cast; ring
    rw [hexp_j]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (2 * m - j) = (-1 : ℂ) ^ (j + m) := by
      rw [← pow_add]
      have hpar : (-1 : ℂ) ^ (m + (2 * m - j)) * (-1 : ℂ) ^ (j + m) = 1 := by
        rw [← pow_add, show m + (2 * m - j) + (j + m) = 2 * (2 * m) by omega, pow_mul]
        norm_num
      have hsq : (-1 : ℂ) ^ (j + m) * (-1 : ℂ) ^ (j + m) = 1 := by
        rw [← pow_add, show (j + m) + (j + m) = 2 * (j + m) by omega, pow_mul]; norm_num
      calc (-1 : ℂ) ^ (m + (2 * m - j)) = (-1 : ℂ) ^ (m + (2 * m - j)) * ((-1 : ℂ) ^ (j + m) * (-1 : ℂ) ^ (j + m)) := by rw [hsq, mul_one]
        _ = ((-1 : ℂ) ^ (m + (2 * m - j)) * (-1 : ℂ) ^ (j + m)) * (-1 : ℂ) ^ (j + m) := by ring
        _ = (-1 : ℂ) ^ (j + m) := by rw [hpar, one_mul]
    push_cast
    calc (-1 : ℂ) ^ m / 4 ^ m * ((-1 : ℂ) ^ (2 * m - j) * Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * ↑θ)) * ↑((2 * m).choose j))
        = (1 / 4 ^ m) * (((-1 : ℂ) ^ m * (-1 : ℂ) ^ (2 * m - j)) * ↑((2 * m).choose j) * Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * ↑θ))) := by ring
      _ = (1 / 4 ^ m) * ((-1 : ℂ) ^ (j + m) * ↑((2 * m).choose j) * Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * ↑θ))) := by rw [hsign]
  have hre := congr_arg Complex.re hC
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at hre
  rw [hre, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : m < 2 * m + 1))]
  have hmid : (1 / (4 : ℝ) ^ m) *
      (((-1 : ℝ) ^ (m + m) * ((Nat.choose (2 * m) m : ℕ) : ℝ)) *
        (Complex.exp (Complex.I * (2 * ((m : ℤ) - (m : ℤ)) * θ))).re) = bMid m := by
    have hpow2 : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul]; norm_num
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.one_re, mul_one, hpow2, one_mul, bMid]
    ring
  rw [mul_add, hmid]

private lemma sum_binC_bMid_ge (M : ℕ) (hM : 1 ≤ M) :
    1 - 2 / Real.pi - bMid M ≤ ∑ m ∈ Finset.Icc 1 M, binC m * bMid m := by
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      1 - Real.cos θ - bMid M ≤ 1 - taylorP M (Real.sin θ ^ 2) := by
    intro θ hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [← Real.cos_sq', Real.sqrt_sq hcos_nn]
    have hbd := (taylorP_bounds hM (sq_nonneg _) (Real.sin_sq_le_one θ)).2
    rw [hsq] at hbd; linarith
  have hint_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ - bMid M) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - taylorP M (Real.sin θ ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by
        unfold taylorP
        exact continuous_const.sub (continuous_const.sub (continuous_finset_sum _ fun _ _ => by fun_prop))) _ _)
      hpt
  have hLHS : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ - bMid M) =
      (Real.pi / 2) * (1 - 2 / Real.pi - bMid M) := by
    have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ - bMid M) =
        (∫ _ in (0 : ℝ)..(Real.pi / 2), (1 - bMid M)) - ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      have : (fun θ : ℝ => 1 - Real.cos θ - bMid M) = fun θ => (1 - bMid M) - Real.cos θ := by funext θ; ring
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const (Real.continuous_cos.intervalIntegrable _ _)]
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  have hcos_int_zero : ∀ k : ℤ, k ≠ 0 →
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Complex.exp (Complex.I * (2 * (k : ℝ) * θ))).re = 0 := by
    intro k hk
    have hre : (fun θ : ℝ => (Complex.exp (Complex.I * (2 * (k : ℝ) * θ))).re) =
        fun θ => Real.cos (2 * (k : ℝ) * θ) := by
      funext θ
      rw [show Complex.I * (2 * (k : ℝ) * (θ : ℂ)) = ↑(2 * (k : ℝ) * θ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hkR : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hk)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun θ => Real.sin (2 * (k : ℝ) * θ) / (2 * (k : ℝ)))
      (f' := fun θ => Real.cos (2 * (k : ℝ) * θ))
      (fun θ _ => by
        have h1 : HasDerivAt (fun y : ℝ => 2 * (k : ℝ) * y) (2 * (k : ℝ)) θ := by
          simpa using (hasDerivAt_id θ).const_mul (2 * (k : ℝ))
        exact ((Real.hasDerivAt_sin _).comp θ h1 |>.div_const (2 * (k : ℝ))).congr_deriv (by field_simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
    rw [hFTC]
    have hsin_pi : Real.sin (2 * (k : ℝ) * (Real.pi / 2)) = 0 := by
      rw [show 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by ring]
      exact Real.sin_int_mul_pi k
    simp [hsin_pi]
  have hRHS : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - taylorP M (Real.sin θ ^ 2)) =
      (Real.pi / 2) * ∑ m ∈ Finset.Icc 1 M, binC m * bMid m := by
    have hrew : (fun θ : ℝ => 1 - taylorP M (Real.sin θ ^ 2)) =
        fun θ => ∑ m ∈ Finset.Icc 1 M, binC m * (Real.sin θ ^ 2) ^ m := by
      funext θ; simp [taylorP]
    rw [hrew, intervalIntegral.integral_finset_sum fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hterm : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2) ^ m = (Real.pi / 2) * bMid m := by
      simp_rw [sin_sq_pow_eq_sum m]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by
          refine continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_const.mul ?_)
          exact Complex.continuous_re.comp (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))) _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum fun j _ => Continuous.intervalIntegrable (by
          refine continuous_const.mul (Complex.continuous_re.comp (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))) ) _ _]
      have hzero : ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
              (Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ))).re = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [intervalIntegral.integral_const_mul]
        have hne : (j : ℤ) - (m : ℤ) ≠ 0 := by
          have := Finset.ne_of_mem_erase hj; omega
        have h0 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ))).re = 0 := by
          convert hcos_int_zero ((j : ℤ) - (m : ℤ)) hne using 3
          push_cast; ring
        rw [h0, mul_zero]
      rw [hzero, mul_zero, add_zero]
    rw [hterm]; ring
  rw [hLHS, hRHS] at hint_le
  exact le_of_mul_le_mul_left hint_le (by positivity)

private lemma sum_inv_sq_Ico_le_two (r₀ r₁ : ℕ) (hr₀ : 1 ≤ r₀) :
    ∑ r ∈ Finset.Ico r₀ r₁, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
  have h1 : ∑ r ∈ Finset.Icc 1 r₁, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
    by_cases h0 : r₁ = 0
    · subst h0; simp
    · suffices h : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) by
        have := h r₁ (by omega)
        have hpos : (0 : ℝ) ≤ 1 / (r₁ : ℝ) := by positivity
        linarith
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have hsub : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hk0.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring
          rw [hsub]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        linarith
  have hsub : Finset.Ico r₀ r₁ ⊆ Finset.Icc 1 r₁ := fun r hr => by
    rw [Finset.mem_Ico] at hr; exact Finset.mem_Icc.2 ⟨le_trans hr₀ hr.1, hr.2.le⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans h1

/-! ### Part 3: Main reduction -/

set_option maxHeartbeats 1600000 in
private lemma main_aux (h1 : H1) (h2 : H2) :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  rcases h1 with ⟨C₁, Z₀, hC₁, hVK⟩
  rcases h2 with ⟨C₂, hC₂, hMert⟩
  obtain ⟨M, hM1, hM_val⟩ : ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) = 50000000 :=
    ⟨50000000, by omega, by norm_num⟩
  let X₁ : ℝ := max (Real.exp (Real.exp 10000)) (Real.exp ((max 4 Z₀ + 10) ^ 2))
  refine ⟨C₂ + 16 * C₁ + 10, X₁, by positivity, fun X α hX hα_lo hα_hi => ?_⟩
  have hX_ee : Real.exp (Real.exp 10000) ≤ X := le_trans (le_max_left _ _) hX
  have hX_Z0 : Real.exp ((max 4 Z₀ + 10) ^ 2) ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_ee
  have hlX_ge : Real.exp 10000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 10000)]; exact Real.log_le_log (Real.exp_pos _) hX_ee
  have hlX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlX_ge
  have hllX_ge : (10000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hlX_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set Y : ℝ := Real.exp (Real.log X ^ (6668 / 10000 : ℝ))
  have hlY : Real.log Y = Real.log X ^ (6668 / 10000 : ℝ) := Real.log_exp _
  have hY_ge_Z0 : max 4 Z₀ ≤ Y := by
    have hlogX_ge : (max 4 Z₀ + 10) ^ 2 ≤ Real.log X := by
      rw [← Real.log_exp ((max 4 Z₀ + 10) ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hX_Z0
    have hbase : 0 ≤ max 4 Z₀ + 10 := by positivity
    have hrpow : max 4 Z₀ + 10 ≤ Real.log X ^ (6668 / 10000 : ℝ) := by
      calc max 4 Z₀ + 10 = ((max 4 Z₀ + 10) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]; norm_num
        _ ≤ Real.log X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hlogX_ge (by norm_num)
        _ ≤ Real.log X ^ (6668 / 10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
    have hexp := Real.add_one_le_exp (Real.log X ^ (6668 / 10000 : ℝ))
    change max 4 Z₀ ≤ Real.exp (Real.log X ^ (6668 / 10000 : ℝ))
    linarith
  have hY_ge4 : 4 ≤ Y := le_trans (le_max_left 4 Z₀) hY_ge_Z0
  have hY_pos : 0 < Y := by linarith
  have hpow2_exp : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := fun k => by
    conv_lhs => rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm]
    rw [← Real.exp_nat_mul]
  -- Choose exact powers of 2: `Y' = 2^r₀ ∈ [Y, 2Y)` and `X' = 2^r₁ ∈ (X/2, X]`.
  set r₀ : ℕ := ⌈Real.log Y / Real.log 2⌉₊
  set r₁ : ℕ := ⌊Real.log X / Real.log 2⌋₊
  have hr₀_ge2 : 2 ≤ r₀ := by
    have h1 : (2 : ℝ) ≤ Real.log Y / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hY4 : Real.log 4 ≤ Real.log Y := Real.log_le_log (by norm_num) hY_ge4
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hY_le_2r0 : Y ≤ (2 : ℝ) ^ r₀ := by
    rw [← Real.exp_log hY_pos, hpow2_exp]
    exact Real.exp_le_exp.2 ((div_le_iff₀ hlog2_pos).1 (Nat.le_ceil _))
  have h2r0_lt_2Y : (2 : ℝ) ^ r₀ ≤ 2 * Y := by
    rw [hpow2_exp, show 2 * Y = Real.exp (Real.log Y + Real.log 2) by
      rw [Real.exp_add, Real.exp_log hY_pos, Real.exp_log (by norm_num)]; ring]
    apply Real.exp_le_exp.2
    have hcl : (r₀ : ℝ) ≤ Real.log Y / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)).le
    have := mul_le_mul_of_nonneg_right hcl hlog2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at this
    exact this
  have h2r1_le_X : (2 : ℝ) ^ r₁ ≤ X := by
    rw [← Real.exp_log hX_pos, hpow2_exp]
    exact Real.exp_le_exp.2 ((le_div_iff₀ hlog2_pos).1 (Nat.floor_le (by positivity)))
  have hX_le_2r1 : X / 2 ≤ (2 : ℝ) ^ r₁ := by
    rw [hpow2_exp, show X / 2 = Real.exp (Real.log X - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log hX_pos, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.2
    have hfl := (Nat.lt_floor_add_one (Real.log X / Real.log 2)).le
    have := mul_le_mul_of_nonneg_right hfl hlog2_pos.le
    rw [div_mul_cancel₀ _ hlog2_pos.ne', add_mul, one_mul] at this
    linarith
  have hr₀_le_r₁ : r₀ ≤ r₁ := by
    have h1 : (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ r₁ := by
      have h2Y_le : 2 * Y ≤ X / 2 := by
        rw [show 2 * Y = Real.exp (Real.log Y + Real.log 2) by
            rw [Real.exp_add, Real.exp_log hY_pos, Real.exp_log (by norm_num)]; ring,
          show X / 2 = Real.exp (Real.log X - Real.log 2) by
            rw [Real.exp_sub, Real.exp_log hX_pos, Real.exp_log (by norm_num)]]
        apply Real.exp_le_exp.2
        have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        have hhalf : Real.log X ^ (6668 / 10000 : ℝ) ≤ Real.log X / 2 := by
          have h1 : Real.log X ^ (3332 / 10000 : ℝ) ≥ 2 := by
            have h2_pow : (2 : ℝ) ^ (4 : ℕ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
            calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ Real.log X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2_pow (by norm_num)
              _ ≤ Real.log X ^ (3332 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
          have hprod : Real.log X ^ (6668 / 10000 : ℝ) * Real.log X ^ (3332 / 10000 : ℝ) = Real.log X := by
            rw [← Real.rpow_add hlX_pos]; norm_num
          nlinarith [Real.rpow_pos_of_pos hlX_pos (6668 / 10000 : ℝ)]
        linarith [hlY, Real.add_one_le_exp (10000 : ℝ)]
      linarith
    by_contra hlt; push_neg at hlt
    have : (2 : ℝ) ^ r₁ < (2 : ℝ) ^ r₀ := pow_lt_pow_right₀ one_lt_two hlt
    linarith
  -- Exact prime set `Pset = (Icc (2^r₀) (2^r₁)).filter Nat.Prime`
  set Pset := (Finset.Icc (2 ^ r₀) (2 ^ r₁)).filter Nat.Prime
  have hsub_P : Pset ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hI, hpr⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpr.pos, ?_⟩, hpr⟩
    have hle : (p : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hI).2) h2r1_le_X
    exact (Nat.le_floor_iff hX_pos.le).2 hle
  have hdrop : ∑ p ∈ Pset, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun p _ _ => ?_
    exact div_nonneg (by linarith [Real.abs_cos_le_one (α * Real.log (p : ℝ) / 2)]) (Nat.cast_nonneg p)
  -- Pointwise lower bound using `1 - |cos θ| ≥ 1 - taylorP M (sin^2 θ)`
  have hpt_cos : ∀ p ∈ Pset,
      (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) / (p : ℝ) +
      (∑ m ∈ Finset.Icc 1 M, binC m * (1 / (4 : ℝ) ^ m) *
        ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
          ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
            ((p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re) ≤
      (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.pos.ne'
    set θ := α * Real.log (p : ℝ) / 2
    have hsqrt_cos : Real.sqrt (1 - Real.sin θ ^ 2) = |Real.cos θ| := by
      rw [← Real.cos_sq', Real.sqrt_sq_eq_abs]
    have hle1 : |Real.cos θ| ≤ taylorP M (Real.sin θ ^ 2) := by
      rw [← hsqrt_cos]; exact (taylorP_bounds hM1 (sq_nonneg _) (Real.sin_sq_le_one θ)).1
    have h1_sub : 1 - taylorP M (Real.sin θ ^ 2) =
        (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) +
        ∑ m ∈ Finset.Icc 1 M, binC m * (1 / (4 : ℝ) ^ m) *
          ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
            ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
              (Complex.exp (Complex.I * (2 * ((j : ℤ) - (m : ℤ)) * θ))).re := by
      unfold taylorP
      rw [sub_sub_cancel]
      simp_rw [sin_sq_pow_eq_sum _ θ, mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have hcpow_re : ∀ (k : ℤ),
        (Complex.exp (Complex.I * (2 * (k : ℝ) * θ))).re / (p : ℝ) =
        ((p : ℂ) ^ (-(1 + Complex.I * ((k : ℝ) * (-α))))).re := by
      intro k
      rw [Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]
      have hexp : (Real.log (p : ℝ) : ℂ) * -(1 + Complex.I * ((k : ℝ) * (-α))) =
          ((-Real.log (p : ℝ) : ℝ) : ℂ) + ↑(2 * (k : ℝ) * θ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hp0,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show Complex.I * (2 * ((k : ℝ) : ℂ) * (θ : ℂ)) = ↑(2 * (k : ℝ) * θ) * Complex.I by push_cast; ring]
      ring
    have hdiv : (1 - taylorP M (Real.sin θ ^ 2)) / (p : ℝ) =
        (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) / (p : ℝ) +
        (∑ m ∈ Finset.Icc 1 M, binC m * (1 / (4 : ℝ) ^ m) *
          ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
            ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
              ((p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re) := by
      rw [h1_sub, add_div]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
      have h1 := hcpow_re ((j : ℤ) - (m : ℤ))
      push_cast at h1 ⊢
      rw [h1]
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  -- Exact disjoint dyadic decomposition of `Pset`!
  let B : ℕ → Finset ℕ := fun r => (Finset.Icc (2 ^ r) (2 ^ (r + 1))).filter Nat.Prime
  have hPset_eq : Pset = (Finset.Ico r₀ r₁).biUnion B := by
    ext p
    simp only [Pset, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp_lo, hp_hi⟩, hpr⟩
      have hnot_pow2 : ∀ k : ℕ, 2 ≤ k → p ≠ 2 ^ k := by
        intro k hk heq
        have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).1 (heq ▸ h2dvd)
        have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk)
        omega
      have hp_lt : p < 2 ^ r₁ := lt_of_le_of_ne hp_hi (hnot_pow2 r₁ (by omega))
      set r := Nat.log 2 p
      have hr_lo : 2 ^ r ≤ p := Nat.pow_log_le_self 2 hpr.ne_zero
      have hr_hi : p < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two p
      have hr_ge : r₀ ≤ r := by
        by_contra hlt; push_neg at hlt
        have : 2 ^ (r + 1) ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hr_lt : r < r₁ := by
        by_contra hge; push_neg at hge
        have : 2 ^ r₁ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hge
        omega
      exact ⟨r, ⟨hr_ge, hr_lt⟩, ⟨hr_lo, hr_hi.le⟩, hpr⟩
    · rintro ⟨r, ⟨hr_ge, hr_lt⟩, ⟨hp_lo, hp_hi⟩, hpr⟩
      exact ⟨⟨le_trans (Nat.pow_le_pow_right (by norm_num) hr_ge) hp_lo,
        le_trans hp_hi (Nat.pow_le_pow_right (by norm_num) (by omega))⟩, hpr⟩
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.Ico r₀ r₁) : Set ℕ) B := by
    intro r₁' hr₁' r₂' hr₂' hne
    change Disjoint (B r₁') (B r₂')
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_filter.1 hp1 with ⟨hI1, hpr⟩
    rcases Finset.mem_filter.1 hp2 with ⟨hI2, _⟩
    rw [Finset.mem_Icc] at hI1 hI2
    have hnot_pow2 : ∀ k : ℕ, 2 ≤ k → p ≠ 2 ^ k := by
      intro k hk heq
      have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).1 (heq ▸ h2dvd)
      have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ (r₁' + 1) ≤ 2 ^ r₂' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : p = 2 ^ r₂' := by omega
      have hr2_ge2 : 2 ≤ r₂' := by
        have := (Finset.mem_Ico.1 (Finset.mem_coe.1 hr₂')).1; omega
      exact hnot_pow2 r₂' hr2_ge2 heq
    · have hle : 2 ^ (r₂' + 1) ≤ 2 ^ r₁' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : p = 2 ^ r₁' := by omega
      have hr1_ge2 : 2 ≤ r₁' := by
        have := (Finset.mem_Ico.1 (Finset.mem_coe.1 hr₁')).1; omega
      exact hnot_pow2 r₁' hr1_ge2 heq
  -- Bound `‖∑_{p ∈ Pset} p^{-(1 + i t)}‖ ≤ 8 * C₁` for any `|t| ∈ [|α|, M * 2 * X]` via dyadic `hVK`!
  have hdyad_VK : ∀ t : ℝ, |α| ≤ |t| → |t| ≤ (M : ℝ) * (2 * X) →
      ‖∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ 8 * C₁ := by
    intro t ht_lo ht_hi
    have ht_ge2 : 2 ≤ |t| := by
      have h1 : (2 : ℝ) ≤ Real.log X ^ (20 : ℕ) := by
        have : (2 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (20 : ℕ) := by norm_num
          _ ≤ Real.log X ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) this 20
      linarith
    have hlogt_cond : Real.log |t| ^ (6667 / 10000 : ℝ) ≤ Real.log Y := by
      rw [hlY]
      have hlogt_le : Real.log |t| ≤ 2 * Real.log X := by
        have ht0 : 0 < |t| := by linarith
        have h1 : Real.log |t| ≤ Real.log ((M : ℝ) * (2 * X)) := Real.log_le_log ht0 ht_hi
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hX_pos.ne'] at h1
        have hM2 : Real.log (M : ℝ) + Real.log 2 ≤ Real.log X := by
          have hm : Real.log (M : ℝ) ≤ (M : ℝ) := by
            have := Real.add_one_le_exp (Real.log (M : ℝ)); rw [Real.exp_log (by positivity)] at this; linarith
          have hexp10 : (M : ℝ) + 1 ≤ Real.exp 10000 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith [hM_val]
          linarith
        linarith
      calc Real.log |t| ^ (6667 / 10000 : ℝ)
          ≤ (2 * Real.log X) ^ (6667 / 10000 : ℝ) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogt_le (by norm_num)
        _ = (2 : ℝ) ^ (6667 / 10000 : ℝ) * Real.log X ^ (6667 / 10000 : ℝ) :=
            Real.mul_rpow (by norm_num) hlX_pos.le
        _ ≤ Real.log X ^ (1 / 10000 : ℝ) * Real.log X ^ (6667 / 10000 : ℝ) := by
            gcongr
            have h2_le : (2 : ℝ) ^ (6667 / 10000 : ℝ) ≤ 2 := by
              have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (6667 / 10000 : ℝ) ≤ 1)
              simpa using this
            have hlogX_2 : (2 : ℝ) ≤ Real.log X ^ (1 / 10000 : ℝ) := by
              have h2_10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ Real.log X := by
                have h2e : (2 : ℝ) ^ (10000 : ℕ) ≤ Real.exp 10000 := by
                  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  calc (2 : ℝ) ^ (10000 : ℕ) ≤ Real.exp 1 ^ (10000 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le_e _
                    _ = Real.exp 10000 := by rw [← Real.exp_nat_mul]; norm_num
                linarith
              calc (2 : ℝ) = ((2 : ℝ) ^ (10000 : ℕ)) ^ (1 / 10000 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ Real.log X ^ (1 / 10000 : ℝ) := Real.rpow_le_rpow (by positivity) h2_10000 (by norm_num)
            linarith
        _ = Real.log X ^ (6668 / 10000 : ℝ) := by
            rw [← Real.rpow_add hlX_pos]; norm_num
    rw [hPset_eq, Finset.sum_biUnion hB_disj]
    calc ‖∑ r ∈ Finset.Ico r₀ r₁, ∑ p ∈ B r, (p : ℂ) ^ (-(1 + Complex.I * t))‖
        ≤ ∑ r ∈ Finset.Ico r₀ r₁, ‖∑ p ∈ B r, (p : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Ico r₀ r₁, C₁ / Real.log ((2 : ℝ) ^ r) ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_ge : r₀ ≤ r := (Finset.mem_Ico.1 hr).1
          have hZr_ge_Y : Y ≤ (2 : ℝ) ^ r := le_trans hY_le_2r0 (pow_le_pow_right₀ one_le_two hr_ge)
          have hZr_ge_Z0 : Z₀ ≤ (2 : ℝ) ^ r := le_trans (le_trans (le_max_right 4 Z₀) hY_ge_Z0) hZr_ge_Y
          have hlogZ : Real.log |t| ^ (6667 / 10000 : ℝ) ≤ Real.log ((2 : ℝ) ^ r) :=
            hlogt_cond.trans (Real.log_le_log hY_pos hZr_ge_Y)
          have ht_ge_logZ3 : Real.log ((2 : ℝ) ^ r) ^ (3 : ℕ) ≤ |t| := by
            have hr_le : r ≤ r₁ := (Finset.mem_Ico.1 hr).2.le
            have hZr_le_X : (2 : ℝ) ^ r ≤ X := le_trans (pow_le_pow_right₀ one_le_two hr_le) h2r1_le_X
            have hlog_le : Real.log ((2 : ℝ) ^ r) ≤ Real.log X := Real.log_le_log (by positivity) hZr_le_X
            have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
            calc Real.log ((2 : ℝ) ^ r) ^ (3 : ℕ) ≤ Real.log X ^ (3 : ℕ) := pow_le_pow_left₀ hlog_nn hlog_le 3
              _ ≤ Real.log X ^ (20 : ℕ) :=
                  pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
              _ ≤ |α| := hα_lo.le
              _ ≤ |t| := ht_lo
          have hB_eq : B r = (Finset.Icc ⌈((2 : ℝ) ^ r)⌉₊ ⌊2 * ((2 : ℝ) ^ r)⌋₊).filter Nat.Prime := by
            have hc : ⌈((2 : ℝ) ^ r)⌉₊ = 2 ^ r := by
              rw [show ((2 : ℝ) ^ r) = ((2 ^ r : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
            have hf : ⌊2 * ((2 : ℝ) ^ r)⌋₊ = 2 ^ (r + 1) := by
              rw [show 2 * ((2 : ℝ) ^ r) = ((2 ^ (r + 1) : ℕ) : ℝ) by push_cast; rw [pow_succ'], Nat.floor_natCast]
            simp only [B, hc, hf]
          rw [hB_eq]
          exact hVK ((2 : ℝ) ^ r) t hZr_ge_Z0 ht_ge_logZ3 hlogZ
      _ = (C₁ / Real.log 2 ^ (2 : ℕ)) * ∑ r ∈ Finset.Ico r₀ r₁, (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Real.log_pow]; ring
      _ ≤ (C₁ / (1 / 2 : ℝ) ^ (2 : ℕ)) * 2 := by
          have hdiv : C₁ / Real.log 2 ^ (2 : ℕ) ≤ C₁ / (1 / 2 : ℝ) ^ (2 : ℕ) :=
            div_le_div_of_nonneg_left hC₁.le (by positivity) (pow_le_pow_left₀ (by positivity) hlog2_ge 2)
          exact mul_le_mul hdiv (sum_inv_sq_Ico_le_two r₀ r₁ (by omega))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 8 * C₁ := by ring
  -- Sum `hpt_cos` over `p ∈ Pset` and bound the oscillatory error by `8 * C₁`!
  have hsum_P : (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) - 8 * C₁ ≤
      ∑ p ∈ Pset, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    have h1 := Finset.sum_le_sum hpt_cos
    rw [Finset.sum_add_distrib] at h1
    have hmain_eq : ∑ p ∈ Pset, (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) / (p : ℝ) =
        (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hosc_bd : |∑ p ∈ Pset, ∑ m ∈ Finset.Icc 1 M, binC m * (1 / (4 : ℝ) ^ m) *
        ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
          ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
            ((p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re| ≤ 8 * C₁ := by
      rw [Finset.sum_comm]
      have hswap : ∀ m ∈ Finset.Icc 1 M,
          ∑ p ∈ Pset, binC m * (1 / (4 : ℝ) ^ m) *
            ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
              ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                ((p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re =
          binC m * (1 / (4 : ℝ) ^ m) *
            ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
              ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re := by
        intro m _
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_congr rfl hswap]
      calc |∑ m ∈ Finset.Icc 1 M, binC m * (1 / (4 : ℝ) ^ m) *
            ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
              ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re|
          ≤ ∑ m ∈ Finset.Icc 1 M, |binC m * (1 / (4 : ℝ) ^ m) *
            ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
              ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 M, binC m * (8 * C₁) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
            have hmM : m ≤ M := (Finset.mem_Icc.1 hm).2
            rw [abs_mul, abs_of_pos (mul_pos (binC_pos hm1) (by positivity))]
            have hinner : |∑ j ∈ (Finset.range (2 * m + 1)).erase m,
                ((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                  (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re| ≤
                (4 : ℝ) ^ m * (8 * C₁) := by
              calc _ ≤ ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
                    |((-1 : ℝ) ^ (j + m) * ((Nat.choose (2 * m) j : ℕ) : ℝ)) *
                      (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))).re| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j ∈ (Finset.range (2 * m + 1)).erase m,
                    ((Nat.choose (2 * m) j : ℕ) : ℝ) * (8 * C₁) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                      abs_of_nonneg (Nat.cast_nonneg _)]
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                    have hjm_ne : (j : ℤ) - (m : ℤ) ≠ 0 := by
                      have := Finset.ne_of_mem_erase hj; omega
                    have hjm_ge1 : (1 : ℝ) ≤ |((j : ℤ) - (m : ℤ) : ℝ)| := by
                      have : (1 : ℤ) ≤ |(j : ℤ) - (m : ℤ)| := Int.one_le_abs hjm_ne
                      exact_mod_cast this
                    have hjm_leM : |((j : ℤ) - (m : ℤ) : ℝ)| ≤ (M : ℝ) := by
                      have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
                      have : |(j : ℤ) - (m : ℤ)| ≤ (m : ℤ) := abs_le.2 ⟨by omega, by omega⟩
                      have : |((j : ℤ) - (m : ℤ) : ℝ)| ≤ (m : ℝ) := by exact_mod_cast this
                      exact this.trans (by exact_mod_cast hmM)
                    have ht_abs : |(((j : ℤ) - (m : ℤ) : ℝ) * (-α))| = |((j : ℤ) - (m : ℤ) : ℝ)| * |α| := by
                      rw [abs_mul, abs_neg]
                    have ht_lo : |α| ≤ |(((j : ℤ) - (m : ℤ) : ℝ) * (-α))| := by
                      rw [ht_abs]; nlinarith [abs_nonneg α]
                    have ht_hi : |(((j : ℤ) - (m : ℤ) : ℝ) * (-α))| ≤ (M : ℝ) * (2 * X) := by
                      rw [ht_abs]; exact mul_le_mul hjm_leM hα_hi (abs_nonneg α) (by positivity)
                    have hsum_cast : (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((j : ℤ) - (m : ℤ)) * (-α))))) =
                        (∑ p ∈ Pset, (p : ℂ) ^ (-(1 + Complex.I * (((((j : ℤ) - (m : ℤ) : ℝ) * (-α)) : ℝ) : ℂ)))) := by
                      refine Finset.sum_congr rfl fun p _ => ?_
                      congr 2; push_cast; ring
                    rw [hsum_cast]
                    exact (Complex.abs_re_le_norm _).trans (hdyad_VK _ ht_lo ht_hi)
                _ ≤ (∑ j ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) j : ℕ) : ℝ)) * (8 * C₁) := by
                    rw [← Finset.sum_mul]
                    exact mul_le_mul_of_nonneg_right
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
                      (by positivity)
                _ = (4 : ℝ) ^ m * (8 * C₁) := by
                    have hbin : ∑ j ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) j : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
                      exact_mod_cast Nat.sum_range_choose (2 * m)
                    rw [hbin, pow_mul]; norm_num
            calc binC m * (1 / (4 : ℝ) ^ m) *
                  |∑ j ∈ (Finset.range (2 * m + 1)).erase m, _|
                ≤ binC m * (1 / (4 : ℝ) ^ m) * ((4 : ℝ) ^ m * (8 * C₁)) :=
                  mul_le_mul_of_nonneg_left hinner (mul_nonneg (binC_pos hm1).le (by positivity))
              _ = binC m * (8 * C₁) := by field_simp
        _ = (1 - bMid M) * (8 * C₁) := by rw [← Finset.sum_mul, sum_binC]
        _ ≤ 8 * C₁ := by nlinarith [bMid_pos M]
    rw [hmain_eq] at h1
    linarith [(abs_le.1 hosc_bd).1]
  -- Apply Mertens lower bound `hMert` on `[2^r₀, 2^r₁]` and combine constants!
  have hMert_P : Real.log (Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀)) - C₂ ≤
      ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
    have hP_eq : Pset = (Finset.Icc ⌈((2 : ℝ) ^ r₀)⌉₊ ⌊((2 : ℝ) ^ r₁)⌋₊).filter Nat.Prime := by
      have hc : ⌈((2 : ℝ) ^ r₀)⌉₊ = 2 ^ r₀ := by
        rw [show ((2 : ℝ) ^ r₀) = ((2 ^ r₀ : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
      have hf : ⌊((2 : ℝ) ^ r₁)⌋₊ = 2 ^ r₁ := by
        rw [show ((2 : ℝ) ^ r₁) = ((2 ^ r₁ : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      simp only [Pset, hc, hf]
    rw [hP_eq]
    exact hMert ((2 : ℝ) ^ r₀) ((2 : ℝ) ^ r₁) (le_trans hY_ge4 hY_le_2r0) (pow_le_pow_right₀ one_le_two hr₀_le_r₁)
  -- Bound `log(log(2^r₁) / log(2^r₀)) ≥ (3332 / 10000) * log(log X) - 1`
  have hlog_rat : (3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 ≤
      Real.log (Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀)) := by
    have hl1_ge : Real.log X / 2 ≤ Real.log ((2 : ℝ) ^ r₁) := by
      have h1 : Real.log (X / 2) ≤ Real.log ((2 : ℝ) ^ r₁) := Real.log_le_log (by positivity) hX_le_2r1
      rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
      linarith [Real.add_one_le_exp (10000 : ℝ)]
    have hl0_le : Real.log ((2 : ℝ) ^ r₀) ≤ 2 * Real.log Y := by
      have h1 : Real.log ((2 : ℝ) ^ r₀) ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) h2r0_lt_2Y
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
      have hY_ge_e : 1 ≤ Real.log Y := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hY_ge4
        have : (1 : ℝ) ≤ Real.log 4 := by
          have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
        linarith
      linarith
    have hdiv_ge : (Real.log X / Real.log Y) / 4 ≤ Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀) := by
      have hlY_pos : 0 < Real.log Y := by rw [hlY]; positivity
      have hl0_pos : 0 < Real.log ((2 : ℝ) ^ r₀) := Real.log_pos (by linarith : (1 : ℝ) < (2 : ℝ) ^ r₀)
      calc (Real.log X / Real.log Y) / 4 = (Real.log X / 2) / (2 * Real.log Y) := by ring
        _ ≤ Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀) :=
            div_le_div₀ (by linarith) hl1_ge hl0_pos hl0_le
    have hlog_ge : Real.log ((Real.log X / Real.log Y) / 4) ≤
        Real.log (Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀)) :=
      Real.log_le_log (by rw [hlY]; positivity) hdiv_ge
    have hlog_eq : Real.log ((Real.log X / Real.log Y) / 4) =
        (3332 / 10000 : ℝ) * Real.log (Real.log X) - Real.log 4 := by
      have hlY_pos : 0 < Real.log Y := by rw [hlY]; positivity
      rw [Real.log_div (div_pos hlX_pos hlY_pos).ne' (by norm_num),
        Real.log_div hlX_pos.ne' hlY_pos.ne', hlY, Real.log_rpow hlX_pos]
      ring
    have hlog4_le : Real.log 4 ≤ 1 + 1 / 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    -- Actually `log 4 < 1.39` so let's use `- 2`? Wait: `log_rat` only needs `- 2` since `C` has `+ 10`!
    -- Even better: `hl1_ge` has `Real.log X * (9 / 10)` and `hl0_le` has `(11 / 10) * Real.log Y`, giving `log(11/9) < 1`!
    have hl1_9 : (9 / 10 : ℝ) * Real.log X ≤ Real.log ((2 : ℝ) ^ r₁) := by
      have h1 : Real.log (X / 2) ≤ Real.log ((2 : ℝ) ^ r₁) := Real.log_le_log (by positivity) hX_le_2r1
      rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
      linarith [Real.add_one_le_exp (10000 : ℝ)]
    have hl0_11 : Real.log ((2 : ℝ) ^ r₀) ≤ (11 / 10 : ℝ) * Real.log Y := by
      have h1 : Real.log ((2 : ℝ) ^ r₀) ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) h2r0_lt_2Y
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
      have hY10 : (10 : ℝ) ≤ Real.log Y := by
        rw [hlY]
        have h10 : (10 : ℝ) ^ (2 : ℕ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        calc (10 : ℝ) = ((10 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ Real.log X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
          _ ≤ Real.log X ^ (6668 / 10000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
      linarith
    have hdiv_ge' : (Real.log X / Real.log Y) * (9 / 11) ≤ Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀) := by
      have hlY_pos : 0 < Real.log Y := by rw [hlY]; positivity
      have hl0_pos : 0 < Real.log ((2 : ℝ) ^ r₀) := Real.log_pos (by linarith : (1 : ℝ) < (2 : ℝ) ^ r₀)
      calc (Real.log X / Real.log Y) * (9 / 11) = ((9 / 10) * Real.log X) / ((11 / 10) * Real.log Y) := by ring
        _ ≤ Real.log ((2 : ℝ) ^ r₁) / Real.log ((2 : ℝ) ^ r₀) :=
            div_le_div₀ (by linarith) hl1_9 hl0_pos hl0_11
    have hlog_ge' := Real.log_le_log (by rw [hlY]; positivity) hdiv_ge'
    have hlog_eq' : Real.log ((Real.log X / Real.log Y) * (9 / 11)) =
        (3332 / 10000 : ℝ) * Real.log (Real.log X) - Real.log (11 / 9) := by
      have hlY_pos : 0 < Real.log Y := by rw [hlY]; positivity
      rw [Real.log_mul (div_pos hlX_pos hlY_pos).ne' (by norm_num),
        Real.log_div hlX_pos.ne' hlY_pos.ne', hlY, Real.log_rpow hlX_pos,
        show (9 / 11 : ℝ) = (11 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    have hlog119 : Real.log (11 / 9 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 9)]
    linarith
  -- Constant lower bound: `∑_{m=1}^M binC m * bMid m ≥ 36326 / 100000`
  have hc0_ge : (36326 / 100000 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, binC m * bMid m := by
    have hbM_le : bMid M ≤ 1 / 10000 := by
      have hsq := bMid_sq_le M
      have h1 : (1 : ℝ) / (2 * (M : ℝ) + 1) ≤ (1 / 10000 : ℝ) ^ 2 := by
        rw [hM_val]; norm_num
      have h2 : bMid M ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := hsq.trans h1
      nlinarith [bMid_pos M]
    have h2pi : 2 / Real.pi ≤ 63664 / 100000 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      rw [div_le_iff₀ Real.pi_pos]; linarith
    linarith [sum_binC_bMid_ge M hM1]
  have hc0_le1 : ∑ m ∈ Finset.Icc 1 M, binC m * bMid m ≤ 1 := by
    calc ∑ m ∈ Finset.Icc 1 M, binC m * bMid m
        ≤ ∑ m ∈ Finset.Icc 1 M, binC m * 1 := by
          refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (binC_pos (Finset.mem_Icc.1 hm).1).le
          have hsq := bMid_sq_le m
          have h1 : (1 : ℝ) / (2 * (m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          nlinarith [bMid_pos m]
      _ = 1 - bMid M := by simp [sum_binC]
      _ ≤ 1 := by linarith [bMid_pos M]
  have hsum_P_nn : 0 ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hcomb : (36326 / 100000 : ℝ) * ((3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 - C₂) - 8 * C₁ ≤
      ∑ p ∈ Pset, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    have hlow : (3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 - C₂ ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by linarith
    have hmul : (36326 / 100000 : ℝ) * ((3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 - C₂) ≤
        (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
      by_cases hneg : (3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 - C₂ ≤ 0
      · have hL : (36326 / 100000 : ℝ) * ((3332 / 10000 : ℝ) * Real.log (Real.log X) - 1 - C₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg
        have hR : 0 ≤ (∑ m ∈ Finset.Icc 1 M, binC m * bMid m) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) :=
          mul_nonneg (by linarith) hsum_P_nn
        linarith
      · push_neg at hneg
        exact mul_le_mul hc0_ge hlow hneg.le (by linarith)
    linarith
  -- Note `(36326 / 100000) * (3332 / 10000) = 0.121038232 > 1210 / 10000`!
  nlinarith [hdrop, hcomb, hllX_ge, hC₁, hC₂]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 :=
  fun h1 h2 => main_aux h1 h2

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
