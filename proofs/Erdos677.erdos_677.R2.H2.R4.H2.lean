import OMAReductions.R_Erdos677_erdos_677_R2_H2_R4
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-
Proof of the small-n regime of Erdos 677 (4*n <= 5*k, all k > 0):
- Case m <= 5*k: proved via Nagura (1952) prime in (m, 6m/5] + Fin 25 kernel check.
- Case m > 5*k:
  1. Elementary p-adic valuation proof gives (m + k).choose k | lcmInterval m k, so
     (6*k).choose k <= lcmInterval m k.
  2. Since 4*n <= 5*k, n + k <= 9*k/4, so lcmInterval n k <= lcmInterval 0 (9*k/4).
  3. For 1 <= k <= 11, lcmInterval 0 (9*k/4) < (6*k).choose k by decide.
  4. For k >= 12, Hanson (1972) gives lcmInterval 0 (9*k/4) < 3^(9*k/4) <= 12^k <= (6*k).choose k.
-/

namespace OMA.Nagura1952

open Finset Real Chebyshev ArithmeticFunction

private noncomputable def T (x : ℝ) : ℝ :=
  Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private noncomputable def E (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private noncomputable def Aconst : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

private lemma log_two_bounds : (693147 : ℝ) / 1000000 < Real.log 2 ∧
    Real.log 2 < (693148 : ℝ) / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private lemma log_three_bounds : (109860 : ℝ) / 100000 < Real.log 3 ∧
    Real.log 3 < (109863 : ℝ) / 100000 := by
  have h2 := log_two_bounds
  have hhi : Real.log ((531441 : ℝ) / 524288) ≤ (531441 : ℝ) / 524288 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlo : Real.log ((524288 : ℝ) / 531441) ≤ (524288 : ℝ) / 531441 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h531 : (531441 : ℝ) = (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have h524 : (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) := by norm_num
  have h1 : Real.log ((531441 : ℝ) / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), h531, h524, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h2' : Real.log ((524288 : ℝ) / 531441) = 19 * Real.log 2 - 12 * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), h531, h524, Real.log_pow, Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma log_five_bounds : (160934 : ℝ) / 100000 < Real.log 5 ∧
    Real.log 5 < (160955 : ℝ) / 100000 := by
  have h2 := log_two_bounds
  have hhi : Real.log ((128 : ℝ) / 125) ≤ (128 : ℝ) / 125 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlo : Real.log ((125 : ℝ) / 128) ≤ (125 : ℝ) / 128 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have h125 : (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) := by norm_num
  have h1 : Real.log ((128 : ℝ) / 125) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by positivity) (by positivity), h128, h125, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h2' : Real.log ((125 : ℝ) / 128) = 3 * Real.log 5 - 7 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), h128, h125, Real.log_pow, Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma Aconst_bounds : (92127 : ℝ) / 100000 < Aconst ∧
    Aconst < (92132 : ℝ) / 100000 := by
  unfold Aconst
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  constructor <;> linarith

/- ### Part 1: Chebyshev identity `T(x) = ∑ ψ(x / m)` and 30-block bounds on `E(x)` -/

private lemma log_factorial_eq_sum_log (n : ℕ) :
    Real.log (Nat.factorial n : ℝ) = ∑ k ∈ Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    ring

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    T x = ∑ m ∈ Icc 1 N, ψ (x / (m : ℝ)) := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  rw [log_factorial_eq_sum_log n]
  have hstep1 : ∑ k ∈ Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum).symm
  rw [hstep1]
  have hstep2 : ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (n / m), Λ d := by
    let S := (Icc 1 n).biUnion fun k => k.divisors.image fun d => (k / d, d)
    let Tset := (Icc 1 N).biUnion fun m => (Icc 1 (n / m)).image fun d => (m, d)
    have hST : S = Tset := by
      ext ⟨m, d⟩
      simp only [S, Tset, mem_biUnion, mem_image, mem_Icc, Nat.mem_divisors, Prod.mk.injEq]
      constructor
      · rintro ⟨k, ⟨hk1, hkn⟩, d', ⟨hd'k, hk0⟩, hm, hd'⟩
        rw [hd'] at hd'k hm
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'k (by omega)
        have hmd : m * d = k := by rw [← hm]; exact Nat.div_mul_cancel hd'k
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, zero_mul] at hmd
          omega
        have hmN : m ≤ N := by
          have : m ≤ k := by rw [← hmd]; exact Nat.le_mul_of_pos_right m hd_pos
          omega
        refine ⟨m, ⟨hm1, hmN⟩, d, ⟨hd_pos, ?_⟩, rfl, rfl⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmd]; exact hkn)
      · rintro ⟨m', ⟨hm1, _⟩, d', ⟨hd1, hdn⟩, hm', hd'⟩
        rw [hm'] at hm1 hdn
        rw [hd'] at hd1 hdn
        have hmd_le : m * d ≤ n := by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hdn
          linarith [mul_comm m d]
        have hmd_pos : 0 < m * d := Nat.mul_pos (by omega) (by omega)
        refine ⟨m * d, ⟨hmd_pos, hmd_le⟩, d, ⟨dvd_mul_left d m, hmd_pos.ne'⟩, ?_, rfl⟩
        exact Nat.mul_div_cancel m (by omega)
    have hL : ∑ p ∈ S, Λ p.2 = ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact (Prod.mk.inj hab).2
      · intro k1 hk1 k2 hk2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_image, Nat.mem_divisors] at hp1 hp2
        rcases hp1 with ⟨d1, ⟨hd1, _⟩, rfl⟩
        rcases hp2 with ⟨d2, ⟨hd2, _⟩, heq⟩
        have h1 : k1 / d1 = k2 / d2 := (Prod.mk.inj heq).1.symm
        have h2 : d1 = d2 := (Prod.mk.inj heq).2.symm
        subst h2
        have : k1 = k2 := by
          rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, h1]
        exact hne this
    have hR : ∑ p ∈ Tset, Λ p.2 = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (n / m), Λ d := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact (Prod.mk.inj hab).2
      · intro m1 _ m2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        rcases hp1 with ⟨d1, _, rfl⟩
        rcases hp2 with ⟨d2, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hL, hST, hR]
  rw [hstep2]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Chebyshev.psi]
  have hfl : ⌊x / (m : ℝ)⌋₊ = n / m := by
    rw [hn_def, floor_div_nat hx m]
  rw [hfl]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_Icc, mem_Ioc]
  omega

private noncomputable def block30 (x : ℝ) (k : ℕ) : ℝ :=
  ψ (x / (30 * k + 1 : ℕ)) - ψ (x / (30 * k + 6 : ℕ)) +
  ψ (x / (30 * k + 7 : ℕ)) - ψ (x / (30 * k + 10 : ℕ)) +
  ψ (x / (30 * k + 11 : ℕ)) - ψ (x / (30 * k + 12 : ℕ)) +
  ψ (x / (30 * k + 13 : ℕ)) - ψ (x / (30 * k + 15 : ℕ)) +
  ψ (x / (30 * k + 17 : ℕ)) - ψ (x / (30 * k + 18 : ℕ)) +
  ψ (x / (30 * k + 19 : ℕ)) - ψ (x / (30 * k + 20 : ℕ)) +
  ψ (x / (30 * k + 23 : ℕ)) - ψ (x / (30 * k + 24 : ℕ)) +
  ψ (x / (30 * k + 29 : ℕ)) - ψ (x / (30 * k + 30 : ℕ))

private lemma psi_div_anti {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ψ (x / (b : ℝ)) ≤ ψ (x / (a : ℝ)) := by
  apply Chebyshev.psi_mono
  exact div_le_div_of_nonneg_left hx (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private lemma block30_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ block30 x k := by
  unfold block30
  have h1 := psi_div_anti hx (a := 30 * k + 1) (b := 30 * k + 6) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 7) (b := 30 * k + 10) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 11) (b := 30 * k + 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 13) (b := 30 * k + 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 17) (b := 30 * k + 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 19) (b := 30 * k + 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 23) (b := 30 * k + 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 30 * k + 29) (b := 30 * k + 30) (by omega) (by omega)
  linarith

private lemma block30_zero_ge {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ block30 x 0 := by
  unfold block30
  have h3 := psi_div_anti hx (a := 11) (b := 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 13) (b := 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 17) (b := 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 19) (b := 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 23) (b := 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 29) (b := 30) (by omega) (by omega)
  norm_num at h3 h4 h5 h6 h7 h8 ⊢
  linarith

private lemma block30_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    block30 x k ≤ ψ (x / (30 * k + 1 : ℕ)) - ψ (x / (30 * k + 30 : ℕ)) := by
  unfold block30
  have h1 := psi_div_anti hx (a := 30 * k + 6) (b := 30 * k + 7) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 10) (b := 30 * k + 11) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 12) (b := 30 * k + 13) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 15) (b := 30 * k + 17) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 18) (b := 30 * k + 19) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 20) (b := 30 * k + 23) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 24) (b := 30 * k + 29) (by omega) (by omega)
  linarith

private lemma sum_Icc_step (f : ℕ → ℝ) (a k : ℕ) :
    ∑ m ∈ Icc 1 (a + k), f m = ∑ m ∈ Icc 1 a, f m + ∑ j ∈ range k, f (a + (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ,
      show a + k + 1 = a + (k + 1) by omega]
    ring

private lemma E_sum_identity (x : ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 (30 * N), ψ (x / (m : ℝ)) -
    ∑ m ∈ Icc 1 (15 * N), ψ (x / 2 / (m : ℝ)) -
    ∑ m ∈ Icc 1 (10 * N), ψ (x / 3 / (m : ℝ)) -
    ∑ m ∈ Icc 1 (6 * N), ψ (x / 5 / (m : ℝ)) +
    ∑ m ∈ Icc 1 N, ψ (x / 30 / (m : ℝ)) =
    ∑ k ∈ range N, block30 x k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [show 30 * (N + 1) = 30 * N + 30 by omega,
      show 15 * (N + 1) = 15 * N + 15 by omega,
      show 10 * (N + 1) = 10 * N + 10 by omega,
      show 6 * (N + 1) = 6 * N + 6 by omega]
    rw [sum_Icc_step _ (30 * N) 30, sum_Icc_step _ (15 * N) 15,
      sum_Icc_step _ (10 * N) 10, sum_Icc_step _ (6 * N) 6,
      sum_Icc_step _ N 1]
    have h2 : ∀ k : ℕ, x / 2 / ((15 * N + k : ℕ) : ℝ) =
        x / ((30 * N + 2 * k : ℕ) : ℝ) := by
      intro k; rw [div_div]; congr 1; push_cast; ring
    have h3 : ∀ k : ℕ, x / 3 / ((10 * N + k : ℕ) : ℝ) =
        x / ((30 * N + 3 * k : ℕ) : ℝ) := by
      intro k; rw [div_div]; congr 1; push_cast; ring
    have h5 : ∀ k : ℕ, x / 5 / ((6 * N + k : ℕ) : ℝ) =
        x / ((30 * N + 5 * k : ℕ) : ℝ) := by
      intro k; rw [div_div]; congr 1; push_cast; ring
    have h30 : x / 30 / ((N + 1 : ℕ) : ℝ) = x / ((30 * N + 30 : ℕ) : ℝ) := by
      rw [div_div]; congr 1; push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [h2, h3, h5, h30]
    norm_num only
    unfold block30
    ring

private lemma E_eq_sum_block30 {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ 30 * N) :
    E x = ∑ k ∈ range N, block30 x k := by
  unfold E
  have h1 : ⌊x / 2⌋₊ ≤ 15 * N := by
    have : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by simpa using floor_div_nat hx 2
    omega
  have h2 : ⌊x / 3⌋₊ ≤ 10 * N := by
    have : ⌊x / 3⌋₊ = ⌊x⌋₊ / 3 := by simpa using floor_div_nat hx 3
    omega
  have h3 : ⌊x / 5⌋₊ ≤ 6 * N := by
    have : ⌊x / 5⌋₊ = ⌊x⌋₊ / 5 := by simpa using floor_div_nat hx 5
    omega
  have h4 : ⌊x / 30⌋₊ ≤ N := by
    have : ⌊x / 30⌋₊ = ⌊x⌋₊ / 30 := by simpa using floor_div_nat hx 30
    omega
  rw [T_eq_sum_psi hx hN,
    T_eq_sum_psi (by positivity) h1,
    T_eq_sum_psi (by positivity) h2,
    T_eq_sum_psi (by positivity) h3,
    T_eq_sum_psi (by positivity) h4]
  exact E_sum_identity x N

private lemma E_le_psi {x : ℝ} (hx : 0 ≤ x) : E x ≤ ψ x := by
  let N := ⌊x⌋₊ + 1
  have hN : ⌊x⌋₊ ≤ 30 * N := by omega
  rw [E_eq_sum_block30 hx hN]
  have hsum : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ range M, block30 x k ≤ ψ x - ψ (x / (30 * M : ℕ)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hpos
      · rw [Finset.sum_range_one]
        have hb := block30_le hx 0
        norm_num at hb ⊢
        linarith
      · rw [Finset.sum_range_succ]
        have hprev := ih hpos
        have hb := block30_le hx M
        have hlink := psi_div_anti hx (a := 30 * M) (b := 30 * M + 1) (by omega) (by omega)
        have h30 : (30 * (M + 1) : ℕ) = 30 * M + 30 := by omega
        rw [h30]
        linarith
  have h1 := hsum N (by omega)
  have h2 := Chebyshev.psi_nonneg (x / (30 * N : ℕ))
  linarith

private lemma psi_combo_le_E {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ E x := by
  let N := ⌊x⌋₊ + 1
  have hN : ⌊x⌋₊ ≤ 30 * N := by omega
  rw [E_eq_sum_block30 hx hN]
  have h0 : 0 ∈ range N := Finset.mem_range.mpr (by omega)
  have hge : block30 x 0 ≤ ∑ k ∈ range N, block30 x k :=
    Finset.single_le_sum (fun k _ => block30_nonneg hx k) h0
  exact (block30_zero_ge hx).trans hge

/- ### Part 2: Elementary Stirling bounds on `T(x)` and analytic bounds on `E(x)` -/

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := log_two_bounds.2
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma E_analytic_bounds {x : ℝ} (hx : 30 ≤ x) :
    Aconst * x - 5 * Real.log x ≤ E x ∧ E x ≤ Aconst * x + 5 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 := T_bounds (x := x) (by linarith)
  have h2 := T_bounds (x := x / 2) (by linarith)
  have h3 := T_bounds (x := x / 3) (by linarith)
  have h5 := T_bounds (x := x / 5) (by linarith)
  have h30 := T_bounds (x := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div hx0.ne' (by norm_num),
      show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hl2] at h2
  rw [hl3] at h3
  rw [hl5] at h5
  rw [hl30] at h30
  have hlog2 := log_two_bounds
  have hlog3 := log_three_bounds
  have hlog5 := log_five_bounds
  unfold E Aconst
  constructor <;> linarith

private lemma psi_ge_E {x : ℝ} (hx : 30 ≤ x) :
    (92127 : ℝ) / 100000 * x - 5 * Real.log x ≤ ψ x := by
  have hA := Aconst_bounds.1
  have hE := (E_analytic_bounds hx).1
  have hle := E_le_psi (x := x) (by linarith)
  nlinarith

/- ### Part 3: Bootstrap upper bound `ψ(x) ≤ 1.086 * x + 16 * √x` for all `x ≥ 0` -/

private lemma log_le_sqrt_linear {x : ℝ} (hx : 210 ≤ x) :
    10 * Real.log x ≤ 2 * Real.sqrt x + 27 := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (Real.sqrt x / 10) ≤ Real.sqrt x / 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hsq.ne' (by norm_num), Real.log_sqrt (by linarith)] at hlog
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_two_bounds.2
  have h5 := log_five_bounds.2
  linarith

private lemma psi_upper_bound_nat (n : ℕ) :
    ψ (n : ℝ) ≤ (1086 : ℝ) / 1000 * (n : ℝ) + 16 * Real.sqrt (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    by_cases hn210 : n < 210
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hle := Chebyshev.psi_le hn1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlogn : Real.log (n : ℝ) ≤ 8 * Real.log 2 := by
        have h256 : (n : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by
          have : n ≤ 256 := by omega
          exact_mod_cast this
        calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
              Real.log_le_log (by linarith) h256
          _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hsq_le : Real.sqrt (n : ℝ) ≤ 15 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by exact_mod_cast (by omega : n ≤ 225)⟩
      have hsq_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have h2 := log_two_bounds.2
      nlinarith
    · push Not at hn210
      have hx : (210 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn210
      have hcombo := psi_combo_le_E (x := (n : ℝ)) (by linarith)
      have hEhi := (E_analytic_bounds (x := (n : ℝ)) (by linarith)).2
      have hAhi := Aconst_bounds.2
      have h7 : (30 : ℝ) ≤ (n : ℝ) / 7 := by linarith
      have hpsi7 := psi_ge_E h7
      have hlog7_le : Real.log ((n : ℝ) / 7) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      have h6_lt : ⌊(n : ℝ) / 6⌋₊ < n := by
        have : ⌊(n : ℝ) / 6⌋₊ = n / 6 := by simpa using floor_div_nat (by positivity : (0 : ℝ) ≤ n) 6
        omega
      have h10_lt : ⌊(n : ℝ) / 10⌋₊ < n := by
        have : ⌊(n : ℝ) / 10⌋₊ = n / 10 := by simpa using floor_div_nat (by positivity : (0 : ℝ) ≤ n) 10
        omega
      have hih6 : ψ ((n : ℝ) / 6) ≤ (1086 : ℝ) / 1000 * ((n : ℝ) / 6) +
          16 * Real.sqrt ((n : ℝ) / 6) := by
        rw [Chebyshev.psi_eq_psi_coe_floor]
        have hstep := ih ⌊(n : ℝ) / 6⌋₊ h6_lt
        have hfl : (⌊(n : ℝ) / 6⌋₊ : ℝ) ≤ (n : ℝ) / 6 := Nat.floor_le (by positivity)
        have hsq : Real.sqrt (⌊(n : ℝ) / 6⌋₊ : ℝ) ≤ Real.sqrt ((n : ℝ) / 6) :=
          Real.sqrt_le_sqrt hfl
        linarith
      have hih10 : ψ ((n : ℝ) / 10) ≤ (1086 : ℝ) / 1000 * ((n : ℝ) / 10) +
          16 * Real.sqrt ((n : ℝ) / 10) := by
        rw [Chebyshev.psi_eq_psi_coe_floor]
        have hstep := ih ⌊(n : ℝ) / 10⌋₊ h10_lt
        have hfl : (⌊(n : ℝ) / 10⌋₊ : ℝ) ≤ (n : ℝ) / 10 := Nat.floor_le (by positivity)
        have hsq : Real.sqrt (⌊(n : ℝ) / 10⌋₊ : ℝ) ≤ Real.sqrt ((n : ℝ) / 10) :=
          Real.sqrt_le_sqrt hfl
        linarith
      have hsq6 : Real.sqrt ((n : ℝ) / 6) ≤ (41 : ℝ) / 100 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by linarith)]
        have h6ge : (100 : ℝ) / 41 ≤ Real.sqrt 6 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have hsqpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
        have hsqn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        rw [div_le_iff₀ hsqpos]
        nlinarith
      have hsq10 : Real.sqrt ((n : ℝ) / 10) ≤ (32 : ℝ) / 100 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by linarith)]
        have h10ge : (100 : ℝ) / 32 ≤ Real.sqrt 10 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have hsqpos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
        have hsqn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        rw [div_le_iff₀ hsqpos]
        nlinarith
      have hsq_ge : (14 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have hlog10 := log_le_sqrt_linear hx
      nlinarith

private lemma psi_upper_bound {x : ℝ} (hx : 0 ≤ x) :
    ψ x ≤ (1086 : ℝ) / 1000 * x + 16 * Real.sqrt x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have h1 := psi_upper_bound_nat ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hsq : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hfl
  linarith

/- ### Part 4: `θ(6 * m / 5) > θ(m)` for all `m ≥ 1150000` -/

private lemma theta_gt_large {m : ℕ} (hm : 1150000 ≤ m) :
    θ (m : ℝ) < θ ((6 : ℝ) * (m : ℝ) / 5) := by
  have hmR : (1150000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set y : ℝ := 6 * (m : ℝ) / 5 with hy_def
  have hy_ge : (1380000 : ℝ) ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hr2 : y ^ (2 : ℝ)⁻¹ = Real.sqrt y := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hr3_le : y ^ (3 : ℝ)⁻¹ ≤ Real.sqrt y / 10 := by
    have h6 : (10 : ℝ) ^ (6 : ℕ) ≤ y := by norm_num; linarith
    have hpow : (y ^ (3 : ℝ)⁻¹) ^ (6 : ℕ) ≤ (Real.sqrt y / 10) ^ (6 : ℕ) := by
      have hL : (y ^ (3 : ℝ)⁻¹) ^ (6 : ℕ) = y ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
        norm_num
      have hR : (Real.sqrt y / 10) ^ (6 : ℕ) = y ^ (3 : ℕ) / (10 : ℝ) ^ (6 : ℕ) := by
        rw [div_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hy_pos.le]
      rw [hL, hR, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ Real.sqrt y / 10 := by positivity
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) h2 hpow
  have hr5_le : y ^ (5 : ℝ)⁻¹ ≤ y ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpsi_y2 : ψ (y ^ (2 : ℝ)⁻¹) ≤ (1086 : ℝ) / 1000 * Real.sqrt y +
      16 * Real.sqrt (Real.sqrt y) := by
    rw [hr2]
    exact psi_upper_bound (Real.sqrt_nonneg y)
  have hpsi_y3 : ψ (y ^ (3 : ℝ)⁻¹) ≤ (1086 : ℝ) / 1000 * (Real.sqrt y / 10) +
      16 * Real.sqrt (Real.sqrt y / 10) := by
    calc ψ (y ^ (3 : ℝ)⁻¹) ≤ ψ (Real.sqrt y / 10) := Chebyshev.psi_mono hr3_le
      _ ≤ _ := psi_upper_bound (by positivity)
  have hpsi_y5 : ψ (y ^ (5 : ℝ)⁻¹) ≤ (1086 : ℝ) / 1000 * (Real.sqrt y / 10) +
      16 * Real.sqrt (Real.sqrt y / 10) := by
    calc ψ (y ^ (5 : ℝ)⁻¹) ≤ ψ (y ^ (3 : ℝ)⁻¹) := Chebyshev.psi_mono hr5_le
      _ ≤ _ := hpsi_y3
  have hsq_y_ge : (1174 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy_pos.le]
    norm_num; linarith
  have hsq_sq_y : Real.sqrt (Real.sqrt y) ≤ Real.sqrt y / 34 := by
    have h34 : (34 : ℝ) * 34 ≤ Real.sqrt y := by linarith
    have h1 : Real.sqrt (Real.sqrt y) * Real.sqrt (Real.sqrt y) = Real.sqrt y :=
      Real.mul_self_sqrt (Real.sqrt_nonneg y)
    have h2 : 0 ≤ Real.sqrt (Real.sqrt y) := Real.sqrt_nonneg _
    nlinarith
  have hsq_sq_y10 : Real.sqrt (Real.sqrt y / 10) ≤ Real.sqrt (Real.sqrt y) :=
    Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg y])
  have hpsi_y_lo := psi_ge_E (x := y) (by linarith)
  have hlog_y : 5 * Real.log y ≤ Real.sqrt y + 14 := by
    have := log_le_sqrt_linear (x := y) (by linarith)
    linarith
  have htheta_m_hi : θ (m : ℝ) ≤ (1086 : ℝ) / 1000 * (m : ℝ) + 16 * Real.sqrt (m : ℝ) :=
    (Chebyshev.theta_le_psi (m : ℝ)).trans (psi_upper_bound (by positivity))
  have hsq_y_le : Real.sqrt y ≤ (11 : ℝ) / 10 * Real.sqrt (m : ℝ) := by
    rw [show y = (6 / 5 : ℝ) * (m : ℝ) by rw [hy_def]; ring,
      Real.sqrt_mul (by norm_num)]
    have h65 : Real.sqrt (6 / 5 : ℝ) ≤ (11 : ℝ) / 10 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hsqm : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hsq_m_ge : (1072 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num; linarith
  have hsq_m_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  have hlin_m : (1072 : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by nlinarith
  linarith

private lemma exists_prime_of_theta_lt {m : ℕ}
    (hlt : θ (m : ℝ) < θ ((6 : ℝ) * (m : ℝ) / 5)) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p ≤ 6 * m := by
  by_contra hno
  push Not at hno
  have hle : θ ((6 : ℝ) * (m : ℝ) / 5) ≤ θ (m : ℝ) := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc, Nat.floor_natCast] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra hgt
      push Not at hgt
      have h5p : 5 * p ≤ 6 * m := by
        have hfl : (p : ℝ) ≤ 6 * (m : ℝ) / 5 :=
          (Nat.le_floor_iff (by positivity)).mp hp.1.2
        have h5R : (5 * p : ℝ) ≤ (6 * m : ℝ) := by linarith
        exact_mod_cast h5R
      have := hno p hp.2 hgt
      omega
    · intro p hp _
      simp only [mem_filter, mem_Ioc] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  linarith

/- ### Part 5: 63-prime ladder covering `25 ≤ m < 1150000` -/

private def primeLadder : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487,
   577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609,
   10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639,
   109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633,
   816743, 980081, 1176089]

private def isLadder : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (5 * b ≤ 6 * a) && isLadder (b :: t)

private lemma ladder_covers : ∀ (L : List ℕ) (lo m : ℕ),
    (∀ p ∈ L, p.Prime) →
    (match L with
      | [] => False
      | p :: rest => 5 * p ≤ 6 * lo ∧ isLadder (p :: rest) = true) →
    lo ≤ m →
    (∃ q ∈ L, m < q) →
    ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p ≤ 6 * m := by
  intro L
  induction L with
  | nil => intro _ _ _ h; exact False.elim h
  | cons p rest ih =>
    intro lo m hprime ⟨hfirst, hchain⟩ hlo hex
    by_cases hmp : m < p
    · exact ⟨p, hprime p (List.mem_cons_self ..), hmp, by omega⟩
    · push Not at hmp
      cases rest with
      | nil =>
        rcases hex with ⟨q, hq, hmq⟩
        simp only [List.mem_singleton] at hq
        omega
      | cons p' rest' =>
        simp only [isLadder, Bool.and_eq_true, decide_eq_true_eq] at hchain
        refine ih p m (fun q hq => hprime q (List.mem_cons_of_mem p hq)) hchain hmp ?_
        rcases hex with ⟨q, hq, hmq⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · exact ⟨q, hq', hmq⟩

private lemma primeLadder_primes : ∀ p ∈ primeLadder, p.Prime := by
  intro p hp
  simp only [primeLadder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

private lemma primeLadder_chain :
    5 * 29 ≤ 6 * 25 ∧ isLadder primeLadder = true := by
  decide

theorem nagura_1952 :
    ∀ m : ℕ, 25 ≤ m → ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p ≤ 6 * m := by
  intro m hm
  by_cases hbig : 1150000 ≤ m
  · exact exists_prime_of_theta_lt (theta_gt_large hbig)
  · push Not at hbig
    refine ladder_covers primeLadder 25 m primeLadder_primes primeLadder_chain hm ?_
    refine ⟨1176089, by decide, by omega⟩

end OMA.Nagura1952

private lemma small_m_check :
    ∀ m : Fin 25, ∀ k : Fin 25, ∀ n : Fin 25,
      0 < k.val → n.val + k.val ≤ m.val → m.val ≤ 5 * k.val →
        Finset.lcmInterval m.val k.val ≠ Finset.lcmInterval n.val k.val := by
  decide


namespace OMA.Hanson677

open Finset

/- Section 1: Binary-tree check of lcm(1..n) < 3^n for 1 <= n <= 4096 -/

private lemma lcmInterval_zero_succ (n : ℕ) :
    Finset.lcmInterval 0 (n + 1) = Nat.lcm (Finset.lcmInterval 0 n) (n + 1) := by
  unfold Finset.lcmInterval
  simp only [Nat.zero_add]
  have hs : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hs, Finset.lcm_insert, id_eq]
  have hlcm_eq : GCDMonoid.lcm (n + 1) ((Finset.Ioc 0 n).lcm id) =
      Nat.lcm (n + 1) ((Finset.Ioc 0 n).lcm id) :=
    Nat.dvd_antisymm
      (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
      (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
  rw [hlcm_eq, Nat.lcm_comm]

private def checkLcmTree : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, n, acc, p3 =>
    let acc' := Nat.lcm acc n
    let p3' := p3 * 3
    if acc' < p3' then some (acc', p3') else none
  | d + 1, n, acc, p3 =>
    match checkLcmTree d n acc p3 with
    | none => none
    | some (acc1, p31) => checkLcmTree d (n + 2 ^ d) acc1 p31

private lemma checkLcmTree_sound :
    ∀ d n acc p3 res,
      acc = Finset.lcmInterval 0 (n - 1) →
      p3 = 3 ^ (n - 1) →
      1 ≤ n →
      checkLcmTree d n acc p3 = some res →
      res.1 = Finset.lcmInterval 0 (n - 1 + 2 ^ d) ∧
      res.2 = 3 ^ (n - 1 + 2 ^ d) ∧
      ∀ m : ℕ, n ≤ m → m < n + 2 ^ d → Finset.lcmInterval 0 m < 3 ^ m := by
  intro d
  induction d with
  | zero =>
    intro n acc p3 res hacc hp3 hn hrun
    unfold checkLcmTree at hrun
    dsimp only at hrun
    by_cases hlt : Nat.lcm acc n < p3 * 3
    · rw [if_pos hlt] at hrun
      injection hrun with hres
      subst hres
      have h1 : n - 1 + 1 = n := by omega
      have hlcm : Nat.lcm acc n = Finset.lcmInterval 0 n := by
        rw [hacc]
        have := lcmInterval_zero_succ (n - 1)
        rw [h1] at this
        exact this.symm
      have hp3' : p3 * 3 = 3 ^ n := by
        rw [hp3, ← pow_succ, h1]
      refine ⟨?_, ?_, ?_⟩
      · simpa [h1] using hlcm
      · simpa [h1] using hp3'
      · intro m hm1 hm2
        have hmn : m = n := by omega
        subst hmn
        rwa [← hlcm, ← hp3']
    · rw [if_neg hlt] at hrun
      cases hrun
  | succ d ih =>
    intro n acc p3 res hacc hp3 hn hrun
    unfold checkLcmTree at hrun
    cases hleft : checkLcmTree d n acc p3 with
    | none => simp [hleft] at hrun
    | some mid =>
      rw [hleft] at hrun
      obtain ⟨hmid1, hmid2, hcov1⟩ := ih n acc p3 mid hacc hp3 hn hleft
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hn' : n + 2 ^ d - 1 = n - 1 + 2 ^ d := by omega
      obtain ⟨hres1, hres2, hcov2⟩ := ih (n + 2 ^ d) mid.1 mid.2 res
        (by rw [hn']; exact hmid1) (by rw [hn']; exact hmid2) (by omega) hrun
      have hpow : n - 1 + 2 ^ (d + 1) = n + 2 ^ d - 1 + 2 ^ d := by rw [pow_succ]; omega
      refine ⟨by rw [hpow]; exact hres1, by rw [hpow]; exact hres2, ?_⟩
      intro m hm1 hm2
      by_cases hlt : m < n + 2 ^ d
      · exact hcov1 m hm1 hlt
      · exact hcov2 m (by omega) (by rw [pow_succ] at hm2; omega)

private lemma lcm_small_ok : (checkLcmTree 12 1 1 1).isSome = true := by decide

private lemma lcm_lt_three_pow_le_4096 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 4096) :
    Finset.lcmInterval 0 n < 3 ^ n := by
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp lcm_small_ok
  have hacc : (1 : ℕ) = Finset.lcmInterval 0 0 := by decide
  have hp3 : (1 : ℕ) = 3 ^ 0 := rfl
  obtain ⟨_, _, hcov⟩ := checkLcmTree_sound 12 1 1 1 res hacc hp3 le_rfl hres
  exact hcov n hn1 (by omega)

/- Section 2: Sylvester sequence and Hanson's 1972 multinomial bound for n > 4096 -/

private def syl : ℕ → ℕ
  | 0 => 2
  | i + 1 => (syl i - 1) * syl i + 1

private lemma syl_succ (i : ℕ) : syl (i + 1) = (syl i - 1) * syl i + 1 := rfl

private lemma syl_ge_two : ∀ i : ℕ, 2 ≤ syl i
  | 0 => by decide
  | i + 1 => by
    have ih := syl_ge_two i
    rw [syl_succ]
    have h1 : 1 ≤ syl i - 1 := by omega
    have h2 : 1 * syl i ≤ (syl i - 1) * syl i := Nat.mul_le_mul_right (syl i) h1
    omega

private lemma syl_vals :
    syl 0 = 2 ∧ syl 1 = 3 ∧ syl 2 = 7 ∧ syl 3 = 43 ∧ syl 4 = 1807 ∧ syl 5 = 3263443 := by
  decide

private lemma syl_ge_four_pow : ∀ i : ℕ, 4 ≤ i → 4 ^ i ≤ syl i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    have h4 : syl 4 = 1807 := syl_vals.2.2.2.2.1
    rw [h4]; omega
  | succ i hi ih =>
    have h2 : 5 ≤ syl i := by
      have : 4 ^ 4 ≤ 4 ^ i := Nat.pow_le_pow_right (by decide) hi
      omega
    have hstep : 4 * syl i ≤ syl (i + 1) := by
      rw [syl_succ]
      have hsub : 4 ≤ syl i - 1 := by omega
      have := Nat.mul_le_mul_right (syl i) hsub
      omega
    calc
      4 ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ']
      _ ≤ 4 * syl i := Nat.mul_le_mul_left 4 ih
      _ ≤ syl (i + 1) := hstep

private lemma syl_rec_sum (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) = 1 - 1 / ((syl r : ℝ) - 1) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, syl]
    norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ syl r := syl_ge_two r
    have hgeR : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast hge
    have hs1 : (syl (r + 1) : ℝ) - 1 = ((syl r : ℝ) - 1) * (syl r : ℝ) := by
      have hnat : syl (r + 1) - 1 = (syl r - 1) * syl r := by
        rw [syl_succ]; omega
      have hcast : ((syl (r + 1) - 1 : ℕ) : ℝ) = ((syl r - 1 : ℕ) : ℝ) * (syl r : ℝ) := by
        exact_mod_cast hnat
      have h2' : 2 ≤ syl (r + 1) := syl_ge_two (r + 1)
      rw [Nat.cast_sub (by omega : 1 ≤ syl (r + 1)), Nat.cast_sub (by omega : 1 ≤ syl r)] at hcast
      simpa using hcast
    rw [hs1]
    have hne1 : (syl r : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (syl r : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring

private lemma syl_sum_lt_one (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) < 1 := by
  rw [syl_rec_sum]
  have hge : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast syl_ge_two r
  have hpos : (0 : ℝ) < 1 / ((syl r : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  linarith

private lemma syl_div_sum_lt {r x : ℕ} (hx : 1 ≤ x) :
    ∑ i ∈ Finset.range r, x / syl i < x := by
  have hle : ((∑ i ∈ Finset.range r, x / syl i : ℕ) : ℝ) ≤
      (x : ℝ) * ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
    have hdiv : (x / syl i) * syl i ≤ x := Nat.div_mul_le_self x (syl i)
    have hdivR : ((x / syl i : ℕ) : ℝ) * (syl i : ℝ) ≤ (x : ℝ) := by exact_mod_cast hdiv
    rw [mul_one_div, le_div_iff₀ hpos]
    exact hdivR
  have hlt : (x : ℝ) * ∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ) < (x : ℝ) := by
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    nlinarith [syl_sum_lt_one r]
  have hltR : ((∑ i ∈ Finset.range r, x / syl i : ℕ) : ℝ) < (x : ℝ) := lt_of_le_of_lt hle hlt
  exact_mod_cast hltR

private lemma prod_fac_dvd_sum_fac (r : ℕ) (k : ℕ → ℕ) :
    (∏ i ∈ Finset.range r, (k i).factorial) ∣ (∑ i ∈ Finset.range r, k i).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hch : (∑ i ∈ Finset.range r, k i).factorial * (k r).factorial ∣
        (∑ i ∈ Finset.range r, k i + k r).factorial := by
      refine ⟨(∑ i ∈ Finset.range r, k i + k r).choose (k r), ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial
        (show k r ≤ ∑ i ∈ Finset.range r, k i + k r by omega)
      rw [Nat.add_sub_cancel] at h
      linarith
    exact (Nat.mul_dvd_mul_right ih (k r).factorial).trans hch

private lemma multinomial_bound (r : ℕ) (k : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ((((∑ i ∈ Finset.range r, k i).factorial / ∏ i ∈ Finset.range r, (k i).factorial : ℕ) : ℝ)) *
      (∏ i ∈ Finset.range r, (p i) ^ (k i)) ≤
      (∑ i ∈ Finset.range r, p i) ^ (∑ i ∈ Finset.range r, k i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    set S := ∑ i ∈ Finset.range r, k i
    set P := ∏ i ∈ Finset.range r, (k i).factorial
    have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos (k i))
    have hPdvd : P ∣ S.factorial := prod_fac_dvd_sum_fac r k
    have hkrpos : 0 < (k r).factorial := Nat.factorial_pos (k r)
    have hmul_eq : ((S + k r).factorial / (P * (k r).factorial)) =
        (S + k r).choose (k r) * (S.factorial / P) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hPpos hkrpos)
      have hdiv1 : (P * (k r).factorial) ∣ (S + k r).factorial := by
        simpa [Finset.prod_range_succ, Finset.sum_range_succ, S, P] using
          prod_fac_dvd_sum_fac (r + 1) k
      rw [Nat.div_mul_cancel hdiv1]
      have hch := Nat.choose_mul_factorial_mul_factorial (show k r ≤ S + k r by omega)
      rw [Nat.add_sub_cancel] at hch
      calc
        (S + k r).factorial = (S + k r).choose (k r) * (k r).factorial * S.factorial := hch.symm
        _ = (S + k r).choose (k r) * (k r).factorial * (S.factorial / P * P) := by
          rw [Nat.div_mul_cancel hPdvd]
        _ = (S + k r).choose (k r) * (S.factorial / P) * (P * (k r).factorial) := by ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.sum_range_succ]
    change (((S + k r).factorial / (P * (k r).factorial) : ℕ) : ℝ) *
        ((∏ i ∈ Finset.range r, p i ^ k i) * p r ^ k r) ≤
        ((∑ i ∈ Finset.range r, p i) + p r) ^ (S + k r)
    rw [hmul_eq, Nat.cast_mul]
    have h1 : ((S + k r).choose (k r) : ℝ) * p r ^ k r *
        (((S.factorial / P : ℕ) : ℝ) * ∏ i ∈ Finset.range r, p i ^ k i) ≤
        ((S + k r).choose (k r) : ℝ) * p r ^ k r * (∑ i ∈ Finset.range r, p i) ^ S := by
      apply mul_le_mul_of_nonneg_left ih
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp r) _)
    have hbinom : ((S + k r).choose (k r) : ℝ) * p r ^ k r * (∑ i ∈ Finset.range r, p i) ^ S ≤
        ((∑ i ∈ Finset.range r, p i) + p r) ^ (S + k r) := by
      rw [add_comm (∑ i ∈ Finset.range r, p i) (p r), add_pow]
      have hmem : k r ∈ Finset.range (S + k r + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum
        (f := fun j => p r ^ j * (∑ i ∈ Finset.range r, p i) ^ (S + k r - j) *
          ((S + k r).choose j : ℝ))
        (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg (hp r) _)
          (pow_nonneg (Finset.sum_nonneg (fun i _ => hp i)) _)) (Nat.cast_nonneg _))
        hmem
      rw [Nat.add_sub_cancel] at hterm
      linarith
    linarith

private lemma lcm_dvd_hanson_multinomial (n r : ℕ) (hn : 1 ≤ n) :
    Finset.lcmInterval 0 n ∣ (n.factorial / ∏ i ∈ Finset.range r, (n / syl i).factorial) := by
  let k : ℕ → ℕ := fun i => n / syl i
  have hS_lt : ∑ i ∈ Finset.range r, k i < n := syl_div_sum_lt hn
  have hPdvd1 : (∏ i ∈ Finset.range r, (k i).factorial) ∣ (∑ i ∈ Finset.range r, k i).factorial :=
    prod_fac_dvd_sum_fac r k
  have hPdvd : (∏ i ∈ Finset.range r, (k i).factorial) ∣ n.factorial :=
    hPdvd1.trans (Nat.factorial_dvd_factorial hS_lt.le)
  set C := n.factorial / ∏ i ∈ Finset.range r, (k i).factorial
  have hCpos : 0 < C := by
    have hposP : 0 < ∏ i ∈ Finset.range r, (k i).factorial :=
      Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have hle : ∏ i ∈ Finset.range r, (k i).factorial ≤ n.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos n) hPdvd
    exact Nat.div_pos hle hposP
  have hLpos : 0 < Finset.lcmInterval 0 n := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 n
  rw [← Nat.factorization_le_iff_dvd hLpos.ne' hCpos.ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set s := (Finset.lcmInterval 0 n).factorization p
    by_cases hs0 : s = 0
    · rw [hs0]; exact Nat.zero_le _
    · have hs_dvd : p ^ s ∣ Finset.lcmInterval 0 n :=
        (hp.pow_dvd_iff_le_factorization hLpos.ne').mpr le_rfl
      rw [OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp] at hs_dvd
      rcases hs_dvd with h0 | ⟨j, hj, hdiv⟩
      · exact absurd h0 hs0
      · rcases Finset.mem_Ioc.mp hj with ⟨hj1, hjn⟩
        rw [Nat.zero_add] at hdiv
        have hps_le : p ^ s ≤ n := (Nat.le_of_dvd (by omega) hdiv).trans hjn
        have hCmul : C * (∏ i ∈ Finset.range r, (k i).factorial) = n.factorial :=
          Nat.div_mul_cancel hPdvd
        have hPpos : 0 < ∏ i ∈ Finset.range r, (k i).factorial :=
          Finset.prod_pos (fun i _ => Nat.factorial_pos _)
        have hfac_eq : C.factorization p +
            ∑ i ∈ Finset.range r, ((k i).factorial).factorization p = n.factorial.factorization p := by
          have h1 := congrArg (fun m => m.factorization p) hCmul
          rw [Nat.factorization_mul hCpos.ne' hPpos.ne', Finsupp.add_apply,
            Nat.factorization_prod (fun i _ => (Nat.factorial_pos (k i)).ne'),
            Finsupp.finsetSum_apply] at h1
          exact h1
        have hlog_ge : s ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hps_le
        set b := Nat.log p n + 1
        have hleg_n : n.factorial.factorization p = ∑ t ∈ Finset.Ico 1 b, n / p ^ t := by
          rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self _)]
        have hleg_k : ∀ i ∈ Finset.range r,
            ((k i).factorial).factorization p = ∑ t ∈ Finset.Ico 1 b, (n / p ^ t) / syl i := by
          intro i _
          have hki_le : k i ≤ n := Nat.div_le_self n (syl i)
          have hlog_le : Nat.log p (k i) < b :=
            lt_of_le_of_lt (Nat.log_mono_right hki_le) (Nat.lt_succ_self _)
          rw [Nat.factorization_def _ hp, padicValNat_factorial hlog_le]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          dsimp only [k]
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
        have hsum_k : ∑ i ∈ Finset.range r, ((k i).factorial).factorization p =
            ∑ t ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range r, (n / p ^ t) / syl i := by
          rw [Finset.sum_congr rfl hleg_k, Finset.sum_comm]
        have hdiff_ge : (Finset.Ico 1 b).card +
            ∑ t ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range r, (n / p ^ t) / syl i ≤
            ∑ t ∈ Finset.Ico 1 b, n / p ^ t := by
          have hcard1 : (Finset.Ico 1 b).card = ∑ _t ∈ Finset.Ico 1 b, 1 := by simp
          rw [hcard1, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro t ht
          rcases Finset.mem_Ico.mp ht with ⟨ht1, htb⟩
          have hpt_le : p ^ t ≤ n :=
            (Nat.pow_le_pow_right hp.pos (by omega : t ≤ Nat.log p n)).trans
              (Nat.pow_log_le_self p (by omega))
          have hx1 : 1 ≤ n / p ^ t := Nat.div_pos hpt_le (pow_pos hp.pos t)
          have hlt := syl_div_sum_lt (r := r) hx1
          omega
        rw [Nat.card_Ico] at hdiff_ge
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_two_le : Real.log 2 ≤ 0.6932 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he9 : (2.71828 : ℝ) ^ 9 < Real.exp 9 := by
    have hpow : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have hlog : Real.log ((2 : ℝ) ^ 13 / Real.exp 9) ≤ (2 : ℝ) ^ 13 / Real.exp 9 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hdiv : (2 : ℝ) ^ 13 / Real.exp 9 < (2 : ℝ) ^ 13 / (2.71828 : ℝ) ^ 9 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) he9
  have hnum : (2 : ℝ) ^ 13 / (2.71828 : ℝ) ^ 9 - 1 < 0.0116 := by norm_num
  push_cast at hlog
  linarith

private lemma log_three_bounds : (1.0986 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0987 := by
  have helo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hehi : Real.exp 1 < (2.718282 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he11_lo : (2.71828 : ℝ) ^ 11 < Real.exp 11 := by
    have hpow : Real.exp (11 : ℝ) = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; exact pow_lt_pow_left₀ helo (by norm_num) (by decide)
  have he11_hi : Real.exp 11 < (2.718282 : ℝ) ^ 11 := by
    have hpow : Real.exp (11 : ℝ) = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; exact pow_lt_pow_left₀ hehi (Real.exp_pos 1).le (by decide)
  constructor
  · have hlog : Real.log (Real.exp 11 / (3 : ℝ) ^ 10) ≤ Real.exp 11 / (3 : ℝ) ^ 10 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at hlog
    have hnum : (2.718282 : ℝ) ^ 11 / (3 : ℝ) ^ 10 - 1 < 0.014 := by norm_num
    push_cast at hlog
    linarith [div_lt_div_of_pos_right he11_hi (by positivity : (0 : ℝ) < (3 : ℝ) ^ 10)]
  · have hlog : Real.log ((3 : ℝ) ^ 10 / Real.exp 11) ≤ (3 : ℝ) ^ 10 / Real.exp 11 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
    have hdiv : (3 : ℝ) ^ 10 / Real.exp 11 < (3 : ℝ) ^ 10 / (2.71828 : ℝ) ^ 11 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) he11_lo
    have hnum : (3 : ℝ) ^ 10 / (2.71828 : ℝ) ^ 11 - 1 < -0.013 := by norm_num
    push_cast at hlog
    linarith

private lemma log_syl_sum_le (r : ℕ) :
    ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 1.0865 := by
  have hlog2 := log_two_le
  have hlog3 := log_three_bounds.2
  have hlog7 : Real.log 7 ≤ 1.955 := by
    have h1 : Real.log (7 / 8 : ℝ) ≤ (7 / 8 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (7 / 8 : ℝ) = Real.log 7 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  have hlog43 : Real.log 43 ≤ 3.768 := by
    have h1 : Real.log (43 / 48 : ℝ) ≤ (43 / 48 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (43 / 48 : ℝ) = Real.log 43 - Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (48 : ℝ) = 3 * 2 ^ 4 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    linarith
  have hlog1807 : Real.log 1807 ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by decide)
    linarith [show (1807 : ℝ) < (2.718 : ℝ) ^ 8 by norm_num]
  have hterm_nn : ∀ i : ℕ, 0 ≤ Real.log (syl i : ℝ) / (syl i : ℝ) := by
    intro i
    have h2 : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast syl_ge_two i
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hhead5 : ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 1.0842 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rcases syl_vals with ⟨h0, h1, h2, h3, h4, _⟩
    rw [h0, h1, h2, h3, h4]
    push_cast
    linarith
  by_cases hr5 : r ≤ 5
  · have hsub : Finset.range r ⊆ Finset.range 5 := Finset.range_mono hr5
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hterm_nn i)
    linarith
  · have hsplit : ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) =
        ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) +
        ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) := by
      have hr : r = 5 + (r - 5) := by omega
      conv_lhs => rw [hr, Finset.sum_range_add]
    rw [hsplit]
    have hlog_le_two_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x / x ≤ 2 / Real.sqrt x := by
      intro x hx
      have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        norm_num
      have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hspos
      have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      rw [div_le_div_iff₀ (by linarith) hspos]
      nlinarith
    have hstep_sq : ∀ j : ℕ, (2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ) ≤ Real.sqrt (syl (5 + j) : ℝ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hge : 5 ≤ syl (5 + j) := by
          have := syl_ge_four_pow (5 + j) (by omega)
          have : 4 ^ 3 ≤ 4 ^ (5 + j) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h4 : 4 * syl (5 + j) ≤ syl (5 + (j + 1)) := by
          rw [show 5 + (j + 1) = (5 + j) + 1 by omega]
          change 4 * syl (5 + j) ≤ (syl (5 + j) - 1) * syl (5 + j) + 1
          have hsub : 4 ≤ syl (5 + j) - 1 := by omega
          have := Nat.mul_le_mul_right (syl (5 + j)) hsub
          omega
        have h4R : 4 * (syl (5 + j) : ℝ) ≤ (syl (5 + (j + 1)) : ℝ) := by exact_mod_cast h4
        have hsq : 2 * Real.sqrt (syl (5 + j) : ℝ) ≤ Real.sqrt (syl (5 + (j + 1)) : ℝ) := by
          rw [show (2 : ℝ) * Real.sqrt (syl (5 + j) : ℝ) = Real.sqrt (4 * (syl (5 + j) : ℝ)) by
            rw [Real.sqrt_mul (by norm_num)]; norm_num]
          exact Real.sqrt_le_sqrt h4R
        calc
          (2 : ℝ) ^ (j + 1) * Real.sqrt (syl 5 : ℝ)
            = 2 * ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * Real.sqrt (syl (5 + j) : ℝ) := by linarith
          _ ≤ Real.sqrt (syl (5 + (j + 1)) : ℝ) := hsq
    have hs5_ge : (1800 : ℝ) ≤ Real.sqrt (syl 5 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), syl_vals.2.2.2.2.2]
      norm_num
    have hs5_pos : 0 < Real.sqrt (syl 5 : ℝ) := by linarith
    have htail : ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) ≤
        (4 : ℝ) / 1800 := by
      have h1 : ∑ j ∈ Finset.range (r - 5), Real.log (syl (5 + j) : ℝ) / (syl (5 + j) : ℝ) ≤
          ∑ j ∈ Finset.range (r - 5), ((2 : ℝ) / Real.sqrt (syl 5 : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have hge1 : (1 : ℝ) ≤ (syl (5 + j) : ℝ) := by exact_mod_cast (by have := syl_ge_two (5 + j); omega : 1 ≤ syl (5 + j))
        have ha := hlog_le_two_sqrt (syl (5 + j) : ℝ) hge1
        have hpos : 0 < (2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ) := by positivity
        have hb : (2 : ℝ) / Real.sqrt (syl (5 + j) : ℝ) ≤
            (2 : ℝ) / ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (hstep_sq j)
        have heq : (2 : ℝ) / ((2 : ℝ) ^ j * Real.sqrt (syl 5 : ℝ)) =
            ((2 : ℝ) / Real.sqrt (syl 5 : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
          rw [one_div_pow]; field_simp [hs5_pos.ne']
        linarith
      rw [← Finset.mul_sum] at h1
      have hgeom : ∑ j ∈ Finset.range (r - 5), ((1 / 2 : ℝ) ^ j) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r - 5) := by positivity
        have heq : ((1 / 2 : ℝ) ^ (r - 5) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (r - 5) := by ring
        linarith
      have hdiv : (4 : ℝ) / Real.sqrt (syl 5 : ℝ) ≤ (4 : ℝ) / 1800 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_ge
      have hmul : (2 : ℝ) / Real.sqrt (syl 5 : ℝ) * ∑ j ∈ Finset.range (r - 5), ((1 / 2 : ℝ) ^ j) ≤
          (4 : ℝ) / Real.sqrt (syl 5 : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_left hgeom (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs5_pos.le)
        have h4 : (2 : ℝ) / Real.sqrt (syl 5 : ℝ) * 2 = (4 : ℝ) / Real.sqrt (syl 5 : ℝ) := by ring
        linarith
      linarith
    linarith

private lemma fac_div_le_pow {n S : ℕ} (hSn : S ≤ n) :
    n.factorial / S.factorial ≤ n ^ (n - S) := by
  have hdvd : S.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hSn
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos S)
  rw [Nat.div_mul_cancel hdvd]
  obtain ⟨R, rfl⟩ : ∃ R, n = S + R := ⟨n - S, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hSn hdvd
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show S + (R + 1) = (S + R) + 1 by omega, Nat.factorial_succ, pow_succ']
    have hpow : (S + R) ^ R ≤ (S + R + 1) ^ R := Nat.pow_le_pow_left (by omega) R
    calc
      (S + R + 1) * (S + R).factorial ≤ (S + R + 1) * ((S + R) ^ R * S.factorial) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ (S + R + 1) * ((S + R + 1) ^ R * S.factorial) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (S + R + 1) * (S + R + 1) ^ R * S.factorial := by ring

private lemma hanson_rlog_lt {n r R : ℕ} (hn : 4096 < n) (hr5 : 5 ≤ r) (hR_le : R ≤ r)
    (hr_min : ∀ j < r, syl j ≤ n) :
    (R : ℝ) * Real.log (n : ℝ) < 0.0121 * (n : ℝ) := by
  by_cases hr_eq5 : r = 5
  · have hR5 : (R : ℝ) ≤ 5 := by exact_mod_cast (hr_eq5 ▸ hR_le)
    have hlog4096 : Real.log 4096 ≤ 8.32 := by
      have : (4096 : ℝ) = 2 ^ 12 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [log_two_le]
    have hn4096 : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
    set q := Real.sqrt (Real.sqrt ((n : ℝ) / 4096))
    have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
    have hq2 : q ^ 2 = Real.sqrt ((n : ℝ) / 4096) := Real.sq_sqrt (by positivity)
    have hq4 : q ^ 4 = (n : ℝ) / 4096 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((n : ℝ) / 4096)) ^ 2 := by rw [hq2]
      _ = (n : ℝ) / 4096 := Real.sq_sqrt (by positivity)
    have hlogn : Real.log (n : ℝ) ≤ 4.32 + 4 * q := by
      have hmul : (n : ℝ) = 4096 * q ^ 4 := by linarith
      rw [hmul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hqle : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
      push_cast; linarith
    have hq_le : 4.32 + 4 * q ≤ 8.32 * q ^ 4 := by
      have hq2_ge : q ≤ q ^ 2 := by nlinarith
      have hq4_ge : q ^ 2 ≤ q ^ 4 := by nlinarith [show (0 : ℝ) ≤ q ^ 2 by positivity]
      linarith
    have hlogn_lin : Real.log (n : ℝ) ≤ (8.32 / 4096) * (n : ℝ) := by linarith
    have h5 : (R : ℝ) * Real.log (n : ℝ) ≤ 5 * ((8.32 / 4096) * (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  · have hr6 : 6 ≤ r := by omega
    have hsr1 : syl (r - 1) ≤ n := hr_min (r - 1) (by omega)
    have h4pow : 4 ^ (r - 1) ≤ n := (syl_ge_four_pow (r - 1) (by omega)).trans hsr1
    have h4powR : (4 : ℝ) ^ (r - 1) ≤ (n : ℝ) := by exact_mod_cast h4pow
    have hlog_r : ((r - 1 : ℕ) : ℝ) * Real.log 4 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) h4powR
      rwa [Real.log_pow] at this
    have hlog4 : (1.3 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog2_lo : (0.65 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h20 : (Real.exp 0.65) ^ 20 < (2 : ℝ) ^ 20 := by
          rw [← Real.exp_nat_mul]
          have hmul : (20 : ℕ) * (0.65 : ℝ) = (13 : ℕ) * (1 : ℝ) := by norm_num
          rw [hmul, Real.exp_nat_mul]
          have : Real.exp 1 ^ 13 < (2.7183 : ℝ) ^ 13 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          linarith [show (2.7183 : ℝ) ^ 13 < (2 : ℝ) ^ 20 by norm_num]
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ 20 ≤ (Real.exp 0.65) ^ 20 := pow_le_pow_left₀ (by norm_num) hgt.le 20
        linarith
      push_cast; linarith
    have hr_le_log : (R : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      have hR' : (R : ℝ) ≤ ((r - 1 : ℕ) : ℝ) + 1 := by
        have : R ≤ (r - 1) + 1 := by omega
        exact_mod_cast this
      nlinarith [show (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) by positivity]
    have hn_big : (3263443 : ℝ) ≤ (n : ℝ) := by
      have : syl 5 ≤ n := hr_min 5 (by omega)
      rw [syl_vals.2.2.2.2.2] at this
      exact_mod_cast this
    set q := Real.sqrt (Real.sqrt (n : ℝ))
    have hq2 : q ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (by positivity)
    have hq4 : q ^ 4 = (n : ℝ) := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hq2]
      _ = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hq_ge : (40 : ℝ) ≤ q := by
      have : (40 : ℝ) ^ 4 ≤ q ^ 4 := by rw [hq4]; linarith
      by_contra hlt
      push Not at hlt
      have hqpos : 0 ≤ q := Real.sqrt_nonneg _
      have : q ^ 4 < (40 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hqpos (by decide)
      linarith
    have hlogn_le : Real.log (n : ℝ) ≤ 4 * q := by
      rw [← hq4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < q)
      push_cast; linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hprod_le : (R : ℝ) * Real.log (n : ℝ) ≤ (4 * q + 1) * (4 * q) := by
      have : (R : ℝ) ≤ 4 * q + 1 := by linarith
      nlinarith
    have hq_dom : (4 * q + 1) * (4 * q) < 0.0121 * q ^ 4 := by
      have hq2_ge : (1600 : ℝ) ≤ q ^ 2 := by nlinarith
      nlinarith
    rw [hq4] at hq_dom
    linarith

private lemma lcm_lt_three_pow_gt_4096 {n : ℕ} (hn : 4096 < n) :
    Finset.lcmInterval 0 n < 3 ^ n := by
  -- Choose minimal r >= 5 such that n < syl r
  have hex : ∃ r : ℕ, n < syl r := by
    refine ⟨n + 4, ?_⟩
    have h4 := syl_ge_four_pow (n + 4) (by omega)
    have hlin : ∀ m : ℕ, m < 4 ^ m := by
      intro m; induction m with | zero => decide | succ m ih => rw [pow_succ']; omega
    have := hlin (n + 4)
    omega
  classical
  set r := Nat.find hex
  have hr_gt : n < syl r := Nat.find_spec hex
  have hr_min : ∀ j < r, syl j ≤ n := fun j hj => Nat.le_of_not_lt (Nat.find_min hex hj)
  have hr5 : 5 ≤ r := by
    by_contra hlt
    have hle : r ≤ 4 := by omega
    have hsr : syl r ≤ 1807 := by
      rcases syl_vals with ⟨h0, h1, h2, h3, h4, _⟩
      interval_cases r <;> omega
    omega
  let k : ℕ → ℕ := fun i => n / syl i
  set S := ∑ i ∈ Finset.range r, k i
  set P := ∏ i ∈ Finset.range r, (k i).factorial
  have hS_lt : S < n := syl_div_sum_lt (by omega : 1 ≤ n)
  set R := n - S
  -- Bound R <= r
  have hR_le : R ≤ r := by
    have hsum_ge : (n : ℝ) * (1 - 1 / ((syl r : ℝ) - 1)) - (r : ℝ) < (S : ℝ) := by
      rw [← syl_rec_sum r, Finset.mul_sum]
      have hterm : ∑ i ∈ Finset.range r, ((n : ℝ) * (1 / (syl i : ℝ)) - 1) <
          ∑ i ∈ Finset.range r, (k i : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        intro i _
        have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
        have hmod : n < (n / syl i + 1) * syl i := by
          have := Nat.div_add_mod n (syl i)
          have := Nat.mod_lt n (by have := syl_ge_two i; omega : 0 < syl i)
          nlinarith
        have hmodR : (n : ℝ) < ((k i : ℝ) + 1) * (syl i : ℝ) := by exact_mod_cast hmod
        rw [mul_one_div, sub_lt_iff_lt_add]
        exact (div_lt_iff₀ hpos).mpr hmodR
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hterm
      push_cast [S]
      exact hterm
    have hfrac : (n : ℝ) / ((syl r : ℝ) - 1) ≤ 1 := by
      have hle : (n : ℝ) ≤ (syl r : ℝ) - 1 := by
        have : n ≤ syl r - 1 := by omega
        have h2 := syl_ge_two r
        have hcast : (n : ℝ) ≤ ((syl r - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub (by omega : 1 ≤ syl r), Nat.cast_one] at hcast
      have hpos : (0 : ℝ) < (syl r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (syl r : ℝ) := by exact_mod_cast syl_ge_two r
        linarith
      exact (div_le_one hpos).mpr hle
    have hR_real : (R : ℝ) < (r : ℝ) + 1 := by
      have hRS : (R : ℝ) = (n : ℝ) - (S : ℝ) := by
        simp only [R, Nat.cast_sub hS_lt.le]
      have hmul_sub : (n : ℝ) * (1 - 1 / ((syl r : ℝ) - 1)) =
          (n : ℝ) - (n : ℝ) / ((syl r : ℝ) - 1) := by ring
      linarith
    have hR_lt : R < r + 1 := by exact_mod_cast hR_real
    omega
  -- Upper bound on C = n! / P: C <= n^R * (S! / P) <= n^R * prod syl_i^(k_i)
  have hPdvd1 : P ∣ S.factorial := prod_fac_dvd_sum_fac r k
  have hPdvd : P ∣ n.factorial := hPdvd1.trans (Nat.factorial_dvd_factorial hS_lt.le)
  have hSdvd : S.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hS_lt.le
  set C := n.factorial / P
  have hC_factor : C = (n.factorial / S.factorial) * (S.factorial / P) := by
    have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have hSpos : 0 < S.factorial := Nat.factorial_pos S
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hSpos hPpos)
    calc
      C * (S.factorial * P) = (C * P) * S.factorial := by ring
      _ = n.factorial * S.factorial := by rw [Nat.div_mul_cancel hPdvd]
      _ = (n.factorial / S.factorial * S.factorial) * S.factorial := by rw [Nat.div_mul_cancel hSdvd]
      _ = (n.factorial / S.factorial) * (S.factorial / P * P) * S.factorial := by
        rw [Nat.div_mul_cancel hPdvd1]
      _ = (n.factorial / S.factorial) * (S.factorial / P) * (S.factorial * P) := by ring
  have hL_le_C : Finset.lcmInterval 0 n ≤ C := by
    have hCpos : 0 < C := by
      have hPpos : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos _)
      exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hPdvd) hPpos
    exact Nat.le_of_dvd hCpos (lcm_dvd_hanson_multinomial n r (by omega))
  have hmult := multinomial_bound r k (fun i => (1 : ℝ) / (syl i : ℝ))
    (fun i => div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hsum_le1 : (∑ i ∈ Finset.range r, (1 : ℝ) / (syl i : ℝ)) ^ S ≤ 1 :=
    pow_le_one₀ (Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (syl_sum_lt_one r).le
  have hprod_pos : 0 < ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) :=
    Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)) _)
  have hprod_inv : (∏ i ∈ Finset.range r, ((1 : ℝ) / (syl i : ℝ)) ^ (k i)) *
      (∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun i _ => ?_)
    have hne : (syl i : ℝ) ≠ 0 := by exact_mod_cast (by have := syl_ge_two i; omega : syl i ≠ 0)
    rw [← mul_pow, one_div_mul_cancel hne, one_pow]
  have hSP_le : ((S.factorial / P : ℕ) : ℝ) ≤ ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) := by
    have h1 := hmult.trans hsum_le1
    have h2 := mul_le_mul_of_nonneg_right h1 hprod_pos.le
    rw [mul_assoc, hprod_inv, mul_one, one_mul] at h2
    exact h2
  have hC_leR : (C : ℝ) ≤ (n : ℝ) ^ R * ∏ i ∈ Finset.range r, ((syl i : ℝ)) ^ (k i) := by
    rw [hC_factor, Nat.cast_mul]
    have hfacR : ((n.factorial / S.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ R := by
      exact_mod_cast fac_div_le_pow hS_lt.le
    exact mul_le_mul hfacR hSP_le (Nat.cast_nonneg _) (by positivity)
  -- Take log and show log C < n * log 3
  have hCposR : (0 : ℝ) < (C : ℝ) := by
    have hLpos := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 n
    exact_mod_cast lt_of_lt_of_le hLpos hL_le_C
  have hlogC : Real.log (C : ℝ) ≤ (R : ℝ) * Real.log (n : ℝ) + (n : ℝ) * 1.0865 := by
    have h1 := Real.log_le_log hCposR hC_leR
    rw [Real.log_mul (by positivity) hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun i _ => (pow_pos (by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)) _).ne')] at h1
    have hsum_k : ∑ i ∈ Finset.range r, Real.log ((syl i : ℝ) ^ (k i)) ≤
        (n : ℝ) * ∑ i ∈ Finset.range r, Real.log (syl i : ℝ) / (syl i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Real.log_pow]
      have hpos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast (by have := syl_ge_two i; omega : 0 < syl i)
      have hdiv : ((k i : ℕ) : ℝ) ≤ (n : ℝ) / (syl i : ℝ) := by
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self n (syl i)
      have hlog_nn : 0 ≤ Real.log (syl i : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := syl_ge_two i; omega : 1 ≤ syl i))
      have hmul := mul_le_mul_of_nonneg_right hdiv hlog_nn
      linarith [show (n : ℝ) / (syl i : ℝ) * Real.log (syl i : ℝ) = (n : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) by ring]
    have hsum_le := log_syl_sum_le r
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  -- Show (R : ℝ) * Real.log n < 0.0121 * n
  have hRlog_lt : (R : ℝ) * Real.log (n : ℝ) < 0.0121 * (n : ℝ) :=
    hanson_rlog_lt hn hr5 hR_le hr_min
  have hlog3 : (1.0986 : ℝ) ≤ Real.log 3 := log_three_bounds.1
  have hlog_strict : Real.log (C : ℝ) < (n : ℝ) * Real.log 3 := by nlinarith
  have hC_lt : (C : ℝ) < (3 : ℝ) ^ n := by
    rw [← Real.log_lt_log_iff hCposR (by positivity), Real.log_pow]
    exact hlog_strict
  have hC_lt_nat : C < 3 ^ n := by exact_mod_cast hC_lt
  exact lt_of_le_of_lt hL_le_C hC_lt_nat

theorem lcm_lt_three_pow {n : ℕ} (hn : 1 ≤ n) : Finset.lcmInterval 0 n < 3 ^ n := by
  by_cases h : n ≤ 4096
  · exact lcm_lt_three_pow_le_4096 hn h
  · exact lcm_lt_three_pow_gt_4096 (Nat.lt_of_not_ge h)

end OMA.Hanson677

namespace OMA.SmallN677

open Finset

private lemma h1_regime : OMA.R_Erdos677_erdos_677_R2_H2_R4.H1 := by
  intro m n k hk hmn hm5
  by_cases hm25 : 25 ≤ m
  · obtain ⟨p, hp, hmp, h56⟩ := OMA.Nagura1952.nagura_1952 m hm25
    have hpmk : p ≤ m + k := by omega
    have hdvd_m : p ^ 1 ∣ Finset.lcmInterval m k := by
      rw [OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp]
      right
      refine ⟨p - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [pow_one, show m + (p - m) = p by omega]
    intro heq
    rw [heq, OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp] at hdvd_m
    rcases hdvd_m with h0 | ⟨j, hj, hdiv⟩
    · omega
    · rcases Finset.mem_Ioc.mp hj with ⟨hj1, hjk⟩
      rw [pow_one] at hdiv
      have hle : p ≤ n + j := Nat.le_of_dvd (by omega) hdiv
      omega
  · exact small_m_check ⟨m, by omega⟩ ⟨k, by omega⟩ ⟨n, by omega⟩ (show 0 < k by omega) hmn hm5

private lemma div_add_le_add_one (m k d : ℕ) (hd : 0 < d) :
    (m + k) / d ≤ m / d + k / d + 1 := by
  have h1 := Nat.div_add_mod m d
  have h2 := Nat.div_add_mod k d
  have h3 := Nat.mod_lt m hd
  have h4 := Nat.mod_lt k hd
  have h5 : m + k < (m / d + k / d + 2) * d := by
    calc
      m + k = (d * (m / d) + m % d) + (d * (k / d) + k % d) := by rw [h1, h2]
      _ < (d * (m / d) + d) + (d * (k / d) + d) := by omega
      _ = (m / d + k / d + 2) * d := by ring
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr h5)

private lemma choose_dvd_lcmInterval (m k : ℕ) :
    (m + k).choose k ∣ Finset.lcmInterval m k := by
  have hch_pos : 0 < (m + k).choose k := Nat.choose_pos (by omega)
  have hL_pos : 0 < Finset.lcmInterval m k := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos m k
  rw [← Nat.factorization_le_iff_dvd hch_pos.ne' hL_pos.ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set b := Nat.log p (m + k) + 1
    have hmul : (m + k).choose k * k.factorial * m.factorial = (m + k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + k by omega)
      rwa [Nat.add_sub_cancel] at h
    have hfac_eq : ((m + k).choose k).factorization p + k.factorial.factorization p +
        m.factorial.factorization p = (m + k).factorial.factorization p := by
      have h1 := congrArg (fun x => x.factorization p) hmul
      rw [Nat.factorization_mul (Nat.mul_pos hch_pos (Nat.factorial_pos k)).ne'
            (Nat.factorial_pos m).ne',
          Nat.factorization_mul hch_pos.ne' (Nat.factorial_pos k).ne',
          Finsupp.add_apply, Finsupp.add_apply] at h1
      exact h1
    have hleg_mk : (m + k).factorial.factorization p = ∑ s ∈ Finset.Ico 1 b, (m + k) / p ^ s := by
      rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self _)]
    have hleg_m : m.factorial.factorization p = ∑ s ∈ Finset.Ico 1 b, m / p ^ s := by
      have hlm : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      rw [Nat.factorization_def _ hp, padicValNat_factorial hlm]
    have hleg_k : k.factorial.factorization p = ∑ s ∈ Finset.Ico 1 b, k / p ^ s := by
      have hlk : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) (Nat.lt_succ_self _)
      rw [Nat.factorization_def _ hp, padicValNat_factorial hlk]
    have hstep : ∀ s ∈ Finset.Ico 1 b,
        (m + k) / p ^ s ≤ k / p ^ s + m / p ^ s +
          (if s ≤ (Finset.lcmInterval m k).factorization p then 1 else 0) := by
      intro s hs
      have hps_pos : 0 < p ^ s := pow_pos hp.pos s
      split_ifs with hs_le
      · have := div_add_le_add_one m k (p ^ s) hps_pos
        omega
      · have hle_div : (m + k) / p ^ s ≤ m / p ^ s := by
          by_contra hgt
          push Not at hgt
          set q := m / p ^ s + 1
          have hlo : m < p ^ s * q := by
            have := Nat.lt_mul_div_succ m hps_pos
            have hmul_q : p ^ s * q = p ^ s * (m / p ^ s) + p ^ s := by simp [q, Nat.mul_add]
            omega
          have hhi : p ^ s * q ≤ m + k := by
            have hq_le : q ≤ (m + k) / p ^ s := by omega
            have := Nat.mul_le_mul_left (p ^ s) hq_le
            have hdiv := Nat.mul_div_le (m + k) (p ^ s)
            omega
          have hdvd : p ^ s ∣ Finset.lcmInterval m k := by
            rw [OMA.R_Erdos677_erdos_677_R2_H2_R4.prime_pow_dvd_lcmInterval_iff hp]
            right
            refine ⟨p ^ s * q - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [show m + (p ^ s * q - m) = p ^ s * q by omega]
            exact dvd_mul_right (p ^ s) q
          have hs_le' : s ≤ (Finset.lcmInterval m k).factorization p :=
            (hp.pow_dvd_iff_le_factorization hL_pos.ne').mp hdvd
          exact hs_le hs_le'
        rw [Nat.add_zero]
        exact hle_div.trans (Nat.le_add_left _ _)
    have hsum_le : ∑ s ∈ Finset.Ico 1 b, (m + k) / p ^ s ≤
        (∑ s ∈ Finset.Ico 1 b, k / p ^ s) + (∑ s ∈ Finset.Ico 1 b, m / p ^ s) +
          ∑ s ∈ Finset.Ico 1 b, (if s ≤ (Finset.lcmInterval m k).factorization p then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hstep
    have hind_le : ∑ s ∈ Finset.Ico 1 b,
        (if s ≤ (Finset.lcmInterval m k).factorization p then 1 else 0) ≤
        (Finset.lcmInterval m k).factorization p := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : (Finset.Ico 1 b).filter (fun s => s ≤ (Finset.lcmInterval m k).factorization p) ⊆
          Finset.Icc 1 ((Finset.lcmInterval m k).factorization p) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hs ⊢
        exact ⟨hs.1.1, hs.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    rw [hleg_mk, hleg_m, hleg_k] at hfac_eq
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma choose_six_step (k : ℕ) (hk : 2 ≤ k) :
    12 * (6 * k).choose k ≤ (6 * (k + 1)).choose (k + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 6 * k by omega)
  rw [show 6 * k - k = 5 * k by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 6 * (k + 1) by omega)
  rw [show 6 * (k + 1) - (k + 1) = 5 * k + 5 by omega] at h2
  have hf6 : (6 * (k + 1)).factorial =
      ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
        (6 * k).factorial := by
    rw [show 6 * (k + 1) = 6 * k + 6 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf5 : (5 * k + 5).factorial =
      ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)) * (5 * k).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hid : (6 * (k + 1)).choose (k + 1) *
        ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1))) =
      (6 * k).choose k *
        ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (5 * k)))
    calc
      (6 * (k + 1)).choose (k + 1) *
          ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1))) *
          (k.factorial * (5 * k).factorial)
        = (6 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) *
            (((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)) * (5 * k).factorial) := by
          ring
      _ = (6 * (k + 1)).choose (k + 1) * (k + 1).factorial * (5 * k + 5).factorial := by
          rw [← hfk, ← hf5]
      _ = (6 * (k + 1)).factorial := h2
      _ = ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            (6 * k).factorial := hf6
      _ = ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            ((6 * k).choose k * k.factorial * (5 * k).factorial) := by rw [← h1]
      _ = (6 * k).choose k *
            ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) *
            (k.factorial * (5 * k).factorial) := by ring
  have hpoly : 12 * ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1))) ≤
      (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hdiff : 2 * ((5 * (m + 2) + 5) * (5 * (m + 2) + 4) * (5 * (m + 2) + 3) *
          (5 * (m + 2) + 2) * (5 * (m + 2) + 1)) +
        (1526 * m ^ 5 + 15950 * m ^ 4 + 63670 * m ^ 3 + 118150 * m ^ 2 + 95784 * m + 21840) =
        (6 * (m + 2) + 5) * (6 * (m + 2) + 4) * (6 * (m + 2) + 3) *
          (6 * (m + 2) + 2) * (6 * (m + 2) + 1) := by ring
    have h5 : 2 * ((5 * (m + 2) + 5) * (5 * (m + 2) + 4) * (5 * (m + 2) + 3) *
          (5 * (m + 2) + 2) * (5 * (m + 2) + 1)) ≤
        (6 * (m + 2) + 5) * (6 * (m + 2) + 4) * (6 * (m + 2) + 3) *
          (6 * (m + 2) + 2) * (6 * (m + 2) + 1) := by omega
    have h6 : 6 * (m + 2) + 6 = 6 * (m + 2 + 1) := by ring
    calc
      12 * ((m + 2 + 1) * ((5 * (m + 2) + 5) * (5 * (m + 2) + 4) * (5 * (m + 2) + 3) *
            (5 * (m + 2) + 2) * (5 * (m + 2) + 1)))
        = 6 * (m + 2 + 1) * (2 * ((5 * (m + 2) + 5) * (5 * (m + 2) + 4) * (5 * (m + 2) + 3) *
            (5 * (m + 2) + 2) * (5 * (m + 2) + 1))) := by ring
      _ ≤ 6 * (m + 2 + 1) * ((6 * (m + 2) + 5) * (6 * (m + 2) + 4) * (6 * (m + 2) + 3) *
            (6 * (m + 2) + 2) * (6 * (m + 2) + 1)) := Nat.mul_le_mul_left _ h5
      _ = (6 * (m + 2) + 6) * (6 * (m + 2) + 5) * (6 * (m + 2) + 4) * (6 * (m + 2) + 3) *
            (6 * (m + 2) + 2) * (6 * (m + 2) + 1) := by rw [h6]; ring
  have hden_pos : 0 < (k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)) := by
    positivity
  apply Nat.le_of_mul_le_mul_right _ hden_pos
  calc
    12 * (6 * k).choose k *
        ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)))
      = (6 * k).choose k *
          (12 * ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)))) := by
        ring
    _ ≤ (6 * k).choose k *
          ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) :=
        Nat.mul_le_mul_left _ hpoly
    _ = (6 * (k + 1)).choose (k + 1) *
          ((k + 1) * ((5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1))) := hid.symm

private lemma choose_six_ge_twelve_pow (k : ℕ) (hk : 12 ≤ k) :
    12 ^ k ≤ (6 * k).choose k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      12 ^ (k + 1) = 12 * 12 ^ k := by rw [pow_succ']
      _ ≤ 12 * (6 * k).choose k := Nat.mul_le_mul_left 12 ih
      _ ≤ (6 * (k + 1)).choose (k + 1) := choose_six_step k (by omega)

private lemma three_pow_le_twelve_pow (k : ℕ) :
    3 ^ (9 * k / 4) ≤ 12 ^ k := by
  by_contra hgt
  push Not at hgt
  have hpow : (12 ^ k) ^ 4 < (3 ^ (9 * k / 4)) ^ 4 :=
    Nat.pow_lt_pow_left hgt (by decide)
  have h1 : (3 ^ (9 * k / 4)) ^ 4 = 3 ^ (4 * (9 * k / 4)) := by rw [← pow_mul, Nat.mul_comm]
  have h2 : 3 ^ (4 * (9 * k / 4)) ≤ 3 ^ (9 * k) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (9 * k) 4)
  have h3 : 3 ^ (9 * k) = (3 ^ 9) ^ k := by rw [pow_mul]
  have h4 : (3 ^ 9) ^ k ≤ (12 ^ 4) ^ k := Nat.pow_le_pow_left (by decide) k
  have h5 : (12 ^ 4) ^ k = (12 ^ k) ^ 4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  omega

private lemma small_k_choose_gt_lcm :
    ∀ k : Fin 12, 1 ≤ k.val → Finset.lcmInterval 0 (9 * k.val / 4) < (6 * k.val).choose k.val := by
  decide

private lemma lcm_nine_quarter_lt_choose_six (k : ℕ) (hk : 1 ≤ k) :
    Finset.lcmInterval 0 (9 * k / 4) < (6 * k).choose k := by
  by_cases h12 : 12 ≤ k
  · have h1 : Finset.lcmInterval 0 (9 * k / 4) < 3 ^ (9 * k / 4) :=
      OMA.Hanson677.lcm_lt_three_pow (by omega)
    have h2 : 3 ^ (9 * k / 4) ≤ 12 ^ k := three_pow_le_twelve_pow k
    have h3 : 12 ^ k ≤ (6 * k).choose k := choose_six_ge_twelve_pow k h12
    omega
  · exact small_k_choose_gt_lcm ⟨k, by omega⟩ hk

private lemma lcmInterval_dvd_of_subset {a b c d : ℕ} (h1 : c ≤ a) (h2 : a + b ≤ c + d) :
    Finset.lcmInterval a b ∣ Finset.lcmInterval c d := by
  unfold Finset.lcmInterval
  apply Finset.lcm_dvd
  intro x hx
  simp only [Finset.mem_Ioc] at hx
  exact Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)

end OMA.SmallN677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R4.H2 := by
  intro m n k hk hmn h4n
  by_cases hm5 : m ≤ 5 * k
  · exact OMA.SmallN677.h1_regime m n k hk hmn hm5
  · intro heq
    have hch_dvd : (m + k).choose k ∣ Finset.lcmInterval m k :=
      OMA.SmallN677.choose_dvd_lcmInterval m k
    have hLm_pos : 0 < Finset.lcmInterval m k := OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos m k
    have hch_le : (6 * k).choose k ≤ Finset.lcmInterval m k :=
      (Nat.choose_le_choose k (by omega)).trans (Nat.le_of_dvd hLm_pos hch_dvd)
    have hn_dvd : Finset.lcmInterval n k ∣ Finset.lcmInterval 0 (9 * k / 4) :=
      OMA.SmallN677.lcmInterval_dvd_of_subset (Nat.zero_le n) (by omega)
    have hL0_pos : 0 < Finset.lcmInterval 0 (9 * k / 4) :=
      OMA.R_Erdos677_erdos_677_R2_H2_R4.lcmInterval_pos 0 (9 * k / 4)
    have hLn_le : Finset.lcmInterval n k ≤ Finset.lcmInterval 0 (9 * k / 4) :=
      Nat.le_of_dvd hL0_pos hn_dvd
    have hlt := OMA.SmallN677.lcm_nine_quarter_lt_choose_six k (by omega)
    omega
