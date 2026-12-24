import OMAReductions.R_Erdos677_erdos_677_R2_H2_R4
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-
# Nagura's prime-in-interval theorem (1952)

We prove that for every natural number `m ≥ 25`, there exists a prime `p` with `m < p` and
`5 * p ≤ 6 * m`.

Following Chebyshev and Nagura (1952), we introduce `T(x) = log (⌊x⌋₊!)` and the 30-smooth
alternating combination
`E(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`.
Grouping the identity `T(x) = ∑_{m ≥ 1} ψ(x / m)` into blocks of length 30 yields both
`E(x) ≤ ψ(x)` and `ψ(x) - ψ(x/6) + ψ(x/7) - ψ(x/10) ≤ E(x)`.
Elementary Stirling bounds on `T(x)` (proved solely from `log t ≤ t - 1`) give
`A * x - 5 * log x ≤ E(x) ≤ A * x + 5 * log x` for `x ≥ 30`, where
`A = (14 * log 2 + 9 * log 3 + 5 * log 5) / 30 ∈ [0.92127, 0.92132]`.
A single strong induction on `⌊x⌋₊` (bootstrapped on `[1, 210)` directly from Mathlib's
`Chebyshev.psi_le`) yields `ψ(x) ≤ 1.086 * x + 16 * √x` for all `x ≥ 0`.
Combined with Mathlib's Costa-Pereira inequality `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`,
this gives `θ(6 * m / 5) > θ(m)` for all `m ≥ 900000`. The remaining range `25 ≤ m < 900000`
is covered by an explicit 62-prime ladder.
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
      5 ≤ k.val → n.val + k.val ≤ m.val → m.val ≤ 5 * k.val →
        Finset.lcmInterval m.val k.val ≠ Finset.lcmInterval n.val k.val := by
  decide

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R4.H1 := by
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
  · exact small_m_check ⟨m, by omega⟩ ⟨k, by omega⟩ ⟨n, by omega⟩ hk hmn hm5
