import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1
import Mathlib

/-!
# Guth–Maynard large values in zero-counting form (sub-reduction of `H4`)

`H4` of `DensityHypothesis.guth_maynard_zero_density.R1.H3.R1` (a dyadic Dirichlet polynomial with
divisor-bounded coefficients, of length `T^ν ≤ N ≤ T^{1/2+δ}`, is `≥ T^{-δ}` at `≪ T^{ε + 30(1-σ)/13}`
well-spaced points `ρ` with `σ ≤ Re ρ ≤ 1`, `T ≤ Im ρ ≤ 2T`, for `7/10 ≤ σ ≤ 4/5`) follows from
`H1` (the Guth–Maynard large values theorem, arXiv:2405.20552 Thm 1.1), `H2` (the discrete mean value
theorem) and `H3` (the divisor bound).

1. Real part removal: for `n ∈ (N, 2N]`, `n^{-β} = n^{-σ} N^{-(β-σ)} exp(-(β-σ) log(n/N))`; a Taylor
   expansion with `J ≍ log T` terms (`re_remove`) shows that some `D_j(σ + iγ)`, with coefficients
   `a_n log(n/N)^j`, is `≥ T^{-δ}/(2J)`.
2. Choose `k = ⌈(10/13)/u⌉` where `N = T^u`, so that `N^k = T^x` with `10/13 ≤ x ≤ 15/13`. The `k`-th
   power splits into `k + 1` dyadic blocks `[2^i N^k, 2^{i+1} N^k]` (`block_split`) with coefficients
   `≤ d(m)^{2k} ≤ T^{o(1)}`.
3. Pigeonhole each point to a pair `(j, i)`. On a block of length `M ≍ N^k`, if
   `x(18/5 - 4σ) ≤ 30(1-σ)/13` apply Guth–Maynard (`blockH1`), giving
   `M^{2-2σ} + M^{18/5-4σ} + T M^{12/5-4σ} ≤ T^{30(1-σ)/13 + o(1)}`; otherwise apply the mean value
   theorem (`blockMVT`), giving `M^{2-2σ} + T M^{1-2σ} ≤ T^{30(1-σ)/13 + o(1)}` (`expo`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1

open Complex

/-- Guth–Maynard large values estimate (arXiv:2405.20552, Theorem 1.1). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (T V : ℝ) (N : ℕ) (b : ℕ → ℂ) (P : Finset ℝ), 2 ≤ T → 1 ≤ N → 0 < V →
      (∀ n, ‖b n‖ ≤ 1) →
      (∀ t ∈ P, 0 ≤ t ∧ t ≤ T) →
      (∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → 1 ≤ |t - t'|) →
      (∀ t ∈ P, V ≤ ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (Complex.I * t)‖) →
      (P.card : ℝ) ≤ C * (((N : ℝ) + 2) * T) ^ ε *
        ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4)

/-- Discrete mean value theorem for Dirichlet polynomials (Montgomery–Vaughan). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2

/-- Divisor bound `d(n) ≪_ε n^ε`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ ε

lemma pow_expand (N : ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ))
    (k : ℕ) : ∃ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k)) ∧
      (∀ m, b m ≠ 0 → N ^ k ≤ m) ∧
      ∀ ρ : ℂ, (∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)) ^ k =
        ∑ m ∈ Finset.Icc 1 ((2 * N) ^ k), b m * (m : ℂ) ^ (-ρ) := by
  induction k with
  | zero =>
    refine ⟨fun m => if m = 1 then 1 else 0, fun m => ?_, fun m hm => ?_, fun ρ => ?_⟩
    · dsimp only; split_ifs <;> simp
    · simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hm
      simp [hm]
    · simp
  | succ k ih =>
    obtain ⟨b, hb, hbs, hbe⟩ := ih
    refine ⟨fun m => ∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc 1 ((2 * N) ^ k),
        if n * j = m then a n * b j else 0, fun m => ?_, fun m hm => ?_, fun ρ => ?_⟩
    · -- coefficient bound
      dsimp only
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.sum_eq_zero]
        · simp
        intro n hn
        rw [Finset.sum_eq_zero]
        intro j hj
        have : 1 ≤ n := by simp at hn; omega
        have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [if_neg]
        exact (Nat.mul_pos (by omega) (by omega)).ne'
      set d : ℝ := (ArithmeticFunction.sigma 0 m : ℝ) with hd
      have hd0 : 0 ≤ d := by positivity
      have hinner : ∀ n ∈ Finset.Ioc N (2 * N),
          ‖∑ j ∈ Finset.Icc 1 ((2 * N) ^ k), if n * j = m then a n * b j else 0‖ ≤
            if n ∣ m then d ^ (2 * k + 1) else 0 := by
        intro n hn
        have hn1 : 0 < n := by simp at hn; omega
        by_cases hnm : n ∣ m
        · obtain ⟨q, rfl⟩ := hnm
          rw [if_pos (dvd_mul_right n q)]
          have : ∀ j, (n * j = n * q) ↔ (j = q) := fun j =>
            ⟨fun h => Nat.eq_of_mul_eq_mul_left hn1 h, fun h => by rw [h]⟩
          simp_rw [this]
          rw [Finset.sum_ite_eq']
          split_ifs with hq
          · rw [norm_mul]
            have hq0 : q ≠ 0 := by rintro rfl; simp at hm0
            have h1 : (ArithmeticFunction.sigma 0 n : ℝ) ≤ d := by
              rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
              exact_mod_cast Finset.card_le_card
                (Nat.divisors_subset_of_dvd hm0 (dvd_mul_right n q))
            have h2 : (ArithmeticFunction.sigma 0 q : ℝ) ≤ d := by
              rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
              exact_mod_cast Finset.card_le_card
                (Nat.divisors_subset_of_dvd hm0 (dvd_mul_left q n))
            calc ‖a n‖ * ‖b q‖ ≤ d * d ^ (2 * k) :=
                  mul_le_mul ((ha n).trans h1) ((hb q).trans
                    (pow_le_pow_left₀ (by positivity) h2 _)) (norm_nonneg _) hd0
              _ = d ^ (2 * k + 1) := by ring
          · simp; positivity
        · rw [if_neg hnm, Finset.sum_eq_zero]
          · simp
          intro j _
          rw [if_neg]
          rintro rfl
          exact hnm (dvd_mul_right n j)
      calc ‖∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc 1 ((2 * N) ^ k),
            if n * j = m then a n * b j else 0‖
          ≤ ∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ j ∈ Finset.Icc 1 ((2 * N) ^ k), if n * j = m then a n * b j else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), if n ∣ m then d ^ (2 * k + 1) else 0 :=
            Finset.sum_le_sum hinner
        _ = ((Finset.Ioc N (2 * N)).filter (· ∣ m)).card * d ^ (2 * k + 1) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ d * d ^ (2 * k + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
            exact_mod_cast Finset.card_le_card (fun n hn => by
              simp only [Finset.mem_filter] at hn
              exact Nat.mem_divisors.mpr ⟨hn.2, hm0⟩)
        _ = d ^ (2 * (k + 1)) := by ring
    · -- support
      obtain ⟨n, hn, hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
      split_ifs at hj' with hnj
      · have hbj : b j ≠ 0 := right_ne_zero_of_mul hj'
        have h1 := hbs j hbj
        have h2 : N ≤ n := by simp at hn; omega
        rw [← hnj, pow_succ, mul_comm (N ^ k)]
        exact Nat.mul_le_mul h2 h1
      · exact absurd rfl hj'
    · -- identity
      rw [pow_succ, hbe ρ, Finset.sum_mul_sum, Finset.sum_comm]
      symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hmem : n * j ∈ Finset.Icc 1 ((2 * N) ^ (k + 1)) := by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj hn ⊢
        refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        rw [pow_succ, mul_comm n]
        exact Nat.mul_le_mul hj.2 hn.2
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos hmem]
      push_cast
      rw [Complex.natCast_mul_natCast_cpow]
      ring


lemma sum_eq_of_supp {S S' : Finset ℕ} {f : ℕ → ℂ} (h : ∀ m, f m ≠ 0 → m ∈ S ∧ m ∈ S') :
    ∑ m ∈ S, f m = ∑ m ∈ S', f m := by
  have e1 : ∑ m ∈ S ∩ S', f m = ∑ m ∈ S, f m :=
    Finset.sum_subset Finset.inter_subset_left (fun m hm hn => by
      by_contra hf; exact hn (Finset.mem_inter.mpr ⟨hm, (h m hf).2⟩))
  have e2 : ∑ m ∈ S ∩ S', f m = ∑ m ∈ S', f m :=
    Finset.sum_subset Finset.inter_subset_right (fun m hm hn => by
      by_contra hf; exact hn (Finset.mem_inter.mpr ⟨(h m hf).1, hm⟩))
  rw [← e1, e2]

/-- The `k`-th power split into `k + 1` dyadic blocks `[2^i N^k, 2^{i+1} N^k]`. -/
lemma block_split (N : ℕ) (hN : 1 ≤ N) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ)) (k : ℕ) :
    ∃ b : ℕ → ℕ → ℂ, (∀ i m, ‖b i m‖ ≤ (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k)) ∧
      (∀ i m, b i m ≠ 0 → 2 ^ i * N ^ k ≤ m ∧ m ≤ 2 * (2 ^ i * N ^ k)) ∧
      ∀ s : ℂ, (∑ n ∈ Finset.Ioc N (2 * N), c n * (n : ℂ) ^ (-s)) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.Icc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)), b i m * (m : ℂ) ^ (-s) := by
  obtain ⟨b, hb, hbs, hbe⟩ := pow_expand N c hc k
  have hNk : 0 < N ^ k := pow_pos hN k
  have hL : (2 * N) ^ k = 2 ^ k * N ^ k := mul_pow 2 N k
  refine ⟨fun i m => if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ Nat.log 2 (m / N ^ k) = i then b m
    else 0, fun i m => ?_, fun i m hm => ?_, fun s => ?_⟩
  · dsimp only; split_ifs
    · exact hb m
    · rw [norm_zero]; positivity
  · dsimp only at hm
    split_ifs at hm with h
    · obtain ⟨hm1, rfl⟩ := h
      have h1 := hbs m hm
      have hq : m / N ^ k ≠ 0 := (Nat.div_pos h1 hNk).ne'
      have e1 := Nat.pow_log_le_self 2 hq
      have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / N ^ k)
      have e3 := Nat.div_mul_le_self m (N ^ k)
      have e4 := Nat.lt_div_mul_add (a := m) hNk
      constructor
      · exact le_trans (Nat.mul_le_mul_right _ e1) e3
      · have : m / N ^ k * N ^ k + N ^ k ≤ 2 ^ (Nat.log 2 (m / N ^ k)).succ * N ^ k := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ e2
        rw [pow_succ] at this; linarith
    · exact absurd rfl hm
  · rw [hbe s]
    have hin : ∀ i, ∑ m ∈ Finset.Icc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
        (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ Nat.log 2 (m / N ^ k) = i then b m else 0) *
          (m : ℂ) ^ (-s) =
        ∑ m ∈ Finset.Icc 1 ((2 * N) ^ k),
        (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ Nat.log 2 (m / N ^ k) = i then b m else 0) *
          (m : ℂ) ^ (-s) := by
      intro i
      apply sum_eq_of_supp
      intro m hm
      have hm' : (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ Nat.log 2 (m / N ^ k) = i then b m
          else 0) ≠ 0 := left_ne_zero_of_mul hm
      have hsup := hm'
      split_ifs at hsup with h
      · obtain ⟨hm1, rfl⟩ := h
        have h1 := hbs m hsup
        have hq : m / N ^ k ≠ 0 := (Nat.div_pos h1 hNk).ne'
        have e1 := Nat.pow_log_le_self 2 hq
        have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / N ^ k)
        have e3 := Nat.div_mul_le_self m (N ^ k)
        have e4 := Nat.lt_div_mul_add (a := m) hNk
        refine ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.mul_le_mul_right _ e1) e3, ?_⟩, hm1⟩
        have : m / N ^ k * N ^ k + N ^ k ≤ 2 ^ (Nat.log 2 (m / N ^ k)).succ * N ^ k := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ e2
        rw [pow_succ] at this; linarith
      · exact absurd rfl hsup
    simp_rw [hin]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [hm, true_and, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos]
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have : m / N ^ k ≤ 2 ^ k := by
      have := Nat.div_le_div_right (c := N ^ k) (Finset.mem_Icc.mp hm).2
      rwa [hL, Nat.mul_div_cancel _ hNk] at this
    calc Nat.log 2 (m / N ^ k) ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right this
      _ = k := Nat.log_pow (by norm_num) k

lemma expo (σ x : ℝ) (h1 : 7 / 10 ≤ σ) (h2 : σ ≤ 4 / 5) (hx1 : 10 / 13 ≤ x) (hx2 : x ≤ 15 / 13) :
    x * (2 - 2 * σ) ≤ 30 / 13 * (1 - σ) ∧
    (x * (18 / 5 - 4 * σ) ≤ 30 / 13 * (1 - σ) → 1 + x * (12 / 5 - 4 * σ) ≤ 30 / 13 * (1 - σ)) ∧
    (30 / 13 * (1 - σ) < x * (18 / 5 - 4 * σ) → 1 + x * (1 - 2 * σ) ≤ 30 / 13 * (1 - σ)) := by
  refine ⟨?_, fun _ => ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 15 / 13 - x by linarith)
      (show (0 : ℝ) ≤ 2 - 2 * σ by linarith)]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ x - 10 / 13 by linarith)
      (show (0 : ℝ) ≤ 4 * σ - 12 / 5 by linarith)]
  · have hp : 0 < 18 / 5 - 4 * σ := by linarith
    have key : (18 / 5 - 4 * σ) * (30 / 13 * (1 - σ) - 1 - x * (1 - 2 * σ)) ≥ 0 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ x * (18 / 5 - 4 * σ) - 30 / 13 * (1 - σ) by linarith)
        (show (0 : ℝ) ≤ 2 * σ - 1 by linarith), sq_nonneg (σ - 43 / 60)]
    nlinarith


/-- Removing the real part: Taylor expansion of `n^{-(β - σ)}` around `n = N`. -/
lemma re_remove (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) (σ : ℝ) (hσ : 0 ≤ σ) (ρ : ℂ)
    (h1 : σ ≤ ρ.re) (h2 : ρ.re ≤ σ + 1 / 3) (J : ℕ) (hJ : 1 ≤ J) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖ ≤
      ∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ioc N (2 * N),
        (if n ∈ Finset.Ioc N (2 * N) then a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0) *
          (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ +
      2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
  set x : ℝ := ρ.re - σ with hxdef
  set s : ℂ := (σ : ℂ) + ρ.im * I with hsdef
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 / 3 := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set D : ℕ → ℂ := fun j => ∑ n ∈ Finset.Ioc N (2 * N),
        (if n ∈ Finset.Ioc N (2 * N) then a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0) *
          (n : ℂ) ^ (-s) with hDdef
  set P : ℕ → ℝ := fun n => ∑ j ∈ Finset.range J,
    (-x * Real.log ((n : ℝ) / N)) ^ j / (j.factorial : ℝ) with hPdef
  set R : ℕ → ℝ := fun n => Real.exp (-x * Real.log ((n : ℝ) / N)) - P n with hRdef
  have hLb : ∀ n ∈ Finset.Ioc N (2 * N), 0 ≤ Real.log ((n : ℝ) / N) ∧
      Real.log ((n : ℝ) / N) ≤ 0.6931471808 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hn1' : (N : ℝ) ≤ n := by exact_mod_cast hn1.le
    have hn2' : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
    constructor
    · exact Real.log_nonneg ((one_le_div hN0).mpr hn1')
    · calc Real.log ((n : ℝ) / N) ≤ Real.log 2 :=
            Real.log_le_log (div_pos (by linarith) hN0) ((div_le_iff₀ hN0).mpr hn2')
        _ ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hR : ∀ n ∈ Finset.Ioc N (2 * N), |R n| ≤ 2 * (1 / 4) ^ J := by
    intro n hn
    obtain ⟨hl0, hl1⟩ := hLb n hn
    have hy : |-x * Real.log ((n : ℝ) / N)| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hb := Real.exp_bound (hy.trans (by norm_num)) (n := J) (by omega)
    calc |R n| ≤ |-x * Real.log ((n : ℝ) / N)| ^ J * (J.succ / (J.factorial * J)) := hb
      _ ≤ (1 / 4) ^ J * 2 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          have hf : (1 : ℝ) ≤ J.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos J)
          have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
          push_cast; nlinarith
      _ = 2 * (1 / 4) ^ J := by ring
  have hpow : ∀ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-ρ) =
      (n : ℂ) ^ (-s) * ((((N : ℝ) ^ (-x) * Real.exp (-x * Real.log ((n : ℝ) / N)) : ℝ)) : ℂ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Ioc.mp hn).1; exact_mod_cast (show 0 < n by omega)
    have hreal : (N : ℝ) ^ (-x) * Real.exp (-x * Real.log ((n : ℝ) / N)) = (n : ℝ) ^ (-x) := by
      rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hn0, ← Real.exp_add,
        Real.log_div hn0.ne' hN0.ne']
      ring_nf
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [hreal, Complex.ofReal_cpow hn0.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hnc]
    congr 1
    apply Complex.ext <;> simp [hsdef, hxdef]
    ring
  have hD : ∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j =
      ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((P n : ℝ) : ℂ) := by
    simp only [hDdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [if_pos hn, hPdef]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]; ring
  have hsum : ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ) =
      (((N : ℝ) ^ (-x) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j +
        ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((R n : ℝ) : ℂ)) := by
    rw [hD, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hpow n hn]
    simp only [hRdef]
    push_cast
    ring
  have hNx : ‖(((N : ℝ) ^ (-x) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hX : ‖∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j‖ ≤
      ∑ j ∈ Finset.range J, ‖D j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have : ‖(((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0,
        Nat.abs_cast, div_le_one (by positivity)]
      calc x ^ j ≤ 1 := pow_le_one₀ hx0 (by linarith)
        _ ≤ j.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos j)
    calc _ ≤ 1 * ‖D j‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _
  have hY : ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((R n : ℝ) : ℂ)‖ ≤
      2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn0 : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hn0]
    have h1 : (n : ℝ) ^ (-s).re ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn0)
      simp [hsdef]; linarith
    have := hR n hn
    calc ‖a n‖ * (n : ℝ) ^ (-s).re * |R n| ≤ ‖a n‖ * 1 * (2 * (1 / 4) ^ J) := by gcongr
      _ = _ := by ring
  rw [hsum, norm_mul]
  calc _ ≤ 1 * (∑ j ∈ Finset.range J, ‖D j‖ + 2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hX hY)
    _ = _ := one_mul _


/-- Mean value theorem applied to one block, with `ρ = σ + iγ`. -/
lemma blockMVT (h : H2) : ∃ C : ℝ, 0 < C ∧ ∀ (T σ B thr : ℝ) (M : ℕ) (b : ℕ → ℂ) (Q : Finset ℝ),
    1 ≤ T → 1 ≤ M → 0 ≤ σ → 0 < thr → (∀ m, ‖b m‖ ≤ B) →
    (∀ m, b m ≠ 0 → M ≤ m ∧ m ≤ 2 * M) →
    (∀ γ ∈ Q, T ≤ γ ∧ γ ≤ 2 * T) → (∀ γ ∈ Q, ∀ γ' ∈ Q, γ ≠ γ' → 1 ≤ |γ - γ'|) →
    (∀ γ ∈ Q, thr ≤ ‖∑ m ∈ Finset.Icc M (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I))‖) →
    (Q.card : ℝ) ≤ C * (T + 2 * M) * Real.log (2 * M + 2) *
      (2 * M * (B ^ 2 * (M : ℝ) ^ (-2 * σ))) / thr ^ 2 := by
  obtain ⟨C, hC, hmv⟩ := h
  refine ⟨C, hC, ?_⟩
  intro T σ B thr M b Q hT hM hσ hthr hB hsupp hQ hsep hbig
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have key := hmv (2 * M) (fun m => b m * (m : ℂ) ^ (-(σ : ℂ))) T T Q hT
    (fun γ hγ => ⟨(hQ γ hγ).1, by linarith [(hQ γ hγ).2]⟩) hsep
  have hterm : ∀ γ ∈ Q, thr ^ 2 ≤
      ‖∑ m ∈ Finset.Icc 1 (2 * M), b m * (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(I * γ))‖ ^ 2 := by
    intro γ hγ
    have e1 : ∑ m ∈ Finset.Icc 1 (2 * M), b m * (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(I * γ)) =
        ∑ m ∈ Finset.Icc 1 (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : (m : ℂ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show m ≠ 0 by omega)
      rw [mul_assoc, ← Complex.cpow_add _ _ hm0]
      congr 2; ring
    have e2 : ∑ m ∈ Finset.Icc 1 (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I)) =
        ∑ m ∈ Finset.Icc M (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I)) := by
      apply sum_eq_of_supp
      intro m hm
      have := hsupp m (left_ne_zero_of_mul hm)
      exact ⟨Finset.mem_Icc.mpr ⟨le_trans hM this.1, this.2⟩, Finset.mem_Icc.mpr this⟩
    rw [e1, e2]
    exact pow_le_pow_left₀ hthr.le (hbig γ hγ) 2
  have hlow : (Q.card : ℝ) * thr ^ 2 ≤ ∑ x ∈ Q,
      ‖∑ n ∈ Finset.Icc 1 (2 * M), b n * (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(I * x))‖ ^ 2 := by
    have := Finset.card_nsmul_le_sum Q _ (thr ^ 2) hterm
    rwa [nsmul_eq_mul] at this
  have hup : ∑ n ∈ Finset.Icc 1 (2 * M), ‖b n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤
      2 * M * (B ^ 2 * (M : ℝ) ^ (-2 * σ)) := by
    have hbd : ∀ n ∈ Finset.Icc 1 (2 * M), ‖b n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤
        B ^ 2 * (M : ℝ) ^ (-2 * σ) := by
      intro n hn
      by_cases hbn : b n = 0
      · rw [hbn, zero_mul, norm_zero]; simp; positivity
      have hMn : M ≤ n := (hsupp n hbn).1
      have hn0 : 0 < n := by omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
      simp only [neg_re, ofReal_re]
      have h1 : (n : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hM0 (by exact_mod_cast hMn) (by linarith)
      have h2 : (M : ℝ) ^ (-2 * σ) = ((M : ℝ) ^ (-σ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hM0.le]; ring_nf
      rw [h2, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hB n) h1 (by positivity) hB0) 2
    calc _ ≤ (Finset.Icc 1 (2 * M)).card • (B ^ 2 * (M : ℝ) ^ (-2 * σ)) :=
          Finset.sum_le_card_nsmul _ _ _ hbd
      _ = _ := by rw [Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  rw [le_div_iff₀ (by positivity)]
  push_cast at key
  calc (Q.card : ℝ) * thr ^ 2 ≤ _ := hlow
    _ ≤ _ := key
    _ ≤ C * (T + 2 * M) * Real.log (2 * M + 2) * (2 * M * (B ^ 2 * (M : ℝ) ^ (-2 * σ))) := by
        have : 0 ≤ Real.log (2 * M + 2) := Real.log_nonneg (by linarith)
        gcongr

/-- The Guth–Maynard estimate applied to one block, with `ρ = σ + iγ`. -/
lemma blockH1 (h : H1) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (T σ B thr : ℝ) (M : ℕ) (b : ℕ → ℂ) (Q : Finset ℝ),
    2 ≤ T → 1 ≤ M → 0 ≤ σ → 0 < thr → 0 < B → (∀ m, ‖b m‖ ≤ B) →
    (∀ γ ∈ Q, T ≤ γ ∧ γ ≤ 2 * T) → (∀ γ ∈ Q, ∀ γ' ∈ Q, γ ≠ γ' → 1 ≤ |γ - γ'|) →
    (∀ γ ∈ Q, thr ≤ ‖∑ m ∈ Finset.Icc M (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I))‖) →
    (Q.card : ℝ) ≤ C * (((M : ℝ) + 2) * T) ^ η *
      ((M : ℝ) ^ (2 - 2 * σ) * (B / thr) ^ 2 + (M : ℝ) ^ (18 / 5 - 4 * σ) * (B / thr) ^ 4 +
        T * (M : ℝ) ^ (12 / 5 - 4 * σ) * (B / thr) ^ 4) := by
  obtain ⟨C, hC, h1⟩ := h η hη
  refine ⟨C, hC, ?_⟩
  intro T σ B thr M b Q hT hM hσ hthr hB0 hB hQ hsep hbig
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hT0 : 0 < T := by linarith
  set Mσ : ℝ := (M : ℝ) ^ σ with hMσ
  have hMσ0 : 0 < Mσ := Real.rpow_pos_of_pos hM0 σ
  set V : ℝ := thr * Mσ / B with hVdef
  have hV0 : 0 < V := by positivity
  set e : ℕ → ℂ := fun m => if M ≤ m then b m * (((Mσ / B : ℝ)) : ℂ) * (m : ℂ) ^ (-(σ : ℂ)) *
    (m : ℂ) ^ (-(2 * T * I)) else 0 with hedef
  have he : ∀ m, ‖e m‖ ≤ 1 := by
    intro m
    simp only [hedef]
    split_ifs with hm
    · have hm0 : 0 < m := by omega
      have h0 : ‖(m : ℂ) ^ (-(2 * T * I))‖ = 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hm0]; simp
      rw [norm_mul, norm_mul, norm_mul, h0, Complex.norm_natCast_cpow_of_pos hm0,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [neg_re, ofReal_re]
      have hmM : Mσ * (m : ℝ) ^ (-σ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), hMσ, ← div_eq_mul_inv,
          div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast hm0) σ)]
        exact Real.rpow_le_rpow hM0.le (by exact_mod_cast hm) hσ
      calc ‖b m‖ * (Mσ / B) * (m : ℝ) ^ (-σ) * 1 = (‖b m‖ / B) * (Mσ * (m : ℝ) ^ (-σ)) := by
            ring
        _ ≤ 1 * 1 := mul_le_mul ((div_le_one hB0).mpr (hB m)) hmM (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · simp
  have hiden : ∀ γ : ℝ, ∑ m ∈ Finset.Icc M (2 * M), e m * (m : ℂ) ^ (I * ((2 * T - γ : ℝ) : ℂ)) =
      ((Mσ / B : ℝ) : ℂ) * ∑ m ∈ Finset.Icc M (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I)) := by
    intro γ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hMm := (Finset.mem_Icc.mp hm).1
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp only [hedef, if_pos hMm]
    rw [mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hm0, ← Complex.cpow_add _ _ hm0]
    have : -(σ : ℂ) + (-(2 * T * I) + I * ((2 * T - γ : ℝ) : ℂ)) = -((σ : ℂ) + γ * I) := by
      push_cast; ring
    rw [this]; ring
  set P' : Finset ℝ := Q.image (fun γ => 2 * T - γ) with hP'
  have hcard : P'.card = Q.card :=
    Finset.card_image_of_injective Q (fun a b hab => by simpa using hab)
  have hc := h1 T V M e P' hT hM hV0 he
    (by
      rw [hP', Finset.forall_mem_image]
      intro γ hγ; constructor <;> linarith [hQ γ hγ])
    (by
      rw [hP', Finset.forall_mem_image]
      intro γ hγ
      rw [Finset.forall_mem_image]
      intro γ' hγ' hne
      have hne' : γ ≠ γ' := fun h => hne (by rw [h])
      have := hsep γ hγ γ' hγ' hne'
      rw [abs_sub_comm] at this
      calc (1 : ℝ) ≤ |γ' - γ| := this
        _ = |2 * T - γ - (2 * T - γ')| := by ring_nf)
    (by
      rw [hP', Finset.forall_mem_image]
      intro γ hγ
      rw [hiden γ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hVdef]
      calc thr * Mσ / B = Mσ / B * thr := by ring
        _ ≤ _ := by gcongr; exact hbig γ hγ)
  rw [hcard] at hc
  have e2 : (M : ℝ) ^ (2 - 2 * σ) = (M : ℝ) ^ 2 / Mσ ^ 2 := by
    rw [show (2 : ℝ) - 2 * σ = ((2 : ℕ) : ℝ) - σ * (2 : ℕ) by push_cast; ring, Real.rpow_sub hM0,
      Real.rpow_natCast, Real.rpow_mul_natCast hM0.le]
  have e18 : (M : ℝ) ^ (18 / 5 - 4 * σ) = (M : ℝ) ^ (18 / 5 : ℝ) / Mσ ^ 4 := by
    rw [show (18 / 5 : ℝ) - 4 * σ = 18 / 5 - σ * (4 : ℕ) by push_cast; ring, Real.rpow_sub hM0,
      Real.rpow_mul_natCast hM0.le]
  have e12 : (M : ℝ) ^ (12 / 5 - 4 * σ) = (M : ℝ) ^ (12 / 5 : ℝ) / Mσ ^ 4 := by
    rw [show (12 / 5 : ℝ) - 4 * σ = 12 / 5 - σ * (4 : ℕ) by push_cast; ring, Real.rpow_sub hM0,
      Real.rpow_mul_natCast hM0.le]
  calc (Q.card : ℝ) ≤ _ := hc
    _ = _ := by rw [e2, e18, e12, hVdef]; field_simp


lemma Mpow_pos (T x M e : ℝ) (K : ℕ) (hT : 1 ≤ T) (hlo : T ^ x ≤ M) (hhi : M ≤ 2 ^ K * T ^ x)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) : M ^ e ≤ 16 ^ K * T ^ (x * e) := by
  have hT0 : 0 < T := by linarith
  have hTx : 0 < T ^ x := Real.rpow_pos_of_pos hT0 x
  calc M ^ e ≤ (2 ^ K * T ^ x) ^ e := Real.rpow_le_rpow (hTx.le.trans hlo) hhi he0
    _ = ((2 : ℝ) ^ K) ^ e * T ^ (x * e) := by
        rw [Real.mul_rpow (by positivity) hTx.le, ← Real.rpow_mul hT0.le]
    _ ≤ ((2 : ℝ) ^ K) ^ (4 : ℝ) * T ^ (x * e) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) he4) (by positivity)
    _ = 16 ^ K * T ^ (x * e) := by
        rw [show ((2 : ℝ) ^ K) ^ (4 : ℝ) = 16 ^ K by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
            mul_comm, pow_mul]
          norm_num]

lemma Mpow_neg (T x M e : ℝ) (hT : 0 < T) (hlo : T ^ x ≤ M) (he : e ≤ 0) :
    M ^ e ≤ T ^ (x * e) := by
  rw [Real.rpow_mul hT.le]
  exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT x) hlo he


set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1.H4 := by
  intro hH1 hH2 hH3 ε hε ν hν
  set K : ℕ := ⌈1 / ν⌉₊ + 2 with hKdef
  have hK2 : 2 ≤ K := by omega
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  set η : ℝ := min ε 1 / (100 * K) with hηdef
  have hmin0 : 0 < min ε 1 := lt_min hε one_pos
  have hη : 0 < η := by positivity
  have hηε : 100 * K * η ≤ ε := by
    rw [hηdef, mul_div_cancel₀ _ (by positivity)]; exact min_le_left _ _
  have hη1 : η ≤ 1 / 100 := by
    rw [hηdef, div_le_iff₀ (by positivity)]; nlinarith [min_le_right ε 1]
  obtain ⟨C3', hC3', h3'⟩ := hH3 (η / (K : ℝ) ^ 2) (by positivity)
  set C3 : ℝ := max C3' 1 with hC3def
  have hC3 : 1 ≤ C3 := le_max_right _ _
  have h3 : ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.sigma 0 n : ℝ) ≤ C3 * (n : ℝ) ^ (η / (K : ℝ) ^ 2) := fun n hn =>
    (h3' n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨C1, hC1, hb1⟩ := blockH1 hH1 (η / K) (by positivity)
  obtain ⟨C2, hC2, hb2⟩ := blockMVT hH2
  set CJ : ℝ := 3 / η + 8 with hCJdef
  have hCJ : 1 ≤ CJ := by have : 0 < 3 / η := by positivity
                          linarith
  set Λc : ℝ := C3 ^ (2 * K) * ((K + 1) * (2 * CJ) ^ K) with hΛcdef
  have hΛc : 1 ≤ Λc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC3)
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
  set E : ℝ := C1 * 3 * 16 ^ K * Λc ^ 4 + C2 * (5 * K / η) * 6 * 16 ^ K * Λc ^ 2 with hEdef
  have hE : 0 < E := by positivity
  refine ⟨η, CJ * (K + 1) * E, hη, by positivity, ?_⟩
  intro σ T N a P hσ1 hσ2 hT hN1 hN2 ha hP hsep hbig
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set W : ℝ := T ^ η with hWdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hT1 hη.le
  have hW0 : 0 < W := by linarith
  have hTη : T ^ (-η) = 1 / W := by rw [Real.rpow_neg hT0.le, one_div]
  have hN1' : (1 : ℝ) ≤ N := le_trans (Real.one_le_rpow hT1 hν.le) hN1
  have hN : 1 ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by linarith
  -- `N = T^u`
  set u : ℝ := Real.log N / Real.log T with hudef
  have hu : T ^ u = (N : ℝ) := by
    rw [Real.rpow_def_of_pos hT0, hudef, mul_div_cancel₀ _ hlogT.ne', Real.exp_log hN0]
  have huν : ν ≤ u := by
    rw [hudef, le_div_iff₀ hlogT]
    have := Real.log_le_log (by positivity) hN1
    rwa [Real.log_rpow hT0] at this
  have hu0 : 0 < u := lt_of_lt_of_le hν huν
  have huup : u ≤ 1 / 2 + η := by
    rw [hudef, div_le_iff₀ hlogT]
    have := Real.log_le_log hN0 hN2
    rwa [Real.log_rpow hT0] at this
  -- the power `k`, with `10/13 ≤ k u ≤ 15/13`
  set k : ℕ := ⌈(10 / 13) / u⌉₊ with hkdef
  have hkge : (10 / 13) / u ≤ k := Nat.le_ceil _
  have hklt : (k : ℝ) < (10 / 13) / u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkK : k ≤ K := by
    have : k ≤ ⌈1 / ν⌉₊ := Nat.ceil_mono (by
      calc (10 / 13) / u ≤ 1 / u := by gcongr; norm_num
        _ ≤ 1 / ν := one_div_le_one_div_of_le hν huν)
    omega
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  set x : ℝ := k * u with hxdef
  have hx1 : 10 / 13 ≤ x := by rw [hxdef]; rwa [div_le_iff₀ hu0] at hkge
  have hx2 : x ≤ 15 / 13 := by
    rcases le_or_gt k 2 with hk2 | hk2
    · have : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      rw [hxdef]; nlinarith
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk2
      have h' : ((k : ℝ) - 1) * u < 10 / 13 := by
        have := (lt_div_iff₀ hu0).mp (show (k : ℝ) - 1 < (10 / 13) / u by linarith)
        linarith
      rw [hxdef]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ k - 3 by linarith) hu0.le]
  have hNk : (N : ℝ) ^ k = T ^ x := by
    rw [← hu, ← Real.rpow_mul_natCast hT0.le, hxdef]; ring_nf
  -- the Taylor length `J`
  set J : ℕ := ⌈3 * Real.log T⌉₊ + 7 with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJb : (J : ℝ) ≤ CJ * W := by
    have h1 : (J : ℝ) ≤ 3 * Real.log T + 8 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log T by positivity)
      rw [hJdef]; push_cast; linarith
    have h2 : Real.log T ≤ W / η := Real.log_le_rpow_div hT0.le hη
    have h3 : 3 * (W / η) = 3 / η * W := by ring
    rw [hCJdef]; nlinarith
  have htail : 2 * (1 / 4 : ℝ) ^ J * (N * (2 * N)) ≤ T ^ (-η) / 2 := by
    have h4 : 8 * T ^ 3 ≤ (4 : ℝ) ^ J := by
      have e1 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      have e2 : Real.exp (J : ℝ) ≤ 4 ^ J := by
        rw [show (J : ℝ) = J * 1 by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le e1 J
      have e3 : 3 * Real.log T + 7 ≤ (J : ℝ) := by
        have := Nat.le_ceil (3 * Real.log T)
        rw [hJdef]; push_cast; linarith
      have e4 : Real.exp (3 * Real.log T + 7) = T ^ 3 * Real.exp 7 := by
        rw [Real.exp_add, show (3 : ℝ) * Real.log T = ((3 : ℕ) : ℝ) * Real.log T by norm_num,
          Real.exp_nat_mul, Real.exp_log hT0]
      have e5 : 8 ≤ Real.exp 7 := by have := Real.add_one_le_exp (7 : ℝ); linarith
      calc 8 * T ^ 3 ≤ T ^ 3 * Real.exp 7 := by nlinarith [pow_pos hT0 3]
        _ = Real.exp (3 * Real.log T + 7) := e4.symm
        _ ≤ Real.exp J := Real.exp_le_exp.mpr e3
        _ ≤ 4 ^ J := e2
    have hT1' : 1 / T ≤ T ^ (-η) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hNT : (N : ℝ) ≤ T := hN2.trans (by
      calc T ^ (1 / 2 + η) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        _ = T := Real.rpow_one T)
    rw [one_div_pow]
    have h4pos : (0 : ℝ) < 4 ^ J := by positivity
    calc 2 * (1 / 4 ^ J) * (N * (2 * N)) = 4 * (N : ℝ) ^ 2 / 4 ^ J := by ring
      _ ≤ 4 * T ^ 2 / (8 * T ^ 3) := by
          apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) h4
      _ = 1 / T / 2 := by field_simp; ring
      _ ≤ T ^ (-η) / 2 := by linarith
  -- the coefficients `a_n (log (n/N))^j`
  set c : ℕ → ℕ → ℂ := fun j n => if n ∈ Finset.Ioc N (2 * N) then
    a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0 with hcdef
  have hc : ∀ j n, ‖c j n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
    intro j n
    simp only [hcdef]
    split_ifs with hn
    · obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      have hn1' : (N : ℝ) ≤ n := by exact_mod_cast hn1.le
      have hn2' : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
      have hl0 : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg ((one_le_div hN0).mpr hn1')
      have hl1 : Real.log ((n : ℝ) / N) ≤ 1 := by
        calc _ ≤ Real.log 2 :=
              Real.log_le_log (div_pos (by linarith) hN0) ((div_le_iff₀ hN0).mpr hn2')
          _ ≤ 1 := by have := Real.log_two_lt_d9; linarith
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      calc ‖a n‖ * Real.log ((n : ℝ) / N) ^ j ≤ ‖a n‖ * 1 := by
            gcongr; exact pow_le_one₀ hl0 hl1
        _ ≤ _ := by rw [mul_one]; exact ha n
    · rw [norm_zero]; positivity
  -- one good `j` per point
  have hpt : ∀ ρ ∈ P, ∃ j ∈ Finset.range J, 1 / (2 * J * W) ≤
      ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
    intro ρ hρ
    obtain ⟨hr1, hr2, -, -⟩ := hP ρ hρ
    have hrem := re_remove N hN a σ (by linarith) ρ hr1 (by linarith) J hJ1
    have hsa : ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ≤ N * (2 * N) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), (2 * N : ℝ) := Finset.sum_le_sum (fun n hn => by
            have hn2 := (Finset.mem_Ioc.mp hn).2
            calc ‖a n‖ ≤ _ := ha n
              _ ≤ (n : ℝ) := by
                  rw [ArithmeticFunction.sigma_zero_apply]
                  exact_mod_cast Nat.card_divisors_le_self n
              _ ≤ 2 * N := by exact_mod_cast hn2)
        _ = _ := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * N - N = N by omega]
    have hsum : T ^ (-η) / 2 ≤ ∑ j ∈ Finset.range J,
        ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      have := hbig ρ hρ
      have h2 : 2 * (1 / 4 : ℝ) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ≤ T ^ (-η) / 2 :=
        (mul_le_mul_of_nonneg_left hsa (by positivity)).trans htail
      simp only [hcdef]; linarith
    have hne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    apply Finset.exists_le_of_sum_le hne
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * (1 / (2 * J * W)) = T ^ (-η) / 2 := by rw [hTη]; field_simp
      _ ≤ _ := hsum
  -- powers and blocks
  have hbsp := fun j => block_split N hN (c j) (hc j) k
  choose b hbB hbS hbE using hbsp
  set τ : ℝ := 1 / (2 * J * W) with hτdef
  have hτ0 : 0 < τ := by positivity
  have h2JW : 1 ≤ 2 * J * W := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    nlinarith
  have hτ1 : τ ≤ 1 := by rw [hτdef, div_le_one (by positivity)]; exact h2JW
  set thr : ℝ := τ ^ k / (k + 1) with hthrdef
  have hthr0 : 0 < thr := by positivity
  have hpt2 : ∀ ρ ∈ P, ∃ p ∈ Finset.range J ×ˢ Finset.range (k + 1), thr ≤
      ‖∑ m ∈ Finset.Icc (2 ^ p.2 * N ^ k) (2 * (2 ^ p.2 * N ^ k)),
        b p.1 p.2 m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
    intro ρ hρ
    obtain ⟨j, hj, hjb⟩ := hpt ρ hρ
    have hpow : τ ^ k ≤ ∑ i ∈ Finset.range (k + 1),
        ‖∑ m ∈ Finset.Icc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
          b j i m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      calc τ ^ k ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ ^ k :=
            pow_le_pow_left₀ hτ0.le hjb k
        _ = ‖(∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))) ^ k‖ :=
            (norm_pow _ _).symm
        _ ≤ _ := by rw [hbE j]; exact norm_sum_le _ _
    have hne : (Finset.range (k + 1)).Nonempty := ⟨0, by simp⟩
    have hsum' : ∑ _i ∈ Finset.range (k + 1), thr ≤ ∑ i ∈ Finset.range (k + 1),
        ‖∑ m ∈ Finset.Icc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
          b j i m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hthrdef]
      have e : ((k + 1 : ℕ) : ℝ) * (τ ^ k / (k + 1)) = τ ^ k := by
        push_cast; field_simp
      rw [e]; exact hpow
    obtain ⟨i, hi, hib⟩ := Finset.exists_le_of_sum_le hne hsum'
    exact ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, hib⟩
  choose! f hfS hf using hpt2
  -- the coefficient bound `B`
  set B : ℝ := C3 ^ (2 * K) * W ^ 6 with hBdef
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC3) (one_le_pow₀ hW1)
  have hdB : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ T ^ (3 * K) →
      (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k) ≤ B := by
    intro m hm1 hmT
    set w : ℝ := T ^ (3 * η / K) with hwdef
    have hw1 : 1 ≤ w := Real.one_le_rpow hT1 (by positivity)
    have hdm : (ArithmeticFunction.sigma 0 m : ℝ) ≤ C3 * w := by
      refine (h3 m hm1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      calc (m : ℝ) ^ (η / (K : ℝ) ^ 2) ≤ (T ^ (3 * K)) ^ (η / (K : ℝ) ^ 2) :=
            Real.rpow_le_rpow (by positivity) hmT (by positivity)
        _ = w := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, hwdef]
            congr 1; push_cast; field_simp
    calc (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k) ≤ (C3 * w) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hdm _
      _ ≤ (C3 * w) ^ (2 * K) :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC3 hw1) (by omega)
      _ = B := by
          rw [mul_pow, hBdef, hwdef, hWdef, ← Real.rpow_mul_natCast hT0.le,
            ← Real.rpow_mul_natCast hT0.le]
          congr 2; push_cast; field_simp; ring
  -- the threshold
  have hthr_inv : 1 / thr ≤ (K + 1) * (2 * CJ) ^ K * W ^ (2 * K) := by
    have e : 1 / thr = (k + 1) * (2 * J * W) ^ k := by rw [hthrdef, hτdef, one_div_pow]; field_simp
    rw [e]
    calc ((k : ℝ) + 1) * (2 * J * W) ^ k ≤ (K + 1) * (2 * J * W) ^ K := by
          gcongr
      _ ≤ (K + 1) * (2 * (CJ * W) * W) ^ K := by gcongr
      _ = _ := by
          rw [show 2 * (CJ * W) * W = (2 * CJ) * W ^ 2 by ring, mul_pow, ← pow_mul]; ring
  set Λ₀ : ℝ := Λc * W ^ (2 * K + 6) with hΛ₀def
  have hΛ : B / thr ≤ Λ₀ := by
    rw [div_eq_mul_one_div]
    calc B * (1 / thr) ≤ B * ((K + 1) * (2 * CJ) ^ K * W ^ (2 * K)) := by gcongr
      _ = Λ₀ := by rw [hBdef, hΛ₀def, hΛcdef]; ring
  have hthr1 : thr ≤ 1 := by
    rw [hthrdef, div_le_one (by positivity)]
    calc τ ^ k ≤ 1 := pow_le_one₀ hτ0.le hτ1
      _ ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hΛ1 : 1 ≤ B / thr := by rw [le_div_iff₀ hthr0]; linarith
  have hΛ0 : 0 ≤ B / thr := by linarith
  -- the bound for each fibre
  set A : ℝ := 30 / 13 * (1 - σ) with hAdef
  set Bnd : ℝ := E * W ^ (8 * K + 29) * T ^ A with hBnddef
  have hσ0 : 0 ≤ σ := by linarith
  obtain ⟨ex1, ex2, ex3⟩ := expo σ x hσ1 hσ2 hx1 hx2
  have hTA : ∀ y, y ≤ A → T ^ y ≤ T ^ A := fun y hy => Real.rpow_le_rpow_of_exponent_le hT1 hy
  have h16 : (1 : ℝ) ≤ 16 ^ K := one_le_pow₀ (by norm_num)
  have hTA0 : 0 < T ^ A := Real.rpow_pos_of_pos hT0 A
  have hTx2 : T ^ x ≤ T ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hTK : (2 : ℝ) ^ K ≤ T ^ K := pow_le_pow_left₀ (by norm_num) hT K
  have hfib : ∀ p ∈ Finset.range J ×ˢ Finset.range (k + 1),
      ((P.filter (fun ρ => f ρ = p)).card : ℝ) ≤ Bnd := by
    intro p hp
    obtain ⟨-, hpi⟩ := Finset.mem_product.mp hp
    set F := P.filter (fun ρ => f ρ = p) with hFdef
    set Q : Finset ℝ := F.image Complex.im with hQdef
    have hFP : ∀ ρ ∈ F, ρ ∈ P := fun ρ hρ => (Finset.mem_filter.mp hρ).1
    have hQcard : Q.card = F.card := by
      apply Finset.card_image_of_injOn
      intro ρ hρ ρ' hρ' heq
      by_contra hne
      have := hsep ρ (hFP ρ hρ) ρ' (hFP ρ' hρ') hne
      have heq' : ρ.im = ρ'.im := heq
      rw [heq', sub_self, abs_zero] at this; linarith
    set M : ℕ := 2 ^ p.2 * N ^ k with hMdef
    have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hN k)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have hi : p.2 ≤ k := by have := Finset.mem_range.mp hpi; omega
    have hMlo : T ^ x ≤ (M : ℝ) := by
      rw [hMdef]; push_cast; rw [hNk]
      have : (1 : ℝ) ≤ 2 ^ p.2 := one_le_pow₀ (by norm_num)
      nlinarith [Real.rpow_pos_of_pos hT0 x]
    have hMhi : (M : ℝ) ≤ 2 ^ K * T ^ x := by
      rw [hMdef]; push_cast; rw [hNk]
      gcongr
      · norm_num
      · exact hi.trans hkK
    have hMleT : (M : ℝ) ≤ T ^ K * T ^ 2 :=
      hMhi.trans (mul_le_mul hTK hTx2 (by positivity) (by positivity))
    have hM2T : ((M : ℝ) + 2) * T ≤ T ^ (5 * K) := by
      have hTK1 : (1 : ℝ) ≤ T ^ K := one_le_pow₀ hT1
      have hT2 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ hT1
      calc ((M : ℝ) + 2) * T ≤ (T ^ K * T ^ 2 + T ^ K * T ^ 2) * T := by
            gcongr; nlinarith
        _ = 2 * T ^ (K + 3) := by ring
        _ ≤ T ^ (K + 4) := by rw [pow_succ T (K + 3)]; nlinarith [pow_pos hT0 (K + 3)]
        _ ≤ T ^ (5 * K) := pow_le_pow_right₀ hT1 (by omega)
    have hbB' : ∀ m, ‖b p.1 p.2 m‖ ≤ B := by
      intro m
      by_cases hbm : b p.1 p.2 m = 0
      · rw [hbm, norm_zero]; linarith
      obtain ⟨hm1, hm2⟩ := hbS p.1 p.2 m hbm
      have hm1' : 1 ≤ m := le_trans hM1 hm1
      have hmT : (m : ℝ) ≤ T ^ (3 * K) := by
        have : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm2
        calc (m : ℝ) ≤ 2 * M := this
          _ ≤ T * (T ^ K * T ^ 2) := by gcongr
          _ = T ^ (K + 3) := by ring
          _ ≤ T ^ (3 * K) := pow_le_pow_right₀ hT1 (by omega)
      exact (hbB p.1 p.2 m).trans (hdB m hm1' hmT)
    have hQ1 : ∀ γ ∈ Q, T ≤ γ ∧ γ ≤ 2 * T := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      have := hP ρ (hFP ρ hρ)
      exact ⟨this.2.2.1, this.2.2.2⟩
    have hQ2 : ∀ γ ∈ Q, ∀ γ' ∈ Q, γ ≠ γ' → 1 ≤ |γ - γ'| := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      rw [Finset.forall_mem_image]
      intro ρ' hρ' hne
      exact hsep ρ (hFP ρ hρ) ρ' (hFP ρ' hρ') (fun h => hne (by rw [h]))
    have hQ3 : ∀ γ ∈ Q, thr ≤ ‖∑ m ∈ Finset.Icc M (2 * M),
        b p.1 p.2 m * (m : ℂ) ^ (-((σ : ℂ) + γ * I))‖ := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      have hfp : f ρ = p := (Finset.mem_filter.mp hρ).2
      have := hf ρ (hFP ρ hρ)
      rw [hfp] at this
      exact this
    rw [← hQcard]
    have hMp : ∀ e : ℝ, 0 ≤ e → e ≤ 4 → (M : ℝ) ^ e ≤ 16 ^ K * T ^ (x * e) :=
      fun e h0 h4 => Mpow_pos T x M e K hT1 hMlo hMhi h0 h4
    have hMn : ∀ e : ℝ, e ≤ 0 → (M : ℝ) ^ e ≤ T ^ (x * e) :=
      fun e he => Mpow_neg T x M e hT0 hMlo he
    have t2 : (M : ℝ) ^ (2 - 2 * σ) ≤ 16 ^ K * T ^ A :=
      (hMp _ (by linarith) (by linarith)).trans (by gcongr)
    rcases le_or_gt (x * (18 / 5 - 4 * σ)) A with hcase | hcase
    · -- Guth–Maynard
      have hc := hb1 T σ B thr M (b p.1 p.2) Q hT hM1 hσ0 hthr0 (by linarith) hbB' hQ1 hQ2 hQ3
      have hfac : (((M : ℝ) + 2) * T) ^ (η / K) ≤ W ^ 5 := by
        calc _ ≤ (T ^ (5 * K)) ^ (η / K) := Real.rpow_le_rpow (by positivity) hM2T (by positivity)
          _ = W ^ 5 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, hWdef,
                ← Real.rpow_mul_natCast hT0.le]
              congr 1; push_cast; field_simp
      have t18 : (M : ℝ) ^ (18 / 5 - 4 * σ) ≤ 16 ^ K * T ^ A :=
        (hMp _ (by linarith) (by linarith)).trans (by gcongr)
      have t12 : T * (M : ℝ) ^ (12 / 5 - 4 * σ) ≤ 16 ^ K * T ^ A := by
        calc T * (M : ℝ) ^ (12 / 5 - 4 * σ) ≤ T * T ^ (x * (12 / 5 - 4 * σ)) := by
              gcongr; exact hMn _ (by linarith)
          _ = T ^ (1 + x * (12 / 5 - 4 * σ)) := by rw [Real.rpow_add hT0, Real.rpow_one]
          _ ≤ T ^ A := hTA _ (ex2 hcase)
          _ ≤ 16 ^ K * T ^ A := le_mul_of_one_le_left hTA0.le h16
      have hΛ2 : (B / thr) ^ 2 ≤ Λ₀ ^ 4 := (pow_le_pow_left₀ hΛ0 hΛ 2).trans
        (pow_le_pow_right₀ (hΛ1.trans hΛ) (by norm_num))
      have hΛ4 : (B / thr) ^ 4 ≤ Λ₀ ^ 4 := pow_le_pow_left₀ hΛ0 hΛ 4
      calc (Q.card : ℝ) ≤ _ := hc
        _ ≤ C1 * W ^ 5 * ((16 ^ K * T ^ A) * Λ₀ ^ 4 + (16 ^ K * T ^ A) * Λ₀ ^ 4 +
              (16 ^ K * T ^ A) * Λ₀ ^ 4) := by gcongr
        _ = (C1 * 3 * 16 ^ K * Λc ^ 4) * W ^ (8 * K + 29) * T ^ A := by rw [hΛ₀def]; ring
        _ ≤ Bnd := by
            rw [hBnddef]; gcongr
            rw [hEdef]; linarith [show 0 ≤ C2 * (5 * K / η) * 6 * 16 ^ K * Λc ^ 2 by positivity]
    · -- mean value theorem
      have hc := hb2 T σ B thr M (b p.1 p.2) Q hT1 hM1 hσ0 hthr0 hbB'
        (fun m hm => hbS p.1 p.2 m hm) hQ1 hQ2 hQ3
      have hlog : Real.log (2 * M + 2) ≤ 5 * K * (W / η) := by
        calc Real.log (2 * M + 2) ≤ Real.log (T ^ (5 * K)) :=
              Real.log_le_log (by positivity) (by nlinarith [hM2T])
          _ = ((5 * K : ℕ) : ℝ) * Real.log T := Real.log_pow _ _
          _ ≤ 5 * K * (W / η) := by
              push_cast; gcongr; exact Real.log_le_rpow_div hT0.le hη
      have hMM : (T + 2 * M) * (2 * M * (B ^ 2 * (M : ℝ) ^ (-2 * σ))) / thr ^ 2 =
          2 * (T * (M : ℝ) ^ (1 - 2 * σ) + 2 * (M : ℝ) ^ (2 - 2 * σ)) * (B / thr) ^ 2 := by
        have e1 : (M : ℝ) * (M : ℝ) ^ (-2 * σ) = (M : ℝ) ^ (1 - 2 * σ) := by
          rw [show (1 : ℝ) - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add hM0, Real.rpow_one]
        have e2 : (M : ℝ) * (M : ℝ) ^ (1 - 2 * σ) = (M : ℝ) ^ (2 - 2 * σ) := by
          rw [show (2 : ℝ) - 2 * σ = 1 + (1 - 2 * σ) by ring, Real.rpow_add hM0, Real.rpow_one]
        rw [← e2, ← e1]; field_simp
      have t1 : T * (M : ℝ) ^ (1 - 2 * σ) ≤ 16 ^ K * T ^ A := by
        calc T * (M : ℝ) ^ (1 - 2 * σ) ≤ T * T ^ (x * (1 - 2 * σ)) := by
              gcongr; exact hMn _ (by linarith)
          _ = T ^ (1 + x * (1 - 2 * σ)) := by rw [Real.rpow_add hT0, Real.rpow_one]
          _ ≤ T ^ A := hTA _ (ex3 hcase)
          _ ≤ 16 ^ K * T ^ A := le_mul_of_one_le_left hTA0.le h16
      have hΛ2 : (B / thr) ^ 2 ≤ Λ₀ ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
      have hlog0 : 0 ≤ Real.log (2 * M + 2) := Real.log_nonneg (by linarith)
      calc (Q.card : ℝ) ≤ _ := hc
        _ = C2 * Real.log (2 * M + 2) * (2 * (T * (M : ℝ) ^ (1 - 2 * σ) +
              2 * (M : ℝ) ^ (2 - 2 * σ)) * (B / thr) ^ 2) := by rw [← hMM]; ring
        _ ≤ C2 * (5 * K * (W / η)) * (2 * (16 ^ K * T ^ A + 2 * (16 ^ K * T ^ A)) * Λ₀ ^ 2) := by
            gcongr
        _ = (C2 * (5 * K / η) * 6 * 16 ^ K * Λc ^ 2) * W ^ (4 * K + 13) * T ^ A := by
            rw [hΛ₀def]; ring
        _ ≤ (C2 * (5 * K / η) * 6 * 16 ^ K * Λc ^ 2) * W ^ (8 * K + 29) * T ^ A := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hW1 (by omega)) (by positivity)) hTA0.le
        _ ≤ Bnd := by
            rw [hBnddef]; gcongr
            rw [hEdef]; linarith [show 0 ≤ C1 * 3 * 16 ^ K * Λc ^ 4 by positivity]
  -- counting the fibres
  have hcard : (P.card : ℝ) ≤ (J * (k + 1) : ℝ) * Bnd := by
    rw [Finset.card_eq_sum_card_fiberwise hfS]
    push_cast
    calc ∑ p ∈ Finset.range J ×ˢ Finset.range (k + 1), ((P.filter (fun ρ => f ρ = p)).card : ℝ)
        ≤ ∑ p ∈ Finset.range J ×ˢ Finset.range (k + 1), Bnd := Finset.sum_le_sum hfib
      _ = _ := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
            nsmul_eq_mul]
          push_cast; ring
  have hWε : W ^ (8 * K + 30) ≤ T ^ ε := by
    rw [hWdef, ← Real.rpow_mul_natCast hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    push_cast
    have := mul_le_mul_of_nonneg_left (show (8 : ℝ) * K + 30 ≤ 100 * K by linarith) hη.le
    linarith
  have hBnd0 : 0 ≤ Bnd := by positivity
  calc (P.card : ℝ) ≤ (J * (k + 1) : ℝ) * Bnd := hcard
    _ ≤ (CJ * W) * (K + 1) * Bnd := by gcongr
    _ = CJ * (K + 1) * E * W ^ (8 * K + 30) * T ^ A := by rw [hBnddef]; ring
    _ ≤ CJ * (K + 1) * E * T ^ ε * T ^ A := by gcongr


end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1
