import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of Richert / Vinogradov–Korobov Zeta Growth Bound
(`Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1`)

Reduces the Richert / Vinogradov–Korobov zeta growth bound
`‖ζ(σ + iτ)‖ ≤ C * |τ|^(B * (max (1 - σ) 0)^(3/2)) * log |τ|` (`1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`)
to two subgoals:
1. `H1`: Vinogradov–Korobov dyadic exponential sum bound
   `‖∑_{N < n ≤ M} n^{-iτ}‖ ≤ C * N * exp(-c * (log N)^3 / (log |τ|)^2)` for `2 ≤ N ≤ M ≤ 2N`, `N ≤ |τ|`.
2. `H2`: Euler–Maclaurin truncation of `ζ(σ + iτ)` at `⌊|τ|⌋₊`:
   `‖ζ(σ + iτ) - ∑_{1 ≤ n ≤ ⌊|τ|⌋₊} n^{-(σ + iτ)}‖ ≤ C` for `1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`.
-/

open Finset Real
open scoped BigOperators

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- Vinogradov–Korobov dyadic exponential sum bound. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (τ : ℝ) (N M : ℕ), 3 ≤ |τ| → 2 ≤ N → N ≤ M → M ≤ 2 * N → (N : ℝ) ≤ |τ| ^ 2 →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)

/-- Euler–Maclaurin truncation of `riemannZeta` in the strip `1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |τ| →
      ‖riemannZeta (σ + Complex.I * τ) -
        ∑ n ∈ Finset.Icc 1 ⌊|τ| ^ 2⌋₊, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤ C

section Helpers

private lemma abel_sum_Ioc (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc N M, (w n : ℂ) * a n =
      (w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n) +
        ∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih =>
    have hIoc : Finset.Ioc N (k + 1) = insert (k + 1) (Finset.Ioc N k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc N k := by simp only [Finset.mem_Ioc]; omega
    have hnot2 : k ∉ Finset.Ico N k := by simp only [Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_insert hnot1, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2, ih]
    push_cast; ring

private lemma telescope_Ico (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) :
    w M + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) = w N := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih =>
    have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico N k := by simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnot]
    linarith

private lemma abel_norm_bound_Ioc (N M : ℕ) (hNM : N ≤ M) (w : ℕ → ℝ) (a : ℕ → ℂ) (B : ℝ)
    (hw_nonneg : 0 ≤ w M)
    (hw_anti : ∀ m ∈ Finset.Ico N M, w (m + 1) ≤ w m)
    (hS : ∀ m ∈ Finset.Icc N M, ‖∑ n ∈ Finset.Ioc N m, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc N M, (w n : ℂ) * a n‖ ≤ w N * B := by
  rw [abel_sum_Ioc N M hNM w a]
  have h1 : ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n)‖ ≤ w M * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg]
    exact mul_le_mul_of_nonneg_left (hS M (Finset.mem_Icc.mpr ⟨hNM, le_rfl⟩)) hw_nonneg
  have h2 : ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ ≤
      ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := by
    calc ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖
        ≤ ∑ m ∈ Finset.Ico N M, ‖((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hdiff_nn : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          have hm_mem : m ∈ Finset.Icc N M := by
            have := Finset.mem_Ico.mp hm
            exact Finset.mem_Icc.mpr ⟨this.1, this.2.le⟩
          exact mul_le_mul_of_nonneg_left (hS m hm_mem) hdiff_nn
  calc ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n) +
        ∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖
      ≤ ‖(w M : ℂ) * (∑ n ∈ Finset.Ioc N M, a n)‖ +
        ‖∑ m ∈ Finset.Ico N M, ((w m - w (m + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc N m, a n)‖ :=
        norm_add_le _ _
    _ ≤ w M * B + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1)) * B := add_le_add h1 h2
    _ = (w M + ∑ m ∈ Finset.Ico N M, (w m - w (m + 1))) * B := by
        rw [← Finset.sum_mul, add_mul]
    _ = w N * B := by rw [telescope_Ico N M hNM w]

private lemma vk_exponent_opt (c θ u L : ℝ) (hc : 0 < c) (hθ : 0 ≤ θ) (hu : 0 ≤ u) (hL : 0 < L) :
    θ * u - c * u ^ 3 / L ^ 2 ≤ (1 / Real.sqrt c) * θ ^ (3 / 2 : ℝ) * L := by
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hrhs_nn : 0 ≤ (1 / Real.sqrt c) * θ ^ (3 / 2 : ℝ) * L := by positivity
  by_cases hcase : u ≤ Real.sqrt (θ / c) * L
  · have hcu3_nn : 0 ≤ c * u ^ 3 / L ^ 2 := by positivity
    have hmul_eq : θ * Real.sqrt (θ / c) = (1 / Real.sqrt c) * θ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_div hθ]
      by_cases hθ0 : θ = 0
      · subst hθ0; simp
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
        have h32 : θ ^ (3 / 2 : ℝ) = θ * Real.sqrt θ := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hθ_pos, Real.rpow_one]
        rw [h32]; ring
    calc θ * u - c * u ^ 3 / L ^ 2
        ≤ θ * u := by linarith
      _ ≤ θ * (Real.sqrt (θ / c) * L) := mul_le_mul_of_nonneg_left hcase hθ
      _ = (θ * Real.sqrt (θ / c)) * L := by ring
      _ = (1 / Real.sqrt c) * θ ^ (3 / 2 : ℝ) * L := by rw [hmul_eq]
  · push_neg at hcase
    have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hcase
    have hsq : (Real.sqrt (θ / c) * L) ^ 2 < u ^ 2 :=
      pow_lt_pow_left₀ hcase (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hθ hc.le)] at hsq
    have hcu2 : θ * L ^ 2 < c * u ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hsq hc
      have h2 : c * (θ / c * L ^ 2) = θ * L ^ 2 := by field_simp [hc.ne']
      linarith
    have hcu3 : θ * u < c * u ^ 3 / L ^ 2 := by
      rw [lt_div_iff₀ (by positivity : 0 < L ^ 2)]
      nlinarith
    linarith

private lemma cpow_neg_split (n : ℕ) (hn : 1 ≤ n) (σ τ : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
      (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
    congr 1; ring
  rw [h1]
  congr 1
  rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring]
  exact (Complex.ofReal_cpow hn_pos.le (-σ)).symm

end Helpers

theorem main :
    H1 → H2 →
      OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c, C₁, hc, hC₁, hVK⟩ ⟨C₂, hC₂, hEM⟩
  refine ⟨1 / Real.sqrt c, C₂ + 2 + 4 * C₁, by positivity, by positivity, ?_⟩
  intro σ τ hσ_lo hσ_hi hτ
  have hτ_pos : 0 < |τ| := by linarith
  have hL_gt1 : 1 < Real.log |τ| := by
    have he : Real.exp 1 < |τ| := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hτ
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hL_pos : 0 < Real.log |τ| := by linarith
  set θ : ℝ := max (1 - σ) 0
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have h1σ_le_θ : 1 - σ ≤ θ := le_max_left _ _
  set B : ℝ := 1 / Real.sqrt c
  have hB_pos : 0 < B := by positivity
  have hpow_ge1 : 1 ≤ |τ| ^ (B * θ ^ (3 / 2 : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  set N₀ : ℕ := ⌊|τ| ^ 2⌋₊
  have hN₀_ge3 : 3 ≤ N₀ := Nat.le_floor (by push_cast; nlinarith)
  set K : ℕ := Nat.log 2 N₀
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2K_le : 2 ^ K ≤ N₀ := Nat.pow_log_le_self 2 (by omega)
  have hN₀_lt : N₀ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N₀
  -- Partition Finset.Icc 1 N₀ into {1, 2} and dyadic blocks (2^k, min (2^(k+1)) N₀] for k ∈ Icc 1 K
  let blk : ℕ → Finset ℕ := fun k => Finset.Ioc (2 ^ k) (min (2 ^ (k + 1)) N₀)
  have hdisj_blk : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) blk := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [blk, Finset.mem_Ioc] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hdisj_12 : Disjoint (Finset.Icc 1 2) ((Finset.Icc 1 K).biUnion blk) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_biUnion] at hn2
    rcases hn2 with ⟨k, hk, hnk⟩
    simp only [Finset.mem_Icc, blk, Finset.mem_Ioc] at hk hnk
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
    omega
  have hunion : Finset.Icc 1 N₀ = Finset.Icc 1 2 ∪ (Finset.Icc 1 K).biUnion blk := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, blk, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn1, hnN⟩
      by_cases hn2 : n ≤ 2
      · exact Or.inl ⟨hn1, hn2⟩
      · right
        set k := Nat.log 2 (n - 1)
        have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hkK : k ≤ K := Nat.log_mono_right (by omega)
        have hlo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
        have hhi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
        exact ⟨k, ⟨hk1, hkK⟩, by omega, le_min (by omega) hnN⟩
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, _⟩, hlo, hhi⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, (le_min_iff.mp hhi).2⟩
  -- Bound the {1, 2} terms
  have h12_bound : ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤ 2 := by
    calc ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖(n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [Complex.norm_natCast_cpow_of_pos (by omega)]
          have hre : (-((σ : ℂ) + Complex.I * (τ : ℂ))).re = -σ := by simp
          rw [hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      _ = 2 := by simp
  -- Bound each dyadic block k ∈ Icc 1 K
  have hblk_bound : ∀ k ∈ Finset.Icc 1 K,
      ‖∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤
        C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    set N : ℕ := 2 ^ k
    set M : ℕ := min (2 ^ (k + 1)) N₀
    have hN2 : 2 ≤ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hN_le_N₀ : N ≤ N₀ := (Nat.pow_le_pow_right (by norm_num) hkK).trans h2K_le
    have hNM : N ≤ M := le_min (Nat.pow_le_pow_right (by norm_num) (by omega)) hN_le_N₀
    have hM_le_2N : M ≤ 2 * N := (min_le_left _ _).trans (by rw [pow_succ'])
    have hN_le_τ : (N : ℝ) ≤ |τ| ^ 2 :=
      (Nat.cast_le.mpr hN_le_N₀).trans (Nat.floor_le (by positivity))
    have hsum_eq : ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) =
        ∑ n ∈ Finset.Ioc N M, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact cpow_neg_split n hn1 σ τ
    rw [hsum_eq]
    have habel := abel_norm_bound_Ioc N M hNM (fun n => (n : ℝ) ^ (-σ))
      (fun n => (n : ℂ) ^ (-Complex.I * (τ : ℂ)))
      (C₁ * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2))
      (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      (fun m hm => by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Ico.mp hm).1; exact_mod_cast (by omega : 0 < m)
        exact Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast Nat.le_succ m) (by linarith))
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        exact hVK τ N m hτ hN2 hm'.1 (hm'.2.trans hM_le_2N) hN_le_τ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_mul : (N : ℝ) ^ (-σ) * (N : ℝ) = (N : ℝ) ^ (1 - σ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hN_rpow_le : (N : ℝ) ^ (1 - σ) ≤ Real.exp (θ * Real.log (N : ℝ)) := by
      rw [Real.rpow_def_of_pos hN_pos]
      exact Real.exp_le_exp.mpr (by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
        nlinarith)
    have hexp_opt : Real.exp (θ * Real.log (N : ℝ) - c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) ≤
        |τ| ^ (B * θ ^ (3 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hτ_pos]
      exact Real.exp_le_exp.mpr (by
        have h1 := vk_exponent_opt c θ (Real.log (N : ℝ)) (Real.log |τ|) hc hθ_nn
          (Real.log_nonneg hN_ge1) hL_pos
        linarith)
    calc ‖∑ n ∈ Finset.Ioc N M, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖
        ≤ (N : ℝ) ^ (-σ) * (C₁ * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) := habel
      _ = C₁ * ((N : ℝ) ^ (-σ) * (N : ℝ)) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) := by ring
      _ = C₁ * ((N : ℝ) ^ (1 - σ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) := by
          rw [hN_mul]; ring
      _ ≤ C₁ * (Real.exp (θ * Real.log (N : ℝ)) *
            Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hC₁.le
          exact mul_le_mul_of_nonneg_right hN_rpow_le (Real.exp_pos _).le
      _ = C₁ * Real.exp (θ * Real.log (N : ℝ) - c * (Real.log (N : ℝ)) ^ 3 / (Real.log |τ|) ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hexp_opt hC₁.le
  -- Count K ≤ 4 * log |τ|
  have hK_le : (K : ℝ) ≤ 4 * Real.log |τ| := by
    have h1 : (2 : ℝ) ^ K ≤ |τ| ^ 2 := by
      have : ((2 ^ K : ℕ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr h2K_le
      have h2 : (N₀ : ℝ) ≤ |τ| ^ 2 := Nat.floor_le (by positivity)
      simpa using this.trans h2
    have h2 : (K : ℝ) * Real.log 2 ≤ 2 * Real.log |τ| := by
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at this
      simpa using this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]
  -- Assemble total bound on ∑_{n ∈ Icc 1 N₀} n^{-(σ + iτ)}
  have hsum_bound : ‖∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤
      2 + 4 * C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
    rw [hunion, Finset.sum_union hdisj_12, Finset.sum_biUnion hdisj_blk]
    have hblks : ‖∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ ≤
        4 * C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
      calc ‖∑ k ∈ Finset.Icc 1 K, ∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖
          ≤ ∑ k ∈ Finset.Icc 1 K, ‖∑ n ∈ blk k, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ))) := Finset.sum_le_sum hblk_bound
        _ = (K : ℝ) * (C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ))) := by simp [Nat.card_Icc]
        _ ≤ (4 * Real.log |τ|) * (C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 4 * C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| := by ring
    exact (norm_add_le _ _).trans (add_le_add h12_bound hblks)
  -- Combine with Euler–Maclaurin truncation H2
  have hEM_bound := hEM σ τ hσ_lo hσ_hi hτ
  have htri : ‖riemannZeta (σ + Complex.I * τ)‖ ≤
      C₂ + ‖∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))‖ := by
    have hsplit : riemannZeta (σ + Complex.I * τ) =
        (riemannZeta (σ + Complex.I * τ) -
          ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ)))) +
        ∑ n ∈ Finset.Icc 1 N₀, (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hEM_bound le_rfl)
  have hprod_ge1 : 1 ≤ |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| :=
    one_le_mul_of_one_le_of_one_le hpow_ge1 hL_gt1.le
  calc ‖riemannZeta (σ + Complex.I * τ)‖
      ≤ C₂ + (2 + 4 * C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ|) := by linarith
    _ ≤ (C₂ + 2) * (|τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ|) +
          4 * C₁ * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| := by nlinarith
    _ = (C₂ + 2 + 4 * C₁) * |τ| ^ (B * θ ^ (3 / 2 : ℝ)) * Real.log |τ| := by ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
