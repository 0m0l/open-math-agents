import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1
import Mathlib

/-! # An eventual upper bound on the sums of the first `2 * m` primes -/

open Filter

namespace PrimeSumGrowth

-- Chebyshev's nth-prime estimate from `FiroozDensity` in `.oma/FiroozLogScale.lean`.
theorem nth_prime_mul_log_two_le (n : ℕ) :
    (Nat.nth Nat.Prime n : ℝ) * Real.log 2 ≤
      ((n : ℝ) + 3) * Real.log (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by
    exact_mod_cast (show 2 ≤ p from (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n))
  have hp_log : 0 < Real.log p := Real.log_pos (by linarith)
  have hcount : Nat.primeCounting p = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have hcheb := Chebyshev.pi_ge p
  rw [hcount, Nat.cast_add, Nat.cast_one, div_le_iff₀ hp_log] at hcheb
  have hlog : Real.log ((p : ℝ) + 1) ≤ 2 * Real.log p := calc
    Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    _ = 2 * Real.log p := by simp [Real.log_pow]
  change (p : ℝ) * Real.log 2 ≤ ((n : ℝ) + 3) * Real.log p
  linarith

theorem sum_le_mul_nth_prime (n : ℕ) :
    MathOverflow434111.S n ≤ n * Nat.nth Nat.Prime n := by
  unfold MathOverflow434111.S
  calc
    _ ≤ ∑ _k ∈ Finset.range n, Nat.nth Nat.Prime n := by
      exact Finset.sum_le_sum fun k hk =>
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Finset.mem_range.mp hk).le
    _ = _ := by simp

theorem exists_cutoff :
    ∃ T : ℕ, ∀ m ≥ T, (MathOverflow434111.S (2 * m) : ℝ) ≤ (m : ℝ) ^ ((5 : ℝ) / 2) := by
  have hlog_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) / 3 by norm_num)).def
    (show 0 < Real.log 2 / 10 from div_pos hlog_two (by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.1 hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt A
  refine ⟨max N 1, ?_⟩
  intro m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N 1).trans hm
  have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right N 1).trans hm
  let p : ℝ := Nat.nth Nat.Prime (2 * m)
  let x := 2 * p
  have hp_index : 2 * (m : ℝ) + 2 ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.add_two_le_nth_prime (2 * m)
  have hp : 0 < p := by linarith
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hxA : A ≤ x := by
    dsimp [x]
    linarith
  have hlog : Real.log x ≤ (Real.log 2 / 10) * x ^ ((1 : ℝ) / 3) := by
    have h := hA x hxA
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ^ ((1 : ℝ) / 3) by positivity)] at h
    exact (le_abs_self _).trans h
  have hcheb : p * Real.log 2 ≤ (2 * (m : ℝ) + 3) * Real.log p := by
    simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using nth_prime_mul_log_two_le (2 * m)
  have hprod : x * Real.log 2 ≤ ((m : ℝ) * x ^ ((1 : ℝ) / 3)) * Real.log 2 := calc
    x * Real.log 2 ≤ 2 * (2 * (m : ℝ) + 3) * Real.log p := by
      dsimp [x]
      linarith only [hcheb]
    _ ≤ 2 * (2 * (m : ℝ) + 3) * ((Real.log 2 / 10) * x ^ ((1 : ℝ) / 3)) := by
      have hpx : p ≤ x := by
        dsimp [x]
        linarith
      exact mul_le_mul_of_nonneg_left ((Real.log_le_log hp hpx).trans hlog) (by positivity)
    _ = (2 * (2 * (m : ℝ) + 3) / 10 * x ^ ((1 : ℝ) / 3)) * Real.log 2 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)) hlog_two.le
  have hroot : x ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx ((1 : ℝ) / 3))).1
    rw [← Real.rpow_add hx, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_iff_left₀ hlog_two).1 hprod
  have hx_bound : x ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hroot
      (show 0 ≤ (3 : ℝ) / 2 by norm_num)
    rw [← Real.rpow_mul hx.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one] at h
    exact h
  calc
    (MathOverflow434111.S (2 * m) : ℝ) ≤ (2 * (m : ℝ)) * p := by
      dsimp [p]
      exact_mod_cast sum_le_mul_nth_prime (2 * m)
    _ = (m : ℝ) * x := by
      dsimp [x]
      ring
    _ ≤ (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hx_bound (by positivity)
    _ = (m : ℝ) ^ ((5 : ℝ) / 2) := by
      have hm_pos : 0 < (m : ℝ) := by linarith
      rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]

end PrimeSumGrowth

/-! # Logarithmic growth of even prime sums -/

open Filter Topology

namespace PrimeSumLog

private theorem sq_le_even_sum (k : ℕ) : k ^ 2 ≤ MathOverflow434111.S (2 * k) := by
  unfold MathOverflow434111.S
  rw [two_mul, Finset.sum_range_add]
  calc
    k ^ 2 = ∑ _i ∈ Finset.range k, k := by simp [pow_two]
    _ ≤ ∑ i ∈ Finset.range k, Nat.nth Nat.Prime (k + i) := by
      exact Finset.sum_le_sum fun i _ =>
        (by omega : k ≤ k + i + 2).trans (Nat.add_two_le_nth_prime (k + i))
    _ ≤ _ := Nat.le_add_left _ _

theorem eventually_even_sum_le :
    ∀ᶠ k : ℕ in atTop,
      (MathOverflow434111.S (2 * k) : ℝ) ≤ (50 / Real.log 2) * (k : ℝ) ^ 2 * Real.log k := by
  obtain ⟨T, hT⟩ := PrimeSumGrowth.exists_cutoff
  filter_upwards [eventually_ge_atTop (max T 2)] with k hk
  have hk2 : 2 ≤ k := (le_max_right T 2).trans hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : 0 < (k : ℝ) := by linarith
  have hklog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p := Nat.nth Nat.Prime (2 * k)
  have hp : 0 < (p : ℝ) := by
    exact_mod_cast (show 0 < p from (by omega : 0 < 2 * k + 2).trans_le
      (Nat.add_two_le_nth_prime (2 * k)))
  have hp_sum : p ≤ MathOverflow434111.S (2 * (k + 1)) := by
    unfold MathOverflow434111.S
    exact Finset.single_le_sum (f := fun i => Nat.nth Nat.Prime i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 2 * k < 2 * (k + 1)))
  have hp_rpow : (p : ℝ) ≤ ((k : ℝ) + 1) ^ ((5 : ℝ) / 2) := by
    have hTk : T ≤ k + 1 := (le_max_left T 2).trans (hk.trans (Nat.le_succ k))
    have h := (show (p : ℝ) ≤ MathOverflow434111.S (2 * (k + 1)) by exact_mod_cast hp_sum).trans
      (hT (k + 1) hTk)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hlog_succ : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := calc
    _ ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) (by
      nlinarith [sq_nonneg ((k : ℝ) - 2)])
    _ = _ := by rw [Real.log_pow]; norm_num
  have hlogp : Real.log (p : ℝ) ≤ 5 * Real.log (k : ℝ) := calc
    _ ≤ Real.log (((k : ℝ) + 1) ^ ((5 : ℝ) / 2)) := Real.log_le_log hp hp_rpow
    _ = (5 / 2) * Real.log ((k : ℝ) + 1) := Real.log_rpow (by positivity) _
    _ ≤ _ := by linarith only [hlog_succ]
  have hp_bound : (p : ℝ) ≤ (25 * (k : ℝ) * Real.log k) / Real.log 2 := by
    apply (le_div_iff₀ hlog_two).2
    calc
      (p : ℝ) * Real.log 2 ≤ (2 * (k : ℝ) + 3) * Real.log p := by
        simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using
          PrimeSumGrowth.nth_prime_mul_log_two_le (2 * k)
      _ ≤ (2 * (k : ℝ) + 3) * (5 * Real.log k) :=
        mul_le_mul_of_nonneg_left hlogp (by positivity)
      _ ≤ (5 * (k : ℝ)) * (5 * Real.log k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  calc
    (MathOverflow434111.S (2 * k) : ℝ) ≤ (2 * (k : ℝ)) * p := by
      dsimp [p]
      exact_mod_cast PrimeSumGrowth.sum_le_mul_nth_prime (2 * k)
    _ ≤ (2 * (k : ℝ)) * ((25 * (k : ℝ) * Real.log k) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hp_bound (by positivity)
    _ = _ := by ring

theorem tendsto_log_even_sum_div_log :
    Tendsto (fun k : ℕ => Real.log (MathOverflow434111.S (2 * k)) / Real.log k)
      atTop (𝓝 2) := by
  let C : ℝ := 50 / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hlog_top : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun k : ℕ => Real.log C / Real.log (k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      hlog_top.inv_tendsto_atTop.const_mul (Real.log C)
  have hloglog : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
      atTop (𝓝 0) :=
    ((Asymptotics.isLittleO_iff_tendsto (by simp)).1 Real.isLittleO_log_id_atTop).comp hlog_top
  have hlim : Tendsto (fun k : ℕ => 2 + (Real.log C / Real.log (k : ℝ) +
      Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) atTop (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hconst.add hloglog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog := Real.log_pos (show 1 < (k : ℝ) by linarith)
    have hsq : (k : ℝ) ^ 2 ≤ MathOverflow434111.S (2 * k) := by
      exact_mod_cast sq_le_even_sum k
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hlog).2 (by exact_mod_cast h)
  · filter_upwards [eventually_even_sum_le, eventually_ge_atTop (2 : ℕ)] with k hupper hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog := Real.log_pos (show 1 < (k : ℝ) by linarith)
    have hsq : (k : ℝ) ^ 2 ≤ MathOverflow434111.S (2 * k) := by
      exact_mod_cast sq_le_even_sum k
    have hsum : 0 < (MathOverflow434111.S (2 * k) : ℝ) :=
      (show 0 < (k : ℝ) ^ 2 by positivity).trans_le hsq
    have h := Real.log_le_log hsum hupper
    change Real.log (MathOverflow434111.S (2 * k)) ≤
      Real.log (C * (k : ℝ) ^ 2 * Real.log k) at h
    have hpow : 0 < (k : ℝ) ^ 2 := by positivity
    rw [Real.log_mul (mul_ne_zero hC.ne' hpow.ne') hlog.ne',
      Real.log_mul hC.ne' hpow.ne', Real.log_pow] at h
    apply (div_le_iff₀ hlog).2
    rw [add_mul, add_mul, div_mul_cancel₀ _ hlog.ne', div_mul_cancel₀ _ hlog.ne']
    norm_num at h
    linarith only [h]

end PrimeSumLog

/-! # Transferring between ordinary and logarithmically weighted averages -/

namespace MathOverflow434111

open Filter Topology Asymptotics

private theorem tendsto_of_approximate_bounds {f : ℕ → ℝ} {lo hi : ℝ → ℕ → ℝ}
    {loLimit hiLimit : ℝ → ℝ}
    (hlo : Tendsto loLimit (𝓝[<] (1 : ℝ)) (𝓝 1))
    (hhi : Tendsto hiLimit (𝓝[<] (1 : ℝ)) (𝓝 1))
    (h : ∀ q, 0 < q → q < 1 →
      Tendsto (lo q) atTop (𝓝 (loLimit q)) ∧
      Tendsto (hi q) atTop (𝓝 (hiLimit q)) ∧
      ∀ᶠ m in atTop, lo q m ≤ f m ∧ f m ≤ hi q m) :
    Tendsto f atTop (𝓝 1) := by
  have hq : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q ∧ q < 1 := by
    have hpos : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    exact hpos.and (self_mem_nhdsWithin (s := Set.Iio (1 : ℝ)))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨q, ⟨hq₀, hq₁⟩, hxq⟩ := (hq.and ((tendsto_order.mp hlo).1 x hx)).exists
    obtain ⟨hloq, _, hbound⟩ := h q hq₀ hq₁
    filter_upwards [(tendsto_order.mp hloq).1 x hxq, hbound] with m hm hb
    exact hm.trans_le hb.1
  · intro x hx
    obtain ⟨q, ⟨hq₀, hq₁⟩, hqx⟩ := (hq.and ((tendsto_order.mp hhi).2 x hx)).exists
    obtain ⟨_, hhiq, hbound⟩ := h q hq₀ hq₁
    filter_upwards [(tendsto_order.mp hhiq).2 x hqx, hbound] with m hm hb
    exact hb.2.trans_lt hm

/-- A weight asymptotic to twice the logarithm converts an ordinary mean into the corresponding
logarithmically normalized mean, and conversely. -/
theorem primeSum_weighted_tendsto_iff (A L : ℕ → ℝ)
    (hA₀ : ∀ k, 1 ≤ k → 0 ≤ A k) (hAL : ∀ k, 1 ≤ k → A k ≤ L k)
    (hL₀ : ∀ k, 1 ≤ k → 0 < L k)
    (hL : Tendsto (fun k : ℕ ↦ L k / Real.log (k : ℝ)) atTop (𝓝 2)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, A k) / (m : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, A k / L k) /
        ((m : ℝ) / (2 * Real.log (m : ℝ)))) atTop (𝓝 1) := by
  classical
  simp only [div_div_eq_mul_div]
  let average (m : ℕ) := (∑ k ∈ Finset.Icc 1 m, A k) / (m : ℝ)
  let weighted (m : ℕ) :=
    (∑ k ∈ Finset.Icc 1 m, A k / L k) * (2 * Real.log (m : ℝ)) / (m : ℝ)
  change Tendsto average atTop (𝓝 1) ↔ Tendsto weighted atTop (𝓝 1)
  let cutoffError (q : ℝ) (m : ℕ) := 2 * (Real.log (m : ℝ) / (m : ℝ) ^ (1 - q))
  have hError (q : ℝ) (hq₁ : q < 1) : Tendsto (cutoffError q) atTop (𝓝 0) := by
    simpa [cutoffError] using
      (((isLittleO_log_rpow_atTop (sub_pos.mpr hq₁)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2)
  have hcompare (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
      ∀ᶠ m in atTop, q * average m ≤ weighted m ∧
        weighted m ≤ cutoffError q m + average m / q ^ 2 := by
    have hlow : 2 * q < (2 : ℝ) := by linarith
    have hhigh : (2 : ℝ) < 2 / q := (lt_div_iff₀ hq₀).mpr hlow
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (((tendsto_order.mp hL).1 _ hlow).and ((tendsto_order.mp hL).2 _ hhigh))
    let K := max K₀ 2
    have hK (k : ℕ) (hk : K ≤ k) :
        2 * q * Real.log (k : ℝ) ≤ L k ∧ L k ≤ (2 / q) * Real.log (k : ℝ) := by
      have hk₂ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      have hklog := Real.log_pos hk₂
      have ⟨hl, hh⟩ := hK₀ k ((le_max_left _ _).trans hk)
      exact ⟨((lt_div_iff₀ hklog).mp hl).le, ((div_lt_iff₀ hklog).mp hh).le⟩
    let C := ∑ k ∈ Finset.Icc 1 K, L k
    have hC (k : ℕ) (hk₁ : 1 ≤ k) (hkK : k ≤ K) : L k ≤ C :=
      Finset.single_le_sum (fun i hi ↦ (hL₀ i (Finset.mem_Icc.mp hi).1).le)
        (Finset.mem_Icc.mpr ⟨hk₁, hkK⟩)
    have hCevent : ∀ᶠ m : ℕ in atTop, C ≤ (2 / q) * Real.log (m : ℝ) :=
      tendsto_atTop.mp ((Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by positivity)) C
    have hcutEvent : ∀ᶠ m : ℕ in atTop, (K : ℝ) ≤ (m : ℝ) ^ q :=
      tendsto_atTop.mp ((tendsto_rpow_atTop hq₀).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))) (K : ℝ)
    filter_upwards [eventually_ge_atTop (2 : ℕ), hCevent, hcutEvent] with m hm₂ hmC hmcut
    have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hmpos : (0 : ℝ) < m := zero_lt_one.trans hm₁
    let c := 2 * Real.log (m : ℝ)
    have hc : 0 < c := mul_pos two_pos (Real.log_pos hm₁)
    let s := Finset.Icc 1 m
    have hsumLo : (∑ k ∈ s, A k) ≤ (2 / q * Real.log (m : ℝ)) * (∑ k ∈ s, A k / L k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk₁, hkm⟩ := Finset.mem_Icc.mp hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hLbound : L k ≤ (2 / q) * Real.log (m : ℝ) := by
        by_cases hkK : K ≤ k
        · exact (hK k hkK).2.trans (mul_le_mul_of_nonneg_left
            (Real.log_le_log hkpos (Nat.cast_le.mpr hkm)) (by positivity))
        · exact (hC k hk₁ (le_of_not_ge hkK)).trans hmC
      calc
        A k = L k * (A k / L k) := by field_simp [(hL₀ k hk₁).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hLbound (div_nonneg (hA₀ k hk₁) (hL₀ k hk₁).le)
    let cut := ⌊(m : ℝ) ^ q⌋₊
    have hcut : (cut : ℝ) ≤ (m : ℝ) ^ q := Nat.floor_le (by positivity)
    have hKcut : K ≤ cut := Nat.le_floor hmcut
    have hcoeff : 0 < q ^ 2 * c := mul_pos (sq_pos_of_pos hq₀) hc
    have hsumHi : (∑ k ∈ s, A k / L k) ≤ (m : ℝ) ^ q + (∑ k ∈ s, A k) / (q ^ 2 * c) := by
      calc
        _ ≤ ∑ k ∈ s, ((if k ≤ cut then 1 else 0) + A k / (q ^ 2 * c)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk₁ := (Finset.mem_Icc.mp hk).1
          by_cases hkcut : k ≤ cut
          · simp only [if_pos hkcut]
            exact ((div_le_one (hL₀ k hk₁)).mpr (hAL k hk₁)).trans
              (le_add_of_nonneg_right (div_nonneg (hA₀ k hk₁) hcoeff.le))
          · simp only [if_neg hkcut, zero_add]
            have hpowk : (m : ℝ) ^ q ≤ (k : ℝ) :=
              (lt_of_not_ge (fun h ↦ hkcut (Nat.le_floor h))).le
            have hlogk := Real.log_le_log (Real.rpow_pos_of_pos hmpos q) hpowk
            rw [Real.log_rpow hmpos] at hlogk
            apply div_le_div_of_nonneg_left (hA₀ k hk₁) hcoeff
            calc
              q ^ 2 * c = (2 * q) * (q * Real.log (m : ℝ)) := by dsimp [c]; ring
              _ ≤ (2 * q) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hlogk (by positivity)
              _ ≤ L k := (hK k (hKcut.trans (le_of_not_ge hkcut))).1
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite]
          simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          apply add_le_add_left
          apply le_trans _ hcut
          have hcard : (s.filter (fun k ↦ k ≤ cut)).card ≤ (Finset.Icc 1 cut).card :=
            Finset.card_le_card (fun k hk ↦ Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩)
          rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
          exact_mod_cast hcard
    refine ⟨?_, ?_⟩
    · change q * ((∑ k ∈ s, A k) / (m : ℝ)) ≤ (∑ k ∈ s, A k / L k) * c / (m : ℝ)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hmpos.le
      calc
        _ ≤ q * ((2 / q * Real.log (m : ℝ)) * (∑ k ∈ s, A k / L k)) :=
          mul_le_mul_of_nonneg_left hsumLo hq₀.le
        _ = _ := by dsimp [c]; field_simp
    · change (∑ k ∈ s, A k / L k) * c / (m : ℝ) ≤ cutoffError q m +
        ((∑ k ∈ s, A k) / (m : ℝ)) / q ^ 2
      have hpow : (m : ℝ) ^ q * (m : ℝ) ^ (1 - q) = (m : ℝ) := by
        rw [← Real.rpow_add hmpos, add_sub_cancel, Real.rpow_one]
      have heq : (m : ℝ) ^ q * c / (m : ℝ) = cutoffError q m := by
        calc
          (m : ℝ) ^ q * c / (m : ℝ) =
              (m : ℝ) ^ q * c / ((m : ℝ) ^ q * (m : ℝ) ^ (1 - q)) :=
            congrArg (fun x : ℝ ↦ (m : ℝ) ^ q * c / x) hpow.symm
          _ = cutoffError q m := by
            dsimp [c, cutoffError]
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hmpos q),
              ne_of_gt (Real.rpow_pos_of_pos hmpos (1 - q))]
      calc
        _ ≤ ((m : ℝ) ^ q + (∑ k ∈ s, A k) / (q ^ 2 * c)) * c / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsumHi hc.le) hmpos.le
        _ = _ := by
          rw [add_mul, add_div, heq]
          congr 1
          field_simp [ne_of_gt hmpos, ne_of_gt hq₀, ne_of_gt hc]
  have hparam : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hparamSq : Tendsto (fun q : ℝ ↦ q ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using hparam.pow 2
  have hparamInv : Tendsto (fun q : ℝ ↦ 1 / q) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using hparam.inv₀ one_ne_zero
  have hparamInvSq : Tendsto (fun q : ℝ ↦ 1 / q ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using hparamSq.inv₀ one_ne_zero
  constructor
  · intro havg
    apply tendsto_of_approximate_bounds hparam hparamInvSq
      (lo := fun q m ↦ q * average m) (hi := fun q m ↦ cutoffError q m + average m / q ^ 2)
    intro q hq₀ hq₁
    exact ⟨by simpa using havg.const_mul q,
      by simpa using (hError q hq₁).add (havg.div_const (q ^ 2)), hcompare q hq₀ hq₁⟩
  · intro hw
    apply tendsto_of_approximate_bounds hparamSq hparamInv
      (lo := fun q m ↦ q ^ 2 * (weighted m - cutoffError q m)) (hi := fun q m ↦ weighted m / q)
    intro q hq₀ hq₁
    refine ⟨by simpa using (hw.sub (hError q hq₁)).const_mul (q ^ 2), hw.div_const q, ?_⟩
    filter_upwards [hcompare q hq₀ hq₁] with m hm
    refine ⟨?_, (le_div_iff₀ hq₀).mpr (by simpa [mul_comm] using hm.1)⟩
    have htail : weighted m - cutoffError q m ≤ average m / q ^ 2 := by linarith [hm.2]
    simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hq₀)).mp htail

end MathOverflow434111

/-! The generic two-way weight transfer applied to logarithms of the actual even prime sums. -/

open Filter Topology Asymptotics MathOverflow434111

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1.H3 := by
  intro A hpos hle
  have hL (k : ℕ) (hk : 1 ≤ k) : 0 < Real.log (S (2*k)) := by
    apply Real.log_pos
    have ht := Finset.single_le_sum (s := Finset.range (2*k)) (f := Nat.nth Nat.Prime)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < 2*k by omega))
    have htwo : 2 ≤ S (2*k) := by simpa [S] using ht
    exact_mod_cast (show 1 < S (2*k) by omega)
  have hz : ∀ᶠ m : ℕ in atTop, (m : ℝ) / (2 * Real.log m) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h : 1 < (m : ℝ) := by exact_mod_cast hm
    exact (div_pos (by linarith) (mul_pos two_pos (Real.log_pos h))).ne'
  rw [isEquivalent_iff_tendsto_one hz]
  exact primeSum_weighted_tendsto_iff A _ hpos hle hL PrimeSumLog.tendsto_log_even_sum_div_log
