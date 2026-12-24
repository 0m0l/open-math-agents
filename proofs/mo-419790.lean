import OMAStatements.S_mo_419790
import Mathlib

/-!
# Proof of MathOverflow 419790: Möbius inversion for `π_0(x)` and `Π_0(x)`

1. For any `y < 2`, `π(y) = 0`, `π_-(y) = 0`, and `π_0(y) = 0`.
2. For any `y > 1`, `π(y + δ) = π(y)` for `0 < δ < ⌊y⌋₊ + 1 - y`, and
   `π(y - δ) = π_-(y)` for `0 < δ < y - (⌈y⌉₊ - 1)`.
3. For any `x > 1`, choosing `M` with `x < 2^M`, every `x^{1/m}` with `m ≥ M` is `< 2`,
   so `Π(y)` and `Π_0(y)` reduce to finite sums over `1 ≤ m ≤ M` for `y` near `x`.
   Composing `y ↦ y^{1/m}` with step 2 proves the right/left limit for `Π_0(x)`.
4. Expanding `Π_0(x^{1/n})` as a finite sum over `1 ≤ m ≤ M`, substituting
   `(x^{1/n})^{1/m} = x^{1/(nm)}`, grouping pairs `(n, m)` by `d = n * m`, and applying
   `∑_{n ∣ d} μ(n) = [d = 1]` yields `π_0(x)`.
-/

namespace OMA.P_mo_419790

private noncomputable def pi (y : ℝ) : ℝ :=
  (((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)

private noncomputable def piM (y : ℝ) : ℝ :=
  (((Finset.range ⌈y⌉₊).filter Nat.Prime).card : ℝ)

private noncomputable def pi0 (y : ℝ) : ℝ := (pi y + piM y) / 2

private noncomputable def rPi (y : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)

private noncomputable def rPi0 (y : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi0 (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)

private lemma pi_eq_zero_of_lt_two {y : ℝ} (hy : y < 2) : pi y = 0 := by
  unfold pi
  have hfl : ⌊y⌋₊ ≤ 1 := by
    by_cases h0 : y ≤ 0
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; norm_num
    · push Not at h0
      have : ⌊y⌋₊ < 2 := (Nat.floor_lt h0.le).mpr (by exact_mod_cast hy)
      omega
  have hempty : (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpr
    rw [Finset.mem_range] at hp
    have := hpr.two_le; omega
  simp [hempty]

private lemma piM_eq_zero_of_lt_two {y : ℝ} (hy : y < 2) : piM y = 0 := by
  unfold piM
  have hcl : ⌈y⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast hy.le)
  have hempty : (Finset.range ⌈y⌉₊).filter Nat.Prime = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpr
    rw [Finset.mem_range] at hp
    have := hpr.two_le; omega
  simp [hempty]

private lemma pi0_eq_zero_of_lt_two {y : ℝ} (hy : y < 2) : pi0 y = 0 := by
  unfold pi0; rw [pi_eq_zero_of_lt_two hy, piM_eq_zero_of_lt_two hy]; ring

private lemma pi_right_const {y : ℝ} (hy : 0 < y) :
    ∀ᶠ z : ℝ in nhdsWithin y (Set.Ioi y), pi z = pi y := by
  have hlt : y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by rw [Nat.cast_add_one]; exact Nat.lt_floor_add_one y
  have hmem : Set.Ioo y ((⌊y⌋₊ + 1 : ℕ) : ℝ) ∈ nhdsWithin y (Set.Ioi y) :=
    Ioo_mem_nhdsGT hlt
  filter_upwards [hmem] with z hz
  unfold pi
  have hfl : ⌊z⌋₊ = ⌊y⌋₊ := by
    refine Nat.floor_eq_iff (lt_trans hy hz.1).le |>.mpr ⟨?_, by simpa [Nat.cast_add_one] using hz.2⟩
    exact le_trans (Nat.floor_le hy.le) hz.1.le
  rw [hfl]

private lemma pi_left_const {y : ℝ} (hy : 1 < y) :
    ∀ᶠ z : ℝ in nhdsWithin y (Set.Iio y), pi z = piM y := by
  have hpos : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hlow : ((⌈y⌉₊ - 1 : ℕ) : ℝ) < y := by
    by_contra h; push Not at h
    have : ⌈y⌉₊ ≤ ⌈y⌉₊ - 1 := Nat.ceil_le.mpr h
    omega
  have hmem : Set.Ioo ((⌈y⌉₊ - 1 : ℕ) : ℝ) y ∈ nhdsWithin y (Set.Iio y) :=
    Ioo_mem_nhdsLT hlow
  filter_upwards [hmem] with z hz
  unfold pi piM
  have hz_nn : 0 ≤ z := le_trans (Nat.cast_nonneg _) hz.1.le
  have hcl : ⌊z⌋₊ = ⌈y⌉₊ - 1 := by
    refine (Nat.floor_eq_iff hz_nn).mpr ⟨hz.1.le, ?_⟩
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
    exact lt_of_lt_of_le hz.2 (Nat.le_ceil y)
  rw [hcl, Nat.sub_add_cancel hpos]

private lemma rpow_inv_lt_two {x : ℝ} (hx : 1 < x) {M k : ℕ} (hM : x < (2 : ℝ) ^ M)
    (hk : M ≤ k) : x ^ ((k : ℝ)⁻¹) < 2 := by
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have : k = 0 := by omega
    subst this
    have : M = 0 := by omega
    subst this
    norm_num at hM; linarith
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have h2M : x < (2 : ℝ) ^ k := lt_of_lt_of_le hM (pow_le_pow_right₀ (by norm_num) hk)
  calc x ^ ((k : ℝ)⁻¹) < ((2 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by linarith) h2M (inv_pos.mpr hk_r)
    _ = ((2 : ℝ) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.rpow_mul (by norm_num)]
    _ = 2 := by rw [mul_inv_cancel₀ hk_r.ne', Real.rpow_one]

private lemma rPi_eq_sum {y : ℝ} (hy : 1 < y) {M : ℕ} (hM : y < (2 : ℝ) ^ M) :
    rPi y = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)⁻¹ * pi (y ^ ((m + 1 : ℕ) : ℝ)⁻¹) := by
  unfold rPi
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hlt := rpow_inv_lt_two hy hM (by omega : M ≤ m + 1)
  rw [pi_eq_zero_of_lt_two hlt, mul_zero]

private lemma rPi0_eq_sum {y : ℝ} (hy : 1 < y) {M : ℕ} (hM : y < (2 : ℝ) ^ M) :
    rPi0 y = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ)⁻¹ * pi0 (y ^ ((m + 1 : ℕ) : ℝ)⁻¹) := by
  unfold rPi0
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hlt := rpow_inv_lt_two hy hM (by omega : M ≤ m + 1)
  rw [pi0_eq_zero_of_lt_two hlt, mul_zero]

private lemma pi_tendsto_avg {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ (pi (x + ε) + pi (x - ε)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pi0 x)) := by
  have ht1 : Filter.Tendsto (fun ε : ℝ ↦ x + ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin x (Set.Ioi x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := x)).add (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show x < x + ε; linarith [Set.mem_Ioi.mp hε]
  have ht2 : Filter.Tendsto (fun ε : ℝ ↦ x - ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin x (Set.Iio x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := x)).sub (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show x - ε < x; linarith [Set.mem_Ioi.mp hε]
  have hlim1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), pi (x + ε) = pi x :=
    ht1.eventually (pi_right_const (by linarith))
  have hlim2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), pi (x - ε) = piM x :=
    ht2.eventually (pi_left_const hx)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim1, hlim2] with ε h1 h2
  rw [h1, h2]; rfl

private lemma rPi_tendsto_avg {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ (rPi (x + ε) + rPi (x - ε)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rPi0 x)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x < (2 : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (x + 1) (by norm_num : (1 : ℝ) < 2)
    exact ⟨M, by linarith⟩
  obtain ⟨M', hM'⟩ := pow_unbounded_of_one_lt (x + 1) (by norm_num : (1 : ℝ) < 2)
  have hev_plus : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      rPi (x + ε) = ∑ m ∈ Finset.range M',
        ((m + 1 : ℕ) : ℝ)⁻¹ * pi ((x + ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact rPi_eq_sum (by linarith [hε.1]) (by linarith [hε.2])
  have hev_minus : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      rPi (x - ε) = ∑ m ∈ Finset.range M',
        ((m + 1 : ℕ) : ℝ)⁻¹ * pi ((x - ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x - 1 by linarith)] with ε hε
    exact rPi_eq_sum (by linarith [hε.2]) (by linarith [hε.1])
  have hev_term : ∀ m ∈ Finset.range M',
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (pi ((x + ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹) + pi ((x - ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹)) / 2 =
          pi0 (x ^ ((m + 1 : ℕ) : ℝ)⁻¹) := fun m _ ↦ by
    set α : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hα : 0 < α := inv_pos.mpr (by exact_mod_cast Nat.succ_pos m)
    have hy : 1 < x ^ α := Real.one_lt_rpow hx hα
    have ht1 : Filter.Tendsto (fun ε : ℝ ↦ (x + ε) ^ α) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (x ^ α) (Set.Ioi (x ^ α))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) x :=
          Real.continuousAt_rpow_const x α (Or.inl (by linarith))
        have hadd : Filter.Tendsto (fun ε : ℝ ↦ x + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
          simpa using (tendsto_const_nhds (x := x)).add (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0))
        exact hc.tendsto.comp hadd
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        show x ^ α < (x + ε) ^ α
        exact Real.rpow_lt_rpow (by linarith) (by linarith [Set.mem_Ioi.mp hε]) hα
    have ht2 : Filter.Tendsto (fun ε : ℝ ↦ (x - ε) ^ α) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (x ^ α) (Set.Iio (x ^ α))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) x :=
          Real.continuousAt_rpow_const x α (Or.inl (by linarith))
        have hsub : Filter.Tendsto (fun ε : ℝ ↦ x - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
          simpa using (tendsto_const_nhds (x := x)).sub (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0))
        exact hc.tendsto.comp hsub
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x - 1 by linarith)] with ε hε
        show (x - ε) ^ α < x ^ α
        exact Real.rpow_lt_rpow (by linarith [hε.2]) (by linarith [hε.1]) hα
    filter_upwards [ht1.eventually (pi_right_const (by linarith)),
      ht2.eventually (pi_left_const hy)] with ε h1 h2
    rw [h1, h2]; rfl
  have hev_all : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ m ∈ Finset.range M',
        (pi ((x + ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹) + pi ((x - ε) ^ ((m + 1 : ℕ) : ℝ)⁻¹)) / 2 =
          pi0 (x ^ ((m + 1 : ℕ) : ℝ)⁻¹) :=
    (Filter.eventually_all_finset (Finset.range M')).mpr hev_term
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_plus, hev_minus, hev_all] with ε hp hm ha
  rw [hp, hm, rPi0_eq_sum hx (by linarith : x < (2 : ℝ) ^ M')]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm' ↦ ?_
  have h1 := ha m hm'
  rw [← h1]; ring

private lemma sum_moebius_divisors (d : ℕ) (hd : d ≠ 0) :
    ∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ) = if d = 1 then 1 else 0 := by
  have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) d =
      (1 : ArithmeticFunction ℤ) d := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  have hsum : ∑ n ∈ d.divisors, ArithmeticFunction.moebius n = if d = 1 then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) d =
        ∑ n ∈ d.divisors, ArithmeticFunction.moebius n := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        rw [Nat.mem_divisors]; exact ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
      · intro x hx y hy hxy
        rw [Nat.mem_divisorsAntidiagonal] at hx hy
        have hx1 : x.1 ≠ 0 := fun h0 ↦ hx.2 (by rw [← hx.1, h0, zero_mul])
        exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1)
          (by rw [hx.1, hxy, hy.1]))
      · intro k hk
        rw [Nat.mem_divisors] at hk
        refine ⟨(k, d / k), ?_, rfl⟩
        rw [Nat.mem_divisorsAntidiagonal]; exact ⟨Nat.mul_div_cancel' hk.1, hk.2⟩
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hx2 : x.2 ≠ 0 := fun h0 ↦ hd (by rw [← hx.1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2]
    rw [← hmul, h, ArithmeticFunction.one_apply]
  simpa using congr_arg (fun z : ℤ ↦ (z : ℝ)) hsum

private lemma mobius_inversion {x : ℝ} (hx : 1 < x) :
    pi0 x = ∑' n : ℕ,
      (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
        rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have hM_pos : 1 ≤ M := by
    by_contra h0; push Not at h0
    have : M = 0 := by omega
    subst this; norm_num at hM; linarith
  have htrunc : (∑' n : ℕ,
      (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
        rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹)) =
      ∑ n ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) := by
    have ht1 : (∑' n : ℕ,
        (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
          rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹)) =
        ∑ n ∈ Finset.range M,
          (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
            rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      have hlt := rpow_inv_lt_two hx hM (by omega : M ≤ n + 1)
      have hz : rPi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) = 0 := by
        unfold rPi0
        refine (tsum_congr fun m ↦ ?_).trans tsum_zero
        have hlt2 : (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ ((m + 1 : ℕ) : ℝ)⁻¹ < 2 := by
          have h1 := rpow_inv_lt_two hx hM (le_trans (by omega : M ≤ n + 1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)))
          have hr : (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ ((m + 1 : ℕ) : ℝ)⁻¹ =
              x ^ (((n + 1) * (m + 1) : ℕ) : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (by linarith), ← mul_inv, Nat.cast_mul]
          linarith
        rw [pi0_eq_zero_of_lt_two hlt2, mul_zero]
      rw [hz, mul_zero]
    rw [ht1]
    have hreidx : ∀ (f : ℕ → ℝ), ∑ i ∈ Finset.range M, f (i + 1) = ∑ k ∈ Finset.Icc 1 M, f k :=
      fun f ↦ by
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i _ j _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hreidx (fun n ↦ (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) * rPi0 (x ^ (n : ℝ)⁻¹))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hxn : 1 < x ^ (n : ℝ)⁻¹ :=
      Real.one_lt_rpow hx (inv_pos.mpr (by exact_mod_cast hn.1))
    have hxnM : x ^ (n : ℝ)⁻¹ < (2 : ℝ) ^ M := by
      calc x ^ (n : ℝ)⁻¹ ≤ x ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hn.1)
        _ = x := Real.rpow_one x
        _ < (2 : ℝ) ^ M := hM
    rw [rPi0_eq_sum hxn hxnM, hreidx (fun m ↦ (m : ℝ)⁻¹ * pi0 ((x ^ (n : ℝ)⁻¹) ^ (m : ℝ)⁻¹))]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Real.rpow_mul (by linarith), ← mul_inv, Nat.cast_mul]
  rw [htrunc]
  have hprod :
      ∑ n ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 M,
        (∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ)) *
          ((d : ℝ)⁻¹ * pi0 (x ^ (d : ℝ)⁻¹)) := by
    have hL :
        ∑ n ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) *
            ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * pi0 (x ^ ((n * m : ℕ) : ℝ)⁻¹) =
        ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 ≤ M),
          (ArithmeticFunction.moebius p.1 : ℝ) * ((p.1 * p.2 : ℕ) : ℝ)⁻¹ *
            pi0 (x ^ ((p.1 * p.2 : ℕ) : ℝ)⁻¹) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have heq_f : ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          (ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) *
            ((p.2 : ℝ)⁻¹ * pi0 (x ^ ((p.1 * p.2 : ℕ) : ℝ)⁻¹)) =
          ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            (ArithmeticFunction.moebius p.1 : ℝ) * ((p.1 * p.2 : ℕ) : ℝ)⁻¹ *
              pi0 (x ^ ((p.1 * p.2 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [div_eq_mul_inv, Nat.cast_mul, mul_inv]; ring
      rw [heq_f]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hgt : M < p.1 * p.2 := hnot hp
      have hlt := rpow_inv_lt_two hx hM (by omega : M ≤ p.1 * p.2)
      rw [pi0_eq_zero_of_lt_two hlt, mul_zero]
    rw [hL]
    have hR :
        ∑ d ∈ Finset.Icc 1 M,
          (∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ)) *
            ((d : ℝ)⁻¹ * pi0 (x ^ (d : ℝ)⁻¹)) =
        ∑ d ∈ Finset.Icc 1 M, ∑ n ∈ d.divisors,
          (ArithmeticFunction.moebius n : ℝ) * (d : ℝ)⁻¹ * pi0 (x ^ (d : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hR, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩,
        ⟨⟨p.2, rfl⟩, (Nat.mul_pos hp.1.1.1 hp.1.2.1).ne'⟩⟩
    · intro p1 hp1 p2 hp2 hEq
      have hd : p1.1 * p1.2 = p2.1 * p2.2 := congr_arg Sigma.fst hEq
      have hn : p1.1 = p2.1 := congr_arg Sigma.snd hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
      exact Prod.ext hn (Nat.eq_of_mul_eq_mul_left hp1.1.1.1 (by rw [← hn] at hd; exact hd))
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
      have hpos_n : 0 < s.2 := Nat.pos_of_ne_zero (fun h0 ↦ by
        rcases hs.2.1 with ⟨q, hq⟩; rw [h0, zero_mul] at hq; omega)
      have hpos_m : 0 < s.1 / s.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hs.2.1) hpos_n
      refine ⟨(s.2, s.1 / s.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hmul : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hs.2.1
        refine ⟨⟨⟨hpos_n, by nlinarith⟩, ⟨hpos_m, by nlinarith⟩⟩, by rw [hmul]; exact hs.1.2⟩
      · exact Sigma.ext (Nat.mul_div_cancel' hs.2.1) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hprod]
  have hclean : ∀ d ∈ Finset.Icc 1 M,
      (∑ n ∈ d.divisors, (ArithmeticFunction.moebius n : ℝ)) *
        ((d : ℝ)⁻¹ * pi0 (x ^ (d : ℝ)⁻¹)) =
      if d = 1 then pi0 x else 0 := fun d hd ↦ by
    rw [Finset.mem_Icc] at hd
    rw [sum_moebius_divisors d (by omega)]
    split_ifs with h1
    · subst h1; simp
    · simp
  rw [Finset.sum_congr rfl hclean, Finset.sum_ite_eq' (Finset.Icc 1 M) 1 (fun _ ↦ pi0 x),
      if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hM_pos⟩)]

end OMA.P_mo_419790

theorem OMA.solution : type_of% @OMA.S_mo_419790.main :=
  fun _ hx ↦
    ⟨OMA.P_mo_419790.pi_tendsto_avg hx,
     OMA.P_mo_419790.rPi_tendsto_avg hx,
     OMA.P_mo_419790.mobius_inversion hx⟩
