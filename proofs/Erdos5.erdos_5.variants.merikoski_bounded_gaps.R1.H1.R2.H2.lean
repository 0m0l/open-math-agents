import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2

/-!
# Proof of Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R2.H2

Formalizes the Erdős–Rankin covering at `y = ε * log N` using a fixed constant bound `W`
for tiny primes, `Q = 2^k * ∏_{p ≤ W} p`, medium primes `(W, y/8]` set to residue `0`,
greedy residue averaging over `(8C, W]`, smooth/Z-power survivor counting, and greedy
distinct-prime matching in `(y/8, y] \ {Z}`.
-/

namespace OMA_Erdos5_H2

open Filter Real Finset
open scoped Topology

private lemma card_filter_prime_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hab, hp.2⟩
  have heq : (Finset.Ioc a b).filter Nat.Prime = Nat.primesLE b \ Nat.primesLE a := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, fun h => Nat.not_le_of_gt h1 h.1⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨Nat.lt_of_not_ge (fun h => h3 ⟨h, h2⟩), h1⟩, h2⟩⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private lemma tendsto_log_div_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero

private lemma eventually_pi_mul_le (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop,
      (Nat.primeCounting ⌊C * y⌋₊ : ℝ) ≤ (5 * C * Real.log 2) * (y / Real.log y) := by
  have hlog : ∀ᶠ y : ℝ in atTop, 1 < C * y ∧ 1 < y ∧ 0 < Real.log y ∧
      (8 / 9 : ℝ) * Real.log y ≤ Real.log (C * y) ∧
      Real.sqrt (C * y) * Real.log y ≤ ((1 / 2 : ℝ) * C * Real.log 2) * y := by
    have h1 : ∀ᶠ y : ℝ in atTop, 1 < C * y := by
      filter_upwards [eventually_gt_atTop (1 / C)] with y hy
      exact (div_lt_iff₀ hC).mp hy |>.trans_eq (mul_comm y C)
    have h2 : ∀ᶠ y : ℝ in atTop, 1 < y := eventually_gt_atTop 1
    have h3 : ∀ᶠ y : ℝ in atTop, 0 < Real.log y :=
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
    have h4 : ∀ᶠ y : ℝ in atTop, -9 * Real.log C ≤ Real.log y :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (-9 * Real.log C))
    have h5 : ∀ᶠ y : ℝ in atTop,
        Real.log y / y ^ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt C * Real.log 2 := by
      have ht := tendsto_log_div_rpow (1 / 4) (by norm_num)
      exact ht.eventually (eventually_le_nhds (by positivity))
    have h6 : ∀ᶠ y : ℝ in atTop, y ^ (3 / 4 : ℝ) ≤ y := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      calc y ^ (3 / 4 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
        _ = y := Real.rpow_one y
    filter_upwards [h1, h2, h3, h4, h5, h6] with y hy1 hy2 hy3 hy4 hy5 hy6
    refine ⟨hy1, hy2, hy3, ?_, ?_⟩
    · rw [Real.log_mul hC.ne' (by positivity)]
      linarith
    · have hlog_le : Real.log y ≤ ((1 / 2 : ℝ) * Real.sqrt C * Real.log 2) * y ^ (1 / 4 : ℝ) := by
        rwa [← div_le_iff₀ (by positivity)]
      calc Real.sqrt (C * y) * Real.log y
          = Real.sqrt C * Real.sqrt y * Real.log y := by rw [Real.sqrt_mul hC.le]
        _ = C ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * Real.log y := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        _ ≤ C ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * (((1 / 2 : ℝ) * Real.sqrt C * Real.log 2) * y ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = (1 / 2 : ℝ) * (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) * Real.log 2 *
              (y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ)) := by
            rw [← Real.sqrt_eq_rpow (x := C)]; ring
        _ = (1 / 2 : ℝ) * C * Real.log 2 * y ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hC, ← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ ((1 / 2 : ℝ) * C * Real.log 2) * y := by
            gcongr
  filter_upwards [hlog] with y ⟨hy1, _, hypos, hcy, hsq⟩
  have hpi := Chebyshev.pi_le_log4_mul_div hy1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlsq : Real.log (Real.sqrt (C * y)) = (1 / 2 : ℝ) * Real.log (C * y) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have hcy_pos : 0 < Real.log (C * y) := by linarith
  have hmain : Real.log 4 * (C * y) / Real.log (Real.sqrt (C * y)) ≤
      (9 / 2 : ℝ) * C * Real.log 2 * (y / Real.log y) := by
    rw [hlog4, hlsq]
    calc (2 * Real.log 2) * (C * y) / ((1 / 2 : ℝ) * Real.log (C * y))
        = (4 * C * Real.log 2 * y) / Real.log (C * y) := by ring
      _ ≤ (4 * C * Real.log 2 * y) / ((8 / 9 : ℝ) * Real.log y) := by
          gcongr
      _ = (9 / 2 : ℝ) * C * Real.log 2 * (y / Real.log y) := by ring
  have hsq2 : Real.sqrt (C * y) ≤ ((1 / 2 : ℝ) * C * Real.log 2) * (y / Real.log y) := by
    rw [mul_div_assoc', le_div_iff₀ hypos]
    exact hsq
  calc (Nat.primeCounting ⌊C * y⌋₊ : ℝ)
      ≤ Real.log 4 * (C * y) / Real.log (Real.sqrt (C * y)) + Real.sqrt (C * y) := hpi
    _ ≤ (9 / 2 : ℝ) * C * Real.log 2 * (y / Real.log y) +
        ((1 / 2 : ℝ) * C * Real.log 2) * (y / Real.log y) := add_le_add hmain hsq2
    _ = (5 * C * Real.log 2) * (y / Real.log y) := by ring

private lemma eventually_primes_in_window :
    ∀ᶠ y : ℝ in atTop,
      (Real.log 2 / 4 : ℝ) * (y / Real.log y) ≤
        (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) := by
  have hpi8 := eventually_pi_mul_le (1 / 8 : ℝ) (by norm_num)
  have hbig : ∀ᶠ y : ℝ in atTop,
      16 ≤ y ∧ 0 < Real.log y ∧
      Real.log 2 + Real.log (y + 2) ≤ (1 / 8 : ℝ) * Real.log 2 * y := by
    have h1 : ∀ᶠ y : ℝ in atTop, (16 : ℝ) ≤ y := eventually_ge_atTop 16
    have h2 : ∀ᶠ y : ℝ in atTop, 0 < Real.log y :=
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
    have h3 : ∀ᶠ y : ℝ in atTop,
        Real.log y / y ^ (1 / 2 : ℝ) ≤ (1 / 16 : ℝ) * Real.log 2 := by
      have ht := tendsto_log_div_rpow (1 / 2) (by norm_num)
      exact ht.eventually (eventually_le_nhds (by positivity))
    have h4 : ∀ᶠ y : ℝ in atTop,
        2 * Real.log 2 + (1 / 16 : ℝ) * Real.log 2 * Real.sqrt y ≤ (1 / 8 : ℝ) * Real.log 2 * y := by
      filter_upwards [eventually_ge_atTop (100 : ℝ)] with y hy
      have hsq : Real.sqrt y ≤ y / 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, by nlinarith⟩
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    refine ⟨hy1, hy2, ?_⟩
    have hlog2y : Real.log (y + 2) ≤ Real.log (2 * y) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog2y
    have hle : Real.log y ≤ (1 / 16 : ℝ) * Real.log 2 * Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact (div_le_iff₀ (by positivity)).mp hy3
    linarith
  filter_upwards [hpi8, hbig] with y hup ⟨hy16, hypos, hlow⟩
  have hpiy := Chebyshev.pi_ge' (by linarith : (1 : ℝ) < y)
  have hlower : (7 / 8 : ℝ) * Real.log 2 * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
    have hdiv : (7 / 8 : ℝ) * Real.log 2 * y ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by
      linarith
    have hdiv2 : ((7 / 8 : ℝ) * Real.log 2 * y) / Real.log y ≤
        ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y := div_le_div_of_nonneg_right hdiv hypos.le
    calc (7 / 8 : ℝ) * Real.log 2 * (y / Real.log y)
        = ((7 / 8 : ℝ) * Real.log 2 * y) / Real.log y := by ring
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y := hdiv2
      _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := hpiy
  have hsub_nat : ⌊y / 8⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (by linarith)
  have hle_cnt : Nat.primeCounting ⌊y / 8⌋₊ ≤ Nat.primeCounting ⌊y⌋₊ := Nat.monotone_primeCounting hsub_nat
  rw [card_filter_prime_Ioc ⌊y / 8⌋₊ ⌊y⌋₊ hsub_nat, Nat.cast_sub hle_cnt]
  have hup' : (Nat.primeCounting ⌊y / 8⌋₊ : ℝ) ≤ (5 / 8 : ℝ) * Real.log 2 * (y / Real.log y) := by
    rw [show y / 8 = (1 / 8 : ℝ) * y by ring]
    calc (Nat.primeCounting ⌊(1 / 8 : ℝ) * y⌋₊ : ℝ)
        ≤ (5 * (1 / 8 : ℝ) * Real.log 2) * (y / Real.log y) := hup
      _ = (5 / 8 : ℝ) * Real.log 2 * (y / Real.log y) := by ring
  linarith

private lemma prod_one_sub_inv_small (A W₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ W : ℕ, W₀ ≤ W ∧
      ∏ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 - (1 : ℝ) / p) ≤ δ := by
  let S_hi : ℝ := ∑ p ∈ (Finset.range (A + 1)).filter Nat.Prime, (1 : ℝ) / p
  have hsum_unbounded : ∀ B : ℝ, ∃ W : ℕ, W₀ ≤ W ∧
      B ≤ ∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p := by
    intro B
    by_contra hcon
    push Not at hcon
    have hbound : ∀ n : ℕ,
        ∑ p ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun k : ℕ => (1 : ℝ) / k) p ≤
          S_hi + max B 0 := by
      intro n
      have hsplit : ∑ p ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun k : ℕ => (1 : ℝ) / k) p =
          ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p := by
        calc ∑ p ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun k : ℕ => (1 : ℝ) / k) p
            = ∑ p ∈ Finset.range n, (if Nat.Prime p then (1 : ℝ) / p else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp [Set.indicator]
          _ = ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p := by
              rw [Finset.sum_filter]
      rw [hsplit]
      let W := max W₀ n
      have hdisj : Disjoint ((Finset.range (A + 1)).filter Nat.Prime) ((Finset.Ioc A W).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_filter, Finset.mem_range] at hp1
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
        omega
      have hsub : (Finset.range n).filter Nat.Prime ⊆
          (Finset.range (A + 1)).filter Nat.Prime ∪ (Finset.Ioc A W).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
        by_cases hpA : p ≤ A
        · left; exact ⟨Nat.lt_succ_of_le hpA, hp.2⟩
        · right; exact ⟨⟨Nat.lt_of_not_ge hpA, (hp.1.trans_le (le_max_right W₀ n)).le⟩, hp.2⟩
      calc ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p
          ≤ ∑ p ∈ (Finset.range (A + 1)).filter Nat.Prime ∪ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = S_hi + ∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p :=
            Finset.sum_union hdisj
        _ ≤ S_hi + B := by linarith [hcon W (le_max_left W₀ n)]
        _ ≤ S_hi + max B 0 := by linarith [le_max_left B 0]
    have hs : Summable (Set.indicator {p : ℕ | p.Prime} (fun k : ℕ => (1 : ℝ) / k)) :=
      summable_of_sum_range_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) hbound
    exact not_summable_one_div_on_primes hs
  obtain ⟨W, hWW₀, hBW⟩ := hsum_unbounded (-Real.log δ)
  refine ⟨W, hWW₀, ?_⟩
  have hprod : ∏ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 - (1 : ℝ) / p) ≤
      Real.exp (- ∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p) := by
    calc ∏ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 - (1 : ℝ) / p)
        ≤ ∏ p ∈ (Finset.Ioc A W).filter Nat.Prime, Real.exp (-(1 : ℝ) / p) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro p hp
            have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
            have hge1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
            have hdiv : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
            linarith
          · intro p _
            calc (1 - (1 : ℝ) / p) = (-(1 : ℝ) / p) + 1 := by ring
              _ ≤ Real.exp (-(1 : ℝ) / p) := Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (-(1 : ℝ) / p)) := by
          rw [← Real.exp_sum]
      _ = Real.exp (- ∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p) := by
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
  calc ∏ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 - (1 : ℝ) / p)
      ≤ Real.exp (- ∑ p ∈ (Finset.Ioc A W).filter Nat.Prime, (1 : ℝ) / p) := hprod
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

private lemma greedy_residue_single (p : ℕ) (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ u ∈ S, ¬ p ∣ u) :
    ∃ r : ℕ, ¬ p ∣ r ∧
      ((S.filter (fun u => ¬ p ∣ r + u)).card : ℝ) ≤ (1 - (1 : ℝ) / p) * S.card := by
  by_cases hSne : S.Nonempty
  · have hsum : ∑ a ∈ Finset.Ico 1 p, (S.filter (fun u => p ∣ a + u)).card = S.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ u ∈ S, ∑ a ∈ Finset.Ico 1 p, (if p ∣ a + u then 1 else 0) = 1 := by
        intro u hu
        have hdiv : ¬ p ∣ u := hS u hu
        have humod : u % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        have hupos : 0 < u % p := Nat.pos_of_ne_zero humod
        have hult : u % p < p := Nat.mod_lt u hp.pos
        have hmem : p - u % p ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico]; omega
        rw [Finset.sum_eq_single (p - u % p)]
        · rw [if_pos]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
          have : p - u % p + u % p = p := Nat.sub_add_cancel hult.le
          rw [Nat.mod_eq_of_lt (by omega : p - u % p < p), this, Nat.mod_self]
        · intro a ha hne
          rw [Finset.mem_Ico] at ha
          rw [if_neg]
          intro hdvd
          have hdvd2 : p ∣ a + u % p := by
            have hde := Nat.div_add_mod u p
            have hd1 : p ∣ p * (u / p) := dvd_mul_right p _
            have : a + u = p * (u / p) + (a + u % p) := by omega
            rw [this] at hdvd
            exact (Nat.dvd_add_right hd1).mp hdvd
          obtain ⟨k, hk⟩ := hdvd2
          have hk1 : k = 1 := by nlinarith
          subst hk1
          omega
        · intro hnot; exact absurd hmem hnot
      calc ∑ u ∈ S, ∑ a ∈ Finset.Ico 1 p, (if p ∣ a + u then 1 else 0)
          = ∑ _u ∈ S, 1 := Finset.sum_congr rfl h1
        _ = S.card := by simp
    have hIco : (Finset.Ico 1 p).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.two_le⟩⟩
    have hex : ∃ r ∈ Finset.Ico 1 p, S.card ≤ (p - 1) * (S.filter (fun u => p ∣ r + u)).card := by
      by_contra hcon
      push Not at hcon
      have hlt : ∑ a ∈ Finset.Ico 1 p, (p - 1) * (S.filter (fun u => p ∣ a + u)).card <
          ∑ _a ∈ Finset.Ico 1 p, S.card := Finset.sum_lt_sum_of_nonempty hIco hcon
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨r, hr_mem, hr_le⟩ := hex
    rw [Finset.mem_Ico] at hr_mem
    refine ⟨r, Nat.not_dvd_of_pos_of_lt hr_mem.1 hr_mem.2, ?_⟩
    have hpart : (S.filter (fun u => ¬ p ∣ r + u)).card + (S.filter (fun u => p ∣ r + u)).card = S.card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ x ∈ S, ((if ¬p ∣ r + x then 1 else 0) + if p ∣ r + x then 1 else 0)
          = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
        _ = S.card := by simp
    have hsub : (p : ℝ) * ((S.filter (fun u => p ∣ r + u)).card : ℝ) ≥ S.card := by
      have h1 : S.card ≤ p * (S.filter (fun u => p ∣ r + u)).card := by
        calc S.card ≤ (p - 1) * (S.filter (fun u => p ∣ r + u)).card := hr_le
          _ ≤ p * (S.filter (fun u => p ∣ r + u)).card := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
      exact_mod_cast h1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpartR : ((S.filter (fun u => ¬ p ∣ r + u)).card : ℝ) =
        S.card - ((S.filter (fun u => p ∣ r + u)).card : ℝ) := by
      have : (S.filter (fun u => ¬ p ∣ r + u)).card = S.card - (S.filter (fun u => p ∣ r + u)).card := by omega
      rw [this, Nat.cast_sub (Finset.card_filter_le _ _)]
    rw [hpartR]
    have hmul : (p : ℝ) * (S.card - ((S.filter (fun u => p ∣ r + u)).card : ℝ)) ≤ (p - 1) * S.card := by
      linarith
    have hmul2 : (S.card - ((S.filter (fun u => p ∣ r + u)).card : ℝ)) ≤ ((p - 1) / p : ℝ) * S.card := by
      calc (S.card - ((S.filter (fun u => p ∣ r + u)).card : ℝ))
          ≤ ((p - 1) * S.card) / p := (le_div_iff₀ hp_pos).mpr (by linarith)
        _ = ((p - 1) / p : ℝ) * S.card := by ring
    have heq : (1 - (1 : ℝ) / p) = (p - 1) / p := by
      field_simp
    rwa [heq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    refine ⟨1, ?_, by simp⟩
    exact Nat.Prime.not_dvd_one hp

private lemma greedy_residue_finset (P S : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ P, ∀ u ∈ S, ¬ p ∣ u) :
    ∃ r : ℕ → ℕ, (∀ p ∈ P, ¬ p ∣ r p) ∧
      ((S.filter (fun u => ∀ p ∈ P, ¬ p ∣ r p + u)).card : ℝ) ≤
        (S.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 1, by simp, by simp⟩
  | @insert p P hp_not ih =>
      have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
      have hS' : ∀ q ∈ P, ∀ u ∈ S, ¬ q ∣ u := fun q hq u hu => hS q (Finset.mem_insert_of_mem hq) u hu
      obtain ⟨r', hr'1, hr'2⟩ := ih hP' hS'
      let S' := S.filter (fun u => ∀ q ∈ P, ¬ q ∣ r' q + u)
      have hpp : p.Prime := hP p (Finset.mem_insert_self p P)
      have hSp : ∀ u ∈ S', ¬ p ∣ u := fun u hu =>
        hS p (Finset.mem_insert_self p P) u (Finset.mem_filter.mp hu).1
      obtain ⟨rp, hrp1, hrp2⟩ := greedy_residue_single p hpp S' hSp
      refine ⟨Function.update r' p rp, ?_, ?_⟩
      · intro q hq
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · simpa using hrp1
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp_not)]
          exact hr'1 q hq
      · have hfilt : S.filter (fun u => ∀ q ∈ insert p P, ¬ q ∣ Function.update r' p rp q + u) =
            S'.filter (fun u => ¬ p ∣ rp + u) := by
          ext u
          simp only [Finset.mem_filter, S', Finset.mem_insert]
          constructor
          · rintro ⟨hu, hall⟩
            refine ⟨⟨hu, fun q hq => ?_⟩, ?_⟩
            · have hne : q ≠ p := ne_of_mem_of_not_mem hq hp_not
              simpa [Function.update_of_ne hne] using hall q (Or.inr hq)
            · simpa using hall p (Or.inl rfl)
          · rintro ⟨⟨hu, hP_u⟩, hp_u⟩
            refine ⟨hu, fun q hq => ?_⟩
            rcases hq with rfl | hq
            · simpa using hp_u
            · have hne : q ≠ p := ne_of_mem_of_not_mem hq hp_not
              simpa [Function.update_of_ne hne] using hP_u q hq
        rw [hfilt, Finset.prod_insert hp_not]
        have hnonneg : (0 : ℝ) ≤ 1 - (1 : ℝ) / p := by
          have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
          have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ this (by positivity)
          linarith
        calc ((S'.filter (fun u => ¬ p ∣ rp + u)).card : ℝ)
            ≤ (1 - (1 : ℝ) / p) * (S'.card : ℝ) := hrp2
          _ ≤ (1 - (1 : ℝ) / p) * ((S.card : ℝ) * ∏ q ∈ P, (1 - (1 : ℝ) / q)) :=
              mul_le_mul_of_nonneg_left hr'2 hnonneg
          _ = (S.card : ℝ) * ((1 - (1 : ℝ) / p) * ∏ q ∈ P, (1 - (1 : ℝ) / q)) := by ring

private lemma greedy_matching (S L : Finset ℕ) (K : ℕ) (bad : ℕ → Finset ℕ)
    (hbad : ∀ u ∈ S, (bad u).card ≤ K) (hcard : S.card + K ≤ L.card) :
    ∃ φ : ℕ → ℕ, Set.InjOn φ S ∧ ∀ u ∈ S, φ u ∈ L ∧ φ u ∉ bad u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert u S' hu ih =>
      have hbad' : ∀ v ∈ S', (bad v).card ≤ K := fun v hv => hbad v (Finset.mem_insert_of_mem hv)
      have hcard_ins : (insert u S').card = S'.card + 1 := Finset.card_insert_of_notMem hu
      have hcard' : S'.card + K ≤ L.card := by omega
      obtain ⟨φ', hinj', hmem'⟩ := ih hbad' hcard'
      let used : Finset ℕ := S'.image φ' ∪ bad u
      have hused : used.card < L.card := by
        calc used.card ≤ (S'.image φ').card + (bad u).card := Finset.card_union_le _ _
          _ ≤ S'.card + K := add_le_add Finset.card_image_le (hbad u (Finset.mem_insert_self u S'))
          _ < S'.card + 1 + K := by omega
          _ = (insert u S').card + K := by omega
          _ ≤ L.card := hcard
      have hne : (L \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have := Finset.card_sdiff_add_card_inter L used
        have hs0 : (L \ used).card = 0 := by simp [h0]
        have hinter : (L ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨p, hp⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or] at hp
      have hp_not_img : ∀ x ∈ S', φ' x ≠ p := fun x hx h => hp.2.1 ⟨x, hx, h⟩
      refine ⟨Function.update φ' u p, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hy hu)] at hxy
          exact absurd hxy.symm (hp_not_img y hy)
        · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx hu)] at hxy
          exact absurd hxy (hp_not_img x hx)
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hu),
            Function.update_of_ne (ne_of_mem_of_not_mem hy hu)] at hxy
          exact hinj' hx hy hxy
      · intro v hv
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · simpa using ⟨hp.1, hp.2.2⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
          exact hmem' v hv

private lemma exists_not_modEq {α : Type*} [Fintype α] (p : ℕ) (hp : Fintype.card α < p)
    (f : α → ℕ) : ∃ v : ℕ, ∀ a : α, ¬ Nat.ModEq p (f a) v := by
  classical
  have hcard : ((Finset.univ : Finset α).image (fun a => f a % p)).card < (Finset.range p).card := by
    calc ((Finset.univ : Finset α).image (fun a => f a % p)).card
        ≤ (Finset.univ : Finset α).card := Finset.card_image_le
      _ = Fintype.card α := Finset.card_univ
      _ < p := hp
      _ = (Finset.range p).card := (Finset.card_range p).symm
  have hne : ((Finset.range p) \ (Finset.univ : Finset α).image (fun a => f a % p)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := Finset.card_sdiff_add_card_inter (Finset.range p) ((Finset.univ : Finset α).image (fun a => f a % p))
    have h2 : (Finset.range p \ (Finset.univ : Finset α).image (fun a => f a % p)).card = 0 := by simp [h0]
    have h3 : (Finset.range p ∩ (Finset.univ : Finset α).image (fun a => f a % p)).card ≤
        ((Finset.univ : Finset α).image (fun a => f a % p)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hv
  refine ⟨v, fun a hmod => hv.2 ⟨a, Finset.mem_univ a, ?_⟩⟩
  rw [Nat.ModEq] at hmod
  rw [hmod, Nat.mod_eq_of_lt hv.1]

private lemma dvd_pred_mul_add_iff (p : ℕ) (hp : 0 < p) (u v : ℕ) :
    p ∣ (p - 1) * u + v ↔ Nat.ModEq p v u := by
  rw [Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast [hp]
  have h1 : ((p : ℤ) - 1) * (u : ℤ) + (v : ℤ) = (p : ℤ) * u + ((v : ℤ) - u) := by ring
  rw [h1, dvd_add_right (dvd_mul_right (p : ℤ) u)]
  rw [show ((v : ℤ) - u) = -((u : ℤ) - v) by ring, dvd_neg]

private lemma dvd_pred_mul_add_avoid_iff (p : ℕ) (hp : 0 < p) (rp fa : ℕ) :
    p ∣ rp + fa ↔ Nat.ModEq p fa ((p - 1) * rp) := by
  rw [Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast [hp]
  have h1 : ((p : ℤ) - 1) * (rp : ℤ) - (fa : ℤ) = (p : ℤ) * rp + (-(rp : ℤ) - fa) := by ring
  rw [h1, dvd_add_right (dvd_mul_right (p : ℤ) rp)]
  rw [show (-(rp : ℤ) - fa) = -((rp : ℤ) + fa) by ring]
  exact dvd_neg.symm

private lemma dvd_abs_diff_of_dvd_pred_mul_add (p : ℕ) (hp : 0 < p) (u v : ℕ)
    (h : p ∣ (p - 1) * u + v) : p ∣ (if u ≤ v then v - u else u - v) := by
  rw [dvd_pred_mul_add_iff p hp, Nat.modEq_iff_dvd] at h
  rw [← Int.natCast_dvd_natCast]
  split_ifs with huv
  · push_cast [huv]
    rw [show (v : ℤ) - u = -((u : ℤ) - v) by ring]
    exact h.neg_right
  · have hvu : v ≤ u := Nat.le_of_not_ge huv
    push_cast [hvu]
    exact h

open Classical in
private lemma smooth_zpow_card_le (z Z W : ℕ) (hZ : Z = 1 ∨ Z.Prime) :
    ((Finset.Icc 1 z).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ W ∨ p = Z)).card ≤
      (Nat.log 2 z + 1) * (2 ^ (W + 1).primesBelow.card * z.sqrt) := by
  let T : Finset ℕ := (Finset.Icc 1 z).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ W ∨ p = Z)
  have hsub : T ⊆ ((Finset.range (Nat.log 2 z + 1)) ×ˢ Nat.smoothNumbersUpTo z (W + 1)).image
      (fun p => Z ^ p.1 * p.2) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨hu1, huz⟩, hfac⟩
    rw [Finset.mem_image]
    rcases hZ with rfl | hZp
    · refine ⟨(0, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩, by simp⟩
      rw [Nat.mem_smoothNumbersUpTo]
      refine ⟨huz, Nat.mem_smoothNumbers.mpr ⟨by omega, fun p hp => ?_⟩⟩
      rcases hfac p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp) with hpW | hp1
      · omega
      · exact absurd hp1 (Nat.prime_of_mem_primeFactorsList hp).ne_one
    · let j := u.factorization Z
      let s := u / Z ^ j
      have hdvd : Z ^ j ∣ u := Nat.ordProj_dvd u Z
      have hmul : Z ^ j * s = u := Nat.mul_div_cancel' hdvd
      have hj_pow : 2 ^ j ≤ z := by
        have h2Z : 2 ^ j ≤ Z ^ j := Nat.pow_le_pow_left hZp.two_le j
        have hZu : Z ^ j ≤ u := Nat.le_of_dvd (by omega) hdvd
        exact h2Z.trans (hZu.trans huz)
      have hj_lt : j < Nat.log 2 z + 1 :=
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hj_pow)
      have hs_pos : s ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hs_le : s ≤ z := (Nat.div_le_self u (Z ^ j)).trans huz
      have hs_smooth : s ∈ Nat.smoothNumbers (W + 1) := by
        rw [Nat.mem_smoothNumbers]
        refine ⟨hs_pos, fun p hp => ?_⟩
        have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
        have hps : p ∣ s := Nat.dvd_of_mem_primeFactorsList hp
        have hpu : p ∣ u := hps.trans (Nat.div_dvd_of_dvd hdvd)
        rcases hfac p hpp hpu with hpW | hpZ
        · omega
        · exfalso
          rw [hpZ] at hps
          have hpow1 : Z ^ (j + 1) ∣ u := by
            rw [pow_succ, ← hmul]
            exact mul_dvd_mul_left (Z ^ j) hps
          have hle1 : j + 1 ≤ u.factorization Z :=
            (hZp.pow_dvd_iff_le_factorization (by omega)).mp hpow1
          omega
      exact ⟨(j, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt,
        Nat.mem_smoothNumbersUpTo.mpr ⟨hs_le, hs_smooth⟩⟩, hmul⟩
  calc T.card ≤ (((Finset.range (Nat.log 2 z + 1)) ×ˢ Nat.smoothNumbersUpTo z (W + 1)).image
          (fun p => Z ^ p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range (Nat.log 2 z + 1)) ×ˢ Nat.smoothNumbersUpTo z (W + 1)).card := Finset.card_image_le
    _ = (Nat.log 2 z + 1) * #(Nat.smoothNumbersUpTo z (W + 1)) := by
        rw [Finset.card_product, Finset.card_range]
    _ ≤ (Nat.log 2 z + 1) * (2 ^ (W + 1).primesBelow.card * z.sqrt) :=
        Nat.mul_le_mul_left _ (Nat.smoothNumbersUpTo_card_le z (W + 1))

private lemma eventually_smooth_zpow_bound (C : ℝ) (hC : 0 < C) (W : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ z : ℕ, (z : ℝ) ≤ C * y →
      ((Nat.log 2 z + 1 : ℕ) : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (z.sqrt : ℝ) ≤
        (Real.log 2 / 16) * (y / Real.log y) := by
  let K0 : ℝ := ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * Real.sqrt C
  have h1 : ∀ᶠ y : ℝ in atTop, 1 < y := eventually_gt_atTop 1
  have h2 : ∀ᶠ y : ℝ in atTop, 0 < Real.log y :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have h3 : ∀ᶠ y : ℝ in atTop, Real.log y / y ^ (1 / 4 : ℝ) ≤ 1 :=
    (tendsto_log_div_rpow (1 / 4) (by norm_num)).eventually (eventually_le_nhds (by positivity))
  have h4 : ∀ᶠ y : ℝ in atTop, Real.log y / y ^ (1 / 8 : ℝ) ≤ Real.log 2 / 2 :=
    (tendsto_log_div_rpow (1 / 8) (by norm_num)).eventually (eventually_le_nhds (by positivity))
  have h5 : ∀ᶠ y : ℝ in atTop, (Real.log C / Real.log 2 + 1 : ℝ) ≤ (1 / 2 : ℝ) * y ^ (1 / 8 : ℝ) := by
    have hinv : Tendsto (fun y : ℝ => y ^ (1 / 8 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact hinv.eventually (eventually_ge_atTop (2 * (Real.log C / Real.log 2 + 1))) |>.mono fun y hy => by linarith
  have h6 : ∀ᶠ y : ℝ in atTop, (16 * K0 / Real.log 2 : ℝ) ≤ y ^ (1 / 8 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually (eventually_ge_atTop (16 * K0 / Real.log 2))
  filter_upwards [h1, h2, h3, h4, h5, h6] with y hy1 hy2 hy3 hy4 hy5 hy6 z hz
  by_cases hz0 : z = 0
  · subst hz0
    simp only [Nat.sqrt_zero, Nat.cast_zero, mul_zero]
    positivity
  · have hz_pos : 0 < z := Nat.pos_of_ne_zero hz0
    have hy_pos : 0 < y := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz_le : ((Nat.log 2 z + 1 : ℕ) : ℝ) ≤ y ^ (1 / 8 : ℝ) := by
      have hpow : ((2 : ℝ) ^ Nat.log 2 z) ≤ (z : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hz0
      have hpow_le : (Nat.log 2 z : ℝ) * Real.log 2 ≤ Real.log (C * y) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (hpow.trans hz)
      have hnat_log : (Nat.log 2 z : ℝ) ≤ Real.log (C * y) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hpow_le
      have hlog_y8 : Real.log y ≤ (Real.log 2 / 2) * y ^ (1 / 8 : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hy4
      calc ((Nat.log 2 z + 1 : ℕ) : ℝ) = (Nat.log 2 z : ℝ) + 1 := by push_cast; ring
        _ ≤ Real.log (C * y) / Real.log 2 + 1 := by linarith
        _ = Real.log y / Real.log 2 + (Real.log C / Real.log 2 + 1) := by
            rw [Real.log_mul hC.ne' hy_pos.ne']; ring
        _ ≤ (1 / 2 : ℝ) * y ^ (1 / 8 : ℝ) + (1 / 2 : ℝ) * y ^ (1 / 8 : ℝ) := by
            refine add_le_add ?_ hy5
            exact (div_le_iff₀ hlog2_pos).mpr (by linarith)
        _ = y ^ (1 / 8 : ℝ) := by ring
    have hsqrt_le : (z.sqrt : ℝ) ≤ Real.sqrt C * y ^ (1 / 2 : ℝ) := by
      have hsq : (z.sqrt : ℝ) ≤ Real.sqrt z :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le z)
      calc (z.sqrt : ℝ) ≤ Real.sqrt z := hsq
        _ ≤ Real.sqrt (C * y) := Real.sqrt_le_sqrt hz
        _ = Real.sqrt C * Real.sqrt y := Real.sqrt_mul hC.le y
        _ = Real.sqrt C * y ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (x := y)]
    have hy_div_ge : y ^ (3 / 4 : ℝ) ≤ y / Real.log y := by
      have hly : Real.log y ≤ y ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < y ^ (1 / 4 : ℝ))).mp hy3
        linarith
      rw [le_div_iff₀ hy2]
      calc y ^ (3 / 4 : ℝ) * Real.log y
          ≤ y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hly (by positivity)
        _ = y ^ ((3 / 4 : ℝ) + (1 / 4 : ℝ)) := (Real.rpow_add hy_pos _ _).symm
        _ = y := by norm_num
    have hK_le : K0 * y ^ (1 / 8 : ℝ) ≤ (Real.log 2 / 16) * y ^ (1 / 4 : ℝ) := by
      have h16 : K0 ≤ (Real.log 2 / 16) * y ^ (1 / 8 : ℝ) := by
        calc K0 = (Real.log 2 / 16) * (16 * K0 / Real.log 2) := by field_simp
          _ ≤ (Real.log 2 / 16) * y ^ (1 / 8 : ℝ) := by
              gcongr
      calc K0 * y ^ (1 / 8 : ℝ)
          ≤ ((Real.log 2 / 16) * y ^ (1 / 8 : ℝ)) * y ^ (1 / 8 : ℝ) := by
              gcongr
        _ = (Real.log 2 / 16) * (y ^ (1 / 8 : ℝ) * y ^ (1 / 8 : ℝ)) := by ring
        _ = (Real.log 2 / 16) * y ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    calc ((Nat.log 2 z + 1 : ℕ) : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (z.sqrt : ℝ)
        ≤ y ^ (1 / 8 : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (Real.sqrt C * y ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = K0 * y ^ (1 / 8 : ℝ) * y ^ (1 / 2 : ℝ) := by simp [K0]; ring
      _ ≤ (Real.log 2 / 16) * y ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (Real.log 2 / 16) * (y ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
      _ = (Real.log 2 / 16) * y ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hy_pos]; norm_num
      _ ≤ (Real.log 2 / 16) * (y / Real.log y) := by
          gcongr

private lemma construct_h
    (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) (β : Fin 9 → ℝ) (hβ0 : ∀ i, 0 ≤ β i)
    (hβmono : StrictMono β) (η Δ η₁ C : ℝ) (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ η)
    (hη₁_Δ : η₁ ≤ Δ / 4) (hΔ_gap : ∀ a b : Fin 9, a < b → β a + Δ ≤ β b)
    (hC_eq : C = (β 8 + ε + η + 1) / ε)
    (M W P₀ : ℕ) (hMW : M ≤ W) (h2W : 2 ≤ W) (hP₀_pos : 0 < P₀)
    (hP₀_dvd : ∀ p : ℕ, p.Prime → p ≤ W → p ∣ P₀)
    (hP₀_fac : ∀ p : ℕ, p.Prime → p ∣ P₀ → p ≤ W)
    (hM_ge : (2 * ((K : ℝ) + 1) * (β 8 + ε) / η₁ + 1 + K) ≤ M)
    (N : ℕ) (hlogN_pos : 0 < Real.log N)
    (hP₀_le_T : (P₀ : ℝ) ≤ η₁ * Real.log N / ((K : ℝ) + 1))
    (hz_le_N : (β 8 + ε + η) * Real.log N ≤ N)
    (hyW : (W : ℝ) < ε * Real.log N) :
    let y : ℝ := ε * Real.log N
    let z : ℕ := ⌊(β 8 + ε + η) * Real.log N⌋₊
    ∃ h : Fin 9 × Fin K → ℕ,
      z ≤ N ∧ (z : ℝ) ≤ C * y ∧
      Function.Injective h ∧ (∀ a, 0 < h a ∧ h a ≤ z) ∧
      (∀ a b, a.1 < b.1 → h a < h b) ∧
      (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ y) ∧
      (∀ a, ∀ p : ℕ, p.Prime → p ∣ h a → p ≤ W) ∧
      (∀ a, ∀ p : ℕ, p.Prime → p ≤ W → p ∣ h a) ∧
      (∀ a, |(h a : ℝ) / Real.log N - (β a.1 + ε)| ≤ η) := by
  intro y z
  have hη_pos : 0 < η := hη₁_pos.trans_le hη₁_le
  have hβ8 : 0 ≤ β 8 := hβ0 8
  have hP₀_R : (0 : ℝ) < P₀ := Nat.cast_pos.mpr hP₀_pos
  have hz_N : z ≤ N := Nat.floor_le_of_le hz_le_N
  have hz_Cy : (z : ℝ) ≤ C * y := by
    have h1 : (z : ℝ) ≤ (β 8 + ε + η) * Real.log N := Nat.floor_le (by positivity)
    have h2 : (β 8 + ε + η) * Real.log N ≤ C * y := by
      have : C * y = (β 8 + ε + η + 1) * Real.log N := by
        rw [hC_eq]; simp only [y]; field_simp
      linarith
    exact h1.trans h2
  let T : ℝ := η₁ * Real.log N / ((K : ℝ) + 1)
  have hT_pos : 0 < T := by positivity
  let k : ℕ := Nat.log 2 ⌊T / P₀⌋₊
  let Q : ℕ := 2 ^ k * P₀
  have hQ_pos : 0 < Q := Nat.mul_pos (pow_pos (by norm_num) k) hP₀_pos
  have hTP_ge1 : 1 ≤ ⌊T / P₀⌋₊ :=
    Nat.le_floor (by simpa [T] using (one_le_div hP₀_R).mpr hP₀_le_T)
  have hQ_le_T : (Q : ℝ) ≤ T := by
    have hlog2 : 2 ^ k ≤ ⌊T / P₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ T / P₀ := (Nat.cast_le.mpr hlog2).trans (Nat.floor_le (by positivity))
    calc (Q : ℝ) = ((2 ^ k : ℕ) : ℝ) * P₀ := by push_cast [Q]; ring
      _ ≤ (T / P₀) * P₀ := mul_le_mul_of_nonneg_right h1 hP₀_R.le
      _ = T := div_mul_cancel₀ T hP₀_R.ne'
  have hT_lt_2Q : T / 2 < (Q : ℝ) := by
    have hlt : ⌊T / P₀⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hltR : T / P₀ < ((2 ^ (k + 1) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one (T / P₀)).trans_le (by exact_mod_cast hlt)
    have h2Q : T < 2 * (Q : ℝ) := by
      calc T = (T / P₀) * P₀ := (div_mul_cancel₀ T hP₀_R.ne').symm
        _ < ((2 ^ (k + 1) : ℕ) : ℝ) * P₀ := mul_lt_mul_of_pos_right hltR hP₀_R
        _ = 2 * (Q : ℝ) := by push_cast [Q, pow_succ]; ring
    linarith
  have hQ_fac : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ W := by
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with hp2 | hpP
    · rw [(Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2) |>.resolve_left hp.ne_one]
      exact h2W
    · exact hP₀_fac p hp hpP
  let c_val : Fin 9 → Fin K → ℕ := fun i j => ⌈(β i + ε) * Real.log N / Q⌉₊ + j.1
  let h : Fin 9 × Fin K → ℕ := fun a => Q * c_val a.1 a.2
  have hQ_R : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hc_bounds : ∀ i j, 1 ≤ c_val i j ∧ c_val i j ≤ M := by
    intro i j
    have hnum_pos : 0 < (β i + ε) * Real.log N / Q :=
      div_pos (mul_pos (by linarith [hβ0 i]) hlogN_pos) hQ_R
    have hge1 : 1 ≤ c_val i j := Nat.le_add_right_of_le (Nat.ceil_pos.mpr hnum_pos)
    have hβi_le : β i ≤ β 8 := hβmono.monotone (Fin.le_last i)
    have hdiv_lt : (β i + ε) * Real.log N / Q < 2 * ((K : ℝ) + 1) * (β 8 + ε) / η₁ := by
      have h1 : (β i + ε) * Real.log N ≤ (β 8 + ε) * Real.log N :=
        mul_le_mul_of_nonneg_right (by linarith) hlogN_pos.le
      calc (β i + ε) * Real.log N / Q
          ≤ (β 8 + ε) * Real.log N / Q := div_le_div_of_nonneg_right h1 hQ_R.le
        _ < (β 8 + ε) * Real.log N / (T / 2) :=
            div_lt_div_of_pos_left (mul_pos (by linarith) hlogN_pos) (by positivity) hT_lt_2Q
        _ = 2 * ((K : ℝ) + 1) * (β 8 + ε) / η₁ := by
            simp only [T]; field_simp
    have hj_lt : (j.1 : ℝ) ≤ K := by exact_mod_cast j.2.le
    have hceil_lt : (⌈(β i + ε) * Real.log N / Q⌉₊ : ℝ) < (β i + ε) * Real.log N / Q + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc_le : (c_val i j : ℝ) ≤ M := by
      push_cast [c_val]
      linarith
    exact ⟨hge1, by exact_mod_cast hc_le⟩
  have hh_approx : ∀ a : Fin 9 × Fin K,
      (β a.1 + ε) * Real.log N ≤ (h a : ℝ) ∧ (h a : ℝ) < (β a.1 + ε + η₁) * Real.log N := by
    intro a
    have hlo : (β a.1 + ε) * Real.log N / Q ≤ ⌈(β a.1 + ε) * Real.log N / Q⌉₊ := Nat.le_ceil _
    have hhi : (⌈(β a.1 + ε) * Real.log N / Q⌉₊ : ℝ) < (β a.1 + ε) * Real.log N / Q + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith [hβ0 a.1]) hlogN_pos.le) hQ_R.le)
    have hj_le : (a.2.1 : ℝ) ≤ K := by exact_mod_cast a.2.2.le
    have hQ_K : (Q : ℝ) * ((K : ℝ) + 1) ≤ η₁ * Real.log N :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hQ_le_T
    constructor
    · calc (β a.1 + ε) * Real.log N
          = (Q : ℝ) * ((β a.1 + ε) * Real.log N / Q) := by field_simp
        _ ≤ (Q : ℝ) * (⌈(β a.1 + ε) * Real.log N / Q⌉₊ : ℝ) := by gcongr
        _ ≤ (Q : ℝ) * ((⌈(β a.1 + ε) * Real.log N / Q⌉₊ : ℝ) + a.2.1) := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) a.2.1]
        _ = (h a : ℝ) := by push_cast [h, c_val]; ring
    · have hsum_lt : (⌈(β a.1 + ε) * Real.log N / Q⌉₊ : ℝ) + a.2.1 <
          (β a.1 + ε) * Real.log N / Q + 1 + K := add_lt_add_of_lt_of_le hhi hj_le
      calc (h a : ℝ)
          = (Q : ℝ) * ((⌈(β a.1 + ε) * Real.log N / Q⌉₊ : ℝ) + a.2.1) := by push_cast [h, c_val]; ring
        _ < (Q : ℝ) * ((β a.1 + ε) * Real.log N / Q + 1 + K) := mul_lt_mul_of_pos_left hsum_lt hQ_R
        _ = (β a.1 + ε) * Real.log N + (Q : ℝ) * ((K : ℝ) + 1) := by field_simp; ring
        _ ≤ (β a.1 + ε) * Real.log N + η₁ * Real.log N := by linarith
        _ = (β a.1 + ε + η₁) * Real.log N := by ring
  refine ⟨h, hz_N, hz_Cy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq1 | hgt
    · have hh : (h a : ℝ) < (h b : ℝ) := by
        calc (h a : ℝ) < (β a.1 + ε + η₁) * Real.log N := (hh_approx a).2
          _ ≤ (β b.1 + ε) * Real.log N :=
              mul_le_mul_of_nonneg_right (by linarith [hΔ_gap a.1 b.1 hlt]) hlogN_pos.le
          _ ≤ (h b : ℝ) := (hh_approx b).1
      exact absurd hab ((by exact_mod_cast hh : h a < h b).ne)
    · have hceq : c_val a.1 a.2 = c_val b.1 b.2 := Nat.mul_left_cancel hQ_pos hab
      rw [heq1] at hceq
      exact Prod.ext heq1 (Fin.ext (by simp only [c_val] at hceq; omega))
    · have hh : (h b : ℝ) < (h a : ℝ) := by
        calc (h b : ℝ) < (β b.1 + ε + η₁) * Real.log N := (hh_approx b).2
          _ ≤ (β a.1 + ε) * Real.log N :=
              mul_le_mul_of_nonneg_right (by linarith [hΔ_gap b.1 a.1 hgt]) hlogN_pos.le
          _ ≤ (h a : ℝ) := (hh_approx a).1
      exact absurd hab.symm ((by exact_mod_cast hh : h b < h a).ne)
  · intro a
    refine ⟨Nat.mul_pos hQ_pos (hc_bounds a.1 a.2).1, Nat.le_floor ?_⟩
    have hβa : β a.1 ≤ β 8 := hβmono.monotone (Fin.le_last a.1)
    have h1 := (hh_approx a).2
    have h2 : (β a.1 + ε + η₁) * Real.log N ≤ (β 8 + ε + η) * Real.log N :=
      mul_le_mul_of_nonneg_right (by linarith) hlogN_pos.le
    exact (h1.trans_le h2).le
  · intro a b hab
    exact_mod_cast calc (h a : ℝ)
        < (β a.1 + ε + η₁) * Real.log N := (hh_approx a).2
      _ ≤ (β b.1 + ε) * Real.log N :=
          mul_le_mul_of_nonneg_right (by linarith [hΔ_gap a.1 b.1 hab]) hlogN_pos.le
      _ ≤ (h b : ℝ) := (hh_approx b).1
  · intro a b hab p hp hdiv
    have hcb : c_val a.1 a.2 < c_val b.1 b.2 := (Nat.mul_lt_mul_left hQ_pos).mp hab
    have hsub_eq : h b - h a = Q * (c_val b.1 b.2 - c_val a.1 a.2) := by
      simp only [h]; rw [Nat.mul_sub_left_distrib]
    rw [hsub_eq] at hdiv
    have hpW : p ≤ W := by
      rcases hp.dvd_mul.mp hdiv with hpQ | hpc
      · exact hQ_fac p hp hpQ
      · have hcle : c_val b.1 b.2 - c_val a.1 a.2 ≤ M := (Nat.sub_le _ _).trans (hc_bounds b.1 b.2).2
        exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hcb) hpc).trans (hcle.trans hMW)
    exact (Nat.cast_le.mpr hpW).trans hyW.le
  · intro a p hp hdiv
    rcases hp.dvd_mul.mp hdiv with hpQ | hpc
    · exact hQ_fac p hp hpQ
    · exact (Nat.le_of_dvd (hc_bounds a.1 a.2).1 hpc).trans ((hc_bounds a.1 a.2).2.trans hMW)
  · intro a p hp hpW
    exact (hP₀_dvd p hp hpW).trans ((dvd_mul_left P₀ (2 ^ k)).trans (dvd_mul_right Q (c_val a.1 a.2)))
  · intro a
    have h1 : β a.1 + ε ≤ (h a : ℝ) / Real.log N := (le_div_iff₀ hlogN_pos).mpr (hh_approx a).1
    have h2 : (h a : ℝ) / Real.log N < β a.1 + ε + η₁ := (div_lt_iff₀ hlogN_pos).mpr (hh_approx a).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma solve_for_N_Z
    (K : ℕ) (C M₀ : ℝ) (hC_pos : 0 < C) (hM₀_eq : M₀ = 5 * (⌊8 * C⌋₊ : ℝ) * C * Real.log 2)
    (W : ℕ) (hAW : ⌊8 * C⌋₊ ≤ W)
    (hW_prod : ∏ p ∈ (Finset.Ioc ⌊8 * C⌋₊ W).filter Nat.Prime, (1 - (1 : ℝ) / p) ≤
      Real.log 2 / (16 * (M₀ + 1)))
    (Z : ℕ) (y : ℝ) (z : ℕ) (h : Fin 9 × Fin K → ℕ)
    (hy64C : 64 * C < y) (hy8W : 8 * (W : ℝ) < y) (hy72K : 8 * (9 * (K : ℝ)) < y)
    (hy_log_pos : 0 < Real.log y)
    (hwin : (Real.log 2 / 4 : ℝ) * (y / Real.log y) ≤
      (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ))
    (hpi_Cy : (Nat.primeCounting ⌊C * y⌋₊ : ℝ) ≤ (5 * C * Real.log 2) * (y / Real.log y))
    (hsmooth_bd : ((Nat.log 2 z + 1 : ℕ) : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (z.sqrt : ℝ) ≤
      (Real.log 2 / 16) * (y / Real.log y))
    (h9K_bd : ((9 * K + 2 : ℕ) : ℝ) ≤ (Real.log 2 / 8) * (y / Real.log y))
    (hz_Cy : (z : ℝ) ≤ C * y)
    (hZ_p : Z = 1 ∨ Z.Prime) (hZ_big : Z = 1 ∨ (W < Z ∧ 9 * K < Z))
    (hh_pos_le_z : ∀ a, 0 < h a ∧ h a ≤ z)
    (hh_fac : ∀ a, ∀ p : ℕ, p.Prime → p ∣ h a → p ≤ W)
    (hh_dvd : ∀ a, ∀ p : ℕ, p.Prime → p ≤ W → p ∣ h a) :
    ∃ r : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → ∃ v : ℕ, ∀ a, ¬ Nat.ModEq p (h a) v) ∧
      (∀ a p, (p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ y) → ¬ p ∣ r p + h a) ∧
      (∀ u : ℕ, 0 < u → u ≤ z → (∀ a, h a ≠ u) →
        ∃ p, (p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ y) ∧ p ∣ r p + u) := by
  classical
  let A : ℕ := ⌊8 * C⌋₊
  have hy_pos : 0 < y := by nlinarith
  have hM₀_nonneg : 0 ≤ M₀ := by
    rw [hM₀_eq]
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  let P : Finset ℕ := (Finset.Ioc A W).filter Nat.Prime
  let S_mq : Finset ℕ := (Finset.Icc 1 z).filter
    (fun u => ∃ q : ℕ, q.Prime ∧ ⌊y / 8⌋₊ < q ∧ q ≠ Z ∧ q ∣ u)
  have hS_mq_coprime : ∀ p ∈ P, ∀ u ∈ S_mq, ¬ p ∣ u := by
    intro p hp u hu hpu
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨hu1, huz⟩, ⟨q, hq, hqy, _, hqu⟩⟩
    let m := u / q
    have hum : m * q = u := Nat.div_mul_cancel hqu
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hu1 hqu) hq.pos
    have hqy_real : y / 8 < (q : ℝ) := by
      by_contra hle; push Not at hle
      have : q ≤ ⌊y / 8⌋₊ := Nat.le_floor hle
      omega
    have hm_le_A : m ≤ A := by
      refine Nat.le_floor ?_
      have huCy : (m : ℝ) * (y / 8) < C * y := by
        calc (m : ℝ) * (y / 8) < (m : ℝ) * q := mul_lt_mul_of_pos_left hqy_real (by positivity)
          _ = (u : ℝ) := by exact_mod_cast hum
          _ ≤ (z : ℝ) := by exact_mod_cast huz
          _ ≤ C * y := hz_Cy
      nlinarith
    rcases hp.2.dvd_mul.mp (hum ▸ hpu) with hpm | hpq
    · exact Nat.not_dvd_of_pos_of_lt hm1 (hm_le_A.trans_lt hp.1.1) hpm
    · have hpq_eq : p = q := (Nat.dvd_prime hq).mp hpq |>.resolve_left hp.2.ne_one
      have hW_y8 : W ≤ ⌊y / 8⌋₊ := Nat.le_floor (by linarith)
      omega
  have hS_mq_card : (S_mq.card : ℝ) ≤ M₀ * (y / Real.log y) := by
    have hsub : S_mq ⊆ ((Finset.Icc 1 A) ×ˢ Nat.primesLE z).image (fun x => x.1 * x.2) := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      rcases hu with ⟨⟨hu1, huz⟩, ⟨q, hq, hqy, _, hqu⟩⟩
      let m := u / q
      have hum : m * q = u := Nat.div_mul_cancel hqu
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hu1 hqu) hq.pos
      have hqy_real : y / 8 < (q : ℝ) := by
        by_contra hle; push Not at hle
        exact absurd (Nat.le_floor hle) (not_le_of_gt hqy)
      have hm_le_A : m ≤ A := by
        refine Nat.le_floor ?_
        have : (m : ℝ) * (y / 8) < C * y := by
          calc (m : ℝ) * (y / 8) < (m : ℝ) * q := mul_lt_mul_of_pos_left hqy_real (by positivity)
            _ = (u : ℝ) := by exact_mod_cast hum
            _ ≤ (z : ℝ) := by exact_mod_cast huz
            _ ≤ C * y := hz_Cy
        nlinarith
      have hqz : q ≤ z := (Nat.le_of_dvd (by omega) hqu).trans huz
      exact Finset.mem_image.mpr ⟨(m, q), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le_A⟩, Nat.mem_primesLE.mpr ⟨hqz, hq⟩⟩, hum⟩
    have hcard_nat : S_mq.card ≤ A * Nat.primeCounting z := by
      calc S_mq.card ≤ (((Finset.Icc 1 A) ×ˢ Nat.primesLE z).image (fun x => x.1 * x.2)).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 A) ×ˢ Nat.primesLE z).card := Finset.card_image_le
        _ = A * Nat.primeCounting z := by
            rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.primesLE_card_eq_primeCounting]
    have hz_floor : z ≤ ⌊C * y⌋₊ := Nat.le_floor hz_Cy
    have hpi_z : (Nat.primeCounting z : ℝ) ≤ (5 * C * Real.log 2) * (y / Real.log y) :=
      (Nat.cast_le.mpr (Nat.monotone_primeCounting hz_floor)).trans hpi_Cy
    calc (S_mq.card : ℝ) ≤ (A : ℝ) * Nat.primeCounting z := by exact_mod_cast hcard_nat
      _ ≤ (A : ℝ) * ((5 * C * Real.log 2) * (y / Real.log y)) := by gcongr
      _ = M₀ * (y / Real.log y) := by rw [hM₀_eq]; ring
  obtain ⟨r_P, hr_P_notdvd, hr_P_surv⟩ := greedy_residue_finset P S_mq
    (fun p hp => (Finset.mem_filter.mp hp).2) hS_mq_coprime
  let S_mq_surv : Finset ℕ := S_mq.filter (fun u => ∀ p ∈ P, ¬ p ∣ r_P p + u)
  have hS_mq_surv_card : (S_mq_surv.card : ℝ) ≤ (Real.log 2 / 16) * (y / Real.log y) := by
    have hprod_nonneg : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
      have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ h1p (by positivity)
      linarith
    have hydiv_nonneg : 0 ≤ y / Real.log y := div_nonneg hy_pos.le hy_log_pos.le
    calc (S_mq_surv.card : ℝ)
        ≤ (S_mq.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p) := hr_P_surv
      _ ≤ (M₀ * (y / Real.log y)) * (Real.log 2 / (16 * (M₀ + 1))) :=
          mul_le_mul hS_mq_card hW_prod hprod_nonneg (by positivity)
      _ = (M₀ / (M₀ + 1)) * ((Real.log 2 / 16) * (y / Real.log y)) := by field_simp
      _ ≤ 1 * ((Real.log 2 / 16) * (y / Real.log y)) := by
          gcongr
          exact (div_le_one (by positivity)).mpr (by linarith)
      _ = (Real.log 2 / 16) * (y / Real.log y) := one_mul _
  let S_smooth : Finset ℕ := (Finset.Icc 1 z).filter
    (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ W ∨ p = Z)
  have hS_smooth_card : (S_smooth.card : ℝ) ≤ (Real.log 2 / 16) * (y / Real.log y) := by
    have h1 : (S_smooth.card : ℝ) ≤
        ((Nat.log 2 z + 1 : ℕ) : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (z.sqrt : ℝ) := by
      exact_mod_cast (smooth_zpow_card_le z Z W hZ_p).trans_eq (mul_assoc _ _ _).symm
    exact h1.trans hsmooth_bd
  let Surv : Finset ℕ := (S_smooth ∪ S_mq_surv).filter (fun u => ∀ a, h a ≠ u)
  have hSurv_card : (Surv.card : ℝ) ≤ (Real.log 2 / 8) * (y / Real.log y) := by
    have hle : Surv.card ≤ S_smooth.card + S_mq_surv.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_union_le _ _)
    calc (Surv.card : ℝ) ≤ (S_smooth.card : ℝ) + S_mq_surv.card := by exact_mod_cast hle
      _ ≤ (Real.log 2 / 16) * (y / Real.log y) + (Real.log 2 / 16) * (y / Real.log y) :=
          add_le_add hS_smooth_card hS_mq_surv_card
      _ = (Real.log 2 / 8) * (y / Real.log y) := by ring
  let L : Finset ℕ := (Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter (fun p => p.Prime ∧ p ≠ Z)
  have hL_card_ge : Surv.card + 9 * K ≤ L.card := by
    have hL_diff : ((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card ≤ L.card + 1 := by
      have hsub : (Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime ⊆ L ∪ {Z} := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        by_cases hpZ : p = Z
        · exact Or.inr hpZ
        · exact Or.inl ⟨hp.1, hp.2, hpZ⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
    have h1 : (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤ (L.card : ℝ) + 1 := by
      exact_mod_cast hL_diff
    have h9 : ((9 * K + 2 : ℕ) : ℝ) = (9 * K : ℝ) + 2 := by push_cast; ring
    have hR : (Surv.card : ℝ) + (9 * K : ℝ) ≤ (L.card : ℝ) := by linarith
    exact_mod_cast hR
  let diff : ℕ → ℕ → ℕ := fun u v => if u ≤ v then v - u else u - v
  let bad : ℕ → Finset ℕ := fun u => L.filter (fun p => ∃ a : Fin 9 × Fin K, p ∣ diff u (h a))
  have hbad_le : ∀ u ∈ Surv, (bad u).card ≤ 9 * K := by
    intro u hu
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hu_not_h : ∀ a, h a ≠ u := (Finset.mem_filter.mp hu).2
    have hbad_sub : bad u ⊆ (Finset.univ : Finset (Fin 9 × Fin K)).biUnion
        (fun a => L.filter (fun p => p ∣ diff u (h a))) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpL, ⟨a, hpa⟩⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨hpL, hpa⟩⟩
    have h1 : ∀ a : Fin 9 × Fin K, (L.filter (fun p => p ∣ diff u (h a))).card ≤ 1 := by
      intro a
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      by_contra hne
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      have hcop : Nat.Coprime p1 p2 := (hp1.1.2.1.coprime_iff_not_dvd).mpr
        (fun hdvd => hne ((Nat.dvd_prime hp2.1.2.1).mp hdvd |>.resolve_left hp1.1.2.1.ne_one))
      have hdvd_mul : p1 * p2 ∣ diff u (h a) := hcop.mul_dvd_of_dvd_of_dvd hp1.2 hp2.2
      have hdiff_pos : 0 < diff u (h a) := by
        have hne_ha := hu_not_h a
        dsimp [diff]; split_ifs <;> omega
      have hdiff_le : diff u (h a) ≤ z := by
        have ha_le := (hh_pos_le_z a).2
        have hu_le_z : u ≤ z := by
          rcases Finset.mem_union.mp hu_mem with hs | hm
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
        dsimp [diff]; split_ifs <;> omega
      have hp1_gt : y / 8 < (p1 : ℝ) := by
        by_contra hle; push Not at hle
        exact absurd (Nat.le_floor hle) (not_le_of_gt hp1.1.1.1)
      have hp2_gt : y / 8 < (p2 : ℝ) := by
        by_contra hle; push Not at hle
        exact absurd (Nat.le_floor hle) (not_le_of_gt hp2.1.1.1)
      have hprod_gt : C * y < (p1 : ℝ) * p2 := by
        have hsq_gt : (y / 8) * (y / 8) < (p1 : ℝ) * p2 :=
          mul_lt_mul'' hp1_gt hp2_gt (by positivity) (by positivity)
        have h64 : 64 * C * y < y * y := mul_lt_mul_of_pos_right hy64C hy_pos
        linarith
      have hprod_le : (p1 : ℝ) * p2 ≤ C * y := by
        calc (p1 : ℝ) * p2 = ((p1 * p2 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (diff u (h a) : ℝ) := by exact_mod_cast Nat.le_of_dvd hdiff_pos hdvd_mul
          _ ≤ (z : ℝ) := by exact_mod_cast hdiff_le
          _ ≤ C * y := hz_Cy
      linarith
    calc (bad u).card
        ≤ ((Finset.univ : Finset (Fin 9 × Fin K)).biUnion
            (fun a => L.filter (fun p => p ∣ diff u (h a)))).card := Finset.card_le_card hbad_sub
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin 9 × Fin K)), (L.filter (fun p => p ∣ diff u (h a))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin 9 × Fin K)), 1 := Finset.sum_le_sum fun a _ => h1 a
      _ = 9 * K := by simp [Fintype.card_prod]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := greedy_matching Surv L (9 * K) bad hbad_le hL_card_ge
  let medP : Finset ℕ := (Finset.Ioc W ⌊y / 8⌋₊).filter (fun p => p.Prime ∧ p ≠ Z)
  have hL_gt_9K : ∀ p ∈ L, Fintype.card (Fin 9 × Fin K) < p := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpy8 : y / 8 < (p : ℝ) := by
      by_contra hle; push Not at hle
      exact absurd (Nat.le_floor hle) (not_le_of_gt hp.1.1)
    have h9K_lt : (9 * (K : ℝ)) < p := by linarith
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast h9K_lt
  let r : ℕ → ℕ := fun p =>
    if p ∈ P then r_P p
    else if hpL : p ∈ L then
      if hex : ∃ u ∈ Surv, φ u = p then (p - 1) * Classical.choose hex
      else (p - 1) * Classical.choose (exists_not_modEq p (hL_gt_9K p hpL) h)
    else if p ∈ medP then 0
    else 1
  have hr_small_avoid : ∀ a p, (p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ y) → ¬ p ∣ r p + h a := by
    intro a p ⟨hp_prime, hpZ, hpy⟩ hdiv
    have hp_floor : p ≤ ⌊y⌋₊ := Nat.le_floor hpy
    by_cases hpP : p ∈ P
    · have hrp : r p = r_P p := by dsimp [r]; rw [if_pos hpP]
      rw [hrp] at hdiv
      have hpW : p ≤ W := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2
      exact hr_P_notdvd p hpP ((Nat.dvd_add_left (hh_dvd a p hp_prime hpW)).mp hdiv)
    · by_cases hpL : p ∈ L
      · have hrp : r p = if hex : ∃ u ∈ Surv, φ u = p then (p - 1) * Classical.choose hex
            else (p - 1) * Classical.choose (exists_not_modEq p (hL_gt_9K p hpL) h) := by
          dsimp [r]; rw [if_neg hpP, dif_pos hpL]
        rw [hrp] at hdiv
        split_ifs at hdiv with hex
        · obtain ⟨hu_mem, hu_eq⟩ := Classical.choose_spec hex
          have hnot_bad := (hφ_mem (Classical.choose hex) hu_mem).2
          rw [hu_eq] at hnot_bad
          have hd := dvd_abs_diff_of_dvd_pred_mul_add p hp_prime.pos (Classical.choose hex) (h a) hdiv
          exact hnot_bad (Finset.mem_filter.mpr ⟨hpL, ⟨a, hd⟩⟩)
        · have hmod_avoid := Classical.choose_spec (exists_not_modEq p (hL_gt_9K p hpL) h) a
          have hdvd_iff := dvd_pred_mul_add_iff p hp_prime.pos
            (Classical.choose (exists_not_modEq p (hL_gt_9K p hpL) h)) (h a)
          exact hmod_avoid (hdvd_iff.mp hdiv)
      · by_cases hpM : p ∈ medP
        · have hrp : r p = 0 := by dsimp [r]; rw [if_neg hpP, dif_neg hpL, if_pos hpM]
          rw [hrp, zero_add] at hdiv
          have hpW : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpM).1).1
          exact absurd (hh_fac a p hp_prime hdiv) (not_le_of_gt hpW)
        · have hrp : r p = 1 := by dsimp [r]; rw [if_neg hpP, dif_neg hpL, if_neg hpM]
          rw [hrp] at hdiv
          have hpA : p ≤ A := by
            have hp_not_gt_y8 : p ≤ ⌊y / 8⌋₊ := by
              by_contra hgt
              exact hpL (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, hp_floor⟩, hp_prime, hpZ⟩)
            have hp_le_W : p ≤ W := by
              by_contra hgt
              exact hpM (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, hp_not_gt_y8⟩, hp_prime, hpZ⟩)
            by_contra hgt
            exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, hp_le_W⟩, hp_prime⟩)
          have hp1 : p ∣ 1 := (Nat.dvd_add_left (hh_dvd a p hp_prime (hpA.trans hAW))).mp hdiv
          exact hp_prime.not_dvd_one hp1
  refine ⟨r, ?_, hr_small_avoid, ?_⟩
  · intro p hp
    by_cases hsm : p ≠ Z ∧ (p : ℝ) ≤ y
    · refine ⟨(p - 1) * r p, fun a hmod => ?_⟩
      exact hr_small_avoid a p ⟨hp, hsm.1, hsm.2⟩
        ((dvd_pred_mul_add_avoid_iff p hp.pos (r p) (h a)).mpr hmod)
    · have hp_gt : Fintype.card (Fin 9 × Fin K) < p := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rcases eq_or_ne p Z with rfl | hpZ
        · rcases hZ_big with h1 | ⟨_, hZK⟩
          · exact absurd h1 hp.ne_one
          · exact hZK
        · have hy_lt : y < (p : ℝ) := lt_of_not_ge (fun hle => hsm ⟨hpZ, hle⟩)
          have : (9 * (K : ℝ)) < p := by linarith
          exact_mod_cast this
      exact exists_not_modEq p hp_gt h
  · intro u hu1 huz hu_not_h
    by_cases hmed : ∃ p ∈ medP, p ∣ u
    · obtain ⟨p, hpM, hpu⟩ := hmed
      have hpM' := Finset.mem_filter.mp hpM
      have hp_small : p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ y :=
        ⟨hpM'.2.1, hpM'.2.2, (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpM'.1).2).trans
          ((Nat.floor_le (by positivity)).trans (by linarith))⟩
      have hp_not_P : p ∉ P := by
        intro hP_mem
        have hW1 : W < p := (Finset.mem_Ioc.mp hpM'.1).1
        have hW2 : p ≤ W := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP_mem).1).2
        omega
      have hp_not_L : p ∉ L := by
        intro hL_mem
        have h1 : ⌊y / 8⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hL_mem).1).1
        have h2 : p ≤ ⌊y / 8⌋₊ := (Finset.mem_Ioc.mp hpM'.1).2
        omega
      have hrp : r p = 0 := by dsimp [r]; rw [if_neg hp_not_P, dif_neg hp_not_L, if_pos hpM]
      refine ⟨p, hp_small, ?_⟩
      simpa [hrp] using hpu
    · by_cases hP_kills : ∃ p ∈ P, p ∣ r_P p + u
      · obtain ⟨p, hpP, hpu⟩ := hP_kills
        have hpP' := Finset.mem_filter.mp hpP
        have hpW : p ≤ W := (Finset.mem_Ioc.mp hpP'.1).2
        have hpZ : p ≠ Z := by
          rcases hZ_big with rfl | ⟨hWZ', _⟩
          · exact hpP'.2.ne_one
          · omega
        have hpy : (p : ℝ) ≤ y := by
          have : (p : ℝ) ≤ W := by exact_mod_cast hpW
          linarith
        have hrp : r p = r_P p := by dsimp [r]; rw [if_pos hpP]
        refine ⟨p, ⟨hpP'.2, hpZ, hpy⟩, ?_⟩
        simpa [hrp] using hpu
      · push Not at hmed hP_kills
        have hu_surv : u ∈ Surv := by
          rw [Finset.mem_filter, Finset.mem_union]
          refine ⟨?_, hu_not_h⟩
          by_cases hq_large : ∃ q : ℕ, q.Prime ∧ ⌊y / 8⌋₊ < q ∧ q ≠ Z ∧ q ∣ u
          · right
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huz⟩, hq_large⟩, hP_kills⟩
          · left
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huz⟩, fun q hq hqu => ?_⟩
            by_cases hqZ : q = Z
            · exact Or.inr hqZ
            · by_cases hqW : q ≤ W
              · exact Or.inl hqW
              · exfalso
                by_cases hqy : q ≤ ⌊y / 8⌋₊
                · exact hmed q (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hqW, hqy⟩, hq, hqZ⟩) hqu
                · exact hq_large ⟨q, hq, Nat.lt_of_not_ge hqy, hqZ, hqu⟩
        let p := φ u
        have hpL : p ∈ L := (hφ_mem u hu_surv).1
        have hpL' := Finset.mem_filter.mp hpL
        have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpL'.1).2).trans (Nat.floor_le hy_pos.le)
        have hp_not_P : p ∉ P := by
          intro hpP_mem
          have h1 : ⌊y / 8⌋₊ < p := (Finset.mem_Ioc.mp hpL'.1).1
          have h2 : p ≤ W := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP_mem).1).2
          have hW_y8 : W ≤ ⌊y / 8⌋₊ := Nat.le_floor (by linarith)
          omega
        have hex : ∃ v ∈ Surv, φ v = p := ⟨u, hu_surv, rfl⟩
        have hv_eq : Classical.choose hex = u := by
          obtain ⟨hv_mem, hv_phi⟩ := Classical.choose_spec hex
          exact hφ_inj hv_mem hu_surv hv_phi
        have hr_eq : r p = (p - 1) * u := by
          dsimp [r]
          rw [if_neg hp_not_P, dif_pos hpL, dif_pos hex, hv_eq]
        refine ⟨p, ⟨hpL'.2.1, hpL'.2.2, hpy⟩, ?_⟩
        rw [hr_eq]
        have hsum_eq : (p - 1) * u + u = p * u := by
          have hp1 : 1 ≤ p := hpL'.2.1.one_le
          zify [hp1]; ring
        rw [hsum_eq]
        exact dvd_mul_right p u

end OMA_Erdos5_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2.H2 := by
  intro K hK ε c hε _hε1 hc β hβ0 hβmono η hη
  let Δ : ℝ := (Finset.univ : Finset (Fin 8)).inf' Finset.univ_nonempty (fun i => β i.succ - β i.castSucc)
  have hΔ_pos : 0 < Δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact sub_pos.mpr (hβmono (Fin.castSucc_lt_succ (i := i)))
  have hΔ_gap : ∀ a b : Fin 9, a < b → β a + Δ ≤ β b := by
    intro a b hab
    let i : Fin 8 := ⟨a.1, by omega⟩
    have hi_cast : i.castSucc = a := Fin.ext rfl
    have hi_succ : i.succ ≤ b := Fin.le_def.mpr (by simp [i]; omega)
    have hinf : Δ ≤ β i.succ - β i.castSucc := Finset.inf'_le _ (Finset.mem_univ i)
    have hmono : β i.succ ≤ β b := hβmono.monotone hi_succ
    rw [hi_cast] at hinf
    linarith
  let η₁ : ℝ := min η (min (Δ / 4) (ε / 2))
  have hη₁_pos : 0 < η₁ := lt_min hη (lt_min (by positivity) (by positivity))
  have hη₁_le : η₁ ≤ η := min_le_left _ _
  have hη₁_Δ : η₁ ≤ Δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  let C : ℝ := (β 8 + ε + η + 1) / ε
  have hC_pos : 0 < C := by
    have := hβ0 8
    positivity
  let A : ℕ := ⌊8 * C⌋₊
  let M₀ : ℝ := 5 * (A : ℝ) * C * Real.log 2
  have hM₀_nonneg : 0 ≤ M₀ := by
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  let M : ℕ := ⌈2 * ((K : ℝ) + 1) * (β 8 + ε) / η₁ + 1 + K⌉₊
  obtain ⟨W, hW_ge, hW_prod⟩ := OMA_Erdos5_H2.prod_one_sub_inv_small A (max M (max A 2))
      (Real.log 2 / (16 * (M₀ + 1))) (by positivity)
  have hMW : M ≤ W := (le_max_left M (max A 2)).trans hW_ge
  have hAW : A ≤ W := (le_trans (le_max_left A 2) (le_max_right M _)).trans hW_ge
  have h2W : 2 ≤ W := (le_trans (le_max_right A 2) (le_max_right M _)).trans hW_ge
  let P₀ : ℕ := ∏ p ∈ (Finset.Iic W).filter Nat.Prime, p
  have hP₀_pos : 0 < P₀ := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP₀_dvd : ∀ p : ℕ, p.Prime → p ≤ W → p ∣ P₀ := fun p hp hpW =>
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hpW, hp⟩)
  have hP₀_fac : ∀ p : ℕ, p.Prime → p ∣ P₀ → p ≤ W := by
    intro p hp hdiv
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hdiv
    have hqp := (Finset.mem_filter.mp hq).2
    rw [(Nat.dvd_prime hqp).mp hpq |>.resolve_left hp.ne_one]
    exact Finset.mem_Iic.mp (Finset.mem_filter.mp hq).1
  have hy_atTop : Filter.Tendsto (fun N : ℕ => ε * Real.log N) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hε
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hloglog_atTop : Filter.Tendsto (fun N : ℕ => c * Real.log (Real.log N)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have h_logN_bounds : ∀ᶠ N : ℕ in Filter.atTop,
      0 < Real.log N ∧
      (P₀ : ℝ) ≤ η₁ * Real.log N / ((K : ℝ) + 1) ∧
      (β 8 + ε + η) * Real.log N ≤ N ∧
      (W : ℝ) < c * Real.log (Real.log N) ∧
      9 * (K : ℝ) < c * Real.log (Real.log N) := by
    have hlog_atTop : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hn1 : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log N :=
      hlog_atTop.eventually (Filter.eventually_gt_atTop 0)
    have hn2 : ∀ᶠ N : ℕ in Filter.atTop, (P₀ : ℝ) * ((K : ℝ) + 1) / η₁ ≤ Real.log N :=
      hlog_atTop.eventually (Filter.eventually_ge_atTop ((P₀ : ℝ) * ((K : ℝ) + 1) / η₁))
    have hn3 : ∀ᶠ N : ℕ in Filter.atTop, (β 8 + ε + η) * Real.log N ≤ N := by
      have hdiv : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (1 / 2 : ℝ) ≤ 1 :=
        (OMA_Erdos5_H2.tendsto_log_div_rpow (1 / 2) (by norm_num)).eventually
          (eventually_le_nhds (by positivity))
      have hbig : ∀ᶠ x : ℝ in Filter.atTop, (β 8 + ε + η) ^ 2 ≤ x :=
        Filter.eventually_ge_atTop ((β 8 + ε + η) ^ 2)
      have hnonneg : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
      have hr : ∀ᶠ x : ℝ in Filter.atTop, (β 8 + ε + η) * Real.log x ≤ x := by
        filter_upwards [hdiv, hbig, hnonneg] with x hx1 hx2 hx3
        have hsq : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
          simpa using (div_le_iff₀ (by positivity : 0 < x ^ (1 / 2 : ℝ))).mp hx1
        have hx12 : (β 8 + ε + η) ≤ x ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le hx2
        calc (β 8 + ε + η) * Real.log x
            ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_le_mul hx12 hsq
              (by nlinarith [Real.log_nonneg hx3]) (by positivity)
          _ = x := by rw [← Real.rpow_add (by linarith)]; norm_num
      exact tendsto_natCast_atTop_atTop.eventually hr
    have hn4 : ∀ᶠ N : ℕ in Filter.atTop, (W : ℝ) < c * Real.log (Real.log N) :=
      hloglog_atTop.eventually (Filter.eventually_gt_atTop (W : ℝ))
    have hn5 : ∀ᶠ N : ℕ in Filter.atTop, 9 * (K : ℝ) < c * Real.log (Real.log N) :=
      hloglog_atTop.eventually (Filter.eventually_gt_atTop (9 * (K : ℝ)))
    filter_upwards [hn1, hn2, hn3, hn4, hn5] with N h1 h2 h3 h4 h5
    refine ⟨h1, ?_, h3, h4, h5⟩
    have hmul : (P₀ : ℝ) * ((K : ℝ) + 1) ≤ η₁ * Real.log N := by
      linarith [(div_le_iff₀ hη₁_pos).mp h2]
    exact (le_div_iff₀ (by positivity)).mpr hmul
  have h_y_bounds : ∀ᶠ y : ℝ in Filter.atTop,
      (64 * C < y ∧ 8 * (W : ℝ) < y ∧ 8 * (9 * (K : ℝ)) < y ∧ 0 < Real.log y) ∧
      (Real.log 2 / 4 : ℝ) * (y / Real.log y) ≤
        (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) ∧
      (Nat.primeCounting ⌊C * y⌋₊ : ℝ) ≤ (5 * C * Real.log 2) * (y / Real.log y) ∧
      (∀ z : ℕ, (z : ℝ) ≤ C * y →
        ((Nat.log 2 z + 1 : ℕ) : ℝ) * ((2 ^ (W + 1).primesBelow.card : ℕ) : ℝ) * (z.sqrt : ℝ) ≤
          (Real.log 2 / 16) * (y / Real.log y)) ∧
      ((9 * K + 2 : ℕ) : ℝ) ≤ (Real.log 2 / 8) * (y / Real.log y) := by
    have hy0 : ∀ᶠ y : ℝ in Filter.atTop,
        64 * C < y ∧ 8 * (W : ℝ) < y ∧ 8 * (9 * (K : ℝ)) < y ∧ 0 < Real.log y := by
      filter_upwards [Filter.eventually_gt_atTop (max 2 (max (64 * C) (max (8 * (W : ℝ)) (8 * (9 * (K : ℝ))))))] with y hy
      have h2 : (1 : ℝ) < y := by linarith [le_max_left (2 : ℝ) (max (64 * C) (max (8 * (W : ℝ)) (8 * (9 * (K : ℝ)))))]
      exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hy,
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hy,
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hy,
        Real.log_pos h2⟩
    have hy4 : ∀ᶠ y : ℝ in Filter.atTop, ((9 * K + 2 : ℕ) : ℝ) ≤ (Real.log 2 / 8) * (y / Real.log y) := by
      have h1 : ∀ᶠ y : ℝ in Filter.atTop, 1 < y := Filter.eventually_gt_atTop 1
      have h2 : ∀ᶠ y : ℝ in Filter.atTop, 0 < Real.log y :=
        Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 0)
      have h3 : ∀ᶠ y : ℝ in Filter.atTop, Real.log y / y ^ (1 / 2 : ℝ) ≤ 1 :=
        (OMA_Erdos5_H2.tendsto_log_div_rpow (1 / 2) (by norm_num)).eventually
          (eventually_le_nhds (by positivity))
      have h4 : ∀ᶠ y : ℝ in Filter.atTop, 8 * ((9 * K + 2 : ℕ) : ℝ) / Real.log 2 ≤ y ^ (1 / 2 : ℝ) :=
        (_root_.tendsto_rpow_atTop (by norm_num)).eventually
          (Filter.eventually_ge_atTop (8 * ((9 * K + 2 : ℕ) : ℝ) / Real.log 2))
      filter_upwards [h1, h2, h3, h4] with y _ hy2 hy3 hy4
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle_sqrt : Real.log y ≤ y ^ (1 / 2 : ℝ) := by
        simpa using (div_le_iff₀ (by positivity : 0 < y ^ (1 / 2 : ℝ))).mp hy3
      have hy_div : y ^ (1 / 2 : ℝ) ≤ y / Real.log y := by
        rw [le_div_iff₀ hy2]
        calc y ^ (1 / 2 : ℝ) * Real.log y
            ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle_sqrt (by positivity)
          _ = y := by rw [← Real.rpow_add (by linarith)]; norm_num
      calc ((9 * K + 2 : ℕ) : ℝ)
          = (Real.log 2 / 8) * (8 * ((9 * K + 2 : ℕ) : ℝ) / Real.log 2) := by field_simp
        _ ≤ (Real.log 2 / 8) * y ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (Real.log 2 / 8) * (y / Real.log y) := by gcongr
    filter_upwards [hy0, OMA_Erdos5_H2.eventually_primes_in_window,
      OMA_Erdos5_H2.eventually_pi_mul_le C hC_pos,
      OMA_Erdos5_H2.eventually_smooth_zpow_bound C hC_pos W, hy4] with y hy0' hy1' hy2' hy3' hy4'
    exact ⟨hy0', hy1', hy2', hy3', hy4'⟩
  filter_upwards [h_logN_bounds, hy_atTop.eventually h_y_bounds] with N
    ⟨hlogN_pos, hP₀_le_T, hz_le_N, hWZ, hKZ⟩
    ⟨⟨hy64C, hy8W, hy72K, hy_log_pos⟩, hwin, hpi_Cy, hsmooth_bd, h9K_bd⟩
  intro Z hZ_hyp
  have hyW : (W : ℝ) < ε * Real.log N := by linarith
  obtain ⟨h, hz_N, hz_Cy, hh_inj, hh_pos_le_z, hh_block, hh_diff_smooth, hh_fac, hh_dvd, hh_eta⟩ :=
    OMA_Erdos5_H2.construct_h K hK ε hε β hβ0 hβmono η Δ η₁ C hη₁_pos hη₁_le hη₁_Δ hΔ_gap rfl
      M W P₀ hMW h2W hP₀_pos hP₀_dvd hP₀_fac (Nat.le_ceil _) N hlogN_pos hP₀_le_T hz_le_N hyW
  have hZ_p : Z = 1 ∨ Z.Prime := hZ_hyp.imp id And.left
  have hZ_big : Z = 1 ∨ (W < Z ∧ 9 * K < Z) := by
    rcases hZ_hyp with rfl | ⟨_, hZc⟩
    · exact Or.inl rfl
    · right
      exact ⟨by exact_mod_cast hWZ.trans_le hZc, by exact_mod_cast hKZ.trans_le hZc⟩
  obtain ⟨r, h_adm, hr_avoid, hr_cover⟩ := OMA_Erdos5_H2.solve_for_N_Z K C M₀ hC_pos rfl W hAW hW_prod
    Z (ε * Real.log N) ⌊(β 8 + ε + η) * Real.log N⌋₊ h hy64C hy8W hy72K hy_log_pos hwin hpi_Cy
    (hsmooth_bd _ hz_Cy) h9K_bd hz_Cy hZ_p hZ_big hh_pos_le_z hh_fac hh_dvd
  exact ⟨⌊(β 8 + ε + η) * Real.log N⌋₊, h, r, hz_N, hh_inj, hh_pos_le_z, hh_block,
    h_adm, hh_diff_smooth, hr_avoid, hr_cover, hh_eta⟩