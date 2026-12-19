import OMAStatements.S_mo_198866

/-!
# Proof of `OMA.S_mo_198866.main`

We determine the natural density of `D(a, q) = {n > 0 | ∀ p.Prime, p ∣ n → p ≡ a (mod q)}` for
`q > 1` and `gcd(a, q) = 1`:
* When `q = 2`, `D(a, 2)` is the set of all odd positive integers, whose count up to `x` is
  `(⌊x⌋₊ + 1) / 2`, giving density `1 / 2`.
* When `q > 2`, the residue class `b = -a` in `ZMod q` is a unit distinct from `a`. Combining
  Mathlib's Dirichlet pole bound `ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`,
  non-prime convergence `summable_residueClass_non_primes_div`, and `log n ≤ n^δ / δ`, we prove
  `∑_{p ≡ b (mod q)} 1 / p = ∞`. Taking finite sets `S` of primes in `b` with arbitrarily small
  `∏_{p ∈ S} (1 - 1/p)` and bounding integers coprime to `M = ∏_{p ∈ S} p` in `[1, ⌊x⌋₊]` by
  `(⌊x⌋₊ / M + 1) * M.totient` proves density `0`.
-/

namespace OMA.P_mo_198866

open Filter Topology

private theorem card_odd_Icc (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => ¬ 2 ∣ n)).card = (N + 1) / 2 := by
  have himg : (Finset.Icc 1 N).filter (fun n => ¬ 2 ∣ n) =
      (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hodd⟩
      refine ⟨n / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]

private theorem q_eq_two (a : ℤ) (hgcd : Int.gcd a 2 = 1) :
    Tendsto (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} : ℝ) / x)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have ha_odd : ¬ ((2 : ℤ) ∣ a) := by
    intro h2
    have hd : 2 ∣ Int.gcd a 2 := Int.dvd_gcd h2 (dvd_refl 2)
    rw [hgcd] at hd
    norm_num at hd
  have hmem_iff : ∀ n : ℕ, n ∈ OMA.S_mo_198866.D a 2 ↔ 0 < n ∧ ¬ 2 ∣ n := by
    intro n
    constructor
    · rintro ⟨hnpos, hp⟩
      refine ⟨hnpos, fun h2n => ?_⟩
      have hmod := hp 2 Nat.prime_two h2n
      exact ha_odd (by
        have hsub : (2 : ℤ) ∣ a - 2 := hmod.dvd
        omega)
    · rintro ⟨hnpos, hodd⟩
      refine ⟨hnpos, fun p hp hpn => ?_⟩
      have hp2 : p ≠ 2 := by rintro rfl; exact hodd hpn
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact absurd rfl hp2
        · exact h
      have ha_mod : a % 2 = 1 := by omega
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      omega
  have hbound : ∀ᶠ x : ℝ in atTop,
      (1 / 2 - 1 / x ≤ (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} : ℝ) / x) ∧
      ((Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} : ℝ) / x ≤ 1 / 2 + 1 / x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    set N := ⌊x⌋₊
    have hset : {n : ℕ | n ∈ OMA.S_mo_198866.D a 2 ∧ (n : ℝ) ≤ x} =
        ↑((Finset.Icc 1 N).filter (fun n => ¬ 2 ∣ n)) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hmem_iff]
      rw [Nat.le_floor_iff (by linarith)]
      exact ⟨fun ⟨⟨hn, hodd⟩, hN⟩ => ⟨⟨hn, hN⟩, hodd⟩, fun ⟨⟨hn, hN⟩, hodd⟩ => ⟨⟨hn, hodd⟩, hN⟩⟩
    rw [hset, Set.ncard_coe_finset, card_odd_Icc]
    have hxN1 : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxN2 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlo_nat : N ≤ 2 * ((N + 1) / 2) + 1 := by omega
    have hhi_nat : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
    have hlo : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hlo_nat
    have hhi : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hhi_nat
    constructor
    · rw [le_div_iff₀ hxpos]
      have hmul : (1 / 2 - 1 / x) * x = x / 2 - 1 := by field_simp
      rw [hmul]
      linarith
    · rw [div_le_iff₀ hxpos]
      have hmul : (1 / 2 + 1 / x) * x = x / 2 + 1 := by field_simp
      rw [hmul]
      linarith
  have h1x : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht_lo : Tendsto (fun x : ℝ => 1 / 2 - 1 / x) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1x
  have ht_hi : Tendsto (fun x : ℝ => 1 / 2 + 1 / x) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h1x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private theorem not_summable_inv_primes_eq {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0) := by
  intro hf
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0
  rcases ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound hb with ⟨C₀, hC₀⟩
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (q.totient : ℝ)⁻¹ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hf.hasSum.tendsto_sum_nat ε hε
  let N := max N0 2
  have htail_lt : ∑' k : ℕ, f (k + N) < ε := by
    have hsplit := hf.sum_add_tsum_nat_add N
    have hdist := hN0 N (le_max_left N0 2)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let np_base : ℕ → ℝ :=
    fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / n
  have hnp_base_sum : Summable np_base :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div b
  let C_np : ℝ := ∑' n, np_base n
  let C_head : ℝ :=
    ∑ n ∈ Finset.range N, (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / n
  have hbound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (q.totient : ℝ)⁻¹ / δ - C₀ ≤ C_head + C_np + (1 / δ) * ε := by
    intro δ hδ0 hδ1
    let x : ℝ := 1 + δ
    have hx : x ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
    have hlower := hC₀ hx
    have hx1 : (x - 1) = δ := by ring
    rw [hx1] at hlower
    have hsum_all :
        Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) ^ x) := by
      apply LSeries.summable_real_of_abscissaOfAbsConv_lt
      refine lt_of_le_of_lt (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one b) ?_
      change ((1 : ℝ) : EReal) < (x : EReal)
      exact EReal.coe_lt_coe_iff.mpr hx.1
    let pr : ℕ → ℝ :=
      fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / (n : ℝ) ^ x
    let np : ℕ → ℝ :=
      fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) ^ x
    have hsum_pr : Summable pr := by
      refine Summable.of_nonneg_of_le (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        positivity) (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        by_cases hn : n.Prime
        · simp [pr, hn]
        · simp only [pr, hn, ↓reduceIte, zero_div]
          positivity) hsum_all
    have hsum_np : Summable np := by
      refine Summable.of_nonneg_of_le (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        positivity) (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        by_cases hn : n.Prime
        · simp only [np, hn, ↓reduceIte, zero_div]
          positivity
        · simp [np, hn]) hsum_all
    have hsplit_all :
        ∑' n, ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) ^ x =
          (∑' n, pr n) + (∑' n, np n) := by
      rw [← hsum_pr.tsum_add hsum_np]
      congr 1
      ext n
      by_cases hn : n.Prime <;> simp [pr, np, hn]
    have hnp_le : ∑' n, np n ≤ C_np := by
      refine hsum_np.tsum_le_tsum (fun n => ?_) hnp_base_sum
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [np, np_base]
      · have hnonneg : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) := by
          have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
          split_ifs <;> linarith
        have hrpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
        exact div_le_div_of_nonneg_left hnonneg (by positivity) hrpow
    have hpr_split := (hsum_pr.sum_add_tsum_nat_add N).symm
    have hhead_le : ∑ n ∈ Finset.range N, pr n ≤ C_head := by
      refine Finset.sum_le_sum fun n _ => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [pr]
      · have hnonneg : 0 ≤ (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) := by
          have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
          split_ifs <;> linarith
        have hrpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
        exact div_le_div_of_nonneg_left hnonneg (by positivity) hrpow
    have htail_le : ∑' k, pr (k + N) ≤ (1 / δ) * ε := by
      have hsum_fN : Summable (fun k : ℕ => f (k + N)) :=
        hf.comp_injective (add_left_injective N)
      have hsum_prN : Summable (fun k : ℕ => pr (k + N)) :=
        hsum_pr.comp_injective (add_left_injective N)
      have hterm : ∀ k : ℕ, pr (k + N) ≤ (1 / δ) * f (k + N) := by
        intro k
        set n := k + N
        have hn_pos : 0 < n := by omega
        by_cases hcond : n.Prime ∧ (n : ZMod q) = b
        · have hres : ArithmeticFunction.vonMangoldt.residueClass b n = Real.log n := by
            dsimp [ArithmeticFunction.vonMangoldt.residueClass]
            rw [Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod q) = b} from hcond.2),
              ArithmeticFunction.vonMangoldt_apply_prime hcond.1]
          have hlog_bd : δ * Real.log n ≤ (n : ℝ) ^ δ := by
            have hn_ge1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
            have hrpow_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_ge1 δ
            have hlog := Real.log_le_sub_one_of_pos hrpow_pos
            rw [Real.log_rpow hn_ge1] at hlog
            linarith
          have hlog_div : Real.log n ≤ (n : ℝ) ^ δ / δ := (le_div_iff₀ hδ0).mpr (by linarith)
          have hrpow_x : (n : ℝ) ^ x = (n : ℝ) * (n : ℝ) ^ δ := by
            have hn_ge1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
            simpa [x, Real.rpow_one] using Real.rpow_add hn_ge1 1 δ
          simp only [pr, f, hcond.1, hcond, ↓reduceIte, and_self, hres, hrpow_x]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
          have hrpow0 : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn0 δ
          calc
            Real.log ↑n / (↑n * ↑n ^ δ) ≤ ((↑n ^ δ / δ) / (↑n * ↑n ^ δ)) :=
              div_le_div_of_nonneg_right hlog_div (by positivity)
            _ = 1 / δ * (1 / ↑n) := by field_simp
        · have hpr0 : pr n = 0 := by
            by_cases hp : n.Prime
            · have hb_ne : (n : ZMod q) ≠ b := fun h => hcond ⟨hp, h⟩
              dsimp [pr, ArithmeticFunction.vonMangoldt.residueClass]
              rw [if_pos hp, Set.indicator_of_notMem (show n ∉ {m : ℕ | (m : ZMod q) = b} from hb_ne),
                zero_div]
            · simp [pr, hp]
          rw [hpr0]
          have : 0 ≤ f n := by
            dsimp [f]
            by_cases hfn : n.Prime ∧ (n : ZMod q) = b
            · rw [if_pos hfn]; positivity
            · rw [if_neg hfn]
          positivity
      calc
        ∑' k, pr (k + N) ≤ ∑' k, (1 / δ) * f (k + N) :=
          hsum_prN.tsum_le_tsum hterm (hsum_fN.const_smul (1 / δ))
        _ = (1 / δ) * ∑' k, f (k + N) := tsum_mul_left
        _ ≤ (1 / δ) * ε := by exact mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
    linarith
  let M : ℝ := max (C₀ + C_head + C_np) 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 ((q.totient : ℝ)⁻¹ / (4 * M))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (q.totient : ℝ)⁻¹ / (4 * M) := min_le_right _ _
  have hineq := hbound hδ0 hδ1
  have hmain_ineq : (q.totient : ℝ)⁻¹ / (2 * δ) ≤ M := by
    have : (q.totient : ℝ)⁻¹ / δ - (1 / δ) * ε = (q.totient : ℝ)⁻¹ / (2 * δ) := by
      dsimp [ε]
      ring
    have hCM : C₀ + C_head + C_np ≤ M := le_max_left _ _
    linarith
  rw [div_le_iff₀ (by positivity)] at hmain_ineq
  have hδM : δ * M ≤ (q.totient : ℝ)⁻¹ / 4 := by
    calc
      δ * M ≤ ((q.totient : ℝ)⁻¹ / (4 * M)) * M := mul_le_mul_of_nonneg_right hδ2 hM.le
      _ = (q.totient : ℝ)⁻¹ / 4 := by field_simp
  have hmul_comm : M * (2 * δ) = 2 * (δ * M) := by ring
  have hφinv : (0 : ℝ) < (q.totient : ℝ)⁻¹ := inv_pos.mpr hφpos
  linarith

private theorem exists_finset_primes_sum_gt {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b)
    (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ZMod q) = b) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  by_contra hno
  push Not at hno
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0
  have hsum : Summable f := by
    refine summable_of_sum_range_le (c := B)
      (fun n => by dsimp [f]; split_ifs <;> positivity) fun N => ?_
    let S : Finset ℕ := (Finset.range N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = b)
    have hS : ∀ p ∈ S, p.Prime ∧ (p : ZMod q) = b := fun p hp => (Finset.mem_filter.mp hp).2
    have hle := hno S hS
    have hsum_eq : ∑ n ∈ Finset.range N, f n = ∑ p ∈ S, (1 : ℝ) / p := by
      dsimp [f, S]
      rw [← Finset.sum_filter]
    linarith
  exact not_summable_inv_primes_eq hb hsum

private theorem totient_div_eq_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) / (∏ p ∈ S, p : ℕ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ t ∈ T, t.Prime := fun t ht => hS t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime p (∏ t ∈ T, t) := by
      refine Nat.Coprime.prod_right fun t ht => ?_
      have ht_prime := hT t ht
      refine hp.coprime_iff_not_dvd.mpr fun hd => hpT ?_
      have := (Nat.prime_dvd_prime_iff_eq hp ht_prime).mp hd
      rwa [← this] at ht
    have hprod_pos : 0 < ∏ t ∈ T, t := Finset.prod_pos fun t ht => (hT t ht).pos
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.totient_mul hcop, Nat.totient_prime hp]
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_mul, hp_cast, ← ih hT]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hT0 : ((∏ t ∈ T, t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprod_pos.ne'
    field_simp

private theorem coprime_add_mul_iff (k M t : ℕ) :
    Nat.Coprime (k * M + t) M ↔ Nat.Coprime t M := by
  suffices h : Nat.gcd (k * M + t) M = Nat.gcd t M by
    simp only [Nat.Coprime, h]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hadd := Nat.gcd_dvd_left (k * M + t) M
    have hmul : Nat.gcd (k * M + t) M ∣ k * M :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) k
    exact (Nat.dvd_add_right hmul).mp hadd
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hmul : Nat.gcd t M ∣ k * M := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) k
    exact dvd_add hmul (Nat.gcd_dvd_left _ _)

private theorem card_range_mul_coprime (M k : ℕ) :
    ((Finset.range (k * M)).filter (fun n => Nat.Coprime n M)).card = k * M.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have hunion :
        (Finset.range (k * M + M)).filter (fun n => Nat.Coprime n M) =
          (Finset.range (k * M)).filter (fun n => Nat.Coprime n M) ∪
            ((Finset.range M).filter (fun t => Nat.Coprime t M)).image (fun t => k * M + t) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hn, hcop⟩
        by_cases hlt : n < k * M
        · exact Or.inl ⟨hlt, hcop⟩
        · refine Or.inr ⟨n - k * M, ⟨by omega, ?_⟩, by omega⟩
          rw [← coprime_add_mul_iff k M (n - k * M)]
          have heq : k * M + (n - k * M) = n := by omega
          rwa [heq]
      · rintro (⟨hlt, hcop⟩ | ⟨t, ⟨ht, hcop⟩, rfl⟩)
        · exact ⟨by omega, hcop⟩
        · exact ⟨by omega, (coprime_add_mul_iff k M t).mpr hcop⟩
    have hdisj : Disjoint
        ((Finset.range (k * M)).filter (fun n => Nat.Coprime n M))
        (((Finset.range M).filter (fun t => Nat.Coprime t M)).image (fun t => k * M + t)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hn1 hn2
      rcases hn2 with ⟨t, _, rfl⟩
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun x y h => by omega)]
    have htot : ((Finset.range M).filter (fun t => Nat.Coprime t M)).card = M.totient := by
      rw [Nat.totient]
      congr 1
      ext t
      simp [Nat.coprime_comm]
    rw [htot]
    ring

private theorem q_gt_two (q : ℕ) (hq : 2 < q) (a : ℤ) (hgcd : Int.gcd a q = 1) :
    Tendsto (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) / x)
      atTop (𝓝 (0 : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm a q ▸ hgcd)).symm
  let b : ZMod q := -(a : ZMod q)
  have hb_unit : IsUnit b := ha_unit.neg
  have hb_ne : b ≠ (a : ZMod q) := by
    intro heq
    have h2a : (2 : ZMod q) * (a : ZMod q) = 0 := by
      rw [two_mul]
      calc
        (a : ZMod q) + (a : ZMod q) = (a : ZMod q) + b := by rw [heq]
        _ = (a : ZMod q) + -(a : ZMod q) := rfl
        _ = 0 := add_neg_cancel _
    rcases ha_unit with ⟨u, hu⟩
    have h2zero : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = (2 : ZMod q) * ((u * u⁻¹ : (ZMod q)ˣ) : ZMod q) := by simp
        _ = (2 : ZMod q) * ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) := by rw [Units.val_mul]
        _ = ((2 : ZMod q) * (a : ZMod q)) * (u⁻¹ : (ZMod q)ˣ) := by rw [hu]; ring
        _ = 0 := by rw [h2a, zero_mul]
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS_mem, hS_sum⟩ := exists_finset_primes_sum_gt hb_unit (-Real.log (ε / 2))
  let M : ℕ := ∏ p ∈ S, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hS_mem p hp).1.pos
  have htot_lt : (M.totient : ℝ) / (M : ℝ) < ε / 2 := by
    rw [totient_div_eq_prod S (fun p hp => (hS_mem p hp).1)]
    have hprod_le :
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
      · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS_mem p hp).1.one_le
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        linarith
      · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    have hexp_eq : ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) = Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib]
    have hexp_lt : Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) < ε / 2 := by
      calc
        Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) < Real.exp (Real.log (ε / 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
        _ = ε / 2 := Real.exp_log (by linarith)
    exact lt_of_le_of_lt (hprod_le.trans_eq hexp_eq) hexp_lt
  refine ⟨max 1 (2 * (M.totient : ℝ) / ε), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 * (M.totient : ℝ) / ε ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hsub : {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} ⊆
      ↑((Finset.range ((N / M + 1) * M)).filter (fun n => Nat.Coprime n M)) := by
    intro n ⟨hnD, hnx⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hnN : n ≤ N := (Nat.le_floor_iff (by linarith)).mpr hnx
    have hdiv : n < (N / M + 1) * M := by
      have hdm := Nat.div_add_mod N M
      have hml := Nat.mod_lt N hM_pos
      nlinarith
    refine ⟨hdiv, ?_⟩
    by_contra hncop
    obtain ⟨r, hr_prime, hr_dvd_n, hr_dvd_M⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hr_S : ∃ p ∈ S, r ∣ p := by
      exact (hr_prime.prime.dvd_finsetProd_iff _).mp hr_dvd_M
    rcases hr_S with ⟨p, hpS, hr_p⟩
    have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime (hS_mem p hpS).1).mp hr_p
    have hr_b : (r : ZMod q) = b := hr_eq_p ▸ (hS_mem p hpS).2
    have hr_a : (r : ℤ) ≡ a [ZMOD q] := hnD.2 r hr_prime hr_dvd_n
    have hr_za : (r : ZMod q) = (a : ZMod q) := by
      simpa using (ZMod.intCast_eq_intCast_iff (r : ℤ) a q).mpr hr_a
    exact hb_ne (hr_b.symm.trans hr_za)
  have hcard_le :
      Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} ≤ (N / M + 1) * M.totient := by
    calc
      Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x}
          ≤ Set.ncard (↑((Finset.range ((N / M + 1) * M)).filter (fun n => Nat.Coprime n M)) : Set ℕ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range ((N / M + 1) * M)).filter (fun n => Nat.Coprime n M)).card :=
        Set.ncard_coe_finset _
      _ = (N / M + 1) * M.totient := card_range_mul_coprime M (N / M + 1)
  have hcard_real :
      (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) / x ≤
        (M.totient : ℝ) / (M : ℝ) + (M.totient : ℝ) / x := by
    have h1 : (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) ≤
        ((N / M : ℕ) : ℝ) * (M.totient : ℝ) + (M.totient : ℝ) := by
      have hcast : ((Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℕ) : ℝ) ≤
          (((N / M + 1) * M.totient : ℕ) : ℝ) := by exact_mod_cast hcard_le
      push_cast at hcast
      linarith
    have h2 : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ x := by
      have hm : (N / M) * M ≤ N := Nat.div_mul_le_self N M
      have hm_r : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      exact le_trans hm_r (Nat.floor_le (by linarith))
    have hM_r : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hdiv_le : ((N / M : ℕ) : ℝ) ≤ x / (M : ℝ) := (le_div_iff₀ hM_r).mpr h2
    have h3 : ((N / M : ℕ) : ℝ) * (M.totient : ℝ) ≤ (x / (M : ℝ)) * (M.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
    calc
      (Set.ncard {n : ℕ | n ∈ OMA.S_mo_198866.D a q ∧ (n : ℝ) ≤ x} : ℝ) / x
          ≤ ((x / (M : ℝ)) * (M.totient : ℝ) + (M.totient : ℝ)) / x := by
        exact div_le_div_of_nonneg_right (by linarith) hx_pos.le
      _ = (M.totient : ℝ) / (M : ℝ) + (M.totient : ℝ) / x := by
        field_simp [hx_pos.ne', hM_r.ne']
  have hsecond : (M.totient : ℝ) / x ≤ ε / 2 := by
    rw [div_le_iff₀ hx_pos]
    have := (div_le_iff₀ hε).mp hx2
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hx_pos.le)]
  linarith

private theorem main_proof : type_of% @OMA.S_mo_198866.main := by
  intro q hq a hgcd
  by_cases hq2 : q = 2
  · subst hq2
    simpa using q_eq_two a hgcd
  · have hq_gt2 : 2 < q := lt_of_le_of_ne hq (Ne.symm hq2)
    simpa [hq2] using q_gt_two q hq_gt2 a hgcd

end OMA.P_mo_198866

theorem OMA.solution : type_of% @OMA.S_mo_198866.main := OMA.P_mo_198866.main_proof
