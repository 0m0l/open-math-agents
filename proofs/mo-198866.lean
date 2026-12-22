import OMAStatements.S_mo_198866

open OMA.S_mo_198866
open Filter Topology Finset
open ArithmeticFunction.vonMangoldt

namespace OMA.P_mo_198866

lemma divergent {q : ℕ} [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = b then (n : ℝ)⁻¹ else 0) := by
  classical
  intro hs
  let B := fun n : ℕ => (if n.Prime ∧ (n : ZMod q) = b then (n : ℝ)⁻¹ else 0) +
    (if n.Prime then 0 else residueClass b n) / n
  have hB : Summable B := hs.add (summable_residueClass_non_primes_div b)
  let f := fun (x : ℝ) (n : ℕ) => (x - 1) * (residueClass b n / (n : ℝ) ^ x)
  have hlim : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    convert tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hB ?_ ?_ using 1
    · simp
    · intro n
      by_cases hn : n = 0
      · simpa [f, hn] using (tendsto_const_nhds (x := (0 : ℝ)))
      · have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have hc : ContinuousAt (fun x => f x n) 1 := by
          unfold f
          exact (continuousAt_id.sub continuousAt_const).mul
            (continuousAt_const.div (Real.continuousAt_const_rpow hnc) (by simpa using hnc))
        simpa [f] using hc.continuousWithinAt.tendsto
    · have hx : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ∈ Set.Ioc 1 2 := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (1 : ℝ) < 2)]
        exact self_mem_nhdsWithin
      filter_upwards [hx] with x hx n
      have hx1 := hx.1
      have hx2 := hx.2
      have hr := residueClass_nonneg b n
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
      by_cases hn : n = 0
      · subst n
        simp [f, B]
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      by_cases hp : n.Prime
      · by_cases he : (n : ZMod q) = b
        · have hlog : (x - 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (x - 1) := by
            rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log _)]
            linarith [Real.add_one_le_exp ((x - 1) * Real.log (n : ℝ))]
          have hr' := residueClass_le b n
          have hm := ArithmeticFunction.vonMangoldt_le_log (n := n)
          simp only [B, hp, he, and_self, if_true, zero_div, add_zero]
          dsimp [f]
          calc
            _ = ((x - 1) * residueClass b n) / (n : ℝ) ^ x := by ring
            _ ≤ ((x - 1) * Real.log (n : ℝ)) / (n : ℝ) ^ x :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hr'.trans hm) (sub_nonneg.mpr hx1.le)) (by positivity)
            _ ≤ (n : ℝ) ^ (x - 1) / (n : ℝ) ^ x :=
              div_le_div_of_nonneg_right hlog (by positivity)
            _ = (n : ℝ)⁻¹ := by rw [← Real.rpow_sub hnpos, show x - 1 - x = -1 by ring, Real.rpow_neg_one]
        · simp [f, B, hp, he, residueClass, Set.indicator_of_notMem]
      · simp only [B, hp, false_and, if_false, zero_add]
        dsimp [f]
        have hh : (n : ℝ) ≤ (n : ℝ) ^ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx1.le
        calc
          _ ≤ 1 * (residueClass b n / (n : ℝ) ^ x) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left hr hnpos hh
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hb
  have hlim' : Tendsto (fun x : ℝ => (∑' n, f x n) + C * (x - 1))
      (𝓝[>] 1) (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => C * (x - 1)) (𝓝[>] 1) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => C * (x - 1)) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).continuousWithinAt.tendsto
    simpa using hlim.add H
  have hle : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), (q.totient : ℝ)⁻¹ ≤ (∑' n, f x n) + C * (x - 1) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (1 : ℝ) < 2)]
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := hC hx
    have hpos : 0 < x - 1 := sub_pos.mpr hx.1
    have hh := (div_le_iff₀ hpos).mp (sub_le_iff_le_add.mp h)
    rw [add_mul] at hh
    simpa [f, tsum_mul_left, mul_comm] using hh
  have := ge_of_tendsto hlim' hle
  have hpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  exact (not_le_of_gt (inv_pos.mpr hpos)) this

lemma odds (a : ℤ) (ha : Int.gcd a 2 = 1) : D a 2 = {n | Odd n} := by
  have hau : IsUnit (a : ZMod 2) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
    exact Int.isCoprime_iff_gcd_eq_one.mpr ha
  have ha1 : (a : ZMod 2) = 1 := by
    have h : ∀ z : ZMod 2, IsUnit z → z = 1 := by decide
    exact h _ hau
  have hmod (p : ℕ) : ((p : ℤ) ≡ a [ZMOD 2]) ↔ p % 2 = 1 := by
    change ((p : ℤ) ≡ a [ZMOD ((2 : ℕ) : ℤ)]) ↔ p % 2 = 1
    rw [← ZMod.intCast_eq_intCast_iff (p : ℤ) a 2, Int.cast_natCast, ha1]
    have hv : ZMod.val (1 : ZMod 2) = 1 := by decide
    constructor
    · intro h
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast, hv] using this
    · intro h
      apply ZMod.val_injective 2
      simpa [ZMod.val_natCast, hv] using h
  ext n
  simp only [D, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, h⟩
    by_contra hn
    have hd : 2 ∣ n := by simpa [Nat.not_odd_iff_even, even_iff_two_dvd] using hn
    have := (hmod 2).mp (h 2 Nat.prime_two hd)
    norm_num at this
  · intro hn
    refine ⟨by obtain ⟨k, hk⟩ := hn; omega, fun p hp hd => (hmod p).mpr ?_⟩
    rcases hp.eq_two_or_odd with h | h
    · subst p
      obtain ⟨k, hk⟩ := hn
      omega
    · exact h

lemma oddcount (a : ℤ) (ha : Int.gcd a 2 = 1) {x : ℝ} (hx : 1 ≤ x) :
    {n : ℕ | n ∈ D a 2 ∧ (n : ℝ) ≤ x}.ncard = ⌊(x + 1) / 2⌋₊ := by
  rw [odds a ha]
  have he : {n : ℕ | n ∈ {n | Odd n} ∧ (n : ℝ) ≤ x} =
      (fun k : ℕ => 2*k+1) '' Set.Iio ⌊(x+1)/2⌋₊ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, hn⟩
      refine ⟨k, ?_, rfl⟩
      apply Nat.lt_iff_add_one_le.mpr
      apply Nat.le_floor
      push_cast at *
      linarith
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      have h := (Nat.le_floor_iff (by positivity : 0 ≤ (x+1)/2)).mp (Nat.succ_le_of_lt hk)
      push_cast at *
      linarith
  rw [he, Set.ncard_image_of_injective _ (by intro m n h; change 2*m+1 = 2*n+1 at h; omega), Set.ncard_Iio_nat]

end OMA.P_mo_198866

open OMA.P_mo_198866

theorem OMA.solution : type_of% @OMA.S_mo_198866.main := by
  classical
  intro q hq a ha
  by_cases h2 : q = 2
  · subst q
    simp only [if_true, eq_self]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun x : ℝ => 1/2 - x⁻¹) (h := fun x : ℝ => 1/2 + x⁻¹)
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [oddcount a ha hx, le_div_iff₀ (by positivity : 0 < x), sub_mul, inv_mul_cancel₀ (by positivity : x ≠ 0)]
      linarith [Nat.lt_floor_add_one ((x+1)/2)]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [oddcount a ha hx, div_le_iff₀ (by positivity : 0 < x), add_mul, inv_mul_cancel₀ (by positivity : x ≠ 0)]
      linarith [Nat.floor_le (by positivity : 0 ≤ (x+1)/2)]
  · simp only [if_neg h2]
    haveI : NeZero q := ⟨by omega⟩
    haveI : Fact (2 < q) := ⟨by omega⟩
    obtain ⟨b, hb, hba⟩ : ∃ b : ZMod q, IsUnit b ∧ b ≠ (a : ZMod q) := by
      by_cases h : (a : ZMod q) = 1
      · exact ⟨-1, isUnit_one.neg, by rw [h]; exact ZMod.neg_one_ne_one⟩
      · exact ⟨1, isUnit_one, Ne.symm h⟩
    let w := fun n : ℕ => if n.Prime ∧ (n : ZMod q) = b then (n : ℝ)⁻¹ else 0
    have hw := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := w) (by intro n; dsimp [w]; positivity)).mp (divergent b hb)
    rw [tendsto_order]
    constructor
    · intro z hz
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact hz.trans_le (by positivity)
    · intro z hz
      have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw)
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht).2 (z/2) (by positivity)).exists
      let s := (range N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = b)
      let m := ∏ p ∈ s, p
      have hp (p : ℕ) (h : p ∈ s) : p.Prime := (mem_filter.mp h).2.1
      have hm : 0 < m := prod_pos (fun p h => (hp p h).pos)
      have hfac : m.primeFactors = s := Nat.primeFactors_prod hp
      have hsmall : (m.totient : ℝ) / m < z / 2 := by
        have hprod : (m.totient : ℝ) = m * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
          have h := congrArg (fun r : ℚ => (r : ℝ)) (show (m.totient : ℚ) = m * ∏ p ∈ s, (1 - (p : ℚ)⁻¹) by rw [Nat.totient_eq_mul_prod_factors, hfac])
          simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using h
        rw [hprod, mul_div_cancel_left₀ _ (by positivity : (m : ℝ) ≠ 0)]
        have hs : ∑ p ∈ s, (p : ℝ)⁻¹ = ∑ p ∈ range N, w p := by simp [s, w, sum_filter]
        calc
          _ ≤ ∏ p ∈ s, Real.exp (-(p : ℝ)⁻¹) := by
            apply Finset.prod_le_prod
            · intro p h
              have := (hp p h).two_le
              exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega)))
            · intro p _
              linarith [Real.add_one_le_exp (-(p : ℝ)⁻¹)]
          _ = _ := by rw [← Real.exp_sum, sum_neg_distrib, hs]; rfl
          _ < _ := hN
      filter_upwards [eventually_ge_atTop (max 1 (2 * (m.totient : ℝ) / z + 2))] with x hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hxpos : 0 < x := by linarith
      have hcount : {n : ℕ | n ∈ D a q ∧ (n : ℝ) ≤ x}.ncard ≤ m.totient * (⌊x⌋₊ / m + 1) := by
        refine (Set.ncard_le_ncard (t := (↑((Ico 1 (1+⌊x⌋₊)).filter (fun n => m.Coprime n)) : Set ℕ)) ?_).trans ?_
        · intro n hn
          obtain ⟨⟨hnpos, hnpr⟩, hnx⟩ := hn
          simp only [mem_coe, mem_filter, mem_Ico]
          refine ⟨⟨hnpos, by have := Nat.le_floor hnx; omega⟩, ?_⟩
          by_contra h
          obtain ⟨p, hprime, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
          have hps : p ∈ s := hfac ▸ Nat.mem_primeFactors.mpr ⟨hprime, hpm, hm.ne'⟩
          apply hba
          have he := (mem_filter.mp hps).2.2
          have hmod := (ZMod.intCast_eq_intCast_iff (p : ℤ) a q).mpr (hnpr p hprime hpn)
          simpa [he] using hmod
        · rw [Set.ncard_coe_finset]
          exact Nat.Ico_filter_coprime_le 1 ⌊x⌋₊ hm.ne'
      rw [div_lt_iff₀ hxpos]
      have hc : ({n : ℕ | n ∈ D a q ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (m.totient : ℝ) * (x / m + 1) := by
        have hc0 : ({n : ℕ | n ∈ D a q ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (m.totient : ℝ) * ((⌊x⌋₊ / m : ℕ) + 1) := by exact_mod_cast hcount
        exact hc0.trans (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (by positivity))) 1) (by positivity))
      have hx2 := (le_max_right _ _).trans hx
      have hlarge : (m.totient : ℝ) < z/2*x := by
        have := (div_le_iff₀ hz).mp (show 2 * (m.totient : ℝ) / z ≤ x - 2 by linarith)
        nlinarith
      have hsplit : (m.totient : ℝ) * (x / m + 1) = (m.totient : ℝ) / m * x + (m.totient : ℝ) := by ring
      rw [hsplit] at hc
      linarith [mul_lt_mul_of_pos_right hsmall hxpos]
