import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R3
import Mathlib

/-! A uniform lower bound for the density of smooth numbers at a fixed parameter. -/

-- Credit: @bigdegenenergy

open Filter Finset Asymptotics

private theorem thetaLower : ∀ᶠ x : ℝ in atTop,
    (Real.log 2 / 2) * x ≤ Chebyshev.theta x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (16 : ℝ)] with x h hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hs := Real.sq_sqrt hx0
  have hb : Real.log x ≤ (Real.log 2 / 16) * Real.sqrt x := by
    change ‖Real.log x‖ ≤ (Real.log 2 / 16) * ‖x ^ (1 / 2 : ℝ)‖ at h
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (Real.sqrt_nonneg x)] at h
    exact h
  have hsx := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
  have hlog : Real.log (x + 2) ≤ 2 * Real.log 2 + Real.log x := by
    calc
      _ ≤ Real.log (4 * x) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
          Real.log_pow]
        norm_num
  have herr : 2 * Real.sqrt x * Real.log x ≤ (Real.log 2 / 8) * x := by
    calc
      _ ≤ 2 * Real.sqrt x * ((Real.log 2 / 16) * Real.sqrt x) := by gcongr
      _ = (Real.log 2 / 8) * (Real.sqrt x) ^ 2 := by ring
      _ = _ := by rw [hs]
  have hsmall' : Real.log x ≤ (Real.log 2 / 16) * x :=
    hb.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
  have hconst := mul_le_mul_of_nonneg_right hx h2.le
  linarith [Chebyshev.theta_ge' hx1]

private def midPrimes (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

private theorem mem_midPrimes {a b p : ℕ} :
    p ∈ midPrimes a b ↔ (a < p ∧ p ≤ b ∧ p.Prime) := by
  unfold midPrimes
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hb, hprime⟩, ha⟩
    exact ⟨lt_of_not_ge (fun h => ha ⟨h, hprime⟩), hb, hprime⟩
  · rintro ⟨ha, hb, hprime⟩
    exact ⟨⟨hb, hprime⟩, fun h => ha.not_ge h.1⟩

private theorem sum_midPrimes_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℝ) :
    (∑ p ∈ midPrimes a b, f p) + (∑ p ∈ midPrimes b c, f p) =
      ∑ p ∈ midPrimes a c, f p := by
  have hu : midPrimes a b ∪ midPrimes b c = midPrimes a c := by
    ext p
    rw [Finset.mem_union, mem_midPrimes, mem_midPrimes, mem_midPrimes]
    constructor
    · rintro (⟨hp1, hp2, hpr⟩ | ⟨hp1, hp2, hpr⟩)
      · exact ⟨hp1, hp2.trans hbc, hpr⟩
      · exact ⟨hab.trans_lt hp1, hp2, hpr⟩
    · rintro ⟨hp1, hp2, hpr⟩
      by_cases hp : p ≤ b
      · exact Or.inl ⟨hp1, hp, hpr⟩
      · exact Or.inr ⟨lt_of_not_ge hp, hp2, hpr⟩
  have hd : Disjoint (midPrimes a b) (midPrimes b c) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (mem_midPrimes.mp hq).1.not_ge (mem_midPrimes.mp hp).2.1
  rw [← hu, sum_union hd]

private theorem primeBlock (t : ℕ) (ht : 0 < t)
    (hl : (Real.log 2 / 2) * ((8 * t : ℕ) : ℝ) ≤ Chebyshev.theta ((8 * t : ℕ) : ℝ)) :
    Real.log 2 / 4 ≤ ∑ p ∈ midPrimes t (8 * t), Real.log p / (p : ℝ) := by
  have htheta : (∑ p ∈ midPrimes t (8 * t), Real.log p) =
      Chebyshev.theta ((8 * t : ℕ) : ℝ) - Chebyshev.theta (t : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_sdiff_eq_sub (Nat.primesLE_mono (by omega))
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hu := Chebyshev.theta_le_log4_mul_x (x := (t : ℝ)) (by positivity)
  rw [h4] at hu
  have ht' : (0 : ℝ) < 8 * t := by positivity
  calc
    Real.log 2 / 4 = ((Real.log 2 / 4) * (8 * t)) / (8 * t) := by field_simp
    _ ≤ (∑ p ∈ midPrimes t (8 * t), Real.log p) / (8 * t) := by
      apply div_le_div_of_nonneg_right _ ht'.le
      rw [htheta]
      push_cast at hl ⊢
      linarith
    _ ≤ _ := by
      rw [sum_div]
      apply sum_le_sum
      intro p hp
      have hp' := mem_midPrimes.mp hp
      have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.2.2.pos
      apply div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp'.2.2.one_lt.le)) hpos
      exact_mod_cast hp'.2.1

-- Chebyshev bounds give a fixed amount of reciprocal-prime mass in (8^k, 8^(2k)].
private theorem primeMass : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
    (1 / 24 : ℝ) ≤ ∑ p ∈ midPrimes (8 ^ k) ((8 ^ k) ^ 2), (p : ℝ)⁻¹ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ∀ᶠ j : ℕ in atTop, (Real.log 2 / 2) * ((8 : ℝ) ^ j) ≤
      Chebyshev.theta ((8 : ℝ) ^ j) :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8 by norm_num)).eventually thetaLower
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hb
  refine ⟨max 1 J, le_max_left .., ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_left 1 J).trans hk
  have hkJ : J ≤ k := (le_max_right 1 J).trans hk
  have hblocks (j : ℕ) : (j : ℝ) * (Real.log 2 / 4) ≤
      ∑ p ∈ midPrimes (8 ^ k) (8 ^ (k + j)), Real.log p / (p : ℝ) := by
    induction j with
    | zero => simp [midPrimes]
    | succ j ih =>
      have hpow : 8 ^ (k + (j + 1)) = 8 * 8 ^ (k + j) := by
        rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
      have hll := hJ (k + (j + 1)) (by omega)
      have hl' : (Real.log 2 / 2) * ((8 * 8 ^ (k + j) : ℕ) : ℝ) ≤
          Chebyshev.theta ((8 * 8 ^ (k + j) : ℕ) : ℝ) := by
        rw [← hpow]
        exact_mod_cast hll
      have hh := primeBlock (8 ^ (k + j)) (by positivity) hl'
      rw [← hpow] at hh
      rw [← sum_midPrimes_add (8 ^ k) (8 ^ (k + j)) (8 ^ (k + (j + 1)))
        (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))]
      push_cast
      linarith
  have hb' := hblocks k
  rw [pow_add, ← pow_two] at hb'
  have log8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  let L : ℝ := 6 * k * Real.log 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : (∑ p ∈ midPrimes (8 ^ k) ((8 ^ k) ^ 2), Real.log p / (p : ℝ)) ≤
      L * ∑ p ∈ midPrimes (8 ^ k) ((8 ^ k) ^ 2), (p : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := mem_midPrimes.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.2.pos
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hp0.le)
    calc
      Real.log p ≤ Real.log (((8 : ℝ) ^ k) ^ (2 : ℕ)) :=
        Real.log_le_log hp0 (by exact_mod_cast hp'.2.1)
      _ = L := by rw [Real.log_pow, Real.log_pow, log8]; push_cast; dsimp [L]; ring
  apply (mul_le_mul_iff_right₀ hL).mp
  calc
    L * (1 / 24) = (k : ℝ) * (Real.log 2 / 4) := by dsimp [L]; ring
    _ ≤ _ := hb'.trans hc

private abbrev smooth (x y : ℕ) : Finset ℕ := Nat.smoothNumbersUpTo x (y+1)

private theorem mem_smooth {x y n : ℕ} : n ∈ smooth x y ↔
    1 ≤ n ∧ n ≤ x ∧ ∀ p ∈ n.primeFactors, p ≤ y := by
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers_iff_primeFactors_subset]
  simp only [Finset.subset_iff, Nat.mem_primesBelow, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn, h0, hp⟩
    exact ⟨by omega, hn, fun p h => (hp h).1⟩
  · rintro ⟨hn, hx, hp⟩
    exact ⟨hx, by omega, fun p h => ⟨hp p h, (Nat.mem_primeFactors.mp h).1⟩⟩

-- Counting pairs (p,n) with p in the prime band and p dividing n.
private theorem smoothRec (z m x : ℕ) (hz : 1 < z) (hx : x ≤ z ^ m) :
    (∑ p ∈ midPrimes z (z ^ 2), (smooth (x / p) (z ^ 2)).card) ≤
      (smooth x (z ^ 2)).card * m := by
  let S := smooth x (z ^ 2)
  let B := midPrimes z (z ^ 2)
  have hmap (p : ℕ) (hp : p ∈ B) : (smooth (x / p) (z ^ 2)).card ≤
      (S.filter (fun n => p ∣ n)).card := by
    have hp' := mem_midPrimes.mp hp
    refine card_le_card_of_injOn (fun n => p * n) ?_ ?_
    · intro n hn
      obtain ⟨hn1, hnx, hnp⟩ := mem_smooth.mp hn
      have hpos : 0 < p * n := Nat.mul_pos hp'.2.2.pos (by omega)
      change p * n ∈ S.filter (fun n => p ∣ n)
      refine mem_filter.mpr ⟨mem_smooth.mpr ⟨hpos, ?_, ?_⟩, dvd_mul_right _ _⟩
      · rw [mul_comm]
        exact (Nat.mul_le_mul_right _ hnx).trans (Nat.div_mul_le_self _ _)
      · intro q hq
        rw [Nat.primeFactors_mul hp'.2.2.ne_zero (by omega), mem_union] at hq
        rcases hq with hq | hq
        · obtain ⟨hq', hqd, _⟩ := Nat.mem_primeFactors.mp hq
          have he : p = q := (hp'.2.2.dvd_iff_eq hq'.ne_one).mp hqd
          exact he ▸ hp'.2.1
        · exact hnp q hq
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hp'.2.2.pos hab
  have hcount (n : ℕ) (hn : n ∈ S) : (B.filter (fun p => p ∣ n)).card ≤ m := by
    obtain ⟨hn1, hnx, _⟩ := mem_smooth.mp hn
    let T := B.filter (fun p => p ∣ n)
    have hsub : T ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpB, hpd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_midPrimes.mp hpB).2.2, hpd, by omega⟩
    apply (Nat.pow_le_pow_iff_right hz).mp
    calc
      z ^ T.card = ∏ p ∈ T, z := by simp
      _ ≤ ∏ p ∈ T, p := by
        apply prod_le_prod'
        intro p hp
        exact (mem_midPrimes.mp (mem_filter.mp hp).1).1.le
      _ ≤ n := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ hsub).trans
        (Nat.prod_primeFactors_dvd n))
      _ ≤ z ^ m := hnx.trans hx
  change (∑ p ∈ B, (smooth (x / p) (z ^ 2)).card) ≤ S.card * m
  calc
    _ ≤ ∑ p ∈ B, (S.filter (fun n => p ∣ n)).card := sum_le_sum hmap
    _ = ∑ n ∈ S, (B.filter (fun p => p ∣ n)).card := by
      have hboole (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
          (∑ a ∈ s, if f a then 1 else 0 : ℕ) = (s.filter f).card := by
        simpa using (Finset.sum_boole (R := ℕ) f s)
      simp_rw [← hboole]
      exact sum_comm
    _ ≤ ∑ n ∈ S, m := sum_le_sum hcount
    _ = _ := by simp

private theorem divFloorLower (p x : ℕ) (hp : 0 < p) (hpx : p ≤ x) :
    (x : ℝ) / (2 * p) ≤ ((x / p : ℕ) : ℝ) := by
  have h1 : 1 ≤ x / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpx)
  have hmod := Nat.mod_lt x hp
  have hsplit := Nat.mod_add_div x p
  have h : x ≤ 2 * p * (x / p) := by nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast h

private theorem density (m : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ z : ℕ, 1 < z → (1 / 24 : ℝ) ≤ ∑ p ∈ midPrimes z (z ^ 2), (p : ℝ)⁻¹ →
      ∀ x ≤ z ^ m, c * (x : ℝ) ≤ (smooth x (z ^ 2)).card := by
  have base (z x : ℕ) (hx : x ≤ z ^ 2) : (smooth x (z ^ 2)).card = x := by
    have he : smooth x (z ^ 2) = Icc 1 x := by
      ext n
      rw [mem_smooth, mem_Icc]
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
      intro p hp
      exact (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans (h.2.trans hx)
    rw [he, Nat.card_Icc]
    omega
  induction m with
  | zero =>
    refine ⟨1, by norm_num, le_rfl, fun z hz _ x hx => ?_⟩
    rw [base z x (by simpa using hx.trans (Nat.pow_le_pow_right hz.le (show 0 ≤ 2 by omega)))]
    simp
  | succ m ih =>
    obtain ⟨c, hc, hc1, ih⟩ := ih
    let C : ℝ := c / (48 * (m + 1 : ℝ))
    have hC : 0 < C := by dsimp [C]; positivity
    have hC1 : C ≤ 1 := by
      dsimp [C]
      apply (div_le_iff₀ (by positivity)).mpr
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith
    refine ⟨C, hC, hC1, fun z hz hmass x hx => ?_⟩
    by_cases hx' : x ≤ z ^ 2
    · rw [base z x hx']
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (show (0 : ℝ) ≤ x by positivity)
    have hupper := smoothRec z (m + 1) x hz hx
    have hupper' : (∑ p ∈ midPrimes z (z ^ 2), ((smooth (x / p) (z ^ 2)).card : ℝ)) ≤
        ((smooth x (z ^ 2)).card : ℝ) * (m + 1 : ℝ) := by exact_mod_cast hupper
    have hlower : (c * x / 2) * (∑ p ∈ midPrimes z (z ^ 2), (p : ℝ)⁻¹) ≤
        ∑ p ∈ midPrimes z (z ^ 2), ((smooth (x / p) (z ^ 2)).card : ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpz, hp2, hpp⟩ := mem_midPrimes.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hdiv : x / p ≤ z ^ m := by
        apply Nat.div_le_of_le_mul
        rw [pow_succ] at hx
        exact hx.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (z ^ m) hpz.le)
      calc
        _ = c * ((x : ℝ) / (2 * p)) := by field_simp
        _ ≤ c * ((x / p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (divFloorLower p x hpp.pos (by omega)) hc.le
        _ ≤ _ := ih z hz hmass (x / p) hdiv
    have hfin := (mul_le_mul_of_nonneg_left hmass (show 0 ≤ c * x / 2 by positivity)).trans
      (hlower.trans hupper')
    apply (mul_le_mul_iff_left₀ (show 0 < (m + 1 : ℝ) by positivity)).mp
    calc
      C * x * (m + 1 : ℝ) = (c * x / 2) * (1 / 24) := by dsimp [C]; field_simp; ring
      _ ≤ _ := hfin

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R3.H1 := by
  classical
  intro d hd
  obtain ⟨K, hK, hm⟩ := primeMass
  obtain ⟨c, hc, _, hden⟩ := density (2 * d)
  let b : ℕ := 8 ^ (2 * d)
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨c / b, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (b ^ K)] with P hP
  have hP0 : P ≠ 0 := (Nat.zero_lt_of_lt (lt_of_lt_of_le (by positivity) hP)).ne'
  let k := Nat.log b P
  have hkk : K ≤ k := (Nat.le_log_iff_pow_le hb hP0).mpr hP
  let z : ℕ := 8 ^ k
  have hz : 1 < z := Nat.one_lt_pow (by omega) (by decide)
  have hpow : z ^ (2 * d) = b ^ k := by dsimp [z, b]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hxP : z ^ (2 * d) ≤ P := hpow ▸ Nat.pow_log_le_self b hP0
  have hPx : P ≤ z ^ (2 * d) * b := by
    rw [hpow, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self hb P).le
  have hs := hden z hz (hm k hkk) (z ^ (2 * d)) le_rfl
  have hsub : smooth (z ^ (2 * d)) (z ^ 2) ⊆
      (Icc 1 P).filter (fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P) := by
    intro n hn
    obtain ⟨hn1, hnx, hnp⟩ := mem_smooth.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnx.trans hxP⟩, ?_⟩
    intro p hp
    rw [pow_mul] at hxP
    exact (Nat.pow_le_pow_left (hnp p hp) _).trans hxP
  calc
    (c / (b : ℝ)) * P ≤ c * (z ^ (2 * d) : ℕ) := by
      have hbr : (0 : ℝ) < b := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hbr).mpr
      have hh : (P : ℝ) ≤ ((z ^ (2 * d) : ℕ) : ℝ) * b := by exact_mod_cast hPx
      nlinarith
    _ ≤ _ := hs.trans (by exact_mod_cast card_le_card hsub)
