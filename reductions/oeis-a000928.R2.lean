import OMAStatements.S_oeis_a000928

/-!
# A reduction of the regular-prime density conjecture

Count an even index k as a hit when p² divides the sum of the kth powers
of the residues 0 through p−1. Faulhaber's formula identifies these hits
with the irregular Bernoulli indices. The two hypotheses concern the
relative frequencies of the exact hit counts. Adjacent-bin balance gives
each fixed frequency in terms of the zero-frequency bin, and tightness
allows the frequencies to be normalized by the exponential series.

Credit: @teamwong111
-/

open Filter Topology Finset
open OMA.S_oeis_a000928

namespace OMA.R_oeis_a000928_R2

private lemma integer_integralAt (p : ℕ) [Fact p.Prime] (x : ℤ) : Rat.padicValuation p (x : ℚ) ≤ 1 :=
  Int.padicValuation_le_one p x

private lemma nat_integralAt (p : ℕ) [Fact p.Prime] (x : ℕ) : Rat.padicValuation p (x : ℚ) ≤ 1 := by
  exact_mod_cast integer_integralAt p (x : ℤ)

private lemma integralAt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.padicValuation p x ≤ 1) (hy : Rat.padicValuation p y ≤ 1) : Rat.padicValuation p (x * y) ≤ 1 :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma valuation_unit {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) :
    Rat.padicValuation p (n : ℚ) = 1 := by
  have h := Int.padicValuation_eq_one_iff.mpr (show ¬ (p : ℤ) ∣ (n : ℤ) by exact_mod_cast hn)
  exact_mod_cast h

private lemma integralAt_div_unit {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) (x : ℚ) :
    Rat.padicValuation p (x / n) ≤ 1 ↔ Rat.padicValuation p x ≤ 1 := by
  simp only [map_div₀, valuation_unit hn, div_one]

private lemma bernoulli_integralAt {p k : ℕ} [Fact p.Prime] (hk : k + 1 < p) :
    Rat.padicValuation p (bernoulli k) ≤ 1 := by
  have hprime : ∀ m, m + 1 < p → Rat.padicValuation p (bernoulli' m) ≤ 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [bernoulli'_def]
      apply (Rat.padicValuation p).map_sub_le (by simp)
      apply (Rat.padicValuation p).map_sum_le
      intro i hi
      have him := Finset.mem_range.mp hi
      apply integralAt_mul _ (ih i him (by omega))
      have hu : ¬ p ∣ m - i + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simpa only [Nat.cast_add, Nat.cast_sub him.le, Nat.cast_one] using
        (integralAt_div_unit hu _).mpr (nat_integralAt p (m.choose i))
  by_cases h : k = 1
  · subst k
    rw [bernoulli_one, neg_div]
    simpa using
      (integralAt_div_unit (p := p) (n := 2) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) 1).mpr
        (by simp)
  · simpa [bernoulli_eq_bernoulli'_of_ne_one h] using hprime k hk

/-- Dividing an integer by a power of `p` leaves it `p`-integral exactly when the
whole prime power divides the integer. -/
private lemma integralAt_div_pow {p : ℕ} [hp : Fact p.Prime] (z : ℤ) (s : ℕ) :
    Rat.padicValuation p ((z : ℚ) / p ^ s) ≤ 1 ↔ (p : ℤ) ^ s ∣ z := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hd : ((z : ℚ) / p ^ s).den ∣ p ^ s := by
    have hh := Rat.den_dvd z ((p : ℤ) ^ s)
    rw [Rat.divInt_eq_div] at hh
    exact_mod_cast hh
  rw [Rat.padicValuation_le_one_iff]
  have hden : ¬p ∣ ((z : ℚ) / p ^ s).den ↔ ((z : ℚ) / p ^ s).den = 1 := by
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    rw [he]
    cases e with
    | zero => simp [hp.out.not_dvd_one]
    | succ e => simp [pow_succ, hp.out.ne_one]
  rw [hden]
  simpa using Rat.den_div_intCast_eq_one_iff z ((p : ℤ) ^ s) (by positivity)

private lemma integralAt_div_prime_iff_num {p : ℕ} [Fact p.Prime] {b : ℚ} (hb : Rat.padicValuation p b ≤ 1) :
    Rat.padicValuation p (b / p) ≤ 1 ↔ (p : ℤ) ∣ b.num := by
  have hu := Rat.padicValuation_le_one_iff.mp hb
  have h : b / p = ((b.num : ℚ) / p) / b.den := by
    conv_lhs => rw [← b.num_div_den]
    ring
  rw [h, integralAt_div_unit hu]
  simpa using integralAt_div_pow (p := p) b.num 1

/-- Faulhaber's formula after division by `p²`; all terms before the leading
Bernoulli number have `p`-integral coefficients. -/
private lemma powerSum_scaled {p k : ℕ} [hp : Fact p.Prime] (hk : k + 1 < p) :
    ∃ r : ℚ, Rat.padicValuation p r ≤ 1 ∧
      ((∑ a ∈ Finset.range p, a ^ k : ℕ) : ℚ) / p ^ 2 = bernoulli k / p + r := by
  let f (i : ℕ) : ℚ := bernoulli i * ((k + 1).choose i) * (p : ℚ) ^ (k - 1 - i) / (k + 1)
  refine ⟨∑ i ∈ range k, f i, ?_, ?_⟩
  · apply (Rat.padicValuation p).map_sum_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hu : ¬ p ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (by omega) hk
    dsimp [f]
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
    apply (integralAt_div_unit hu _).mpr
    apply integralAt_mul (integralAt_mul (bernoulli_integralAt (by omega)) (nat_integralAt p _))
    exact_mod_cast nat_integralAt p (p ^ (k - 1 - i))
  · push_cast
    rw [sum_range_pow, sum_range_succ, add_div, Finset.sum_div]
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hkn : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [add_comm]
    congr 1
    · rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega]
      push_cast
      field_simp
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show k + 1 - i = (k - 1 - i) + 2 by omega, pow_add]
      unfold f
      field_simp

/-- A finite certificate for Bernoulli numerator divisibility in the full admissible range. -/
theorem powerSumCriterion {p k : ℕ} (hp : p.Prime) (hk : k + 1 < p) :
    (p : ℤ) ∣ (bernoulli k).num ↔ p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  let S : ℕ := ∑ a ∈ Finset.range p, a ^ k
  have hsum : Rat.padicValuation p ((S : ℚ) / p ^ 2) ≤ 1 ↔ p ^ 2 ∣ S := by
    simpa only [Int.cast_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] using
      (integralAt_div_pow (p := p) (S : ℤ) 2)
  obtain ⟨r, hr, heq⟩ := powerSum_scaled (p := p) hk
  rw [← integralAt_div_prime_iff_num (bernoulli_integralAt hk), ← hsum]
  change Rat.padicValuation p (bernoulli k / p) ≤ 1 ↔ Rat.padicValuation p (((∑ a ∈ range p, a ^ k : ℕ) : ℚ) / p ^ 2) ≤ 1
  rw [heq]
  constructor
  · intro hb
    exact (Rat.padicValuation p).map_add_le hb hr
  · intro hsumr
    simpa using (Rat.padicValuation p).map_sub_le hsumr hr

/-- The exact project predicate can be tested using only natural-number power sums. -/
theorem isIrregular_iff_powerSum {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a000928.IsIrregular p ↔
      ∃ k ∈ Finset.Icc 2 (p - 3), Even k ∧ p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ k := by
  unfold OMA.S_oeis_a000928.IsIrregular
  refine exists_congr fun k => ?_
  refine and_congr_right fun hmem => ?_
  have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
  exact and_congr_right fun _ => powerSumCriterion hp (by omega)

/-- Tight histograms with the asymptotic adjacent-bin ratios of a Poisson law
of mean `1/2` have limiting zero-bin mass `exp(-1/2)`. -/
lemma balanceLimit (f : ℕ → ℕ → ℝ) (hnonneg : ∀ x r, 0 ≤ f x r)
    (hmass : ∀ x R, ∑ r ∈ Finset.range R, f x r ≤ 1)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ᶠ x : ℕ in atTop, 1 - ε ≤ ∑ r ∈ Finset.range R, f x r)
    (hbal : ∀ r : ℕ, Tendsto (fun x : ℕ => 2 * ((r : ℝ) + 1) * f x (r + 1) - f x r)
      atTop (𝓝 0)) : Tendsto (fun x : ℕ => f x 0) atTop (𝓝 (Real.exp (-1 / 2))) := by
  let c (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r / r.factorial
  have hc (r : ℕ) : c (r + 1) = c r / (2 * ((r : ℝ) + 1)) := by
    dsimp [c]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hf : (r.factorial : ℝ) ≠ 0 := by positivity
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hlevels (r : ℕ) : Tendsto (fun x => f x r - c r * f x 0) atTop (𝓝 0) := by
    induction r with
    | zero => simp [c]
    | succ r ih =>
      have ht := ((hbal r).add ih).div_const (2 * ((r : ℝ) + 1))
      have hd : 2 * ((r : ℝ) + 1) ≠ 0 := by positivity
      simp only [add_zero, zero_div] at ht
      refine ht.congr fun x => ?_
      rw [hc]
      field_simp
      ring
  let C (R : ℕ) : ℝ := ∑ r ∈ range R, c r
  have hexp : Tendsto C atTop (𝓝 (Real.exp (1 / 2))) := by
    have hs : HasSum c (Real.exp (1 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
    exact hs.tendsto_sum_nat
  have hpartial (R : ℕ) : Tendsto (fun x => (∑ r ∈ range R, f x r) - C R * f x 0)
      atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (range R) fun r _ => hlevels r
    simpa [C, Finset.sum_sub_distrib, Finset.sum_mul] using ht
  have hzero (x : ℕ) : f x 0 ≤ 1 := by simpa using hmass x 1
  have hnorm : Tendsto (fun x => Real.exp (1 / 2) * f x 0) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by linarith
    obtain ⟨R₁, ht⟩ := htight (ε / 4) hδ
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hexp) (ε / 4) hδ)
    let R := max R₁ R₂
    have hC : |C R - Real.exp (1 / 2)| < ε / 4 := by
      simpa [Real.dist_eq] using hR₂ R (le_max_right ..)
    filter_upwards [ht, (Metric.tendsto_nhds.mp (hpartial R)) (ε / 4) hδ] with x hx hsum
    have hmassR := hmass x R
    have hlow : 1 - ε / 4 ≤ ∑ r ∈ range R, f x r := by
      exact hx.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left ..)) (fun i _ _ => hnonneg x i))
    have habs : |(C R - Real.exp (1 / 2)) * f x 0| < ε / 4 := by
      rw [abs_mul, abs_of_nonneg (hnonneg x 0)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hzero x)).trans_lt hC
    rw [Real.dist_eq, sub_zero] at hsum
    rw [abs_lt] at habs hsum
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [habs.1, habs.2, hsum.1, hsum.2]
  have hlast := hnorm.div_const (Real.exp (1 / 2))
  have hed : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  simpa [mul_div_cancel_left₀, hed, one_div] using hlast

/-- Adjacent frequencies of modular power-sum hit counts satisfy a balance relation. -/
def H1 : Prop :=
  let hits (p : ℕ) := ((Icc 2 (p - 3)).filter fun k =>
    Even k ∧ p ^ 2 ∣ ∑ a ∈ range p, a ^ k).card
  let freq (x r : ℕ) : ℝ :=
    (((range (x + 1)).filter Nat.Prime).filter fun p => hits p = r).card / (Nat.primeCounting x : ℝ)
  ∀ r : ℕ, Tendsto (fun x : ℕ => 2 * ((r : ℝ) + 1) * freq x (r + 1) - freq x r) atTop (𝓝 0)

/-- For each tolerance, one fixed hit-count cutoff captures all but that fraction of primes asymptotically. -/
def H2 : Prop :=
  let hits (p : ℕ) := ((Icc 2 (p - 3)).filter fun k =>
    Even k ∧ p ^ 2 ∣ ∑ a ∈ range p, a ^ k).card
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x : ℕ in atTop,
    1 - ε ≤ (((range (x + 1)).filter Nat.Prime).filter fun p => hits p ≤ K).card /
      (Nat.primeCounting x : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000928.main := by
  classical
  intro h₁ h₂
  let hits (p : ℕ) := ((Icc 2 (p - 3)).filter fun k =>
    Even k ∧ p ^ 2 ∣ ∑ a ∈ range p, a ^ k).card
  let primes (x : ℕ) := (range (x + 1)).filter Nat.Prime
  let freq (x r : ℕ) : ℝ :=
    ((primes x).filter fun p => hits p = r).card / (Nat.primeCounting x : ℝ)
  have hpart (x R : ℕ) : ∑ r ∈ range R, freq x r =
      ((primes x).filter fun p => hits p < R).card / (Nat.primeCounting x : ℝ) := by
    simp only [freq, ← Finset.sum_div, ← Nat.cast_sum]
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_range]
  have hmass (x R : ℕ) : ∑ r ∈ range R, freq x r ≤ 1 := by
    rw [hpart]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    have hπ : (primes x).card = Nat.primeCounting x := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [← hπ]
    exact Finset.card_filter_le _ _
  have htight (ε : ℝ) (hε : 0 < ε) : ∃ R : ℕ,
      ∀ᶠ x : ℕ in atTop, 1 - ε ≤ ∑ r ∈ range R, freq x r := by
    obtain ⟨K, hK⟩ := h₂ ε hε
    refine ⟨K + 1, ?_⟩
    filter_upwards [hK] with x hx
    rw [hpart]
    simpa only [Nat.lt_succ_iff] using hx
  have hzero (x : ℕ) : ((primes x).filter fun p => hits p = 0).card = regularCount x := by
    unfold regularCount
    congr 1
    ext p
    simp only [primes, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨hp₁, hp₂⟩, hz⟩
      refine ⟨hp₁, hp₂, ?_⟩
      intro hirr
      obtain ⟨k, hmem, hhit⟩ := (isIrregular_iff_powerSum hp₂).mp hirr
      have hm : k ∈ (Icc 2 (p - 3)).filter (fun k =>
          Even k ∧ p ^ 2 ∣ ∑ a ∈ range p, a ^ k) := mem_filter.mpr ⟨hmem, hhit⟩
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨k, hm⟩)) hz
    · rintro ⟨hp₁, hp₂, hreg⟩
      refine ⟨⟨hp₁, hp₂⟩, ?_⟩
      by_contra hn
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨hmem, hhit⟩ := mem_filter.mp hk
      exact hreg ((isIrregular_iff_powerSum hp₂).mpr ⟨k, hmem, hhit⟩)
  have hlim := balanceLimit freq (fun x r => by dsimp [freq]; positivity)
    hmass htight h₁
  simpa only [freq, hzero] using hlim

end OMA.R_oeis_a000928_R2
