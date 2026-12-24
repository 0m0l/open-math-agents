import OMAReductions.R_arxiv_1903_09619_R1
import Mathlib

-- Reduction arxiv-1903.09619.R1.H2.R1 of step arxiv-1903.09619.R1.H2
-- Credit: @Falcury

namespace OMA.R_arxiv_1903_09619_R1_H2_R1

open Filter Finset
open scoped Topology ArithmeticFunction.vonMangoldt

/-- Count multiples against a common cutoff n, including divisors bigger than m. -/
private lemma count (w : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n) :
    (∑ k ∈ Icc 1 m, ∑ d ∈ k.divisors, w d) =
      ∑ d ∈ Ioc 0 n, ((m / d : ℕ) : ℝ) * w d := by
  have he (k : ℕ) (hk : k ∈ Icc 1 m) :
      k.divisors = (Ioc 0 n).filter (fun d => d ∣ k) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl, (Nat.le_of_dvd hl h.1).trans
      (hu.trans hm)⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  calc
    _ = ∑ k ∈ Icc 1 m, ∑ d ∈ Ioc 0 n, if d ∣ k then w d else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [he k hk, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have e : (Icc 1 m).filter (fun k => d ∣ k) =
          (range m.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
        ext k
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [← sum_filter, e, sum_const, Nat.card_multiples', nsmul_eq_mul]

/-- The same harmonic sum works simultaneously at both scales.
The implied constant is independent even of the dilation. -/
private lemma approx (h w : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hid : ∀ k : ℕ, 0 < k → |h k - ∑ d ∈ k.divisors, w d| ≤ 1)
    (hw : ∀ d, |w d| ≤ C * Λ d) {m n : ℕ} (hm : m ≤ n) :
    |(∑ k ∈ Icc 1 m, h k) - m * ∑ d ∈ Ioc 0 n, w d / d| ≤
      (1 + C * (Real.log 4 + 4)) * n := by
  have h₁ : |(∑ k ∈ Icc 1 m, h k) - ∑ d ∈ Ioc 0 n, ((m / d : ℕ) : ℝ) * w d| ≤ (n : ℝ) := by
    rw [← count w hm, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun k hk => hid k (mem_Icc.mp hk).1)).trans ?_)
    simpa using (Nat.cast_le.mpr hm : (m : ℝ) ≤ n)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ ?_).trans
    (show (n : ℝ) + C * ((Real.log 4 + 4) * n) ≤ _ by exact le_of_eq (by ring)))
  have hb := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
  rw [Chebyshev.psi, Nat.floor_natCast] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hc)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [show (m : ℝ) * (w d / d) = ((m : ℝ) / d) * w d by ring, ← sub_mul, abs_mul]
  have hf : |((m / d : ℕ) : ℝ) - (m : ℝ) / d| ≤ 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((m : ℝ) / d)],
      by linarith [Nat.floor_le (show 0 ≤ (m : ℝ) / d by positivity)]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (hw d)

private lemma sparse :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_const_nhds (x := Real.log 4)).div_atTop (Real.tendsto_log_atTop.comp hs)
  have ht := hl.add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hs)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h := Chebyshev.pi_le_log4_mul_div hn'
  rw [Nat.floor_natCast] at h
  simp only [Function.comp_apply]
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < Real.sqrt n := by positivity
  rw [div_le_iff₀ hn0, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul,
    show (n : ℝ) / Real.sqrt n = Real.sqrt n from
      (div_eq_iff hs0.ne').mpr (Real.mul_self_sqrt hn0.le).symm]
  exact h

private lemma scale (h w : ℕ → ℝ) {C δ r : ℝ} (hc : 0 ≤ C)
    (hid : ∀ k : ℕ, 0 < k → |h k - ∑ d ∈ k.divisors, w d| ≤ 1)
    (hw : ∀ d, |w d| ≤ C * Λ d)
    (ha : Tendsto (fun n : ℕ => (∑ d ∈ Ioc 0 n, w d / d) *
      ((Nat.primeCounting n : ℝ) / n)) atTop (𝓝 δ))
    (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n)
    (hr : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => (∑ k ∈ Icc 1 (f n), h k) * (Nat.primeCounting n : ℝ) /
      (n : ℝ)^2) atTop (𝓝 (r * δ)) := by
  let e (n : ℕ) := ((∑ k ∈ Icc 1 (f n), h k) -
    f n * ∑ d ∈ Ioc 0 n, w d / d) * (Nat.primeCounting n : ℝ) / (n : ℝ)^2
  have he : Tendsto e atTop (𝓝 0) := by
    have hu := sparse.const_mul (1 + C * (Real.log 4 + 4))
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [e]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (Nat.primeCounting n) : (0 : ℝ) ≤ _),
      abs_of_nonneg (sq_nonneg (n : ℝ))]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (approx h w hc hid hw (hf n)) (Nat.cast_nonneg _))
      (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  have ht := he.add (hr.mul ha)
  rw [zero_add] at ht
  apply ht.congr
  intro n
  dsimp [e]
  ring

private lemma transfer (h w : ℕ → ℝ) {C b : ℝ} (hc : 0 ≤ C)
    (hid : ∀ k : ℕ, 0 < k → |h k - ∑ d ∈ k.divisors, w d| ≤ 1)
    (hw : ∀ d, |w d| ≤ C * Λ d)
    (hb : 0 < b) (hb' : b < 1)
    (ha : Tendsto (fun n : ℕ => (∑ d ∈ Ioc 0 n, w d / d) *
      ((Nat.primeCounting n : ℝ) / n)) atTop (𝓝 (1 + b))) :
    Tendsto (fun n : ℕ => ((n : ℝ)^2 / (∑ k ∈ Icc 1 n, h k) +
      (b*n)^2 / (∑ k ∈ Icc 1 ⌊b*n⌋₊, h k)) / (Nat.primeCounting n : ℝ)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  have hf (n : ℕ) : ⌊b * (n : ℝ)⌋₊ ≤ n := by
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb'.le)
  have hr : Tendsto (fun n : ℕ => (⌊b * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have h₁ := scale h w hc hid hw ha (fun n => n) (fun n => le_rfl) hi
  have h₂ := scale h w hc hid hw ha (fun n => ⌊b * (n : ℝ)⌋₊) hf hr
  have ht := (h₁.inv₀ (by positivity)).add
    ((tendsto_const_nhds (x := b^2)).div h₂ (by positivity))
  rw [show (1 * (1 + b))⁻¹ + b^2 / (b * (1 + b)) = 1 by field_simp] at ht
  apply ht.congr
  intro n
  simp only [Pi.div_apply, inv_div, div_div_eq_mul_div, div_mul_eq_div_div, mul_pow, add_div]


private lemma halve {k : ℕ} (hk : Even k) : 2 * k.totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp [hz]
    obtain ⟨q,rfl⟩ := even_iff_two_dvd.mp hk
    rcases Nat.even_or_odd q with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      exact Nat.mul_le_mul_left 2 (ih q (by omega) he)
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le q)

/-- Even totient orbits halve at each step up to and including 2 → 1. -/
private lemma orbit {k : ℕ} (h : 0 < k) (hk : Even k) :
    ∃ j : ℕ, Nat.totient^[j] k = 1 ∧ 2^j ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : k = 2
    · subst k
      exact ⟨1,by simp,by simp⟩
    have hl : 2 < k := by have := even_iff_two_dvd.mp hk; omega
    obtain ⟨j,hj,hj'⟩ := ih k.totient (Nat.totient_lt k (by omega))
      (Nat.totient_pos.mpr h) (Nat.totient_even hl)
    exact ⟨j+1, by rw [Function.iterate_succ_apply, hj],
      by rw [pow_succ', mul_comm 2]; nlinarith [halve hk]⟩

private lemma weight (d : ℕ) :
    |(if IsPrimePow d then
      (if d.minFac = 2 then (1 : ℝ) else
        ((sInf {j : ℕ | Nat.totient^[j] (d.minFac - 1) = 1} : ℕ) : ℝ)) else 0)| ≤
        (Real.log 2)⁻¹ * Λ d := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases hd : IsPrimePow d
  · rw [if_pos hd, if_pos hd]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h2 : d.minFac = 2
    · rw [if_pos h2, h2, Nat.cast_ofNat, inv_mul_cancel₀ hl.ne', abs_one]
    rw [if_neg h2, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div,
      le_div_iff₀ hl]
    have hp := Nat.minFac_prime (ne_of_gt hd.one_lt)
    have he := hp.odd_of_ne_two h2
    obtain ⟨j,hj,hj'⟩ := orbit (k := d.minFac - 1) (by have := hp.two_le; omega)
      (by obtain ⟨i,hi⟩ := he; exact ⟨i,by omega⟩)
    have hmin : sInf {j : ℕ | Nat.totient^[j] (d.minFac - 1) = 1} ≤ j :=
      Nat.sInf_le hj
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) hl.le).trans ?_
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show 2^j ≤ d.minFac by omega))
  · simp [hd]

/-- Shapiro's divisor identity up to the odd-input correction. -/
def H1 : Prop :=
  let H := fun k : ℕ => ((sInf {j : ℕ | Nat.totient^[j] k = 1} : ℕ) : ℝ)
  let W := fun d : ℕ => if IsPrimePow d then
    (if d.minFac = 2 then (1 : ℝ) else H (d.minFac - 1)) else 0
  ∀ k : ℕ, 0 < k → |H k - ∑ d ∈ k.divisors, W d| ≤ 1

/-- The arithmetic input only samples heights at shifted primes. -/
def H2 : Prop :=
  let H := fun k : ℕ => ((sInf {j : ℕ | Nat.totient^[j] k = 1} : ℕ) : ℝ)
  let W := fun d : ℕ => if IsPrimePow d then
    (if d.minFac = 2 then (1 : ℝ) else H (d.minFac - 1)) else 0
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧ Tendsto (fun n : ℕ =>
    (∑ d ∈ Ioc 0 n, W d / d) * ((Nat.primeCounting n : ℝ) / n)) atTop (𝓝 (1 + b))

theorem main : H1 → H2 → OMA.R_arxiv_1903_09619_R1.H2 := by
  intro hid ha
  have hc : 0 ≤ (Real.log 2)⁻¹ := by positivity
  obtain ⟨b,hb,hb',hlim⟩ := ha
  exact ⟨b,hb,hb',transfer _ _ hc hid weight hb hb' hlim⟩

end OMA.R_arxiv_1903_09619_R1_H2_R1
