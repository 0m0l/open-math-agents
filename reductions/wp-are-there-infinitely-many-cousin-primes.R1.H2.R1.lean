import OMAReductions.R_wp_are_there_infinitely_many_cousin_primes_R1
import Mathlib

/-!
# A divisor correlation criterion for the gap four sieve

Split the logarithmically weighted divisor sum at t on an interval of length
t^8. For each short divisor pair d,e the period de gives a complete average.
The first estimate concerns only these finite local averages. The other two
estimates control the signed mixed and long correlations from below.

The transfer from complete periods costs at most 2t^6. Proper prime powers
and any fixed initial segment together cost at most 8107t^7 once t exceeds
the segment length. Thus the estimates force a pair of primes beyond it.
-/

namespace OMA.R_wp_are_there_infinitely_many_cousin_primes_R1_H2_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A positive local average along unbounded cutoffs. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
    let a := fun d n : ℕ => if d ∣ n then (μ d : ℝ) * Real.log d else 0
    (3 : ℝ) ≤ ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
      (∑ k ∈ range (d * e), a d (6*k+1) * a e (6*k+5)) / ↑(d * e)

/-- One short divisor and one long divisor, in both orientations. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let S := fun n : ℕ => ∑ d ∈ Icc 1 t, if d ∣ n then (μ d : ℝ) * Real.log d else 0
    let L := fun n : ℕ => ∑ d ∈ n.divisors with t < d, (μ d : ℝ) * Real.log d
    (0 : ℝ) ≤ (t : ℝ)^8 + ∑ k ∈ range (t^8),
      (S (6*k+1) * L (6*k+5) + L (6*k+1) * S (6*k+5))

/-- A one-sided estimate for the two long divisor sums. -/
def H3 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let L := fun n : ℕ => ∑ d ∈ n.divisors with t < d, (μ d : ℝ) * Real.log d
    (0 : ℝ) ≤ (t : ℝ)^8 + ∑ k ∈ range (t^8), L (6*k+1) * L (6*k+5)

lemma period_error (f : ℕ → ℝ) (m X : ℕ) (hm : 0 < m)
    (hp : ∀ k, f (m + k) = f k) (A : ℝ) (hA : 0 ≤ A) (hf : ∀ k, |f k| ≤ A) :
    |(∑ k ∈ range X, f k) - X * ((∑ k ∈ range m, f k) / (m : ℝ))| ≤
      2 * m * A := by
  let u := (∑ k ∈ range m, f k) / (m : ℝ)
  have hmu : (m : ℝ) * u = ∑ k ∈ range m, f k :=
    mul_div_cancel₀ _ (by positivity)
  have bound (n : ℕ) : |∑ k ∈ range n, f k| ≤ (n : ℝ) * A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range n) (fun k _ => hf k)
  have hu : |u| ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
    rw [← abs_of_pos (show 0 < (m : ℝ) by positivity), ← abs_mul, hmu,
      abs_of_pos (show 0 < (m : ℝ) by positivity)]
    exact bound m
  change |(∑ k ∈ range X, f k) - X * u| ≤ _
  induction X using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < m
    · have hle : (n : ℝ) * A ≤ m * A :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hA
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, Nat.abs_cast]
      linarith [bound n, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
    · have recBound := ih (n-m) (by omega)
      rw [show n = m + (n-m) by omega, sum_range_add, Nat.cast_add, add_mul, hmu]
      simp only [hp, add_sub_add_left_eq_sub]
      exact recBound

lemma short_error (t : ℕ) :
    let a := fun d n : ℕ => if d ∣ n then (μ d : ℝ) * Real.log d else 0
    let S := fun n : ℕ => ∑ d ∈ Icc 1 t, a d n
    |(∑ k ∈ range (t^8), S (6*k+1) * S (6*k+5)) -
      (t : ℝ)^8 * (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
        (∑ k ∈ range (d * e), a d (6*k+1) * a e (6*k+5)) / ↑(d * e))| ≤
      2 * (t : ℝ)^6 := by
  intro a S
  let f := fun d e k : ℕ => a d (6*k+1) * a e (6*k+5)
  have ha (d : ℕ) (hd : d ∈ Icc 1 t) (n : ℕ) : |a d n| ≤ t := by
    obtain ⟨hd1, hdt⟩ := mem_Icc.mp hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    dsimp [a]
    split
    · rw [abs_mul, abs_of_nonneg (Real.log_nonneg hd')]
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (Real.log_nonneg hd') hμ).trans
        ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast hdt)))
    · simp
  have shift (d m k b : ℕ) (h : d ∣ m) : a d (6*(m+k)+b) = a d (6*k+b) := by
    rw [mul_add, add_assoc]
    simp only [a, ← Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 6)]
  have err (d : ℕ) (hd : d ∈ Icc 1 t) (e : ℕ) (he : e ∈ Icc 1 t) :
      |(∑ k ∈ range (t^8), f d e k) -
        (t : ℝ)^8 * ((∑ k ∈ range (d*e), f d e k) / ↑(d*e))| ≤ 2 * (t : ℝ)^4 := by
    have hm : 0 < d * e := Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
    have hp (k : ℕ) : f d e (d*e+k) = f d e k := by
      dsimp [f]
      rw [shift d _ _ _ (dvd_mul_right d e), shift e _ _ _ (dvd_mul_left e d)]
    have hf (k : ℕ) : |f d e k| ≤ (t : ℝ)^2 := by
      dsimp [f]
      rw [abs_mul, sq]
      exact mul_le_mul (ha d hd _) (ha e he _) (abs_nonneg _) (by positivity)
    have h := period_error _ _ (t^8) hm hp _ (by positivity) hf
    rw [Nat.cast_pow] at h
    have hde : (↑(d*e : ℕ) : ℝ) ≤ (t : ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hd).2 (mem_Icc.mp he).2
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hde (sq_nonneg (t : ℝ))])
  have expand : (∑ k ∈ range (t^8), S (6*k+1) * S (6*k+5)) =
      ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t, ∑ k ∈ range (t^8), f d e k := by
    simp only [S, sum_mul, f]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [expand]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 t, ∑ _e ∈ Icc 1 t, 2 * (t : ℝ)^4 :=
      sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (err d hd))
    _ = _ := by simp [Nat.card_Icc]; ring

lemma split_sum (t n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ Icc 1 t, if d ∣ n then (μ d : ℝ) * Real.log d else 0) +
    (∑ d ∈ n.divisors with t < d, (μ d : ℝ) * Real.log d) = -vonMangoldt n := by
  have eq : ((Icc 1 t).filter fun d => d ∣ n) = n.divisors.filter fun d => d ≤ t := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hn⟩, h.1.2⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn), h.2⟩, h.1.1⟩⟩
  rw [← sum_filter, eq, ← sum_moebius_mul_log_eq]
  simpa only [not_le, ArithmeticFunction.log_apply] using sum_filter_add_sum_filter_not n.divisors
    (fun d => d ≤ t) (fun d => (μ d : ℝ) * Real.log d)

lemma weighted_lower (h1 : H1) (h2 : H2) (h3 : H3) (B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ (t : ℝ)^8 - 2 * (t : ℝ)^6 ≤
      ∑ k ∈ range (t^8), vonMangoldt (6*k+1) * vonMangoldt (6*k+5) := by
  obtain ⟨C, hC⟩ := eventually_atTop.mp (Filter.Eventually.and h2 h3)
  obtain ⟨t, ht, h⟩ := h1 (max B C)
  obtain ⟨hB, htC⟩ := max_le_iff.mp ht
  obtain ⟨mixed, long⟩ := hC t htC
  refine ⟨t, hB, ?_⟩
  let S := fun n : ℕ => ∑ d ∈ Icc 1 t, if d ∣ n then (μ d : ℝ) * Real.log d else 0
  let L := fun n : ℕ => ∑ d ∈ n.divisors with t < d, (μ d : ℝ) * Real.log d
  have iden (k : ℕ) :
      vonMangoldt (6*k+1) * vonMangoldt (6*k+5) = S (6*k+1) * S (6*k+5) +
        (S (6*k+1) * L (6*k+5) + L (6*k+1) * S (6*k+5)) + L (6*k+1) * L (6*k+5) := by
    have hs (n : ℕ) (hn : n ≠ 0) : S n + L n = -vonMangoldt n := split_sum t n hn
    rw [← neg_mul_neg, ← hs (6*k+1) (by omega), ← hs (6*k+5) (by omega)]
    ring
  simp only [iden, sum_add_distrib]
  have ha := (abs_le.mp (short_error t)).1
  have hb := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (t : ℝ)^8 by positivity)
  dsimp only [S, L] at *
  simp only [sum_add_distrib] at mixed
  linarith only [ha, hb, mixed, long]

lemma scale_bound (t : ℕ) (ht : 1 ≤ t) : 6 * t^8 ≤ 2^(11*t) := by
  calc
    6 * t^8 ≤ 2^3 * (2^t)^8 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 8)
    _ = 2^(3+t*8) := by rw [pow_add, pow_mul]
    _ ≤ 2^(11*t) := Nat.pow_le_pow_right (by decide) (by omega)

lemma exceptional_count (t b : ℕ) (ht : 1 ≤ t) (hb : b ≤ 5) :
    ((range (t^8)).filter fun k =>
      IsPrimePow (6*k+b) ∧ ¬ (6*k+b).Prime).card ≤ 33 * t^5 := by
  let P := (Icc 1 (3*t^4) ×ˢ Icc 1 (11*t)).image (fun z : ℕ × ℕ => z.1 ^ z.2)
  have hP : P.card ≤ 33 * t^5 := by
    refine card_image_le.trans ?_
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  refine le_trans (card_le_card_of_injOn (fun k : ℕ => 6*k+b) ?_ ?_) hP
  · intro k hk
    obtain ⟨hk, hpp, hnp⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk
    obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff _).mp hpp
    have he2 : 2 ≤ e := by
      by_contra! h
      rw [show e = 1 by omega, pow_one] at heq
      exact hnp (heq ▸ hp)
    have hsize : p^e ≤ 6*t^8 := by omega
    have pe : e ≤ 11*t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le e).trans (hsize.trans (scale_bound t ht)))
    have pp : p ≤ 3*t^4 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      exact (Nat.pow_le_pow_right hp.pos he2).trans (hsize.trans (by nlinarith [Nat.zero_le (t^8)]))
    exact mem_image.mpr ⟨(p,e), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, pp⟩, mem_Icc.mpr ⟨he, pe⟩⟩, heq⟩
  · intro i _ j _ h
    dsimp at h
    omega

lemma weighted_upper (N t : ℕ) (ht : 1 ≤ t) (hN : N ≤ t)
    (h : ∀ k : ℕ, N ≤ k → (6*k+1).Prime → ¬ (6*k+5).Prime) :
    (∑ k ∈ range (t^8), vonMangoldt (6*k+1) * vonMangoldt (6*k+5)) ≤
      8107 * (t : ℝ)^7 := by
  let E := fun b : ℕ => (range (t^8)).filter fun k =>
    IsPrimePow (6*k+b) ∧ ¬ (6*k+b).Prime
  let U := range N ∪ (E 1 ∪ E 5)
  have cardU : U.card ≤ 67 * t^5 := by
    have h1 : (E 1).card ≤ 33 * t^5 := exceptional_count t 1 ht (by decide)
    have h5 : (E 5).card ≤ 33 * t^5 := exceptional_count t 5 ht (by decide)
    refine (card_union_le _ _).trans ?_
    rw [card_range]
    have hsmall : N ≤ t^5 := hN.trans (Nat.le_pow (by decide))
    have := card_union_le (E 1) (E 5)
    omega
  have sub : U ⊆ range (t^8) := by
    apply union_subset
    · exact range_mono (hN.trans (Nat.le_pow (by decide)))
    · exact union_subset (filter_subset _ _) (filter_subset _ _)
  have vanish (k : ℕ) (hk : k ∈ range (t^8)) (hu : k ∉ U) :
      vonMangoldt (6*k+1) * vonMangoldt (6*k+5) = 0 := by
    by_contra hn
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp hn
    have nk : N ≤ k := le_of_not_gt fun lt => hu (mem_union_left _ (mem_range.mpr lt))
    apply hu
    apply mem_union_right
    by_cases hp : (6*k+1).Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, vonMangoldt_ne_zero_iff.mp r, h k nk hp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, vonMangoldt_ne_zero_iff.mp l, hp⟩)
  have bound (n : ℕ) (hn : 0 < n) (hle : n ≤ 6*t^8) : vonMangoldt n ≤ 11 * (t : ℝ) := by
    refine vonMangoldt_le_log.trans ?_
    calc
      _ ≤ Real.log ((2 : ℝ)^(11*t)) := Real.log_le_log (by positivity)
        (by exact_mod_cast hle.trans (scale_bound t ht))
      _ = (11 : ℝ) * t * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  rw [← sum_subset sub vanish]
  calc
    _ ≤ ∑ _k ∈ U, (11 * (t : ℝ))^2 := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp (sub hk)
      rw [sq]
      exact mul_le_mul (bound _ (by omega) (by omega)) (bound _ (by omega) (by omega))
        vonMangoldt_nonneg (by positivity)
    _ = (U.card : ℝ) * (11 * t)^2 := by simp
    _ ≤ (67 * (t : ℝ)^5) * (11 * t)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cardU) (sq_nonneg _)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_wp_are_there_infinitely_many_cousin_primes_R1.H2 := by
  intro h1 h2 h3 N
  have pair : ∃ k : ℕ, max N 1 ≤ k ∧ (6*k+1).Prime ∧ (6*k+5).Prime := by
    by_contra! h
    obtain ⟨t, ht, low⟩ := weighted_lower h1 h2 h3 (max (max N 1) 8110)
    obtain ⟨hN, ht'⟩ := max_le_iff.mp ht
    have high := weighted_upper _ t (by omega) hN h
    have htR : (8110 : ℝ) ≤ t := by exact_mod_cast ht'
    have pos : (0 : ℝ) < t := by linarith
    have grow := mul_le_mul_of_nonneg_right htR (show (0 : ℝ) ≤ (t : ℝ)^7 by positivity)
    have grow' := mul_le_mul_of_nonneg_right htR (show (0 : ℝ) ≤ (t : ℝ)^6 by positivity)
    linarith [show (0 : ℝ) < (t : ℝ)^6 by positivity]
  obtain ⟨k, hk, hp, hr⟩ := pair
  refine ⟨k, hk, ?_⟩
  intro q hq h5 hsq
  have hsmall : q < 6*k+1 := by nlinarith
  exact ⟨fun hd => (ne_of_lt hsmall) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd),
    fun hd => (ne_of_lt (show q < 6*k+5 by omega)) ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)⟩

end OMA.R_wp_are_there_infinitely_many_cousin_primes_R1_H2_R1
