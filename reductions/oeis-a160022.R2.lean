import OMAStatements.S_oeis_a160022

-- Reduction oeis-a160022.R2
-- Credit: @teamwong111

/-!
# A160022 via a Möbius divisor split at the fifth root of the input scale

Take prime inputs p congruent to 3 modulo 7 in [6X,7X], where X = t^10.
For F = p^4 + 706, the convolution of Möbius with log on the divisors
of F gives the von Mangoldt weight. Split it at d = t^2 = X^(1/5).

* The short sum involves divisibility tests in residue classes modulo 7d
  on prime inputs, with d at most X^(1/5). H1 asks for a positive lower
  bound on its average at all sufficiently large scales.
* H2 asks for a one-sided cancellation estimate on the remaining divisors
  along arbitrarily large scales. Prime outputs contribute zero to this
  tail because their only large divisor has complementary divisor 1.

We prove the entire correction for higher prime powers here. The congruence
forces exponent at least five and the short interval makes the prime base
injective. After multiplying the sum by log t their total weight is at most
185 t^9, smaller than any fixed positive multiple of t^10 for large t.
-/

namespace OMA.R_oeis_a160022_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Positive average contribution from the small divisors. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    c * (t : ℝ) ^ 10 ≤ Real.log t *
      ∑ p ∈ (Icc (6 * t ^ 10) (7 * t ^ 10)).filter (fun p => Nat.Prime p ∧ p % 7 = 3),
        ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => x.1 ≤ t ^ 2),
          (μ x.1 : ℝ) * Real.log x.2

/-- The large-divisor contribution has nonnegative normalized limit superior. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    -ε * (t : ℝ) ^ 10 ≤ Real.log t *
      ∑ p ∈ (Icc (6 * t ^ 10) (7 * t ^ 10)).filter (fun p => Nat.Prime p ∧ p % 7 = 3),
        ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => t ^ 2 < x.1),
          (μ x.1 : ℝ) * Real.log x.2

/-- In the chosen progression the quartic is itself 3 modulo 7.
The only possible exponents below five for a proper power are 2, 3 and 4. -/
lemma exponent_ge_five (p q k : ℕ) (hp : p % 7 = 3) (hk : 1 < k)
    (h : q ^ k = p ^ 4 + 706) : 5 ≤ k := by
  have he : (q % 7) ^ k % 7 = 3 := by
    rw [← Nat.pow_mod, h, Nat.add_mod, Nat.pow_mod, hp]
  by_contra! hsmall
  have hq := Nat.mod_lt q (by decide : 0 < 7)
  interval_cases k <;> interval_cases (q % 7) <;> norm_num at he

/-- The prime base of a proper prime power in this interval is small. -/
lemma proper_power_bound (p t : ℕ) (ht : 1 ≤ t) (hp : p % 7 = 3) (h : p ≤ 7 * t ^ 10)
    (hpp : IsPrimePow (p ^ 4 + 706)) (hn : ¬ Nat.Prime (p ^ 4 + 706)) :
    (p ^ 4 + 706).minFac ≤ 5 * t ^ 8 := by
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp hpp
  have hk' : 1 < k := by
    by_contra! hle
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at he
    exact hn (he ▸ hq)
  have h40 : 1 ≤ t ^ 40 := Nat.one_le_pow 40 t ht
  rw [← he, hq.pow_minFac hk.ne']
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    q ^ 5 ≤ q ^ k := Nat.pow_le_pow_right hq.pos (exponent_ge_five p q k hp hk' he)
    _ = p ^ 4 + 706 := he
    _ ≤ (7 * t ^ 10) ^ 4 + 706 := Nat.add_le_add_right (Nat.pow_le_pow_left h 4) _
    _ ≤ (5 * t ^ 8) ^ 5 := by
      ring_nf
      omega

/-- The interval of quartic values has endpoint ratio less than two. -/
lemma narrow_interval {p r t : ℕ} (hp : p ≤ 7 * t ^ 10) (hr : 6 * t ^ 10 ≤ r) :
    p ^ 4 + 706 < 2 * (r ^ 4 + 706) := by
  have ha := Nat.pow_le_pow_left hp 4
  have hb := Nat.pow_le_pow_left hr 4
  ring_nf at ha hb
  omega

/-- Two distinct powers of a common base at least two differ by at least a factor two. -/
lemma power_gap {a i j : ℕ} (ha : 2 ≤ a) (h : i < j) : 2 * a ^ i ≤ a ^ j := by
  calc
    2 * a ^ i ≤ a * a ^ i := Nat.mul_le_mul_right _ ha
    _ = a ^ (i + 1) := by rw [pow_succ, mul_comm]
    _ ≤ a ^ j := Nat.pow_le_pow_right (by omega) h

lemma base_injective {p r t : ℕ}
    (hp : p ∈ Icc (6 * t ^ 10) (7 * t ^ 10)) (hr : r ∈ Icc (6 * t ^ 10) (7 * t ^ 10))
    (hp' : IsPrimePow (p ^ 4 + 706)) (hr' : IsPrimePow (r ^ 4 + 706))
    (he : (p ^ 4 + 706).minFac = (r ^ 4 + 706).minFac) : p = r := by
  obtain ⟨i, _, _, hi⟩ := (isPrimePow_nat_iff_bounded_log_minFac _).mp hp'
  obtain ⟨j, _, _, hj⟩ := (isPrimePow_nat_iff_bounded_log_minFac _).mp hr'
  rw [he] at hi
  have ha := (Nat.minFac_prime (show r ^ 4 + 706 ≠ 1 by omega)).two_le
  rcases lt_trichotomy i j with hij | hij | hij
  · have h := narrow_interval (mem_Icc.mp hr).2 (mem_Icc.mp hp).1
    rw [hj, hi] at h
    exact False.elim ((power_gap ha hij).not_gt h)
  · rw [hij, ← hj] at hi
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) (Nat.add_right_cancel hi)
  · have h := narrow_interval (mem_Icc.mp hp).2 (mem_Icc.mp hr).1
    rw [hj, hi] at h
    exact False.elim ((power_gap ha hij).not_gt h)


/-- An explicit bound for the number of composite prime powers at the selected inputs. -/
lemma count_powers {t : ℕ} (ht : 1 ≤ t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p ∈ Icc (6 * t ^ 10) (7 * t ^ 10) ∧ p % 7 = 3 ∧
      IsPrimePow (p ^ 4 + 706) ∧ ¬ Nat.Prime (p ^ 4 + 706)) :
    P.card ≤ 5 * t ^ 8 := by
  have hcard : P.card ≤ (Icc 1 (5 * t ^ 8)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p ^ 4 + 706).minFac)
    · intro p hp
      obtain ⟨ha, hb, hc, hd⟩ := hP p hp
      exact mem_Icc.mpr ⟨Nat.minFac_pos _, proper_power_bound p t ht hb (mem_Icc.mp ha).2 hc hd⟩
    · intro p hp r hr he
      exact base_injective (hP p hp).1 (hP r hr).1 (hP p hp).2.2.1 (hP r hr).2.2.1 he
  simpa using hcard

lemma log_weight {t q : ℝ} (ht : 1 ≤ t) (hq : 0 < q) (h : q ≤ 5 * t ^ 8) :
    Real.log t * Real.log q ≤ 37 * t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_nonneg ht
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
  rw [Real.log_sqrt ht0.le] at hs
  have hs' : Real.log t ^ 2 ≤ 4 * t := by
    have he : Real.log t ≤ 2 * Real.sqrt t := by linarith
    nlinarith [Real.sq_sqrt ht0.le, mul_self_le_mul_self hl he]
  have hb := Real.log_le_log hq h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hb
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  have hu : Real.log q ≤ 5 + 8 * Real.log t := by norm_num at hb; linarith
  nlinarith [mul_le_mul_of_nonneg_left hu hl, Real.log_le_sub_one_of_pos ht0]

/-- With no prime output the normalized sum is at most 185/t. -/
lemma mass_bound {t : ℕ} (ht : 1 ≤ t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p ∈ Icc (6 * t ^ 10) (7 * t ^ 10) ∧ p % 7 = 3 ∧
      ¬ Nat.Prime (p ^ 4 + 706)) :
    Real.log t * (∑ p ∈ P, vonMangoldt (p ^ 4 + 706)) ≤ 185 * (t : ℝ) ^ 9 := by
  let T := P.filter fun p => IsPrimePow (p ^ 4 + 706)
  have hT : ∀ p ∈ T, p ∈ Icc (6 * t ^ 10) (7 * t ^ 10) ∧ p % 7 = 3 ∧
      IsPrimePow (p ^ 4 + 706) ∧ ¬ Nat.Prime (p ^ 4 + 706) := by
    intro p hp
    obtain ⟨ha, hb⟩ := mem_filter.mp hp
    obtain ⟨hc, hd, he⟩ := hP p ha
    exact ⟨hc, hd, hb, he⟩
  have hcard : (T.card : ℝ) ≤ 5 * (t : ℝ) ^ 8 := by exact_mod_cast count_powers ht T hT
  have heq : (∑ p ∈ T, vonMangoldt (p ^ 4 + 706)) = ∑ p ∈ P, vonMangoldt (p ^ 4 + 706) := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    exact vonMangoldt_eq_zero_iff.mpr fun h => hn (mem_filter.mpr ⟨hp, h⟩)
  rw [← heq, mul_sum]
  calc
    _ ≤ ∑ _p ∈ T, 37 * (t : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha, hb, hc, hd⟩ := hT p hp
      rw [vonMangoldt_apply, if_pos hc]
      apply log_weight (by exact_mod_cast ht) (by exact_mod_cast Nat.minFac_pos _)
      exact_mod_cast proper_power_bound p t ht hb (mem_Icc.mp ha).2 hc hd
    _ = (T.card : ℝ) * (37 * t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (5 * (t : ℝ) ^ 8) * (37 * t) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 185 * (t : ℝ) ^ 9 := by ring

lemma split_sum (P : Finset ℕ) (D : ℕ) :
    (∑ p ∈ P, ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => x.1 ≤ D),
      (μ x.1 : ℝ) * Real.log x.2) +
    (∑ p ∈ P, ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => D < x.1),
      (μ x.1 : ℝ) * Real.log x.2) =
    ∑ p ∈ P, vonMangoldt (p ^ 4 + 706) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [← Nat.not_le, sum_filter_add_sum_filter_not, ← moebius_mul_log_eq_vonMangoldt,
    ArithmeticFunction.mul_apply, intCoe_apply, log_apply]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160022.main := by
  intro h1 h2
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨c, hc, N, hs⟩ := h1
  obtain ⟨M, hM⟩ := exists_nat_gt (370 / c)
  obtain ⟨t, ht, hl⟩ := h2 (c / 2) (by positivity) (N + M + B + 1)
  have ht1 : 1 ≤ t := by omega
  have htR : 370 / c < (t : ℝ) := hM.trans_le (by exact_mod_cast (show M ≤ t by omega))
  have hlarge : 370 < (t : ℝ) * c := (div_lt_iff₀ hc).mp htR
  let P := (Icc (6 * t ^ 10) (7 * t ^ 10)).filter (fun p => Nat.Prime p ∧ p % 7 = 3)
  have hP : ∀ p ∈ P, p ∈ Icc (6 * t ^ 10) (7 * t ^ 10) ∧ p % 7 = 3 ∧
      ¬ Nat.Prime (p ^ 4 + 706) := by
    intro p hp
    obtain ⟨ha, hb, hd⟩ := mem_filter.mp hp
    refine ⟨ha, hd, fun he => ?_⟩
    have hm : p ∈ OMA.S_oeis_a160022.S := by
      refine ⟨hb, ?_⟩
      rwa [show p ^ 4 + 5 ^ 4 + 3 ^ 4 = p ^ 4 + 706 by ring]
    have hup : p ≤ B := hB hm
    have hlo := (mem_Icc.mp ha).1
    have := Nat.le_self_pow (by decide : (10 : ℕ) ≠ 0) t
    omega
  have hh := add_le_add (hs t (by omega)) hl
  rw [← mul_add, split_sum] at hh
  have hu := hh.trans (mass_bound ht1 P hP)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  linarith only [hu, mul_lt_mul_of_pos_right hlarge (pow_pos htpos 9)]

end OMA.R_oeis_a160022_R2
