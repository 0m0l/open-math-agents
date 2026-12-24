import OMAStatements.S_mo_339037

-- Reduction mo-339037.R1 of Average of the Mobius function over the values p - 1
-- Credit: @malexbrunken
--
-- We unconditionally prove that:
--   1. The continuous limit (log x / x) * moebiusShiftedSum x -> 0 reduces to the
--      discrete natural-number limit via the bound log x / x <= 2 * log(floor x) / floor x
--      for x >= 3.
--   2. For every N >= 3, the primes p = 2 (mu(1) = 1) and p = 3 (mu(2) = -1) cancel exactly,
--      all primes p = 1 (mod 4) and p = 19 (mod 36) vanish (4 | p-1 or 9 | p-1), and
--      multiplicativity of mu splits the remaining sum cleanly into:
--        H1: primes p = 7 or 31 (mod 36), weighted by +mu((p - 1) / 6), and
--        H2: primes p = 11 (mod 12), weighted by -mu((p - 1) / 2).

namespace OMA.R_mo_339037_R1

open Filter Topology
open OMA.S_mo_339037 (moebiusShiftedSum)

private lemma moebius_eq_zero_of_four_dvd {n : ℕ} (h : 4 ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsf
  have h2 : 2 * 2 ∣ n := h
  have hu : IsUnit (2 : ℕ) := hsf 2 h2
  exact absurd (Nat.isUnit_iff.mp hu) (by decide)

private lemma moebius_eq_zero_of_nine_dvd {n : ℕ} (h : 9 ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsf
  have h3 : 3 * 3 ∣ n := h
  have hu : IsUnit (3 : ℕ) := hsf 3 h3
  exact absurd (Nat.isUnit_iff.mp hu) (by decide)

private lemma moebius_two : ArithmeticFunction.moebius 2 = -1 :=
  ArithmeticFunction.moebius_apply_prime Nat.prime_two

private lemma moebius_three : ArithmeticFunction.moebius 3 = -1 :=
  ArithmeticFunction.moebius_apply_prime Nat.prime_three

private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (show Nat.Coprime 2 3 by decide)
  rw [moebius_two, moebius_three] at h
  simpa using h

private lemma prime_mod36_cases {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    4 ∣ p - 1 ∨ 9 ∣ p - 1 ∨ p % 36 = 7 ∨ p % 36 = 31 ∨ p % 12 = 11 := by
  have hnot2 : ¬ 2 ∣ p := fun hd => h2 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have hnot3 : ¬ 3 ∣ p := fun hd => h3 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have hp2 : p % 2 ≠ 0 := fun h => hnot2 (Nat.dvd_of_mod_eq_zero h)
  have hp3 : p % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
  have hp3gt : 3 < p := by have := hp.two_le; omega
  by_cases h4 : p % 4 = 1
  · left; omega
  by_cases h11 : p % 12 = 11
  · right; right; right; right; exact h11
  by_cases h19 : p % 36 = 19
  · right; left; omega
  by_cases h7 : p % 36 = 7
  · right; right; left; exact h7
  · right; right; right; left
    have hr2 : (p % 36) % 2 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 36)]; exact hp2
    have hr3 : (p % 36) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 36)]; exact hp3
    have hr4 : (p % 36) % 4 ≠ 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 36)]; exact h4
    have hr12 : (p % 36) % 12 ≠ 11 := by rw [Nat.mod_mod_of_dvd p (by decide : 12 ∣ 36)]; exact h11
    have hlt : p % 36 < 36 := Nat.mod_lt p (by decide)
    generalize p % 36 = r at hr2 hr3 hr4 hr12 hlt h19 h7 ⊢
    interval_cases r <;> omega

private lemma moebius_shifted_prime_decomp {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.moebius (p - 1) : ℝ) =
      (if p = 2 then (1 : ℝ) else if p = 3 then (-1 : ℝ) else 0) +
      (if p % 36 = 7 ∨ p % 36 = 31 then (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ) else 0) -
      (if p % 12 = 11 then (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ) else 0) := by
  by_cases h2 : p = 2
  · subst h2
    simp
  by_cases h3 : p = 3
  · subst h3
    simp [moebius_two]
  rcases prime_mod36_cases hp h2 h3 with h4 | h9 | h7 | h31 | h11
  · have hm : ArithmeticFunction.moebius (p - 1) = 0 := moebius_eq_zero_of_four_dvd h4
    have hn7 : ¬ (p % 36 = 7 ∨ p % 36 = 31) := by omega
    have hn11 : p % 12 ≠ 11 := by omega
    simp [hm, h2, h3, hn7, hn11]
  · have hm : ArithmeticFunction.moebius (p - 1) = 0 := moebius_eq_zero_of_nine_dvd h9
    have hn7 : ¬ (p % 36 = 7 ∨ p % 36 = 31) := by omega
    have hn11 : p % 12 ≠ 11 := by omega
    simp [hm, h2, h3, hn7, hn11]
  · have hcop : Nat.Coprime 6 ((p - 1) / 6) := by
      have hm6 : ((p - 1) / 6) % 6 = 1 := by omega
      rw [Nat.Coprime, Nat.gcd_rec, hm6]
      decide
    have hmul : 6 * ((p - 1) / 6) = p - 1 := by omega
    have hmu : ArithmeticFunction.moebius (p - 1) = ArithmeticFunction.moebius ((p - 1) / 6) := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        moebius_six, one_mul]
    have hn11 : p % 12 ≠ 11 := by omega
    simp [hmu, h2, h3, h7, hn11]
  · have hcop : Nat.Coprime 6 ((p - 1) / 6) := by
      have hm6 : ((p - 1) / 6) % 6 = 5 := by omega
      rw [Nat.Coprime, Nat.gcd_rec, hm6]
      decide
    have hmul : 6 * ((p - 1) / 6) = p - 1 := by omega
    have hmu : ArithmeticFunction.moebius (p - 1) = ArithmeticFunction.moebius ((p - 1) / 6) := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        moebius_six, one_mul]
    have hn11 : p % 12 ≠ 11 := by omega
    simp [hmu, h2, h3, h31, hn11]
  · have hcop : Nat.Coprime 2 ((p - 1) / 2) := by
      have hm2 : ((p - 1) / 2) % 2 = 1 := by omega
      rw [Nat.Coprime, Nat.gcd_rec, hm2]
      decide
    have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hmu : ArithmeticFunction.moebius (p - 1) = -ArithmeticFunction.moebius ((p - 1) / 2) := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        moebius_two, neg_one_mul]
    have hn7 : ¬ (p % 36 = 7 ∨ p % 36 = 31) := by omega
    simp [hmu, h2, h3, hn7, h11]

private lemma shifted_sum_eq_sub {N : ℕ} (hN : 3 ≤ N) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (ArithmeticFunction.moebius (p - 1) : ℝ)) =
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ (p % 36 = 7 ∨ p % 36 = 31)),
        (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ)) -
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 12 = 11),
        (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ)) := by
  let P := (Finset.range (N + 1)).filter Nat.Prime
  have hrew : (∑ p ∈ P, (ArithmeticFunction.moebius (p - 1) : ℝ)) =
      (∑ p ∈ P, (if p = 2 then (1 : ℝ) else if p = 3 then (-1 : ℝ) else 0)) +
      (∑ p ∈ P, (if p % 36 = 7 ∨ p % 36 = 31 then (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ) else 0)) -
      (∑ p ∈ P, (if p % 12 = 11 then (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact moebius_shifted_prime_decomp (Finset.mem_filter.mp hp).2
  have h23 : (∑ p ∈ P, (if p = 2 then (1 : ℝ) else if p = 3 then (-1 : ℝ) else 0)) = 0 := by
    have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have h3mem : 3 ∈ P.erase 2 := Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩⟩
    rw [← Finset.add_sum_erase P _ h2mem, ← Finset.add_sum_erase (P.erase 2) _ h3mem]
    have hrest : ∑ x ∈ (P.erase 2).erase 3,
        (if x = 2 then (1 : ℝ) else if x = 3 then (-1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx3 : x ≠ 3 := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx2, hx3]
    simp [hrest]
  have hsum1 : (∑ p ∈ P, (if p % 36 = 7 ∨ p % 36 = 31 then (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ) else 0)) =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ (p % 36 = 7 ∨ p % 36 = 31)),
        (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hsum2 : (∑ p ∈ P, (if p % 12 = 11 then (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ) else 0)) =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 12 = 11),
        (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  change (∑ p ∈ P, (ArithmeticFunction.moebius (p - 1) : ℝ)) = _
  rw [hrew, h23, zero_add, hsum1, hsum2]

private lemma log_div_le_two_floor {x : ℝ} (hx : 3 ≤ x) :
    Real.log x / x ≤ 2 * (Real.log (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) := by
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxle2N : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have : (3 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN3
    linarith
  have hlog2le : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_le_log (by norm_num) (by have h3' : (3 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN3
                                      linarith)
  have hlogx : Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
    calc Real.log x ≤ Real.log (2 * (⌊x⌋₊ : ℝ)) := Real.log_le_log (by linarith) hxle2N
      _ = Real.log 2 + Real.log (⌊x⌋₊ : ℝ) := Real.log_mul (by norm_num) hNpos.ne'
      _ ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by linarith
  calc Real.log x / x ≤ (2 * Real.log (⌊x⌋₊ : ℝ)) / x :=
        div_le_div_of_nonneg_right hlogx (by linarith)
    _ ≤ (2 * Real.log (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) := by
        have hlogN : 0 ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
          have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
          exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
        exact div_le_div_of_nonneg_left hlogN hNpos hNle
    _ = 2 * (Real.log (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) := by ring

/-- Cancellation of mu((p - 1) / 6) over primes p = 7 or 31 (mod 36). -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ (p % 36 = 7 ∨ p % 36 = 31)),
          (ArithmeticFunction.moebius ((p - 1) / 6) : ℝ))
    atTop (𝓝 0)

/-- Cancellation of mu((p - 1) / 2) over primes p = 11 (mod 12). -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 12 = 11),
          (ArithmeticFunction.moebius ((p - 1) / 2) : ℝ))
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_339037.main := by
  intro h1 h2
  have hdisc : Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (ArithmeticFunction.moebius (p - 1) : ℝ))
      atTop (𝓝 0) := by
    have hdiff := h1.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [shifted_sum_eq_sub hN, mul_sub]
  have hcomp : Tendsto (fun x : ℝ =>
      2 * |Real.log (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) * moebiusShiftedSum x|)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        2 * |Real.log (N : ℝ) / (N : ℝ) *
          ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            (ArithmeticFunction.moebius (p - 1) : ℝ)|)
        atTop (𝓝 (2 * |(0 : ℝ)|)) :=
      (hdisc.abs).const_mul 2
    rw [abs_zero, mul_zero] at h0
    exact h0.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨(b : ℝ), fun x hx => Nat.le_floor hx⟩)
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hlogx_nn : 0 ≤ Real.log x / x :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogN_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
    exact div_nonneg (Real.log_nonneg h1) (by linarith)
  rw [abs_of_nonneg hlogx_nn, abs_of_nonneg hlogN_nn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_div_le_two_floor hx) (abs_nonneg _)

end OMA.R_mo_339037_R1
