import OMAStatements.S_oeis_a006883

/-!
A006883, reduction R2. Credit: @William7743 (Codex).
Finite index sieve for the base-ten Artin density. The two inputs concern
simultaneous divisibility by a fixed set of primes and tightness of the
largest prime divisor. No limiting density of primitive roots is assumed.
See P. Moree, Artin's primitive root conjecture - a survey, arXiv:math/0412262.
-/

namespace OMA.R_oeis_a006883_R2

open Filter Finset OMA.S_oeis_a006883
open scoped Topology BigOperators

/-- Finite Kummer splitting densities. The modified index is 1 at 2 and 0
at 5 to implement the convention for terminating decimal expansions. -/
def H1 : Prop := by
  classical
  let I (p : ℕ) := if p = 2 then 1 else
    if p.Coprime 10 then (p - 1) / orderOf (10 : ZMod p) else 0
  exact ∀ S : Finset Nat.Primes, Tendsto (fun n : ℕ =>
    let P := (range (n + 1)).filter Nat.Prime
    (∑ p ∈ P, ∏ q ∈ S, if (q : ℕ) ∣ I p then (1 : ℝ) else 0) / P.card)
    atTop (𝓝 (∏ q ∈ S, 1 / ((q : ℕ) * (((q : ℕ) : ℝ) - 1))))

/-- Outside some fixed finite set of primes, the union of the remaining
divisibility events has arbitrarily small upper relative density. -/
def H2 : Prop := by
  classical
  let I (p : ℕ) := if p = 2 then 1 else
    if p.Coprime 10 then (p - 1) / orderOf (10 : ZMod p) else 0
  exact ∀ ε : ℝ, 0 < ε → ∃ B : Finset Nat.Primes, ∀ᶠ n : ℕ in atTop,
    let P := (range (n + 1)).filter Nat.Prime
    (∑ p ∈ P, if ∃ q : Nat.Primes, q ∉ B ∧ (q : ℕ) ∣ I p then (1 : ℝ) else 0) /
      P.card < ε

lemma index_one {p : ℕ} (hp : p.Prime) :
    LongPeriodPrime p ↔ (if p = 2 then 1 else
      if p.Coprime 10 then (p - 1) / orderOf (10 : ZMod p) else 0) = 1 := by
  by_cases h : p = 2
  · simp [LongPeriodPrime, Nat.prime_two, h]
  by_cases hc : p.Coprime 10
  · simp only [LongPeriodPrime, hp, true_and, h, false_or, and_iff_right hc, if_false, if_pos hc]
    have : Fact p.Prime := ⟨hp⟩
    have hn : (10 : ZMod p) ≠ 0 := by
      simpa using (show (↑(10 : ℕ) : ZMod p) ≠ 0 from
        mt (ZMod.natCast_eq_zero_iff 10 p).mp (hp.coprime_iff_not_dvd.mp hc))
    have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
    constructor
    · intro he
      rw [he, Nat.div_self (by have := hp.two_le; omega)]
    · intro he
      simpa only [he, one_mul] using Nat.div_mul_cancel hd
  · simp [LongPeriodPrime, hp, h, hc]

lemma convergence :
    Multipliable (fun q : Nat.Primes => 1 - 1 / ((q : ℕ) * (((q : ℕ) : ℝ) - 1))) := by
  have hs : Summable (fun q : Nat.Primes => 1 / ((q : ℕ) * (((q : ℕ) : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      (((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype Nat.Prime).mul_left 2)
    · intro q
      have hq : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.property.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · intro q
      have hq : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.property.two_le
      change _ ≤ 2 * (1 / (((q : ℕ) : ℝ) ^ 2))
      have h : 0 < ((q : ℕ) : ℝ) - 1 := by linarith
      have h' : 0 < ((q : ℕ) : ℝ) := by linarith
      field_simp
      nlinarith
  simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg

lemma sieve (I : ℕ → ℕ) (P : ℕ → Finset ℕ) (d : Nat.Primes → ℝ)
    (h : ∀ S : Finset Nat.Primes, Tendsto (fun n =>
      (∑ p ∈ P n, ∏ q ∈ S, if (q : ℕ) ∣ I p then (1 : ℝ) else 0) / (P n).card)
      atTop (𝓝 (∏ q ∈ S, d q))) (T : Finset Nat.Primes) :
    Tendsto (fun n => (∑ p ∈ P n, ∏ q ∈ T,
      (1 - if (q : ℕ) ∣ I p then (1 : ℝ) else 0)) / (P n).card)
      atTop (𝓝 (∏ q ∈ T, (1 - d q))) := by
  classical
  have he := tendsto_finsetSum T.powerset fun S _ => (h S).const_mul ((-1 : ℝ) ^ S.card)
  rw [prod_sub (fun _ => (1 : ℝ)) d T]
  simp only [prod_const_one, mul_one]
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [prod_sub (fun _ : Nat.Primes => (1 : ℝ)), prod_const_one, mul_one]
  rw [sum_comm (s := P n), sum_div]
  exact sum_congr rfl fun S _ => by rw [← mul_sum, mul_div_assoc]

open Classical in
lemma local_error (i : ℕ) (B T : Finset Nat.Primes) (h : B ⊆ T) :
    |(if i = 1 then (1 : ℝ) else 0) -
      ∏ q ∈ T, (1 - if (q : ℕ) ∣ i then (1 : ℝ) else 0)| ≤
      if ∃ q : Nat.Primes, q ∉ B ∧ (q : ℕ) ∣ i then (1 : ℝ) else 0 := by
  by_cases hi : i = 1
  · subst i
    rw [prod_eq_one (fun q _ => by simp [q.property.not_dvd_one])]
    simp only [if_true, sub_self, abs_zero]
    split <;> norm_num
  rw [if_neg hi]
  by_cases e : ∃ q ∈ T, (q : ℕ) ∣ i
  · obtain ⟨q, hq, hd⟩ := e
    rw [prod_eq_zero hq (by simp [hd]), sub_self, abs_zero]
    split <;> norm_num
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hi
  have hex : ∃ q : Nat.Primes, q ∉ B ∧ (q : ℕ) ∣ i :=
    ⟨⟨r, hr⟩, fun hb => e ⟨⟨r, hr⟩, h hb, hd⟩, hd⟩
  rw [if_pos hex, prod_eq_one (fun q hq => by
    rw [if_neg (fun hd => e ⟨q, hq, hd⟩), sub_zero])]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006883.main := by
  classical
  intro h1 h2
  let I (p : ℕ) := if p = 2 then 1 else
    if p.Coprime 10 then (p - 1) / orderOf (10 : ZMod p) else 0
  let P (n : ℕ) := (range (n + 1)).filter Nat.Prime
  let d (q : Nat.Primes) := 1 / ((q : ℕ) * (((q : ℕ) : ℝ) - 1))
  let A := ∏' q, (1 - d q)
  have hp : Tendsto (fun T : Finset Nat.Primes => ∏ q ∈ T, (1 - d q)) atTop (𝓝 A) :=
    convergence.hasProd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨B, hB⟩ := h2 (ε / 3) he
  obtain ⟨T, hT, ht⟩ := ((eventually_ge_atTop B).and
    (Metric.tendsto_nhds.mp hp _ he)).exists
  let F (p : ℕ) := ∏ q ∈ T, (1 - if (q : ℕ) ∣ I p then (1 : ℝ) else 0)
  let G (p : ℕ) := if ∃ q : Nat.Primes, q ∉ B ∧ (q : ℕ) ∣ I p then (1 : ℝ) else 0
  filter_upwards [hB, Metric.tendsto_nhds.mp (sieve I P d h1 T) _ he] with n hn hs
  change (∑ p ∈ P n, G p) / (P n).card < ε / 3 at hn
  let c := (∑ p ∈ P n, F p) / (P n).card
  let L := ∏ q ∈ T, (1 - d q)
  change dist c L < ε / 3 at hs
  change dist L A < ε / 3 at ht
  have repr : primeProportion n =
      (∑ p ∈ P n, if I p = 1 then (1 : ℝ) else 0) / (P n).card := by
    rw [sum_boole]
    unfold primeProportion
    have eq : (P n).filter (fun p => I p = 1) =
        (range (n + 1)).filter LongPeriodPrime := by
      ext p
      simp only [P, mem_filter]
      constructor
      · rintro ⟨⟨hm, hp⟩, hi⟩
        exact ⟨hm, (index_one hp).mpr hi⟩
      · rintro ⟨hm, hl⟩
        exact ⟨⟨hm, hl.1⟩, (index_one hl.1).mp hl⟩
    rw [eq]
  have err : dist (primeProportion n) c < ε / 3 := by
    rw [Real.dist_eq, repr]
    unfold c
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (P n).card : (0 : ℝ) ≤ _)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => local_error (I p) B T hT)
  change dist (primeProportion n) A < ε
  linarith [dist_triangle (primeProportion n) c A, dist_triangle c L A]

end OMA.R_oeis_a006883_R2
