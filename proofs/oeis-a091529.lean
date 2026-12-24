import OMAStatements.S_oeis_a091529
import Mathlib

namespace OMA.P_oeis_a091529

open Finset Filter
open scoped Topology

private theorem pair_dvd_factorial_div {a b k j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hak : a ≤ k) (hbk : b ≤ k)
    (hj : 0 < j) (hjk : j ≤ k) (hab : a ≠ b) (haj : a ≠ j) (hbj : b ≠ j) :
    a * b ∣ k.factorial / j := by
  have hmem : j - 1 ∈ range k := mem_range.mpr (by omega)
  have heq : k.factorial / j = ∏ i ∈ (range k).erase (j - 1), (i + 1) := by
    rw [Nat.factorial_eq_prod_range_add_one, ← prod_erase_mul _ _ hmem,
      show j - 1 + 1 = j by omega, Nat.mul_div_cancel _ hj]
  rw [heq]
  have hsub : ({a - 1, b - 1} : Finset ℕ) ⊆ (range k).erase (j - 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [mem_erase, mem_range] <;> omega
  simpa [prod_insert, show a - 1 ≠ b - 1 by omega,
    show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] using
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i + 1) hsub

private theorem residue_eq_zero {n p B : ℕ} (hp : 5 ≤ p) (hpB : p ≤ B)
    (hn : 2 * B ^ 2 < n) (hpdiv : p ∣ n + 1) :
    OMA.S_oeis_a091529.residue n = 0 := by
  obtain ⟨r, hr⟩ := hpdiv
  have hpr : 2 * p < r := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    have hsquare := Nat.mul_le_mul hpB hpB
    nlinarith
  have hfour : 4 * r ≤ n := by
    have hmul := Nat.mul_le_mul_right r hp
    omega
  -- The larger factorial contains two disjoint pairs of factors giving multiples of n + 1.
  unfold OMA.S_oeis_a091529.residue
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hjm
  have hj := mem_Icc.mp hjm
  by_cases hkbig : 2 * r ≤ k
  · apply dvd_mul_of_dvd_left
    by_cases hjpair : j = p ∨ j = r
    · have hpair : (2 * p) * (2 * r) ∣ k.factorial / j :=
        pair_dvd_factorial_div (by omega) (by omega) (by omega) hkbig
          (by omega) hj.2 (by omega) (by omega) (by omega)
      refine dvd_trans ?_ hpair
      exact ⟨4, by rw [hr]; ring⟩
    · rw [hr]
      exact pair_dvd_factorial_div (by omega) (by omega) (by omega) (by omega)
        (by omega) hj.2 (by omega) (by omega) (by omega)
  · apply dvd_mul_of_dvd_right
    rw [hr]
    simpa using (pair_dvd_factorial_div (a := p) (b := r) (k := n - k) (j := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))

private def smallPrimes (B : ℕ) : Finset ℕ :=
  (range B).filter (fun p => p.Prime ∧ 5 ≤ p)

private theorem smallPrimes_mem {B p : ℕ} (hp : p ∈ smallPrimes B) :
    p < B ∧ p.Prime ∧ 5 ≤ p := by
  simpa [smallPrimes] using hp

private theorem small_totient_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, (let M := ∏ p ∈ smallPrimes B, p; (M.totient : ℝ) / M < ε) := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 5 ≤ p then 1 / (p : ℝ) else 0
  have hf0 : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split <;> positivity
  have hf : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    rw [← summable_nat_add_iff 5] at hs ⊢
    convert hs using 1
    ext p
    simp [f, Set.indicator_apply]
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp hf
  have he : Tendsto (fun B : ℕ => Real.exp (-∑ p ∈ range B, f p)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_order.mp he).2 ε hε)
  refine ⟨B, ?_⟩
  dsimp only
  let S := smallPrimes B
  let M := ∏ p ∈ S, p
  have hpos : 0 < M := prod_pos fun p hp => (smallPrimes_mem hp).2.1.pos
  have hfac : M.primeFactors = S := Nat.primeFactors_prod fun p hp => (smallPrimes_mem hp).2.1
  have htot : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors M)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using hq
  change (M.totient : ℝ) / M < ε
  rw [htot, hfac, mul_comm, mul_div_cancel_right₀ _ (by positivity : (M : ℝ) ≠ 0)]
  calc
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ S, Real.exp (-(f p)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have h : (1 : ℝ) ≤ p := by exact_mod_cast (smallPrimes_mem hp).2.1.one_lt.le
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
      · intro p hp
        have hp' := (smallPrimes_mem hp).2
        simpa [f, hp', one_div] using Real.one_sub_le_exp_neg ((p : ℝ)⁻¹)
    _ = Real.exp (-∑ p ∈ range B, f p) := by
      have hsums : ∑ p ∈ S, f p = ∑ p ∈ range B, f p := by
        change (∑ p ∈ (range B).filter (fun p => p.Prime ∧ 5 ≤ p), f p) = _
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hp : p.Prime ∧ 5 ≤ p <;> simp [f, hp]
      rw [← Real.exp_sum, sum_neg_distrib, hsums]
    _ < ε := hB B le_rfl

private theorem count_bound (B N : ℕ) :
    let M := ∏ p ∈ smallPrimes B, p
    ((Icc 1 N).filter (fun n => OMA.S_oeis_a091529.residue n ≠ 0)).card ≤
      (2 * B ^ 2 + 2) + M.totient * (N / M + 1) := by
  dsimp only
  let S := smallPrimes B
  let M := ∏ p ∈ S, p
  let bad := (Icc 1 N).filter (fun n => OMA.S_oeis_a091529.residue n ≠ 0)
  let cop := (Ico 2 (2 + N)).filter (fun x => M.Coprime x)
  let succ : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hpos : 0 < M := prod_pos fun p hp => (smallPrimes_mem hp).2.1.pos
  have hfac : M.primeFactors = S := Nat.primeFactors_prod fun p hp => (smallPrimes_mem hp).2.1
  have hsub : bad.map succ ⊆ range (2 * B ^ 2 + 2) ∪ cop := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_map.mp hx
    have h := mem_filter.mp hn
    have hn' := mem_Icc.mp h.1
    by_cases hnlarge : 2 * B ^ 2 < n
    · apply mem_union.mpr
      right
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by change 2 ≤ n + 1; omega, by change n + 1 < 2 + N; omega⟩, ?_⟩
      by_contra hnc
      obtain ⟨p, hprime, hdM, hdn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hp : p ∈ S := hfac ▸ Nat.mem_primeFactors.mpr ⟨hprime, hdM, hpos.ne'⟩
      exact h.2 (residue_eq_zero (smallPrimes_mem hp).2.2 (smallPrimes_mem hp).1.le hnlarge hdn)
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by change n + 1 < _; omega)))
  calc
    bad.card = (bad.map succ).card := (card_map _).symm
    _ ≤ (range (2 * B ^ 2 + 2) ∪ cop).card := card_le_card hsub
    _ ≤ (2 * B ^ 2 + 2) + cop.card := by
      simpa using card_union_le (range (2 * B ^ 2 + 2)) cop
    _ ≤ (2 * B ^ 2 + 2) + M.totient * (N / M + 1) :=
      Nat.add_le_add_left (Nat.Ico_filter_coprime_le 2 N hpos.ne') _

end OMA.P_oeis_a091529

open OMA.P_oeis_a091529 Finset Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity)
  · intro ε hε
    obtain ⟨B, hB⟩ := small_totient_ratio ε hε
    dsimp only at hB
    let M := ∏ p ∈ smallPrimes B, p
    let C := 2 * B ^ 2 + 2
    have hM : 0 < M := prod_pos fun p hp => (smallPrimes_mem hp).2.1.pos
    have hu : Tendsto (fun N : ℕ => (M.totient : ℝ) / M + (C + M.totient : ℝ) / N)
        atTop (𝓝 ((M.totient : ℝ) / M)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (C + M.totient : ℝ))
    filter_upwards [(tendsto_order.mp hu).2 ε hB, eventually_ge_atTop (1 : ℕ)] with N hN hpos
    apply lt_of_le_of_lt _ hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    have hc := count_bound B N
    change _ ≤ C + M.totient * (N / M + 1) at hc
    let q := ((Icc 1 N).filter fun n => OMA.S_oeis_a091529.residue n ≠ 0).card
    change (q : ℝ) / N ≤ _
    have hc' : (q : ℝ) ≤ C + (M.totient : ℝ) * ((N / M : ℕ) + 1) := by
      exact_mod_cast hc
    calc
      (q : ℝ) / N ≤ (C + (M.totient : ℝ) * ((N / M : ℕ) + 1)) / N :=
        div_le_div_of_nonneg_right hc' hNr.le
      _ ≤ (C + (M.totient : ℝ) * ((N : ℝ) / M + 1)) / N := by
        gcongr
        exact Nat.cast_div_le
      _ = (M.totient : ℝ) / M + (C + M.totient : ℝ) / N := by
        field_simp
        ring
