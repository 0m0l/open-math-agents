import OMAStatements.S_oeis_a285901
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

-- Problem: A285901: Total number of partitions of all positive integers <= n into an odd number of consecutive parts.
-- Upstream: statements/oeis-a285901.lean (declaration OMA.S_oeis_a285901.main)
-- Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.
-- A shorter proof: a rewrite of the author's own earlier proof, not derived from the file it replaces.
-- Earlier work: H. F. W. Hoft's comment of 16 Dec 2016 on OEIS A279387 treats the number of subparts of
-- the whole representation by the same observation (a subpart begins at an odd index carrying a 1 in
-- A237048). What is added is the argument for the octant count as formalized in the statement file.
--
-- Outline. Fix k >= 1, put r = rowLen k and w j = srsWidth k j, and call p in 1..r an up-step
-- when p is odd and p divides k - p(p-1)/2.
--   1. le_rowLen_iff: j <= r exactly when j(j+1) <= 2k.
--   2. dyckStaircase_eq: the staircase height is (k - j(j-1)/2) / j for every k and j, so by
--      Nat.succ_div (dyckDelta_eq) the increment at a leg p <= r is 1 if p divides k - p(p-1)/2, else 0.
--      Hence (term_eq, width_step) w rises by exactly 1 at an up-step and does not rise elsewhere.
--   3. srsWidth_nonneg: w j >= 0 for j <= r. The legs at which w falls are the even i dividing
--      k - i(i-1)/2; for such i there is an odd q with i * q = 2k (even_leg), so all of them have the
--      2-adic valuation of 2k, and sending i to its odd part is an injection into the up-steps <= j.
--   4. layer_count: for h >= 1 the maximal runs of legs with w >= h correspond to their left ends,
--      the p with w (p-1) < h <= w p.
--   5. octant_eq: summing over h, each up-step p is counted once, at h = w p.
--   6. oddConsec_eq: a partition of k into an odd number l of consecutive positive parts exists
--      (and is then unique) exactly when l is an up-step.

namespace OMAProofA285901

open Finset OMA.S_oeis_a285901

theorem le_rowLen_iff (k j : ℕ) : j ≤ rowLen k ↔ j * (j + 1) ≤ 2 * k := by
  have e : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  have s := @Nat.le_sqrt (2 * j + 1) (8 * k + 1)
  have := Nat.sqrt_pos.2 (show 0 < 8 * k + 1 by omega)
  unfold rowLen
  omega

theorem tri_succ (j : ℕ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  have := Nat.triangle_succ j
  rwa [Nat.add_sub_cancel, Nat.mul_comm] at this

theorem dyckStaircase_eq (k j : ℕ) : dyckStaircase k j = (k - j * (j - 1) / 2) / j := by
  unfold dyckStaircase
  have := tri_succ j
  rcases j with _ | j
  · simp
  · by_cases h : k < (j + 1) * (j + 1 + 1) / 2
    · rw [if_pos (.inr h)]
      exact (Nat.div_eq_of_lt (by omega)).symm
    · rw [if_neg (by omega)]

theorem dyckDelta_eq (k p : ℕ) (hp : 1 ≤ p) (h : p * (p + 1) ≤ 2 * k) :
    dyckDelta k p = if p ∣ k - p * (p - 1) / 2 then 1 else 0 := by
  have := tri_succ p
  obtain ⟨c, hc⟩ : ∃ c, k - p * (p - 1) / 2 = c + 1 := ⟨k - p * (p - 1) / 2 - 1, by omega⟩
  rw [dyckDelta, dyckStaircase_eq, dyckStaircase_eq,
    show k - 1 - p * (p - 1) / 2 = c by omega, hc, Nat.succ_div]
  split_ifs <;> simp

theorem srsWidth_zero (k : ℕ) : srsWidth k 0 = 0 := by simp [srsWidth]

theorem term_eq (k i : ℕ) (hi : 1 ≤ i) (h : i * (i + 1) ≤ 2 * k) :
    (-1 : ℤ) ^ (i - 1) * dyckDelta k i =
      (if Odd i ∧ i ∣ k - i * (i - 1) / 2 then 1 else 0) -
      (if Even i ∧ i ∣ k - i * (i - 1) / 2 then 1 else 0) := by
  rw [dyckDelta_eq k i hi h]
  rcases i.even_or_odd with e | o
  · rw [(Nat.Even.sub_odd hi e odd_one).neg_one_pow]
    have : ¬ Odd i := Nat.not_odd_iff_even.2 e
    split_ifs <;> simp_all
  · rw [(Nat.Odd.sub_odd o odd_one).neg_one_pow]
    have : ¬ Even i := Nat.not_even_iff_odd.2 o
    split_ifs <;> simp_all

theorem srsWidth_succ (k p : ℕ) (hp : 1 ≤ p) :
    srsWidth k p = srsWidth k (p - 1) + (-1) ^ (p - 1) * dyckDelta k p := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
  exact sum_Icc_succ_top (by omega) _

theorem tri_mono {i j k : ℕ} (h : i ≤ j) (hj : j * (j + 1) ≤ 2 * k) : i * (i + 1) ≤ 2 * k :=
  (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans hj

theorem even_leg (k i : ℕ) (e : Even i) (h1 : 1 ≤ i) (hk : i * (i + 1) ≤ 2 * k)
    (d : i ∣ k - i * (i - 1) / 2) : ∃ q, ¬ 2 ∣ q ∧ i * q = 2 * k := by
  obtain ⟨m, rfl⟩ := e
  obtain ⟨t, ht⟩ := d
  have := tri_succ (m + m)
  have := (Nat.even_mul_pred_self (m + m)).two_dvd
  refine ⟨2 * t + (m + m - 1), by omega, ?_⟩
  rw [mul_add, Nat.mul_left_comm]
  omega

theorem srsWidth_nonneg (k j : ℕ) (hj : j * (j + 1) ≤ 2 * k) : 0 ≤ srsWidth k j := by
  have e : srsWidth k j =
      (((Icc 1 j).filter fun i => Odd i ∧ i ∣ k - i * (i - 1) / 2).card : ℤ) -
      ((Icc 1 j).filter fun i => Even i ∧ i ∣ k - i * (i - 1) / 2).card := by
    rw [card_filter, card_filter]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => term_eq k i (mem_Icc.1 hi).1 (tri_mono (mem_Icc.1 hi).2 hj)
  have key : ∀ i ∈ (Icc 1 j).filter fun i => Even i ∧ i ∣ k - i * (i - 1) / 2,
      1 ≤ i ∧ i ≤ j ∧ ∃ q, ¬ 2 ∣ q ∧ i * q = 2 * k ∧ i.factorization 2 = (2 * k).factorization 2 := by
    intro i hi
    simp only [mem_filter, mem_Icc] at hi
    obtain ⟨q, hq, e⟩ := even_leg k i hi.2.1 hi.1.1 (tri_mono hi.1.2 hj) hi.2.2
    refine ⟨hi.1.1, hi.1.2, q, hq, e, ?_⟩
    rw [← e, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq, add_zero]
  have := card_le_card_of_injOn (fun i => i / 2 ^ i.factorization 2)
    (s := (Icc 1 j).filter fun i => Even i ∧ i ∣ k - i * (i - 1) / 2)
    (t := (Icc 1 j).filter fun i => Odd i ∧ i ∣ k - i * (i - 1) / 2) ?_ ?_
  · omega
  · intro i hi
    obtain ⟨h1, h2, q, hq, e, -⟩ := key i hi
    have h0 : i ≠ 0 := by omega
    have ho := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hl := Nat.ordCompl_le i 2
    have hp := Nat.ordCompl_pos 2 h0
    have hk : i / 2 ^ i.factorization 2 ∣ k :=
      (Nat.Coprime.dvd_of_dvd_mul_left (Nat.prime_two.coprime_iff_not_dvd.2 ho).symm
        (e ▸ Dvd.dvd.mul_right (Nat.ordCompl_dvd i 2) q))
    show i / 2 ^ i.factorization 2 ∈ _
    rw [mem_coe, mem_filter, mem_Icc]
    refine ⟨⟨hp, by omega⟩, Nat.odd_iff.2 (by omega), Nat.dvd_sub hk ?_⟩
    rw [Nat.mul_div_assoc _ (by omega)]
    exact Nat.dvd_mul_right ..
  · rintro a ha b hb (hab : a / _ = b / _)
    obtain ⟨-, -, -, -, -, va⟩ := key a ha
    obtain ⟨-, -, -, -, -, vb⟩ := key b hb
    rw [← Nat.ordProj_mul_ordCompl_eq_self a 2, hab, va, ← vb]
    exact Nat.ordProj_mul_ordCompl_eq_self b 2

theorem width_step (k p : ℕ) (hp : 1 ≤ p) (h : p * (p + 1) ≤ 2 * k) :
    (Odd p ∧ p ∣ k - p * (p - 1) / 2 → srsWidth k p = srsWidth k (p - 1) + 1) ∧
    (¬ (Odd p ∧ p ∣ k - p * (p - 1) / 2) → srsWidth k p ≤ srsWidth k (p - 1)) := by
  rw [srsWidth_succ k p hp, term_eq k p hp h]
  constructor <;> intro u
  · rw [if_pos u, if_neg fun v => Nat.not_even_iff_odd.2 u.1 v.1]
    simp
  · rw [if_neg u]
    split_ifs <;> simp

theorem layer_count (k h : ℕ) (hh : 1 ≤ h) : layerSubparts k h =
    ((Icc 1 (rowLen k)).filter fun p => srsWidth k (p - 1) < h ∧ (h : ℤ) ≤ srsWidth k p).card := by
  classical
  unfold layerSubparts
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨h1, -⟩, hl, ha, hb, -⟩ := hp
    refine ⟨h1, hb.elim (fun e => ?_) id, ha _ ⟨le_rfl, hl⟩⟩
    simp [e, srsWidth_zero]
    omega
  · intro p hp q hq (e : p.1 = q.1)
    simp only [mem_filter, mem_product, mem_Icc] at hp hq
    wlog hl : p.2 ≤ q.2 generalizing p q
    · exact (this q p e.symm hq hp (by omega)).symm
    obtain ⟨⟨-, -, hp2⟩, hp1, -, -, hr⟩ := hp
    obtain ⟨⟨-, -, hq2⟩, -, ha, -, -⟩ := hq
    refine Prod.ext e (le_antisymm hl ?_)
    by_contra c
    rcases hr with r | r
    · omega
    · have := ha (p.2 + 1) ⟨by omega, by omega⟩
      omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb
    obtain ⟨⟨h1, h2⟩, hlt, hge⟩ := hb
    let P := fun q => ∀ j, b ≤ j → j ≤ q → (h : ℤ) ≤ srsWidth k j
    have hP : P b := fun j h1 h2 => le_antisymm h2 h1 ▸ hge
    obtain ⟨e, e1, e2, e3, e4⟩ : ∃ e, b ≤ e ∧ P e ∧ e ≤ rowLen k ∧
        ∀ q, e < q → q ≤ rowLen k → ¬ P q :=
      ⟨_, Nat.le_findGreatest h2 hP, Nat.findGreatest_spec h2 hP, Nat.findGreatest_le _,
        fun q a b => Nat.findGreatest_is_greatest a b⟩
    refine ⟨(b, e), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨h1, h2⟩, by omega, e3⟩, e1, fun j hj => e2 j hj.1 hj.2, .inr hlt, ?_⟩
    by_contra c
    obtain ⟨c1, c2⟩ := not_or.1 c
    exact e4 (e + 1) (lt_add_one _) (by omega) fun j h1 h2 =>
      if h : j ≤ e then e2 j h1 h else (show e + 1 = j by omega) ▸ not_lt.1 c2

theorem octant_eq (k : ℕ) : octantSubparts k =
    ((Icc 1 (rowLen k)).filter fun p => Odd p ∧ p ∣ k - p * (p - 1) / 2).card := by
  unfold octantSubparts
  rw [sum_congr rfl fun h hh => layer_count k h (mem_Icc.1 hh).1]
  have key : ∀ p ∈ Icc 1 (rowLen k), 0 ≤ srsWidth k (p - 1) ∧
      (srsWidth k p).toNat ≤ maxWidth k ∧
      (Odd p ∧ p ∣ k - p * (p - 1) / 2 → srsWidth k p = srsWidth k (p - 1) + 1) ∧
      (¬ (Odd p ∧ p ∣ k - p * (p - 1) / 2) → srsWidth k p ≤ srsWidth k (p - 1)) := by
    intro p hp
    have h := (le_rowLen_iff k p).1 (mem_Icc.1 hp).2
    exact ⟨srsWidth_nonneg k _ (tri_mono (Nat.sub_le p 1) h), le_sup (f := fun j => (srsWidth k j).toNat) hp,
      width_step k p (mem_Icc.1 hp).1 h⟩
  rw [card_eq_sum_card_fiberwise (f := fun p => (srsWidth k p).toNat) (t := Icc 1 (maxWidth k))
    fun p hp => by
      have hp := mem_filter.1 hp
      obtain ⟨h0, hM, hu, -⟩ := key p hp.1
      have := hu hp.2
      show (srsWidth k p).toNat ∈ _
      rw [mem_coe, mem_Icc]
      omega]
  refine sum_congr rfl fun h hh => congrArg card ?_
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, hl, hg⟩
    obtain ⟨h0, -, hu, hd⟩ := key p hp
    have u : Odd p ∧ p ∣ k - p * (p - 1) / 2 := by
      by_contra c
      have := hd c
      omega
    have := hu u
    exact ⟨⟨hp, u⟩, by omega⟩
  · rintro ⟨⟨hp, u⟩, e⟩
    obtain ⟨h0, -, hu, -⟩ := key p hp
    have := hu u
    exact ⟨hp, by omega, by omega⟩

theorem sum_consec (s l : ℕ) : ∑ i ∈ range l, (s + i) = l * s + l * (l - 1) / 2 := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id]

theorem oddConsec_eq (k : ℕ) : oddConsecPartitions k =
    ((Icc 1 (rowLen k)).filter fun p => Odd p ∧ p ∣ k - p * (p - 1) / 2).card := by
  unfold oddConsecPartitions
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc, sum_consec] at hp ⊢
    obtain ⟨⟨⟨hs, -⟩, hl, -⟩, ho, e⟩ := hp
    have := tri_succ p.2
    have := (Nat.even_mul_succ_self p.2).two_dvd
    have := Nat.le_mul_of_pos_right p.2 hs
    exact ⟨⟨hl, (le_rowLen_iff k p.2).2 (by omega)⟩, ho, p.1, by omega⟩
  · intro p hp q hq (e : p.2 = q.2)
    simp only [mem_filter, mem_product, mem_Icc, sum_consec] at hp hq
    rw [e] at hp
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq.1.2.1 (by omega)) e
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb
    obtain ⟨⟨h1, h2⟩, ho, s, hs⟩ := hb
    have := tri_succ b
    have := (le_rowLen_iff k b).1 h2
    have s1 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := Nat.le_mul_of_pos_left s h1
    have := Nat.le_mul_of_pos_right b s1
    refine ⟨(s, b), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc, sum_consec]
    exact ⟨⟨⟨s1, by omega⟩, h1, by omega⟩, ho, by omega⟩

end OMAProofA285901

theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  exact Finset.sum_congr rfl fun k _ =>
    (OMAProofA285901.oddConsec_eq k).trans (OMAProofA285901.octant_eq k).symm
