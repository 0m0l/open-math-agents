import OMAStatements.S_oeis_a285655
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

open Filter Topology

namespace OMA.OeisA285655

open OMA.S_oeis_a285655 (IsA285655)

/-- The positive integers below the given endpoint with too few prime factors. -/
def badThrough (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => m.primeFactors.card < 6

private def goodThrough (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => 6 ≤ m.primeFactors.card

private lemma positive (a : ℕ → ℕ) (ha : IsA285655 a) (k : ℕ) (hk : 1 ≤ k) :
    0 < a k := by
  rcases eq_or_lt_of_le hk with (rfl | h)
  · rw [ha.1]
    decide
  · exact (ha.2 k (by omega)).1.1

private lemma earlier_ne (a : ℕ → ℕ) (ha : IsA285655 a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j :=
  (ha.2 j (by omega)).1.2.1 i hi hij

private lemma positive_inj (a : ℕ → ℕ) (ha : IsA285655 a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with (hij | rfl | hji)
  · exact (earlier_ne a ha hi hij h).elim
  · rfl
  · exact (earlier_ne a ha hj hji h.symm).elim

private lemma good_mul_left {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 6 ≤ x.primeFactors.card) : 6 ≤ (x * y).primeFactors.card := by
  refine h.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr
    ⟨hp, hd.trans (dvd_mul_right x y), (Nat.mul_pos hx hy).ne'⟩

private lemma good_mul_right {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 6 ≤ y.primeFactors.card) : 6 ≤ (x * y).primeFactors.card := by
  rw [Nat.mul_comm]
  exact good_mul_left hy hx h

private lemma used_before (a : ℕ → ℕ) (ha : IsA285655 a) {k m : ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hsmall : m < a k)
    (hfactor : 6 ≤ (a (k - 1) * m).primeFactors.card) :
    ∃ i, 1 ≤ i ∧ i < k ∧ a i = m := by
  classical
  by_contra h
  have hnew : ∀ i : ℕ, 1 ≤ i → i < k → a i ≠ m := by
    intro i hi hik heq
    exact h ⟨i, hi, hik, heq⟩
  exact (not_le_of_gt hsmall) ((ha.2 k hk).2 ⟨hm, hnew, hfactor⟩)

private lemma partition_card (N : ℕ) : (goodThrough N).card + (badThrough N).card = N := by
  simpa [goodThrough, badThrough, not_le] using
    (Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (p := fun m => 6 ≤ m.primeFactors.card))

/-- Every potentially admissible smaller value was used by the greedy sequence. -/
private lemma upper_discrete (a : ℕ → ℕ) (ha : IsA285655 a) (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ n + (badThrough (a n)).card := by
  have hs : goodThrough (a n) ⊆ (Finset.Icc 1 n).image a := by
    intro m hm
    obtain ⟨hm, hgood⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmpos, hma⟩ := Finset.mem_Icc.mp hm
    rcases eq_or_lt_of_le hma with (rfl | hlt)
    · exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩
    have hn2 : 2 ≤ n := by
      by_contra h
      have h1 : n = 1 := by omega
      rw [h1, ha.1] at hlt
      omega
    have hp := positive a ha (n - 1) (by omega)
    obtain ⟨i, hi, hin, rfl⟩ := used_before a ha hn2 (by omega) hlt
      (good_mul_right hp (by omega) hgood)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hin.le⟩, rfl⟩
  have hcard : (goodThrough (a n)).card ≤ n := by
    calc
      _ ≤ ((Finset.Icc 1 n).image a).card := Finset.card_le_card hs
      _ ≤ (Finset.Icc 1 n).card := Finset.card_image_le
      _ = n := by simp
  have hpart := partition_card (a n)
  omega

/-- After a value with enough prime factors, the greedy choice takes the least unused number. -/
private lemma next_lt_later (a : ℕ → ℕ) (ha : IsA285655 a) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 < n) (hgood : 6 ≤ (a k).primeFactors.card) :
    a (k + 1) < a n := by
  have hn : 1 ≤ n := by omega
  rcases lt_trichotomy (a (k + 1)) (a n) with (h | h | h)
  · exact h
  · exact (earlier_ne a ha (by omega) hkn h).elim
  · have hp := positive a ha n hn
    have hfactor : 6 ≤ (a ((k + 1) - 1) * a n).primeFactors.card := by
      simpa using good_mul_left (positive a ha k hk) hp hgood
    obtain ⟨i, hi, hik, heq⟩ := used_before a ha (by omega) hp h hfactor
    exact (earlier_ne a ha hi (hik.trans hkn) heq).elim

private lemma lower_discrete (a : ℕ → ℕ) (ha : IsA285655 a) (n B : ℕ)
    (hB : ∀ k, k ≤ n → a k ≤ B) : n ≤ a n + (badThrough B).card + 2 := by
  let s := Finset.Icc 1 (n - 2)
  let g := s.filter fun k => 6 ≤ (a k).primeFactors.card
  let b := s.filter fun k => (a k).primeFactors.card < 6
  have hg : g.card ≤ a n := by
    have hm : Set.MapsTo (fun k => a (k + 1)) (g : Set ℕ) (Finset.Icc 1 (a n) : Set ℕ) := by
      intro k hk
      obtain ⟨hks, hgood⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkpos, hkbound⟩ := Finset.mem_Icc.mp hks
      have hkn : k + 1 < n := by omega
      exact Finset.mem_Icc.mpr
        ⟨positive a ha (k + 1) (by omega), (next_lt_later a ha hkpos hkn hgood).le⟩
    have hi : (g : Set ℕ).InjOn (fun k => a (k + 1)) := by
      intro i _ j _ h
      have he : i + 1 = j + 1 := positive_inj a ha (by omega) (by omega) h
      omega
    calc
      _ ≤ (Finset.Icc 1 (a n)).card := Finset.card_le_card_of_injOn _ hm hi
      _ = a n := by simp
  have hb : b.card ≤ (badThrough B).card := by
    apply Finset.card_le_card_of_injOn a
    · intro k hk
      obtain ⟨hks, hbad⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkpos, hkbound⟩ := Finset.mem_Icc.mp hks
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨positive a ha k hkpos, hB k (by omega)⟩, hbad⟩
    · intro i hi j hj h
      have hip : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have hjp : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      exact positive_inj a ha hip hjp h
  have hpart : g.card + b.card = n - 2 := by
    simpa [g, b, s, not_le] using
      (Finset.card_filter_add_card_filter_not (s := s)
        (p := fun k => 6 ≤ (a k).primeFactors.card))
  omega

private lemma eventual_upper
    (density : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((badThrough N).card : ℝ) ≤ ε * N)
    (a : ℕ → ℕ) (ha : IsA285655 a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (1 + ε) * n := by
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδeps : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨T, hT⟩ := eventually_atTop.mp (density δ hδ)
  refine eventually_atTop.mpr ⟨max T 1, ?_⟩
  intro n hn
  have hTn : T ≤ n := (le_max_left _ _).trans hn
  have hnpos : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  by_cases hTa : T ≤ a n
  · have hdisc := upper_discrete a ha n hnpos
    have hreal : (a n : ℝ) ≤ n + (badThrough (a n)).card := by exact_mod_cast hdisc
    have hbase : (a n : ℝ) ≤ n + δ * a n := by
      linarith only [hreal, hT (a n) hTa]
    have haux := mul_le_mul_of_nonneg_right hδhalf (by positivity : 0 ≤ (a n : ℝ))
    have htwo : (a n : ℝ) ≤ 2 * n := by linarith only [hbase, haux]
    have hm1 := mul_le_mul_of_nonneg_left htwo hδ.le
    have hm2 := mul_le_mul_of_nonneg_right hδeps (by positivity : 0 ≤ 2 * (n : ℝ))
    have hm3 : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le hn0
    nlinarith only [hbase, hm1, hm2, hm3]
  · have han : (a n : ℝ) ≤ n := by
      exact_mod_cast (lt_of_not_ge hTa).le.trans hTn
    nlinarith only [han, mul_nonneg hε.le hn0]

private lemma eventual_lower
    (density : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((badThrough N).card : ℝ) ≤ ε * N)
    (a : ℕ → ℕ) (ha : IsA285655 a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * n ≤ (a n : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventual_upper density a ha 1 (by norm_num))
  let C := (Finset.range A).sup a
  have B (n k : ℕ) (hk : k ≤ n) : a k ≤ 2 * n + C := by
    by_cases hAk : A ≤ k
    · have h2 := hA k hAk
      norm_num at h2
      have hnat : a k ≤ 2 * k := by exact_mod_cast h2
      omega
    · have hsup : a k ≤ C := Finset.le_sup (f := a) (Finset.mem_range.mpr (lt_of_not_ge hAk))
      omega
  obtain ⟨T, hT⟩ := eventually_atTop.mp (density (ε / 6) (by positivity))
  obtain ⟨U, hU⟩ := exists_nat_ge (4 / ε)
  refine eventually_atTop.mpr ⟨max (max T C) U, ?_⟩
  intro n hn
  have hnT : T ≤ n := ((le_max_left T C).trans (le_max_left (max T C) U)).trans hn
  have hnC : C ≤ n := ((le_max_right T C).trans (le_max_left (max T C) U)).trans hn
  have hnU : U ≤ n := (le_max_right (max T C) U).trans hn
  have habsorb : (4 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp
    (hU.trans (by exact_mod_cast hnU))
  have hdisc := lower_discrete a ha n (2 * n + C) (B n)
  have hreal : (n : ℝ) ≤ (a n : ℝ) + (badThrough (2 * n + C)).card + 2 := by
    exact_mod_cast hdisc
  have hbad := hT (2 * n + C) (by omega)
  have hC : ((2 * n + C : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 2 * n + C ≤ 3 * n from by omega)
  have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ ε / 6 by positivity)
  nlinarith only [hreal, hbad, hmul, habsorb]

theorem greedy_asymptotic
    (few_le : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (((Finset.Ioc 0 n).filter (fun k => k.primeFactors.card < 6)).card : ℝ) ≤ ε * n) :
    ∀ a : ℕ → ℕ, IsA285655 a →
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  intro a ha
  have interval_eq (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have density : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((badThrough n).card : ℝ) ≤ ε * n := by
    intro ε hε
    obtain ⟨N, hN⟩ := few_le ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    simpa only [badThrough, interval_eq n] using hN n hn
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_order.mpr
  constructor
  · intro y hy
    let ε := (1 - y) / 2
    have he : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventual_lower density a ha ε he, eventually_ge_atTop (1 : ℕ)] with n hc hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by omega)
    apply (lt_div_iff₀ hnpos).mpr
    exact (mul_lt_mul_of_pos_right (show y < 1 - ε by dsimp [ε]; linarith) hnpos).trans_le hc
  · intro y hy
    let ε := (y - 1) / 2
    have he : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventual_upper density a ha ε he, eventually_ge_atTop (1 : ℕ)] with n hc hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by omega)
    apply (div_lt_iff₀ hnpos).mpr
    exact hc.trans_lt (mul_lt_mul_of_pos_right (show 1 + ε < y by dsimp [ε]; linarith) hnpos)

end OMA.OeisA285655

open Finset
open scoped BigOperators

namespace OMA.A285655Density

private noncomputable def weight (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private noncomputable def hits (P : Finset Nat.Primes) (n : ℕ) : ℝ :=
  ∑ p ∈ P, weight p.val n

private noncomputable def reciprocalSum (P : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ P, 1 / (p.val : ℝ)

private theorem sum_weight (N d : ℕ) :
    ∑ n ∈ Ioc 0 N, weight d n = (N / d : ℕ) := by
  simp only [weight, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Nat.Ioc_filter_dvd_card_eq_div]

private theorem div_cast_bounds (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ (N / d : ℕ) ∧ ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  have h0 : (0 : ℝ) ≤ (N % d : ℕ) := by positivity
  have h := Nat.mod_add_div N d
  have hg : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by
    exact_mod_cast h
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hd']
    nlinarith
  · rw [le_div_iff₀ hd']
    nlinarith

private theorem sum_hits_lower (P : Finset Nat.Primes) (N : ℕ) :
    (N : ℝ) * reciprocalSum P - P.card ≤ ∑ n ∈ Ioc 0 N, hits P n := by
  classical
  unfold hits reciprocalSum
  have hc : (∑ p ∈ P, (1 : ℝ)) = P.card := by simp
  rw [sum_comm, mul_sum, ← hc, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  rw [sum_weight]
  simpa [div_eq_mul_inv] using (div_cast_bounds N p.val p.property.pos).1

private theorem product_weight (p q : Nat.Primes) (h : p ≠ q) (n : ℕ) :
    weight p.val n * weight q.val n = weight (p.val * q.val) n := by
  have hval : p.val ≠ q.val := fun hv => h (Subtype.ext hv)
  have cop : Nat.Coprime p.val q.val :=
    p.property.coprime_iff_not_dvd.mpr fun hd => hval ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd)
  have iff_dvd : p.val * q.val ∣ n ↔ p.val ∣ n ∧ q.val ∣ n :=
    ⟨fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩,
      fun hd => cop.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  by_cases hp : p.val ∣ n <;> by_cases hq : q.val ∣ n <;> simp [weight, iff_dvd, hp, hq]

private theorem sum_pair_upper (N : ℕ) (p q : Nat.Primes) :
    (∑ n ∈ Ioc 0 N, weight p.val n * weight q.val n) ≤
      (N : ℝ) * (1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
        if p = q then (N : ℝ) * (1 / (p.val : ℝ)) else 0 := by
  classical
  by_cases h : p = q
  · subst q
    have hsq (n : ℕ) : weight p.val n * weight p.val n = weight p.val n := by
      by_cases hd : p.val ∣ n <;> simp [weight, hd]
    simp only [hsq, sum_weight]
    calc
      ((N / p.val : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (p.val : ℝ)) := by
        simpa [div_eq_mul_inv] using (div_cast_bounds N p.val p.property.pos).2
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · simp only [if_neg h, add_zero, product_weight p q h, sum_weight]
    simpa [div_eq_mul_inv, Nat.cast_mul, mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (div_cast_bounds N (p.val * q.val) (Nat.mul_pos p.property.pos q.property.pos)).2

private theorem sum_hits_sq_upper (P : Finset Nat.Primes) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, hits P n ^ 2) ≤
      (N : ℝ) * reciprocalSum P ^ 2 + (N : ℝ) * reciprocalSum P := by
  classical
  calc
    (∑ n ∈ Ioc 0 N, hits P n ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 N, weight p.val n * weight q.val n := by
      simp only [hits, pow_two, sum_mul, mul_sum]
      rw [sum_comm (s := Ioc 0 N) (t := P)]
      apply sum_congr rfl
      intro p hp
      simpa only [mul_comm] using (sum_comm (s := Ioc 0 N) (t := P)
        (f := fun n q => weight p.val n * weight q.val n))
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((N : ℝ) * (1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
          if p = q then (N : ℝ) * (1 / (p.val : ℝ)) else 0) := by
      exact sum_le_sum fun p _ => sum_le_sum fun q _ => sum_pair_upper N p q
    _ = _ := by
      have row (p : Nat.Primes) (hp : p ∈ P) :
          (∑ q ∈ P, ((N : ℝ) * (1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
            if p = q then (N : ℝ) * (1 / (p.val : ℝ)) else 0)) =
          ((N : ℝ) * (1 / (p.val : ℝ))) * reciprocalSum P +
            (N : ℝ) * (1 / (p.val : ℝ)) := by
        rw [sum_add_distrib, ← mul_sum]
        simp [reciprocalSum, hp]
      have hlinear : (∑ p ∈ P, (N : ℝ) * (1 / (p.val : ℝ))) =
          (N : ℝ) * reciprocalSum P := by
        rw [reciprocalSum, mul_sum]
      rw [sum_congr rfl row, sum_add_distrib, ← sum_mul]
      simp only [hlinear]
      ring

private theorem sum_squared_deviation (P : Finset Nat.Primes) (N : ℕ) :
    let S := reciprocalSum P
    (∑ n ∈ Ioc 0 N, (hits P n - S) ^ 2) ≤ (N : ℝ) * S + 2 * S * P.card := by
  classical
  let S := reciprocalSum P
  change (∑ n ∈ Ioc 0 N, (hits P n - S) ^ 2) ≤ (N : ℝ) * S + 2 * S * P.card
  have hS : 0 ≤ S := sum_nonneg fun p _ => by positivity
  have eq : (∑ n ∈ Ioc 0 N, (hits P n - S) ^ 2) =
      (∑ n ∈ Ioc 0 N, hits P n ^ 2) - (2 * S) * (∑ n ∈ Ioc 0 N, hits P n) + (N : ℝ) * S ^ 2 := by
    calc
      _ = ∑ n ∈ Ioc 0 N, (hits P n ^ 2 - (2 * S) * hits P n + S ^ 2) := by
        apply sum_congr rfl
        intro _ _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        simp [Nat.card_Ioc]
  have h1 := mul_le_mul_of_nonneg_left (sum_hits_lower P N) (show 0 ≤ 2 * S by positivity)
  have h2 := sum_hits_sq_upper P N
  change 2 * S * ((N : ℝ) * S - P.card) ≤ _ at h1
  change _ ≤ (N : ℝ) * S ^ 2 + (N : ℝ) * S at h2
  rw [eq]
  nlinarith

private theorem hits_le_factor_count (P : Finset Nat.Primes) {n : ℕ} (hn : 0 < n) :
    hits P n ≤ n.primeFactors.card := by
  classical
  let Q := P.filter (fun p : Nat.Primes => p.val ∣ n)
  have heq : hits P n = Q.card := by
    simp only [hits, weight, Q, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  let val : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have sub : Q.map val ⊆ n.primeFactors := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hd
    exact Nat.mem_primeFactors.mpr ⟨p.property, (mem_filter.mp hp).2, hn.ne'⟩
  have hc := card_le_card sub
  rw [card_map] at hc
  rw [heq]
  exact_mod_cast hc

-- Finite form of the elementary prime reciprocal argument, using the smooth/rough
-- split from Mathlib.NumberTheory.SumPrimeReciprocals (Michael Stoll, Apache-2.0).
private theorem half_reciprocal_interval (k : ℕ) : ∃ Q : Finset Nat.Primes,
    (∀ p ∈ Q, k ≤ p.val) ∧ (1 / 2 : ℝ) ≤ reciprocalSum Q := by
  classical
  let m : ℕ := 2 ^ k.primesBelow.card
  let N : ℕ := 4 * m ^ 2
  let P := N.succ.primesBelow \ k.primesBelow
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := Nat.prime_of_mem_primesBelow (mem_sdiff.mp h).1
  have hb (p : ℕ) (h : p ∈ P) : k ≤ p := by
    have hn := (mem_sdiff.mp h).2
    exact le_of_not_gt fun hk => hn (Nat.mem_primesBelow.mpr ⟨hk, hp p h⟩)
  let Q := P.subtype Nat.Prime
  have eq : reciprocalSum Q = ∑ p ∈ P, (1 / (p : ℝ)) :=
    sum_subtype_of_mem (fun p : ℕ => 1 / (p : ℝ)) hp
  refine ⟨Q, fun p h => hb p.val (mem_subtype.mp h), ?_⟩
  have hpos : 0 < m := by dsimp [m]; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from by dsimp [N]; positivity)
  have hroot : N.sqrt = 2 * m := by
    dsimp [N]
    rw [show 4 * m ^ 2 = (2 * m) ^ 2 by ring, Nat.sqrt_eq']
  have hsmooth : (N.smoothNumbersUpTo k).card ≤ m * (2 * m) := by
    simpa only [m, hroot] using Nat.smoothNumbersUpTo_card_le N k
  have hrough : ((N.roughNumbersUpTo k).card : ℝ) ≤ (N : ℝ) * reciprocalSum Q := by
    rw [eq, mul_sum]
    calc
      _ ≤ (∑ p ∈ P, ((N / p : ℕ) : ℝ)) := by
        exact_mod_cast Nat.roughNumbersUpTo_card_le N k
      _ ≤ _ := by
        apply sum_le_sum
        intro p h
        simpa [div_eq_mul_inv] using (div_cast_bounds N p (hp p h).pos).2
  have hpart : ((N.smoothNumbersUpTo k).card : ℝ) + (N.roughNumbersUpTo k).card = N := by
    exact_mod_cast Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card N k
  have hsmall : ((N.smoothNumbersUpTo k).card : ℝ) ≤ (m : ℝ) * (2 * m) := by
    exact_mod_cast hsmooth
  have hN : (N : ℝ) = 4 * (m : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
  apply le_of_mul_le_mul_right _ hn
  nlinarith

private theorem large_reciprocal_tally (j : ℕ) :
    ∃ P : Finset Nat.Primes, (j : ℝ) / 2 ≤ reciprocalSum P := by
  classical
  induction j with
  | zero => exact ⟨∅, by simp [reciprocalSum]⟩
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ, hsmall⟩ := half_reciprocal_interval (P.sup (fun p : Nat.Primes => p.val) + 1)
    have hd : Disjoint P Q := by
      apply disjoint_left.mpr
      intro p hp hq
      have h₁ : p.val ≤ P.sup (fun p : Nat.Primes => p.val) := le_sup hp
      have h₂ := hQ p hq
      omega
    refine ⟨P ∪ Q, ?_⟩
    have hsum : reciprocalSum (P ∪ Q) = reciprocalSum P + reciprocalSum Q := by
      simp only [reciprocalSum, sum_union hd]
    rw [hsum, Nat.cast_succ]
    linarith

private theorem exists_large_reciprocalSum (R : ℝ) : ∃ P : Finset Nat.Primes, R < reciprocalSum P := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * R)
  obtain ⟨P, hp⟩ := large_reciprocal_tally j
  exact ⟨P, (show R < (j : ℝ) / 2 by linarith).trans_le hp⟩
/-- Integers with fewer than six distinct prime divisors have density zero. -/
theorem few_le (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (((Ioc 0 n).filter (fun k => k.primeFactors.card < 6)).card : ℝ) ≤ ε * n := by
  classical
  obtain ⟨P, hP⟩ := exists_large_reciprocalSum (max 10 (8 / ε))
  let S := reciprocalSum P
  have hS10 : 10 < S := (le_max_left _ _).trans_lt hP
  have hSε : 8 / ε < S := (le_max_right _ _).trans_lt hP
  have hS : 0 < S := by linarith
  refine ⟨2 * P.card, ?_⟩
  intro N hN
  let B := (Ioc 0 N).filter (fun k => k.primeFactors.card < 6)
  have bnd : (B.card : ℝ) * (S ^ 2 / 4) ≤ ∑ n ∈ Ioc 0 N, (hits P n - S) ^ 2 := by
    calc
      _ = ∑ n ∈ B, S ^ 2 / 4 := by simp
      _ ≤ ∑ n ∈ B, (hits P n - S) ^ 2 := by
        apply sum_le_sum
        intro n hn
        have hm := mem_filter.mp hn
        have hh := hits_le_factor_count P (mem_Ioc.mp hm.1).1
        have h5 : (n.primeFactors.card : ℝ) ≤ 5 := by
          exact_mod_cast Nat.le_of_lt_succ hm.2
        have hsub : S / 2 ≤ S - hits P n := by linarith
        have hsq := mul_self_le_mul_self (show 0 ≤ S / 2 by positivity) hsub
        nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2 := sum_squared_deviation P N
  change _ ≤ (N : ℝ) * S + 2 * S * P.card at h2
  have hN' : (2 : ℝ) * P.card ≤ N := by exact_mod_cast hN
  have h3 := mul_le_mul_of_nonneg_right hN' hS.le
  have hc : (B.card : ℝ) * S * S ≤ (8 * (N : ℝ)) * S := by nlinarith
  have h4 : (B.card : ℝ) * S ≤ 8 * (N : ℝ) := le_of_mul_le_mul_right hc hS
  have h5 := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hSε).le (show (0 : ℝ) ≤ N by positivity)
  change (B.card : ℝ) ≤ ε * N
  apply le_of_mul_le_mul_right _ hS
  nlinarith

end OMA.A285655Density

theorem OMA.solution : type_of% @OMA.S_oeis_a285655.main :=
  OMA.OeisA285655.greedy_asymptotic OMA.A285655Density.few_le
