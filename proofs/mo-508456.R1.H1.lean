import OMAReductions.R_mo_508456_R1
import Mathlib.NumberTheory.WellApproximable
import Mathlib.Data.Nat.Totient

/-!
# Divergence Half of Khintchine's Theorem (`mo-508456.R1.H1`)

We prove the 1-dimensional divergence half of Khintchine's theorem (1924): for every positive,
antitone, non-summable sequence `ψ : ℕ → ℝ`, almost every `α : ℝ` admits infinitely many
denominators `q` and integers `p` with `|q * α - p| < ψ q`.

Proof architecture (acknowledging desk notes `#1476506` by `@ajghergich` and `#1630793` by `@sbkoth`
for pointing to Mathlib's `AddCircle.addWellApproximable_ae_empty_or_univ`):
1. Truncate `ψ'(q) = min (ψ q) (1 / 4)` and set `δ(q) = ψ'(q) / q`; `ψ'` remains positive,
   antitone, and non-summable, while `δ q → 0` unconditionally.
2. Prove the elementary average totient lower bound `∑_{q=1}^N φ(q) / q ≥ N / 4` (via
   `∏ (1 - 1/p) ≥ 1 - ∑ 1/p` and telescoping `∑_{p ≤ N} 1/p^2 ≤ 3/4`) and Abel summation
   `∑_{q=1}^N (φ(q)/q) ψ'(q) ≥ (1/4) ∑_{q=1}^N ψ'(q)`.
3. Compute the exact Haar measure of `A_q = approxAddOrderOf UnitAddCircle q (δ q)`:
   `volume (A_q) = 2 * (φ(q) / q) * ψ'(q)`.
4. Establish the pairwise overlap bound `volume (A_q ∩ A_r) ≤ 8 * ψ'(q) * ψ'(r)` for `1 ≤ q < r`
   via the injective map `(m, s) ↦ (t, m / (q / gcd q r))` capturing `gcd(q, r)` cancellation.
5. Apply an elementary quadratic Cauchy-Schwarz (Chung-Erdos) inequality and downward continuity
   of measure on `UnitAddCircle` to get `volume (addWellApproximable UnitAddCircle δ) ≥ 1 / 160 > 0`.
6. Invoke Mathlib's Gallagher 0-1 law (`AddCircle.addWellApproximable_ae_empty_or_univ`) and
   lift almost-everywhere fullness from `UnitAddCircle` to `ℝ` via `AddCircle.measurePreserving_mk`.
-/

namespace KhintchineR1H1

open Filter Set Metric MeasureTheory
open scoped BigOperators Topology ENNReal

/- ### Part 1: Truncation, elementary totient average, and Abel summation -/

private lemma not_summable_min_quarter {ψ : ℕ → ℝ}
    (hdiv : ¬ Summable ψ) : ¬ Summable (fun n => min (ψ n) (1 / 4 : ℝ)) := by
  intro hsum
  have h0 : Tendsto (fun n => min (ψ n) (1 / 4 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, min (ψ n) (1 / 4 : ℝ) < 1 / 4 :=
    h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have heq : (fun n => min (ψ n) (1 / 4 : ℝ)) =ᶠ[atTop] ψ := by
    filter_upwards [hev] with n hn
    rcases min_lt_iff.mp hn with hlt | hlt
    · exact min_eq_left hlt.le
    · exact absurd hlt (lt_irrefl _)
  exact hdiv (hsum.congr_atTop heq)

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => (hfs x hx).1
    have h1a : 0 ≤ 1 - f a := sub_nonneg.mpr hfa.2
    have hmul : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left hih h1a
    nlinarith [mul_nonneg hfa.1 hsum_nn]

private lemma one_sub_totient_div_le {q : ℕ} (hq : 1 ≤ q) :
    1 - (q.totient : ℝ) / q ≤ ∑ p ∈ q.primeFactors, (1 : ℝ) / p := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hprod : (q.totient : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / p) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ hq0]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [one_div]
  rw [hprod]
  have hge := prod_one_sub_ge_one_sub_sum q.primeFactors (fun p => (1 : ℝ) / p) fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  linarith

private lemma sum_inv_mul_pred_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 5 N, ((1 : ℝ) / (k - 1 : ℕ) - (1 : ℝ) / k) ≤ 1 / 4 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < 4
    · have hempty : Finset.Icc 5 (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      norm_num
    · have hge4 : 4 ≤ n := by omega
      have hsplit : ∑ k ∈ Finset.Icc 5 (n + 1), ((1 : ℝ) / (k - 1 : ℕ) - (1 : ℝ) / k) =
          (1 : ℝ) / 4 - (1 : ℝ) / (n + 1 : ℕ) := by
        clear ih hn
        induction n, hge4 using Nat.le_induction with
        | base =>
          simp [Finset.Icc_self]
        | succ m hm ihm =>
          have hmem : m + 2 ∉ Finset.Icc 5 (m + 1) := by simp
          have hIcc : Finset.Icc 5 (m + 2) = insert (m + 2) (Finset.Icc 5 (m + 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert hmem, ihm]
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub]
          ring
      rw [hsplit]
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n + 1 : ℕ) := by positivity
      linarith

private lemma sum_inv_prime_sq_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 4 := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let P23 := P.filter (fun p => p ≤ 3)
  let P5 := P.filter (fun p => 5 ≤ p)
  have hP_sub : P ⊆ P23 ∪ P5 := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hprime.two_le
    have hp4 : p ≠ 4 := fun h => by rw [h] at hprime; exact absurd hprime (by decide)
    rw [Finset.mem_union]
    by_cases h3 : p ≤ 3
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h3⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hP23_sub : P23 ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    have hle3 := (Finset.mem_filter.mp hp).2
    have hp2 := (Finset.mem_filter.mp h1).2.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hP5_sub : P5 ⊆ Finset.Icc 5 N := by
    intro p hp
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h5 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_Icc.mpr ⟨h5, h1.2⟩
  have h23 : ∑ p ∈ P23, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 + 1 / 9 := by
    calc ∑ p ∈ P23, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP23_sub (fun _ _ _ => by positivity)
      _ = 1 / 4 + 1 / 9 := by norm_num
  have h5 : ∑ p ∈ P5, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 := by
    calc ∑ p ∈ P5, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 5 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP5_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 5 N, ((1 : ℝ) / (k - 1 : ℕ) - (1 : ℝ) / k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < k := by positivity
          have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hk1_cast]
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (5 : ℝ) ≤ k := by exact_mod_cast hk5
            linarith
          have heq : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']
            ring
          rw [heq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
      _ ≤ 1 / 4 := sum_inv_mul_pred_le N
  have hdisj235 : Disjoint P23 P5 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P23 ∪ P5, (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
    _ = ∑ p ∈ P23, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ P5, (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_union hdisj235
    _ ≤ (1 / 4 + 1 / 9) + 1 / 4 := add_le_add h23 h5
    _ ≤ 3 / 4 := by norm_num

private lemma sum_totient_div_ge (N : ℕ) :
    (1 / 4 : ℝ) * (N : ℝ) ≤ ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) / q := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have h1 : (N : ℝ) - ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ) / q ≤
      ∑ q ∈ Finset.Icc 1 N, ∑ p ∈ q.primeFactors, (1 : ℝ) / p := by
    have hN : (N : ℝ) = ∑ _q ∈ Finset.Icc 1 N, (1 : ℝ) := by simp [Nat.card_Icc]
    rw [hN, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun q hq => one_sub_totient_div_le (Finset.mem_Icc.mp hq).1
  have h2 : ∑ q ∈ Finset.Icc 1 N, ∑ p ∈ q.primeFactors, (1 : ℝ) / p =
      ∑ p ∈ P, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => p ∣ q), (1 : ℝ) / p := by
    have hrewrite : ∀ q ∈ Finset.Icc 1 N,
        ∑ p ∈ q.primeFactors, (1 : ℝ) / p =
          ∑ p ∈ P, if p ∣ q then (1 : ℝ) / p else 0 := by
      intro q hq
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqN := (Finset.mem_Icc.mp hq).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Nat.mem_primeFactors, P, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact ⟨⟨⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hdvd).trans hqN⟩, hp⟩, hdvd⟩
      · rintro ⟨⟨_, hp⟩, hdvd⟩
        exact ⟨hp, hdvd, by omega⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  have h3 : ∑ p ∈ P, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => p ∣ q), (1 : ℝ) / p ≤
      (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 N).filter (fun q => p ∣ q)).card ≤ N / p := by
      have hsub : (Finset.Icc 1 N).filter (fun q => p ∣ q) ⊆
          (Finset.Icc 1 (N / p)).image (fun k => p * k) := by
        intro q hq
        obtain ⟨hqI, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hq
        have hq1 := (Finset.mem_Icc.mp hqI).1
        have hqN := (Finset.mem_Icc.mp hqI).2
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          omega
        · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hqN)
      calc ((Finset.Icc 1 N).filter (fun q => p ∣ q)).card
          ≤ ((Finset.Icc 1 (N / p)).image (fun k => p * k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (N / p)).card := Finset.card_image_le
        _ = N / p := by simp [Nat.card_Icc]
    have hcard_real : (((Finset.Icc 1 N).filter (fun q => p ∣ q)).card : ℝ) ≤ (N : ℝ) / p := by
      have h1' : (((Finset.Icc 1 N).filter (fun q => p ∣ q)).card : ℝ) ≤ (N / p : ℕ) := by
        exact_mod_cast hcard
      have h2' : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
      exact h1'.trans h2'
    calc (((Finset.Icc 1 N).filter (fun q => p ∣ q)).card : ℝ) * ((1 : ℝ) / p)
        ≤ ((N : ℝ) / p) * ((1 : ℝ) / p) := mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
  have h4 := sum_inv_prime_sq_le N
  have h5 : (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (N : ℝ) * (3 / 4) :=
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N)
  linarith

private lemma abel_summation_Icc (a f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 N, a q * f q =
      (∑ q ∈ Finset.Icc 1 N, a q) * f N +
      ∑ n ∈ Finset.Icc 1 (N - 1), (∑ q ∈ Finset.Icc 1 n, a q) * (f n - f (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hsub1 : m + 1 - 1 = m := by omega
    have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have hsplit : ∑ n ∈ Finset.Icc 1 m, (∑ q ∈ Finset.Icc 1 n, a q) * (f n - f (n + 1)) =
        (∑ q ∈ Finset.Icc 1 m, a q) * (f m - f (m + 1)) +
        ∑ n ∈ Finset.Icc 1 (m - 1), (∑ q ∈ Finset.Icc 1 n, a q) * (f n - f (n + 1)) := by
      conv_lhs => rw [hIcc2]
      rw [Finset.sum_insert hnot2]
    rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih, hsub1, hsplit]
    ring

private lemma sum_totient_mul_antitone_ge {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n) (hanti : Antitone f)
    (N : ℕ) :
    (1 / 4 : ℝ) * ∑ q ∈ Finset.Icc 1 N, f q ≤
      ∑ q ∈ Finset.Icc 1 N, ((q.totient : ℝ) / q) * f q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hLHS := abel_summation_Icc (fun _ => (1 / 4 : ℝ)) f N hN
    have hRHS := abel_summation_Icc (fun q => (q.totient : ℝ) / q) f N hN
    have hL_simp : ∑ q ∈ Finset.Icc 1 N, (1 / 4 : ℝ) * f q = (1 / 4 : ℝ) * ∑ q ∈ Finset.Icc 1 N, f q := by
      rw [← Finset.mul_sum]
    rw [← hL_simp, hLHS, hRHS]
    have hconst : ∀ n : ℕ, ∑ _q ∈ Finset.Icc 1 n, (1 / 4 : ℝ) = (1 / 4 : ℝ) * (n : ℝ) := by
      intro n
      simp [Nat.card_Icc, mul_comm]
    refine add_le_add ?_ ?_
    · rw [hconst N]
      exact mul_le_mul_of_nonneg_right (sum_totient_div_ge N) (hnn N)
    · refine Finset.sum_le_sum fun n _ => ?_
      rw [hconst n]
      exact mul_le_mul_of_nonneg_right (sum_totient_div_ge n)
        (sub_nonneg.mpr (hanti (Nat.le_succ n)))

/- ### Part 2: Exact Haar measure of `approxAddOrderOf UnitAddCircle q (δ q)` -/

private def coprimeFinset (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun m => Nat.gcd m q = 1)

private lemma card_coprimeFinset (q : ℕ) : (coprimeFinset q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext m
  simp [coprimeFinset, Nat.Coprime, Nat.gcd_comm]

private lemma volume_unitAddCircle_ball {x : UnitAddCircle} {r : ℝ} (hr : 2 * r ≤ 1) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    min_eq_right hr]

private lemma approxAddOrderOf_eq_biUnion {q : ℕ} (hq : 0 < q) (r : ℝ) :
    approxAddOrderOf UnitAddCircle q r =
      ⋃ m ∈ coprimeFinset q, Metric.ball (((m : ℝ) / q : ℝ) : UnitAddCircle) r := by
  ext x
  simp only [UnitAddCircle.mem_approxAddOrderOf_iff hq, mem_iUnion, coprimeFinset,
    Finset.mem_filter, Finset.mem_range, Metric.mem_ball, dist_eq_norm, exists_prop]
  constructor
  · rintro ⟨m, hmq, hgcd, hdist⟩
    exact ⟨m, ⟨hmq, hgcd⟩, hdist⟩
  · rintro ⟨m, ⟨hmq, hgcd⟩, hdist⟩
    exact ⟨m, hmq, hgcd, hdist⟩

private lemma pairwiseDisjoint_coprime_balls {q : ℕ} (hq : 0 < q) {r : ℝ}
    (hr : 2 * r < 1 / (q : ℝ)) :
    (↑(coprimeFinset q) : Set ℕ).PairwiseDisjoint
      (fun m => Metric.ball (((m : ℝ) / q : ℝ) : UnitAddCircle) r) := by
  intro m₁ hm₁ m₂ hm₂ hne
  have hm₁' : m₁ < q := (Finset.mem_filter.mp hm₁).1 |> Finset.mem_range.mp
  have hm₂' : m₂ < q := (Finset.mem_filter.mp hm₂).1 |> Finset.mem_range.mp
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hd : dist (((m₁ : ℝ) / q : ℝ) : UnitAddCircle) (((m₂ : ℝ) / q : ℝ) : UnitAddCircle) < 2 * r := by
    calc dist (((m₁ : ℝ) / q : ℝ) : UnitAddCircle) (((m₂ : ℝ) / q : ℝ) : UnitAddCircle)
        ≤ dist (((m₁ : ℝ) / q : ℝ) : UnitAddCircle) x + dist x (((m₂ : ℝ) / q : ℝ) : UnitAddCircle) :=
          dist_triangle _ _ _
      _ = dist x (((m₁ : ℝ) / q : ℝ) : UnitAddCircle) + dist x (((m₂ : ℝ) / q : ℝ) : UnitAddCircle) := by
          rw [dist_comm]
      _ < r + r := add_lt_add (Metric.mem_ball.mp hx₁) (Metric.mem_ball.mp hx₂)
      _ = 2 * r := by ring
  have hdlt : ‖((((m₁ : ℝ) / q - (m₂ : ℝ) / q : ℝ) : UnitAddCircle))‖ < 1 / (q : ℝ) := by
    have hnorm : dist (((m₁ : ℝ) / q : ℝ) : UnitAddCircle) (((m₂ : ℝ) / q : ℝ) : UnitAddCircle) =
        ‖((((m₁ : ℝ) / q - (m₂ : ℝ) / q : ℝ) : UnitAddCircle))‖ := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    rw [← hnorm]
    exact hd.trans hr
  rw [UnitAddCircle.norm_eq] at hdlt
  set k : ℤ := round ((m₁ : ℝ) / q - (m₂ : ℝ) / q)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul : |((m₁ : ℤ) - (m₂ : ℤ) - k * (q : ℤ) : ℝ)| < 1 := by
    have hid : ((m₁ : ℤ) - (m₂ : ℤ) - k * (q : ℤ) : ℝ) =
        ((m₁ : ℝ) / q - (m₂ : ℝ) / q - (k : ℝ)) * (q : ℝ) := by
      push_cast
      field_simp [hq_pos.ne']
    rw [hid, abs_mul, abs_of_pos hq_pos]
    have h1 := mul_lt_mul_of_pos_right hdlt hq_pos
    rwa [one_div_mul_cancel hq_pos.ne'] at h1
  have hint : |((m₁ : ℤ) - (m₂ : ℤ) - k * (q : ℤ))| < 1 := by exact_mod_cast hmul
  have hint' := abs_lt.mp hint
  have hzero : (m₁ : ℤ) - (m₂ : ℤ) = k * (q : ℤ) := by omega
  have hkq : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · have : k * (q : ℤ) ≤ -(q : ℤ) := by nlinarith
      omega
    · have : (q : ℤ) ≤ k * (q : ℤ) := by nlinarith
      omega
  rw [hkq, zero_mul] at hzero
  exact hne (by omega)

private lemma volume_approxAddOrderOf {q : ℕ} (hq : 0 < q) {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ 1 / 4) :
    volume (approxAddOrderOf UnitAddCircle q (c / q)) =
      ENNReal.ofReal (2 * ((q.totient : ℝ) / q) * c) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h2r_lt : 2 * (c / q) < 1 / (q : ℝ) := by
    rw [show 2 * (c / q) = (2 * c) / q by ring]
    exact div_lt_div_of_pos_right (by linarith) hq_pos
  have h2r_le1 : 2 * (c / q) ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; exact hq1
    linarith
  rw [approxAddOrderOf_eq_biUnion hq,
    measure_biUnion_finset (pairwiseDisjoint_coprime_balls hq h2r_lt)
      (fun _ _ => measurableSet_ball)]
  simp_rw [volume_unitAddCircle_ball h2r_le1]
  rw [Finset.sum_const, card_coprimeFinset, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/- ### Part 3: Pairwise overlap bound for `1 ≤ q < r` -/

private lemma volume_inter_approxAddOrderOf_le {q r : ℕ} (hq : 0 < q) (hqr : q < r)
    {cq cr : ℝ} (hcr0 : 0 < cr) (hcrq : cr ≤ cq) (hcq : cq ≤ 1 / 4) :
    volume (approxAddOrderOf UnitAddCircle q (cq / q) ∩
            approxAddOrderOf UnitAddCircle r (cr / r)) ≤
      ENNReal.ofReal (8 * cq * cr) := by
  have hr : 0 < r := hq.trans hqr
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hδ_le : cr / r ≤ cq / q := by
    have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
    calc cr / r ≤ cq / r := div_le_div_of_nonneg_right hcrq hr_pos.le
      _ ≤ cq / q := div_le_div_of_nonneg_left (by linarith) hq_pos hqr'
  have h2δr_le1 : 2 * (cr / r) ≤ 1 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 2 * cr ≤ 1 := by linarith
    calc 2 * (cr / r) = (2 * cr) / r := by ring
      _ ≤ 1 / 1 := div_le_div₀ zero_le_one h1 zero_lt_one hr1
      _ = 1 := by norm_num
  classical
  let P : Finset (ℕ × ℕ) := (coprimeFinset q ×ˢ coprimeFinset r).filter fun p =>
    (Metric.ball (((p.1 : ℝ) / q : ℝ) : UnitAddCircle) (cq / q) ∩
     Metric.ball (((p.2 : ℝ) / r : ℝ) : UnitAddCircle) (cr / r)).Nonempty
  have hsub : approxAddOrderOf UnitAddCircle q (cq / q) ∩
      approxAddOrderOf UnitAddCircle r (cr / r) ⊆
      ⋃ p ∈ P, Metric.ball (((p.2 : ℝ) / r : ℝ) : UnitAddCircle) (cr / r) := by
    intro x hx
    rw [approxAddOrderOf_eq_biUnion hq, approxAddOrderOf_eq_biUnion hr] at hx
    rcases mem_iUnion₂.mp hx.1 with ⟨m, hm, hxm⟩
    rcases mem_iUnion₂.mp hx.2 with ⟨s, hs, hxs⟩
    refine mem_iUnion₂.mpr ⟨(m, s), ?_, hxs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hs⟩, ⟨x, hxm, hxs⟩⟩
  have hvol_le : volume (approxAddOrderOf UnitAddCircle q (cq / q) ∩
      approxAddOrderOf UnitAddCircle r (cr / r)) ≤
      (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * (cr / r)) := by
    calc volume (approxAddOrderOf UnitAddCircle q (cq / q) ∩
            approxAddOrderOf UnitAddCircle r (cr / r))
        ≤ volume (⋃ p ∈ P, Metric.ball (((p.2 : ℝ) / r : ℝ) : UnitAddCircle) (cr / r)) :=
          measure_mono hsub
      _ ≤ ∑ p ∈ P, volume (Metric.ball (((p.2 : ℝ) / r : ℝ) : UnitAddCircle) (cr / r)) :=
          measure_biUnion_finset_le P _
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * (cr / r)) := by
          simp_rw [volume_unitAddCircle_ball h2δr_le1]
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Count P via gcd cancellation injection φ(m, s) = (t, m / q')
  let g : ℕ := Nat.gcd q r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q r
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_right q r
  let q' : ℕ := q / g
  let r' : ℕ := r / g
  have hq'_mul : q' * g = q := Nat.div_mul_cancel hg_dvd_q
  have hr'_mul : r' * g = r := Nat.div_mul_cancel hg_dvd_r
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hcop' : Nat.Coprime q' r' := Nat.coprime_div_gcd_div_gcd hg_pos
  let K : ℕ := Nat.floor (2 * (r : ℝ) * cq / g)
  let Tset : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  let φ : ℕ × ℕ → ℤ × ℕ := fun p =>
    let k : ℤ := round ((p.1 : ℝ) / q - (p.2 : ℝ) / r)
    let a : ℤ := (p.1 : ℤ) * r - (p.2 : ℤ) * q - k * q * r
    (a / (g : ℤ), p.1 / q')
  have hmaps : Set.MapsTo φ (↑P : Set (ℕ × ℕ)) (↑(Tset ×ˢ Finset.range g) : Set (ℤ × ℕ)) := by
    rintro ⟨m, s⟩ hp
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hprod, ⟨x, hxm, hxs⟩⟩
    rcases Finset.mem_product.mp hprod with ⟨hm, hs⟩
    have hm_lt : m < q := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hm_cop : Nat.gcd m q = 1 := (Finset.mem_filter.mp hm).2
    have hs_lt : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_cop : Nat.gcd s r = 1 := (Finset.mem_filter.mp hs).2
    have hd : dist (((m : ℝ) / q : ℝ) : UnitAddCircle) (((s : ℝ) / r : ℝ) : UnitAddCircle) <
        2 * (cq / q) := by
      calc dist (((m : ℝ) / q : ℝ) : UnitAddCircle) (((s : ℝ) / r : ℝ) : UnitAddCircle)
          ≤ dist (((m : ℝ) / q : ℝ) : UnitAddCircle) x + dist x (((s : ℝ) / r : ℝ) : UnitAddCircle) :=
            dist_triangle _ _ _
        _ = dist x (((m : ℝ) / q : ℝ) : UnitAddCircle) + dist x (((s : ℝ) / r : ℝ) : UnitAddCircle) := by
            rw [dist_comm]
        _ < cq / q + cr / r := add_lt_add (Metric.mem_ball.mp hxm) (Metric.mem_ball.mp hxs)
        _ ≤ cq / q + cq / q := add_le_add le_rfl hδ_le
        _ = 2 * (cq / q) := by ring
    have hnorm : ‖((((m : ℝ) / q - (s : ℝ) / r : ℝ) : UnitAddCircle))‖ < 2 * (cq / q) := by
      rwa [dist_eq_norm, ← QuotientAddGroup.mk_sub] at hd
    rw [UnitAddCircle.norm_eq] at hnorm
    set k : ℤ := round ((m : ℝ) / q - (s : ℝ) / r)
    set a : ℤ := (m : ℤ) * r - (s : ℤ) * q - k * q * r
    have ha_abs : |(a : ℝ)| < 2 * (r : ℝ) * cq := by
      have hid : (a : ℝ) = ((m : ℝ) / q - (s : ℝ) / r - (k : ℝ)) * ((q : ℝ) * r) := by
        dsimp only [a]
        push_cast
        field_simp [hq_pos.ne', hr_pos.ne']
      rw [hid, abs_mul, abs_of_pos (mul_pos hq_pos hr_pos)]
      have h1 := mul_lt_mul_of_pos_right hnorm (mul_pos hq_pos hr_pos)
      have h2 : 2 * (cq / q) * ((q : ℝ) * r) = 2 * (r : ℝ) * cq := by
        field_simp [hq_pos.ne']
      linarith
    have ha_ne : a ≠ 0 := by
      intro h0
      have heq1 : (m : ℤ) * r = ((s : ℤ) + k * r) * q := by dsimp only [a] at h0; linarith
      have hq_dvd_mr : q ∣ m * r := by
        have h1 : (q : ℤ) ∣ (m : ℤ) * r := ⟨(s : ℤ) + k * r, by linarith⟩
        exact_mod_cast h1
      have hq_dvd_r : q ∣ r := (Nat.Coprime.symm (by simpa [Nat.Coprime] using hm_cop)).dvd_of_dvd_mul_left hq_dvd_mr
      have heq2 : (s : ℤ) * q = ((m : ℤ) - k * q) * r := by dsimp only [a] at h0; linarith
      have hr_dvd_sq : r ∣ s * q := by
        have h1 : (r : ℤ) ∣ (s : ℤ) * q := ⟨(m : ℤ) - k * q, by linarith⟩
        exact_mod_cast h1
      have hr_dvd_q : r ∣ q := (Nat.Coprime.symm (by simpa [Nat.Coprime] using hs_cop)).dvd_of_dvd_mul_left hr_dvd_sq
      have hqeqr : q = r := Nat.dvd_antisymm hq_dvd_r hr_dvd_q
      omega
    have hg_dvd_a : (g : ℤ) ∣ a := by
      have hgq : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hg_dvd_q
      have hgr : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hg_dvd_r
      dsimp only [a]
      exact (dvd_sub (dvd_mul_of_dvd_right hgr _) (dvd_mul_of_dvd_right hgq _)).sub
        (dvd_mul_of_dvd_right hgr _)
    set t : ℤ := a / (g : ℤ)
    have hat : (g : ℤ) * t = a := Int.mul_ediv_cancel' hg_dvd_a
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at hat
      exact ha_ne hat.symm
    have hg_pos_r : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have ht_abs : |(t : ℝ)| < 2 * (r : ℝ) * cq / g := by
      have h1 : (g : ℝ) * |(t : ℝ)| = |(a : ℝ)| := by
        rw [← hat, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hg_pos_r]
      exact (lt_div_iff₀ hg_pos_r).mpr (by linarith)
    have ht_natAbs_le : t.natAbs ≤ K := by
      refine Nat.le_floor ?_
      have h1 : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      linarith
    have ht_mem : t ∈ Tset := by
      refine Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · omega
      · omega
    have hm_div_lt : m / q' < g := (Nat.div_lt_iff_lt_mul hq'_pos).mpr (by rw [mul_comm, hq'_mul]; exact hm_lt)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ht_mem, Finset.mem_range.mpr hm_div_lt⟩)
  have hinj : Set.InjOn φ (↑P : Set (ℕ × ℕ)) := by
    rintro ⟨m₁, s₁⟩ hp₁ ⟨m₂, s₂⟩ hp₂ hφ
    have hprod₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
    have hprod₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
    have hs₁_lt : s₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod₁).2).1
    have hs₂_lt : s₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod₂).2).1
    have h1 := congrArg Prod.fst hφ
    have h2 := congrArg Prod.snd hφ
    dsimp only [φ] at h1 h2
    set k₁ : ℤ := round ((m₁ : ℝ) / q - (s₁ : ℝ) / r)
    set k₂ : ℤ := round ((m₂ : ℝ) / q - (s₂ : ℝ) / r)
    set a₁ : ℤ := (m₁ : ℤ) * r - (s₁ : ℤ) * q - k₁ * q * r
    set a₂ : ℤ := (m₂ : ℤ) * r - (s₂ : ℤ) * q - k₂ * q * r
    have hga₁ : (g : ℤ) ∣ a₁ := by
      have hgq : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hg_dvd_q
      have hgr : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hg_dvd_r
      exact (dvd_sub (dvd_mul_of_dvd_right hgr _) (dvd_mul_of_dvd_right hgq _)).sub
        (dvd_mul_of_dvd_right hgr _)
    have hga₂ : (g : ℤ) ∣ a₂ := by
      have hgq : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hg_dvd_q
      have hgr : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hg_dvd_r
      exact (dvd_sub (dvd_mul_of_dvd_right hgr _) (dvd_mul_of_dvd_right hgq _)).sub
        (dvd_mul_of_dvd_right hgr _)
    have ha_eq : a₁ = a₂ := by
      rw [← Int.mul_ediv_cancel' hga₁, ← Int.mul_ediv_cancel' hga₂, h1]
    have hq'_cast : (q : ℤ) = (q' : ℤ) * g := by exact_mod_cast hq'_mul.symm
    have hr'_cast : (r : ℤ) = (r' : ℤ) * g := by exact_mod_cast hr'_mul.symm
    have hred : ((m₁ : ℤ) - m₂) * r' = ((s₁ : ℤ) - s₂ + (k₁ - k₂) * r) * q' := by
      have hmulg : (((m₁ : ℤ) - m₂) * r') * g = (((s₁ : ℤ) - s₂ + (k₁ - k₂) * r) * q') * g := by
        have hstep : a₁ - a₂ = 0 := sub_eq_zero.mpr ha_eq
        dsimp only [a₁, a₂] at hstep
        linear_combination hstep - ((m₁ : ℤ) - m₂) * hr'_cast +
          ((s₁ : ℤ) - s₂ + (k₁ - k₂) * r) * hq'_cast
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') hmulg
    have hq'_dvd : (q' : ℤ) ∣ (m₁ : ℤ) - m₂ := by
      have hdvd_mul : (q' : ℤ) ∣ ((m₁ : ℤ) - m₂) * r' := ⟨(s₁ : ℤ) - s₂ + (k₁ - k₂) * r, by linarith⟩
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop')).dvd_of_dvd_mul_right hdvd_mul
    have hmod_eq : m₁ % q' = m₂ % q' := by
      have h1' : (m₁ : ℤ) % (q' : ℤ) = (m₂ : ℤ) % (q' : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact Int.emod_eq_zero_of_dvd hq'_dvd
      exact_mod_cast h1'
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.div_add_mod m₁ q', ← Nat.div_add_mod m₂ q', h2, hmod_eq]
    subst hm_eq
    have hs_eq_mul : ((s₁ : ℤ) - s₂) * q = ((k₂ - k₁) * r) * q := by
      dsimp only [a₁, a₂] at ha_eq
      linarith
    have hs_diff : (s₁ : ℤ) - s₂ = (k₂ - k₁) * r :=
      mul_right_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') hs_eq_mul
    have hk_eq : k₂ - k₁ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₂ - k₁) * (r : ℤ) ≤ -(r : ℤ) := by nlinarith
        omega
      · have : (r : ℤ) ≤ (k₂ - k₁) * (r : ℤ) := by nlinarith
        omega
    rw [hk_eq, zero_mul] at hs_diff
    have hs_eq : s₁ = s₂ := by omega
    subst hs_eq
    rfl
  have hP_card : P.card ≤ 2 * K * g := by
    have hc := Finset.card_le_card_of_injOn φ hmaps hinj
    rw [Finset.card_product, Finset.card_range] at hc
    have hTcard : Tset.card = 2 * K := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
      omega
    rwa [hTcard] at hc
  have hP_real : (P.card : ℝ) ≤ 4 * (r : ℝ) * cq := by
    have hcq0 : 0 < cq := hcr0.trans_le hcrq
    have hK_le : (K : ℝ) ≤ 2 * (r : ℝ) * cq / g := Nat.floor_le (by positivity)
    have hg_pos_r : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    calc (P.card : ℝ) ≤ 2 * (K : ℝ) * (g : ℝ) := by exact_mod_cast hP_card
      _ ≤ 2 * (2 * (r : ℝ) * cq / g) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le zero_le_two) hg_pos_r.le
      _ = 4 * (r : ℝ) * cq := by field_simp [hg_pos_r.ne']; ring
  calc volume (approxAddOrderOf UnitAddCircle q (cq / q) ∩
          approxAddOrderOf UnitAddCircle r (cr / r))
      ≤ (P.card : ℝ≥0∞) * ENNReal.ofReal (2 * (cr / r)) := hvol_le
    _ = ENNReal.ofReal ((P.card : ℝ) * (2 * (cr / r))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((4 * (r : ℝ) * cq) * (2 * (cr / r))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hP_real (by positivity))
    _ = ENNReal.ofReal (8 * cq * cr) := by
        congr 1
        field_simp [hr_pos.ne']
        ring

/- ### Part 4: Elementary quadratic Chung-Erdos lower bound on `UnitAddCircle` -/

private lemma chung_erdos_unitAddCircle {I : Finset ℕ} {E : ℕ → Set UnitAddCircle}
    (hmeas : ∀ q ∈ I, MeasurableSet (E q)) :
    (∑ q ∈ I, (volume (E q)).toReal) ^ 2 ≤
      (volume (⋃ q ∈ I, E q)).toReal *
        (∑ q ∈ I, ∑ r ∈ I, (volume (E q ∩ E r)).toReal) := by
  let U : Set UnitAddCircle := ⋃ q ∈ I, E q
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion I hmeas
  let indU : UnitAddCircle → ℝ := U.indicator (fun _ => (1 : ℝ))
  let indE : ℕ → UnitAddCircle → ℝ := fun q => (E q).indicator (fun _ => (1 : ℝ))
  let S : UnitAddCircle → ℝ := fun x => ∑ q ∈ I, indE q x
  have hint_ind : ∀ (A : Set UnitAddCircle), MeasurableSet A →
      Integrable (A.indicator (fun _ => (1 : ℝ))) (volume : Measure UnitAddCircle) :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have hU_int : Integrable indU (volume : Measure UnitAddCircle) := hint_ind U hU_meas
  have hS_int : Integrable S (volume : Measure UnitAddCircle) :=
    integrable_finsetSum I fun q hq => hint_ind (E q) (hmeas q hq)
  have hS_sq_eq : ∀ x, S x ^ 2 = ∑ q ∈ I, ∑ r ∈ I, (E q ∩ E r).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [indE]
    by_cases hxq : x ∈ E q <;> by_cases hxr : x ∈ E r <;> simp [hxq, hxr]
  have hS_sq_int : Integrable (fun x => S x ^ 2) (volume : Measure UnitAddCircle) := by
    simp_rw [hS_sq_eq]
    exact integrable_finsetSum I fun q hq =>
      integrable_finsetSum I fun r hr => hint_ind (E q ∩ E r) ((hmeas q hq).inter (hmeas r hr))
  have h_int_U : ∫ x, indU x = (volume U).toReal := by
    rw [integral_indicator_const _ hU_meas, smul_eq_mul, mul_one]
    rfl
  have h_int_S : ∫ x, S x = ∑ q ∈ I, (volume (E q)).toReal := by
    dsimp only [S]
    rw [integral_finsetSum I fun q hq => hint_ind (E q) (hmeas q hq)]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [integral_indicator_const _ (hmeas q hq), smul_eq_mul, mul_one]
    rfl
  have h_int_S2 : ∫ x, S x ^ 2 = ∑ q ∈ I, ∑ r ∈ I, (volume (E q ∩ E r)).toReal := by
    simp_rw [hS_sq_eq]
    rw [integral_finsetSum I fun q hq =>
      integrable_finsetSum I fun r hr => hint_ind (E q ∩ E r) ((hmeas q hq).inter (hmeas r hr))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [integral_finsetSum I fun r hr => hint_ind (E q ∩ E r) ((hmeas q hq).inter (hmeas r hr))]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [integral_indicator_const _ ((hmeas q hq).inter (hmeas r hr)), smul_eq_mul, mul_one]
    rfl
  -- Pointwise identity: (t * indU x - S x)^2 = t^2 * indU x - 2*t * S x + S x^2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (volume U).toReal - 2 * t * (∫ x, S x) + (∫ x, S x ^ 2) := by
    intro t
    have hpt : ∀ x, (t * indU x - S x) ^ 2 = t ^ 2 * indU x - 2 * t * S x + S x ^ 2 := by
      intro x
      have hU2 : indU x ^ 2 = indU x := by
        dsimp only [indU]
        by_cases hx : x ∈ U <;> simp [hx]
      have hUS : indU x * S x = S x := by
        by_cases hx : x ∈ U
        · simp [indU, hx]
        · have hS0 : S x = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hxq : x ∉ E q := fun h => hx (mem_iUnion₂.mpr ⟨q, hq, h⟩)
            simp [indE, hxq]
          simp [hS0]
      calc (t * indU x - S x) ^ 2
          = t ^ 2 * indU x ^ 2 - 2 * t * (indU x * S x) + S x ^ 2 := by ring
        _ = t ^ 2 * indU x - 2 * t * S x + S x ^ 2 := by rw [hU2, hUS]
    have hnn : 0 ≤ ∫ x, (t ^ 2 * indU x - 2 * t * S x + S x ^ 2) := by
      refine integral_nonneg fun x => ?_
      rw [← hpt x]
      exact sq_nonneg _
    have hint1 : Integrable (fun x => t ^ 2 * indU x) (volume : Measure UnitAddCircle) :=
      hU_int.const_mul (t ^ 2)
    have hint2 : Integrable (fun x => 2 * t * S x) (volume : Measure UnitAddCircle) :=
      hS_int.const_mul (2 * t)
    have hint12 : Integrable (fun x => t ^ 2 * indU x - 2 * t * S x) (volume : Measure UnitAddCircle) :=
      hint1.sub hint2
    rw [integral_add hint12 hS_sq_int, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, h_int_U] at hnn
    exact hnn
  rw [← h_int_S, ← h_int_S2]
  set u : ℝ := (volume U).toReal
  set s1 : ℝ := ∫ x, S x
  set s2 : ℝ := ∫ x, S x ^ 2
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · -- If u = 0, quadratic 0 ≤ -2 * t * s1 + s2 for all t forces s1 = 0
    have hs1_zero : s1 = 0 := by
      by_contra hne
      have h1 := hquad ((s2 + 1) / (2 * s1))
      rw [← hu0, mul_zero, zero_sub] at h1
      have hcancel : 2 * ((s2 + 1) / (2 * s1)) * s1 = s2 + 1 := by field_simp [hne]
      linarith
    rw [hs1_zero, ← hu0]
    norm_num
  · have h1 := hquad (s1 / u)
    have h2 : (s1 / u) ^ 2 * u - 2 * (s1 / u) * s1 + s2 = s2 - s1 ^ 2 / u := by
      field_simp [hu_pos.ne']
      ring
    rw [h2] at h1
    have h3 : s1 ^ 2 / u ≤ s2 := by linarith
    have h4 := (div_le_iff₀ hu_pos).mp h3
    linarith

/- ### Part 5: Positive measure of `addWellApproximable`, Gallagher 0-1 law, and lift to `ℝ` -/

private lemma volume_addWellApproximable_pos {ψ' : ℕ → ℝ} (hpos : ∀ n, 0 < ψ' n)
    (hle : ∀ n, ψ' n ≤ 1 / 4) (hanti : Antitone ψ') (hdiv : ¬ Summable ψ') :
    0 < volume (addWellApproximable UnitAddCircle (fun q => ψ' q / q)) := by
  let δ : ℕ → ℝ := fun q => ψ' q / q
  let A : ℕ → Set UnitAddCircle := fun q => approxAddOrderOf UnitAddCircle q (δ q)
  have hA_meas : ∀ q, MeasurableSet (A q) := fun _ => isOpen_thickening.measurableSet
  -- Represent addWellApproximable as countable decreasing intersection of tails
  let T : ℕ → Set UnitAddCircle := fun M => ⋃ q ∈ Set.Ici (max M 1), A q
  have hT_meas : ∀ M, MeasurableSet (T M) := fun M =>
    MeasurableSet.biUnion (Set.to_countable _) fun q _ => hA_meas q
  have hT_anti : Antitone T := by
    intro M₁ M₂ hM x hx
    rcases mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
    exact mem_iUnion₂.mpr ⟨q, le_trans (max_le_max_right 1 hM) hq, hxq⟩
  have hlim_eq : addWellApproximable UnitAddCircle δ = ⋂ M : ℕ, T M := by
    ext x
    simp only [addWellApproximable, blimsup_eq_iInf_biSup_of_nat, iInf_eq_iInter,
      iSup_eq_iUnion, mem_iInter, mem_iUnion, T, mem_Ici]
    constructor
    · intro hx M
      rcases hx (max M 1) with ⟨q, ⟨hq_pos, hqM⟩, hxq⟩
      exact ⟨q, hqM, hxq⟩
    · intro hx M
      rcases hx M with ⟨q, hqM, hxq⟩
      exact ⟨q, ⟨lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hqM),
        (le_max_left M 1).trans hqM⟩, hxq⟩
  -- Every tail T M has volume ≥ ofReal (1 / 160)
  have hT_ge : ∀ M : ℕ, ENNReal.ofReal (1 / 160 : ℝ) ≤ volume (T M) := by
    intro M
    let M₁ : ℕ := max M 1
    have hM₁_pos : 1 ≤ M₁ := le_max_right M 1
    -- Since ψ' is nonnegative and non-summable, partial sums ∑_{q=1}^N ψ' q → ∞
    have hps_unbdd : ∀ B : ℝ, ∃ N : ℕ, M₁ ≤ N ∧ B ≤ ∑ q ∈ Finset.Icc 1 N, ψ' q := by
      intro B
      have htend : Tendsto (fun n => ∑ q ∈ Finset.range n, ψ' q) atTop atTop :=
        not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (hpos n).le) |>.mp hdiv
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp htend (B + ψ' 0)).exists_forall_of_atTop
      let N : ℕ := max M₁ N₀
      refine ⟨N, le_max_left _ _, ?_⟩
      have hN_ge : N₀ ≤ N + 1 := (le_max_right M₁ N₀).trans (Nat.le_succ N)
      have hsum_range := hN₀ (N + 1) hN_ge
      have hsplit : ∑ q ∈ Finset.range (N + 1), ψ' q = ψ' 0 + ∑ q ∈ Finset.Icc 1 N, ψ' q := by
        have hIcc : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
      linarith
    let head : ℝ := ∑ q ∈ Finset.Icc 1 (M₁ - 1), ψ' q
    have hhead_nn : 0 ≤ head := Finset.sum_nonneg fun q _ => (hpos q).le
    obtain ⟨N, hMN, hbig⟩ := hps_unbdd (8 * head + 8)
    let I : Finset ℕ := Finset.Icc M₁ N
    have hI_sub : (⋃ q ∈ I, A q) ⊆ T M := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
      exact mem_iUnion₂.mpr ⟨q, (Finset.mem_Icc.mp hq).1, hxq⟩
    let S : ℝ := ∑ q ∈ I, ψ' q
    have hsplit_ψ : ∑ q ∈ Finset.Icc 1 N, ψ' q = head + S := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (M₁ - 1) ∪ I := by
        ext k; simp only [I, Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M₁ - 1)) I := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_Icc.mp hk1).2
        have h2 := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hS_ge1 : 1 ≤ S := by linarith
    have hS_pos : 0 < S := by linarith
    -- First moment lower bound: ∑_{q ∈ I} (volume (A q)).toReal ≥ (1/4) * S
    have hfirst : (1 / 4 : ℝ) * S ≤ ∑ q ∈ I, (volume (A q)).toReal := by
      have heq_vol : ∀ q ∈ I, (volume (A q)).toReal = 2 * ((q.totient : ℝ) / q) * ψ' q := by
        intro q hq
        have hq_pos : 0 < q := lt_of_lt_of_le hM₁_pos (Finset.mem_Icc.mp hq).1
        have hψq : 0 < ψ' q := hpos q
        dsimp only [A, δ]
        rw [volume_approxAddOrderOf hq_pos hψq (hle q), ENNReal.toReal_ofReal (by positivity)]
      rw [Finset.sum_congr rfl heq_vol]
      have hsplit_tot : ∑ q ∈ Finset.Icc 1 N, ((q.totient : ℝ) / q) * ψ' q =
          ∑ q ∈ Finset.Icc 1 (M₁ - 1), ((q.totient : ℝ) / q) * ψ' q +
          ∑ q ∈ I, ((q.totient : ℝ) / q) * ψ' q := by
        have hunion : Finset.Icc 1 N = Finset.Icc 1 (M₁ - 1) ∪ I := by
          ext k; simp only [I, Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (M₁ - 1)) I := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have h1 := (Finset.mem_Icc.mp hk1).2
          have h2 := (Finset.mem_Icc.mp hk2).1
          omega
        rw [hunion, Finset.sum_union hdisj]
      have hhead_le : ∑ q ∈ Finset.Icc 1 (M₁ - 1), ((q.totient : ℝ) / q) * ψ' q ≤ head := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
        have htot_le : (q.totient : ℝ) / q ≤ 1 := by
          rw [div_le_one hq_pos]
          exact_mod_cast Nat.totient_le q
        calc ((q.totient : ℝ) / q) * ψ' q ≤ 1 * ψ' q :=
              mul_le_mul_of_nonneg_right htot_le (hpos q).le
          _ = ψ' q := one_mul _
      have habel := sum_totient_mul_antitone_ge (fun n => (hpos n).le) hanti N
      have hsum_I_ge : (1 / 8 : ℝ) * S ≤ ∑ q ∈ I, ((q.totient : ℝ) / q) * ψ' q := by
        linarith
      have hfactor : ∑ q ∈ I, 2 * ((q.totient : ℝ) / q) * ψ' q =
          2 * ∑ q ∈ I, ((q.totient : ℝ) / q) * ψ' q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hfactor]
      linarith
    -- Second moment upper bound: ∑_{q, r ∈ I} (volume (A q ∩ A r)).toReal ≤ 10 * S^2
    have hsecond : ∑ q ∈ I, ∑ r ∈ I, (volume (A q ∩ A r)).toReal ≤ 10 * S ^ 2 := by
      have hpair : ∀ q ∈ I, ∀ r ∈ I,
          (volume (A q ∩ A r)).toReal ≤
            (if q = r then 2 * ψ' q else 8 * ψ' q * ψ' r) := by
        intro q hq r hr
        have hq_pos : 0 < q := lt_of_lt_of_le hM₁_pos (Finset.mem_Icc.mp hq).1
        have hr_pos : 0 < r := lt_of_lt_of_le hM₁_pos (Finset.mem_Icc.mp hr).1
        have hψq : 0 < ψ' q := hpos q
        have hψr : 0 < ψ' r := hpos r
        by_cases hqr : q = r
        · subst hqr
          simp only [ite_true, Set.inter_self]
          dsimp only [A, δ]
          rw [volume_approxAddOrderOf hq_pos hψq (hle q), ENNReal.toReal_ofReal (by positivity)]
          have htot_le : (q.totient : ℝ) / q ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hq_pos)]
            exact_mod_cast Nat.totient_le q
          nlinarith
        · simp only [hqr, ite_false]
          rcases lt_or_gt_of_ne hqr with hlt | hgt
          · have hv := volume_inter_approxAddOrderOf_le hq_pos hlt hψr (hanti hlt.le) (hle q)
            calc (volume (A q ∩ A r)).toReal
                ≤ (ENNReal.ofReal (8 * ψ' q * ψ' r)).toReal :=
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
              _ = 8 * ψ' q * ψ' r := ENNReal.toReal_ofReal (by positivity)
          · have hv := volume_inter_approxAddOrderOf_le hr_pos hgt hψq (hanti hgt.le) (hle r)
            rw [Set.inter_comm]
            calc (volume (A r ∩ A q)).toReal
                ≤ (ENNReal.ofReal (8 * ψ' r * ψ' q)).toReal :=
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
              _ = 8 * ψ' q * ψ' r := by rw [ENNReal.toReal_ofReal (by positivity)]; ring
      have hsum_bound : ∑ q ∈ I, ∑ r ∈ I, (volume (A q ∩ A r)).toReal ≤
          ∑ q ∈ I, ∑ r ∈ I, ((if q = r then 2 * ψ' q else 0) + 8 * ψ' q * ψ' r) := by
        refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
        have hp := hpair q hq r hr
        by_cases hqr : q = r
        · simp only [hqr, ite_true] at hp ⊢
          nlinarith [hpos r]
        · simp only [hqr, ite_false, zero_add] at hp ⊢
          exact hp
      have hcalc : ∑ q ∈ I, ∑ r ∈ I, ((if q = r then 2 * ψ' q else 0) + 8 * ψ' q * ψ' r) =
          2 * S + 8 * S ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hdiag : ∑ q ∈ I, ∑ r ∈ I, (if q = r then 2 * ψ' q else (0 : ℝ)) = 2 * S := by
          trans ∑ q ∈ I, 2 * ψ' q
          · refine Finset.sum_congr rfl fun q hq => ?_
            simp [hq]
          · rw [← Finset.mul_sum]
        have hoff : ∑ q ∈ I, ∑ r ∈ I, 8 * ψ' q * ψ' r = 8 * S ^ 2 := by
          have h1 : ∀ q ∈ I, ∑ r ∈ I, 8 * ψ' q * ψ' r = (8 * ψ' q) * S := fun q _ => by
            rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hdiag, hoff]
      rw [hcalc] at hsum_bound
      nlinarith
    have hce := chung_erdos_unitAddCircle (I := I) (E := A) (fun q _ => hA_meas q)
    have hU_ge_real : (1 / 160 : ℝ) ≤ (volume (⋃ q ∈ I, A q)).toReal := by
      have hsq : ((1 / 4 : ℝ) * S) ^ 2 ≤ (∑ q ∈ I, (volume (A q)).toReal) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfirst 2
      have hmul : (volume (⋃ q ∈ I, A q)).toReal * (∑ q ∈ I, ∑ r ∈ I, (volume (A q ∩ A r)).toReal) ≤
          (volume (⋃ q ∈ I, A q)).toReal * (10 * S ^ 2) :=
        mul_le_mul_of_nonneg_left hsecond ENNReal.toReal_nonneg
      have hcomb : (1 / 16 : ℝ) * S ^ 2 ≤ (volume (⋃ q ∈ I, A q)).toReal * (10 * S ^ 2) := by
        linarith
      have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
      nlinarith
    calc ENNReal.ofReal (1 / 160 : ℝ)
        ≤ ENNReal.ofReal (volume (⋃ q ∈ I, A q)).toReal := ENNReal.ofReal_le_ofReal hU_ge_real
      _ = volume (⋃ q ∈ I, A q) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ volume (T M) := measure_mono hI_sub
  -- Pass to decreasing intersection
  have hvol_ge : ENNReal.ofReal (1 / 160 : ℝ) ≤ volume (addWellApproximable UnitAddCircle δ) := by
    rw [hlim_eq, hT_anti.measure_iInter
      (fun M => (hT_meas M).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hT_ge
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hvol_ge

private lemma khintchine_main : OMA.R_mo_508456_R1.H1 := by
  intro ψ hpos hanti hdiv
  let ψ' : ℕ → ℝ := fun n => min (ψ n) (1 / 4 : ℝ)
  have hψ'_pos : ∀ n, 0 < ψ' n := fun n => lt_min (hpos n) (by norm_num)
  have hψ'_le_quarter : ∀ n, ψ' n ≤ 1 / 4 := fun n => min_le_right _ _
  have hψ'_le_ψ : ∀ n, ψ' n ≤ ψ n := fun n => min_le_left _ _
  have hψ'_anti : Antitone ψ' := fun a b hab => min_le_min_right _ (hanti hab)
  have hψ'_div : ¬ Summable ψ' := not_summable_min_quarter hdiv
  let δ : ℕ → ℝ := fun n => ψ' n / n
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by
      dsimp only [δ]; exact div_nonneg (hψ'_pos n).le (Nat.cast_nonneg n)) ?_
      ((tendsto_const_nhds (x := (1 / 4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (hψ'_le_quarter n) (Nat.cast_nonneg n)
  -- Apply Gallagher's 0-1 law on UnitAddCircle
  have hae_circle : ∀ᵐ x : UnitAddCircle ∂volume, x ∈ addWellApproximable UnitAddCircle δ := by
    rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := (1 : ℝ)) δ hδ_tendsto with hnull | hfull
    · exfalso
      have h0 : volume (addWellApproximable UnitAddCircle δ) = 0 := by
        simpa [ae_iff] using hnull
      have hpos_v := volume_addWellApproximable_pos hψ'_pos hψ'_le_quarter hψ'_anti hψ'_div
      rw [h0] at hpos_v
      exact lt_irrefl 0 hpos_v
    · exact hfull
  -- Lift ae membership from UnitAddCircle to ℝ via covering intervals (k, k+1]
  have hae_real : ∀ᵐ α : ℝ ∂volume, (α : UnitAddCircle) ∈ addWellApproximable UnitAddCircle δ := by
    have hbad_null : ∀ k : ℤ,
        volume ({α : ℝ | (α : UnitAddCircle) ∉ addWellApproximable UnitAddCircle δ} ∩
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) = 0 := by
      intro k
      have hmp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) (k : ℝ)
      have hae_k := hmp.quasiMeasurePreserving.ae hae_circle
      rw [ae_iff] at hae_k
      simpa [Measure.restrict_apply'] using hae_k
    have hcover : {α : ℝ | (α : UnitAddCircle) ∉ addWellApproximable UnitAddCircle δ} ⊆
        ⋃ k : ℤ, ({α : ℝ | (α : UnitAddCircle) ∉ addWellApproximable UnitAddCircle δ} ∩
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
      intro α hα
      refine mem_iUnion.mpr ⟨⌈α⌉ - 1, hα, ?_⟩
      refine ⟨?_, ?_⟩
      · have h1 := Int.ceil_lt_add_one α
        push_cast
        linarith
      · have h2 := Int.le_ceil α
        push_cast
        linarith
    rw [ae_iff]
    exact measure_mono_null hcover (measure_iUnion_null hbad_null)
  filter_upwards [hae_real] with α hα
  rw [UnitAddCircle.mem_addWellApproximable_iff] at hα
  intro start
  obtain ⟨q, hq_mem, hq_ge⟩ := hα.exists_gt start
  rcases hq_mem with ⟨m, hm_lt, _, hdist⟩
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le m) hm_lt
  have hq_pos_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hnorm : ‖(((α - (m : ℝ) / q : ℝ) : UnitAddCircle))‖ < ψ' q / q := by
    simpa [QuotientAddGroup.mk_sub, δ] using hdist
  rw [UnitAddCircle.norm_eq] at hnorm
  set k : ℤ := round (α - (m : ℝ) / q)
  refine ⟨q, hq_ge.le, (m : ℤ) + (q : ℤ) * k, ?_⟩
  have hid : (q : ℝ) * α - (((m : ℤ) + (q : ℤ) * k : ℤ) : ℝ) =
      (q : ℝ) * (α - (m : ℝ) / q - (k : ℝ)) := by
    push_cast
    field_simp [hq_pos_r.ne']
    ring
  rw [hid, abs_mul, abs_of_pos hq_pos_r]
  have hlt := mul_lt_mul_of_pos_left hnorm hq_pos_r
  rw [mul_div_cancel₀ _ hq_pos_r.ne'] at hlt
  exact lt_of_lt_of_le hlt (hψ'_le_ψ q)

end KhintchineR1H1

theorem OMA.solution : OMA.R_mo_508456_R1.H1 := KhintchineR1H1.khintchine_main
