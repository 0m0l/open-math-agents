-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«234»
import Mathlib

/-!
# New reduction of Erdos234: analytic prime-pair/small-gap hypotheses to the density target

Credit: the H2-window splitting definitions follow `OMA.R_Erdos234_erdos_234_R1_H2_R1`
(merged reduction `reductions/Erdos234.erdos_234.R1.H2.R1.lean` by @EN1AK) and the
rational-sandwich synthesis follows the idea of merged step
`proofs/Erdos234.erdos_234.R1.H1.lean`; the Lean below is written anew in this file.

The two hypotheses are quantitative analytic statements independent of the
existence of the limiting prime-gap density: rational-threshold Cauchy convergence
(H1), and an additive-error interval prime-pair bound together with the cumulative
small-gap upper density bound (H2).  The file proves H1 -> H2 -> Erdos234.
-/

namespace OMA.R_Erdos234_erdos_234_R2

open Real Set Filter Topology
open scoped NNReal Classical

/-!
# Erdős 234: strip prime-pair bound implies the H2 window bound

Standalone fresh adapter (no edits to shared repository files).  It isolates the
combinatorial injection from normalized prime-gap windows into prime pairs in a
strip, and shows that a suitable interval growth bound for prime-pair counts
implies the H2 small-window bound needed in the reduction of Erdős 234.

Elementary helper identities (`partialDensity` card form and the Chebyshev
`nth Nat.Prime N` scale bound) follow the standard Mathlib/formal-conjectures
arguments; the strip-window adapter and the uniform additive-error interval
hypothesis are the fresh content of this file.
-/

noncomputable section

open Real Set Filter
open scoped NNReal Topology BigOperators Classical


/- ## Definitions -/

/-- Number of prime pairs `(m, m + h)` with `1 ≤ m ≤ X`. -/
private def pairCount (X h : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + h))).card

/-- Eventual small-window bound for the normalized consecutive prime gaps. -/
private def H2Window : Prop :=
  ∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ,
    ∀ N : ℕ, N0 ≤ N →
      ({n : ℕ | primeGap n / Real.log n < (c : ℝ) + (1 : ℝ) / (m : ℝ)}.partialDensity
          Set.univ N) -
        ({n : ℕ | primeGap n / Real.log n <
            max 0 ((c : ℝ) - (1 : ℝ) / (m : ℝ))}.partialDensity Set.univ N) ≤
        (1 : ℝ) / (k : ℝ)

/-- Cumulative upper-density bound for normalized gaps below a threshold. -/
private def CumulativeSmallGapBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ≥0, ∀ᶠ N : ℕ in Filter.atTop,
    ({n : ℕ | primeGap n / Real.log n < (c : ℝ)}.partialDensity Set.univ N) ≤
      min 1 (C * (c : ℝ))

/-- Uniform strip growth bound for prime-pair counts, with an additive error
term that absorbs the divisor-sum remainder in the Selberg-sieve estimate. -/
private def IntervalPairSieveBound (C : ℝ) : Prop :=
  ∃ X0 : ℕ, ∀ X A H : ℕ, X0 ≤ X → 2 ≤ X → A ≤ H →
    H ≤ Nat.floor ((Real.log (X : ℝ)) ^ 2) →
      ((∑ h ∈ Finset.Icc (A + 1) H, pairCount X h : ℕ) : ℝ) ≤
        C * (X : ℝ) * ((H - A : ℕ) : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C * (X : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 6 /
            (Real.log (X : ℝ)) ^ 2

/- ## Elementary prime-gap identities -/

lemma one_le_primeGap (n : ℕ) : 1 ≤ primeGap n := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)
  unfold primeGap
  omega

lemma nth_prime_add_gap (n : ℕ) :
    Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)
  unfold primeGap
  omega

lemma primeGap_le_two_of_lt_two {n : ℕ} (hn : n < 2) : primeGap n ≤ 2 := by
  interval_cases n <;> simp [primeGap]

lemma gap_div_log_nonneg (n : ℕ) :
    0 ≤ (primeGap n : ℝ) / Real.log (n : ℝ) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hn2 : 2 ≤ n := hn
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    exact div_nonneg (Nat.cast_nonneg _) hlog

lemma log_natCast_le_log_natCast_of_lt {n N : ℕ} (hn : n < N) :
    Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn)))
  · exact Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hn.le)

/-- Chebyshev's lower bound puts the `N`-th prime on scale `N log N`.
Standard helper via `Chebyshev.pi_ge'` (same argument as the recovered reduction). -/
lemma eventually_nth_prime_le :
    ∀ᶠ N : ℕ in Filter.atTop,
      Nat.nth Nat.Prime N ≤ Nat.floor (64 * (N : ℝ) * Real.log N) + 1 := by
  filter_upwards [eventually_ge_atTop 64] with N hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog64 : (4 : ℝ) < Real.log 64 := by
    have heq : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [heq]
    nlinarith [Real.log_two_gt_d9]
  have hlg : (4 : ℝ) < Real.log N :=
    hlog64.trans_le (Real.log_le_log (by norm_num) hN64)
  have hlogN0 : (0 : ℝ) < Real.log N := by linarith
  let t : ℝ := 64 * (N : ℝ) * Real.log N
  have ht : (64 : ℝ) < t := by
    dsimp [t]
    nlinarith [mul_pos hNpos hlogN0]
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hlogt : Real.log t ≤ 3 * Real.log N := by
    have h64 : (0 : ℝ) < (64 : ℝ) * N := by positivity
    have hlogsplit : Real.log t = Real.log 64 + Real.log N + Real.log (Real.log N) := by
      dsimp [t]
      rw [show (64 : ℝ) * N * Real.log N = (64 * N) * Real.log N by ring,
        Real.log_mul h64.ne' hlogN0.ne', Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) hNpos.ne']
    have h64le : Real.log (64 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN64
    have hloglog : Real.log (Real.log N) ≤ Real.log N :=
      Real.log_le_self hlogN0.le
    rw [hlogsplit]
    linarith
  have hlogt_pos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
  have hlogt2 : Real.log (t + 2) ≤ 2 * Real.log t := by
    have h2t : t + 2 ≤ 2 * t := by linarith
    have hlogle : Real.log (t + 2) ≤ Real.log (2 * t) :=
      Real.log_le_log (by positivity) h2t
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) htpos.ne'] at hlogle
    have h2le : Real.log (2 : ℝ) ≤ Real.log t :=
      Real.log_le_log (by norm_num) ht2
    linarith
  have hnum : 3 * (N : ℝ) * Real.log N <
      (t - 1) * Real.log 2 - Real.log (t + 2) := by
    have ht_half : t / 2 ≤ t - 1 := by linarith
    have hmul : (t / 2) * Real.log 2 ≤ (t - 1) * Real.log 2 := by
      exact mul_le_mul_of_nonneg_right ht_half (Real.log_pos (by norm_num)).le
    have hlogt6 : 2 * Real.log t ≤ 6 * Real.log N := by linarith
    have ht_eval : t / 2 * Real.log 2 = 32 * (N : ℝ) * Real.log N * Real.log 2 := by
      dsimp [t]
      ring
    have hfactor : 3 * (N : ℝ) < 32 * (N : ℝ) * Real.log 2 - 6 := by
      nlinarith [Real.log_two_gt_d9]
    have hmulN := mul_le_mul_of_nonneg_right hfactor.le hlogN0.le
    nlinarith
  have hratio : (N : ℝ) < ((t - 1) * Real.log 2 - Real.log (t + 2)) / Real.log t := by
    rw [lt_div_iff₀ hlogt_pos]
    have hmul3 := mul_le_mul_of_nonneg_right hlogt (show (0 : ℝ) ≤ N by positivity)
    nlinarith
  have hcheb := Chebyshev.pi_ge' (x := t) (by linarith : (1 : ℝ) < t)
  have hpi_real : (N : ℝ) < (Nat.primeCounting ⌊t⌋₊ : ℝ) := hratio.trans_le hcheb
  have hpi : N < Nat.primeCounting ⌊t⌋₊ := by exact_mod_cast hpi_real
  have hcount : N < Nat.count Nat.Prime (⌊t⌋₊ + 1) := by
    simpa only [Nat.primeCounting, Nat.primeCounting'] using hpi
  have hnth := Nat.nth_lt_of_lt_count hcount
  change Nat.nth Nat.Prime N ≤ ⌊t⌋₊ + 1
  omega

/- ## Density-card identities -/

lemma partialDensity_eq_card_div (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
  classical
  have hcard : ((S ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n => n ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  simp only [Set.inter_univ] at hcard
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hcard,
    Set.ncard_Iio_nat]

lemma partialDensity_sub_eq_card_window
    {lower upper : ℝ} (hl : lower ≤ upper) (N : ℕ) :
    ({n : ℕ | primeGap n / Real.log n < upper}.partialDensity Set.univ N) -
      ({n : ℕ | primeGap n / Real.log n < lower}.partialDensity Set.univ N) =
      (((Finset.range N).filter
        (fun n => lower ≤ primeGap n / Real.log n ∧
          primeGap n / Real.log n < upper)).card : ℝ) / (N : ℝ) := by
  classical
  let s := Finset.range N
  let P : ℕ → Prop := fun n => primeGap n / Real.log n < upper
  let Q : ℕ → Prop := fun n => primeGap n / Real.log n < lower
  let W : ℕ → Prop := fun n =>
    lower ≤ primeGap n / Real.log n ∧ primeGap n / Real.log n < upper
  have hset : s.filter P = s.filter Q ∪ s.filter W := by
    ext n
    simp only [s, P, Q, W, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hP⟩
      by_cases hQ : primeGap n / Real.log n < lower
      · exact Or.inl ⟨hn, hQ⟩
      · exact Or.inr ⟨hn, le_of_not_gt hQ, hP⟩
    · rintro (⟨hn, hQ⟩ | ⟨hn, _, hP⟩)
      · exact ⟨hn, lt_of_lt_of_le hQ hl⟩
      · exact ⟨hn, hP⟩
  have hdisj : Disjoint (s.filter Q) (s.filter W) := by
    rw [Finset.disjoint_left]
    intro n hnQ hnW
    simp only [s, Q, W, Finset.mem_filter] at hnQ hnW
    linarith
  have hcard : (s.filter P).card = (s.filter Q).card + (s.filter W).card := by
    rw [hset, Finset.card_union_of_disjoint hdisj]
  rw [partialDensity_eq_card_div, partialDensity_eq_card_div]
  have hcast : ((s.filter P).card : ℝ) =
      ((s.filter Q).card : ℝ) + ((s.filter W).card : ℝ) := by
    exact_mod_cast hcard
  change ((s.filter P).card : ℝ) / (N : ℝ) -
      ((s.filter Q).card : ℝ) / (N : ℝ) = ((s.filter W).card : ℝ) / (N : ℝ)
  rw [hcast]
  ring

lemma card_filter_le_split
    (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℝ)
    [DecidablePred (fun n : ℕ => (n : ℝ) ≤ x)] :
    (s.filter P).card ≤
      (s.filter (fun n => P n ∧ (n : ℝ) ≤ x)).card +
        (s.filter (fun n => P n ∧ x < (n : ℝ))).card := by
  classical
  let A := (s.filter P).filter (fun n : ℕ => (n : ℝ) ≤ x)
  let B := (s.filter P).filter (fun n : ℕ => ¬ ((n : ℝ) ≤ x))
  have hcover : s.filter P = A ∪ B := by
    have := Finset.filter_union_filter_not_eq (s := s.filter P) (p := fun n : ℕ => (n : ℝ) ≤ x)
    simpa [A, B] using this.symm
  have hcard := Finset.card_union_le A B
  have hA : A.card = (s.filter (fun n => P n ∧ (n : ℝ) ≤ x)).card := by
    dsimp [A]
    rw [Finset.filter_filter]
  have hB : B.card = (s.filter (fun n => P n ∧ x < (n : ℝ))).card := by
    dsimp [B]
    rw [Finset.filter_filter]
    congr 1
    ext n
    simp only [not_le]
  calc (s.filter P).card = (A ∪ B).card := by rw [← hcover]
    _ ≤ A.card + B.card := hcard
    _ = _ := by rw [hA, hB]

lemma window_card_le_pair_sum
    {lower upper : ℝ} {N M A H : ℕ}
    (hlower : 0 < lower) (hupper : 0 < upper) (_hlu : lower ≤ upper)
    (hA : A = Nat.floor (lower * (Real.log (N : ℝ) - Real.log (M : ℝ))))
    (hH : H = Nat.floor (upper * Real.log (N : ℝ)))
    (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ (N : ℝ)) :
    (((Finset.range N).filter
        (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
          lower ≤ (primeGap n : ℝ) / Real.log (n : ℝ) ∧
          (primeGap n : ℝ) / Real.log (n : ℝ) < upper)).card : ℝ) ≤
      ∑ h ∈ Finset.Icc (A + 1) H,
        (pairCount (Nat.nth Nat.Prime N) h : ℝ) := by
  classical
  let X := Nat.nth Nat.Prime N
  let B : Finset ℕ := (Finset.range N).filter
    (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
      lower ≤ (primeGap n : ℝ) / Real.log (n : ℝ) ∧
      (primeGap n : ℝ) / Real.log (n : ℝ) < upper)
  let P : ℕ → Finset ℕ := fun h =>
    (Finset.Icc 1 X).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + h))
  let S : Finset (Sigma fun _ : ℕ => ℕ) := (Finset.Icc (A + 1) H).sigma P
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hMpos hMN
  have hNM_ge_one : (1 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    simpa using hMN
  have hNMpos : (0 : ℝ) < (N : ℝ) / (M : ℝ) := lt_of_lt_of_le (by norm_num) hNM_ge_one
  have hgap_mem : ∀ n ∈ B, primeGap n ∈ Finset.Icc (A + 1) H := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    have hnN : n < N := Finset.mem_range.1 hn'.1
    obtain ⟨hT, hl, hu⟩ := hn'.2
    have hn_real_gt_one : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hNM_ge_one hT
    have hn2 : 2 ≤ n := by
      have : (1 : ℕ) < n := by exact_mod_cast hn_real_gt_one
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn_real_gt_one
    have hlogNM_lt : Real.log ((N : ℝ) / (M : ℝ)) < Real.log (n : ℝ) :=
      Real.log_lt_log hNMpos hT
    have hlogNM_eq : Real.log ((N : ℝ) / (M : ℝ)) =
        Real.log (N : ℝ) - Real.log (M : ℝ) := by
      rw [Real.log_div hNpos.ne' hMpos.ne']
    have hx_lt_gap : lower * (Real.log (N : ℝ) - Real.log (M : ℝ)) <
        (primeGap n : ℝ) := by
      have hle_gap : lower * Real.log (n : ℝ) ≤ (primeGap n : ℝ) :=
        (le_div_iff₀ hlogpos).1 hl
      have hmul_lt : lower * Real.log ((N : ℝ) / (M : ℝ)) <
          lower * Real.log (n : ℝ) :=
        mul_lt_mul_of_pos_left hlogNM_lt hlower
      rw [hlogNM_eq] at hmul_lt
      linarith
    have hlogNM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hMpos hMN
    have hx_nonneg : (0 : ℝ) ≤ lower * (Real.log (N : ℝ) - Real.log (M : ℝ)) :=
      mul_nonneg hlower.le (sub_nonneg.mpr hlogNM_le)
    have hA_le_x : (A : ℝ) ≤ lower * (Real.log (N : ℝ) - Real.log (M : ℝ)) := by
      rw [hA]
      exact Nat.floor_le hx_nonneg
    have hA_lt_gap : A < primeGap n := by
      have hreal : (A : ℝ) < (primeGap n : ℝ) := lt_of_le_of_lt hA_le_x hx_lt_gap
      exact_mod_cast hreal
    have hlog_le_N : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      log_natCast_le_log_natCast_of_lt hnN
    have hgap_lt_Hreal : (primeGap n : ℝ) < upper * Real.log (N : ℝ) := by
      have hgap_lt : (primeGap n : ℝ) < upper * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlogpos).1 hu
      have hmul_le : upper * Real.log (n : ℝ) ≤ upper * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le_N hupper.le
      linarith
    have hH_le : primeGap n ≤ H := by
      rw [hH]
      exact Nat.le_floor (le_of_lt hgap_lt_Hreal)
    exact Finset.mem_Icc.2 ⟨by omega, hH_le⟩
  have hmaps : ∀ n ∈ B,
      (Sigma.mk (primeGap n) (Nat.nth Nat.Prime n) : Sigma fun _ : ℕ => ℕ) ∈ S := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    have hnN : n < N := Finset.mem_range.1 hn'.1
    have hmono : Nat.nth Nat.Prime n ≤ X :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_of_lt hnN)
    have hgap := hgap_mem n hn
    rw [Finset.mem_sigma]
    refine ⟨hgap, ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hmono⟩, Nat.prime_nth_prime n, ?_⟩
    · exact (Nat.prime_nth_prime n).one_le
    · rw [nth_prime_add_gap n]
      exact Nat.prime_nth_prime (n + 1)
  have hinj : Set.InjOn
      (fun n : ℕ => (Sigma.mk (primeGap n) (Nat.nth Nat.Prime n) : Sigma fun _ : ℕ => ℕ)) B := by
    intro a _ b _ hab
    have hp : Nat.nth Nat.Prime a = Nat.nth Nat.Prime b :=
      congrArg (fun z : Sigma fun _ : ℕ => ℕ => z.2) hab
    exact (Nat.nth_injective Nat.infinite_setOfPred_prime) hp
  have hcard : B.card ≤ S.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hS : S.card = ∑ h ∈ Finset.Icc (A + 1) H, (pairCount X h) := by
    dsimp [S, P, pairCount, X]
    rw [Finset.card_sigma]
  have hreal : (B.card : ℝ) ≤ (∑ h ∈ Finset.Icc (A + 1) H, pairCount X h : ℕ) := by
    exact_mod_cast (by simpa [hS] using hcard)
  simpa [B, X] using hreal

lemma log_pow_six_div_le {L : ℝ} (hL : 1 ≤ L) :
    (Real.log L) ^ 6 / L ≤ (12 : ℝ) ^ 6 / Real.sqrt L := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hLnonneg : 0 ≤ L := hLpos.le
  let u : ℝ := L ^ (1 / 12 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hLpos _
  have hu_one : 1 ≤ u := Real.one_le_rpow hL (by norm_num)
  have hlogL_eq : Real.log L = 12 * Real.log u := by
    dsimp [u]
    rw [Real.log_rpow hLpos]
    field_simp
  have hlogu_le : Real.log u ≤ u := by
    have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogL_le : Real.log L ≤ 12 * u := by
    rw [hlogL_eq]
    nlinarith
  have hu6_eq : u ^ 6 = Real.sqrt L := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLnonneg]
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hpow_le : (Real.log L) ^ 6 ≤ (12 : ℝ) ^ 6 * u ^ 6 := by
    have h := pow_le_pow_left₀ hlogL_nonneg hlogL_le 6
    calc (Real.log L) ^ 6 ≤ (12 * u) ^ 6 := h
      _ = (12 : ℝ) ^ 6 * u ^ 6 := by ring
  have hmul : (Real.log L) ^ 6 * Real.sqrt L ≤ (12 : ℝ) ^ 6 * L := by
    have h := mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg L)
    calc (Real.log L) ^ 6 * Real.sqrt L
        ≤ ((12 : ℝ) ^ 6 * u ^ 6) * Real.sqrt L := h
      _ = (12 : ℝ) ^ 6 * (Real.sqrt L * Real.sqrt L) := by
        rw [hu6_eq]
        ring
      _ = (12 : ℝ) ^ 6 * L := by rw [Real.mul_self_sqrt hLnonneg]
  rw [div_le_div_iff₀ hLpos (Real.sqrt_pos.mpr hLpos)]
  exact hmul

lemma partialDensity_neg_threshold_zero (N : ℕ) :
    ({n : ℕ | primeGap n / Real.log (n : ℝ) < 0}.partialDensity Set.univ N) = 0 := by
  have hset : {n : ℕ | primeGap n / Real.log (n : ℝ) < 0} = (∅ : Set ℕ) := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro n hn
    exact (not_lt_of_ge (gap_div_log_nonneg n)) hn
  rw [hset]
  simp [Set.partialDensity]

set_option maxHeartbeats 1200000 in
/-- Main adapter: the additive-error interval prime-pair bound together with the
cumulative small-gap density bound implies the H2 window bound. -/
theorem intervalPairSieveBound_implies_H2Window
    {C : ℝ} (hC : 0 < C) (hstrip : IntervalPairSieveBound C)
    (hcum : CumulativeSmallGapBound) : H2Window := by
  obtain ⟨Cc, hCc, hcum_bound⟩ := hcum
  obtain ⟨X0, hstrip_bound⟩ := hstrip
  intro c k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hc0 : (c : ℝ) = 0
  · -- c = 0: use the cumulative small-gap bound at threshold 1/m
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (Cc * (k : ℝ))
    have hCck_pos : (0 : ℝ) < Cc * (k : ℝ) := mul_pos hCc hkpos
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : 1 ≤ m := by
      have : (0 : ℕ) < m := by exact_mod_cast hm_real_pos
      omega
    have hCm : Cc * (1 / (m : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ hm_real_pos hkpos]
      nlinarith
    let c1 : ℝ≥0 := ⟨1 / (m : ℝ), by positivity⟩
    have hc1_coe : (c1 : ℝ) = 1 / (m : ℝ) := rfl
    have hEv := hcum_bound c1
    have hNev : ∀ᶠ N : ℕ in Filter.atTop,
        ({n : ℕ | primeGap n / Real.log (n : ℝ) < (0 : ℝ) + 1 / (m : ℝ)}.partialDensity
            Set.univ N) -
          ({n : ℕ | primeGap n / Real.log (n : ℝ) <
              max 0 ((0 : ℝ) - 1 / (m : ℝ))}.partialDensity Set.univ N) ≤
          (1 : ℝ) / (k : ℝ) := by
      filter_upwards [hEv] with N hN
      have hmax0 : max 0 ((0 : ℝ) - 1 / (m : ℝ)) = 0 := by
        rw [max_eq_left]
        have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
        linarith
      rw [hmax0, partialDensity_neg_threshold_zero, sub_zero]
      have hUpper : ({n : ℕ | primeGap n / Real.log (n : ℝ) <
          (0 : ℝ) + 1 / (m : ℝ)}.partialDensity Set.univ N) =
          ({n : ℕ | primeGap n / Real.log (n : ℝ) < (c1 : ℝ)}.partialDensity Set.univ N) := by
        simp [hc1_coe]
      rw [hUpper]
      have hle1 : ({n : ℕ | primeGap n / Real.log (n : ℝ) < (c1 : ℝ)}.partialDensity
          Set.univ N) ≤ Cc * (c1 : ℝ) :=
        le_trans hN (min_le_right _ _)
      rw [hc1_coe] at hle1 ⊢
      exact le_trans hle1 hCm
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hNev
    refine ⟨m, hm1, N0, ?_⟩
    intro N hN
    have hN0' := hN0 N hN
    simpa [hc0] using hN0'
  · -- c > 0
    have hcpos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_ne c.coe_nonneg (Ne.symm hc0)
    let M : ℕ := 4 * k
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM4k : (M : ℝ) = 4 * (k : ℝ) := by dsimp [M]; push_cast; ring
    have hBsmall_pos : (0 : ℝ) < 2 / (c : ℝ) := by positivity
    have hBmain_pos : (0 : ℝ) < 780 * C * (k : ℝ) := by positivity
    let B : ℝ := max (2 / (c : ℝ)) (780 * C * (k : ℝ))
    obtain ⟨m, hm_gt⟩ := exists_nat_gt B
    have hm_gt_small : 2 / (c : ℝ) < (m : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hm_gt
    have hm_gt_main : 780 * C * (k : ℝ) < (m : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hm_gt
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := lt_trans hBsmall_pos hm_gt_small
    have hm1 : 1 ≤ m := by
      have : (0 : ℕ) < m := by exact_mod_cast hm_real_pos
      omega
    let δ : ℝ := 1 / (m : ℝ)
    have hδpos : (0 : ℝ) < δ := by dsimp [δ]; positivity
    have hδ_lt_half : δ < (c : ℝ) / 2 := by
      dsimp [δ]
      rw [div_lt_div_iff₀ hm_real_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 < (c : ℝ) * (m : ℝ) := by
        have := (div_lt_iff₀ hcpos).1 hm_gt_small
        simpa [mul_comm] using this
      linarith
    have hδ_lt_c : δ < (c : ℝ) := by linarith
    let lower : ℝ := (c : ℝ) - δ
    let upper : ℝ := (c : ℝ) + δ
    have hlower_pos : (0 : ℝ) < lower := by dsimp [lower]; linarith
    have hupper_pos : (0 : ℝ) < upper := by dsimp [upper]; positivity
    have hlu : lower ≤ upper := by dsimp [lower, upper]; linarith
    have hmain_coef : 195 * C * δ ≤ (1 : ℝ) / (4 * (k : ℝ)) := by
      have hmden_pos : (0 : ℝ) < 780 * C * (k : ℝ) := hBmain_pos
      have hδ_lt : δ < 1 / (780 * C * (k : ℝ)) := by
        dsimp [δ]
        exact one_div_lt_one_div_of_lt hmden_pos hm_gt_main
      have hmul := mul_lt_mul_of_pos_left hδ_lt (by positivity : (0 : ℝ) < 195 * C)
      have hcalc : 195 * C * (1 / (780 * C * (k : ℝ))) = (1 : ℝ) / (4 * (k : ℝ)) := by
        field_simp
        ring
      rw [hcalc] at hmul
      exact le_of_lt hmul
    let E : ℝ := 65 * C * 64 * (12 : ℝ) ^ 6 * (4 * (k : ℝ))
    have hEpos : (0 : ℝ) < E := by dsimp [E]; positivity
    have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hEv : ∀ᶠ N : ℕ in Filter.atTop,
        ({n : ℕ | primeGap n / Real.log (n : ℝ) < (c : ℝ) + (1 : ℝ) / (m : ℝ)}.partialDensity
            Set.univ N) -
          ({n : ℕ | primeGap n / Real.log (n : ℝ) <
              max 0 ((c : ℝ) - (1 : ℝ) / (m : ℝ))}.partialDensity Set.univ N) ≤
          (1 : ℝ) / (k : ℝ) := by
      filter_upwards [eventually_nth_prime_le,
        hlogtop.eventually_ge_atTop 64,
        hlogtop.eventually_ge_atTop upper,
        hlogtop.eventually_ge_atTop (Real.log (M : ℝ) + 1),
        hlogtop.eventually_ge_atTop ((lower * Real.log (M : ℝ) + 1) / δ),
        hlogtop.eventually_ge_atTop (E ^ 2),
        eventually_ge_atTop X0,
        eventually_ge_atTop M] with N hnth hL64 hLupper hLlogM hLwidth hLerr hNX0 hNM
      have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hMpos hMN_real
      let L : ℝ := Real.log (N : ℝ)
      have hLpos : (0 : ℝ) < L := by dsimp [L]; linarith
      have hLge1 : (1 : ℝ) ≤ L := by linarith
      have hlogLpos : (0 : ℝ) < Real.log L := Real.log_pos (by linarith)
      let X : ℕ := Nat.nth Nat.Prime N
      let LX : ℝ := Real.log (X : ℝ)
      have hXmono : N ≤ X := by
        have := Nat.add_two_le_nth_prime N
        dsimp [X]
        omega
      have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXmono
      have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le hNpos hNX
      have hX2 : 2 ≤ X := by
        have : N + 2 ≤ X := Nat.add_two_le_nth_prime N
        omega
      have hXreal : (X : ℝ) ≤ 65 * (N : ℝ) * L := by
        have hnth' : X ≤ Nat.floor (64 * (N : ℝ) * Real.log (N : ℝ)) + 1 := hnth
        have hcast : (X : ℝ) ≤
            ((Nat.floor (64 * (N : ℝ) * Real.log (N : ℝ)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnth'
        have hfloor : ((Nat.floor (64 * (N : ℝ) * Real.log (N : ℝ)) : ℕ) : ℝ) ≤
            64 * (N : ℝ) * L := by
          have h := Nat.floor_le (a := 64 * (N : ℝ) * Real.log (N : ℝ))
            (by positivity)
          simpa [L] using h
        push_cast at hcast
        nlinarith [hcast, hfloor, hNpos, hLpos]
      have hLX_ge_L : L ≤ LX := by
        dsimp [LX]
        exact Real.log_le_log hNpos hNX
      have hLXpos : (0 : ℝ) < LX := lt_of_lt_of_le hLpos hLX_ge_L
      have hlogLXpos : (0 : ℝ) < Real.log LX := Real.log_pos (by linarith)
      have hLX_le_3L : LX ≤ 3 * L := by
        have hXreal_log : Real.log (X : ℝ) ≤ Real.log (65 * (N : ℝ) * L) :=
          Real.log_le_log hXpos hXreal
        have hlogprod : Real.log (65 * (N : ℝ) * L) =
            Real.log 65 + L + Real.log L := by
          rw [show 65 * (N : ℝ) * L = (65 * (N : ℝ)) * L by ring,
            Real.log_mul (by positivity : (65 * (N : ℝ)) ≠ 0) hLpos.ne',
            Real.log_mul (by norm_num : (65 : ℝ) ≠ 0) hNpos.ne']
        have hlog65_le : Real.log 65 ≤ L := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 65 by norm_num)
          linarith
        have hlogL_le : Real.log L ≤ L := Real.log_le_self hLpos.le
        dsimp [LX]
        linarith
      have hlogLX_le : Real.log LX ≤ 2 * Real.log L := by
        have hmono := Real.log_le_log hLXpos (by linarith : LX ≤ 3 * L)
        have h3 : Real.log (3 : ℝ) ≤ Real.log L :=
          Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ L)
        have hsplit : Real.log (3 * L) = Real.log 3 + Real.log L :=
          Real.log_mul (by norm_num) hLpos.ne'
        rw [hsplit] at hmono
        linarith
      let A : ℕ := Nat.floor (lower * (L - Real.log (M : ℝ)))
      let H : ℕ := Nat.floor (upper * L)
      have hlogM_nonneg : (0 : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      have hA_le_H : A ≤ H := by
        dsimp [A, H]
        apply Nat.floor_le_floor
        have h1 : lower * (L - Real.log (M : ℝ)) ≤ lower * L :=
          mul_le_mul_of_nonneg_left (by linarith) hlower_pos.le
        have h2 : lower * L ≤ upper * L :=
          mul_le_mul_of_nonneg_right hlu hLpos.le
        linarith
      have hH_le_logX_sq : H ≤ Nat.floor (LX ^ 2) := by
        dsimp [H]
        apply Nat.floor_le_floor
        have hHreal : upper * L ≤ L * L :=
          mul_le_mul_of_nonneg_right hLupper hLpos.le
        have hLsq : L * L ≤ LX ^ 2 := by
          have h := mul_le_mul hLX_ge_L hLX_ge_L hLpos.le (le_trans hLpos.le hLX_ge_L)
          simpa [sq] using h
        linarith
      have hHA_bound : ((H - A : ℕ) : ℝ) ≤ 3 * δ * L := by
        have hsub_eq : ((H - A : ℕ) : ℝ) = (H : ℝ) - (A : ℝ) := by
          rw [Nat.cast_sub hA_le_H]
        have hHreal_le : (H : ℝ) ≤ upper * L := by
          dsimp [H]
          exact Nat.floor_le (by positivity)
        have hAreal_gt : lower * (L - Real.log (M : ℝ)) - 1 < (A : ℝ) := by
          dsimp [A]
          have := Nat.lt_floor_add_one (lower * (L - Real.log (M : ℝ)))
          linarith
        have hwidth_eq : upper * L - (lower * (L - Real.log (M : ℝ)) - 1) =
            2 * δ * L + lower * Real.log (M : ℝ) + 1 := by
          dsimp [upper, lower]
          ring
        have hwidth_le : lower * Real.log (M : ℝ) + 1 ≤ δ * L := by
          rw [div_le_iff₀ hδpos] at hLwidth
          simpa [mul_comm] using hLwidth
        rw [hsub_eq]
        linarith
      have hwin_le : (((Finset.range N).filter
          (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
            lower ≤ (primeGap n : ℝ) / Real.log (n : ℝ) ∧
            (primeGap n : ℝ) / Real.log (n : ℝ) < upper)).card : ℝ) ≤
          C * (X : ℝ) * ((H - A : ℕ) : ℝ) / (Real.log (X : ℝ)) ^ 2 +
            C * (X : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 6 /
              (Real.log (X : ℝ)) ^ 2 := by
        have hinj := window_card_le_pair_sum
          (lower := lower) (upper := upper) (N := N) (M := M) (A := A) (H := H)
          hlower_pos hupper_pos hlu rfl rfl hM1 hMN_real
        refine le_trans hinj ?_
        have hstrip_app' := hstrip_bound X A H (le_trans hNX0 hXmono) hX2 hA_le_H hH_le_logX_sq
        simpa [L, LX, X] using hstrip_app'
      have hmain_term : C * (X : ℝ) * ((H - A : ℕ) : ℝ) / LX ^ 2 ≤
          195 * C * δ * (N : ℝ) := by
        have hLX2_ge : L ^ 2 ≤ LX ^ 2 := by
          have hL_nonneg : 0 ≤ L := hLpos.le
          have hLX_nonneg : 0 ≤ LX := hLXpos.le
          nlinarith
        have hL2pos : (0 : ℝ) < L ^ 2 := sq_pos_of_pos hLpos
        have hLX2pos : (0 : ℝ) < LX ^ 2 := sq_pos_of_pos hLXpos
        have hnum_nonneg : 0 ≤ C * (X : ℝ) * ((H - A : ℕ) : ℝ) := by positivity
        have hnum_le : C * (X : ℝ) * ((H - A : ℕ) : ℝ) ≤
            C * (65 * (N : ℝ) * L) * (3 * δ * L) := by
          have h1 : C * (X : ℝ) ≤ C * (65 * (N : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hXreal hC.le
          have h2 := mul_le_mul h1 hHA_bound (Nat.cast_nonneg _) (by positivity)
          simpa [mul_assoc] using h2
        have hdiv_le : C * (X : ℝ) * ((H - A : ℕ) : ℝ) / LX ^ 2 ≤
            C * (X : ℝ) * ((H - A : ℕ) : ℝ) / L ^ 2 := by
          rw [div_le_div_iff₀ hLX2pos hL2pos]
          have := mul_le_mul_of_nonneg_left hLX2_ge hnum_nonneg
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have hdiv_num_le : C * (X : ℝ) * ((H - A : ℕ) : ℝ) / L ^ 2 ≤
            C * (65 * (N : ℝ) * L) * (3 * δ * L) / L ^ 2 := by
          exact div_le_div_of_nonneg_right hnum_le hL2pos.le
        have hcalc : C * (65 * (N : ℝ) * L) * (3 * δ * L) / L ^ 2 =
            195 * C * δ * (N : ℝ) := by
          field_simp [hLpos.ne']
          ring
        rw [hcalc] at hdiv_num_le
        exact hdiv_le.trans hdiv_num_le
      have herr_term : C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2 ≤
          65 * C * 64 * (12 : ℝ) ^ 6 * (N : ℝ) / Real.sqrt L := by
        have hlogpow_le : (Real.log LX) ^ 6 ≤ 64 * (Real.log L) ^ 6 := by
          have h := pow_le_pow_left₀ hlogLXpos.le hlogLX_le 6
          have hcalc2 : (2 * Real.log L) ^ 6 = 64 * (Real.log L) ^ 6 := by ring
          simpa [hcalc2] using h
        have hlogpow_nonneg : 0 ≤ (Real.log LX) ^ 6 := by positivity
        have hnum_le : C * (X : ℝ) * (Real.log LX) ^ 6 ≤
            C * (65 * (N : ℝ) * L) * (64 * (Real.log L) ^ 6) := by
          have h1 : C * (X : ℝ) ≤ C * (65 * (N : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hXreal hC.le
          have h2 := mul_le_mul h1 hlogpow_le hlogpow_nonneg (by positivity)
          simpa [mul_assoc] using h2
        have hLX2_ge : L ^ 2 ≤ LX ^ 2 := by
          have hL_nonneg : 0 ≤ L := hLpos.le
          have hLX_nonneg : 0 ≤ LX := hLXpos.le
          nlinarith
        have hL2pos : (0 : ℝ) < L ^ 2 := sq_pos_of_pos hLpos
        have hLX2pos : (0 : ℝ) < LX ^ 2 := sq_pos_of_pos hLXpos
        have hnum_nonneg : 0 ≤ C * (X : ℝ) * (Real.log LX) ^ 6 := by positivity
        have hdiv_le : C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2 ≤
            C * (X : ℝ) * (Real.log LX) ^ 6 / L ^ 2 := by
          rw [div_le_div_iff₀ hLX2pos hL2pos]
          have := mul_le_mul_of_nonneg_left hLX2_ge hnum_nonneg
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have hdiv_num_le : C * (X : ℝ) * (Real.log LX) ^ 6 / L ^ 2 ≤
            C * (65 * (N : ℝ) * L) * (64 * (Real.log L) ^ 6) / L ^ 2 := by
          exact div_le_div_of_nonneg_right hnum_le hL2pos.le
        have hcalc : C * (65 * (N : ℝ) * L) * (64 * (Real.log L) ^ 6) / L ^ 2 =
            65 * C * 64 * (N : ℝ) * ((Real.log L) ^ 6 / L) := by
          field_simp [hLpos.ne']
        rw [hcalc] at hdiv_num_le
        have hbase := log_pow_six_div_le hLge1
        have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ 65 * C * 64 * (N : ℝ))
        calc C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2
            ≤ 65 * C * 64 * (N : ℝ) * ((Real.log L) ^ 6 / L) :=
              hdiv_le.trans hdiv_num_le
          _ ≤ 65 * C * 64 * (N : ℝ) * ((12 : ℝ) ^ 6 / Real.sqrt L) := hmul
          _ = 65 * C * 64 * (12 : ℝ) ^ 6 * (N : ℝ) / Real.sqrt L := by ring
      have hsqrt_ge : E ≤ Real.sqrt L := by
        rw [Real.le_sqrt hEpos.le hLpos.le]
        exact hLerr
      have herr_bound : 65 * C * 64 * (12 : ℝ) ^ 6 * (N : ℝ) / Real.sqrt L ≤
          (N : ℝ) / (4 * (k : ℝ)) := by
        have hcoef : 65 * C * 64 * (12 : ℝ) ^ 6 / Real.sqrt L ≤
            1 / (4 * (k : ℝ)) := by
          have hsqrt_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.2 hLpos
          rw [div_le_div_iff₀ hsqrt_pos (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
          have hEeq : E = 65 * C * 64 * (12 : ℝ) ^ 6 * (4 * (k : ℝ)) := rfl
          nlinarith [hsqrt_ge, hEpos, hkpos, hC]
        have hmulN := mul_le_mul_of_nonneg_right hcoef hNpos.le
        calc 65 * C * 64 * (12 : ℝ) ^ 6 * (N : ℝ) / Real.sqrt L
            = (65 * C * 64 * (12 : ℝ) ^ 6 / Real.sqrt L) * (N : ℝ) := by ring
          _ ≤ (1 / (4 * (k : ℝ))) * (N : ℝ) := hmulN
          _ = (N : ℝ) / (4 * (k : ℝ)) := by ring
      have hlarge_expr_density : (C * (X : ℝ) * ((H - A : ℕ) : ℝ) / LX ^ 2 +
          C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2) / (N : ℝ) ≤
          (1 : ℝ) / (2 * (k : ℝ)) := by
        have hsum_le : C * (X : ℝ) * ((H - A : ℕ) : ℝ) / LX ^ 2 +
            C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2 ≤
            195 * C * δ * (N : ℝ) + (N : ℝ) / (4 * (k : ℝ)) := by
          linarith [hmain_term, herr_term.trans herr_bound]
        rw [div_le_iff₀ hNpos]
        have h2 : 195 * C * δ * (N : ℝ) ≤ ((1 : ℝ) / (4 * (k : ℝ))) * (N : ℝ) := by
          exact mul_le_mul_of_nonneg_right hmain_coef hNpos.le
        have hsum_le2 : 195 * C * δ * (N : ℝ) + (N : ℝ) / (4 * (k : ℝ)) ≤
            (1 / (2 * (k : ℝ))) * (N : ℝ) := by
          have hk2 : (1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ))) = 1 / (2 * (k : ℝ)) := by
            field_simp
            ring
          calc 195 * C * δ * (N : ℝ) + (N : ℝ) / (4 * (k : ℝ))
              ≤ (1 / (4 * (k : ℝ))) * (N : ℝ) + (N : ℝ) / (4 * (k : ℝ)) := by
                gcongr
            _ = (1 / (2 * (k : ℝ))) * (N : ℝ) := by
                rw [← hk2]
                ring
        exact hsum_le.trans hsum_le2
      let P : ℕ → Prop := fun n => lower ≤ primeGap n / Real.log (n : ℝ) ∧
        primeGap n / Real.log (n : ℝ) < upper
      let smallCard : Finset ℕ := (Finset.range N).filter
        (fun n : ℕ => P n ∧ (n : ℝ) ≤ (N : ℝ) / (M : ℝ))
      let largeCard : Finset ℕ := (Finset.range N).filter
        (fun n : ℕ => P n ∧ (N : ℝ) / (M : ℝ) < (n : ℝ))
      let windowCard : Finset ℕ := (Finset.range N).filter P
      have hsplit_card : windowCard.card ≤ smallCard.card + largeCard.card := by
        have := card_filter_le_split (Finset.range N) P ((N : ℝ) / (M : ℝ))
        simpa [windowCard, smallCard, largeCard] using this
      have hsmall_density : (smallCard.card : ℝ) / (N : ℝ) ≤
          (1 : ℝ) / (2 * (k : ℝ)) := by
        let x : ℝ := (N : ℝ) / (M : ℝ)
        have hsub1 : smallCard ⊆ (Finset.range N).filter
            (fun n : ℕ => (n : ℝ) ≤ x) := by
          intro n hn
          simp only [smallCard, Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, hn.2.2⟩
        have hsub2 : (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≤ x) ⊆
            Finset.range (Nat.floor x + 1) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
          have hnle : n ≤ Nat.floor x := Nat.le_floor hn.2
          omega
        have hcardNat : smallCard.card ≤ Nat.floor x + 1 :=
          le_trans (Finset.card_le_card hsub1) (le_trans (Finset.card_le_card hsub2) (by simp))
        have hfloor_le : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le (by
          dsimp [x]; positivity)
        have hsmall_real : (smallCard.card : ℝ) ≤ x + 1 := by
          have hc : (smallCard.card : ℝ) ≤ ((Nat.floor x + 1 : ℕ) : ℝ) := by
            exact_mod_cast hcardNat
          push_cast at hc
          linarith
        have hcalc : (x + 1) / (N : ℝ) = 1 / (M : ℝ) + 1 / (N : ℝ) := by
          dsimp [x]
          field_simp [hNpos.ne', hMpos.ne']
        have hdiv_le : (smallCard.card : ℝ) / (N : ℝ) ≤ (x + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsmall_real hNpos.le
        have hinv_le : 1 / (N : ℝ) ≤ 1 / (M : ℝ) :=
          one_div_le_one_div_of_le hMpos hMN_real
        have hsum_le : 1 / (M : ℝ) + 1 / (N : ℝ) ≤
            (1 : ℝ) / (2 * (k : ℝ)) := by
          have hMinv : 1 / (M : ℝ) = 1 / (4 * (k : ℝ)) := by rw [hM4k]
          rw [hM4k] at hinv_le
          have : 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) =
              (1 : ℝ) / (2 * (k : ℝ)) := by
            field_simp
            ring
          linarith
        exact le_trans hdiv_le (le_trans (le_of_eq hcalc) hsum_le)
      have hlarge_density : (largeCard.card : ℝ) / (N : ℝ) ≤
          (1 : ℝ) / (2 * (k : ℝ)) := by
        have hlarge_sub : largeCard ⊆ (Finset.range N).filter
            (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
              lower ≤ primeGap n / Real.log (n : ℝ) ∧
              primeGap n / Real.log (n : ℝ) < upper) := by
          intro n hn
          have hn1 : n ∈ Finset.range N ∧ (P n ∧ (N : ℝ) / (M : ℝ) < (n : ℝ)) := by
            simpa only [largeCard, Finset.mem_filter] using hn
          refine Finset.mem_filter.2 ⟨hn1.1, ?_⟩
          exact ⟨hn1.2.2, hn1.2.1.1, hn1.2.1.2⟩
        have hcard_le_nat : largeCard.card ≤ ((Finset.range N).filter
            (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
              lower ≤ primeGap n / Real.log (n : ℝ) ∧
              primeGap n / Real.log (n : ℝ) < upper)).card :=
          Finset.card_le_card hlarge_sub
        have hcard_le_real : (largeCard.card : ℝ) ≤ (((Finset.range N).filter
            (fun n : ℕ => (N : ℝ) / (M : ℝ) < (n : ℝ) ∧
              lower ≤ primeGap n / Real.log (n : ℝ) ∧
              primeGap n / Real.log (n : ℝ) < upper)).card : ℝ) := by
          exact_mod_cast hcard_le_nat
        have hdiv_le : (largeCard.card : ℝ) / (N : ℝ) ≤
            (C * (X : ℝ) * ((H - A : ℕ) : ℝ) / LX ^ 2 +
              C * (X : ℝ) * (Real.log LX) ^ 6 / LX ^ 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (le_trans hcard_le_real hwin_le) hNpos.le
        exact le_trans hdiv_le hlarge_expr_density
      have hwindow_density : (windowCard.card : ℝ) / (N : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        have hcast_split : (windowCard.card : ℝ) ≤
            (smallCard.card : ℝ) + (largeCard.card : ℝ) := by
          exact_mod_cast hsplit_card
        have h1 : (windowCard.card : ℝ) / (N : ℝ) ≤
            ((smallCard.card : ℝ) + (largeCard.card : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcast_split hNpos.le
        have h2 : ((smallCard.card : ℝ) + (largeCard.card : ℝ)) / (N : ℝ) =
            (smallCard.card : ℝ) / (N : ℝ) + (largeCard.card : ℝ) / (N : ℝ) := by ring
        have h3 : (smallCard.card : ℝ) / (N : ℝ) + (largeCard.card : ℝ) / (N : ℝ) ≤
            (1 : ℝ) / (2 * (k : ℝ)) + (1 : ℝ) / (2 * (k : ℝ)) := by
          linarith [hsmall_density, hlarge_density]
        have h4 : (1 : ℝ) / (2 * (k : ℝ)) + (1 : ℝ) / (2 * (k : ℝ)) =
            (1 : ℝ) / (k : ℝ) := by
          field_simp [hkpos.ne']
          ring
        linarith
      have hdiff_eq := partialDensity_sub_eq_card_window
        (lower := lower) (upper := upper) hlu N
      have hupper_eq : (c : ℝ) + (1 : ℝ) / (m : ℝ) = upper := by
        dsimp [upper, δ]
      have hmax_eq : max 0 ((c : ℝ) - (1 : ℝ) / (m : ℝ)) = lower := by
        dsimp [lower, δ]
        rw [max_eq_right]
        linarith
      have hdiff_window : ({n : ℕ | primeGap n / Real.log (n : ℝ) < upper}.partialDensity
          Set.univ N) - ({n : ℕ | primeGap n / Real.log (n : ℝ) < lower}.partialDensity
            Set.univ N) = (windowCard.card : ℝ) / (N : ℝ) := by
        simpa [windowCard, P] using hdiff_eq
      rw [hupper_eq, hmax_eq]
      exact le_trans (le_of_eq hdiff_window) hwindow_density
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEv
    refine ⟨m, hm1, N0, ?_⟩
    intro N hN
    have hN0' := hN0 N hN
    simpa [δ, lower, upper] using hN0'



/-- The empirical finite-density function used in the rational Cauchy hypothesis. -/
private def dens (N : ℕ) (x : ℝ) : ℝ :=
  (((Finset.range N).filter
    (fun n : ℕ => (primeGap n : ℝ) / Real.log (n : ℝ) < x)).card : ℝ) / (N : ℝ)

/-- H1: Cauchy convergence of finite counting densities at all nonnegative rational thresholds. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / Real.log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / Real.log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / (k : ℝ)

/-- H2: cumulative small-gap density control and an additive-error interval prime-pair bound. -/
def H2 : Prop :=
  CumulativeSmallGapBound ∧ ∃ C : ℝ, 0 < C ∧ IntervalPairSieveBound C

lemma dens_mono (N : ℕ) {x y : ℝ} (hxy : x ≤ y) : dens N x ≤ dens N y := by
  classical
  unfold dens
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast Finset.card_le_card (fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, lt_of_lt_of_le hn.2 hxy⟩)

private lemma hwin_dens {hwin : H2Window} (c : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      dens N ((c : ℝ) + 1 / (m : ℝ)) - dens N (max 0 ((c : ℝ) - 1 / (m : ℝ))) ≤ 1 / (k : ℝ) := by
  obtain ⟨m, hm, N0, hN0⟩ := hwin c k hk
  refine ⟨m, hm, N0, fun N hN => ?_⟩
  have h := hN0 N hN
  rw [partialDensity_eq_card_div, partialDensity_eq_card_div] at h
  simpa [dens] using h

private lemma cauchy_real (h1 : H1) (hwin : H2Window) (c : ℝ≥0) :
    CauchySeq (fun N => dens N (c : ℝ)) := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have hkε : 3 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨m, hm1, N0, hN0⟩ := hwin_dens (hwin := hwin) c k hk1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ c := c.2
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show (c : ℝ) < (c : ℝ) + 1 / m by linarith)
  have hq2nn : (0 : ℚ) ≤ q2 := by
    have : (0 : ℝ) ≤ (q2 : ℝ) := le_trans hc0 hq2a.le
    exact_mod_cast this
  have hq1_exists : ∃ q1 : ℚ, (0 : ℚ) ≤ q1 ∧ max 0 ((c : ℝ) - 1 / m) ≤ (q1 : ℝ) ∧ (q1 : ℝ) ≤ (c : ℝ) := by
    by_cases hc : (c : ℝ) = 0
    · refine ⟨0, by norm_num, ?_, ?_⟩ <;> simp [hc]
    · have hpos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_ne hc0 (Ne.symm hc)
      have hlt : max 0 ((c : ℝ) - 1 / m) < (c : ℝ) := by
        rw [max_lt_iff]
        exact ⟨hpos, by linarith⟩
      obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn hlt
      refine ⟨q1, ?_, le_of_lt hq1a, le_of_lt hq1b⟩
      have : (0 : ℝ) ≤ (q1 : ℝ) := le_trans (le_max_left _ _) hq1a.le
      exact_mod_cast this
  obtain ⟨q1, hq1nn, hq1lo, hq1c⟩ := hq1_exists
  obtain ⟨N1, hN1⟩ := h1 q1 hq1nn k hk1
  obtain ⟨N2, hN2⟩ := h1 q2 hq2nn k hk1
  refine ⟨max N0 (max N1 N2), fun M hM N hN => ?_⟩
  have hM0 : N0 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : N1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM2 : N2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have wM := hN0 M hM0
  have wN := hN0 N hN0'
  have hN1' := hN1 M hM1 N hN1'
  have hN2' := hN2 M hM2 N hN2'
  change |dens M (q1 : ℝ) - dens N (q1 : ℝ)| ≤ 1 / (k : ℝ) at hN1'
  change |dens M (q2 : ℝ) - dens N (q2 : ℝ)| ≤ 1 / (k : ℝ) at hN2'
  obtain ⟨a1l, a1r⟩ := abs_le.mp hN1'
  obtain ⟨a2l, a2r⟩ := abs_le.mp hN2'
  have hq2le : (q2 : ℝ) ≤ (c : ℝ) + 1 / (m : ℝ) := le_of_lt hq2b
  have hq1le : (q1 : ℝ) ≤ (c : ℝ) := hq1c
  -- monotonicity bounds
  have mM_c_q2 : dens M (c : ℝ) ≤ dens M (q2 : ℝ) := dens_mono M hq2a.le
  have mN_c_q2 : dens N (c : ℝ) ≤ dens N (q2 : ℝ) := dens_mono N hq2a.le
  have mN_q1_c : dens N (q1 : ℝ) ≤ dens N (c : ℝ) := dens_mono N hq1c
  have mM_q1_c : dens M (q1 : ℝ) ≤ dens M (c : ℝ) := dens_mono M hq1c
  have mwq_M : dens M (q2 : ℝ) - dens M (q1 : ℝ) ≤ 1 / (k : ℝ) := by
    have h1' : dens M (q2 : ℝ) ≤ dens M ((c : ℝ) + 1 / (m : ℝ)) := dens_mono M hq2le
    have h2' : dens M (max 0 ((c : ℝ) - 1 / (m : ℝ))) ≤ dens M (q1 : ℝ) := dens_mono M hq1lo
    linarith
  have mwq_N : dens N (q2 : ℝ) - dens N (q1 : ℝ) ≤ 1 / (k : ℝ) := by
    have h1' : dens N (q2 : ℝ) ≤ dens N ((c : ℝ) + 1 / (m : ℝ)) := dens_mono N hq2le
    have h2' : dens N (max 0 ((c : ℝ) - 1 / (m : ℝ))) ≤ dens N (q1 : ℝ) := dens_mono N hq1lo
    linarith
  have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hkε2 : (2 : ℝ) / (k : ℝ) < ε := by
    rw [div_eq_mul_inv] at hkε hkpos ⊢
    simp only [one_mul] at hkpos hkε
    linarith
  have hUpper : dens M (c : ℝ) - dens N (c : ℝ) ≤ 2 / (k : ℝ) := by
    calc
      dens M (c : ℝ) - dens N (c : ℝ) ≤ dens M (q2 : ℝ) - dens N (q1 : ℝ) := by
        linarith [mM_c_q2, mN_q1_c]
      _ = (dens M (q2 : ℝ) - dens N (q2 : ℝ)) + (dens N (q2 : ℝ) - dens N (q1 : ℝ)) := by ring
      _ ≤ 1 / (k : ℝ) + 1 / (k : ℝ) := add_le_add a2r mwq_N
      _ = 2 / (k : ℝ) := by ring
  have hLower : dens N (c : ℝ) - dens M (c : ℝ) ≤ 2 / (k : ℝ) := by
    calc
      dens N (c : ℝ) - dens M (c : ℝ) ≤ dens N (q2 : ℝ) - dens M (q1 : ℝ) := by
        linarith [mN_c_q2, mM_q1_c]
      _ = (dens N (q2 : ℝ) - dens M (q2 : ℝ)) + (dens M (q2 : ℝ) - dens M (q1 : ℝ)) := by ring
      _ ≤ 1 / (k : ℝ) + 1 / (k : ℝ) := by
        have hq2 : dens N (q2 : ℝ) - dens M (q2 : ℝ) ≤ 1 / (k : ℝ) := by linarith [a2l]
        exact add_le_add hq2 mwq_M
      _ = 2 / (k : ℝ) := by ring
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hLower, hkε2]
  · linarith [hUpper, hkε2]

private lemma synthesis (h1 : H1) (hwin : H2Window) :
    ∃ f : ℝ≥0 → ℝ, Continuous f ∧
      ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < (c : ℝ)} (f c) := by
  classical
  have hcauchy : ∀ c : ℝ≥0, CauchySeq (fun N => dens N (c : ℝ)) :=
    fun c => cauchy_real h1 hwin c
  choose f hf using (fun c : ℝ≥0 => cauchySeq_tendsto_of_complete (hcauchy c))
  have hfmono : ∀ a b : ℝ≥0, (a : ℝ) ≤ b → f a ≤ f b := fun a b hab =>
    le_of_tendsto_of_tendsto' (hf a) (hf b) (fun N => dens_mono N hab)
  have hcont : Continuous f := by
    rw [Metric.continuous_iff]
    intro c ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast hk0
      omega
    have hkε : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      linarith
    obtain ⟨m, hm1, N0, hN0⟩ := hwin_dens (hwin := hwin) c k hk1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have hc0 : (0 : ℝ) ≤ c := c.2
    let up : ℝ≥0 := ⟨(c : ℝ) + 1 / m, by positivity⟩
    let lo : ℝ≥0 := ⟨max 0 ((c : ℝ) - 1 / m), le_max_left _ _⟩
    have hlim_win : f up - f lo ≤ 1 / (k : ℝ) := by
      refine le_of_tendsto ((hf up).sub (hf lo)) (eventually_atTop.mpr ?_)
      refine ⟨N0, fun N hN => ?_⟩
      change dens N ((c : ℝ) + 1 / (m : ℝ)) - dens N (max 0 ((c : ℝ) - 1 / (m : ℝ))) ≤ 1 / (k : ℝ)
      exact hN0 N hN
    refine ⟨1 / (m : ℝ), hinv, fun a ha => ?_⟩
    rw [NNReal.dist_eq] at ha
    rw [Real.dist_eq]
    have ha0 : (0 : ℝ) ≤ a := a.2
    have hab := abs_lt.mp ha
    have l1 : f lo ≤ f a := hfmono lo a (max_le ha0 (by linarith))
    have l2 : f a ≤ f up := hfmono a up (show (a : ℝ) ≤ (c : ℝ) + 1 / m by linarith)
    have l3 : f lo ≤ f c := hfmono lo c (max_le hc0 (by linarith))
    have l4 : f c ≤ f up := hfmono c up (show (c : ℝ) ≤ (c : ℝ) + 1 / m by linarith)
    rw [abs_lt]
    constructor <;> linarith
  have hdens : ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < (c : ℝ)} (f c) := by
    intro c
    unfold Set.HasDensity
    refine (hf c).congr (fun N => ?_)
    rw [partialDensity_eq_card_div]
    rfl
  exact ⟨f, hcont, hdens⟩

theorem main : H1 → H2 → type_of% @Erdos234.erdos_234 := by
  intro h1 h2
  obtain ⟨hcum, C, hCpos, hstrip⟩ := h2
  have hwin : H2Window := intervalPairSieveBound_implies_H2Window hCpos hstrip hcum
  exact synthesis h1 hwin

end

end OMA.R_Erdos234_erdos_234_R2
