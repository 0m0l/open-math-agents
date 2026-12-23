import OMAReductions.R_Erdos218_erdos_218_variants_le_R1

/-!
# Erdős Problem 218 — near-ties of consecutive prime gaps have density zero, split at `⌈(log(b+2))^(4/3)⌉`

`reductions/Erdos218.erdos_218.variants.le.R1.lean` (merged; module
`OMAReductions.R_Erdos218_erdos_218_variants_le_R1`) reduces the catalogue target
`Erdos218.erdos_218.variants.le` to

* `H1`: the clipped gap difference has vanishing mean, and
* `H2`: **near-ties have density zero**, i.e.
  `#{n < N : |primeGap (n+1) - primeGap n| ≤ sqrt (log N)} / N → 0`
  (the square root of the natural logarithm).

This file reduces the **step** `H2` to its two standard halves, split at the height
`Y(b) = ⌈(log (b+2))^(4/3)⌉`:

* `H1` of this file (the single hypothesis kept): near-ties in which **both** gaps are at most
  `Y(b)` have density zero. This is the bounded-range uniform upper-bound prime-triple sieve for
  the offsets `(0, a, a+b)` with `1 ≤ a, b ≤ (log x)^(4/3)` and `|a-b| ≤ sqrt(log x)`, in the
  `ε b` shape the density squeeze consumes. It is a counting statement about triples of primes;
  it does **not** mention `HasDensity`, the catalogue target, `H2`, or the clipped statistic of
  `R1`, and it does not restate the target.
* `H2` of this file (proved here, unconditionally): near-ties with **at least one gap larger**
  than `Y(b)` have density zero. Telescoping + Markov: `Y(b) * #(gaps > Y(b)) ≤ ∑_{n<b} primeGap n
  ≤ p_b`, and `p_b ≤ 18 b log b`, so `p_b/Y(b) ≤ 18 b/(log b)^(1/3) = o(b)`; the two neighbouring
  positions `n` and `n+1` give the factor `2` (with the shift `b ↦ b+1`).

The strip count: there are `≤ Y(b)·(2 sqrt(log b) + 1) = O((log b)^(11/6))` offset pairs
`(a,b)` with `a,b ≤ Y(b)` and `|a-b| ≤ sqrt(log b)`, so the sieve half is
`O((log b)^(11/6) · b / (log b)^3 · polyloglog) = b/(log b)^(1/6) · polyloglog = o(b)`.
This is exactly the plan recorded in the docstring of the merged step `R1.H2`; the height
`(log x)^(4/3)` leaves the margin `(log x)^(1/6)` (for the tie version, `(log x)^(2/3)`), while
`(log x)^2` is the critical height for the uniform prime-triple sieve and is insufficient.

The problem is Erdős #218 (erdosproblems.com/218).
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1

open Filter Finset
open scoped Topology

/-! ## The split height `Y(b) = ⌈(log (b+2))^(4/3)⌉` -/

/-- The split height `Y(b) = ⌈(log (b+2))^(4/3)⌉` (written out; the linter allows only the `H`
definitions). The `+2` keeps the logarithm positive at `b = 0, 1`, irrelevant eventually. -/
theorem one_le_Ythr (b : ℕ) : 1 ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) := by
  have hlog : 0 < Real.log ((b : ℝ) + 2) := Real.log_pos (by linarith)
  have hpow : 0 < (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hlog _
  have hc : 0 < Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) := Nat.ceil_pos.mpr hpow
  omega

theorem log_rpow_le_Ythr {b : ℕ} (hb : 1 ≤ b) :
    (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  have hmono : Real.log (b : ℝ) ≤ Real.log ((b : ℝ) + 2) := by
    apply Real.log_le_log (by linarith)
    linarith
  have hpow : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow hlog hmono (by norm_num)
  exact hpow.trans (Nat.le_ceil _)

/- ## The two halves -/

open Classical in
/-- Sieve half: near-ties in which both gaps are at most the split height have density zero.
This is the bounded-range uniform upper-bound prime-triple sieve for the offsets `(0,a,a+b)`, in
the `ε b` shape the density squeeze consumes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card : ℝ) ≤ ε * b

open Classical in
/-- Telescoping half: near-ties with at least one gap larger than the split height have density
zero. Proved unconditionally in this file. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ) ≤ ε * b

/- ## Partition of the near-tie set at the split height -/

open Classical in
lemma card_near_ties_split (b : ℕ) :
    ((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card
      = ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card
        + ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card := by
  have hU : (Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))
      ∪ (Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))
      = (Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ)))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))
      · exact Or.inl ⟨h1, h2, h.1, h.2⟩
      · have hY : Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1) := by
          by_contra hc
          simp only [not_or, not_lt] at hc
          exact h ⟨hc.1, hc.2⟩
        exact Or.inr ⟨h1, h2, hY⟩
  have hD : Disjoint ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))))
      ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← hU, Finset.card_union_of_disjoint hD]

/- ## Telescoping: the first `b` gaps sum to `p_b - p_0` -/

lemma nth_prime_mono : Monotone (Nat.nth Nat.Prime) :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime

lemma sum_primeGap (b : ℕ) :
    ∑ n ∈ Finset.range b, primeGap n = Nat.nth Nat.Prime b - Nat.nth Nat.Prime 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : Nat.nth Nat.Prime b ≤ Nat.nth Nat.Prime (b + 1) := nth_prime_mono (Nat.le_succ b)
    have h0 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime b := nth_prime_mono (Nat.zero_le b)
    unfold primeGap
    omega

lemma sum_primeGap_cast (b : ℕ) :
    ∑ n ∈ Finset.range b, (primeGap n : ℝ) = (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime 0 := by
  have h0 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime b := nth_prime_mono (Nat.zero_le b)
  rw [← Nat.cast_sub h0, ← sum_primeGap b]
  push_cast
  rfl

/- ## Markov step: large gaps carry the gap sum -/

lemma card_mul_le_sum_primeGap (Y b : ℕ) :
    Y * ((Finset.range b).filter fun n => Y < primeGap n).card
      ≤ ∑ n ∈ Finset.range b, primeGap n := by
  have h1 : ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), Y
      ≤ ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), primeGap n := by
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_filter] at hn
    omega
  have h2 : ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), primeGap n
      ≤ ∑ n ∈ Finset.range b, primeGap n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  calc Y * ((Finset.range b).filter fun n => Y < primeGap n).card
      = ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), Y := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := h1.trans h2

/-- Markov step, real form: `#(n < b : Y < primeGap n) ≤ p_b / Y`. -/
lemma card_large_gap_le_div (Y b : ℕ) (hY : 0 < Y) :
    (((Finset.range b).filter fun n => Y < primeGap n).card : ℝ)
      ≤ (Nat.nth Nat.Prime b : ℝ) / Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hcast : (Y : ℝ) * (((Finset.range b).filter fun n => Y < primeGap n).card : ℝ)
      ≤ ((∑ n ∈ Finset.range b, primeGap n : ℕ) : ℝ) := by
    exact_mod_cast card_mul_le_sum_primeGap Y b
  have hsum : ((∑ n ∈ Finset.range b, primeGap n : ℕ) : ℝ)
      = (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime 0 := by
    push_cast
    exact sum_primeGap_cast b
  rw [hsum] at hcast
  have hnonneg : (0 : ℝ) ≤ (Nat.nth Nat.Prime 0 : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hY0]
  linarith

/-- The shifted Markov bound for the right endpoint of the pair: positions `n < b` with a large
`primeGap (n+1)` are counted by `#{n < b+1 : Y < primeGap n} ≤ p_{b+1}/Y`. -/
lemma card_large_gap_succ_le_div (Y b : ℕ) (hY : 0 < Y) :
    (((Finset.range b).filter fun n => Y < primeGap (n + 1)).card : ℝ)
      ≤ (Nat.nth Nat.Prime (b + 1) : ℝ) / Y := by
  have hcard : ((Finset.range b).filter fun n => Y < primeGap (n + 1)).card
      ≤ ((Finset.range (b + 1)).filter fun n => Y < primeGap n).card := by
    have hsub : ((Finset.range b).filter fun n => Y < primeGap (n + 1)).image (fun n => n + 1)
        ⊆ ((Finset.range (b + 1)).filter fun n => Y < primeGap n) := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨n, hn, rfl⟩ := hm
      exact ⟨by omega, hn.2⟩
    calc ((Finset.range b).filter fun n => Y < primeGap (n + 1)).card
        = (((Finset.range b).filter fun n => Y < primeGap (n + 1)).image
            (fun n => n + 1)).card := by
          rw [Finset.card_image_of_injective]
          intro x y hxy
          exact Nat.succ.inj hxy
      _ ≤ _ := Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (card_large_gap_le_div Y (b + 1) hY)

/- ## Chebyshev: `p_N ≤ 18 N log N` for `N ≥ 3` -/

theorem nth_prime_le (N : ℕ) (hN : 3 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 18 * N * Real.log N := by
  set X := Nat.nth Nat.Prime N with hX
  have hX4 : 4 ≤ X := by have := Nat.add_two_le_nth_prime N; omega
  have hpi : Nat.primeCounting X = N + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hcheb := Chebyshev.pi_ge X
  rw [hpi] at hcheb
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlX0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (X : ℝ) * Real.log 2 - Real.log (X + 1) ≤ (N + 1) * Real.log X := by
    rw [div_le_iff₀ hlX0] at hcheb; push_cast at hcheb; linarith
  have hl1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have h1 : (X : ℝ) * Real.log 2 ≤ (2 * N + 2) * Real.log X := by nlinarith
  have hsX : Real.log X ≤ 2 * Real.sqrt X := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hX0.le] at this
    linarith
  have hsq : Real.sqrt X ≤ 6 * N := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have hXs : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
    have : Real.sqrt X * Real.sqrt X * 0.69 ≤ (2 * N + 2) * (2 * Real.sqrt X) := by
      rw [← hXs]
      calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by nlinarith
        _ ≤ (2 * N + 2) * Real.log X := h1
        _ ≤ (2 * N + 2) * (2 * Real.sqrt X) := by gcongr
    nlinarith
  have hXN : (X : ℝ) ≤ 36 * (N : ℝ) ^ 2 := by
    have := Real.mul_self_sqrt hX0.le
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hlN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; have := Real.exp_one_lt_d9; linarith
  have hlogX : Real.log X ≤ 6 * Real.log N := by
    have hNN : (36 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := by
      have h3 : (81 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (N : ℝ)]
    calc Real.log X ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hX0 (hXN.trans hNN)
      _ = 6 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have h2 : (X : ℝ) * 0.69 ≤ (2 * N + 2) * (6 * Real.log N) := by
    calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by nlinarith
      _ ≤ (2 * N + 2) * Real.log X := h1
      _ ≤ (2 * N + 2) * (6 * Real.log N) := by gcongr
  nlinarith

/- ## The telescoping half, proved -/

/-- Key ratio estimate: with `m = (log b)^(1/3)`, the large-near-tie count is
`≤ p_b/Y + p_{b+1}/Y ≤ 18 b log b/(m log b) + 72 b log b/(m log b) = 90 b/m ≤ ε b`. -/
lemma H2_proof : H2 := by
  classical
  unfold H2
  intro ε hε
  have hlogtop : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtop.eventually (eventually_ge_atTop (((90 : ℝ) / ε) ^ (3 : ℕ))),
    eventually_ge_atTop 3] with b hlog hb3
  have hb3' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hL0 : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hL0' : 0 ≤ Real.log (b : ℝ) := hL0.le
  set m : ℝ := Real.log (b : ℝ) ^ ((1 : ℝ) / 3) with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Real.rpow_pos_of_pos hL0 _
  have hm3 : m ^ 3 = Real.log (b : ℝ) := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hL0']
    norm_num
  have h90 : (90 : ℝ) ≤ ε * m := by
    have h0 : (0 : ℝ) ≤ (90 : ℝ) / ε := by positivity
    have hstep : (((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ≤ m ^ 3 := by rw [hm3]; exact hlog
    have hcube : ((((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
        ≤ ((m ^ 3 : ℝ) ^ ((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow (by positivity) hstep (by norm_num)
    have e1 : ((((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (90 : ℝ) / ε := by
      rw [show (((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) = ((90 : ℝ) / ε) ^ (3 : ℝ) from
        (Real.rpow_natCast _ 3).symm]
      rw [← Real.rpow_mul h0]
      norm_num
    have e2 : ((m ^ 3 : ℝ) ^ ((1 : ℝ) / 3)) = m := by
      rw [show (m ^ 3 : ℝ) = m ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
      rw [← Real.rpow_mul hm0.le]
      norm_num
    have h13 : (90 : ℝ) / ε ≤ m := by
      rw [e1, e2] at hcube
      exact hcube
    have hmul : ε * ((90 : ℝ) / ε) ≤ ε * m := mul_le_mul_of_nonneg_left h13 hε.le
    have heq : ε * ((90 : ℝ) / ε) = 90 := by field_simp
    linarith
  have hYpos : (0 : ℝ) < (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by exact_mod_cast one_le_Ythr b
  have hYL : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := log_rpow_le_Ythr (by omega)
  have hsplit : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) = m * Real.log (b : ℝ) := by
    rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have hlogb1 : Real.log ((b : ℝ) + 1) ≤ 2 * Real.log (b : ℝ) := by
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by linarith
    have hle : (b : ℝ) + 1 ≤ (b : ℝ) ^ 2 := by nlinarith
    calc Real.log ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (b : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hb1le : (b : ℝ) + 1 ≤ 2 * (b : ℝ) := by linarith
  have hpb : (Nat.nth Nat.Prime b : ℝ) ≤ 18 * (b : ℝ) * Real.log (b : ℝ) := nth_prime_le b hb3
  have hpb1 : (Nat.nth Nat.Prime (b + 1) : ℝ)
      ≤ 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1) := by
    have := nth_prime_le (b + 1) (by omega)
    push_cast at this ⊢
    exact this
  -- union bound: the large half is contained in the union of the two one-sided Markov sets
  have hunion : ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card
      ≤ ((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card
        + ((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card := by
    have hsub : (Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))
        ⊆ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n)
          ∪ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hn ⊢
      rcases hn.2.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    calc ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card
        ≤ ((Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n)
            ∪ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hA : (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card : ℝ)
      ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) :=
    card_large_gap_le_div (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))) b (one_le_Ythr b)
  have hB : (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card : ℝ)
      ≤ (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) :=
    card_large_gap_succ_le_div (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))) b (one_le_Ythr b)
  have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hbound : (((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
      ≤ 90 * (b : ℝ) / m := by
    have h1 : (((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
        ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
          + (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by
      have hcast : (((Finset.range b).filter (fun n =>
            (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
          ≤ (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card : ℝ)
            + (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card : ℝ) := by
        exact_mod_cast hunion
      linarith
    have h2 : (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
        ≤ (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ)) := by
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hb0) hL0') hpb (mul_pos hm0 hL0) ?_
      rw [← hsplit]
      exact hYL
    have h3 : (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
        ≤ (18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)) / (m * Real.log (b : ℝ)) := by
      have hb1n : (0 : ℝ) ≤ (b : ℝ) + 1 := by linarith
      have hlb1n : (0 : ℝ) ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith)
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hb1n) hlb1n) hpb1 (mul_pos hm0 hL0) ?_
      rw [← hsplit]
      exact hYL
    have h4 : (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ))
        = 18 * (b : ℝ) / m := by
      field_simp
    have h5 : (18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)) / (m * Real.log (b : ℝ))
        ≤ 72 * (b : ℝ) / m := by
      rw [div_le_div_iff₀ (mul_pos hm0 hL0) hm0]
      have hlogb1' : 0 ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hA : 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
          ≤ 72 * (b : ℝ) * Real.log (b : ℝ) := by
        have hstep1 : 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ hlogb1'
          nlinarith [hb1le]
        have hstep2 : 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * (2 * Real.log (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlogb1
          positivity
        calc 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1) := hstep1
          _ ≤ 18 * (2 * (b : ℝ)) * (2 * Real.log (b : ℝ)) := hstep2
          _ = 72 * (b : ℝ) * Real.log (b : ℝ) := by ring
      calc 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1) * m
          ≤ (72 * (b : ℝ) * Real.log (b : ℝ)) * m :=
            mul_le_mul_of_nonneg_right hA hm0.le
        _ = 72 * (b : ℝ) * (m * Real.log (b : ℝ)) := by ring
    calc (((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
        ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
          + (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := h1
      _ ≤ 18 * (b : ℝ) / m + 72 * (b : ℝ) / m := by
          have h4' : (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ))
              = 18 * (b : ℝ) / m := h4
          linarith
      _ = 90 * (b : ℝ) / m := by ring
  have hfinal : 90 * (b : ℝ) / m ≤ ε * (b : ℝ) := by
    rw [div_le_iff₀ hm0]
    nlinarith [h90, hbpos]
  exact hbound.trans hfinal

/- ## The near-tie density statement from the two halves -/

open Classical in
/-- The `ε b` cardinal shape of the two halves gives the `Tendsto ... (𝓝 0)` of the step. -/
lemma tendsto_near_tie_of_eventually_card_le
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card : ℝ) ≤ ε * b) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (N : ℝ))))).card : ℝ) / N) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with b
    exact lt_of_lt_of_le ha (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro a ha
    filter_upwards [h (a / 2) (by linarith), eventually_ge_atTop 1] with b hb hb1
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    rw [div_lt_iff₀ hb0]
    calc (((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card : ℝ)
        ≤ a / 2 * b := hb
      _ < a * (b : ℝ) := by nlinarith

/-- **The reduction.** Near-tie density zero follows from the sieve half and the large-gap
half. -/
theorem near_tie_density_zero (h1 : H1) (h2 : H2) :
    OMA.R_Erdos218_erdos_218_variants_le_R1.H2 := by
  classical
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H2
  refine tendsto_near_tie_of_eventually_card_le ?_
  intro ε hε
  unfold H1 at h1
  unfold H2 at h2
  filter_upwards [h1 (ε / 2) (by linarith), h2 (ε / 2) (by linarith)] with b hb1 hb2
  rw [card_near_ties_split b]
  have hsum : ((((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card : ℝ)
      + (((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ))
      ≤ ε / 2 * b + ε / 2 * b := add_le_add hb1 hb2
  push_cast at hsum ⊢
  linarith

/-- **The reduction with the telescoping half discharged**: only the sieve half `H1` remains.
The large-gap half `H2` is proved unconditionally inside this file. -/
theorem main_of_sieve (h1 : H1) : OMA.R_Erdos218_erdos_218_variants_le_R1.H2 :=
  near_tie_density_zero h1 H2_proof

/-- **The reduction.** -/
theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R1.H2 :=
  fun h1 h2 => near_tie_density_zero h1 h2

end OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1
