import OMAReductions.R_mo_504280_R1
import Mathlib

-- Credit: @vubui (statement), @jh005479-sudo (R1), @nijv, @wtho704, @mariebks, @Ho2ru,
-- Jack Edward Tisdell, Matthew Bolan, NooneAtAll3
/-!
Universal aligned digit-pair sparsity reduction of `OMA.R_mo_504280_R1.H2` (existence of a fixed
base `b >= 2` admitting arbitrarily long runs of consecutive `b`-cute integers).

* `DigitPairs.sparse_count` proves unconditionally that for EVERY radix `q >= 2`, EVERY depth `m`,
  and EVERY window `[s, s + q^m)`, at most `2^(q*q) * (q - 1)^m` offsets admit ANY factorization
  `x * y = s + i` whose `m` aligned base-`q` digit pairs `(x / q^j % q, y / q^j % q)` (`j < m`)
  take fewer than `q` distinct values. Notice this holds with no cuteness hypothesis and no
  restriction `1 < x, 1 < y`, subsuming both integers (in particular primes, via `x = 1`) with at
  most `q - 2` distinct base-`q` digits among the lowest `m` positions (including leading-zero
  padding) and factorizations whose joint digit-pair sequence has period `< q` from position zero,
  simultaneously across every radix `q >= 2`.
* `Bridge504` proves exact disjoint-block pigeonhole (`exists_clean_block`), exponential dominance
  (`exists_pow_dominates`), extraction of a genuine `b`-cute run of length `k` from any window
  covered by `b`-cute OR `q`-sparse integers (`extract_cute_run`), and simultaneous multi-radix
  complexity forcing (`forces_simultaneous_complex_runs`) by induction on `R`.
* `OMA.R_mo_504280_R1_H2_R1` packages:
  - `H1`: universal aligned digit-pair sparsity bound (proved inside the file as `h1_holds`);
  - `H2`: weakened open target allowing all `q`-sparse integers in `[s, s + q^m)` as free
    exceptions (including integers with at most `q - 2` distinct digits among the `m` positions
    including padding, and joint digit sequences of period `< q` from position zero);
  - `main : H1 -> H2 -> OMA.R_mo_504280_R1.H2` (using `H1` essentially via pigeonhole and
    `OMA.R_mo_504280_R1.exact_reduction`);
  - `exact_equivalence : OMA.R_mo_504280_R1.H2 ↔ H2` (zero strength lost);
  - `forces_complex_runs`: any fixed base with arbitrarily long `b`-cute runs must admit
    arbitrarily long `b`-cute runs in which EVERY factorization of EVERY entry uses at least `q`
    distinct aligned base-`q` digit pairs simultaneously for all radices `2 <= q <= R`.
-/

open Finset
open scoped Classical
namespace DigitPairs

private theorem residue (q m x y : ℕ)
    (h : ∀ j < m, x / q^j % q = y / q^j % q) : x ≡ y [MOD q^m] := by
  unfold Nat.ModEq
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul,
      ih (fun j hj => h j (by omega)), h m (by omega)]

theorem sparse_count (q m s : ℕ) (hq : 2 ≤ q) :
    ((Finset.range (q^m)).filter fun i => ∃ x y : ℕ, x*y = s+i ∧
      ((Finset.range m).image fun j => (x / q^j % q, y / q^j % q)).card < q).card
      ≤ 2^(q*q) * (q-1)^m := by
  let I := (range (q^m)).filter fun i => ∃ x y : ℕ, x*y = s+i ∧
      ((range m).image fun j => (x / q^j % q, y / q^j % q)).card < q
  have hex (i : I) := (mem_filter.mp i.property).2
  choose x y hprod hsmall using hex
  let digit (i : I) (j : ℕ) := (x i / q^j % q, y i / q^j % q)
  let D (i : I) := (range m).image (digit i)
  let C := ((range q ×ˢ range q).powerset).filter fun d => d.card < q
  have hD (i : I) : D i ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hsmall i⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  let code : I → Σ d : C, Fin m → ↥d.val :=
    fun i => ⟨⟨D i,hD i⟩, fun j => ⟨digit i j,
      mem_image_of_mem _ (mem_range.mpr j.isLt)⟩⟩
  have hinj : Function.Injective code := by
    intro i j e
    have hh (t : ℕ) (ht : t < m) : digit i t = digit j t :=
      congrArg (fun z : Σ d : C, Fin m → ↥d.val => (z.2 ⟨t,ht⟩).val) e
    have hx := residue q m (x i) (x j) fun t ht => congrArg Prod.fst (hh t ht)
    have hy := residue q m (y i) (y j) fun t ht => congrArg Prod.snd (hh t ht)
    have hp := hx.mul hy
    rw [hprod i, hprod j] at hp
    apply Subtype.ext
    exact (Nat.ModEq.add_left_cancel' s hp).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp i.property).1) (mem_range.mp (mem_filter.mp j.property).1)
  have hc : C.card ≤ 2^(q*q) := by
    simpa only [card_powerset, card_product, card_range] using
      (card_filter_le (range q ×ˢ range q).powerset (fun d => d.card < q))
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_sigma, Fintype.card_coe] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ _d : C, (q-1)^m := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have hd : d.val.card < q := (mem_filter.mp d.property).2
      exact Nat.pow_le_pow_left (by omega) _
    _ = C.card * (q-1)^m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end DigitPairs

namespace Bridge504

open OMA.S_mo_504280 Finset
open scoped Classical

/-- Finite pigeonhole on disjoint `k`-blocks inside `range N`: if `k * (bad.card + 1) ≤ N`
(`k ≥ 1`), then there exists a full block `[j * k, (j + 1) * k)` inside `range N` containing
zero bad indices. -/
theorem exists_clean_block {k N : ℕ} (hk : 1 ≤ k) (bad : Finset ℕ)
    (hcard : k * (bad.card + 1) ≤ N) :
    ∃ j : ℕ, j * k + k ≤ N ∧ ∀ i < k, j * k + i ∉ bad := by
  let Q := N / k
  have hQ_gt : bad.card < Q := by
    have hle : bad.card + 1 ≤ N / k :=
      (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by simpa [Nat.mul_comm] using hcard)
    dsimp [Q]
    omega
  by_contra hno
  push Not at hno
  have hhit : ∀ j : Fin Q, ∃ i < k, j.val * k + i ∈ bad := by
    intro j
    have hle : j.val * k + k ≤ N := by
      have h1 : (j.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)
      have h2 : Q * k ≤ N := by
        dsimp [Q]
        simpa [Nat.mul_comm] using Nat.mul_div_le N k
      linarith
    exact hno j.val hle
  choose idx hidx_lt hidx_mem using hhit
  let f : Fin Q → bad := fun j => ⟨j.val * k + idx j, hidx_mem j⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : a.val * k + idx a = b.val * k + idx b := congrArg Subtype.val hab
    have ha : (a.val * k + idx a) / k = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (hidx_lt a),
        Nat.add_zero]
    have hb : (b.val * k + idx b) / k = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (hidx_lt b),
        Nat.add_zero]
    apply Fin.ext
    rw [← ha, hval, hb]
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

/-- Auxiliary exponential dominance: for any `q ≥ 2` and any `A B : ℕ`, there exists `m` with
`A * (B * (q - 1) ^ m + 1) ≤ q ^ m`. -/
theorem exists_pow_dominates (q A B : ℕ) (hq : 2 ≤ q) :
    ∃ m : ℕ, A * (B * (q - 1) ^ m + 1) ≤ q ^ m := by
  have h1 : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
  have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast (by omega : 0 < q)
  have hlt : ((q - 1 : ℕ) : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one h2]
    exact_mod_cast (by omega : q - 1 < q)
  have hnn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by positivity
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
  have hC : (0 : ℝ) < (A : ℝ) * ((B : ℝ) + 1) + 1 := by positivity
  have hev := (Metric.tendsto_nhds.mp htend) (1 / ((A : ℝ) * ((B : ℝ) + 1) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hev
  refine ⟨m, ?_⟩
  have hsm := hm m le_rfl
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn m)] at hsm
  rw [div_pow] at hsm
  have hqpow : (0 : ℝ) < (q : ℝ) ^ m := pow_pos h2 m
  have hmul : ((q - 1 : ℕ) : ℝ) ^ m * ((A : ℝ) * ((B : ℝ) + 1) + 1) < (q : ℝ) ^ m := by
    rw [div_lt_div_iff₀ hqpow hC, one_mul] at hsm
    exact hsm
  have hpow1 : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast (Nat.one_le_pow m (q - 1) (by omega))
  have hreal : (A : ℝ) * ((B : ℝ) * ((q - 1 : ℕ) : ℝ) ^ m + 1) ≤ (q : ℝ) ^ m := by
    have hA_nn : (0 : ℝ) ≤ (A : ℝ) := by positivity
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
    nlinarith
  exact_mod_cast hreal

/-- From the sparsity upper bound `hsparse` and a window `[s, s + q^m)` covered by `b`-cute or
`q`-sparse integers with `k * (2^(q*q) * (q - 1)^m + 1) ≤ q^m`, extract a genuine `b`-cute run of
length `k`. -/
theorem extract_cute_run
    (hsparse : ∀ q m s : ℕ, 2 ≤ q →
      ((range (q ^ m)).filter fun i => ∃ x y : ℕ, x * y = s + i ∧
        ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q).card ≤
        2 ^ (q * q) * (q - 1) ^ m)
    {b k q m s : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (hs : 0 < s)
    (hdom : k * (2 ^ (q * q) * (q - 1) ^ m + 1) ≤ q ^ m)
    (hcov : ∀ i < q ^ m, IsCute b (s + i) ∨ ∃ x y : ℕ, x * y = s + i ∧
      ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q) :
    ∃ t : ℕ, 0 < t ∧ ∀ i < k, IsCute b (t + i) := by
  let bad := (range (q ^ m)).filter fun i => ∃ x y : ℕ, x * y = s + i ∧
    ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q
  have hbc : bad.card ≤ 2 ^ (q * q) * (q - 1) ^ m := hsparse q m s hq
  have hle : k * (bad.card + 1) ≤ q ^ m :=
    (Nat.mul_le_mul_left k (Nat.add_le_add_right hbc 1)).trans hdom
  obtain ⟨j, hjk, hclean⟩ := exists_clean_block hk bad hle
  refine ⟨s + j * k, by omega, ?_⟩
  intro i hi
  have hlt_qm : j * k + i < q ^ m := by omega
  have hnot_bad : j * k + i ∉ bad := hclean i hi
  rcases hcov (j * k + i) hlt_qm with hcute | hsp
  · simpa only [Nat.add_assoc] using hcute
  · exfalso
    exact hnot_bad (mem_filter.mpr ⟨mem_range.mpr hlt_qm, hsp⟩)

/-- By induction on `R`, any base `b` admitting arbitrarily long `b`-cute runs must admit
arbitrarily long `b`-cute runs in which simultaneously, for every radix `2 ≤ q ≤ R`, every
factorization `x * y = s + i` achieves at least `q` distinct aligned base-`q` digit pairs within
the first `m q` digits. -/
theorem forces_simultaneous_complex_runs
    (hsparse : ∀ q m s : ℕ, 2 ≤ q →
      ((range (q ^ m)).filter fun i => ∃ x y : ℕ, x * y = s + i ∧
        ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q).card ≤
        2 ^ (q * q) * (q - 1) ^ m)
    {b : ℕ} (hrun : ∀ L : ℕ, ∃ s : ℕ, 0 < s ∧ ∀ i < L, IsCute b (s + i))
    (R : ℕ) :
    ∀ K : ℕ, 1 ≤ K →
      ∃ (m : ℕ → ℕ) (s : ℕ), 0 < s ∧ ∀ i < K, IsCute b (s + i) ∧
        ∀ q ∈ Icc 2 R, ∀ x y : ℕ, x * y = s + i →
          q ≤ ((range (m q)).image fun j => (x / q ^ j % q, y / q ^ j % q)).card := by
  induction R with
  | zero =>
    intro K _
    obtain ⟨s, hs, hc⟩ := hrun K
    refine ⟨fun _ => 0, s, hs, fun i hi => ⟨hc i hi, fun q hq => by simp at hq⟩⟩
  | succ R ih =>
    intro K hK
    by_cases hR : R = 0
    · subst hR
      obtain ⟨s, hs, hc⟩ := hrun K
      refine ⟨fun _ => 0, s, hs, fun i hi => ⟨hc i hi, fun q hq => by simp at hq⟩⟩
    · let q := R + 1
      have hq : 2 ≤ q := by omega
      obtain ⟨mq, hmq⟩ := exists_pow_dominates q K (2 ^ (q * q)) hq
      have hqm_pos : 1 ≤ q ^ mq := Nat.one_le_pow mq q (by omega)
      obtain ⟨mprev, s0, hs0, hprev⟩ := ih (q ^ mq) hqm_pos
      let bad := (range (q ^ mq)).filter fun i => ∃ x y : ℕ, x * y = s0 + i ∧
        ((range mq).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q
      have hbc : bad.card ≤ 2 ^ (q * q) * (q - 1) ^ mq := hsparse q mq s0 hq
      have hle : K * (bad.card + 1) ≤ q ^ mq :=
        (Nat.mul_le_mul_left K (Nat.add_le_add_right hbc 1)).trans hmq
      obtain ⟨j, hjk, hclean⟩ := exists_clean_block hK bad hle
      let mnew (r : ℕ) : ℕ := if r = q then mq else mprev r
      refine ⟨mnew, s0 + j * K, by omega, ?_⟩
      intro i hi
      have hlt : j * K + i < q ^ mq := by omega
      have hp := hprev (j * K + i) hlt
      refine ⟨by simpa only [Nat.add_assoc] using hp.1, ?_⟩
      intro r hr x y hxy
      rcases eq_or_lt_of_le (mem_Icc.mp hr).2 with rfl | hrl
      · dsimp only [mnew]
        rw [if_pos rfl]
        by_contra hlt_card
        have hmem : j * K + i ∈ bad := by
          refine mem_filter.mpr ⟨mem_range.mpr hlt, x, y, ?_, ?_⟩
          · simpa only [Nat.add_assoc] using hxy
          · exact Nat.lt_of_not_ge hlt_card
        exact hclean i hi hmem
      · have hrne : r ≠ q := by omega
        dsimp only [mnew]
        rw [if_neg hrne]
        have hr_prev : r ∈ Icc 2 R := mem_Icc.mpr ⟨(mem_Icc.mp hr).1, by omega⟩
        exact hp.2 r hr_prev x y (by simpa only [Nat.add_assoc] using hxy)

end Bridge504

namespace OMA.R_mo_504280_R1_H2_R1

open OMA.S_mo_504280 Finset
open scoped Classical

/-- Universal aligned digit-pair sparsity across every radix `q >= 2`: in any window `[s, s + q^m)`,
at most `2^(q*q) * (q - 1)^m` offsets admit a factorization `x * y = s + i` using fewer than `q`
distinct aligned base-`q` digit pairs among the lowest `m` digits. -/
def H1 : Prop :=
  ∀ q m s : ℕ, 2 ≤ q →
    ((range (q ^ m)).filter fun i => ∃ x y : ℕ, x * y = s + i ∧
      ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q).card ≤
      2 ^ (q * q) * (q - 1) ^ m

/-- Weakened run-existence target allowing arbitrary `q`-sparse integers (including integers with
at most `q - 2` distinct base-`q` digits among the `m` positions including padding, and joint
digit-pair sequences of period `< q` from position zero) as free exceptions inside `[s, s + q^m)`. -/
def H2 : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ q m s : ℕ, 2 ≤ q ∧ 0 < s ∧ k * (2 ^ (q * q) * (q - 1) ^ m + 1) ≤ q ^ m ∧
      ∀ i < q ^ m, IsCute b (s + i) ∨ ∃ x y : ℕ, x * y = s + i ∧
        ((range m).image fun j => (x / q ^ j % q, y / q ^ j % q)).card < q

/-- `H1` holds unconditionally by `DigitPairs.sparse_count`. -/
theorem h1_holds : H1 := DigitPairs.sparse_count

/-- `H1` and `H2` imply `OMA.R_mo_504280_R1.H2` via disjoint-block pigeonhole and
`OMA.R_mo_504280_R1.exact_reduction`. -/
theorem main : H1 → H2 → OMA.R_mo_504280_R1.H2 := by
  intro h1 h2
  apply (OMA.R_mo_504280_R1.exact_reduction).mp
  obtain ⟨b, hb, hruns⟩ := h2
  refine ⟨b, hb, ?_⟩
  intro L
  by_cases hL : L = 0
  · subst hL
    exact ⟨1, by decide, fun i hi => absurd hi (by omega)⟩
  · obtain ⟨q, m, s, hq, hs, hdom, hcov⟩ := hruns L (by omega)
    exact Bridge504.extract_cute_run h1 (by omega) hq hs hdom hcov

/-- Exact equivalence: `OMA.R_mo_504280_R1.H2` holds if and only if `H2` holds. -/
theorem exact_equivalence : OMA.R_mo_504280_R1.H2 ↔ H2 := by
  constructor
  · intro h
    obtain ⟨b, hb, hrun⟩ := (OMA.R_mo_504280_R1.exact_reduction).mpr h
    refine ⟨b, hb, ?_⟩
    intro k _
    obtain ⟨m, hm⟩ := Bridge504.exists_pow_dominates 2 k (2 ^ (2 * 2)) (by decide)
    obtain ⟨s, hs, hcute⟩ := hrun (2 ^ m)
    exact ⟨2, m, s, by decide, hs, hm, fun i hi => Or.inl (hcute i hi)⟩
  · exact main h1_holds

/-- Structural complexity forcing: `OMA.R_mo_504280_R1.H2` implies the existence of a fixed base
`b >= 2` admitting arbitrarily long `b`-cute runs in which every factorization `x * y = s + i`
of every entry simultaneously attains at least `q` distinct aligned base-`q` digit pairs for all
radices `2 <= q <= R`. -/
theorem forces_complex_runs :
    OMA.R_mo_504280_R1.H2 →
    ∃ b : ℕ, 2 ≤ b ∧ ∀ R K : ℕ, 1 ≤ K →
      ∃ (m : ℕ → ℕ) (s : ℕ), 0 < s ∧ ∀ i < K, IsCute b (s + i) ∧
        ∀ q ∈ Icc 2 R, ∀ x y : ℕ, x * y = s + i →
          q ≤ ((range (m q)).image fun j => (x / q ^ j % q, y / q ^ j % q)).card := by
  intro h
  obtain ⟨b, hb, hrun⟩ := (OMA.R_mo_504280_R1.exact_reduction).mpr h
  exact ⟨b, hb, fun R K hK => Bridge504.forces_simultaneous_complex_runs h1_holds hrun R K hK⟩

end OMA.R_mo_504280_R1_H2_R1
