import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős 950, `variants.sum_primes`: sharp band/Abel reduction of the open core `R2.H2`

`R2.H2` is the single open input of the merged moment-stability reduction
`OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.main`. This file reduces it to TWO one-sided
counting statements about ordered prime pairs below `x` (the larger prime first):

* `H1`: for some cutoff `D = D x` with `2 ≤ D x` and `(D x)^2 ≤ x`, every cumulative pair count
  with gap `≤ h`, `h ∈ [D x, x]`, is at most `(π' x / log x) * h`;
* `H2`: for every cutoff `D ∈ [D0 x, √x]`, the `1/d`-weighted number of pairs with gap `< D`,
  `∑_{d < D} (1/d) * #{pairs with gap d}`, is at most `π' x * log D / log x` (a weighted short-gap
  energy, not an unweighted pair count).

Both carry the constant **exactly 1**; the band split loses nothing because the two logarithm
weights `log D` (short gaps) and `log x - log D` (Abel tail) add to `log x`. The elementary
content — the exact gap-classified rearrangement, the sharp harmonic tail, and the discrete Abel
summation — is kernel-checked below (adapted from worker sw-01z.8.12.2's file
`scratch/sw-01z.8.12-w2.lean`; helper definitions are private because a reduction may declare
only its hypotheses). The remaining gap is the uniform-in-the-shift prime-pair count, i.e.
Hardy-Littlewood strength uniform in the shift.

The pair-rearrangement, telescoping and Abel argument templates are reused from
`reductions/Erdos950.erdos_950.variants.sum_primes.R2.H2.R2.lean` (lefttosolve main).
-/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R3

open Finset Filter Erdos950
open scoped Nat.Prime BigOperators Topology

/- ### Gap classes -/

/-- The (oriented) gap `z.1 - z.2` of an ordered pair of primes. -/
private def gapSize (z : ℕ × ℕ) : ℕ := z.1 - z.2

/-- Ordered pairs of primes below `x` with the larger prime first. -/
private def gapPairs (x : ℕ) : Finset (ℕ × ℕ) :=
  (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)

/-- Number of ordered pairs of primes below `x` whose gap is exactly `d`. -/
private def gapCount (x d : ℕ) : ℕ :=
  ((x.primesBelow ×ˢ x.primesBelow).filter (fun z => gapSize z = d)).card

/-- Number of ordered pairs of primes below `x` whose gap is at most `h`
(the cumulative gap count `#{pairs with gap ≤ h}`). -/
private def cumCount (x h : ℕ) : ℕ := ((gapPairs x).filter (fun z => gapSize z ≤ h)).card

/- ### (A) The exact rearrangement -/

/-- The first moment, rewritten as a sum over ordered prime pairs of the
reciprocal gap. -/
theorem sum_f_eq_sum_gapPairs (x : ℕ) :
    (∑ p ∈ x.primesBelow, f p) =
      ∑ z ∈ gapPairs x, ((gapSize z : ℝ)⁻¹) := by
  classical
  unfold gapPairs
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro p hp
  have hsub : p.primesBelow = x.primesBelow.filter (fun q => q < p) := by
    ext q
    simp only [Nat.mem_primesBelow, mem_filter]
    have hpx := (Nat.mem_primesBelow.mp hp).1
    constructor
    · rintro ⟨hq, hqP⟩
      exact ⟨⟨hq.trans hpx, hqP⟩, hq⟩
    · rintro ⟨⟨_, hqP⟩, hqp⟩
      exact ⟨hqp, hqP⟩
  rw [← sum_filter, ← hsub]
  have hf : f p = ∑ q ∈ p.primesBelow, 1 / ((p : ℝ) - q) := by
    simp only [f, Nat.primesBelow, Nat.prime_iff]
  rw [hf]
  apply sum_congr rfl
  intro q hq
  simp only [gapSize]
  rw [Nat.cast_sub (Nat.mem_primesBelow.mp hq).1.le, one_div]

/-- **The gap-classified rearrangement identity**: the first moment is the
sum over gap sizes `d ∈ [1, x-1]` of `1/d` times the number of ordered prime
pairs below `x` with gap exactly `d`. -/
theorem pair_energy_gap (x : ℕ) :
    (∑ p ∈ x.primesBelow, f p) =
      ∑ d ∈ Icc 1 (x - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ) := by
  classical
  rw [sum_f_eq_sum_gapPairs]
  have hmaps : ∀ z ∈ gapPairs x, gapSize z ∈ Icc 1 (x - 1) := by
    intro z hz
    obtain ⟨hpq, hlt⟩ := mem_filter.mp hz
    have h1 := (Nat.mem_primesBelow.mp (mem_product.mp hpq).1).1
    have h2 := (Nat.mem_primesBelow.mp (mem_product.mp hpq).2).1
    simp only [mem_Icc, gapSize]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps (fun z => ((gapSize z : ℝ)⁻¹))]
  apply sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hfib : (gapPairs x).filter (fun z => gapSize z = d) =
      (x.primesBelow ×ˢ x.primesBelow).filter (fun z => gapSize z = d) := by
    ext z
    simp only [gapPairs, mem_filter]
    constructor
    · rintro ⟨⟨hpq, _⟩, hg⟩
      exact ⟨hpq, hg⟩
    · rintro ⟨hpq, hg⟩
      have hg' : gapSize z = d := hg
      simp only [gapSize] at hg'
      exact ⟨⟨hpq, by omega⟩, hg⟩
  rw [hfib]
  have hval : ∀ z ∈ (x.primesBelow ×ˢ x.primesBelow).filter (fun z => gapSize z = d),
      ((gapSize z : ℝ)⁻¹) = ((d : ℝ)⁻¹) := by
    intro z hz
    rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  simp only [gapCount]
  ring

/- ### Telescoping and harmonic bounds -/

/-- Telescoping identity for the harmonic weights. -/
theorem telescope_inverse (d x : ℕ) (hdx : d ≤ x) :
    (∑ k ∈ Ico d x, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) = (d : ℝ)⁻¹ - (x : ℝ)⁻¹ := by
  induction x, hdx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ico_succ_top hx, ih]
    ring

/-- The harmonic tail is bounded by a logarithm: `∑_{k=a}^{b-1} 1/(k+1) ≤ log b - log a`
for `1 ≤ a ≤ b`. (Sharper than `harmonic_le_one_add_log`, which loses a constant.) -/
theorem sum_inv_succ_Ico_le_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Ico a b, (((k + 1 : ℕ) : ℝ)⁻¹)) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hkey : (((b + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log (((b + 1 : ℕ) : ℝ)) - Real.log (b : ℝ) := by
      have hx : (0 : ℝ) < (((b + 1 : ℕ) : ℝ)) / (b : ℝ) := by
        push_cast
        positivity
      have h := Real.one_sub_inv_le_log_of_pos hx
      have hcast : (((b + 1 : ℕ) : ℝ))⁻¹ = 1 - ((((b + 1 : ℕ) : ℝ)) / (b : ℝ))⁻¹ := by
        push_cast
        field_simp
        ring
      calc (((b + 1 : ℕ) : ℝ))⁻¹ = 1 - ((((b + 1 : ℕ) : ℝ)) / (b : ℝ))⁻¹ := hcast
        _ ≤ Real.log ((((b + 1 : ℕ) : ℝ)) / (b : ℝ)) := h
        _ = Real.log (((b + 1 : ℕ) : ℝ)) - Real.log (b : ℝ) :=
          Real.log_div (by push_cast; positivity) hb.ne'
    linarith

/- ### Interval splitting -/

theorem Ico_one_eq_Icc_one_sub (x : ℕ) : Ico 1 x = Icc 1 (x - 1) := by
  ext k
  simp only [mem_Ico, mem_Icc]
  omega

/-- Split `[1, x)` at `D`: the short gaps `[1, D)` and the band `[D, x)`. -/
theorem sum_Ico_one_split (D x : ℕ) (hD : 1 ≤ D) (hDx : D ≤ x) (F : ℕ → ℝ) :
    (∑ d ∈ Ico 1 x, F d) = (∑ d ∈ Ico 1 D, F d) + ∑ d ∈ Ico D x, F d := by
  have hdisj : Disjoint (Ico 1 D) (Ico D x) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_Ico] at hk1 hk2
    omega
  rw [← Ico_union_Ico_eq_Ico hD hDx, sum_union hdisj]

/-- The same split, in the `Icc` normal form used by `pair_energy_gap`. -/
theorem sum_Icc_one_split (D x : ℕ) (hD : 1 ≤ D) (hDx : D ≤ x) (F : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (x - 1), F d) = (∑ d ∈ Icc 1 (D - 1), F d) + ∑ d ∈ Ico D x, F d := by
  rw [← Ico_one_eq_Icc_one_sub x, sum_Ico_one_split D x hD hDx, Ico_one_eq_Icc_one_sub D]

/- ### Counting the short gaps by gap class -/

/-- `∑_{d ≤ b} gapCount x d` is the cumulative pair count `cumCount x b`. -/
theorem sum_gapCount_Ico (x b : ℕ) :
    (∑ d ∈ Ico 1 (b + 1), gapCount x d) = cumCount x b := by
  classical
  have hmaps : ∀ z ∈ (gapPairs x).filter (fun z => gapSize z ≤ b), gapSize z ∈ Ico 1 (b + 1) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    have hlt : z.2 < z.1 := (mem_filter.mp hz1).2
    have hle : z.1 - z.2 ≤ b := hz2
    simp only [mem_Ico, gapSize]
    omega
  rw [cumCount, card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd1, hdb⟩ := mem_Ico.mp hd
  have hfib : ((gapPairs x).filter (fun z => gapSize z ≤ b)).filter (fun z => gapSize z = d)
      = (x.primesBelow ×ˢ x.primesBelow).filter (fun z => gapSize z = d) := by
    ext z
    have hdef : gapSize z = z.1 - z.2 := rfl
    simp only [gapPairs, mem_filter]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, _⟩, hg⟩
      exact ⟨hp, hg⟩
    · rintro ⟨hp, hg⟩
      exact ⟨⟨⟨hp, by omega⟩, by omega⟩, hg⟩
  rw [hfib]
  rfl

/-- The short gaps contribute at most their unweighted pair count, because the
reciprocal weight is `≤ 1`. -/
theorem short_band_le (x D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ))
      ≤ (cumCount x (D - 1) : ℝ) := by
  have hx' : D - 1 + 1 = D := Nat.sub_add_cancel hD
  have hcast : (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ))
      ≤ ∑ d ∈ Icc 1 (D - 1), (gapCount x d : ℝ) := by
    apply sum_le_sum
    intro d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hinv : (d : ℝ)⁻¹ ≤ 1 := by
      have := inv_anti₀ (show (0 : ℝ) < 1 by norm_num) hd1
      simpa using this
    exact mul_le_of_le_one_left (by positivity) hinv
  refine hcast.trans ?_
  have hsum : (∑ d ∈ Ico 1 D, gapCount x d) = cumCount x (D - 1) := by
    rw [show Ico 1 D = Ico 1 (D - 1 + 1) by rw [hx'], sum_gapCount_Ico x (D - 1)]
  rw [← Ico_one_eq_Icc_one_sub D, ← Nat.cast_sum, hsum]

/- ### (B1) Discrete Abel summation over gap classes -/

/-- **Abel transfer for the tail.** If every cumulative gap count up to `h ∈ [D, x]`
is at most `c·h`, then the reciprocal-weighted tail of the gaps above `D` is at most
`c·(1 + log x - log D)`. -/
theorem abel_tail_le (x D : ℕ) (hD : 1 ≤ D) (hDx : D < x) (c : ℝ) (hc : 0 ≤ c)
    (hcount : ∀ h : ℕ, D ≤ h → h ≤ x → (cumCount x h : ℝ) ≤ c * (h : ℝ)) :
    (∑ d ∈ Ico D x, ((d : ℝ)⁻¹) * (gapCount x d : ℝ))
      ≤ c * (1 + (Real.log (x : ℝ) - Real.log (D : ℝ))) := by
  classical
  have hX : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  let N : ℕ → ℝ := fun d => (gapCount x d : ℝ)
  let w : ℕ → ℝ := fun k => (k : ℝ)⁻¹ - (((k + 1 : ℕ)) : ℝ)⁻¹
  -- layer cake: `1/d = 1/x + ∑_{k ≥ d} (1/k - 1/(k+1))`
  have hlayer : ∀ d ∈ Ico D x, ((d : ℝ)⁻¹) * N d =
      (x : ℝ)⁻¹ * N d + ∑ k ∈ Ico D x, (if d ≤ k then w k else 0) * N d := by
    intro d hd
    obtain ⟨hdD, hdx⟩ := mem_Ico.mp hd
    have htel : (∑ k ∈ Ico d x, w k) = (d : ℝ)⁻¹ - (x : ℝ)⁻¹ :=
      telescope_inverse d x hdx.le
    have hset : (Ico D x).filter (fun k => d ≤ k) = Ico d x := by
      ext k
      simp only [mem_filter, mem_Ico]
      omega
    have hd1 : ((d : ℝ)⁻¹) = (x : ℝ)⁻¹ + ∑ k ∈ Ico D x, if d ≤ k then w k else 0 := by
      rw [← sum_filter, hset, htel]
      ring
    calc ((d : ℝ)⁻¹) * N d
        = ((x : ℝ)⁻¹ + ∑ k ∈ Ico D x, if d ≤ k then w k else 0) * N d := by rw [hd1]
      _ = (x : ℝ)⁻¹ * N d + (∑ k ∈ Ico D x, if d ≤ k then w k else 0) * N d := by ring
      _ = (x : ℝ)⁻¹ * N d + ∑ k ∈ Ico D x, (if d ≤ k then w k else 0) * N d := by
        rw [← sum_mul]
  have hE : (∑ d ∈ Ico D x, ((d : ℝ)⁻¹) * N d) =
      (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) +
        ∑ k ∈ Ico D x, w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d) := by
    calc (∑ d ∈ Ico D x, ((d : ℝ)⁻¹) * N d)
        = ∑ d ∈ Ico D x,
            ((x : ℝ)⁻¹ * N d + ∑ k ∈ Ico D x, (if d ≤ k then w k else 0) * N d) := by
          exact sum_congr rfl hlayer
      _ = (∑ d ∈ Ico D x, (x : ℝ)⁻¹ * N d) +
            ∑ d ∈ Ico D x, ∑ k ∈ Ico D x, (if d ≤ k then w k else 0) * N d :=
          sum_add_distrib
      _ = (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) +
            ∑ d ∈ Ico D x, ∑ k ∈ Ico D x, (if d ≤ k then w k else 0) * N d := by
          rw [mul_sum]
      _ = (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) +
            ∑ k ∈ Ico D x, ∑ d ∈ Ico D x, (if d ≤ k then w k else 0) * N d := by
          rw [sum_comm]
      _ = (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) +
            ∑ k ∈ Ico D x, w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d) := by
          congr 1
          apply sum_congr rfl
          intro k hk
          have hcongr : ∀ d ∈ Ico D x,
              (if d ≤ k then w k else 0) * N d = (if d ≤ k then w k * N d else 0) := by
            intro d _
            by_cases h : d ≤ k <;> simp [h]
          rw [sum_congr rfl hcongr, ← sum_filter, ← mul_sum]
  -- the `1/x` part
  have hfirst : (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) ≤ c := by
    have hsub : Ico D x ⊆ Ico 1 x := by
      intro d hd
      simp only [mem_Ico] at hd ⊢
      omega
    have h1 : (∑ d ∈ Ico D x, N d) ≤ (∑ d ∈ Ico 1 x, N d) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    have h2 : (∑ d ∈ Ico 1 x, N d) = (cumCount x (x - 1) : ℝ) := by
      have hn := sum_gapCount_Ico x (x - 1)
      rw [show x - 1 + 1 = x by omega] at hn
      rw [← Nat.cast_sum, hn]
    have h3 : (cumCount x (x - 1) : ℝ) ≤ c * ((x - 1 : ℕ) : ℝ) :=
      hcount (x - 1) (by omega) (by omega)
    have h4 : ((x - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.sub_le x 1
    have h5 : (∑ d ∈ Ico D x, N d) ≤ c * (x : ℝ) :=
      h1.trans (h2.le.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hc)))
    calc (x : ℝ)⁻¹ * (∑ d ∈ Ico D x, N d) ≤ (x : ℝ)⁻¹ * (c * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = c := by field_simp
  have hw_nonneg : ∀ k ∈ Ico D x, 0 ≤ w k := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (show 0 < k by have := (mem_Ico.mp hk).1; omega)
    dsimp only [w]
    apply sub_nonneg.mpr
    push_cast
    exact inv_anti₀ hkpos (by linarith)
  -- the Abel tail, term by term
  have hsecond : (∑ k ∈ Ico D x, w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d))
      ≤ c * (Real.log (x : ℝ) - Real.log (D : ℝ)) := by
    have hterm : ∀ k ∈ Ico D x,
        w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d) ≤ c * (((k + 1 : ℕ)) : ℝ)⁻¹ := by
      intro k hk
      obtain ⟨hkD, hkx⟩ := mem_Ico.mp hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hfib : (Ico D x).filter (fun d => d ≤ k) = Ico D (k + 1) := by
        ext d
        simp only [mem_filter, mem_Ico]
        omega
      have hsum_le : (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d) ≤ c * (k : ℝ) := by
        rw [hfib]
        have hsub : Ico D (k + 1) ⊆ Ico 1 (k + 1) := by
          intro d hd
          simp only [mem_Ico] at hd ⊢
          omega
        have h1 : (∑ d ∈ Ico D (k + 1), N d) ≤ (∑ d ∈ Ico 1 (k + 1), N d) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
        have h2 : (∑ d ∈ Ico 1 (k + 1), N d) = (cumCount x k : ℝ) := by
          rw [← Nat.cast_sum, sum_gapCount_Ico x k]
        exact h1.trans (h2.trans_le (hcount k hkD hkx.le))
      have hrel : (k : ℝ) * w k = (((k + 1 : ℕ)) : ℝ)⁻¹ := by
        dsimp only [w]
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hkpos.ne', hk1]
        ring
      calc w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d)
          ≤ w k * (c * (k : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (hw_nonneg k hk)
        _ = c * ((k : ℝ) * w k) := by ring
        _ = c * ((((k + 1 : ℕ)) : ℝ)⁻¹) := by rw [hrel]
    calc (∑ k ∈ Ico D x, w k * (∑ d ∈ (Ico D x).filter (fun d => d ≤ k), N d))
        ≤ ∑ k ∈ Ico D x, c * (((k + 1 : ℕ)) : ℝ)⁻¹ := sum_le_sum hterm
      _ = c * ∑ k ∈ Ico D x, (((k + 1 : ℕ)) : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ c * (Real.log (x : ℝ) - Real.log (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_Ico_le_log D x hD hDx.le) hc
  rw [hE]
  have hsum := add_le_add hfirst hsecond
  refine hsum.trans (le_of_eq ?_)
  ring

/- ### (B2) Band split + Abel transfer, with explicit constants -/

/-- **Band split + Abel transfer.**

Suppose that, for some `C` and cutoff `D ∈ [2, x)`,
* every cumulative gap count in the band is at most `C·(π' x / log x)·h` (`h ∈ [D, x]`),
* the gaps below `D` are at most `C·π' x·log D / log x` many,

then
`∑ p ∈ x.primesBelow, f p ≤ C · π' x · (1 + 1/log x)`.

The two logarithm weights `log D` (short band) and `log x - log D` (Abel tail)
add up to `log x`, which is why the constant `C` survives unchanged. -/
theorem band_abel_bound (x D : ℕ) (hD : 2 ≤ D) (hDx : D < x) (C : ℝ) (hC : 0 ≤ C)
    (hlog : 0 < Real.log (x : ℝ))
    (hband : ∀ h : ℕ, D ≤ h → h ≤ x →
      (cumCount x h : ℝ) ≤ C * ((π' x : ℝ) / Real.log (x : ℝ)) * (h : ℝ))
    (hshort : (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ)) ≤
      C * (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ))) :
    (∑ p ∈ x.primesBelow, f p) ≤ C * (π' x : ℝ) * (1 + 1 / Real.log (x : ℝ)) := by
  classical
  let c : ℝ := C * ((π' x : ℝ) / Real.log (x : ℝ))
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact mul_nonneg hC (div_nonneg (by positivity) hlog.le)
  have hcount : ∀ h : ℕ, D ≤ h → h ≤ x → (cumCount x h : ℝ) ≤ c * (h : ℝ) := by
    intro h h1 h2
    dsimp only [c]
    exact hband h h1 h2
  have htail := abel_tail_le x D (by omega) hDx c hc hcount
  have hs : (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ)) ≤
      C * (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ)) := hshort
  rw [pair_energy_gap,
    sum_Icc_one_split D x (by omega) hDx.le (fun d => ((d : ℝ)⁻¹) * (gapCount x d : ℝ))]
  have hsum := add_le_add hs htail
  refine hsum.trans (le_of_eq ?_)
  dsimp only [c]
  have hL : Real.log (x : ℝ) ≠ 0 := hlog.ne'
  field_simp
  ring


/- ### The two hypotheses and the reduction -/

/-- Uniform band count: for some cutoff `D` with eventually `2 ≤ D x` and `D x * D x ≤ x`, every
cumulative count of ordered prime pairs below `x` with gap `≤ h`, for `h ∈ [D x, x]`, is at most
`(π' x / log x) * h`. Constant exactly `1`. -/
def H1 : Prop := ∃ D : ℕ → ℕ, ∀ᶠ x : ℕ in atTop, 1 < x ∧ 2 ≤ D x ∧ D x * D x ≤ x ∧
  ∀ h : ℕ, D x ≤ h → h ≤ x →
    (cumCount x h : ℝ) ≤ (π' x : ℝ) / Real.log (x : ℝ) * (h : ℝ)

/-- Weighted short-gap energy up to `√x`: for some `D0` with eventually `D0 x * D0 x ≤ x`, for every
`D` with `D0 x ≤ D` and `D * D ≤ x`, the `1/d`-weighted count of ordered prime pairs below `x` with
gap `< D` is at most `π' x * log D / log x`. Constant exactly `1`.
(Only the scales below `√x`; the remaining scales are what `H1` supplies.) -/
def H2 : Prop := ∃ D0 : ℕ → ℕ, ∀ᶠ x : ℕ in atTop, 1 < x ∧ D0 x * D0 x ≤ x ∧
  ∀ D : ℕ, D0 x ≤ D → D * D ≤ x →
    (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ)) ≤
      (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ))

/-- `H1` and `H2` together give the open core `R2.H2`. Neither alone does: `H2` only bounds the
`1/d`-weighted energy of gaps below `√x` (about half of the total weight), and `H1` only bounds the
cumulative counts, so the Abel summation needs both. -/
theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H2 := by
  intro h1 h2 ε hε
  obtain ⟨D1, hD1⟩ := h1
  obtain ⟨D0, hD0⟩ := h2
  have hlogEv : ∀ᶠ x : ℕ in atTop, ε⁻¹ ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (ε⁻¹))
  filter_upwards [hD1, hD0, hlogEv] with x hx1 hx0 hlx
  obtain ⟨hx1gt, hD1a, hD1sq, hD1c⟩ := hx1
  obtain ⟨_, hD0sq, hD0c⟩ := hx0
  let D : ℕ := max (D1 x) (D0 x)
  have hDsq : D * D ≤ x := by
    rcases le_total (D1 x) (D0 x) with hle | hle
    · have hD : D = D0 x := by dsimp only [D]; exact max_eq_right hle
      rw [hD]; exact hD0sq
    · have hD : D = D1 x := by dsimp only [D]; exact max_eq_left hle
      rw [hD]; exact hD1sq
  have hD2le : 2 ≤ D := le_trans hD1a (le_max_left _ _)
  have hDx : D < x := by
    have h2 : D < D * D := by nlinarith
    omega
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx1gt)
  have hpi : (0 : ℝ) ≤ (π' x : ℝ) := by positivity
  have hband : ∀ h : ℕ, D ≤ h → h ≤ x →
      (cumCount x h : ℝ) ≤ 1 * ((π' x : ℝ) / Real.log (x : ℝ)) * (h : ℝ) := by
    intro h hh1 hh2
    have := hD1c h (le_trans (le_max_left _ _) hh1) hh2
    simpa using this
  have hshort : (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ)) ≤
      1 * (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ)) := by
    have h := hD0c D (le_max_right (D1 x) (D0 x)) hDsq
    calc (∑ d ∈ Icc 1 (D - 1), ((d : ℝ)⁻¹) * (gapCount x d : ℝ))
        ≤ (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ)) := h
      _ = 1 * (π' x : ℝ) * (Real.log (D : ℝ) / Real.log (x : ℝ)) := by ring
  have hb := band_abel_bound x D hD2le hDx 1 zero_le_one hlog hband hshort
  have hcoef : 1 + 1 / Real.log (x : ℝ) ≤ 1 + ε := by
    have h1l : 1 / Real.log (x : ℝ) ≤ ε := by
      rw [div_le_iff₀ hlog]
      have hm := mul_le_mul_of_nonneg_left hlx hε.le
      rw [mul_inv_cancel₀ hε.ne'] at hm
      linarith
    linarith
  calc (∑ p ∈ x.primesBelow, f p)
      ≤ 1 * (π' x : ℝ) * (1 + 1 / Real.log (x : ℝ)) := hb
    _ = (π' x : ℝ) * (1 + 1 / Real.log (x : ℝ)) := by ring
    _ ≤ (π' x : ℝ) * (1 + ε) := mul_le_mul_of_nonneg_left hcoef hpi
    _ = (1 + ε) * (π' x : ℝ) := by ring

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R3
