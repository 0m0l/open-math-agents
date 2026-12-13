import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2
import Mathlib

-- Credit: @TheBeems
/-!
# Compact ranges of factorial prime exponents

For `p² > n`, the exponent in `n!` is `⌊n/p⌋`. The other primes
contribute at most `π(√n)` values, negligible at the scale
`H = √(n / log n)`. Values below `aH` contribute at most `aH` terms.
Values above `bH` come from primes up to `√(n log n)/b`, so Chebyshev's
estimate bounds their count by `20H/b` for each fixed `b` and large `n`.

The two residuals ask for a uniform upper estimate on each compact band
of occupied values, on either side of `H`, with constants from Tao's
prime-interval heuristic. The complementary constants sum to `√(2π)`.
The large-prime valuation lemma and the explicit Chebyshev estimate are
adapted from the merged Erdős–Selfridge proof by @dk8827 and collaborators.
-/

namespace OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R2

open Filter Finset
open scoped BigOperators Topology

private noncomputable def scale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / Real.log n)

/-- Distinct quotients `n / p` realized by primes above `sqrt n`. -/
private def occupied (n : ℕ) : Finset ℕ :=
  ((Nat.primesLE n).filter fun p => n < p*p).image (fun p => n/p)

private noncomputable def lowerBand (a : ℝ) (n : ℕ) : Finset ℕ :=
  (occupied n).filter (fun j => a * scale n ≤ (j : ℝ) ∧ (j : ℝ) ≤ scale n)

private noncomputable def upperBand (b : ℝ) (n : ℕ) : Finset ℕ :=
  (occupied n).filter (fun j => scale n < (j : ℝ) ∧ (j : ℝ) ≤ b * scale n)

private noncomputable def below (a : ℝ) (n : ℕ) : Finset ℕ :=
  (occupied n).filter (fun j => (j : ℝ) < a * scale n)

private noncomputable def above (b : ℝ) (n : ℕ) : Finset ℕ :=
  (occupied n).filter (fun j => b * scale n < (j : ℝ))

/-- The contribution up to the scale `H` predicted by Tao's heuristic. -/
private noncomputable def lowerConstant : ℝ := ∫ t : ℝ in (0 : ℝ)..1, 1 - Real.exp (-2 / t^2)

private theorem large_factorization {p n : ℕ} (hp : p.Prime) (hn : n < p*p) :
    n.factorial.factorization p = n/p := by
  have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) (by simpa [pow_two] using hn)
  rw [Nat.factorization_factorial hp hl]
  norm_num

private theorem exponent_count (n : ℕ) :
    Erdos912.h n ≤ (Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊).card + (occupied n).card := by
  let e := n.factorial.factorization
  let P := Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊
  change e.frange.card ≤ P.card + (occupied n).card
  have hsub : e.frange ⊆ P.image e ∪ occupied n := by
    intro j hj
    obtain ⟨hnz, p, rfl⟩ := Finsupp.mem_frange.mp hj
    have hp : p.Prime := by
      by_contra h
      exact hnz (Nat.factorization_eq_zero_of_not_prime _ h)
    have hpn : p ≤ n := le_of_not_gt (fun h => hnz (Nat.factorization_factorial_eq_zero_of_lt h))
    by_cases h : n < p*p
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hp⟩, h⟩,
        (large_factorization hp h).symm⟩
    · have hpSq : (p : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast (show p^2 ≤ n by simpa [pow_two] using le_of_not_gt h)
      have hple : p ≤ ⌊Real.sqrt (n : ℝ)⌋₊ :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (Real.le_sqrt_of_sq_le hpSq)
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem e (Nat.mem_primesLE.mpr ⟨hple, hp⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le _))

private theorem occupied_partition (a b : ℝ) (n : ℕ) :
    (occupied n).card ≤ (below a n).card + (lowerBand a n).card +
      (upperBand b n).card + (above b n).card := by
  classical
  have hs : occupied n ⊆ below a n ∪ lowerBand a n ∪ upperBand b n ∪ above b n := by
    intro j hj
    by_cases h₁ : (j : ℝ) < a * scale n
    · have hJ : j ∈ below a n := Finset.mem_filter.mpr ⟨hj, h₁⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hJ))
    by_cases h₂ : (j : ℝ) ≤ scale n
    · have hJ : j ∈ lowerBand a n := Finset.mem_filter.mpr ⟨hj, le_of_not_gt h₁, h₂⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hJ))
    by_cases h₃ : (j : ℝ) ≤ b * scale n
    · have hJ : j ∈ upperBand b n := Finset.mem_filter.mpr ⟨hj, lt_of_not_ge h₂, h₃⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hJ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, lt_of_not_ge h₃⟩)
  calc
    (occupied n).card ≤ (below a n ∪ lowerBand a n ∪ upperBand b n ∪ above b n).card :=
      Finset.card_le_card hs
    _ ≤ (below a n ∪ lowerBand a n ∪ upperBand b n).card + (above b n).card :=
      Finset.card_union_le _ _
    _ ≤ ((below a n ∪ lowerBand a n).card + (upperBand b n).card) + (above b n).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _

private theorem count_below {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ((below a n).card : ℝ) ≤ a * scale n := by
  have hnonneg : 0 ≤ a * scale n := mul_nonneg ha (Real.sqrt_nonneg _)
  have hs : below a n ⊆ Icc 1 ⌊a * scale n⌋₊ := by
    intro j hj
    obtain ⟨hJ, hJlo⟩ := Finset.mem_filter.mp hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hp0, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp0
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hpn hprime.pos,
      (Nat.le_floor_iff hnonneg).mpr hJlo.le⟩
  have hc : (below a n).card ≤ ⌊a * scale n⌋₊ := by
    simpa using Finset.card_le_card hs
  exact (show ((below a n).card : ℝ) ≤ ↑⌊a * scale n⌋₊ by exact_mod_cast hc).trans
    (Nat.floor_le hnonneg)

private theorem log_le_root {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have h : 0 < Real.sqrt x / 2 := by positivity
  have heq : Real.log (Real.sqrt x / 2) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h, heq, Real.log_two_lt_d9]

private theorem pi_upper {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5*x / Real.log x := by
  have hx' : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hroot : Real.sqrt x ≤ x / Real.log x := by
    apply (le_div_iff₀ hl).mpr
    calc
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left (log_le_root hx') (Real.sqrt_nonneg _)
      _ = x := by rw [← pow_two, Real.sq_sqrt hx'.le]
  have hp := Chebyshev.pi_le_log4_mul_div hx
  rw [Real.log_sqrt hx'.le] at hp
  have hl4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have he : Real.log 4 * x / (Real.log x / 2) = (2 * Real.log 4) * (x / Real.log x) := by ring
  rw [he] at hp
  have hmul := mul_le_mul_of_nonneg_right (show 2 * Real.log 4 ≤ 4 by linarith only [hl4])
    (div_nonneg hx'.le hl.le)
  rw [mul_div_assoc]
  linarith only [hp, hroot, hmul]

private theorem small_prime_bound {e : ℝ} (he : 0 < e) {n : ℕ} (hn : 2 ≤ n)
    (hL : (10/e)^2 ≤ Real.log (n : ℝ)) :
    ((Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊).card : ℝ) ≤ e * scale n := by
  let L := Real.log (n : ℝ)
  let Z := Real.sqrt L
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hL0 : 0 < L := Real.log_pos hn1
  have hZ0 : 0 < Z := Real.sqrt_pos.mpr hL0
  have hZsq : Z^2 = L := Real.sq_sqrt hL0.le
  have hroot : Real.sqrt (n : ℝ) = scale n * Z := by
    unfold scale Z L
    rw [Real.sqrt_div hn0.le, div_mul_cancel₀ _ hZ0.ne']
  have hOne : 1 < Real.sqrt (n : ℝ) := by
    by_contra hh
    have hs := Real.sq_sqrt hn0.le
    have hp := Real.sqrt_nonneg (n : ℝ)
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hp
    nlinarith only [hs, hle, le_of_not_gt hh, hn1]
  have hPi := pi_upper hOne
  rw [Real.log_sqrt hn0.le] at hPi
  have hb : 10/e ≤ Z := Real.le_sqrt_of_sq_le hL
  have heZ : 10 ≤ e*Z := by simpa [mul_comm] using (div_le_iff₀ he).mp hb
  rw [Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ 5 * Real.sqrt (n : ℝ) / (L/2) := hPi
    _ = (10/Z) * scale n := by rw [hroot, ← hZsq]; field_simp [hZ0.ne'] <;> ring
    _ ≤ e * scale n := mul_le_mul_of_nonneg_right ((div_le_iff₀ hZ0).mpr heZ)
      (Real.sqrt_nonneg _)

private theorem large_bin_bound {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n)
    (hL1 : 1 ≤ Real.log (n : ℝ)) (hLb : 4 * Real.log b ≤ Real.log (n : ℝ)) :
    ((above b n).card : ℝ) ≤ (20/b) * scale n := by
  let L := Real.log (n : ℝ)
  let X := Real.sqrt ((n : ℝ)*L)
  let H := scale n
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < L := by linarith only [hL1]
  have hb0 : 0 < b := by linarith
  have hH0 : 0 < H := Real.sqrt_pos.mpr (div_pos hn0 hL0)
  have hX0 : 0 < X := Real.sqrt_pos.mpr (mul_pos hn0 hL0)
  have hHsq : H^2 = (n : ℝ)/L := Real.sq_sqrt (div_nonneg hn0.le hL0.le)
  have hX : X = H*L := by
    have hroot : Real.sqrt (n : ℝ) = H * Real.sqrt L := by
      unfold H scale L
      rw [Real.sqrt_div hn0.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL0).ne']
    change Real.sqrt ((n : ℝ)*L) = _
    rw [Real.sqrt_mul hn0.le, hroot, mul_assoc, ← pow_two, Real.sq_sqrt hL0.le]
  have hXH : X*H = (n : ℝ) := by
    rw [hX, mul_comm H L, mul_assoc, ← pow_two, hHsq]
    field_simp [hL0.ne']
  have hsub : above b n ⊆ (Nat.primesLE ⌊X/b⌋₊).image (fun p => n/p) := by
    intro j hj
    obtain ⟨hJ, hjb⟩ := Finset.mem_filter.mp hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hp0, _⟩ := Finset.mem_filter.mp hp
    have hprime := (Nat.mem_primesLE.mp hp0).2
    have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hsize : ((n/p : ℕ) : ℝ)*(p : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n p
    have hmul := mul_le_mul_of_nonneg_right hjb.le hpR
    have hpX : (p : ℝ) ≤ X/b := by
      apply (le_div_iff₀ hb0).mpr
      apply (mul_le_mul_iff_right₀ hH0).mp
      rw [hXH]
      nlinarith only [hmul, hsize]
    exact Finset.mem_image.mpr ⟨p, Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (div_nonneg hX0.le hb0.le)).mpr hpX, hprime⟩, rfl⟩
  have hcard : (above b n).card ≤ Nat.primeCounting ⌊X/b⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hLog : L/4 ≤ Real.log (X/b) := by
    change L/4 ≤ Real.log (Real.sqrt ((n : ℝ)*L)/b)
    rw [Real.log_div hX0.ne' hb0.ne', Real.log_sqrt (mul_nonneg hn0.le hL0.le),
      Real.log_mul hn0.ne' hL0.ne']
    change L/4 ≤ (L + Real.log L)/2 - Real.log b
    linarith only [hLb, Real.log_nonneg hL1]
  have hLog0 : 0 < Real.log (X/b) := (div_pos hL0 (by norm_num : (0 : ℝ) < 4)).trans_le hLog
  have hx1 : 1 < X/b := by
    by_contra hh
    exact hLog0.not_ge (Real.log_nonpos (div_nonneg hX0.le hb0.le) (le_of_not_gt hh))
  calc
    ((above b n).card : ℝ) ≤ (Nat.primeCounting ⌊X/b⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ 5*(X/b) / Real.log (X/b) := pi_upper hx1
    _ ≤ (20/b)*H := by
      apply (div_le_iff₀ hLog0).mpr
      calc
        5*(X/b) = ((20/b)*H)*(L/4) := by rw [hX]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLog
          (mul_nonneg (div_nonneg (by norm_num) hb0.le) hH0.le)

/-- Compact bands of occupied values below the scale, with the heuristic
constant for the entire region up to that scale. -/
def H1 : Prop :=
  ∀ a e : ℝ, 0 < a → a ≤ 1 → 0 < e → ∀ᶠ n : ℕ in atTop,
    ((lowerBand a n).card : ℝ) ≤ (lowerConstant + e) * scale n

/-- Compact bands above the scale, with the complementary constant. -/
def H2 : Prop :=
  ∀ b e : ℝ, 1 < b → 0 < e → ∀ᶠ n : ℕ in atTop,
    ((upperBand b n).card : ℝ) ≤ (Real.sqrt (2*Real.pi) - lowerConstant + e) * scale n

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_variants_tao_R2.H1 := by
  intro h1 h2 ε hε
  let e := ε/5
  let a := min (1/2 : ℝ) e
  let b := max (2 : ℝ) (20/e)
  have he : 0 < e := by dsimp [e]; positivity
  have ha : 0 < a := lt_min (by norm_num) he
  have ha1 : a ≤ 1 := (min_le_left (1/2 : ℝ) e).trans (by norm_num)
  have hb : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left 2 (20/e))
  have hb0 : 0 < b := zero_lt_one.trans hb
  have heB : 20 ≤ b*e := (div_le_iff₀ he).mp (le_max_right 2 (20/e))
  have htail : 20/b ≤ e := (div_le_iff₀ hb0).mpr (by simpa [mul_comm] using heB)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1 a e ha ha1 he, h2 b e hb he,
    hlog.eventually_ge_atTop ((10/e)^2), hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (4 * Real.log b), eventually_ge_atTop 2] with n hl hu hL hL1 hLb hn
  have hp := small_prime_bound he hn hL
  have hbelow := (count_below ha.le n).trans
    (mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) e) (Real.sqrt_nonneg _))
  have habove := (large_bin_bound hb hn hL1 hLb).trans
    (mul_le_mul_of_nonneg_right htail (Real.sqrt_nonneg _))
  have hnat : Erdos912.h n ≤ (Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊).card +
      ((below a n).card + (lowerBand a n).card + (upperBand b n).card + (above b n).card) :=
    (exponent_count n).trans (Nat.add_le_add_left (occupied_partition a b n) _)
  have htotal : (Erdos912.h n : ℝ) ≤ (Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊).card +
      ((below a n).card + (lowerBand a n).card + (upperBand b n).card + (above b n).card : ℝ) := by
    exact_mod_cast hnat
  rw [← Real.sqrt_eq_rpow]
  change (Erdos912.h n : ℝ) ≤ (Real.sqrt (2*Real.pi) + ε)*scale n
  have heq : 5*e = ε := by dsimp [e]; ring
  nlinarith only [htotal, hp, hl, hu, habove, hbelow, congrArg (· * scale n) heq]

end OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R2
