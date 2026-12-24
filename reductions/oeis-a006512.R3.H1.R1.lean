import OMAReductions.R_oeis_a006512_R3

/-!
Reduction oeis-a006512.R3.H1.R1 of the rough shifted-prime lower bound H1 of oeis-a006512.R3.
Transforms the count S(z) of z-rough shifted primes n = p + 2 in (z^5/2, z^5] into the
sieved prime count over odd-prime moduli P_odd(z) = ∏_{2 < q ≤ z} q, establishes the exact Finset.sum_comm lower-bound
sieve inequality for any admissible weight w, and splits R3.H1 cleanly into Chebyshev
prime-count lower bound (H1), Rosser-Iwaniec lower-bound sieve weight existence at level
z^{12/5} (H2), and Bombieri-Vinogradov remainder bound at level z^{12/5} (H3).
-/

namespace OMA.R_oeis_a006512_R3_H1_R1

open Finset

section Helpers

private lemma coprime_add_two_iff {z p : ℕ} (hz : 5 ≤ z)
    (hp : p.Prime) (hlo : z ^ 5 / 2 - 2 < p) :
    Nat.Coprime (p + 2) (∏ q ∈ (Ioc 2 z).filter Nat.Prime, q) ↔
      ∀ q ∈ (p + 2).primeFactors, z < q := by
  let P := ∏ q ∈ (Ioc 2 z).filter Nat.Prime, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => by
    have := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hp_gt : 1560 < p := by
    have : 5 ^ 5 ≤ z ^ 5 := Nat.pow_le_pow_left hz 5
    omega
  have hp_ne2 : p ≠ 2 := by omega
  have hp_odd : ¬ 2 ∣ p + 2 := by
    have := hp.eq_two_or_odd.resolve_left hp_ne2
    omega
  constructor
  · intro hcop q hq
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact hp_odd hq_dvd
    have hq_gt2 : 2 < q := by have := hq_prime.two_le; omega
    by_contra! hle
    have hq_mem : q ∈ (Ioc 2 z).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq_gt2, hle⟩, hq_prime⟩
    have hq_P : q ∣ P := Finset.dvd_prod_of_mem _ hq_mem
    have hq_gcd : q ∣ Nat.gcd (p + 2) P := Nat.dvd_gcd hq_dvd hq_P
    rw [hcop] at hq_gcd
    exact hq_prime.not_dvd_one hq_gcd
  · intro hr
    by_contra hnc
    let g := Nat.gcd (p + 2) P
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have : P = 0 := by simpa [g, h0] using Nat.gcd_dvd_right (p + 2) P
      omega
    have hg_ne1 : g ≠ 1 := hnc
    let q := g.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hg_ne1
    have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
    have hq_p2 : q ∣ p + 2 := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
    have hq_P : q ∣ P := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
    have hq_gt : z < q := hr q (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_p2, by omega⟩)
    obtain ⟨r, hr_mem, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_P
    have hr_prime : r.Prime := (mem_filter.mp hr_mem).2
    have hr_le : r ≤ z := (mem_Ioc.mp (mem_filter.mp hr_mem).1).2
    have hqr_eq : q = r := (hr_prime.eq_one_or_self_of_dvd q hqr).resolve_left hq_prime.ne_one
    omega

private lemma shifted_prime_bij {z : ℕ} (hz : 5 ≤ z) :
    ((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter fun p : ℕ =>
      p.Prime ∧ Nat.Coprime (p + 2) (∏ q ∈ (Ioc 2 z).filter Nat.Prime, q)).card =
    ((Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card := by
  have hz5 : 3125 ≤ z ^ 5 := by
    have : 5 ^ 5 ≤ z ^ 5 := Nat.pow_le_pow_left hz 5
    omega
  refine Finset.card_bij (fun p _ => p + 2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp_ioc, hp_prime, hcop⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hp_ioc
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, by simpa using hp_prime, ?_⟩
    exact (coprime_add_two_iff hz hp_prime hlo).mp hcop
  · intro a _ b _ hab
    omega
  · intro n hn
    obtain ⟨hn_ioc, hn3, hp_sub, hr⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn_ioc
    refine ⟨n - 2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp_sub, ?_⟩, by omega⟩
    have hcop_rw : n - 2 + 2 = n := by omega
    exact (coprime_add_two_iff hz hp_sub (by omega)).mpr (by simpa [hcop_rw] using hr)

private lemma sieve_lower_bound (W : Finset ℕ) (P : ℕ) (hP : 0 < P) (w : ℕ → ℤ)
    (hw1 : w 1 = 1) (hwm : ∀ m : ℕ, 1 < m → m ∣ P → (∑ d ∈ m.divisors, w d) ≤ 0) :
    (∑ d ∈ P.divisors, w d * ((W.filter fun p => d ∣ p + 2).card : ℤ)) ≤
      ((W.filter fun p => Nat.Coprime (p + 2) P).card : ℤ) := by
  have hpoint : ∀ p ∈ W,
      (∑ d ∈ P.divisors, if d ∣ p + 2 then w d else 0) ≤
        (if Nat.Coprime (p + 2) P then (1 : ℤ) else 0) := by
    intro p _
    let g := Nat.gcd (p + 2) P
    have hg_dvd_P : g ∣ P := Nat.gcd_dvd_right _ _
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_P hP
    have hfilt : P.divisors.filter (fun d => d ∣ p + 2) = g.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, g]
      constructor
      · rintro ⟨⟨hdP, _⟩, hdp⟩
        exact ⟨Nat.dvd_gcd hdp hdP, hg_pos.ne'⟩
      · rintro ⟨hdg, _⟩
        exact ⟨⟨hdg.trans hg_dvd_P, hP.ne'⟩, hdg.trans (Nat.gcd_dvd_left _ _)⟩
    have hsum_eq : (∑ d ∈ P.divisors, if d ∣ p + 2 then w d else 0) = ∑ d ∈ g.divisors, w d := by
      rw [← Finset.sum_filter, hfilt]
    rw [hsum_eq]
    by_cases hcop : Nat.Coprime (p + 2) P
    · have hg1 : g = 1 := hcop
      rw [if_pos hcop, hg1]
      simp [hw1]
    · have hg1 : g ≠ 1 := hcop
      rw [if_neg hcop]
      exact hwm g (by omega) hg_dvd_P
  have hsum := Finset.sum_le_sum hpoint
  have hswap :
      (∑ p ∈ W, ∑ d ∈ P.divisors, if d ∣ p + 2 then w d else 0) =
        ∑ d ∈ P.divisors, w d * ((W.filter fun p => d ∣ p + 2).card : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrhs :
      (∑ p ∈ W, if Nat.Coprime (p + 2) P then (1 : ℤ) else 0) =
        ((W.filter fun p => Nat.Coprime (p + 2) P).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap, hrhs] at hsum
  exact hsum

private lemma weight_abs_lower (w : ℤ) (hw : w = 0 ∨ w = 1 ∨ w = -1) (x : ℝ) :
    -(|x|) ≤ (w : ℝ) * x := by
  rcases hw with rfl | rfl | rfl
  · simp [abs_nonneg]
  · simpa using neg_abs_le x
  · have h := le_abs_self x
    simpa using neg_le_neg h

end Helpers

def H1 : Prop :=
  ∃ c₁ z₁ : ℕ, 0 < c₁ ∧ ∀ z ≥ z₁,
    z ^ 5 ≤ c₁ * (Nat.log 2 (z + 1) + 1) *
      ((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter Nat.Prime).card

def H2 : Prop :=
  ∃ c₂ z₂ : ℕ, 0 < c₂ ∧ ∀ z ≥ z₂,
    let P := ∏ q ∈ (Ioc 2 z).filter Nat.Prime, q
    ∃ w : ℕ → ℤ, w 1 = 1 ∧ (∀ d : ℕ, w d = 0 ∨ w d = 1 ∨ w d = -1) ∧
      (∀ d : ℕ, z ^ 12 ≤ d ^ 5 → w d = 0) ∧
      (∀ m : ℕ, 1 < m → m ∣ P → (∑ d ∈ m.divisors, w d) ≤ 0) ∧
      (1 : ℝ) ≤ (c₂ : ℝ) * ((Nat.log 2 (z + 1) + 1 : ℕ) : ℝ) *
        (∑ d ∈ P.divisors, (w d : ℝ) / (d.totient : ℝ))

def H3 : Prop :=
  ∀ C Z₀ : ℕ, 0 < C → ∃ z₃ ≥ Z₀, ∀ z ≥ z₃,
    let P := ∏ q ∈ (Ioc 2 z).filter Nat.Prime, q
    let W := (Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter Nat.Prime
    (∑ d ∈ P.divisors.filter fun d => d ^ 5 < z ^ 12,
      |(((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter fun p => p.Prime ∧ d ∣ p + 2).card : ℝ) -
        (W.card : ℝ) / (d.totient : ℝ)|) *
      (C : ℝ) * (((Nat.log 2 (z + 1) + 1 : ℕ) : ℝ) ^ 2) ≤ (z ^ 5 : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006512_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨c₁, z₁, hc₁, hcheb⟩ := h1
  obtain ⟨c₂, z₂, hc₂, hsieve⟩ := h2
  obtain ⟨z₃, hz₃, hbv⟩ := h3 (2 * c₁ * c₂) (max z₁ (max z₂ 5)) (by positivity)
  refine ⟨2 * c₁ * c₂, z₃, by positivity, ?_⟩
  intro z hz
  have hz₁ : z₁ ≤ z := (le_max_left _ _).trans (hz₃.trans hz)
  have hz₂ : z₂ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans (hz₃.trans hz)
  have hz5 : 5 ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans (hz₃.trans hz)
  let P := ∏ q ∈ (Ioc 2 z).filter Nat.Prime, q
  let W := (Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter Nat.Prime
  let D := P.divisors.filter fun d => d ^ 5 < z ^ 12
  let L : ℕ := Nat.log 2 (z + 1) + 1
  let S := ((Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card
  change z ^ 5 ≤ 2 * c₁ * c₂ * L ^ 2 * S
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => by
    have := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hW_lb : z ^ 5 ≤ c₁ * L * W.card := hcheb z hz₁
  obtain ⟨w, hw1, hwbnd, hwsupp, hwm, hmain⟩ := hsieve z hz₂
  have herr_ub := hbv z hz
  change (∑ d ∈ D, |(((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter fun p => p.Prime ∧ d ∣ p + 2).card : ℝ) -
      (W.card : ℝ) / (d.totient : ℝ)|) * ((2 * c₁ * c₂ : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤ (z ^ 5 : ℝ) at herr_ub
  have hS_eq : S = (W.filter fun p => Nat.Coprime (p + 2) P).card := by
    dsimp only [S]
    rw [← shifted_prime_bij hz5]
    congr 1
    ext p
    simp only [W, mem_filter]
    tauto
  have hlb_int : (∑ d ∈ P.divisors, w d * ((W.filter fun p => d ∣ p + 2).card : ℤ)) ≤ (S : ℤ) := by
    rw [hS_eq]
    exact sieve_lower_bound W P hP_pos w hw1 hwm
  have hlb_real : (∑ d ∈ D, (w d : ℝ) * ((W.filter fun p => d ∣ p + 2).card : ℝ)) ≤ (S : ℝ) := by
    have hP_eq_D : (∑ d ∈ P.divisors, w d * ((W.filter fun p => d ∣ p + 2).card : ℤ)) =
        ∑ d ∈ D, w d * ((W.filter fun p => d ∣ p + 2).card : ℤ) := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun d hd hnd => ?_
      have hge : z ^ 12 ≤ d ^ 5 := by
        simp only [D, mem_filter] at hnd
        by_contra! hlt
        exact hnd ⟨hd, hlt⟩
      simp [hwsupp d hge]
    rw [hP_eq_D] at hlb_int
    exact_mod_cast hlb_int
  have hmain_D : (1 : ℝ) ≤ (c₂ : ℝ) * (L : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ)) := by
    have hsum_eq : (∑ d ∈ P.divisors, (w d : ℝ) / (d.totient : ℝ)) =
        ∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ) := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun d hd hnd => ?_
      have hge : z ^ 12 ≤ d ^ 5 := by
        simp only [D, mem_filter] at hnd
        by_contra! hlt
        exact hnd ⟨hd, hlt⟩
      simp [hwsupp d hge]
    change (1 : ℝ) ≤ (c₂ : ℝ) * (L : ℝ) * (∑ d ∈ P.divisors, (w d : ℝ) / (d.totient : ℝ)) at hmain
    rwa [hsum_eq] at hmain
  have hsplit :
      (W.card : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ)) -
        (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) ≤
      ∑ d ∈ D, (w d : ℝ) * ((W.filter fun p => d ∣ p + 2).card : ℝ) := by
    have hid :
        (W.card : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ)) =
          ∑ d ∈ D, (w d : ℝ) * ((W.card : ℝ) / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hid, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have hdiff := weight_abs_lower (w d) (hwbnd d)
      (((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ))
    linarith
  have herr_filt :
      (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) *
        ((2 * c₁ * c₂ : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤ (z ^ 5 : ℝ) := by
    have hcard_eq : ∀ d : ℕ, (W.filter fun p => d ∣ p + 2).card =
        ((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter fun p => p.Prime ∧ d ∣ p + 2).card := by
      intro d
      congr 1
      ext p
      simp only [W, mem_filter]
      tauto
    simpa only [hcard_eq] using herr_ub
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := Nat.succ_pos _
    exact_mod_cast this
  have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
  have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast hc₂
  have hW_real : (z ^ 5 : ℝ) ≤ (c₁ : ℝ) * (L : ℝ) * (W.card : ℝ) := by exact_mod_cast hW_lb
  have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hsum_nn : (0 : ℝ) ≤ ∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ) := by
    by_contra! hneg
    have hle : (c₂ : ℝ) * (L : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc2_pos.le hL_pos.le) hneg.le
    linarith
  have hprod :
      (z ^ 5 : ℝ) * (1 : ℝ) ≤
        ((c₁ : ℝ) * (L : ℝ) * (W.card : ℝ)) *
          ((c₂ : ℝ) * (L : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ))) :=
    mul_le_mul hW_real hmain_D zero_le_one (mul_nonneg (mul_nonneg hc1_pos.le hL_pos.le) hW_nn)
  have hprod_re :
      (z ^ 5 : ℝ) ≤
        (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 *
          ((W.card : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ))) := by
    linarith [show ((c₁ : ℝ) * (L : ℝ) * (W.card : ℝ)) *
        ((c₂ : ℝ) * (L : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ))) =
      (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 *
        ((W.card : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ))) by ring]
  have hK_pos : (0 : ℝ) < 2 * (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hS_ge_split :
      (W.card : ℝ) * (∑ d ∈ D, (w d : ℝ) / (d.totient : ℝ)) -
        (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) ≤
      (S : ℝ) := hsplit.trans hlb_real
  have hmul_S := mul_le_mul_of_nonneg_left hS_ge_split hK_pos.le
  have herr_re :
      2 * (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 *
        (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) ≤
      (z ^ 5 : ℝ) := by
    have hcast : ((2 * c₁ * c₂ : ℕ) : ℝ) = 2 * (c₁ : ℝ) * (c₂ : ℝ) := by push_cast; ring
    linarith [show (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) *
        ((2 * c₁ * c₂ : ℕ) : ℝ) * (L : ℝ) ^ 2 =
      2 * (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 *
        (∑ d ∈ D, |((W.filter fun p => d ∣ p + 2).card : ℝ) - (W.card : ℝ) / (d.totient : ℝ)|) by
      rw [hcast]; ring]
  have hfinal_real : (z ^ 5 : ℝ) ≤ ((2 * c₁ * c₂ * L ^ 2 * S : ℕ) : ℝ) := by
    have hcast : ((2 * c₁ * c₂ * L ^ 2 * S : ℕ) : ℝ) =
        2 * (c₁ : ℝ) * (c₂ : ℝ) * (L : ℝ) ^ 2 * (S : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  exact_mod_cast hfinal_real

end OMA.R_oeis_a006512_R3_H1_R1
