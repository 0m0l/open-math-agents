import OMAStatements.S_oeis_a345079
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
open Finset renaming range → 𝒜,mem_range → 𝒞,mem_filter → 𝒪,mem_image → 𝒲,sum_congr → 𝒵,sum_sub_distrib → 𝒾,card_image_of_injOn → 𝓃,card_le_card → 𝓅,sum_le_sum_of_subset_of_nonneg → 𝓊,sum_image → 𝓋,sum_filter → 𝓍,Ico → 𝓒,mem_image_of_mem → 𝓓,mem_Ico → 𝓗,mem_Icc → 𝓘,sum_ite_eq → 𝓙,eq_of_subset_of_card_le → 𝓛,sum_le_sum → 𝓣,sum_boole → 𝓦,sup'_le → 𝓩,le_sup' → 𝓪,le_inf' → 𝓫,inf'_le → 𝓬,Icc → 𝓮,sum_eq_zero → 𝓯,sum_subset → 𝓰,mem_coe → 𝓵,sum_neg_distrib → 𝓹,mem_union_right → 𝓺,mem_union_left → 𝓼,sum_eq_single → 𝓽,notMem_empty → 𝔂,card_range → 𝔃,sum_const → 𝔄,sum_range_succ → 𝔞,sum_mul → 𝔟,prod_singleton → 𝔡,prod_insert → 𝔢,not_nonempty_iff_eq_empty → 𝔣,mem_union → 𝔤,mem_singleton → 𝔥,mem_insert → 𝔦,max'_mem → 𝔧,le_max' → 𝔨
open Nat renaming mod_eq_of_lt → 𝒢,mul_le_mul_right → 𝒦,add_mod → 𝒩,coprime_iff_gcd_eq_one → 𝒬,le_div_iff_mul_le → 𝒯,div_lt_iff_lt_mul → 𝒰,mul_comm → 𝒱,add_mul → 𝒳,mod_mod → 𝒴,mul_mod → 𝒶,gcd_dvd_right → 𝒷,gcd_dvd_left → 𝒸,div_le_div_right → 𝒻,add_mod_right → 𝒽,mod_lt → 𝒿,forall_exists_prime_gt_and_modEq → 𝓀,dvd_one → 𝓁,coprime_two_left → 𝓂,eq_of_mul_eq_mul_right → 𝓆,sub_add_cancel → 𝓇,succ_pos → 𝓈,mul_pos → 𝓉,dvd_mod_iff → 𝓌,add_div_right → 𝓏,mul_div_le → 𝓐,mul_le_mul_left → 𝓑,odd_iff → 𝓔,dvd_sub → 𝓖,mod_self → 𝓚,add_mod_left → 𝓜,mul_div_cancel → 𝓢,add_mul_mod_self_right → 𝓥,le_of_dvd → 𝓧,div_add_mod → 𝓨,coprime_primes → 𝓱,totient_prime → 𝓲,div_eq_of_lt → 𝓳,mul_add → 𝓴,add_one_mul → 𝓶,mul_lt_mul_of_pos_right → 𝓷,zero_mod → 𝓾,card_Ico → 𝓿,card_Icc → 𝔀,dvd_of_mod_eq_zero → 𝔁,lt_succ_of_le → 𝔅,mul_mod_left → 𝔈,totient_mul → 𝔉,mul_sub_one → 𝔊,mul_ne_zero → 𝔍,mul_le_mul → 𝔎,dvd_gcd → 𝔐,mod_le → 𝔑
open Nat.ModEq renaming cancel_left_of_coprime → 𝓭,add_right → 𝓸,mul_left → 𝓻,cancel_right_of_coprime → 𝔛,add_left_cancel' → 𝔜
open Nat.Prime renaming eq_two_or_odd → 𝒹
open Polynomial renaming cyclotomic → 𝒥,cyclotomic_one → 𝓎,cyclotomic_two → 𝓠,prod_cyclotomic_eq_X_pow_sub_one → 𝔓,natDegree_cyclotomic → 𝔔,natDegree_add_eq_left_of_natDegree_lt → 𝔖,natDegree_X_sub_C → 𝔗,natDegree_X_pow → 𝔘,natDegree_X_add_C → 𝔙
open Set renaming InjOn → 𝔇


/-!
# Proof of OEIS A345079

Credit: @PrimordialAA

Every nonnegative integer k occurs as the spread (maximum minus minimum coefficient)
of the n-th cyclotomic polynomial for some n >= 1.

For k >= 4, write k = 2m or k = 2m + 1 with m >= 2. By Dirichlet's theorem on primes
in arithmetic progressions, we choose distinct odd primes p, q, r such that:
- p = 2 s m + 1 for some s >= 1 (i.e. p ≡ 1 (mod 2m)),
- q > 2 p with q ≡ 2 s (mod p) for k = 2m + 1, or q ≡ p - 2 s (mod p) for k = 2m,
- r > p q with 2 r ≡ -1 (mod p q).

Using the exact polynomial identities for Phi_{pq} and Phi_{pqr}, every coefficient of
Phi_{pqr} is expressed as a difference of two length-p arithmetic-progression windows
of step 2 of the coefficients of Phi_{pq} shifted by 2 q modulo p q. Analyzing these
windows gives exact maximum m + 1 (resp. m) and exact minimum -m, yielding spread
2m + 1 (resp. 2m). Small cases k <= 7 are handled explicitly.
-/

namespace OMA.A345079Proof

open Polynomial Finset OMA.S_oeis_a345079

/-! ### Part 1: Explicit coefficient formulas for Phi_{pq} and Phi_{pqr} -/

def rFn (p γ n : ℕ) : ℕ := (n * γ) % p

def hFn (p q γ n : ℕ) : ℤ :=
  if n < p * q ∧ rFn p γ n ≤ n / q then 1 else 0

def bFn (p q γ n : ℕ) : ℤ :=
  if n < p * q then
    if n = 0 then 1 else hFn p q γ n - hFn p q γ (n - 1)
  else 0

def evalC (p q γ K M : ℕ) : ℤ :=
  ∑ u ∈ 𝒜            p,
    ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
     (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0))

lemma rFn_lt {p γ n : ℕ} (hp : 0 < p) : rFn p γ n < p :=
  𝒿          _ hp

lemma rFn_sub_q {p q γ n : ℕ} (hp : 1 < p) (hγ : γ * q % p = 1) (hn : q ≤ n) :
    rFn p γ (n - q) = if rFn p γ n = 0 then p - 1 else rFn p γ n - 1 := by
  have hp0 : 0 < p := by omega
  have hmod : (rFn p γ (n - q) + 1) % p = rFn p γ n := by
    unfold rFn
    have h1 : (n - q) * γ + q * γ = n * γ := by
      rw [← 𝒳          , 𝓇                  hn]
    have h2 : (q * γ) % p = 1 := by rw [𝒱           ]; exact hγ
    calc (((n - q) * γ) % p + 1) % p
        = (((n - q) * γ) % p + (q * γ) % p) % p := by rw [h2]
      _ = ((n - q) * γ + q * γ) % p := (𝒩           _ _ _).symm
      _ = (n * γ) % p := by rw [h1]
  have hlt1 : rFn p γ (n - q) < p := rFn_lt hp0
  have hlt2 : rFn p γ n < p := rFn_lt hp0
  split_ifs with h0
  · rw [h0] at hmod
    have : rFn p γ (n - q) + 1 = p := by
      have hle : rFn p γ (n - q) + 1 ≤ p := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [𝒢                hlt] at hmod; omega
      · exact heq
    omega
  · have hlt : rFn p γ (n - q) + 1 < p := by
      by_contra hge
      have heq : rFn p γ (n - q) + 1 = p := by omega
      rw [heq, 𝓚           ] at hmod
      exact h0 hmod.symm
    rw [𝒢                hlt] at hmod
    omega
lemma hFn_sub_hFn_sub_q {p q γ n : ℕ} (hp : 1 < p) (hq : 0 < q) (hγ : γ * q % p = 1) :
    hFn p q γ n - (if q ≤ n then hFn p q γ (n - q) else 0) =
      if n < p * q then (if p ∣ n then 1 else 0)
      else if n < p * q + q then -1 else 0 := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime γ p := by
    rw [𝒬                         ]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (𝒸                γ p) q
    have h2 : Nat.gcd γ p ∣ p := 𝒷                 γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (𝓌               h2).mpr h1
    rw [hγ] at h3
    exact 𝓁.mp           h3
  have hdvd_iff : ∀ m, rFn p γ m = 0 ↔ p ∣ m := by
    intro m
    unfold rFn
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact hcop.symm.dvd_mul_right
  by_cases hlt : n < p * q
  · rw [if_pos hlt]
    by_cases hqn : q ≤ n
    · rw [if_pos hqn]
      have hlt' : n - q < p * q := by omega
      have hdiv : (n - q) / q = n / q - 1 := by
        have h := 𝓏                 (n - q) hq
        rw [𝓇                  hqn] at h
        exact Nat.eq_sub_of_add_eq h.symm
      have hdiv_lt : n / q < p := by
        rw [𝒰                     hq]; simpa [𝒱           ] using hlt
      have hdiv_pos : 1 ≤ n / q := by
        rw [𝒯                     hq]; simpa using hqn
      unfold hFn
      simp only [hlt, hlt', true_and]
      rw [rFn_sub_q hp hγ hqn, hdiv]
      by_cases hr0 : rFn p γ n = 0
      · rw [if_pos hr0, if_pos ((hdvd_iff n).mp hr0)]
        have h1 : rFn p γ n ≤ n / q := by omega
        have h2 : ¬ (p - 1 ≤ n / q - 1) := by omega
        simp [h1, h2]
      · rw [if_neg hr0, if_neg (mt (hdvd_iff n).mpr hr0)]
        have hiff : rFn p γ n ≤ n / q ↔ rFn p γ n - 1 ≤ n / q - 1 := by omega
        by_cases hle : rFn p γ n ≤ n / q
        · simp [hle, hiff.mp hle]
        · simp [hle, mt hiff.mpr hle]
    · rw [if_neg hqn]
      have hdiv0 : n / q = 0 := 𝓳                (by omega)
      unfold hFn
      simp only [hlt, true_and, hdiv0, Nat.le_zero, sub_zero, hdvd_iff]
  · rw [if_neg hlt]
    have hqn : q ≤ n := by nlinarith
    rw [if_pos hqn]
    have h1 : hFn p q γ n = 0 := by unfold hFn; simp [hlt]
    rw [h1, zero_sub]
    by_cases hlt2 : n < p * q + q
    · rw [if_pos hlt2]
      have hlt' : n - q < p * q := by omega
      have hdiv' : (n - q) / q = p - 1 := by
        have hlo : (p - 1) * q ≤ n - q := by
          have : (p - 1) * q + q = p * q := by
            cases p with
            | zero => omega
            | succ p' => simp [𝒳          ]
          omega
        have hhi : n - q < p * q := hlt'
        have : (n - q) / q < p := by rw [𝒰                     hq]; simpa [𝒱           ] using hhi
        have : p - 1 ≤ (n - q) / q := by rw [𝒯                     hq]; exact hlo
        omega
      have hrlt : rFn p γ (n - q) ≤ (n - q) / q := by
        rw [hdiv']; have := rFn_lt (n := n - q) (γ := γ) hp0; omega
      unfold hFn
      simp [hlt', hrlt]
    · rw [if_neg hlt2]
      have hge' : ¬ (n - q < p * q) := by omega
      unfold hFn
      simp [hge']

lemma poly_one_sub_pow_mul_geom {R : Type*} [CommRing R] (d k : ℕ) :
    (1 - (X : R[X]) ^ d) * (∑ i ∈ 𝒜            k, (X : R[X]) ^ (i * d)) = 1 - X ^ (k * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝔞                    , mul_add, ih]
    have hpow : X ^ d * X ^ (k * d) = (X : R[X]) ^ ((k + 1) * d) := by
      rw [← pow_add]; congr 1; ring
    linear_combination -hpow

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (P : R[X]) (d n : ℕ) :
    ((1 - X ^ d) * P).coeff n = P.coeff n - (if d ≤ n then P.coeff (n - d) else 0) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']

lemma cyclotomic_pq_mul_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * 𝒥                     (p * q) ℤ =
      (1 - X) * (1 - X ^ (p * q)) := by
  have hndvd : ¬ q ∣ p := by
    intro h
    exact hne ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hexp : expand ℤ q (cyclotomic p ℤ) = cyclotomic (p * q) ℤ * cyclotomic p ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hndvd ℤ
  have : Fact p.Prime := ⟨hp⟩
  have hcp : cyclotomic p ℤ = ∑ i ∈ 𝒜            p, X ^ i := cyclotomic_prime ℤ p
  have h1 : (1 - (X : ℤ[X])) * cyclotomic p ℤ = 1 - X ^ p := by
    rw [hcp]
    simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 p
  have h2 : (1 - (X : ℤ[X]) ^ q) * expand ℤ q (cyclotomic p ℤ) = 1 - X ^ (p * q) := by
    rw [hcp, map_sum]
    simp only [map_pow, expand_X, ← pow_mul, 𝒱            q]
    exact poly_one_sub_pow_mul_geom (R := ℤ) q p
  calc (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * cyclotomic (p * q) ℤ
      = ((1 - X) * cyclotomic p ℤ) * (1 - X ^ q) * cyclotomic (p * q) ℤ := by rw [h1]
    _ = (1 - X) * ((1 - X ^ q) * (cyclotomic (p * q) ℤ * cyclotomic p ℤ)) := by ring
    _ = (1 - X) * ((1 - X ^ q) * expand ℤ q (cyclotomic p ℤ)) := by rw [hexp]
    _ = (1 - X) * (1 - X ^ (p * q)) := by rw [h2]

lemma one_sub_X_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1 - (X : ℤ[X]) ^ d) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun P => P.coeff 0) h
  have hne : (0 : ℕ) ≠ d := by omega
  simp [coeff_X_pow, hne] at h0

lemma coeff_cyclotomic_pq {p q γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hγ : γ * q % p = 1) (n : ℕ) :
    (𝒥                     (p * q) ℤ).coeff n = bFn p q γ n := by
  have hp1 : 1 < p := hp.one_lt
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := hp.pos
  let H : ℤ[X] := ∑ i ∈ 𝒜            (p * q), C (hFn p q γ i) * X ^ i
  let B : ℤ[X] := ∑ i ∈ 𝒜            (p * q), C (bFn p q γ i) * X ^ i
  have hH_coeff : ∀ k, H.coeff k = hFn p q γ k := by
    intro k
    simp only [H, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [𝓙                 (𝒜            (p * q)) k]
    by_cases hk : k < p * q
    · simp [hk]
    · simp [hk, hFn]
  have hB_coeff : ∀ k, B.coeff k = bFn p q γ k := by
    intro k
    simp only [B, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [𝓙                 (𝒜            (p * q)) k]
    by_cases hk : k < p * q
    · simp [hk]
    · simp [hk, bFn]
  have h1 : (1 - X) * H = B - X ^ (p * q) := by
    ext k
    rw [show (1 - X : ℤ[X]) = 1 - X ^ 1 by simp, coeff_mul_one_sub_pow, coeff_sub, coeff_X_pow,
      hH_coeff, hH_coeff, hB_coeff]
    unfold bFn
    by_cases hk : k < p * q
    · have hne' : k ≠ p * q := by omega
      rw [if_pos hk, if_neg hne', sub_zero]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [if_pos, not_le.mpr (Nat.zero_lt_one), if_false, sub_zero]
        unfold hFn rFn
        have hpq : 0 < p * q := 𝓉           hp0 hq0
        simp [hpq]
      · have h1le : 1 ≤ k := by omega
        rw [if_neg hk0, if_pos h1le]
    · rw [if_neg hk]
      by_cases hkeq : k = p * q
      · subst hkeq
        have h1le : 1 ≤ p * q := 𝓉           hp0 hq0
        rw [if_pos h1le, if_pos rfl, zero_sub]
        have hlt1 : ¬ (p * q < p * q) := lt_irrefl _
        have hlt2 : p * q - 1 < p * q := by omega
        have hdiv : (p * q - 1) / q = p - 1 := by
          have hlo : (p - 1) * q ≤ p * q - 1 := by
            have : (p - 1) * q + q = p * q := by
              cases p with
              | zero => omega
              | succ p' => simp [𝒳          ]
            omega
          have h1' : (p * q - 1) / q < p := by
            rw [𝒰                     hq0]; simpa [𝒱           ] using hlt2
          have h2' : p - 1 ≤ (p * q - 1) / q := by
            rw [𝒯                     hq0]; exact hlo
          omega
        have hr : rFn p γ (p * q - 1) ≤ (p * q - 1) / q := by
          rw [hdiv]; have := rFn_lt (n := p * q - 1) (γ := γ) hp0; omega
        unfold hFn
        simp [hlt2, hr]
      · have hgt : p * q < k := by omega
        have h1le : 1 ≤ k := by omega
        rw [if_pos h1le, if_neg hkeq, sub_zero]
        have h1' : ¬ (k < p * q) := by omega
        have h2' : ¬ (k - 1 < p * q) := by omega
        unfold hFn
        simp [h1', h2']
  have h2 : (1 - X ^ q) * H =
      (∑ a ∈ 𝒜            q, (X : ℤ[X]) ^ (a * p)) -
      X ^ (p * q) * (∑ j ∈ 𝒜            q, (X : ℤ[X]) ^ j) := by
    ext k
    rw [coeff_mul_one_sub_pow, hH_coeff, hH_coeff, hFn_sub_hFn_sub_q hp1 hq0 hγ]
    rw [coeff_sub, finsetSum_coeff, coeff_X_pow_mul']
    have hsum1 : (∑ a ∈ 𝒜            q, ((X : ℤ[X]) ^ (a * p)).coeff k) =
        if k < p * q then (if p ∣ k then 1 else 0) else 0 := by
      simp only [coeff_X_pow]
      by_cases hk : k < p * q
      · rw [if_pos hk]
        by_cases hd : p ∣ k
        · rw [if_pos hd]
          obtain ⟨a, ha⟩ := hd
          have haq : a < q := by nlinarith
          rw [𝓽                    a]
          · rw [if_pos (by linarith)]
          · intro b _ hba
            rw [if_neg]; intro heq; apply hba
            have : b * p = a * p := by linarith
            exact 𝓆                          hp0 this
          · intro ha_mem; exact absurd (𝒞.mpr                haq) ha_mem
        · rw [if_neg hd]
          apply 𝓯                 
          intro b _
          rw [if_neg]
          intro heq
          exact hd ⟨b, by linarith⟩
      · rw [if_neg hk]
        apply 𝓯                 
        intro b hb
        rw [if_neg]
        have hbq : b < q := 𝒞.mp                hb
        have : b * p < p * q := by nlinarith
        omega
    have hsum2 : (if p * q ≤ k then (∑ j ∈ 𝒜            q, (X : ℤ[X]) ^ j).coeff (k - p * q) else 0) =
        if p * q ≤ k ∧ k < p * q + q then 1 else 0 := by
      by_cases hle : p * q ≤ k
      · rw [if_pos hle, finsetSum_coeff]
        simp only [coeff_X_pow]
        rw [𝓙                 (𝒜            q) (k - p * q)]
        by_cases hlt : k < p * q + q
        · have hsub : k - p * q < q := by omega
          simp [hle, hlt, hsub]
        · have hsub : ¬ (k - p * q < q) := by omega
          simp [hle, hlt, hsub]
      · simp [hle]
    rw [hsum1, hsum2]
    by_cases hk : k < p * q
    · have hnotle : ¬ (p * q ≤ k) := by omega
      simp [hk, hnotle]
    · have hle : p * q ≤ k := by omega
      by_cases hlt2 : k < p * q + q
      · simp [hk, hle, hlt2]
      · simp [hk, hle, hlt2]
  have h3 : (1 - X ^ p) * (1 - X ^ q) * B = (1 - X) * (1 - X ^ (p * q)) := by
    have hgeom1 : (1 - (X : ℤ[X]) ^ p) * (∑ a ∈ 𝒜            q, X ^ (a * p)) = 1 - X ^ (p * q) := by
      simpa [𝒱           ] using poly_one_sub_pow_mul_geom (R := ℤ) p q
    have hgeom2 : (1 - (X : ℤ[X])) * (∑ j ∈ 𝒜            q, X ^ j) = 1 - X ^ q := by
      simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 q
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H) =
        (1 - X) * (1 - X ^ (p * q)) - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
      rw [h2]
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X) *
            ((∑ a ∈ 𝒜            q, X ^ (a * p)) - X ^ (p * q) * ∑ j ∈ 𝒜            q, X ^ j)
          = (1 - X) * ((1 - X ^ p) * ∑ a ∈ 𝒜            q, X ^ (a * p)) -
            X ^ (p * q) * (1 - X ^ p) * ((1 - X) * ∑ j ∈ 𝒜            q, X ^ j) := by ring
        _ = (1 - X) * (1 - X ^ (p * q)) - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
            rw [hgeom1, hgeom2]
    have hmul' : (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H) =
        (1 - X ^ p) * (1 - X ^ q) * B - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X) * ((1 - X ^ q) * H)
          = (1 - X ^ p) * (1 - X ^ q) * ((1 - X) * H) := by ring
        _ = (1 - X ^ p) * (1 - X ^ q) * (B - X ^ (p * q)) := by rw [h1]
        _ = (1 - X ^ p) * (1 - X ^ q) * B - X ^ (p * q) * (1 - X ^ p) * (1 - X ^ q) := by ring
    linear_combination hmul - hmul'
  have hB_eq : B = 𝒥                     (p * q) ℤ := by
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) * B =
        (1 - X ^ p) * (1 - X ^ q) * 𝒥                     (p * q) ℤ := by
      rw [h3, cyclotomic_pq_mul_eq hp hq hne]
    exact mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero hp0) (one_sub_X_pow_ne_zero hq0)) hmul
  rw [← hB_eq, hB_coeff]

lemma coeff_cyclotomic_pqr {p q r γ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0) (k : ℕ) :
    (𝒥                     (p * q * r) ℤ).coeff k =
      evalC p q γ ((p * q - (2 * k) % (p * q)) % (p * q)) (k / r) := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hpq0 : 0 < p * q := 𝓉           hp0 hq0
  have hpne : p ≠ q := ne_of_lt hpq
  have hr_ndvd : ¬ r ∣ p * q := by
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have := 𝓧             hp0 h1; omega
    · have := 𝓧             hq0 h2; omega
  have hexp : expand ℤ r (cyclotomic (p * q) ℤ) =
      cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hr hr_ndvd ℤ
  have hrel : (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ =
      (1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ) := by
    calc (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ
        = (1 - X ^ p) * (1 - X ^ q) * cyclotomic (p * q) ℤ * cyclotomic (p * q * r) ℤ := by
          rw [cyclotomic_pq_mul_eq hp hq hpne]
      _ = (1 - X ^ p) * (1 - X ^ q) * (cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ) := by ring
      _ = (1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ) := by rw [hexp]
  let N := k
  let G : ℤ[X] := (∑ a ∈ 𝒜            (N + 1), (X : ℤ[X]) ^ (a * (p * q))) *
    ((1 - X ^ q) * ∑ j ∈ 𝒜            p, (X : ℤ[X]) ^ j)
  have hG_rel : (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * G =
      (1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q) := by
    have h1 : (1 - (X : ℤ[X]) ^ (p * q)) * ∑ a ∈ 𝒜            (N + 1), X ^ (a * (p * q)) =
        1 - X ^ ((N + 1) * (p * q)) := poly_one_sub_pow_mul_geom (R := ℤ) (p * q) (N + 1)
    have h2 : (1 - (X : ℤ[X])) * ∑ j ∈ 𝒜            p, X ^ j = 1 - X ^ p := by
      simpa using poly_one_sub_pow_mul_geom (R := ℤ) 1 p
    calc (1 - (X : ℤ[X])) * (1 - X ^ (p * q)) * G
        = ((1 - X ^ (p * q)) * ∑ a ∈ 𝒜            (N + 1), X ^ (a * (p * q))) *
          ((1 - X) * ∑ j ∈ 𝒜            p, X ^ j) * (1 - X ^ q) := by dsimp [G]; ring
      _ = (1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q) := by rw [h1, h2]
  have hpoly : (1 - (X : ℤ[X]) ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ =
      G * expand ℤ r (cyclotomic (p * q) ℤ) := by
    have hmul : (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) *
        ((1 - X ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ) =
        (1 - X ^ p) * (1 - X ^ q) * (G * expand ℤ r (cyclotomic (p * q) ℤ)) := by
      calc (1 - (X : ℤ[X]) ^ p) * (1 - X ^ q) *
            ((1 - X ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ)
          = ((1 - X ^ ((N + 1) * (p * q))) * (1 - X ^ p) * (1 - X ^ q)) *
            cyclotomic (p * q * r) ℤ := by ring
        _ = ((1 - X) * (1 - X ^ (p * q)) * G) * cyclotomic (p * q * r) ℤ := by rw [← hG_rel]
        _ = G * ((1 - X) * (1 - X ^ (p * q)) * cyclotomic (p * q * r) ℤ) := by ring
        _ = G * ((1 - X ^ p) * (1 - X ^ q) * expand ℤ r (cyclotomic (p * q) ℤ)) := by rw [hrel]
        _ = (1 - X ^ p) * (1 - X ^ q) * (G * expand ℤ r (cyclotomic (p * q) ℤ)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero hp0) (one_sub_X_pow_ne_zero hq0)) hmul
  have hk_lt : k < (N + 1) * (p * q) := by nlinarith
  have hcoeff_lhs : ((1 - (X : ℤ[X]) ^ ((N + 1) * (p * q))) * cyclotomic (p * q * r) ℤ).coeff k =
      (cyclotomic (p * q * r) ℤ).coeff k := by
    rw [coeff_mul_one_sub_pow, if_neg (not_le.mpr hk_lt), sub_zero]
  have hG_coeff : ∀ t, t ≤ k → G.coeff t =
      (if t % (p * q) < p then 1 else 0) -
      (if q ≤ t % (p * q) ∧ t % (p * q) < q + p then 1 else 0) := by
    intro t htk
    have ht_lt : t < (N + 1) * (p * q) := by omega
    have hdiv_lt : t / (p * q) < N + 1 := (𝒰                     hpq0).mpr ht_lt
    let F : ℤ[X] := (1 - X ^ q) * ∑ j ∈ 𝒜            p, (X : ℤ[X]) ^ j
    have hF_coeff : ∀ m, F.coeff m =
        (if m < p then 1 else 0) - (if q ≤ m ∧ m < q + p then 1 else 0) := by
      intro m
      dsimp [F]
      rw [coeff_mul_one_sub_pow, finsetSum_coeff]
      simp only [coeff_X_pow, 𝓙                , 𝒞               ]
      by_cases hqm : q ≤ m
      · rw [if_pos hqm, finsetSum_coeff]
        simp only [coeff_X_pow, 𝓙                , 𝒞               ]
        have : m - q < p ↔ m < q + p := by omega
        simp [hqm, this]
      · simp [hqm]
    have hF_zero : ∀ m, p * q ≤ m → F.coeff m = 0 := by
      intro m hm
      rw [hF_coeff]
      have h1 : ¬ (m < p) := by nlinarith
      have h2 : ¬ (m < q + p) := by nlinarith
      simp [h1, h2]
    change ((∑ a ∈ 𝒜            (N + 1), (X : ℤ[X]) ^ (a * (p * q))) * F).coeff t = _
    rw [𝔟             , finsetSum_coeff]
    simp only [coeff_X_pow_mul']
    rw [𝓽                    (t / (p * q))]
    · have hle : t / (p * q) * (p * q) ≤ t := by
        rw [𝒱           ]; exact 𝓐              t (p * q)
      have hsub : t - t / (p * q) * (p * q) = t % (p * q) := by
        have hdm := 𝓨               t (p * q)
        rw [𝒱           ] at hdm; omega
      rw [if_pos hle, hsub, hF_coeff]
    · intro a ha hne
      by_cases hle : a * (p * q) ≤ t
      · rw [if_pos hle]
        have hlt_a : a < t / (p * q) := by
          have : a ≤ t / (p * q) := (𝒯                     hpq0).mpr hle
          omega
        have hge : p * q ≤ t - a * (p * q) := by
          have h1 : a + 1 ≤ t / (p * q) := hlt_a
          have h2 : (a + 1) * (p * q) ≤ t / (p * q) * (p * q) := 𝒦                    (p * q) h1
          have h3 : t / (p * q) * (p * q) ≤ t := by rw [𝒱           ]; exact 𝓐              t (p * q)
          have h4 : a * (p * q) + p * q = (a + 1) * (p * q) := by ring
          omega
        exact hF_zero _ hge
      · rw [if_neg hle]
    · intro hmem; exact absurd (𝒞.mpr                hdiv_lt) hmem
  have hexp_coeff : ∀ m, (expand ℤ r (cyclotomic (p * q) ℤ)).coeff m =
      if r ∣ m then bFn p q γ (m / r) else 0 := by
    intro m
    by_cases hd : r ∣ m
    · rw [if_pos hd]
      obtain ⟨i, rfl⟩ := hd
      rw [coeff_expand_mul' hr0, Nat.mul_div_cancel_left _ hr0]
      exact coeff_cyclotomic_pq hp hq hpne hγ i
    · rw [if_neg hd]
      rw [coeff_expand hr0]
      simp [hd]
  rw [← hcoeff_lhs, hpoly, mul_comm G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum_i :
      (∑ x ∈ 𝒜            (k + 1), (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x)) =
      ∑ i ∈ 𝒜            (p * q),
        (if i ≤ k / r then bFn p q γ i * G.coeff (k - i * r) else 0) := by
    have h1 : (∑ x ∈ 𝒜            (k + 1), (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x)) =
        ∑ i ∈ 𝒜            (k / r + 1), bFn p q γ i * G.coeff (k - i * r) := by
      have hinj : ∀ i1 ∈ 𝒜            (k / r + 1), ∀ i2 ∈ 𝒜            (k / r + 1),
          i1 * r = i2 * r → i1 = i2 := fun i1 _ i2 _ heq => 𝓆                          hr0 heq
      have hsub : (𝒜            (k / r + 1)).image (fun i => i * r) ⊆ 𝒜            (k + 1) := by
        intro x hx
        rcases 𝒲.mp                hx with ⟨i, hi, rfl⟩
        rw [𝒞               ] at hi ⊢
        have h1 : i * r ≤ k / r * r := 𝒦                    r (by omega)
        have h2 : k / r * r ≤ k := by rw [𝒱           ]; exact 𝓐              k r
        omega
      symm
      calc ∑ i ∈ 𝒜            (k / r + 1), bFn p q γ i * G.coeff (k - i * r)
          = ∑ i ∈ 𝒜            (k / r + 1),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff (i * r) * G.coeff (k - i * r) := by
            apply 𝒵                rfl
            intro i _
            rw [hexp_coeff, if_pos (dvd_mul_left r i), 𝓢                  _ hr0]
        _ = ∑ x ∈ (𝒜            (k / r + 1)).image (fun i => i * r),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x) := by
            rw [𝓋                hinj]
        _ = ∑ x ∈ 𝒜            (k + 1),
              (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x * G.coeff (k - x) := by
            apply 𝓰                 hsub
            intro x hx hnot
            rw [hexp_coeff]
            by_cases hd : r ∣ x
            · exfalso; apply hnot
              obtain ⟨i, rfl⟩ := hd
              rw [𝒲               ]
              refine ⟨i, ?_, by ring⟩
              rw [𝒞               ] at hx ⊢
              have : i ≤ k / r := (𝒯                     hr0).mpr (by linarith)
              omega
            · simp [hd]
    rw [h1]
    have hzero : ∀ i, p * q ≤ i → bFn p q γ i = 0 := by
      intro i hi; unfold bFn; simp [not_lt.mpr hi]
    by_cases hkr : k / r < p * q
    · rw [← 𝓍                ]
      have hfilt : (𝒜            (p * q)).filter (fun i => i ≤ k / r) = 𝒜            (k / r + 1) := by
        ext i; simp only [𝒪                , 𝒞               ]; omega
      rw [hfilt]
    · have hsub : 𝒜            (p * q) ⊆ 𝒜            (k / r + 1) := by
        intro i hi; rw [𝒞               ] at hi ⊢; omega
      rw [← 𝓰                 hsub]
      · apply 𝒵                rfl
        intro i hi
        rw [𝒞               ] at hi
        rw [if_pos (by omega)]
      · intro i hi hnot
        rw [𝒞               ] at hnot
        rw [hzero i (by omega), zero_mul]
  rw [hsum_i]
  -- Now rewrite using 2 * r ≡ -1 (mod p * q)
  have h2K_aux : (2 * k + (p * q - (2 * k) % (p * q)) % (p * q)) % (p * q) = 0 := by
    have hlt := 𝒿          (2 * k) hpq0
    by_cases h0 : (2 * k) % (p * q) = 0
    · simp [h0]
    · have hsub_lt : p * q - (2 * k) % (p * q) < p * q := by omega
      rw [𝒢                hsub_lt, 𝒩          , 𝒢                hsub_lt]
      have : (2 * k) % (p * q) + (p * q - (2 * k) % (p * q)) = p * q := by omega
      rw [this, 𝓚           ]
  generalize (p * q - (2 * k) % (p * q)) % (p * q) = K at h2K_aux ⊢
  have hodd_pq : Nat.Coprime 2 (p * q) := by
    have hp2 : Nat.Coprime 2 p := hp.coprime_iff_not_dvd.mpr (by intro h; have := 𝓧             (by omega) h; omega) |>.symm
    have hq2 : Nat.Coprime 2 q := hq.coprime_iff_not_dvd.mpr (by intro h; have := 𝓧             (by omega) h; omega) |>.symm
    exact hp2.mul_right hq2
  have hmul2_cancel : ∀ a b : ℕ, (2 * a) % (p * q) = (2 * b) % (p * q) → a % (p * q) = b % (p * q) := by
    intro a b h
    have hmod : 2 * a ≡ 2 * b [MOD p * q] := h
    exact 𝓭                                hodd_pq.symm hmod
  have hkey : ∀ i u : ℕ, i < p * q → u < p * q → i * r ≤ k →
      ((k - i * r) % (p * q) = u ↔ i = (K + 2 * u) % (p * q)) := by
    intro i u hi hu hir
    have h2eq : (2 * (k - i * r)) % (p * q) = (2 * k + i) % (p * q) := by
      have hid : 2 * (k - i * r) + i * (2 * r + 1) = 2 * k + i := by
        have h1 : 2 * (k - i * r) + 2 * (i * r) = 2 * k := by omega
        linarith
      have h0 : (i * (2 * r + 1)) % (p * q) = 0 := by
        rw [𝒶          , hr2, mul_zero, 𝓾           ]
      calc (2 * (k - i * r)) % (p * q)
          = (2 * (k - i * r) + i * (2 * r + 1)) % (p * q) := by
            rw [𝒩          , h0, add_zero, 𝒴          ]
        _ = (2 * k + i) % (p * q) := by rw [hid]
    constructor
    · intro h
      have h1 : (2 * (k - i * r)) % (p * q) = (2 * u) % (p * q) := by
        rw [𝒶          , h, 𝒶           2 u, 𝒢                hu]
      rw [h2eq] at h1
      have h2 : (K + (2 * k + i)) % (p * q) = (K + 2 * u) % (p * q) := by
        rw [𝒩          , h1, ← 𝒩          ]
      have h3 : (K + (2 * k + i)) % (p * q) = i % (p * q) := by
        have hassoc : K + (2 * k + i) = (2 * k + K) + i := by ring
        rw [hassoc, 𝒩          , h2K_aux, zero_add, 𝒴          ]
      rw [h3, 𝒢                hi] at h2
      exact h2
    · intro h
      have h1 : (2 * k + i) % (p * q) = (2 * u) % (p * q) := by
        calc (2 * k + i) % (p * q)
            = (2 * k + (K + 2 * u) % (p * q)) % (p * q) := by rw [h]
          _ = (2 * k + (K + 2 * u)) % (p * q) := by rw [𝒩          , 𝒴          , ← 𝒩          ]
          _ = ((2 * k + K) + 2 * u) % (p * q) := by congr 1; ring
          _ = (2 * u) % (p * q) := by rw [𝒩          , h2K_aux, zero_add, 𝒴          ]
      rw [← h2eq] at h1
      have h2 := hmul2_cancel _ _ h1
      rw [𝒢                hu] at h2
      exact h2
  -- Split the sum over i into positive part (G = 1) and negative part (G = -1)
  have hsplit :
      (∑ i ∈ 𝒜            (p * q),
        if i ≤ k / r then bFn p q γ i * G.coeff (k - i * r) else 0) =
      (∑ i ∈ 𝒜            (p * q),
        if i ≤ k / r ∧ (k - i * r) % (p * q) < p then bFn p q γ i else 0) -
      (∑ i ∈ 𝒜            (p * q),
        if i ≤ k / r ∧ q ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < q + p
        then bFn p q γ i else 0) := by
    rw [← 𝒾                     ]
    apply 𝒵                rfl
    intro i _
    by_cases hle : i ≤ k / r
    · have hir : i * r ≤ k := by
        have h1 := 𝒦                    r hle
        have h2 : k / r * r ≤ k := by rw [𝒱           ]; exact 𝓐              k r
        omega
      rw [if_pos hle, hG_coeff (k - i * r) (Nat.sub_le _ _)]
      simp only [hle, true_and, mul_sub, mul_ite, mul_one, mul_zero]
    · simp [hle]
  -- Helper for both the positive (offset = 0) and negative (offset = q) sums
  have hbij_sum : ∀ offset : ℕ, offset + p ≤ p * q →
      (∑ i ∈ 𝒜            (p * q),
        if i ≤ k / r ∧ offset ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < offset + p
        then bFn p q γ i else 0) =
      ∑ u ∈ 𝒜            p,
        if (K + 2 * offset + 2 * u) % (p * q) ≤ k / r
        then bFn p q γ ((K + 2 * offset + 2 * u) % (p * q)) else 0 := by
    intro offset hoff
    have hinj : ∀ u1 ∈ 𝒜            p, ∀ u2 ∈ 𝒜            p,
        (K + 2 * offset + 2 * u1) % (p * q) = (K + 2 * offset + 2 * u2) % (p * q) → u1 = u2 := by
      intro u1 hu1 u2 hu2 heq
      rw [𝒞               ] at hu1 hu2
      have ha : ∀ u, (2 * k + (K + 2 * offset + 2 * u) % (p * q)) % (p * q) =
          (2 * (offset + u)) % (p * q) := by
        intro u
        calc (2 * k + (K + 2 * offset + 2 * u) % (p * q)) % (p * q)
            = (2 * k + (K + 2 * offset + 2 * u)) % (p * q) := by
              rw [𝒩          , 𝒴          , ← 𝒩          ]
          _ = ((2 * k + K) + 2 * (offset + u)) % (p * q) := by congr 1; ring
          _ = (2 * (offset + u)) % (p * q) := by rw [𝒩          , h2K_aux, zero_add, 𝒴          ]
      have h1 : (2 * (offset + u1)) % (p * q) = (2 * (offset + u2)) % (p * q) := by
        rw [← ha u1, ← ha u2, heq]
      have h2 := hmul2_cancel _ _ h1
      rw [𝒢                (by omega), 𝒢                (by omega)] at h2
      omega
    let g_off : ℕ → ℕ := fun u => (K + 2 * offset + 2 * u) % (p * q)
    let f_i : ℕ → ℤ := fun i => if i ≤ k / r then bFn p q γ i else 0
    have hsub : (𝒜            p).image g_off ⊆ 𝒜            (p * q) := by
      intro i hi
      rcases 𝒲.mp                hi with ⟨u, _, rfl⟩
      exact 𝒞.mpr                (𝒿          _ hpq0)
    have hsum_img : ∑ u ∈ 𝒜            p, f_i (g_off u) = ∑ i ∈ (𝒜            p).image g_off, f_i i :=
      (𝓋                (f := f_i) hinj).symm
    change _ = ∑ u ∈ 𝒜            p, f_i (g_off u)
    rw [hsum_img]
    symm
    rw [← 𝓰                 hsub]
    · apply 𝒵                rfl
      intro i hi
      rcases 𝒲.mp                hi with ⟨u, hu, rfl⟩
      rw [𝒞               ] at hu
      dsimp only [f_i, g_off]
      by_cases hle : (K + 2 * offset + 2 * u) % (p * q) ≤ k / r
      · have hir : (K + 2 * offset + 2 * u) % (p * q) * r ≤ k := by
          have h1 := 𝒦                    r hle
          have h2 : k / r * r ≤ k := by rw [𝒱           ]; exact 𝓐              k r
          omega
        have harg : (K + 2 * offset + 2 * u) % (p * q) = (K + 2 * (offset + u)) % (p * q) := by
          congr 1; ring
        have hrem := (hkey _ (offset + u) (𝒿          _ hpq0) (by omega) hir).mpr harg
        rw [if_pos hle, if_pos ⟨hle, by omega, by omega⟩]
      · rw [if_neg hle, if_neg (by intro h; exact hle h.1)]
    · intro i hi hnot
      rw [𝒞               ] at hi
      by_cases hcond : i ≤ k / r ∧ offset ≤ (k - i * r) % (p * q) ∧ (k - i * r) % (p * q) < offset + p
      · exfalso; apply hnot
        rw [𝒲               ]
        have hir : i * r ≤ k := by
          have h1 := 𝒦                    r hcond.1
          have h2 : k / r * r ≤ k := by rw [𝒱           ]; exact 𝓐              k r
          omega
        refine ⟨(k - i * r) % (p * q) - offset, 𝒞.mpr                (by omega), ?_⟩
        dsimp only [g_off]
        have heq := (hkey i ((k - i * r) % (p * q)) hi (by omega) hir).mp rfl
        have hadd : K + 2 * offset + 2 * ((k - i * r) % (p * q) - offset) =
            K + 2 * ((k - i * r) % (p * q)) := by omega
        rw [hadd, ← heq]
      · rw [if_neg hcond]
  rw [hsplit]
  unfold evalC
  rw [𝒾                     ]
  congr 1
  · have h0 := hbij_sum 0 (by nlinarith)
    simpa only [zero_le, true_and, zero_add, mul_zero, add_zero] using h0
  · exact hbij_sum q (by nlinarith)

/-! ### Part 2: Window bounds and full-period cancellation -/

def windowSum (p q γ K L : ℕ) : ℤ :=
  ∑ u ∈ 𝒜            L, bFn p q γ (K + 2 * u)

lemma hFn_eq_zero_or_one (p q γ n : ℕ) : hFn p q γ n = 0 ∨ hFn p q γ n = 1 := by
  unfold hFn; split_ifs <;> simp

lemma bFn_bounds (p q γ n : ℕ) : -1 ≤ bFn p q γ n ∧ bFn p q γ n ≤ 1 := by
  unfold bFn
  split_ifs
  · omega
  · rcases hFn_eq_zero_or_one p q γ n with h1 | h1 <;>
    rcases hFn_eq_zero_or_one p q γ (n - 1) with h2 | h2 <;> omega
  · omega

lemma bFn_eq_zero_of_ge_pq_sub_q {p q γ n : ℕ} (hp : 1 < p) (hq : 0 < q)
    (hn : (p - 1) * q + 1 ≤ n) : bFn p q γ n = 0 := by
  unfold bFn
  by_cases hlt : n < p * q
  · have hn0 : n ≠ 0 := by omega
    rw [if_pos hlt, if_neg hn0]
    have hdiv : ∀ t, (p - 1) * q ≤ t → t < p * q → t / q = p - 1 := by
      intro t hlo hhi
      have h1 : p - 1 ≤ t / q := (𝒯                     hq).mpr hlo
      have h2 : t / q < p := (𝒰                     hq).mpr (by simpa [𝒱           ] using hhi)
      omega
    have h1 : hFn p q γ n = 1 := by
      unfold hFn
      have hr1 := rFn_lt (p := p) (n := n) (γ := γ) (by omega)
      rw [if_pos ⟨hlt, by rw [hdiv n (by omega) hlt]; omega⟩]
    have h2 : hFn p q γ (n - 1) = 1 := by
      unfold hFn
      have hr2 := rFn_lt (p := p) (n := n - 1) (γ := γ) (by omega)
      rw [if_pos ⟨by omega, by rw [hdiv (n - 1) (by omega) (by omega)]; omega⟩]
    rw [h1, h2, sub_self]
  · rw [if_neg hlt]

lemma rFn_step2_inj {p γ K : ℕ} (_hp : 0 < p) (hodd : Nat.Coprime 2 p) (hγ : Nat.Coprime γ p) :
    ∀ u1 ∈ 𝒜            p, ∀ u2 ∈ 𝒜            p,
      rFn p γ (K + 2 * u1) = rFn p γ (K + 2 * u2) → u1 = u2 := by
  intro u1 hu1 u2 hu2 heq
  rw [𝒞               ] at hu1 hu2
  unfold rFn at heq
  have h1 : (K + 2 * u1) * γ ≡ (K + 2 * u2) * γ [MOD p] := heq
  have h2 : K + 2 * u1 ≡ K + 2 * u2 [MOD p] := 𝔛                                 hγ.symm h1
  have h3 : 2 * u1 ≡ 2 * u2 [MOD p] := 𝔜                          K h2
  have h4 : u1 ≡ u2 [MOD p] := 𝓭                                hodd.symm h3
  change u1 % p = u2 % p at h4
  rw [𝒢                hu1, 𝒢                hu2] at h4
  exact h4

lemma card_filter_rFn_le {p γ K L : ℕ} (hp : 0 < p) (hodd : Nat.Coprime 2 p)
    (hγ : Nat.Coprime γ p) (hL : L ≤ p) (P : ℕ → Prop) [DecidablePred P] :
    ((𝒜            L).filter (fun u => P (rFn p γ (K + 2 * u)))).card ≤
      ((𝒜            p).filter P).card := by
  have hinj : 𝔇         (fun u => rFn p γ (K + 2 * u))
      ↑((𝒜            L).filter (fun u => P (rFn p γ (K + 2 * u)))) := by
    intro u1 hu1 u2 hu2 heq
    simp only [𝓵             , 𝒪                , 𝒞               ] at hu1 hu2
    exact rFn_step2_inj hp hodd hγ u1 (𝒞.mpr                (by omega))
      u2 (𝒞.mpr                (by omega)) heq
  rw [← 𝓃                          hinj]
  apply 𝓅                  
  intro x hx
  rcases 𝒲.mp                hx with ⟨u, hu, rfl⟩
  simp only [𝒪                , 𝒞               ] at hu ⊢
  exact ⟨rFn_lt hp, hu.2⟩

lemma mod_eq_sub_of_ge {a p : ℕ} (h1 : p ≤ a) (h2 : a < 2 * p) : a % p = a - p := by
  rw [Nat.mod_eq_sub_mod h1, 𝒢                (by omega)]

lemma bFn_sub_bFn_add_2q_sum_zero {p q γ K : ℕ} (hp : 2 < p) (hq : 0 < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) :
    ∑ u ∈ 𝒜            p, (bFn p q γ (K + 2 * u) - bFn p q γ (K + 2 * q + 2 * u)) = 0 := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime γ p := by
    rw [𝒬                         ]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (𝒸                γ p) q
    have h2 : Nat.gcd γ p ∣ p := 𝒷                 γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (𝓌               h2).mpr h1
    rw [hγ] at h3
    exact 𝓁.mp           h3
  have hr_add_2q : ∀ n, rFn p γ (n + 2 * q) = (rFn p γ n + 2) % p := by
    intro n
    unfold rFn
    have h1 : (n + 2 * q) * γ = n * γ + 2 * (γ * q) := by ring
    rw [h1, 𝒩          , 𝒶           2 (γ * q), hγ, mul_one, 𝒴          , 𝒢                hp]
  have hdiff_h : ∀ n, n + 2 * q < p * q →
      hFn p q γ (n + 2 * q) - hFn p q γ n = if p - 2 ≤ rFn p γ n then 1 else 0 := by
    intro n hn
    have hdiv1 : n / q < p - 2 := by
      have : n < (p - 2) * q := by
        have hmul : (p - 2) * q + 2 * q = p * q := by
          have : p - 2 + 2 = p := by omega
          calc (p - 2) * q + 2 * q = (p - 2 + 2) * q := (𝒳           _ _ _).symm
            _ = p * q := by rw [this]
        omega
      rw [𝒰                     hq]; simpa [𝒱           ] using this
    have hdiv2 : (n + 2 * q) / q = n / q + 2 := by
      rw [Nat.add_mul_div_right _ _ hq]
    unfold hFn
    simp only [hn, show n < p * q by omega, true_and, hr_add_2q, hdiv2]
    have hrlt : rFn p γ n < p := rFn_lt hp0
    by_cases hge : p - 2 ≤ rFn p γ n
    · have h1 : (rFn p γ n + 2) % p = rFn p γ n + 2 - p := mod_eq_sub_of_ge (by omega) (by omega)
      rw [h1, if_pos hge]
      have ha1 : rFn p γ n + 2 - p ≤ 1 := by omega
      have ha : rFn p γ n + 2 - p ≤ n / q + 2 := le_trans ha1 (Nat.le_add_left 1 (n / q) |>.trans (Nat.le_succ _))
      have hb : ¬ (rFn p γ n ≤ n / q) := by omega
      simp [ha, hb]
    · have h1 : (rFn p γ n + 2) % p = rFn p γ n + 2 := 𝒢                (by omega)
      rw [h1, if_neg hge]
      have hiff : rFn p γ n + 2 ≤ n / q + 2 ↔ rFn p γ n ≤ n / q := by omega
      by_cases hle : rFn p γ n ≤ n / q
      · simp [hle, hiff.mpr hle]
      · simp [hle, mt hiff.mp hle]
  let rPrev : ℕ → ℕ := fun n => (rFn p γ n + p - γ) % p
  have hrPrev_eq : ∀ n, 1 ≤ n → rPrev n = rFn p γ (n - 1) := by
    intro n hn
    dsimp [rPrev]
    have h1 : (rFn p γ (n - 1) + γ) % p = rFn p γ n := by
      unfold rFn
      have : (n - 1) * γ + γ = n * γ := by
        rw [← 𝓶              , 𝓇                  hn]
      rw [← this, 𝒩          , 𝒴          , ← 𝒩          ]
    have hlt1 : rFn p γ (n - 1) < p := rFn_lt hp0
    rw [← h1]
    have h2 : ((rFn p γ (n - 1) + γ) % p + p - γ) % p = rFn p γ (n - 1) := by
      by_cases hsum : rFn p γ (n - 1) + γ < p
      · rw [𝒢                hsum]
        have : rFn p γ (n - 1) + γ + p - γ = rFn p γ (n - 1) + p := by omega
        rw [this, 𝒽                , 𝒢                hlt1]
      · have hmod : (rFn p γ (n - 1) + γ) % p = rFn p γ (n - 1) + γ - p :=
          mod_eq_sub_of_ge (by omega) (by omega)
        rw [hmod]
        have : rFn p γ (n - 1) + γ - p + p - γ = rFn p γ (n - 1) := by omega
        rw [this, 𝒢                hlt1]
    exact h2
  have hdiff_b : ∀ n, n + 2 * q < p * q →
      bFn p q γ n - bFn p q γ (n + 2 * q) =
        (if p - 2 ≤ rPrev n then 1 else 0) - (if p - 2 ≤ rFn p γ n then 1 else 0) := by
    intro n hn
    have hnlt : n < p * q := by omega
    have h2qne : n + 2 * q ≠ 0 := by omega
    unfold bFn
    rw [if_pos hnlt, if_pos hn, if_neg h2qne]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl]
      have hr0 : rFn p γ 0 = 0 := by unfold rFn; simp
      have hge0 : ¬ (p - 2 ≤ rFn p γ 0) := by omega
      rw [if_neg hge0, sub_zero]
      have h2q1 : hFn p q γ (2 * q) = 1 := by
        unfold hFn
        have hdiv : (2 * q) / q = 2 := by rw [𝓢                  _ hq]
        have hr2q : rFn p γ (2 * q) = 2 := by
          have := hr_add_2q 0
          rw [zero_add, hr0, zero_add, 𝒢                hp] at this
          exact this
        rw [if_pos ⟨by omega, by omega⟩]
      rw [zero_add, h2q1]
      have hprev : hFn p q γ (2 * q - 1) = if p - 2 ≤ rPrev 0 then 1 else 0 := by
        have hr1 : rFn p γ (2 * q - 1) = (rPrev 0 + 2) % p := by
          have hpr := hrPrev_eq (2 * q) (by omega)
          dsimp [rPrev] at hpr ⊢
          have hr2q : rFn p γ (2 * q) = 2 := by
            have := hr_add_2q 0
            rw [zero_add, hr0, zero_add, 𝒢                hp] at this
            exact this
          rw [← hpr, hr2q, hr0, zero_add, 𝒩          , 𝒴          , ← 𝒩          ]
          congr 1; omega
        have hdiv1 : (2 * q - 1) / q = 1 := by
          have hlo : 1 * q ≤ 2 * q - 1 := by omega
          have hhi : 2 * q - 1 < 2 * q := by omega
          have h1 : 1 ≤ (2 * q - 1) / q := (𝒯                     hq).mpr hlo
          have h2 : (2 * q - 1) / q < 2 := (𝒰                     hq).mpr (by omega)
          omega
        unfold hFn
        rw [hr1, hdiv1]
        have hlt_prev : rPrev 0 < p := 𝒿          _ hp0
        by_cases hge : p - 2 ≤ rPrev 0
        · have hmod : (rPrev 0 + 2) % p = rPrev 0 + 2 - p := mod_eq_sub_of_ge (by omega) (by omega)
          rw [hmod, if_pos hge, if_pos ⟨by omega, by omega⟩]
        · have hmod : (rPrev 0 + 2) % p = rPrev 0 + 2 := 𝒢                (by omega)
          rw [hmod, if_neg hge, if_neg (by omega)]
      linarith
    · rw [if_neg hn0]
      have h1 : n + 2 * q - 1 = (n - 1) + 2 * q := by omega
      rw [h1]
      have hd1 := hdiff_h n hn
      have hd2 := hdiff_h (n - 1) (by omega)
      rw [hrPrev_eq n (by omega)]
      linarith
  have hsum_eq :
      (∑ u ∈ 𝒜            p, (bFn p q γ (K + 2 * u) - bFn p q γ (K + 2 * q + 2 * u))) =
      (∑ u ∈ 𝒜            p, (if p - 2 ≤ rPrev (K + 2 * u) then (1 : ℤ) else 0)) -
      (∑ u ∈ 𝒜            p, (if p - 2 ≤ rFn p γ (K + 2 * u) then (1 : ℤ) else 0)) := by
    rw [← 𝒾                     ]
    apply 𝒵                rfl
    intro u hu
    rw [𝒞               ] at hu
    have harg : K + 2 * q + 2 * u = K + 2 * u + 2 * q := by ring
    rw [harg]
    exact hdiff_b (K + 2 * u) (by omega)
  rw [hsum_eq]
  have hcard_fn : ∀ f : ℕ → ℕ, (∀ u ∈ 𝒜            p, f u < p) →
      (∀ u1 ∈ 𝒜            p, ∀ u2 ∈ 𝒜            p, f u1 = f u2 → u1 = u2) →
      (∑ u ∈ 𝒜            p, (if p - 2 ≤ f u then (1 : ℤ) else 0)) =
      ∑ x ∈ 𝒜            p, (if p - 2 ≤ x then (1 : ℤ) else 0) := by
    intro f hlt hinj
    have himg : (𝒜            p).image f = 𝒜            p := by
      apply 𝓛                             
      · intro x hx
        rcases 𝒲.mp                hx with ⟨u, hu, rfl⟩
        exact 𝒞.mpr                (hlt u hu)
      · rw [𝓃                          (fun a ha b hb h => hinj a ha b hb h)]
    calc (∑ u ∈ 𝒜            p, (if p - 2 ≤ f u then (1 : ℤ) else 0))
        = ∑ x ∈ (𝒜            p).image f, (if p - 2 ≤ x then (1 : ℤ) else 0) :=
          (𝓋                (f := fun x => if p - 2 ≤ x then (1 : ℤ) else 0)
            (fun a ha b hb h => hinj a ha b hb h)).symm
      _ = ∑ x ∈ 𝒜            p, (if p - 2 ≤ x then (1 : ℤ) else 0) := by rw [himg]
  have h1 := hcard_fn (fun u => rPrev (K + 2 * u))
    (fun u _ => 𝒿          _ hp0)
    (by
      intro u1 hu1 u2 hu2 heq
      dsimp [rPrev] at heq
      have h1 : (rFn p γ (K + 2 * u1) + p - γ + γ) % p = (rFn p γ (K + 2 * u2) + p - γ + γ) % p := by
        rw [𝒩          , heq, ← 𝒩          ]
      have ha : ∀ u, (rFn p γ (K + 2 * u) + p - γ + γ) % p = rFn p γ (K + 2 * u) := by
        intro u
        have hlt := rFn_lt (n := K + 2 * u) (γ := γ) hp0
        have : rFn p γ (K + 2 * u) + p - γ + γ = rFn p γ (K + 2 * u) + p := by omega
        rw [this, 𝒽                , 𝒢                hlt]
      rw [ha u1, ha u2] at h1
      exact rFn_step2_inj hp0 hodd hcop u1 hu1 u2 hu2 h1)
  have h2 := hcard_fn (fun u => rFn p γ (K + 2 * u))
    (fun u _ => rFn_lt hp0)
    (rFn_step2_inj hp0 hodd hcop)
  rw [h1, h2, sub_self]

lemma windowSum_le_card_pos {p q γ K L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u < L, bFn p q γ (K + 2 * u) = 1 → P u) :
    windowSum p q γ K L ≤ (((𝒜            L).filter P).card : ℤ) := by
  unfold windowSum
  calc ∑ u ∈ 𝒜            L, bFn p q γ (K + 2 * u)
      ≤ ∑ u ∈ 𝒜            L, (if P u then (1 : ℤ) else 0) := by
        apply 𝓣                
        intro u hu
        rw [𝒞               ] at hu
        have hb := bFn_bounds p q γ (K + 2 * u)
        split_ifs with hp
        · exact hb.2
        · by_contra hgt
          have heq : bFn p q γ (K + 2 * u) = 1 := by omega
          exact hp (hP u hu heq)
    _ = (((𝒜            L).filter P).card : ℤ) := by
        rw [𝓦               ]

lemma neg_card_neg_le_windowSum {p q γ K L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u < L, bFn p q γ (K + 2 * u) = -1 → P u) :
    -(((𝒜            L).filter P).card : ℤ) ≤ windowSum p q γ K L := by
  unfold windowSum
  calc -(((𝒜            L).filter P).card : ℤ)
      = ∑ u ∈ 𝒜            L, (if P u then (-1 : ℤ) else 0) := by
        rw [← 𝓍                ]
        simp [𝔄               ]
    _ ≤ ∑ u ∈ 𝒜            L, bFn p q γ (K + 2 * u) := by
        apply 𝓣                
        intro u hu
        rw [𝒞               ] at hu
        have hb := bFn_bounds p q γ (K + 2 * u)
        split_ifs with hp
        · exact hb.1
        · by_contra hlt
          have heq : bFn p q γ (K + 2 * u) = -1 := by omega
          exact hp (hP u hu heq)

lemma rFn_pred_of_pos {p γ n : ℕ} (_hp : 0 < p) (hγ : γ < p) (hn : 1 ≤ n) :
    rFn p γ n = (rFn p γ (n - 1) + γ) % p := by
  unfold rFn
  have h1 : (n - 1) * γ + γ = n * γ := by
    rw [← 𝓶              , 𝓇                  hn]
  rw [← h1, 𝒩          , 𝒢                hγ]

lemma windowSum_case1_bounds {p q m s K L : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 1 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hL : L ≤ p) (hK : K + 2 * (L - 1) < p * q) :
    -(m : ℤ) ≤ windowSum p q (p - m) K L ∧ windowSum p q (p - m) K L ≤ (m : ℤ) + 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hm_lt : m < p := by nlinarith
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have hcop : Nat.Coprime (p - m) p := by
    have h1 : Nat.Coprime m p := by
      rw [𝒬                         ]
      have hd1 : Nat.gcd m p ∣ m := 𝒸                m p
      have hd2 : Nat.gcd m p ∣ p := 𝒷                 m p
      have hd3 : Nat.gcd m p ∣ 2 * s * m := dvd_mul_of_dvd_right hd1 (2 * s)
      have hd4 : Nat.gcd m p ∣ 1 := by
        have hsub : p - 2 * s * m = 1 := by omega
        rw [← hsub]; exact 𝓖           hd2 hd3
      exact 𝓁.mp           hd4
    rw [𝒬                         ]
    have hd1 : Nat.gcd (p - m) p ∣ p - m := 𝒸                _ _
    have hd2 : Nat.gcd (p - m) p ∣ p := 𝒷                 _ _
    have hd3 : Nat.gcd (p - m) p ∣ m := by
      have hsub : p - (p - m) = m := by omega
      have hdv := 𝓖           hd2 hd1
      rwa [hsub] at hdv
    have hd4 : Nat.gcd (p - m) p ∣ Nat.gcd m p := 𝔐           hd3 hd2
    rw [𝒬.mp                          h1] at hd4
    exact 𝓁.mp           hd4
  have hstep : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]
    symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [𝒩          , 𝒴          , ← 𝒩          ]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [𝒽                , 𝒢                hlt1]
  constructor
  · -- Lower bound: bFn = -1 implies p - m ≤ rFn
    have hneg : ∀ u < L, bFn p q (p - m) (K + 2 * u) = -1 → p - m ≤ rFn p (p - m) (K + 2 * u) := by
      intro u hu hb
      have hnlt : K + 2 * u < p * q := by omega
      have hn0 : K + 2 * u ≠ 0 := by
        intro h0; unfold bFn at hb; rw [if_pos hnlt, if_pos h0] at hb; omega
      unfold bFn at hb
      rw [if_pos hnlt, if_neg hn0] at hb
      have hh0 : hFn p q (p - m) (K + 2 * u) = 0 := by
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
      have hh1 : hFn p q (p - m) (K + 2 * u - 1) = 1 := by
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
      unfold hFn at hh0 hh1
      have hgt : (K + 2 * u) / q < rFn p (p - m) (K + 2 * u) := by
        by_contra hle; rw [if_pos ⟨hnlt, by omega⟩] at hh0; omega
      have hle : rFn p (p - m) (K + 2 * u - 1) ≤ (K + 2 * u - 1) / q := by
        by_contra hgt'; rw [if_neg (by omega)] at hh1; omega
      have hdiv : (K + 2 * u - 1) / q ≤ (K + 2 * u) / q := 𝒻                    (by omega)
      have hlt_prev : rFn p (p - m) (K + 2 * u - 1) < rFn p (p - m) (K + 2 * u) := by omega
      rw [hstep (K + 2 * u) (by omega)] at hlt_prev
      by_contra hsmall
      have hmod : (rFn p (p - m) (K + 2 * u) + m) % p = rFn p (p - m) (K + 2 * u) + m :=
        𝒢                (by omega)
      omega
    have hle1 := neg_card_neg_le_windowSum (p := p) (q := q) (γ := p - m) (K := K) (L := L)
      (fun u => p - m ≤ rFn p (p - m) (K + 2 * u)) hneg
    have hcard := card_filter_rFn_le (K := K) hp0 hodd hcop hL (fun x => p - m ≤ x)
    have hcard_m : ((𝒜            p).filter (fun x => p - m ≤ x)).card ≤ m := by
      have hsub : (𝒜            p).filter (fun x => p - m ≤ x) ⊆ 𝓒          (p - m) p := by
        intro x hx; simp only [𝒪                , 𝒞               , 𝓗             ] at hx ⊢; omega
      calc ((𝒜            p).filter (fun x => p - m ≤ x)).card
          ≤ (𝓒          (p - m) p).card := 𝓅                   hsub
        _ = p - (p - m) := 𝓿            _ _
        _ = m := by omega
    omega
  · -- Upper bound: bFn = 1 implies A ≤ rFn + m ∧ rFn ≤ A where A = (K + 2 * (L - 1)) / q
    by_cases hL0 : L = 0
    · subst hL0; unfold windowSum; simp; omega
    set A := (K + 2 * (L - 1)) / q
    have hpos : ∀ u < L, bFn p q (p - m) (K + 2 * u) = 1 →
        A ≤ rFn p (p - m) (K + 2 * u) + m ∧ rFn p (p - m) (K + 2 * u) ≤ A := by
      intro u hu hb
      have hnlt : K + 2 * u < p * q := by omega
      have hdiv_le : (K + 2 * u) / q ≤ A := 𝒻                    (by omega)
      have hdiv_ge : A ≤ (K + 2 * u) / q + 1 := by
        have h1 : K + 2 * (L - 1) < (K + 2 * u) + q := by omega
        have h2 : (K + 2 * (L - 1)) / q ≤ ((K + 2 * u) + q) / q := 𝒻                    (by omega)
        rw [𝓏                 _ hq0] at h2
        exact h2
      by_cases hn0 : K + 2 * u = 0
      · have hA0 : A = 0 := by
          have : K + 2 * (L - 1) < q := by omega
          exact 𝓳                this
        rw [hA0, hn0]; unfold rFn; simp
      · unfold bFn at hb
        rw [if_pos hnlt, if_neg hn0] at hb
        have hh1 : hFn p q (p - m) (K + 2 * u) = 1 := by
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
        have hh0 : hFn p q (p - m) (K + 2 * u - 1) = 0 := by
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q (p - m) (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh1 hh0
        have hr_le : rFn p (p - m) (K + 2 * u) ≤ (K + 2 * u) / q := by
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        have hr_prev_gt : (K + 2 * u - 1) / q < rFn p (p - m) (K + 2 * u - 1) := by
          by_contra hle; rw [if_pos ⟨by omega, by omega⟩] at hh0; omega
        have hdiv_prev : A ≤ (K + 2 * u - 1) / q + 1 := by
          have h1 : K + 2 * (L - 1) < (K + 2 * u - 1) + q := by omega
          have h2 : (K + 2 * (L - 1)) / q ≤ ((K + 2 * u - 1) + q) / q := 𝒻                    (by omega)
          rw [𝓏                 _ hq0] at h2
          exact h2
        rw [hstep (K + 2 * u) (by omega)] at hr_prev_gt
        have hmod_le : (rFn p (p - m) (K + 2 * u) + m) % p ≤ rFn p (p - m) (K + 2 * u) + m :=
          𝔑          _ _
        omega
    have hle1 := windowSum_le_card_pos (p := p) (q := q) (γ := p - m) (K := K) (L := L)
      (fun u => A ≤ rFn p (p - m) (K + 2 * u) + m ∧ rFn p (p - m) (K + 2 * u) ≤ A) hpos
    have hcard := card_filter_rFn_le (K := K) hp0 hodd hcop hL (fun x => A ≤ x + m ∧ x ≤ A)
    have hcard_m1 : ((𝒜            p).filter (fun x => A ≤ x + m ∧ x ≤ A)).card ≤ m + 1 := by
      have hsub : (𝒜            p).filter (fun x => A ≤ x + m ∧ x ≤ A) ⊆ 𝓮          (A - m) A := by
        intro x hx; simp only [𝒪                , 𝒞               , 𝓘             ] at hx ⊢; omega
      calc ((𝒜            p).filter (fun x => A ≤ x + m ∧ x ≤ A)).card
          ≤ (𝓮          (A - m) A).card := 𝓅                   hsub
        _ = A + 1 - (A - m) := 𝔀            _ _
        _ ≤ m + 1 := by omega
    omega
lemma windowSum_case2_le {p q m s K L : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : m * q % p = 1) (hL : L ≤ p) (hK : K + 2 * (L - 1) < p * q) :
    windowSum p q m K L ≤ (m : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hm_lt : m < p := by nlinarith
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have hcop : Nat.Coprime m p := by
    rw [𝒬                         ]
    have hd1 : Nat.gcd m p ∣ m := 𝒸                m p
    have hd2 : Nat.gcd m p ∣ p := 𝒷                 m p
    have hd3 : Nat.gcd m p ∣ 2 * s * m := dvd_mul_of_dvd_right hd1 (2 * s)
    have hd4 : Nat.gcd m p ∣ 1 := by
      have hsub : p - 2 * s * m = 1 := by omega
      rw [← hsub]; exact 𝓖           hd2 hd3
    exact 𝓁.mp           hd4
  have hr_Aq : ∀ A, A < p → rFn p m (A * q) = A := by
    intro A hA
    unfold rFn
    have h1 : A * q * m = A * (m * q) := by ring
    rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hA]
  have hpos : ∀ u < L, bFn p q m (K + 2 * u) = 1 → rFn p m (K + 2 * u) < m := by
    intro u hu hb
    have hnlt : K + 2 * u < p * q := by omega
    by_cases hn0 : K + 2 * u = 0
    · rw [hn0]; unfold rFn; simp; omega
    · unfold bFn at hb; rw [if_pos hnlt, if_neg hn0] at hb
      have hh1 : hFn p q m (K + 2 * u) = 1 := by
        rcases hFn_eq_zero_or_one p q m (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q m (K + 2 * u - 1) with h' | h' <;> omega
      have hh0 : hFn p q m (K + 2 * u - 1) = 0 := by
        rcases hFn_eq_zero_or_one p q m (K + 2 * u) with h | h <;>
        rcases hFn_eq_zero_or_one p q m (K + 2 * u - 1) with h' | h' <;> omega
      unfold hFn at hh1 hh0
      have hle : rFn p m (K + 2 * u) ≤ (K + 2 * u) / q := by
        by_contra hgt; rw [if_neg (by omega)] at hh1; omega
      have hgt : (K + 2 * u - 1) / q < rFn p m (K + 2 * u - 1) := by
        by_contra hle'; rw [if_pos ⟨by omega, by omega⟩] at hh0; omega
      by_cases hdvd : q ∣ K + 2 * u
      · obtain ⟨A, hA⟩ := hdvd
        rw [𝒱            q A] at hA
        have hA_lt : A < p := by nlinarith
        have hdiv2 : (K + 2 * u - 1) / q = A - 1 := by
          have hApos : 1 ≤ A := by
            by_contra h0
            have hA0 : A = 0 := by omega
            rw [hA0, zero_mul] at hA; exact hn0 hA
          have h1 : (A - 1) * q ≤ K + 2 * u - 1 := by
            have : (A - 1) * q + q = A * q := by
              cases A with | zero => omega | succ A' => simp [𝒳          ]
            omega
          have hlo : A - 1 ≤ (K + 2 * u - 1) / q := (𝒯                     hq0).mpr h1
          have hhi : (K + 2 * u - 1) / q < A := (𝒰                     hq0).mpr (by omega)
          omega
        have hr_val : rFn p m (K + 2 * u) = A := by rw [hA]; exact hr_Aq A hA_lt
        rw [hr_val]
        by_contra hge
        have hr_prev : rFn p m (K + 2 * u - 1) = A - m := by
          have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ K + 2 * u)
          rw [hr_val] at h1
          have hlt1 := rFn_lt (n := K + 2 * u - 1) (γ := m) hp0
          by_cases hsum : rFn p m (K + 2 * u - 1) + m < p
          · rw [𝒢                hsum] at h1; omega
          · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
        rw [hdiv2, hr_prev] at hgt
        omega
      · have hdiv_eq : (K + 2 * u - 1) / q = (K + 2 * u) / q := by
          have hmod_pos : 0 < (K + 2 * u) % q := Nat.pos_of_ne_zero (fun h => hdvd (𝔁                      h))
          have hdm := 𝓨               (K + 2 * u) q
          have hlo : (K + 2 * u) / q * q ≤ K + 2 * u - 1 := by rw [𝒱           ]; omega
          have hhi : K + 2 * u - 1 < ((K + 2 * u) / q + 1) * q := by
            have hltm := 𝒿          (K + 2 * u) hq0
            have : ((K + 2 * u) / q + 1) * q = q * ((K + 2 * u) / q) + q := by ring
            omega
          have h1 : (K + 2 * u) / q ≤ (K + 2 * u - 1) / q := (𝒯                     hq0).mpr hlo
          have h2 : (K + 2 * u - 1) / q < (K + 2 * u) / q + 1 := (𝒰                     hq0).mpr hhi
          omega
        have hlt_r : rFn p m (K + 2 * u) < rFn p m (K + 2 * u - 1) := by omega
        have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ K + 2 * u)
        have hlt1 := rFn_lt (n := K + 2 * u - 1) (γ := m) hp0
        by_cases hsum : rFn p m (K + 2 * u - 1) + m < p
        · rw [𝒢                hsum] at h1; omega
        · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
  have hle1 := windowSum_le_card_pos (p := p) (q := q) (γ := m) (K := K) (L := L)
    (fun u => rFn p m (K + 2 * u) < m) hpos
  have hcard := card_filter_rFn_le (K := K) hp0 hodd hcop hL (fun x => x < m)
  have hcard_m : ((𝒜            p).filter (fun x => x < m)).card ≤ m := by
    have hsub : (𝒜            p).filter (fun x => x < m) ⊆ 𝒜            m := by
      intro x hx; simp only [𝒪                , 𝒞               ] at hx ⊢; exact hx.2
    calc ((𝒜            p).filter (fun x => x < m)).card
        ≤ (𝒜            m).card := 𝓅                   hsub
      _ = m := 𝔃                 m
  omega

lemma windowSum_case2_ge {p q m s K L : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : m * q % p = 1) (hL : L ≤ p) (hK : K + 2 * (L - 1) < p * q) :
    -(m : ℤ) ≤ windowSum p q m K L := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hm_lt : m < p := by nlinarith
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have hcop : Nat.Coprime m p := by
    rw [𝒬                         ]
    have hd1 : Nat.gcd m p ∣ m := 𝒸                m p
    have hd2 : Nat.gcd m p ∣ p := 𝒷                 m p
    have hd3 : Nat.gcd m p ∣ 2 * s * m := dvd_mul_of_dvd_right hd1 (2 * s)
    have hd4 : Nat.gcd m p ∣ 1 := by
      have hsub : p - 2 * s * m = 1 := by omega
      rw [← hsub]; exact 𝓖           hd2 hd3
    exact 𝓁.mp           hd4
  have hr_Aq : ∀ A, A < p → rFn p m (A * q) = A := by
    intro A hA
    unfold rFn
    have h1 : A * q * m = A * (m * q) := by ring
    rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hA]
  have hr_step_s : ∀ n, rFn p m (n + 2 * s) = (rFn p m n + p - 1) % p := by
    intro n
    unfold rFn
    have hpm1 : p - 1 = 2 * s * m := by omega
    have h1 : (n + 2 * s) * m = n * m + (p - 1) := by rw [hpm1]; ring
    rw [h1, 𝒩          , 𝒢                (by omega : p - 1 < p)]
    have hsub : n * m % p + (p - 1) = n * m % p + p - 1 := by omega
    rw [hsub]
  by_cases hL0 : L = 0
  · subst hL0; unfold windowSum; simp
  set A := (K + 2 * (L - 1)) / q
  have hA_lt : A < p := by
    rw [𝒰                     hq0]; simpa [𝒱           ] using hK
  let Sneg := (𝒜            L).filter (fun u => bFn p q m (K + 2 * u) = -1)
  let Spos := (𝒜            L).filter (fun u => bFn p q m (K + 2 * u) = 1)
  have hsum_decomp : windowSum p q m K L = (Spos.card : ℤ) - (Sneg.card : ℤ) := by
    unfold windowSum
    have hsplit : ∀ u ∈ 𝒜            L,
        bFn p q m (K + 2 * u) =
          (if bFn p q m (K + 2 * u) = 1 then (1 : ℤ) else 0) -
          (if bFn p q m (K + 2 * u) = -1 then (1 : ℤ) else 0) := by
      intro u _
      have hb := bFn_bounds p q m (K + 2 * u)
      split_ifs <;> omega
    rw [𝒵                rfl hsplit, 𝒾                     , 𝓦               , 𝓦               ]
  have hneg_mem : ∀ u ∈ Sneg,
      A ≤ rFn p m (K + 2 * u) ∧ rFn p m (K + 2 * u) ≤ A + m ∧ K + 2 * u ≠ A * q := by
    intro u hu
    simp only [Sneg, 𝒪                , 𝒞               ] at hu
    rcases hu with ⟨huL, hb⟩
    have hnlt : K + 2 * u < p * q := by omega
    have hn0 : K + 2 * u ≠ 0 := by
      intro h0; unfold bFn at hb; rw [if_pos hnlt, if_pos h0] at hb; omega
    unfold bFn at hb; rw [if_pos hnlt, if_neg hn0] at hb
    have hh0 : hFn p q m (K + 2 * u) = 0 := by
      rcases hFn_eq_zero_or_one p q m (K + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q m (K + 2 * u - 1) with h' | h' <;> omega
    have hh1 : hFn p q m (K + 2 * u - 1) = 1 := by
      rcases hFn_eq_zero_or_one p q m (K + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q m (K + 2 * u - 1) with h' | h' <;> omega
    unfold hFn at hh0 hh1
    have hgt : (K + 2 * u) / q < rFn p m (K + 2 * u) := by
      by_contra hle; rw [if_pos ⟨hnlt, by omega⟩] at hh0; omega
    have hle : rFn p m (K + 2 * u - 1) ≤ (K + 2 * u - 1) / q := by
      by_contra hgt'; rw [if_neg (by omega)] at hh1; omega
    have hneAq : K + 2 * u ≠ A * q := by
      intro heq
      rw [heq, hr_Aq A hA_lt, 𝓢                  _ hq0] at hgt; omega
    have hdiv_ge : A ≤ (K + 2 * u) / q + 1 := by
      have h1 : K + 2 * (L - 1) < (K + 2 * u) + q := by omega
      have h2 : (K + 2 * (L - 1)) / q ≤ ((K + 2 * u) + q) / q := 𝒻                    (by omega)
      rw [𝓏                 _ hq0] at h2; exact h2
    have hr_eq : rFn p m (K + 2 * u) = (rFn p m (K + 2 * u - 1) + m) % p :=
      rFn_pred_of_pos hp0 hm_lt (by omega)
    have hmod_le : rFn p m (K + 2 * u) ≤ rFn p m (K + 2 * u - 1) + m := by
      rw [hr_eq]; exact 𝔑          _ _
    have hdiv_prev : (K + 2 * u - 1) / q ≤ A := 𝒻                    (by omega)
    exact ⟨by omega, by omega, hneAq⟩
  have hinjS : 𝔇         (fun u => rFn p m (K + 2 * u)) ↑Sneg := by
    intro u1 hu1 u2 hu2 heq
    simp only [𝓵             , Sneg, 𝒪                , 𝒞               ] at hu1 hu2
    exact rFn_step2_inj hp0 hodd hcop u1 (𝒞.mpr                (by omega))
      u2 (𝒞.mpr                (by omega)) heq
  have himg_sub : Sneg.image (fun u => rFn p m (K + 2 * u)) ⊆ 𝓮          A (A + m) := by
    intro x hx
    rcases 𝒲.mp                hx with ⟨u, hu, rfl⟩
    have hm1 := hneg_mem u hu
    exact 𝓘.mpr              ⟨hm1.1, hm1.2.1⟩
  have hcard_le : Sneg.card ≤ m + 1 := by
    rw [← 𝓃                          hinjS]
    calc (Sneg.image (fun u => rFn p m (K + 2 * u))).card
        ≤ (𝓮          A (A + m)).card := 𝓅                   himg_sub
      _ = m + 1 := by rw [𝔀           ]; omega
  by_cases hle_m : Sneg.card ≤ m
  · rw [hsum_decomp]; omega
  · have hcard_eq : Sneg.card = m + 1 := by omega
    have himg_eq : Sneg.image (fun u => rFn p m (K + 2 * u)) = 𝓮          A (A + m) := by
      apply 𝓛                              himg_sub
      rw [𝓃                          hinjS, hcard_eq, 𝔀           ]; omega
    have hAm_lt : A + m < p := by
      have hmem : A + m ∈ Sneg.image (fun u => rFn p m (K + 2 * u)) := by
        rw [himg_eq]; exact 𝓘.mpr              ⟨by omega, le_rfl⟩
      rcases 𝒲.mp                hmem with ⟨u, _, hu⟩
      rw [← hu]; exact rFn_lt hp0
    have huA_ex : ∃ uA ∈ Sneg, rFn p m (K + 2 * uA) = A := by
      have hmem : A ∈ Sneg.image (fun u => rFn p m (K + 2 * u)) := by
        rw [himg_eq]; exact 𝓘.mpr              ⟨le_rfl, by omega⟩
      exact 𝒲.mp                hmem
    have huM_ex : ∃ uM ∈ Sneg, rFn p m (K + 2 * uM) = A + m := by
      have hmem : A + m ∈ Sneg.image (fun u => rFn p m (K + 2 * u)) := by
        rw [himg_eq]; exact 𝓘.mpr              ⟨by omega, le_rfl⟩
      exact 𝒲.mp                hmem
    rcases huA_ex with ⟨uA, huA_mem, huA_r⟩
    rcases huM_ex with ⟨uM, huM_mem, huM_r⟩
    have huA_lt_L : uA < L := 𝒞.mp                (𝒪.mp                 huA_mem).1
    have huM_lt_L : uM < L := 𝒞.mp                (𝒪.mp                 huM_mem).1
    have huA_lt_Aq : K + 2 * uA < A * q := by
      have hb := (𝒪.mp                 huA_mem).2
      have hnlt : K + 2 * uA < p * q := by omega
      have hn0 : K + 2 * uA ≠ 0 := by
        intro h0; unfold bFn at hb; rw [if_pos hnlt, if_pos h0] at hb; omega
      unfold bFn at hb; rw [if_pos hnlt, if_neg hn0] at hb
      have hh0 : hFn p q m (K + 2 * uA) = 0 := by
        rcases hFn_eq_zero_or_one p q m (K + 2 * uA) with h | h <;>
        rcases hFn_eq_zero_or_one p q m (K + 2 * uA - 1) with h' | h' <;> omega
      unfold hFn at hh0
      have hgt : (K + 2 * uA) / q < A := by
        rw [← huA_r]; by_contra hle; rw [if_pos ⟨hnlt, by omega⟩] at hh0; omega
      by_contra hge
      have : A ≤ (K + 2 * uA) / q := (𝒯                     hq0).mpr (by omega)
      omega
    have hA_pos : 1 ≤ A := by
      by_contra h0
      have hA0 : A = 0 := by omega
      rw [hA0, zero_mul] at huA_lt_Aq; omega
    have huA_le_Aq_sub_p : K + 2 * uA + p ≤ A * q := by
      have hdvd : p ∣ A * q - (K + 2 * uA) := by
        have h1 : rFn p m (K + 2 * uA) = rFn p m (A * q) := by rw [huA_r, hr_Aq A hA_lt]
        unfold rFn at h1
        have h2 : (A * q - (K + 2 * uA)) * m % p = 0 := by
          have heq : (K + 2 * uA) * m + (A * q - (K + 2 * uA)) * m = A * q * m := by
            rw [← 𝒳          , Nat.add_sub_cancel' (le_of_lt huA_lt_Aq)]
          have hm1 : ((K + 2 * uA) * m + (A * q - (K + 2 * uA)) * m) % p = (K + 2 * uA) * m % p := by
            rw [heq, ← h1]
          rw [𝒩          ] at hm1
          have hlt1 := 𝒿          ((K + 2 * uA) * m) hp0
          have hlt2 := 𝒿          ((A * q - (K + 2 * uA)) * m) hp0
          by_contra hne0
          by_cases hsum : (K + 2 * uA) * m % p + (A * q - (K + 2 * uA)) * m % p < p
          · rw [𝒢                hsum] at hm1; omega
          · rw [mod_eq_sub_of_ge (by omega) (by omega)] at hm1; omega
        exact hcop.symm.dvd_mul_right.mp (𝔁                      h2)
      have hle := 𝓧             (by omega) hdvd
      omega
    have huM_gt_Aq : A * q < K + 2 * uM := by
      have hb := (𝒪.mp                 huM_mem).2
      have hnlt : K + 2 * uM < p * q := by omega
      have hn0 : K + 2 * uM ≠ 0 := by
        intro h0; unfold bFn at hb; rw [if_pos hnlt, if_pos h0] at hb; omega
      unfold bFn at hb; rw [if_pos hnlt, if_neg hn0] at hb
      have hh1 : hFn p q m (K + 2 * uM - 1) = 1 := by
        rcases hFn_eq_zero_or_one p q m (K + 2 * uM) with h | h <;>
        rcases hFn_eq_zero_or_one p q m (K + 2 * uM - 1) with h' | h' <;> omega
      unfold hFn at hh1
      have hle : rFn p m (K + 2 * uM - 1) ≤ (K + 2 * uM - 1) / q := by
        by_contra hgt; rw [if_neg (by omega)] at hh1; omega
      have hr_prev : rFn p m (K + 2 * uM - 1) = A := by
        have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ K + 2 * uM)
        rw [huM_r] at h1
        have hlt1 := rFn_lt (n := K + 2 * uM - 1) (γ := m) hp0
        by_cases hsum : rFn p m (K + 2 * uM - 1) + m < p
        · rw [𝒢                hsum] at h1; omega
        · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
      rw [hr_prev] at hle
      have h1 : A * q ≤ K + 2 * uM - 1 := (𝒯                     hq0).mp hle
      omega
    have huM_ge : uA + s * m + 1 ≤ uM := by
      have hp2 : p = 2 * (s * m) + 1 := by rw [hp_eq]; ring
      omega
    have hSpos_nonempty : Spos.Nonempty := by
      by_cases hAm : A ≤ m
      · refine ⟨uA + s, ?_⟩
        simp only [Spos, 𝒪                , 𝒞               ]
        have hu_lt : uA + s < L := by nlinarith
        refine ⟨hu_lt, ?_⟩
        have hnlt : K + 2 * (uA + s) < p * q := by omega
        have hn0 : K + 2 * (uA + s) ≠ 0 := by omega
        have hr_val : rFn p m (K + 2 * (uA + s)) = A - 1 := by
          have h1 : K + 2 * (uA + s) = (K + 2 * uA) + 2 * s := by ring
          rw [h1, hr_step_s, huA_r]
          have : A + p - 1 = p + (A - 1) := by omega
          rw [this, 𝓜               , 𝒢                (by omega)]
        have hr_prev : rFn p m (K + 2 * (uA + s) - 1) = A - 1 + p - m := by
          have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ K + 2 * (uA + s))
          rw [hr_val] at h1
          have hlt1 := rFn_lt (n := K + 2 * (uA + s) - 1) (γ := m) hp0
          by_cases hsum : rFn p m (K + 2 * (uA + s) - 1) + m < p
          · rw [𝒢                hsum] at h1; omega
          · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
        have hdiv_lt : K + 2 * (uA + s) < A * q := by nlinarith
        have hdiv_ge : (A - 1) * q ≤ K + 2 * (uA + s) - 1 := by
          have h1 : K + 2 * (L - 1) < (K + 2 * (uA + s) - 1) + q := by omega
          have h2 : A ≤ ((K + 2 * (uA + s) - 1) + q) / q := 𝒻                    (by omega)
          rw [𝓏                 _ hq0] at h2
          exact (𝒯                     hq0).mp (by omega)
        have hdiv1 : (K + 2 * (uA + s)) / q = A - 1 := by
          have h1 : A - 1 ≤ (K + 2 * (uA + s)) / q := (𝒯                     hq0).mpr (by omega)
          have h2 : (K + 2 * (uA + s)) / q < A := (𝒰                     hq0).mpr hdiv_lt
          omega
        have hdiv2 : (K + 2 * (uA + s) - 1) / q = A - 1 := by
          have h1 : A - 1 ≤ (K + 2 * (uA + s) - 1) / q := (𝒯                     hq0).mpr hdiv_ge
          have h2 : (K + 2 * (uA + s) - 1) / q < A := (𝒰                     hq0).mpr (by omega)
          omega
        unfold bFn hFn
        rw [if_pos hnlt, if_neg hn0, hr_val, hr_prev, hdiv1, hdiv2]
        rw [if_pos ⟨hnlt, le_rfl⟩, if_neg (by omega)]
        norm_num
      · have hL_large : p - s < L := by
          have hstep_j : ∀ j, j ≤ m → rFn p m (K + 2 * (uM + j * s)) = A + m - j := by
            intro j hj
            induction j with
            | zero => simpa using huM_r
            | succ j ih =>
              have h1 : K + 2 * (uM + (j + 1) * s) = (K + 2 * (uM + j * s)) + 2 * s := by ring
              rw [h1, hr_step_s, ih (by omega)]
              have : A + m - j + p - 1 = p + (A + m - (j + 1)) := by omega
              rw [this, 𝓜               , 𝒢                (by omega)]
          have h_ex : ∃ j < m, p - s ≤ uM + j * s ∧ uM + j * s < p := by
            have hs0 : 0 < s := by omega
            refine ⟨(p - 1 - uM) / s, ?_, ?_, ?_⟩
            · rw [𝒰                     hs0]
              have hpm : p - 1 = 2 * (s * m) := by
                have : 2 * s * m = 2 * (s * m) := by ring
                omega
              have hms : m * s = s * m := 𝒱            m s
              omega
            · have hdm := 𝓨               (p - 1 - uM) s
              have hmlt := 𝒿          (p - 1 - uM) hs0
              have hcomm : (p - 1 - uM) / s * s = s * ((p - 1 - uM) / s) := 𝒱            _ _
              omega
            · have hle := 𝓐              (p - 1 - uM) s
              have hcomm : (p - 1 - uM) / s * s = s * ((p - 1 - uM) / s) := 𝒱            _ _
              omega
          rcases h_ex with ⟨j, hjm, hjlo, hjhi⟩
          have hmem_img : A + m - j ∈ Sneg.image (fun u => rFn p m (K + 2 * u)) := by
            rw [himg_eq]; exact 𝓘.mpr              ⟨by omega, by omega⟩
          rcases 𝒲.mp                hmem_img with ⟨u', hu'_mem, hu'_r⟩
          have hu'_lt_L : u' < L := 𝒞.mp                (𝒪.mp                 hu'_mem).1
          have heq : u' = uM + j * s :=
            rFn_step2_inj hp0 hodd hcop u' (𝒞.mpr                (by omega))
              (uM + j * s) (𝒞.mpr                hjhi) (by rw [hu'_r, hstep_j j (by omega)])
          omega
        -- Clear unused hypotheses to keep tactic state lean
        clear hneg_mem hinjS himg_sub hcard_le hle_m himg_eq huA_mem huA_r huM_mem huM_r
          huA_lt_L huM_lt_L huA_lt_Aq huA_le_Aq_sub_p huM_gt_Aq huM_ge
        have hsmall_pos : ∀ u < L, rFn p m (K + 2 * u) < m → u ∈ Spos := by
          intro u huL hrlt_m
          simp only [Spos, 𝒪                , 𝒞               ]
          refine ⟨huL, ?_⟩
          have hnlt : K + 2 * u < p * q := by omega
          by_cases hn0 : K + 2 * u = 0
          · unfold bFn; rw [if_pos hnlt, if_pos hn0]
          · have hr_prev : rFn p m (K + 2 * u - 1) = rFn p m (K + 2 * u) + p - m := by
              have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ K + 2 * u)
              have hlt1 := rFn_lt (n := K + 2 * u - 1) (γ := m) hp0
              by_cases hsum : rFn p m (K + 2 * u - 1) + m < p
              · rw [𝒢                hsum] at h1; omega
              · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
            have hdiv1 : A - 1 ≤ (K + 2 * u) / q := by
              have h1 : K + 2 * (L - 1) < (K + 2 * u) + q := by omega
              have h2 : A ≤ ((K + 2 * u) + q) / q := 𝒻                    (by omega)
              rw [𝓏                 _ hq0] at h2; omega
            have hdiv2 : (K + 2 * u - 1) / q ≤ A := 𝒻                    (by omega)
            unfold bFn hFn
            rw [if_pos hnlt, if_neg hn0, hr_prev]
            rw [if_pos ⟨hnlt, by omega⟩, if_neg (by omega)]
            norm_num
        have himg_all : (𝒜            p).image (fun u => rFn p m (K + 2 * u)) = 𝒜            p := by
          apply 𝓛                             
          · intro x hx
            rcases 𝒲.mp                hx with ⟨u, _, rfl⟩
            exact 𝒞.mpr                (rFn_lt hp0)
          · rw [𝓃                          (fun a ha b hb h => rFn_step2_inj hp0 hodd hcop a ha b hb h)]
        have hu0_ex : ∃ u0 < p, rFn p m (K + 2 * u0) = 0 := by
          have hmem : 0 ∈ (𝒜            p).image (fun u => rFn p m (K + 2 * u)) := by
            rw [himg_all]; exact 𝒞.mpr                hp0
          rcases 𝒲.mp                hmem with ⟨u0, hu0, hr0⟩
          exact ⟨u0, 𝒞.mp                hu0, hr0⟩
        rcases hu0_ex with ⟨u0, hu0_lt, hu0_r⟩
        by_cases hu0L : u0 < L
        · exact ⟨u0, hsmall_pos u0 hu0L (by omega)⟩
        · have hs_le_u0 : s ≤ u0 := by
            have h2sm : 2 * s * m = 2 * (s * m) := by ring
            have h2s : 2 * s ≤ s * m := by
              calc 2 * s = s * 2 := 𝒱            _ _
                _ ≤ s * m := 𝓑                   s hm
            omega
          have hu1_lt : u0 - s < L := by omega
          have hu1_r : rFn p m (K + 2 * (u0 - s)) = 1 := by
            have h1 : K + 2 * u0 = (K + 2 * (u0 - s)) + 2 * s := by omega
            have h2 := hr_step_s (K + 2 * (u0 - s))
            rw [← h1, hu0_r] at h2
            have hlt1 := rFn_lt (n := K + 2 * (u0 - s)) (γ := m) hp0
            generalize rFn p m (K + 2 * (u0 - s)) = r at h2 hlt1 ⊢
            by_cases h0 : r = 0
            · rw [h0, zero_add, 𝒢                (by omega)] at h2; omega
            · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2; omega
          exact ⟨u0 - s, hsmall_pos (u0 - s) hu1_lt (by omega)⟩
    have hSpos_pos : 1 ≤ Spos.card := Finset.Nonempty.card_pos hSpos_nonempty
    rw [hsum_decomp, hcard_eq]; omega

lemma evalC_caseI_eq_windowSum {p q γ K M : ℕ} (hp : 2 < p) (hq : 2 * p < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) :
    ∃ K' L', L' ≤ p ∧ K' + 2 * (L' - 1) < p * q ∧ evalC p q γ K M = windowSum p q γ K' L' := by
  have hq0 : 0 < q := by omega
  have hmod_x : ∀ u < p, (K + 2 * u) % (p * q) = K + 2 * u := by
    intro u hu; exact 𝒢                (by omega)
  have hmod_y : ∀ u < p, (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u := by
    intro u hu; exact 𝒢                (by omega)
  by_cases hM : M < K + 2 * q
  · -- No y_u is ≤ M, so evalC = windowSum p q γ K L
    let L := if M < K then 0 else min p ((M - K) / 2 + 1)
    refine ⟨K, L, ?_, ?_, ?_⟩
    · dsimp [L]; split_ifs <;> omega
    · dsimp [L]; split_ifs <;> omega
    · unfold evalC windowSum
      have hiff : ∀ u < p, K + 2 * u ≤ M ↔ u < L := by
        intro u hu; dsimp [L]; split_ifs <;> omega
      have h1 : ∑ u ∈ 𝒜            p,
          ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
           (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0)) =
          ∑ u ∈ 𝒜            p, (if u < L then bFn p q γ (K + 2 * u) else 0) := by
        apply 𝒵                rfl
        intro u hu
        rw [𝒞               ] at hu
        have hy_gt : ¬ (K + 2 * q + 2 * u ≤ M) := by omega
        rw [hmod_x u hu, hmod_y u hu, if_neg hy_gt, sub_zero]
        by_cases hle : K + 2 * u ≤ M
        · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
        · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
      rw [h1, ← 𝓍                ]
      have hfilt : (𝒜            p).filter (fun u => u < L) = 𝒜            L := by
        ext u; simp only [𝒪                , 𝒞               ]
        have hLp : L ≤ p := by dsimp [L]; split_ifs <;> omega
        omega
      rw [hfilt]
  · -- All x_u ≤ M; rewrite using bFn_sub_bFn_add_2q_sum_zero!
    let L := min p ((M - (K + 2 * q)) / 2 + 1)
    have hLp : L ≤ p := Nat.min_le_left _ _
    have hiff : ∀ u < p, K + 2 * q + 2 * u ≤ M ↔ u < L := by
      intro u hu; dsimp [L]; omega
    have h1 : evalC p q γ K M =
        (∑ u ∈ 𝒜            p, bFn p q γ (K + 2 * u)) -
        (∑ u ∈ 𝒜            p, if u < L then bFn p q γ (K + 2 * q + 2 * u) else 0) := by
      unfold evalC
      rw [𝒾                     ]
      congr 1
      · apply 𝒵                rfl
        intro u hu; rw [𝒞               ] at hu
        rw [hmod_x u hu, if_pos (by omega)]
      · apply 𝒵                rfl
        intro u hu; rw [𝒞               ] at hu
        rw [hmod_y u hu]
        by_cases hle : K + 2 * q + 2 * u ≤ M
        · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
        · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
    have hzero := bFn_sub_bFn_add_2q_sum_zero hp hq0 hodd hγ hγlt hK
    rw [𝒾                     ] at hzero
    have hxeq : ∑ u ∈ 𝒜            p, bFn p q γ (K + 2 * u) =
        ∑ u ∈ 𝒜            p, bFn p q γ (K + 2 * q + 2 * u) := sub_eq_zero.mp hzero
    have heq_tail : evalC p q γ K M = windowSum p q γ (K + 2 * q + 2 * L) (p - L) := by
      rw [h1, hxeq, ← 𝒾                     ]
      have h2 : (∑ u ∈ 𝒜            p,
          (bFn p q γ (K + 2 * q + 2 * u) - if u < L then bFn p q γ (K + 2 * q + 2 * u) else 0)) =
          ∑ u ∈ 𝒜            p, (if L ≤ u then bFn p q γ (K + 2 * q + 2 * u) else 0) := by
        apply 𝒵                rfl
        intro u _; split_ifs <;> omega
      rw [h2, ← 𝓍                ]
      unfold windowSum
      have hinj : ∀ v1 ∈ 𝒜            (p - L), ∀ v2 ∈ 𝒜            (p - L),
          L + v1 = L + v2 → v1 = v2 := fun _ _ _ _ h => by omega
      have himg : (𝒜            (p - L)).image (fun v => L + v) = (𝒜            p).filter (fun u => L ≤ u) := by
        ext u
        simp only [𝒲               , 𝒞               , 𝒪                ]
        constructor
        · rintro ⟨v, hv, rfl⟩; omega
        · intro ⟨hup, hLu⟩; exact ⟨u - L, by omega, by omega⟩
      rw [← himg, 𝓋                hinj]
      apply 𝒵                rfl
      intro v _; congr 1; ring
    by_cases hL_eq : L = p
    · refine ⟨0, 0, by omega, by simp; exact ⟨by omega, hq0⟩, ?_⟩
      rw [heq_tail, hL_eq, Nat.sub_self]; unfold windowSum; simp
    · refine ⟨K + 2 * q + 2 * L, p - L, by omega, by omega, heq_tail⟩

lemma evalC_caseII_bounds {p q γ K M : ℕ} (hp : 4 < p) (hq : 2 * p < q)
    (hodd : Nat.Coprime 2 p) (hγ : γ * q % p = 1) (hγlt : γ < p)
    (hKlt : K < p * q) (hKge : p * q - 2 * q - 2 * (p - 1) ≤ K) :
    (-4 : ℤ) ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ 4 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpq0 : 0 < p * q := 𝓉           hp0 hq0
  have hpq_big : 2 * q + 2 * p < p * q := by nlinarith
  have hcop : Nat.Coprime γ p := by
    rw [𝒬                         ]
    have h1 : Nat.gcd γ p ∣ γ * q := dvd_mul_of_dvd_left (𝒸                γ p) q
    have h2 : Nat.gcd γ p ∣ p := 𝒷                 γ p
    have h3 : Nat.gcd γ p ∣ (γ * q) % p := (𝓌               h2).mpr h1
    rw [hγ] at h3; exact 𝓁.mp           h3
  have hr_mod_pq : ∀ n, rFn p γ (n % (p * q)) = rFn p γ n := by
    intro n
    unfold rFn
    have hd : p ∣ p * q := dvd_mul_right p q
    rw [𝒶          , Nat.mod_mod_of_dvd n hd, ← 𝒶          ]
  -- Helper: bound a masked sum ∑ u ∈ range p, (if x u ≤ M then bFn (x u) else 0) by bounding
  -- the number of residue classes mod p that can give bFn = +1 or bFn = -1.
  have hbound_sum : ∀ (K0 : ℕ) (B : ℕ) (Ppos Pneg : ℕ → Prop) [DecidablePred Ppos] [DecidablePred Pneg],
      ((𝒜            p).filter Ppos).card ≤ B →
      ((𝒜            p).filter Pneg).card ≤ B →
      (∀ u < p, bFn p q γ ((K0 + 2 * u) % (p * q)) = 1 → Ppos (rFn p γ (K0 + 2 * u))) →
      (∀ u < p, bFn p q γ ((K0 + 2 * u) % (p * q)) = -1 → Pneg (rFn p γ (K0 + 2 * u))) →
      -(B : ℤ) ≤ (∑ u ∈ 𝒜            p,
          if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) ∧
      (∑ u ∈ 𝒜            p,
          if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) ≤ (B : ℤ) := by
    intro K0 B Ppos Pneg _ _ hBpos hBneg hpos hneg
    constructor
    · calc -(B : ℤ)
          ≤ -(((𝒜            p).filter (fun u => Pneg (rFn p γ (K0 + 2 * u)))).card : ℤ) := by
            have := card_filter_rFn_le (K := K0) hp0 hodd hcop le_rfl Pneg; omega
        _ = ∑ u ∈ 𝒜            p, (if Pneg (rFn p γ (K0 + 2 * u)) then (-1 : ℤ) else 0) := by
            rw [← 𝓍                ]; simp [𝔄               ]
        _ ≤ ∑ u ∈ 𝒜            p,
              (if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0) := by
            apply 𝓣                
            intro u hu; rw [𝒞               ] at hu
            have hb := bFn_bounds p q γ ((K0 + 2 * u) % (p * q))
            split_ifs with h1 h2 h2
            · exact hb.1
            · norm_num
            · by_contra hlt
              have heq : bFn p q γ ((K0 + 2 * u) % (p * q)) = -1 := by omega
              exact h1 (hneg u hu heq)
            · norm_num
    · calc ∑ u ∈ 𝒜            p,
              (if (K0 + 2 * u) % (p * q) ≤ M then bFn p q γ ((K0 + 2 * u) % (p * q)) else 0)
          ≤ ∑ u ∈ 𝒜            p, (if Ppos (rFn p γ (K0 + 2 * u)) then (1 : ℤ) else 0) := by
            apply 𝓣                
            intro u hu; rw [𝒞               ] at hu
            have hb := bFn_bounds p q γ ((K0 + 2 * u) % (p * q))
            split_ifs with h1 h2 h2
            · exact hb.2
            · by_contra hgt
              have heq : bFn p q γ ((K0 + 2 * u) % (p * q)) = 1 := by omega
              exact h2 (hpos u hu heq)
            · norm_num
            · norm_num
        _ = (((𝒜            p).filter (fun u => Ppos (rFn p γ (K0 + 2 * u)))).card : ℤ) := by
            rw [𝓦               ]
        _ ≤ (B : ℤ) := by
            have := card_filter_rFn_le (K := K0) hp0 hodd hcop le_rfl Ppos; omega
  -- Helper: rFn(n - 1) expressed in terms of rFn(n)
  let rPrev : ℕ → ℕ := fun x => (x + p - γ) % p
  have hrPrev_eq : ∀ n, 1 ≤ n → rFn p γ (n - 1) = rPrev (rFn p γ n) := by
    intro n hn
    dsimp [rPrev]
    have h1 := rFn_pred_of_pos hp0 hγlt hn
    have hlt1 := rFn_lt (n := n - 1) (γ := γ) hp0
    rw [h1]
    generalize rFn p γ (n - 1) = x at hlt1 ⊢
    by_cases hsum : x + γ < p
    · rw [𝒢                hsum]
      have : x + γ + p - γ = x + p := by omega
      rw [this, 𝒽                , 𝒢                hlt1]
    · have hmod : (x + γ) % p = x + γ - p := mod_eq_sub_of_ge (by omega) (by omega)
      rw [hmod]
      have : x + γ - p + p - γ = x := by omega
      rw [this, 𝒢                hlt1]
  have hcard_rPrev : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((𝒜            p).filter (fun x => P (rPrev x))).card = ((𝒜            p).filter P).card := by
    intro P _
    have hinj : 𝔇         rPrev ↑((𝒜            p).filter (fun x => P (rPrev x))) := by
      intro x1 hx1 x2 hx2 heq
      simp only [𝓵             , 𝒪                , 𝒞               ] at hx1 hx2
      dsimp [rPrev] at heq
      have h1 : ((x1 + p - γ) % p + γ) % p = ((x2 + p - γ) % p + γ) % p := by rw [heq]
      have ha : ∀ x < p, ((x + p - γ) % p + γ) % p = x := by
        intro x hx
        rw [𝒩          , 𝒴          , ← 𝒩          ]
        have : x + p - γ + γ = x + p := by omega
        rw [this, 𝒽                , 𝒢                hx]
      rw [ha x1 hx1.1, ha x2 hx2.1] at h1; exact h1
    rw [← 𝓃                          hinj]
    congr 1
    ext y
    simp only [𝒲               , 𝒪                , 𝒞               ]
    constructor
    · rintro ⟨x, ⟨_, hPx⟩, rfl⟩
      exact ⟨𝒿          _ hp0, hPx⟩
    · intro ⟨hyp, hPy⟩
      have hback : rPrev ((y + γ) % p) = y := by
        dsimp [rPrev]
        by_cases hsum : y + γ < p
        · rw [𝒢                hsum]
          have : y + γ + p - γ = y + p := by omega
          rw [this, 𝒽                , 𝒢                hyp]
        · have hmod : (y + γ) % p = y + γ - p := mod_eq_sub_of_ge (by omega) (by omega)
          rw [hmod]
          have : y + γ - p + p - γ = y := by omega
          rw [this, 𝒢                hyp]
      refine ⟨(y + γ) % p, ⟨𝒿          _ hp0, ?_⟩, hback⟩
      rw [hback]; exact hPy
  -- Helper: if n < (c + 1) * q, then bFn n = 1 → rFn n ≤ c and bFn n = -1 → rPrev (rFn n) ≤ c
  have hsmall_n : ∀ (n c : ℕ), n < (c + 1) * q →
      (bFn p q γ n = 1 → rFn p γ n ≤ c) ∧ (bFn p q γ n = -1 → rPrev (rFn p γ n) ≤ c) := by
    intro n c hn
    have hdiv1 : n / q ≤ c := by
      have : n / q < c + 1 := (𝒰                     hq0).mpr hn; omega
    have hdiv2 : (n - 1) / q ≤ c := by
      have : (n - 1) / q ≤ n / q := 𝒻                    (by omega); omega
    constructor
    · intro hb
      by_cases hn0 : n = 0
      · rw [hn0]; unfold rFn; simp
      · unfold bFn at hb
        by_cases hnlt : n < p * q
        · rw [if_pos hnlt, if_neg hn0] at hb
          have hh1 : hFn p q γ n = 1 := by
            rcases hFn_eq_zero_or_one p q γ n with h | h <;>
            rcases hFn_eq_zero_or_one p q γ (n - 1) with h' | h' <;> omega
          unfold hFn at hh1
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        · rw [if_neg hnlt] at hb; omega
    · intro hb
      by_cases hn0 : n = 0
      · unfold bFn at hb; rw [if_pos (by omega), if_pos hn0] at hb; omega
      · unfold bFn at hb
        by_cases hnlt : n < p * q
        · rw [if_pos hnlt, if_neg hn0] at hb
          have hh1 : hFn p q γ (n - 1) = 1 := by
            rcases hFn_eq_zero_or_one p q γ n with h | h <;>
            rcases hFn_eq_zero_or_one p q γ (n - 1) with h' | h' <;> omega
          unfold hFn at hh1
          rw [← hrPrev_eq n (by omega)]
          by_contra hgt; rw [if_neg (by omega)] at hh1; omega
        · rw [if_neg hnlt] at hb; omega
  have hcard_le_c : ∀ c, ((𝒜            p).filter (fun x => x ≤ c)).card ≤ c + 1 := by
    intro c
    have hsub : (𝒜            p).filter (fun x => x ≤ c) ⊆ 𝒜            (c + 1) := by
      intro x hx; simp only [𝒪                , 𝒞               ] at hx ⊢; omega
    calc ((𝒜            p).filter (fun x => x ≤ c)).card
        ≤ (𝒜            (c + 1)).card := 𝓅                   hsub
      _ = c + 1 := 𝔃                 _
  unfold evalC
  rw [𝒾                     ]
  by_cases hKmid : K < p * q - 2 * p + 2
  · -- Subcase A: |Xsum| ≤ 2 and |Ysum| ≤ 2
    have hX := hbound_sum K 2 (fun x => p - 2 ≤ rPrev x) (fun x => p - 2 ≤ x)
      (by
        rw [hcard_rPrev]
        have hsub : (𝒜            p).filter (fun x => p - 2 ≤ x) ⊆ 𝓒          (p - 2) p := by
          intro x hx; simp only [𝒪                , 𝒞               , 𝓗             ] at hx ⊢; omega
        calc ((𝒜            p).filter (fun x => p - 2 ≤ x)).card
            ≤ (𝓒          (p - 2) p).card := 𝓅                   hsub
          _ = 2 := by rw [𝓿           ]; omega)
      (by
        have hsub : (𝒜            p).filter (fun x => p - 2 ≤ x) ⊆ 𝓒          (p - 2) p := by
          intro x hx; simp only [𝒪                , 𝒞               , 𝓗             ] at hx ⊢; omega
        calc ((𝒜            p).filter (fun x => p - 2 ≤ x)).card
            ≤ (𝓒          (p - 2) p).card := 𝓅                   hsub
          _ = 2 := by rw [𝓿           ]; omega)
      (by
        intro u hu hb
        have hlt_x : K + 2 * u < p * q := by omega
        rw [𝒢                hlt_x] at hb
        have hge_x : (p - 3) * q + 1 ≤ K + 2 * u := by
          have : (p - 3) * q + 3 * q = p * q := by
            have : p - 3 + 3 = p := by omega
            calc (p - 3) * q + 3 * q = (p - 3 + 3) * q := (𝒳           _ _ _).symm
              _ = p * q := by rw [this]
          omega
        have hn0 : K + 2 * u ≠ 0 := by omega
        unfold bFn at hb; rw [if_pos hlt_x, if_neg hn0] at hb
        have hh0 : hFn p q γ (K + 2 * u - 1) = 0 := by
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh0
        have hdiv : p - 3 ≤ (K + 2 * u - 1) / q := (𝒯                     hq0).mpr (by omega)
        rw [← hrPrev_eq (K + 2 * u) (by omega)]
        by_contra hlt'; rw [if_pos ⟨by omega, by omega⟩] at hh0; omega)
      (by
        intro u hu hb
        have hlt_x : K + 2 * u < p * q := by omega
        rw [𝒢                hlt_x] at hb
        have hge_x : (p - 3) * q + 1 ≤ K + 2 * u := by
          have : (p - 3) * q + 3 * q = p * q := by
            have : p - 3 + 3 = p := by omega
            calc (p - 3) * q + 3 * q = (p - 3 + 3) * q := (𝒳           _ _ _).symm
              _ = p * q := by rw [this]
          omega
        have hn0 : K + 2 * u ≠ 0 := by omega
        unfold bFn at hb; rw [if_pos hlt_x, if_neg hn0] at hb
        have hh0 : hFn p q γ (K + 2 * u) = 0 := by
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u) with h | h <;>
          rcases hFn_eq_zero_or_one p q γ (K + 2 * u - 1) with h' | h' <;> omega
        unfold hFn at hh0
        have hdiv : p - 3 ≤ (K + 2 * u) / q := (𝒯                     hq0).mpr (by omega)
        by_contra hlt'; rw [if_pos ⟨hlt_x, by omega⟩] at hh0; omega)
    have hY := hbound_sum (K + 2 * q) 2 (fun x => x ≤ 1) (fun x => rPrev x ≤ 1)
      (hcard_le_c 1)
      (by rw [hcard_rPrev (fun x => x ≤ 1)]; exact hcard_le_c 1)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * q + 2 * u < p * q
        · exfalso
          rw [𝒢                hwrap] at hb
          have hge_y : (p - 1) * q + 1 ≤ K + 2 * q + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [𝒳          , one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_y] at hb; omega
        · have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 1 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * q + 2 * u < p * q
        · exfalso
          rw [𝒢                hwrap] at hb
          have hge_y : (p - 1) * q + 1 ≤ K + 2 * q + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [𝒳          , one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_y] at hb; omega
        · have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 1 (by rw [hmod]; omega)).2 hb)
    omega
  · -- Subcase B: |Xsum| ≤ 1 and |Ysum| ≤ 3
    have hX := hbound_sum K 1 (fun x => x ≤ 0) (fun x => rPrev x ≤ 0)
      (hcard_le_c 0)
      (by rw [hcard_rPrev (fun x => x ≤ 0)]; exact hcard_le_c 0)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * u < p * q
        · exfalso
          rw [𝒢                hwrap] at hb
          have hge_x : (p - 1) * q + 1 ≤ K + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [𝒳          , one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_x] at hb; omega
        · have hmod : (K + 2 * u) % (p * q) = K + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 0 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        by_cases hwrap : K + 2 * u < p * q
        · exfalso
          rw [𝒢                hwrap] at hb
          have hge_x : (p - 1) * q + 1 ≤ K + 2 * u := by
            have : (p - 1) * q + q = p * q := by
              have : p - 1 + 1 = p := by omega
              calc (p - 1) * q + q = (p - 1 + 1) * q := by rw [𝒳          , one_mul]
                _ = p * q := by rw [this]
            omega
          rw [bFn_eq_zero_of_ge_pq_sub_q (by omega) hq0 hge_x] at hb; omega
        · have hmod : (K + 2 * u) % (p * q) = K + 2 * u - p * q :=
            mod_eq_sub_of_ge (by omega) (by nlinarith)
          rw [← hr_mod_pq]
          exact (hsmall_n _ 0 (by rw [hmod]; omega)).2 hb)
    have hY := hbound_sum (K + 2 * q) 3 (fun x => x ≤ 2) (fun x => rPrev x ≤ 2)
      (hcard_le_c 2)
      (by rw [hcard_rPrev (fun x => x ≤ 2)]; exact hcard_le_c 2)
      (by
        intro u hu hb
        have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
          mod_eq_sub_of_ge (by omega) (by nlinarith)
        rw [← hr_mod_pq]
        exact (hsmall_n _ 2 (by rw [hmod]; omega)).1 hb)
      (by
        intro u hu hb
        have hmod : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u - p * q :=
          mod_eq_sub_of_ge (by omega) (by nlinarith)
        rw [← hr_mod_pq]
        exact (hsmall_n _ 2 (by rw [hmod]; omega)).2 hb)
    omega

/-! ### Part 3: Explicit witnesses, realization, and Dirichlet assembly -/

lemma evalC_eq_windowSum_of_M_lt {p q γ K M L : ℕ} (hp : 0 < p)
    (hK : K + 2 * (p - 1) + 2 * q < p * q) (hM : M < K + 2 * q) (hL : L ≤ p)
    (hiff : ∀ u < p, K + 2 * u ≤ M ↔ u < L) :
    evalC p q γ K M = windowSum p q γ K L := by
  unfold evalC windowSum
  have h1 : ∑ u ∈ 𝒜            p,
      ((if (K + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * u) % (p * q)) else 0) -
       (if (K + 2 * q + 2 * u) % (p * q) ≤ M then bFn p q γ ((K + 2 * q + 2 * u) % (p * q)) else 0)) =
      ∑ u ∈ 𝒜            p, (if u < L then bFn p q γ (K + 2 * u) else 0) := by
    apply 𝒵                rfl
    intro u hu; rw [𝒞               ] at hu
    have hmx : (K + 2 * u) % (p * q) = K + 2 * u := 𝒢                (by omega)
    have hmy : (K + 2 * q + 2 * u) % (p * q) = K + 2 * q + 2 * u := 𝒢                (by omega)
    have hygt : ¬ (K + 2 * q + 2 * u ≤ M) := by omega
    rw [hmx, hmy, if_neg hygt, sub_zero]
    by_cases hle : K + 2 * u ≤ M
    · rw [if_pos hle, if_pos ((hiff u hu).mp hle)]
    · rw [if_neg hle, if_neg (mt (hiff u hu).mpr hle)]
  rw [h1, ← 𝓍                ]
  have hfilt : (𝒜            p).filter (fun u => u < L) = 𝒜            L := by
    ext u; simp only [𝒪                , 𝒞               ]; omega
  rw [hfilt]

lemma hr_step_s_case1 {p m s : ℕ} (hp_eq : p = 2 * s * m + 1) (hm : 1 ≤ m) (hs : 1 ≤ s) (n : ℕ) :
    rFn p (p - m) (n + 2 * s) = (rFn p (p - m) n + 1) % p := by
  have hm_le : m ≤ p := by
    have : 2 * m ≤ 2 * s * m := by
      calc 2 * m = 2 * 1 * m := by ring
        _ ≤ 2 * s * m := 𝒦                    m (𝓑                   2 hs)
    omega
  unfold rFn
  have hmul : 2 * s * (p - m) + (p - 1) = 2 * s * p := by
    have hpm : p - 1 = 2 * s * m := by omega
    rw [hpm, ← 𝓴          , 𝓇                  hm_le]
  have h1 : (n + 2 * s) * (p - m) + (p - 1) = n * (p - m) + (2 * s) * p := by
    have : (n + 2 * s) * (p - m) = n * (p - m) + 2 * s * (p - m) := 𝒳           _ _ _
    omega
  have h2 : ((n + 2 * s) * (p - m) + (p - 1)) % p = (n * (p - m)) % p := by
    rw [h1, 𝓥                         ]
  have h3 : ((n + 2 * s) * (p - m) + (p - 1) + 1) % p = (n * (p - m) + 1) % p := by
    rw [𝒩           _ 1, h2, ← 𝒩          ]
  have h4 : (n + 2 * s) * (p - m) + (p - 1) + 1 = (n + 2 * s) * (p - m) + p := by omega
  have hp1 : 1 < p := by
    have : 2 ≤ 2 * s * m := by
      calc 2 = 2 * 1 * 1 := by ring
        _ ≤ 2 * s * m := 𝔎              (𝓑                   2 hs) hm
    omega
  rw [h4, 𝒽                ] at h3
  rw [h3, 𝒩          , 𝒢                hp1]

lemma hr_step_s_case2 {p m s : ℕ} (hp_eq : p = 2 * s * m + 1) (_hm : 1 ≤ m) (_hs : 1 ≤ s) (n : ℕ) :
    rFn p m (n + 2 * s) = (rFn p m n + p - 1) % p := by
  unfold rFn
  have hpm1 : p - 1 = 2 * s * m := by omega
  have h1 : (n + 2 * s) * m = n * m + (p - 1) := by rw [hpm1]; ring
  rw [h1, 𝒩          , 𝒢                (by omega : p - 1 < p)]
  have hsub : n * m % p + (p - 1) = n * m % p + p - 1 := by omega
  rw [hsub]

lemma evalC_witness_case1_max {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : (p - m) * q % p = 1) :
    evalC p q (p - m) (m * q - (p - 1)) (m * q) = (m : ℤ) + 1 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := 𝒦                    m hs
  have hm_lt : m < p := by omega
  have hsm_lt : s * m < p := by omega
  have hpm_eq : p - 1 = 2 * (s * m) := by omega
  have hmq_ge_p : p ≤ m * q := by
    calc p ≤ 2 * p := by omega
      _ ≤ q := le_of_lt hq
      _ = 1 * q := (one_mul q).symm
      _ ≤ m * q := 𝒦                    q (by omega)
  have hK_lt : m * q - (p - 1) + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (𝒳           _ _ _).symm
        _ ≤ p * q := 𝒦                    q hpm
    omega
  have hM_lt : m * q < m * q - (p - 1) + 2 * q := by omega
  have hL_le : s * m + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q - (p - 1) + 2 * u ≤ m * q ↔ u < s * m + 1 := by
    intro u _; omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hr_mq : rFn p (p - m) (m * q) = m := by
    unfold rFn
    have h1 : m * q * (p - m) = m * ((p - m) * q) := by ring
    rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hm_lt]
  have hstep_neg : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]; symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [𝒩          , 𝒴          , ← 𝒩          ]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [𝒽                , 𝒢                hlt1]
  have hr_step_s := hr_step_s_case1 hp_eq (by omega) hs
  have hr_js : ∀ j, j ≤ m → rFn p (p - m) (m * q - (p - 1) + 2 * (j * s)) = j := by
    have hbase : rFn p (p - m) (m * q - (p - 1)) = 0 := by
      have hstep_m : ∀ t, rFn p (p - m) (m * q - (p - 1) + t * (2 * s)) =
          (rFn p (p - m) (m * q - (p - 1)) + t) % p := by
        intro t; induction t with
        | zero => simp [𝒢                (rFn_lt hp0)]
        | succ t ih =>
          have : m * q - (p - 1) + (t + 1) * (2 * s) = (m * q - (p - 1) + t * (2 * s)) + 2 * s := by ring
          rw [this, hr_step_s, ih, 𝒩          , 𝒴          , ← 𝒩          , add_assoc]
      have hm_eq := hstep_m m
      have harg : m * q - (p - 1) + m * (2 * s) = m * q := by
        have hms : m * (2 * s) = 2 * (s * m) := by ring
        omega
      rw [harg, hr_mq] at hm_eq
      have hlt0 := rFn_lt (n := m * q - (p - 1)) (γ := p - m) hp0
      by_cases hsum : rFn p (p - m) (m * q - (p - 1)) + m < p
      · rw [𝒢                hsum] at hm_eq; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at hm_eq; omega
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have : m * q - (p - 1) + 2 * ((j + 1) * s) = (m * q - (p - 1) + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), 𝒢                (by omega)]
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]; omega
  have hcop : Nat.Coprime (p - m) p := by
    rw [𝒬                         ]
    have h1 : Nat.gcd (p - m) p ∣ (p - m) * q := dvd_mul_of_dvd_left (𝒸                _ _) q
    have h2 : Nat.gcd (p - m) p ∣ p := 𝒷                 _ _
    have h3 : Nat.gcd (p - m) p ∣ ((p - m) * q) % p := (𝓌               h2).mpr h1
    rw [hγ] at h3; exact 𝓁.mp           h3
  have hnonneg : ∀ u < s * m + 1, 0 ≤ bFn p q (p - m) (m * q - (p - 1) + 2 * u) := by
    intro u hu
    have hlt : m * q - (p - 1) + 2 * u < p * q := by omega
    by_contra hlt0
    have hb : bFn p q (p - m) (m * q - (p - 1) + 2 * u) = -1 := by
      have := bFn_bounds p q (p - m) (m * q - (p - 1) + 2 * u); omega
    have hn0 : m * q - (p - 1) + 2 * u ≠ 0 := by omega
    unfold bFn at hb; rw [if_pos hlt, if_neg hn0] at hb
    have hh0 : hFn p q (p - m) (m * q - (p - 1) + 2 * u) = 0 := by
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u - 1) with h' | h' <;> omega
    have hh1 : hFn p q (p - m) (m * q - (p - 1) + 2 * u - 1) = 1 := by
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u) with h | h <;>
      rcases hFn_eq_zero_or_one p q (p - m) (m * q - (p - 1) + 2 * u - 1) with h' | h' <;> omega
    unfold hFn at hh0 hh1
    have hgt : (m * q - (p - 1) + 2 * u) / q < rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      by_contra hle; rw [if_pos ⟨hlt, by omega⟩] at hh0; omega
    have hle : rFn p (p - m) (m * q - (p - 1) + 2 * u - 1) ≤ (m * q - (p - 1) + 2 * u - 1) / q := by
      by_contra hgt'; rw [if_neg (by omega)] at hh1; omega
    have hdiv : (m * q - (p - 1) + 2 * u - 1) / q ≤ (m * q - (p - 1) + 2 * u) / q := 𝒻                    (by omega)
    rw [hstep_neg _ (by omega)] at hle
    have hr_ge : p - m ≤ rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      by_contra hsmall
      rw [𝒢                (by omega)] at hle; omega
    let t := p - rFn p (p - m) (m * q - (p - 1) + 2 * u)
    have ht1 : 1 ≤ t := by have := rFn_lt (n := m * q - (p - 1) + 2 * u) (γ := p - m) hp0; omega
    have htm : t ≤ m := by omega
    have hts_le : t * s ≤ s * m := by
      calc t * s ≤ m * s := 𝒦                    s htm
        _ = s * m := 𝒱            _ _
    have hts_pos : 1 ≤ t * s := 𝓉           (by omega) hs
    have hu'_lt : p - t * s < p := by omega
    have hu'_gt : s * m < p - t * s := by omega
    have hr_u' : rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) =
        rFn p (p - m) (m * q - (p - 1) + 2 * u) := by
      have hstep_t : ∀ a, rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s) + a * (2 * s)) =
          (rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) + a) % p := by
        intro a; induction a with
        | zero =>
          have hlt' := rFn_lt (n := m * q - (p - 1) + 2 * (p - t * s)) (γ := p - m) hp0
          simp [𝒢                hlt']
        | succ a ih =>
          have : m * q - (p - 1) + 2 * (p - t * s) + (a + 1) * (2 * s) =
              (m * q - (p - 1) + 2 * (p - t * s) + a * (2 * s)) + 2 * s := by ring
          rw [this, hr_step_s, ih, 𝒩          , 𝒴          , ← 𝒩          , add_assoc]
      have ht_eq := hstep_t t
      have harg : m * q - (p - 1) + 2 * (p - t * s) + t * (2 * s) = m * q - (p - 1) + 2 * p := by
        have : t * (2 * s) = 2 * (t * s) := by ring
        omega
      rw [harg] at ht_eq
      have hr_2p : rFn p (p - m) (m * q - (p - 1) + 2 * p) = 0 := by
        unfold rFn
        have h1 : (m * q - (p - 1) + 2 * p) * (p - m) = (m * q - (p - 1)) * (p - m) + (2 * (p - m)) * p := by ring
        rw [h1, 𝓥                         ]
        simpa [rFn] using hr_js 0 (by omega)
      rw [hr_2p] at ht_eq
      have hlt_u' := rFn_lt (n := m * q - (p - 1) + 2 * (p - t * s)) (γ := p - m) hp0
      by_cases hsum : rFn p (p - m) (m * q - (p - 1) + 2 * (p - t * s)) + t < p
      · rw [𝒢                hsum] at ht_eq; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at ht_eq; omega
    have heq := rFn_step2_inj hp0 hodd hcop u (𝒞.mpr                (by omega))
      (p - t * s) (𝒞.mpr                hu'_lt) hr_u'.symm
    omega
  have hpos_js : ∀ j ≤ m, bFn p q (p - m) (m * q - (p - 1) + 2 * (j * s)) = 1 := by
    intro j hj
    have hjs_le : j * s ≤ s * m := by
      calc j * s ≤ m * s := 𝒦                    s hj
        _ = s * m := 𝒱            _ _
    have hlt : m * q - (p - 1) + 2 * (j * s) < p * q := by omega
    have hn0 : m * q - (p - 1) + 2 * (j * s) ≠ 0 := by omega
    have hr_val := hr_js j hj
    have hr_prev : rFn p (p - m) (m * q - (p - 1) + 2 * (j * s) - 1) = j + m := by
      rw [hstep_neg _ (by omega), hr_val, 𝒢                (by omega)]
    unfold bFn hFn
    rw [if_pos hlt, if_neg hn0, hr_val, hr_prev]
    by_cases hjm : j = m
    · rw [hjm]
      have harg : m * q - (p - 1) + 2 * (m * s) = m * q := by
        have hms : m * s = s * m := 𝒱            _ _
        omega
      have hdiv1 : (m * q - (p - 1) + 2 * (m * s)) / q = m := by rw [harg, 𝓢                  _ hq0]
      have hdiv2 : (m * q - (p - 1) + 2 * (m * s) - 1) / q = m - 1 := by
        rw [harg]
        have h1 : (m - 1) * q ≤ m * q - 1 := by
          have : (m - 1) * q + q = m * q := by cases m with | zero => omega | succ m' => simp [𝒳          ]
          omega
        have hlo : m - 1 ≤ (m * q - 1) / q := (𝒯                     hq0).mpr h1
        have hhi : (m * q - 1) / q < m := (𝒰                     hq0).mpr (by omega)
        omega
      rw [hdiv1, hdiv2, if_pos ⟨by rw [harg]; omega, le_rfl⟩, if_neg (by omega)]; norm_num
    · have hjs_lt : j * s < s * m := by
        calc j * s < m * s := 𝓷                           (by omega) hs
          _ = s * m := 𝒱            _ _
      have hlt_mq : m * q - (p - 1) + 2 * (j * s) < m * q := by omega
      have hge_m1q : (m - 1) * q ≤ m * q - (p - 1) + 2 * (j * s) - 1 := by
        have : (m - 1) * q + q = m * q := by cases m with | zero => omega | succ m' => simp [𝒳          ]
        omega
      have hdiv1 : (m * q - (p - 1) + 2 * (j * s)) / q = m - 1 := by
        have hlo : m - 1 ≤ (m * q - (p - 1) + 2 * (j * s)) / q := (𝒯                     hq0).mpr (by omega)
        have hhi : (m * q - (p - 1) + 2 * (j * s)) / q < m := (𝒰                     hq0).mpr hlt_mq
        omega
      have hdiv2 : (m * q - (p - 1) + 2 * (j * s) - 1) / q = m - 1 := by
        have hlo : m - 1 ≤ (m * q - (p - 1) + 2 * (j * s) - 1) / q := (𝒯                     hq0).mpr hge_m1q
        have hhi : (m * q - (p - 1) + 2 * (j * s) - 1) / q < m := (𝒰                     hq0).mpr (by omega)
        omega
      rw [hdiv1, hdiv2, if_pos ⟨hlt, by omega⟩, if_neg (by omega)]; norm_num
  have hle := (windowSum_case1_bounds (K := m * q - (p - 1)) (L := s * m + 1) hp_eq (by omega) hs hq hL_le (by omega)).2
  have hge : (m : ℤ) + 1 ≤ windowSum p q (p - m) (m * q - (p - 1)) (s * m + 1) := by
    unfold windowSum
    let T := (𝒜            (m + 1)).image (fun j => j * s)
    have hsub : T ⊆ 𝒜            (s * m + 1) := by
      intro u hu
      rcases 𝒲.mp                hu with ⟨j, hj, rfl⟩
      rw [𝒞               ] at hj ⊢
      have : j * s ≤ m * s := 𝒦                    s (by omega)
      have : m * s = s * m := 𝒱            _ _
      omega
    have hinj : ∀ j1 ∈ 𝒜            (m + 1), ∀ j2 ∈ 𝒜            (m + 1), j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => 𝓆                          (by omega) h
    calc (m : ℤ) + 1
        = ∑ _j ∈ 𝒜            (m + 1), (1 : ℤ) := by simp
      _ = ∑ j ∈ 𝒜            (m + 1), bFn p q (p - m) (m * q - (p - 1) + 2 * (j * s)) := by
          apply 𝒵                rfl; intro j hj; exact (hpos_js j (by rw [𝒞               ] at hj; omega)).symm
      _ = ∑ u ∈ T, bFn p q (p - m) (m * q - (p - 1) + 2 * u) :=
          (𝓋                (f := fun u => bFn p q (p - m) (m * q - (p - 1) + 2 * u)) hinj).symm
      _ ≤ ∑ u ∈ 𝒜            (s * m + 1), bFn p q (p - m) (m * q - (p - 1) + 2 * u) :=
          𝓊                                     hsub (fun u hu _ => hnonneg u (𝒞.mp                hu))
  omega

lemma bFn_in_block {p q γ m n : ℕ} (hq0 : 0 < q) (hm : m < p)
    (hlo : m * q + 1 ≤ n) (hhi : n < (m + 1) * q) :
    bFn p q γ n = (if rFn p γ n ≤ m then 1 else 0) - (if rFn p γ (n - 1) ≤ m then 1 else 0) := by
  have hnlt : n < p * q := by
    have : (m + 1) * q ≤ p * q := 𝒦                    q hm
    omega
  have hn0 : n ≠ 0 := by omega
  have hdiv1 : n / q = m := by
    have h1 : m ≤ n / q := (𝒯                     hq0).mpr (by omega)
    have h2 : n / q < m + 1 := (𝒰                     hq0).mpr hhi
    omega
  have hdiv2 : (n - 1) / q = m := by
    have h1 : m ≤ (n - 1) / q := (𝒯                     hq0).mpr (by omega)
    have h2 : (n - 1) / q < m + 1 := (𝒰                     hq0).mpr (by omega)
    omega
  unfold bFn hFn
  rw [if_pos hnlt, if_neg hn0, hdiv1, hdiv2]
  simp only [hnlt, show n - 1 < p * q by omega, true_and]

lemma evalC_witness_case1_min {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : (p - m) * q % p = 1) :
    evalC p q (p - m) (m * q + 2) (m * q + 2 + 2 * ((m - 1) * s)) = -(m : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := 𝒦                    m hs
  have hm_lt : m < p := by omega
  have hm1s_le : (m - 1) * s + s = s * m := by
    have h1 : (m - 1) * s + s = m * s := by cases m with | zero => omega | succ m' => simp [𝒳          ]
    rw [h1, 𝒱           ]
  have hK_lt : m * q + 2 + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (𝒳           _ _ _).symm
        _ ≤ p * q := 𝒦                    q hpm
    omega
  have hM_lt : m * q + 2 + 2 * ((m - 1) * s) < m * q + 2 + 2 * q := by omega
  have hL_le : (m - 1) * s + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q + 2 + 2 * u ≤ m * q + 2 + 2 * ((m - 1) * s) ↔ u < (m - 1) * s + 1 := by
    intro u _; omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hstep_neg : ∀ n, 1 ≤ n → rFn p (p - m) (n - 1) = (rFn p (p - m) n + m) % p := by
    intro n hn
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) hn
    have hlt1 := rFn_lt (n := n - 1) (γ := p - m) hp0
    rw [h1]; symm
    calc ((rFn p (p - m) (n - 1) + (p - m)) % p + m) % p
        = (rFn p (p - m) (n - 1) + (p - m) + m) % p := by rw [𝒩          , 𝒴          , ← 𝒩          ]
      _ = (rFn p (p - m) (n - 1) + p) % p := by congr 1; omega
      _ = rFn p (p - m) (n - 1) := by rw [𝒽                , 𝒢                hlt1]
  have hr_step_s := hr_step_s_case1 hp_eq (by omega) hs
  have hr_base : rFn p (p - m) (m * q + 2) = p - m := by
    have hmq : rFn p (p - m) (m * q) = m := by
      unfold rFn
      have h1 : m * q * (p - m) = m * ((p - m) * q) := by ring
      rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hm_lt]
    have h1 := rFn_pred_of_pos hp0 (by omega : p - m < p) (by omega : 1 ≤ m * q + 1)
    have h2 := rFn_pred_of_pos hp0 (by omega : p - m < p) (by omega : 1 ≤ m * q + 2)
    have hsub1 : m * q + 1 - 1 = m * q := by omega
    have hsub2 : m * q + 2 - 1 = m * q + 1 := by omega
    rw [hsub1] at h1; rw [hsub2] at h2
    rw [h2, h1, hmq, 𝒩          , 𝒴          , ← 𝒩          ]
    have hsum : m + (p - m) + (p - m) = p + (p - m) := by omega
    rw [hsum, 𝓜               , 𝒢                (by omega)]
  have hr_js : ∀ j, j < m → rFn p (p - m) (m * q + 2 + 2 * (j * s)) = p - m + j := by
    intro j hj
    induction j with
    | zero => simpa using hr_base
    | succ j ih =>
      have : m * q + 2 + 2 * ((j + 1) * s) = (m * q + 2 + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), 𝒢                (by omega)]
      omega
  have hm1q : (m + 1) * q = m * q + q := by rw [𝒳          , one_mul]
  have hneg_js : ∀ j < m, bFn p q (p - m) (m * q + 2 + 2 * (j * s)) = -1 := by
    intro j hj
    have hjs_le : j * s ≤ (m - 1) * s := 𝒦                    s (by omega)
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    have hr1 := hr_js j hj
    have hr2 : rFn p (p - m) (m * q + 2 + 2 * (j * s) - 1) = j := by
      rw [hstep_neg _ (by omega), hr1]
      have : p - m + j + m = p + j := by omega
      rw [this, 𝓜               , 𝒢                (by omega)]
    rw [hr1, hr2, if_neg (by omega), if_pos (by omega)]; norm_num
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]; omega
  have hcop : Nat.Coprime (p - m) p := by
    rw [𝒬                         ]
    have h1 : Nat.gcd (p - m) p ∣ (p - m) * q := dvd_mul_of_dvd_left (𝒸                _ _) q
    have h2 : Nat.gcd (p - m) p ∣ p := 𝒷                 _ _
    have h3 : Nat.gcd (p - m) p ∣ ((p - m) * q) % p := (𝓌               h2).mpr h1
    rw [hγ] at h3; exact 𝓁.mp           h3
  have hstep_t : ∀ a, rFn p (p - m) (m * q + 2 + 2 * ((m + a) * s)) = a % p := by
    intro a; induction a with
    | zero =>
      simp only [add_zero, 𝓾           ]
      have h1 : m * q + 2 + 2 * (m * s) = (m * q + 2 + 2 * ((m - 1) * s)) + 2 * s := by
        have : m * s = (m - 1) * s + s := by rw [𝒱           , hm1s_le]
        omega
      rw [h1, hr_step_s, hr_js (m - 1) (by omega)]
      have : p - m + (m - 1) + 1 = p := by omega
      rw [this, 𝓚           ]
    | succ a ih =>
      have : m * q + 2 + 2 * ((m + (a + 1)) * s) = (m * q + 2 + 2 * ((m + a) * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih, 𝒩          , 𝒴          , ← 𝒩          ]
  have hnonpos : ∀ u < (m - 1) * s + 1, bFn p q (p - m) (m * q + 2 + 2 * u) ≤ 0 := by
    intro u hu
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    by_cases hle : rFn p (p - m) (m * q + 2 + 2 * u) ≤ m
    · exfalso
      set t := rFn p (p - m) (m * q + 2 + 2 * u)
      have ht_lt : (m + t) * s < p := by
        have h1 : (m + t) * s ≤ (2 * m) * s := 𝒦                    s (by omega)
        have h2 : (2 * m) * s = 2 * (s * m) := by ring
        omega
      have ht_gt : (m - 1) * s < (m + t) * s := by
        have : m * s = s * m := 𝒱            _ _
        have : m * s ≤ (m + t) * s := 𝒦                    s (by omega)
        omega
      have hr_u' : rFn p (p - m) (m * q + 2 + 2 * ((m + t) * s)) = t := by
        rw [hstep_t t, 𝒢                (by omega)]
      have heq := rFn_step2_inj hp0 hodd hcop u (𝒞.mpr                (by omega))
        ((m + t) * s) (𝒞.mpr                ht_lt) hr_u'.symm
      omega
    · rw [if_neg hle]; split_ifs <;> norm_num
  have hge := (windowSum_case1_bounds (K := m * q + 2) (L := (m - 1) * s + 1) hp_eq (by omega) hs hq hL_le (by omega)).1
  have hle : windowSum p q (p - m) (m * q + 2) ((m - 1) * s + 1) ≤ -(m : ℤ) := by
    unfold windowSum
    let T := (𝒜            m).image (fun j => j * s)
    have hsub : T ⊆ 𝒜            ((m - 1) * s + 1) := by
      intro u hu
      rcases 𝒲.mp                hu with ⟨j, hj, rfl⟩
      rw [𝒞               ] at hj ⊢
      have := 𝒦                    s (show j ≤ m - 1 by omega); omega
    have hinj : ∀ j1 ∈ 𝒜            m, ∀ j2 ∈ 𝒜            m, j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => 𝓆                          (by omega) h
    have hneg_sum : ∑ u ∈ T, bFn p q (p - m) (m * q + 2 + 2 * u) = -(m : ℤ) := by
      rw [𝓋                (f := fun u => bFn p q (p - m) (m * q + 2 + 2 * u)) hinj]
      calc ∑ j ∈ 𝒜            m, bFn p q (p - m) (m * q + 2 + 2 * (j * s))
          = ∑ _j ∈ 𝒜            m, (-1 : ℤ) :=
            𝒵                rfl (fun j hj => hneg_js j (𝒞.mp                hj))
        _ = -(m : ℤ) := by simp
    have hdiff : ∑ u ∈ 𝒜            ((m - 1) * s + 1), (-bFn p q (p - m) (m * q + 2 + 2 * u)) ≥
        ∑ u ∈ T, (-bFn p q (p - m) (m * q + 2 + 2 * u)) :=
      𝓊                                     hsub (fun u hu _ => by linarith [hnonpos u (𝒞.mp                hu)])
    simp only [𝓹                     ] at hdiff
    linarith
  omega

lemma evalC_witness_case2_max {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 3 * p < q)
    (hγ : m * q % p = 1) :
    evalC p q m (m * q + 2 * s) (m * q + p - 1) = (m : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hq2 : 2 * p < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := 𝒦                    m hs
  have hm_lt : m < p := by omega
  have hm1s_le : (m - 1) * s + s = s * m := by
    have h1 : (m - 1) * s + s = m * s := by cases m with | zero => omega | succ m' => simp [𝒳          ]
    rw [h1, 𝒱           ]
  have hK_lt : m * q + 2 * s + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (𝒳           _ _ _).symm
        _ ≤ p * q := 𝒦                    q hpm
    have hs_le : s ≤ s * m := by omega
    have h2s_lt : 2 * s < p := by omega
    omega
  have hM_lt : m * q + p - 1 < m * q + 2 * s + 2 * q := by omega
  have hL_le : (m - 1) * s + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q + 2 * s + 2 * u ≤ m * q + p - 1 ↔ u < (m - 1) * s + 1 := by
    intro u _
    have : 2 * s + 2 * ((m - 1) * s) = 2 * (s * m) := by omega
    omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hr_step_s := hr_step_s_case2 hp_eq (by omega) hs
  have hr_base : rFn p m (m * q + 2 * s) = m - 1 := by
    have hmq : rFn p m (m * q) = m := by
      unfold rFn
      have h1 : m * q * m = m * (m * q) := by ring
      rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hm_lt]
    rw [hr_step_s, hmq, mod_eq_sub_of_ge (by omega) (by omega)]; omega
  have hr_js : ∀ j, j < m → rFn p m (m * q + 2 * s + 2 * (j * s)) = m - 1 - j := by
    intro j hj
    induction j with
    | zero => simpa using hr_base
    | succ j ih =>
      have : m * q + 2 * s + 2 * ((j + 1) * s) = (m * q + 2 * s + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), mod_eq_sub_of_ge (by omega) (by omega)]; omega
  have hm1q : (m + 1) * q = m * q + q := by rw [𝒳          , one_mul]
  have hpos_js : ∀ j < m, bFn p q m (m * q + 2 * s + 2 * (j * s)) = 1 := by
    intro j hj
    have hjs_le : j * s ≤ (m - 1) * s := 𝒦                    s (by omega)
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    have hr1 := hr_js j hj
    have hr2 : rFn p m (m * q + 2 * s + 2 * (j * s) - 1) = m - 1 - j + p - m := by
      have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ m * q + 2 * s + 2 * (j * s))
      rw [hr1] at h1
      have hlt1 := rFn_lt (n := m * q + 2 * s + 2 * (j * s) - 1) (γ := m) hp0
      by_cases hsum : rFn p m (m * q + 2 * s + 2 * (j * s) - 1) + m < p
      · rw [𝒢                hsum] at h1; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
    rw [hr1, hr2, if_pos (by omega), if_neg (by omega)]; norm_num
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]; omega
  have hcop : Nat.Coprime m p := by
    rw [𝒬                         ]
    have h1' : Nat.gcd m p ∣ m * q := dvd_mul_of_dvd_left (𝒸                _ _) q
    have h2' : Nat.gcd m p ∣ p := 𝒷                 _ _
    have h3' : Nat.gcd m p ∣ (m * q) % p := (𝓌               h2').mpr h1'
    rw [hγ] at h3'; exact 𝓁.mp           h3'
  have hnonneg : ∀ u < (m - 1) * s + 1, 0 ≤ bFn p q m (m * q + 2 * s + 2 * u) := by
    intro u hu
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    by_cases hle : rFn p m (m * q + 2 * s + 2 * u) ≤ m
    · rw [if_pos hle]; split_ifs <;> norm_num
    · rw [if_neg hle]
      by_cases hle2 : rFn p m (m * q + 2 * s + 2 * u - 1) ≤ m
      · exfalso
        have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ m * q + 2 * s + 2 * u)
        have hr_eq : rFn p m (m * q + 2 * s + 2 * u) = rFn p m (m * q + 2 * s + 2 * u - 1) + m := by
          rw [h1, 𝒢                (by omega)]
        set t := rFn p m (m * q + 2 * s + 2 * u) - m
        have ht1 : 1 ≤ t := by omega
        have htm : t ≤ m := by omega
        have ht1s_le : (t + 1) * s ≤ s * m + s := by
          have : (t + 1) * s ≤ (m + 1) * s := 𝒦                    s (by omega)
          have : (m + 1) * s = s * m + s := by ring
          omega
        have ht1s_pos : 1 ≤ (t + 1) * s := 𝓉           (by omega) hs
        have hu'_lt : p - (t + 1) * s < p := by omega
        have hu'_gt : (m - 1) * s < p - (t + 1) * s := by omega
        have hr_u' : rFn p m (m * q + 2 * s + 2 * (p - (t + 1) * s)) = m + t := by
          have hstep_a : ∀ a, a ≤ m + 1 →
              rFn p m (m * q + 2 * s + 2 * (p - (t + 1) * s) + a * (2 * s)) =
                (rFn p m (m * q + 2 * s + 2 * (p - (t + 1) * s)) + p - a) % p := by
            intro a ha; induction a with
            | zero =>
              have hlt := rFn_lt (n := m * q + 2 * s + 2 * (p - (t + 1) * s)) (γ := m) hp0
              simp [𝒽                , 𝒢                hlt]
            | succ a ih =>
              have harg : m * q + 2 * s + 2 * (p - (t + 1) * s) + (a + 1) * (2 * s) =
                  (m * q + 2 * s + 2 * (p - (t + 1) * s) + a * (2 * s)) + 2 * s := by ring
              rw [harg, hr_step_s, ih (by omega)]
              generalize rFn p m (m * q + 2 * s + 2 * (p - (t + 1) * s)) = x
              have hadd : (x + p - a) % p + p - 1 = (x + p - a) % p + (p - 1) := by omega
              rw [hadd, 𝒩          , 𝒴          , ← 𝒩          ]
              have hadd2 : x + p - a + (p - 1) = p + (x + p - (a + 1)) := by omega
              rw [hadd2, 𝓜               ]
          have h_eq := hstep_a (t + 1) (by omega)
          have harg : m * q + 2 * s + 2 * (p - (t + 1) * s) + (t + 1) * (2 * s) = m * q + 2 * s + 2 * p := by
            have : (t + 1) * (2 * s) = 2 * ((t + 1) * s) := by ring
            omega
          rw [harg] at h_eq
          have hr_2p : rFn p m (m * q + 2 * s + 2 * p) = m - 1 := by
            unfold rFn
            have : (m * q + 2 * s + 2 * p) * m = (m * q + 2 * s) * m + (2 * m) * p := by ring
            rw [this, 𝓥                         ]; exact hr_base
          rw [hr_2p] at h_eq
          have hlt_u' := rFn_lt (n := m * q + 2 * s + 2 * (p - (t + 1) * s)) (γ := m) hp0
          generalize rFn p m (m * q + 2 * s + 2 * (p - (t + 1) * s)) = y at h_eq hlt_u' ⊢
          by_cases hge : t + 1 ≤ y
          · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h_eq; omega
          · rw [𝒢                (by omega)] at h_eq; omega
        have heq := rFn_step2_inj hp0 hodd hcop u (𝒞.mpr                (by omega))
          (p - (t + 1) * s) (𝒞.mpr                hu'_lt) (by rw [hr_u']; omega)
        omega
      · rw [if_neg hle2]; norm_num
  have hle := windowSum_case2_le (K := m * q + 2 * s) (L := (m - 1) * s + 1) hp_eq hm hs hq2 hγ hL_le (by omega)
  have hge : (m : ℤ) ≤ windowSum p q m (m * q + 2 * s) ((m - 1) * s + 1) := by
    unfold windowSum
    let T := (𝒜            m).image (fun j => j * s)
    have hsub : T ⊆ 𝒜            ((m - 1) * s + 1) := by
      intro u hu; rcases 𝒲.mp                hu with ⟨j, hj, rfl⟩
      rw [𝒞               ] at hj ⊢
      have := 𝒦                    s (show j ≤ m - 1 by omega); omega
    have hinj : ∀ j1 ∈ 𝒜            m, ∀ j2 ∈ 𝒜            m, j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => 𝓆                          (by omega) h
    calc (m : ℤ)
        = ∑ _j ∈ 𝒜            m, (1 : ℤ) := by simp
      _ = ∑ j ∈ 𝒜            m, bFn p q m (m * q + 2 * s + 2 * (j * s)) :=
          𝒵                rfl (fun j hj => (hpos_js j (𝒞.mp                hj)).symm)
      _ = ∑ u ∈ T, bFn p q m (m * q + 2 * s + 2 * u) :=
          (𝓋                (f := fun u => bFn p q m (m * q + 2 * s + 2 * u)) hinj).symm
      _ ≤ ∑ u ∈ 𝒜            ((m - 1) * s + 1), bFn p q m (m * q + 2 * s + 2 * u) :=
          𝓊                                     hsub (fun u hu _ => hnonneg u (𝒞.mp                hu))
  omega

lemma evalC_witness_case2_min {p q m s : ℕ}
    (hp_eq : p = 2 * s * m + 1) (hm : 2 ≤ m) (hs : 1 ≤ s) (hq : 2 * p < q)
    (hγ : m * q % p = 1) :
    evalC p q m (m * q + 1) (m * q + 1 + 2 * ((m - 1) * s)) = -(m : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h2sm : 2 * s * m = 2 * (s * m) := by ring
  have hsm_ge : m ≤ s * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ s * m := 𝒦                    m hs
  have hm_lt : m < p := by omega
  have hm1s_le : (m - 1) * s + s = s * m := by
    have h1 : (m - 1) * s + s = m * s := by cases m with | zero => omega | succ m' => simp [𝒳          ]
    rw [h1, 𝒱           ]
  have hK_lt : m * q + 1 + 2 * (p - 1) + 2 * q < p * q := by
    have hpm : m + 3 ≤ p := by omega
    have h1 : m * q + 3 * q ≤ p * q := by
      calc m * q + 3 * q = (m + 3) * q := (𝒳           _ _ _).symm
        _ ≤ p * q := 𝒦                    q hpm
    omega
  have hM_lt : m * q + 1 + 2 * ((m - 1) * s) < m * q + 1 + 2 * q := by omega
  have hL_le : (m - 1) * s + 1 ≤ p := by omega
  have hiff : ∀ u < p, m * q + 1 + 2 * u ≤ m * q + 1 + 2 * ((m - 1) * s) ↔ u < (m - 1) * s + 1 := by
    intro u _; omega
  rw [evalC_eq_windowSum_of_M_lt hp0 hK_lt hM_lt hL_le hiff]
  have hr_step_s := hr_step_s_case2 hp_eq (by omega) hs
  have hr_base : rFn p m (m * q + 1) = 2 * m := by
    have hmq : rFn p m (m * q) = m := by
      unfold rFn
      have h1 : m * q * m = m * (m * q) := by ring
      rw [h1, 𝒶          , hγ, mul_one, 𝒴          , 𝒢                hm_lt]
    have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ m * q + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, hmq, 𝒢                (by omega)]; ring
  have hr_js : ∀ j, j < m → rFn p m (m * q + 1 + 2 * (j * s)) = 2 * m - j := by
    intro j hj
    induction j with
    | zero => simpa using hr_base
    | succ j ih =>
      have : m * q + 1 + 2 * ((j + 1) * s) = (m * q + 1 + 2 * (j * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), mod_eq_sub_of_ge (by omega) (by omega)]; omega
  have hm1q : (m + 1) * q = m * q + q := by rw [𝒳          , one_mul]
  have hneg_js : ∀ j < m, bFn p q m (m * q + 1 + 2 * (j * s)) = -1 := by
    intro j hj
    have hjs_le : j * s ≤ (m - 1) * s := 𝒦                    s (by omega)
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    have hr1 := hr_js j hj
    have hr2 : rFn p m (m * q + 1 + 2 * (j * s) - 1) = m - j := by
      have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ m * q + 1 + 2 * (j * s))
      rw [hr1] at h1
      have hlt1 := rFn_lt (n := m * q + 1 + 2 * (j * s) - 1) (γ := m) hp0
      by_cases hsum : rFn p m (m * q + 1 + 2 * (j * s) - 1) + m < p
      · rw [𝒢                hsum] at h1; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
    rw [hr1, hr2, if_neg (by omega), if_pos (by omega)]; norm_num
  have hodd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]; omega
  have hcop : Nat.Coprime m p := by
    rw [𝒬                         ]
    have h1' : Nat.gcd m p ∣ m * q := dvd_mul_of_dvd_left (𝒸                _ _) q
    have h2' : Nat.gcd m p ∣ p := 𝒷                 _ _
    have h3' : Nat.gcd m p ∣ (m * q) % p := (𝓌               h2').mpr h1'
    rw [hγ] at h3'; exact 𝓁.mp           h3'
  have hstep_all : ∀ a, a ≤ 2 * m → rFn p m (m * q + 1 + 2 * (a * s)) = 2 * m - a := by
    intro a ha; induction a with
    | zero => simpa using hr_base
    | succ a ih =>
      have : m * q + 1 + 2 * ((a + 1) * s) = (m * q + 1 + 2 * (a * s)) + 2 * s := by ring
      rw [this, hr_step_s, ih (by omega), mod_eq_sub_of_ge (by omega) (by omega)]; omega
  have hnonpos : ∀ u < (m - 1) * s + 1, bFn p q m (m * q + 1 + 2 * u) ≤ 0 := by
    intro u hu
    rw [bFn_in_block hq0 hm_lt (by omega) (by omega)]
    by_cases hle : rFn p m (m * q + 1 + 2 * u) ≤ m
    · by_cases hle2 : rFn p m (m * q + 1 + 2 * u - 1) ≤ m
      · rw [if_pos hle, if_pos hle2]; norm_num
      · exfalso
        have h1 := rFn_pred_of_pos hp0 hm_lt (by omega : 1 ≤ m * q + 1 + 2 * u)
        have hlt1 := rFn_lt (n := m * q + 1 + 2 * u - 1) (γ := m) hp0
        have hr_lt_m : rFn p m (m * q + 1 + 2 * u) < m := by
          by_cases hsum : rFn p m (m * q + 1 + 2 * u - 1) + m < p
          · rw [𝒢                hsum] at h1; omega
          · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h1; omega
        set r0 := rFn p m (m * q + 1 + 2 * u)
        have hu'_lt : (2 * m - r0) * s < p := by
          have h1' : (2 * m - r0) * s ≤ (2 * m) * s := 𝒦                    s (by omega)
          have h2' : (2 * m) * s = 2 * (s * m) := by ring
          omega
        have hu'_gt : (m - 1) * s < (2 * m - r0) * s :=
          𝓷                           (by omega) hs
        have hr_u' : rFn p m (m * q + 1 + 2 * ((2 * m - r0) * s)) = r0 := by
          rw [hstep_all (2 * m - r0) (by omega)]; omega
        have heq := rFn_step2_inj hp0 hodd hcop u (𝒞.mpr                (by omega))
          ((2 * m - r0) * s) (𝒞.mpr                hu'_lt) hr_u'.symm
        omega
    · rw [if_neg hle]; split_ifs <;> norm_num
  have hge := windowSum_case2_ge (K := m * q + 1) (L := (m - 1) * s + 1) hp_eq hm hs hq hγ hL_le (by omega)
  have hle : windowSum p q m (m * q + 1) ((m - 1) * s + 1) ≤ -(m : ℤ) := by
    unfold windowSum
    let T := (𝒜            m).image (fun j => j * s)
    have hsub : T ⊆ 𝒜            ((m - 1) * s + 1) := by
      intro u hu; rcases 𝒲.mp                hu with ⟨j, hj, rfl⟩
      rw [𝒞               ] at hj ⊢
      have := 𝒦                    s (show j ≤ m - 1 by omega); omega
    have hinj : ∀ j1 ∈ 𝒜            m, ∀ j2 ∈ 𝒜            m, j1 * s = j2 * s → j1 = j2 :=
      fun _ _ _ _ h => 𝓆                          (by omega) h
    have hneg_sum : ∑ u ∈ T, bFn p q m (m * q + 1 + 2 * u) = -(m : ℤ) := by
      rw [𝓋                (f := fun u => bFn p q m (m * q + 1 + 2 * u)) hinj]
      calc ∑ j ∈ 𝒜            m, bFn p q m (m * q + 1 + 2 * (j * s))
          = ∑ _j ∈ 𝒜            m, (-1 : ℤ) :=
            𝒵                rfl (fun j hj => hneg_js j (𝒞.mp                hj))
        _ = -(m : ℤ) := by simp
    have hdiff : ∑ u ∈ 𝒜            ((m - 1) * s + 1), (-bFn p q m (m * q + 1 + 2 * u)) ≥
        ∑ u ∈ T, (-bFn p q m (m * q + 1 + 2 * u)) :=
      𝓊                                     hsub (fun u hu _ => by linarith [hnonpos u (𝒞.mp                hu)])
    simp only [𝓹                     ] at hdiff
    linarith
  omega

lemma exists_k_realizing_KM {p q r γ K M : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : p * q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0)
    (hK : K < p * q) (hM : M + 2 ≤ (p - 1) * (q - 1)) :
    ∃ k ≤ (𝒥                     (p * q * r) ℤ).natDegree,
      (𝒥                     (p * q * r) ℤ).coeff k = evalC p q γ K M := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hpq0 : 0 < p * q := 𝓉           hp0 hq0
  have hqr' : q < r := by nlinarith
  have hodd_pq : p * q % 2 = 1 := by
    have hp2 : p % 2 = 1 := 𝒹                       hp |>.resolve_left (by omega)
    have hq2 : q % 2 = 1 := 𝒹                       hq |>.resolve_left (by omega)
    rw [𝒶          , hp2, hq2]
  let inv2 := (p * q + 1) / 2
  have h2inv : (2 * inv2) % (p * q) = 1 := by
    have h1 : 2 * inv2 = p * q + 1 := by dsimp [inv2]; omega
    rw [h1, 𝒩          , 𝓚           , zero_add, 𝒴          , 𝒢                (by nlinarith)]
  let t := ((M + p * q - K) * inv2) % (p * q)
  have ht_lt : t < p * q := 𝒿          _ hpq0
  have ht_lt_r : t < r := lt_trans ht_lt hqr
  let k := M * r + t
  have hk_div : k / r = M := by
    dsimp [k]
    rw [𝒱           , Nat.mul_add_div hr0, 𝓳                ht_lt_r, add_zero]
  have hk_mod : (p * q - (2 * k) % (p * q)) % (p * q) = K := by
    have h2k : (2 * k + K) % (p * q) = 0 := by
      -- 2 * k + K = M * (2 * r + 1) + (2 * t - M + K)
      have h2t : (2 * t) % (p * q) = (M + p * q - K) % (p * q) := by
        dsimp [t]
        calc (2 * (((M + p * q - K) * inv2) % (p * q))) % (p * q)
            = (2 * ((M + p * q - K) * inv2)) % (p * q) := by
              rw [𝒶          , 𝒴          , ← 𝒶          ]
          _ = ((M + p * q - K) * (2 * inv2)) % (p * q) := by congr 1; ring
          _ = ((M + p * q - K) * 1) % (p * q) := by
              rw [𝒶          , h2inv, mul_one, 𝒴          , mul_one]
          _ = (M + p * q - K) % (p * q) := by rw [mul_one]
      have h2k_eq : (2 * k + K) % (p * q) = (2 * (M * r) + (2 * t + K)) % (p * q) := by
        dsimp [k]; congr 1; ring
      have h2tK : (2 * t + K) % (p * q) = M % (p * q) := by
        calc (2 * t + K) % (p * q)
            = ((2 * t) % (p * q) + K % (p * q)) % (p * q) := 𝒩           _ _ _
          _ = ((M + p * q - K) % (p * q) + K % (p * q)) % (p * q) := by rw [h2t]
          _ = (M + p * q - K + K) % (p * q) := (𝒩           _ _ _).symm
          _ = (M + p * q) % (p * q) := by congr 1; omega
          _ = M % (p * q) := 𝒽                 _ _
      rw [h2k_eq, 𝒩          , h2tK, ← 𝒩          ]
      have hsum : 2 * (M * r) + M = M * (2 * r + 1) := by ring
      rw [hsum, 𝒶          , hr2, mul_zero, 𝓾           ]
    have hlt2k : (2 * k) % (p * q) < p * q := 𝒿          _ hpq0
    by_cases h0 : (2 * k) % (p * q) = 0
    · rw [h0, Nat.sub_zero, 𝓚           ]
      rw [𝒩          , h0, zero_add, 𝒴          , 𝒢                hK] at h2k
      exact h2k.symm
    · have hsub_lt : p * q - (2 * k) % (p * q) < p * q := by omega
      rw [𝒢                hsub_lt]
      rw [𝒩          , 𝒢                hK] at h2k
      by_cases hsum : (2 * k) % (p * q) + K < p * q
      · rw [𝒢                hsum] at h2k; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2k; omega
  have hdeg : (𝒥                     (p * q * r) ℤ).natDegree = (p - 1) * (q - 1) * (r - 1) := by
    rw [𝔔                              ]
    have hcop_pq : Nat.Coprime p q := (𝓱                  hp hq).mpr (ne_of_lt hpq)
    have hcop_pqr : Nat.Coprime (p * q) r :=
      Nat.Coprime.mul_left ((𝓱                  hp hr).mpr (by omega))
        ((𝓱                  hq hr).mpr (by omega))
    rw [𝔉               hcop_pqr, 𝔉               hcop_pq,
      𝓲                 hp, 𝓲                 hq, 𝓲                 hr]
  have hk_le : k ≤ (𝒥                     (p * q * r) ℤ).natDegree := by
    rw [hdeg]
    dsimp [k]
    have h1 : (M + 1) * r ≤ ((p - 1) * (q - 1) - 1) * r := 𝒦                    r (by omega)
    have h2 : (p - 1) * (q - 1) ≤ r := by
      have : (p - 1) * (q - 1) ≤ p * q := 𝔎              (by omega) (by omega)
      omega
    have h3 : ((p - 1) * (q - 1) - 1) * r + r = (p - 1) * (q - 1) * r := by
      have hpos : 1 ≤ (p - 1) * (q - 1) := by
        have hp1 : 1 ≤ p - 1 := by omega
        have hq1 : 1 ≤ q - 1 := by omega
        exact 𝓉           hp1 hq1
      cases h : (p - 1) * (q - 1) with
      | zero => omega
      | succ d => simp [𝒳          ]
    have h4 : (p - 1) * (q - 1) * (r - 1) + (p - 1) * (q - 1) = (p - 1) * (q - 1) * r := by
      cases r with | zero => omega | succ r' => simp [𝓴          ]
    have h5 : M * r + r = (M + 1) * r := by ring
    omega
  refine ⟨k, hk_le, ?_⟩
  rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k, hk_div, hk_mod]

lemma a_pqr_eq {p q r γ : ℕ} {lo hi : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : p * q < r) (hpodd : 2 < p)
    (hγ : γ * q % p = 1) (hr2 : (2 * r + 1) % (p * q) = 0)
    (hbound : ∀ K < p * q, ∀ M, lo ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ hi)
    (hmax : ∃ K < p * q, ∃ M, M + 2 ≤ (p - 1) * (q - 1) ∧ evalC p q γ K M = hi)
    (hmin : ∃ K < p * q, ∃ M, M + 2 ≤ (p - 1) * (q - 1) ∧ evalC p q γ K M = lo) :
    a (p * q * r) = hi - lo := by
  have hpq0 : 0 < p * q := 𝓉           hp.pos hq.pos
  have hqr' : q < r := by nlinarith
  unfold a
  have hsup : (𝒜            ((𝒥                     (p * q * r) ℤ).natDegree + 1)).sup'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     (p * q * r) ℤ).coeff k) = hi := by
    apply le_antisymm
    · apply 𝓩             
      intro k _
      rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k]
      exact (hbound _ (𝒿          _ hpq0) _).2
    · rcases hmax with ⟨K, hK, M, hM, heq⟩
      rcases exists_k_realizing_KM hp hq hr hpq hqr hpodd hγ hr2 hK hM with ⟨k, hk_le, hk_eq⟩
      rw [← heq, ← hk_eq]
      exact 𝓪              (fun k => (𝒥                     (p * q * r) ℤ).coeff k)
        (𝒞.mpr                (𝔅                 hk_le))
  have hinf : (𝒜            ((𝒥                     (p * q * r) ℤ).natDegree + 1)).inf'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     (p * q * r) ℤ).coeff k) = lo := by
    apply le_antisymm
    · rcases hmin with ⟨K, hK, M, hM, heq⟩
      rcases exists_k_realizing_KM hp hq hr hpq hqr hpodd hγ hr2 hK hM with ⟨k, hk_le, hk_eq⟩
      rw [← heq, ← hk_eq]
      exact 𝓬              (fun k => (𝒥                     (p * q * r) ℤ).coeff k)
        (𝒞.mpr                (𝔅                 hk_le))
    · apply 𝓫             
      intro k _
      rw [coeff_cyclotomic_pqr hp hq hr hpq hqr' hpodd hγ hr2 k]
      exact (hbound _ (𝒿          _ hpq0) _).1
  rw [hsup, hinf]

lemma exists_spread_ge_8 (k : ℕ) (hk : 8 ≤ k) : ∃ n : ℕ, 1 ≤ n ∧ a n = (k : ℤ) := by
  let m := k / 2
  have hm4 : 4 ≤ m := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    𝓀                                    2 h2m0 (Nat.coprime_one_left (2 * m))
  have hp_rem : p % (2 * m) = 1 := by
    change p % (2 * m) = 1 % (2 * m) at hp_mod
    rwa [𝒢                (by omega : 1 < 2 * m)] at hp_mod
  let s := p / (2 * m)
  have hp_eq : p = 2 * s * m + 1 := by
    have hdm := 𝓨               p (2 * m)
    dsimp [s]; rw [hp_rem] at hdm; linarith
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    have hp1 : p = 1 := by rw [hp_eq, hs0]; ring
    omega
  have hp_gt4 : 4 < p := by nlinarith
  have h2s_lt : 2 * s < p := by nlinarith
  have hp_odd : Nat.Coprime 2 p := by
    rw [hp_eq, 𝓂                   , 𝓔          ]
    have : 2 * s * m + 1 = 2 * (s * m) + 1 := by ring
    omega
  have h2s_cop : Nat.Coprime (2 * s) p := by
    rw [𝒬                         ]
    have hd1 : Nat.gcd (2 * s) p ∣ 2 * s := 𝒸                _ _
    have hd2 : Nat.gcd (2 * s) p ∣ p := 𝒷                 _ _
    have hd3 : Nat.gcd (2 * s) p ∣ 2 * s * m := dvd_mul_of_dvd_left hd1 m
    have hd4 : Nat.gcd (2 * s) p ∣ 1 := by
      have hsub : p - 2 * s * m = 1 := by omega
      rw [← hsub]; exact 𝓖           hd2 hd3
    exact 𝓁.mp           hd4
  by_cases hpar : k % 2 = 1
  · -- Odd k = 2 * m + 1: choose q > 2 * p with q ≡ 2 * s (mod p)
    obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
      𝓀                                    (2 * p) hp_prime.ne_zero h2s_cop
    have hγ : (p - m) * q % p = 1 := by
      have hq_rem : q % p = 2 * s := by
        change q % p = (2 * s) % p at hq_mod
        rwa [𝒢                h2s_lt] at hq_mod
      rw [𝒶          , hq_rem, ← 𝒢                h2s_lt, ← 𝒶          ]
      have h1 : (p - m) * (2 * s) + (p - 1) = (2 * s) * p := by
        have hpm : p - 1 = 2 * s * m := by omega
        have hmle : m ≤ p := by nlinarith
        rw [hpm, 𝒱            (p - m) (2 * s), ← 𝓴          , 𝓇                  hmle]
      have h2 : ((p - m) * (2 * s) + (p - 1)) % p = 0 := by
        rw [h1, 𝔈               ]
      rw [𝒩          , 𝒢                (by omega : p - 1 < p)] at h2
      have hlt := 𝒿          ((p - m) * (2 * s)) hp_prime.pos
      by_cases h0 : (p - m) * (2 * s) % p = 0
      · rw [h0, zero_add, 𝒢                (by omega)] at h2; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2; omega
    have hpq_ne0 : p * q ≠ 0 := 𝔍               hp_prime.ne_zero hq_prime.ne_zero
    have hhalf_cop : Nat.Coprime ((p * q - 1) / 2) (p * q) := by
      have hodd_pq : p * q % 2 = 1 := by
        have hp2 : p % 2 = 1 := 𝒹                       hp_prime |>.resolve_left (by omega)
        have hq2 : q % 2 = 1 := 𝒹                       hq_prime |>.resolve_left (by omega)
        rw [𝒶          , hp2, hq2]
      have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
      rw [𝒬                         ]
      have hd1 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ (p * q - 1) / 2 := 𝒸                _ _
      have hd2 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ p * q := 𝒷                 _ _
      have hd3 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 2 * ((p * q - 1) / 2) := dvd_mul_of_dvd_right hd1 2
      have hd4 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 1 := by
        have hsub : p * q - 2 * ((p * q - 1) / 2) = 1 := by omega
        have hdv := 𝓖           hd2 hd3
        rwa [hsub] at hdv
      exact 𝓁.mp           hd4
    obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ :=
      𝓀                                    (p * q) hpq_ne0 hhalf_cop
    have hr2 : (2 * r + 1) % (p * q) = 0 := by
      have hodd_pq : p * q % 2 = 1 := by
        have hp2 : p % 2 = 1 := 𝒹                       hp_prime |>.resolve_left (by omega)
        have hq2 : q % 2 = 1 := 𝒹                       hq_prime |>.resolve_left (by omega)
        rw [𝒶          , hp2, hq2]
      have h1 : 2 * r + 1 ≡ 2 * ((p * q - 1) / 2) + 1 [MOD p * q] :=
        𝓸                   1 (𝓻                  2 hr_mod)
      change (2 * r + 1) % (p * q) = (2 * ((p * q - 1) / 2) + 1) % (p * q) at h1
      have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
      rw [h2eq, 𝓚           ] at h1; exact h1
    refine ⟨p * q * r, 𝓉           (𝓉           hp_prime.pos hq_prime.pos) hr_prime.pos, ?_⟩
    have hm_le_p3 : m + 2 ≤ p - 1 := by
      have : 2 * m ≤ 2 * s * m := by
        calc 2 * m = 2 * 1 * m := by ring
          _ ≤ 2 * s * m := 𝒦                    m (𝓑                   2 hs1)
      omega
    have hm1q_lt_pq : m * q + 2 * q < p * q := by
      have h1 : (m + 3) * q ≤ p * q := 𝒦                    q (by omega)
      have h2 : (m + 3) * q = m * q + 3 * q := 𝒳           _ _ _
      omega
    have h2m1s_lt : 2 * ((m - 1) * s) < p := by
      have h1 : (m - 1) * s ≤ m * s := 𝒦                    s (by omega)
      have h2 : 2 * (m * s) = 2 * s * m := by ring
      omega
    have hdeg_ge : m * q + 2 + 2 * ((m - 1) * s) + 2 ≤ (p - 1) * (q - 1) := by
      have h2 : (p - 1) * (q - 1) = (p - 1) * q - (p - 1) := 𝔊               _ _
      have h3 : (m + 2) * q ≤ (p - 1) * q := 𝒦                    q hm_le_p3
      have h4 : (m + 2) * q = m * q + 2 * q := 𝒳           _ _ _
      omega
    have ha := a_pqr_eq (lo := -(m : ℤ)) (hi := (m : ℤ) + 1) hp_prime hq_prime hr_prime
      (by omega) hr_gt (by omega) hγ hr2
      (by
        intro K hK M
        by_cases hcase1 : K + 2 * (p - 1) + 2 * q < p * q
        · rcases evalC_caseI_eq_windowSum (by omega) hq_gt hp_odd hγ (by omega) hcase1 with
            ⟨K', L', hL', hK', heq⟩
          rw [heq]
          exact windowSum_case1_bounds hp_eq (by omega) hs1 hq_gt hL' hK'
        · have hb := evalC_caseII_bounds hp_gt4 hq_gt hp_odd hγ (by omega) hK (by omega) (M := M)
          omega)
      ⟨m * q - (p - 1), by omega, m * q, by omega,
        evalC_witness_case1_max hp_eq (by omega) hs1 hq_gt hγ⟩
      ⟨m * q + 2, by omega, m * q + 2 + 2 * ((m - 1) * s), hdeg_ge,
        evalC_witness_case1_min hp_eq (by omega) hs1 hq_gt hγ⟩
    rw [ha]; omega
  · -- Even k = 2 * m: choose q > 2 * p with q ≡ p - 2 * s (mod p)
    have hcop_neg : Nat.Coprime (p - 2 * s) p := by
      rw [𝒬                         ]
      have hd1 : Nat.gcd (p - 2 * s) p ∣ p - 2 * s := 𝒸                _ _
      have hd2 : Nat.gcd (p - 2 * s) p ∣ p := 𝒷                 _ _
      have hd3 : Nat.gcd (p - 2 * s) p ∣ 2 * s := by
        have hsub : p - (p - 2 * s) = 2 * s := by omega
        have hdv := 𝓖           hd2 hd1
        rwa [hsub] at hdv
      have hd4 : Nat.gcd (p - 2 * s) p ∣ Nat.gcd (2 * s) p := 𝔐           hd3 hd2
      rw [𝒬.mp                          h2s_cop] at hd4
      exact 𝓁.mp           hd4
    obtain ⟨q, hq_gt3, hq_prime, hq_mod⟩ :=
      𝓀                                    (3 * p) hp_prime.ne_zero hcop_neg
    have hq_gt : 2 * p < q := by omega
    have hγ : m * q % p = 1 := by
      have hq_rem : q % p = p - 2 * s := by
        change q % p = (p - 2 * s) % p at hq_mod
        rwa [𝒢                (by omega : p - 2 * s < p)] at hq_mod
      rw [𝒶          , hq_rem, ← 𝒢                (by omega : p - 2 * s < p), ← 𝒶          ]
      have h1 : m * (p - 2 * s) + (p - 1) = m * p := by
        have hpm : p - 1 = 2 * s * m := by omega
        have hmul : m * (2 * s) = p - 1 := by rw [hpm]; ring
        rw [← hmul, ← 𝓴          , 𝓇                  (le_of_lt h2s_lt)]
      have h2 : (m * (p - 2 * s) + (p - 1)) % p = 0 := by
        rw [h1, 𝔈               ]
      rw [𝒩          , 𝒢                (by omega : p - 1 < p)] at h2
      have hlt := 𝒿          (m * (p - 2 * s)) hp_prime.pos
      by_cases h0 : m * (p - 2 * s) % p = 0
      · rw [h0, zero_add, 𝒢                (by omega)] at h2; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega)] at h2; omega
    have hpq_ne0 : p * q ≠ 0 := 𝔍               hp_prime.ne_zero hq_prime.ne_zero
    have hhalf_cop : Nat.Coprime ((p * q - 1) / 2) (p * q) := by
      have hodd_pq : p * q % 2 = 1 := by
        have hp2 : p % 2 = 1 := 𝒹                       hp_prime |>.resolve_left (by omega)
        have hq2 : q % 2 = 1 := 𝒹                       hq_prime |>.resolve_left (by omega)
        rw [𝒶          , hp2, hq2]
      have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
      rw [𝒬                         ]
      have hd1 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ (p * q - 1) / 2 := 𝒸                _ _
      have hd2 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ p * q := 𝒷                 _ _
      have hd3 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 2 * ((p * q - 1) / 2) := dvd_mul_of_dvd_right hd1 2
      have hd4 : Nat.gcd ((p * q - 1) / 2) (p * q) ∣ 1 := by
        have hsub : p * q - 2 * ((p * q - 1) / 2) = 1 := by omega
        have hdv := 𝓖           hd2 hd3
        rwa [hsub] at hdv
      exact 𝓁.mp           hd4
    obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ :=
      𝓀                                    (p * q) hpq_ne0 hhalf_cop
    have hr2 : (2 * r + 1) % (p * q) = 0 := by
      have hodd_pq : p * q % 2 = 1 := by
        have hp2 : p % 2 = 1 := 𝒹                       hp_prime |>.resolve_left (by omega)
        have hq2 : q % 2 = 1 := 𝒹                       hq_prime |>.resolve_left (by omega)
        rw [𝒶          , hp2, hq2]
      have h1 : 2 * r + 1 ≡ 2 * ((p * q - 1) / 2) + 1 [MOD p * q] :=
        𝓸                   1 (𝓻                  2 hr_mod)
      change (2 * r + 1) % (p * q) = (2 * ((p * q - 1) / 2) + 1) % (p * q) at h1
      have h2eq : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
      rw [h2eq, 𝓚           ] at h1; exact h1
    refine ⟨p * q * r, 𝓉           (𝓉           hp_prime.pos hq_prime.pos) hr_prime.pos, ?_⟩
    have hm_le_p3 : m + 2 ≤ p - 1 := by
      have : 2 * m ≤ 2 * s * m := by
        calc 2 * m = 2 * 1 * m := by ring
          _ ≤ 2 * s * m := 𝒦                    m (𝓑                   2 hs1)
      omega
    have hm1q_lt_pq : m * q + 2 * q < p * q := by
      have h1 : (m + 3) * q ≤ p * q := 𝒦                    q (by omega)
      have h2 : (m + 3) * q = m * q + 3 * q := 𝒳           _ _ _
      omega
    have h2m1s_lt : 2 * ((m - 1) * s) < p := by
      have h1 : (m - 1) * s ≤ m * s := 𝒦                    s (by omega)
      have h2 : 2 * (m * s) = 2 * s * m := by ring
      omega
    have hdeg_ge1 : m * q + p - 1 + 2 ≤ (p - 1) * (q - 1) := by
      have h2 : (p - 1) * (q - 1) = (p - 1) * q - (p - 1) := 𝔊               _ _
      have h3 : (m + 2) * q ≤ (p - 1) * q := 𝒦                    q hm_le_p3
      have h4 : (m + 2) * q = m * q + 2 * q := 𝒳           _ _ _
      omega
    have ha := a_pqr_eq (lo := -(m : ℤ)) (hi := (m : ℤ)) hp_prime hq_prime hr_prime
      (by omega) hr_gt (by omega) hγ hr2
      (by
        intro K hK M
        by_cases hcase1 : K + 2 * (p - 1) + 2 * q < p * q
        · rcases evalC_caseI_eq_windowSum (by omega) hq_gt hp_odd hγ (by omega) hcase1 with
            ⟨K', L', hL', hK', heq⟩
          rw [heq]
          exact ⟨windowSum_case2_ge hp_eq (by omega) hs1 hq_gt hγ hL' hK',
                 windowSum_case2_le hp_eq (by omega) hs1 hq_gt hγ hL' hK'⟩
        · have hb := evalC_caseII_bounds hp_gt4 hq_gt hp_odd hγ (by omega) hK (by omega) (M := M)
          omega)
      ⟨m * q + 2 * s, by omega, m * q + p - 1, hdeg_ge1,
        evalC_witness_case2_max hp_eq (by omega) hs1 hq_gt3 hγ⟩
      ⟨m * q + 1, by omega, m * q + 1 + 2 * ((m - 1) * s), by
        have h1 : 2 * ((m - 1) * s) + 2 ≤ p - 1 := by
          have hm1 : (m - 1) * s + s = m * s := by
            rw [← 𝓶              , 𝓇                  (by omega : 1 ≤ m)]
          have h2sm : 2 * s * m = 2 * (m * s) := by ring
          omega
        omega,
        evalC_witness_case2_min hp_eq (by omega) hs1 hq_gt hγ⟩
    rw [ha]; omega

/-! ### Part 4: Small cases k = 0, 1, 2, 3, 4, 5, 6, 7 -/

lemma evalC_bounds_of_breakpoints {p q γ K : ℕ} {lo hi : ℤ}
    (h0 : lo ≤ 0 ∧ 0 ≤ hi)
    (hx : ∀ u ∈ 𝒜            p, lo ≤ evalC p q γ K ((K + 2 * u) % (p * q)) ∧
      evalC p q γ K ((K + 2 * u) % (p * q)) ≤ hi)
    (hy : ∀ u ∈ 𝒜            p, lo ≤ evalC p q γ K ((K + 2 * q + 2 * u) % (p * q)) ∧
      evalC p q γ K ((K + 2 * q + 2 * u) % (p * q)) ≤ hi)
    (M : ℕ) :
    lo ≤ evalC p q γ K M ∧ evalC p q γ K M ≤ hi := by
  let S := (𝒜            p).image (fun u => (K + 2 * u) % (p * q)) ∪
           (𝒜            p).image (fun u => (K + 2 * q + 2 * u) % (p * q))
  let Sle := S.filter (fun z => z ≤ M)
  by_cases hne : Sle.Nonempty
  · let M' := Sle.max' hne
    have hM'_mem : M' ∈ Sle := 𝔧               Sle hne
    have hM'_S : M' ∈ S := (𝒪.mp                 hM'_mem).1
    have hM'_le : M' ≤ M := (𝒪.mp                 hM'_mem).2
    have hiff : ∀ z ∈ S, z ≤ M ↔ z ≤ M' := by
      intro z hz
      constructor
      · intro hle; exact 𝔨              Sle z (𝒪.mpr                 ⟨hz, hle⟩)
      · intro hle; exact le_trans hle hM'_le
    have heq : evalC p q γ K M = evalC p q γ K M' := by
      unfold evalC
      apply 𝒵                rfl
      intro u hu
      have hxS : (K + 2 * u) % (p * q) ∈ S :=
        𝓼                     _ (𝓓                       _ hu)
      have hyS : (K + 2 * q + 2 * u) % (p * q) ∈ S :=
        𝓺                      _ (𝓓                       _ hu)
      simp only [hiff _ hxS, hiff _ hyS]
    rw [heq]
    rcases 𝔤.mp                hM'_S with h1 | h2
    · rcases 𝒲.mp                h1 with ⟨u, hu, heq'⟩; rw [← heq']; exact hx u hu
    · rcases 𝒲.mp                h2 with ⟨u, hu, heq'⟩; rw [← heq']; exact hy u hu
  · rw [𝔣                               ] at hne
    have hzero : evalC p q γ K M = 0 := by
      unfold evalC
      apply 𝓯                 
      intro u hu
      have hnx : ¬ ((K + 2 * u) % (p * q) ≤ M) := by
        intro hle
        have hmem : (K + 2 * u) % (p * q) ∈ Sle :=
          𝒪.mpr                 ⟨𝓼                     _ (𝓓                       _ hu), hle⟩
        rw [hne] at hmem; exact 𝔂                   _ hmem
      have hny : ¬ ((K + 2 * q + 2 * u) % (p * q) ≤ M) := by
        intro hle
        have hmem : (K + 2 * q + 2 * u) % (p * q) ∈ Sle :=
          𝒪.mpr                 ⟨𝓺                      _ (𝓓                       _ hu), hle⟩
        rw [hne] at hmem; exact 𝔂                   _ hmem
      simp [hnx, hny]
    rw [hzero]; exact h0

lemma a_two : a 2 = 0 := by
  unfold a
  have hdeg : (𝒥                     2 ℤ).natDegree = 1 := by
    rw [𝓠                        ]; exact 𝔙                            1
  have hcoeff : ∀ k ≤ 1, (𝒥                     2 ℤ).coeff k = 1 := by
    intro k hk; rw [𝓠                        ]
    interval_cases k <;> simp [coeff_one]
  have hsup : (𝒜            ((𝒥                     2 ℤ).natDegree + 1)).sup'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     2 ℤ).coeff k) = 1 := by
    apply le_antisymm
    · apply 𝓩             ; intro k hk; rw [𝒞               , hdeg] at hk; rw [hcoeff k (by omega)]
    · rw [← hcoeff 0 (by omega)]
      exact 𝓪              (fun k => (𝒥                     2 ℤ).coeff k)
        (𝒞.mpr                (𝓈            _))
  have hinf : (𝒜            ((𝒥                     2 ℤ).natDegree + 1)).inf'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     2 ℤ).coeff k) = 1 := by
    apply le_antisymm
    · rw [← hcoeff 0 (by omega)]
      exact 𝓬              (fun k => (𝒥                     2 ℤ).coeff k)
        (𝒞.mpr                (𝓈            _))
    · apply 𝓫             ; intro k hk; rw [𝒞               , hdeg] at hk; rw [hcoeff k (by omega)]
  rw [hsup, hinf]; norm_num

lemma a_four : a 4 = 1 := by
  unfold a
  have hc4 : 𝒥                     4 ℤ = X ^ 2 + 1 := by
    have hmul : (X ^ 2 - 1 : ℤ[X]) * 𝒥                     4 ℤ = X ^ 4 - 1 := by
      have h4 := 𝔓                                           (n := 4) (by norm_num) ℤ
      have hdivs : Nat.divisors 4 = {1, 2, 4} := by decide
      rw [hdivs] at h4
      simp only [𝔢                 , 𝔦                , 𝔥                   , OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, 𝔡                    ,
        𝓎                        , 𝓠                        ] at h4
      linear_combination h4
    have hmul' : (X ^ 2 - 1 : ℤ[X]) * (X ^ 2 + 1) = X ^ 4 - 1 := by ring
    have hne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := by
      intro h; have h0 := congr_arg (fun P => P.coeff 0) h; simp at h0
    exact mul_left_cancel₀ hne (hmul.trans hmul'.symm)
  have hdeg : (𝒥                     4 ℤ).natDegree = 2 := by
    rw [hc4, 𝔖                                               ]
    · exact 𝔘                          2
    · simp
  have h0 : (𝒥                     4 ℤ).coeff 0 = 1 := by rw [hc4]; simp [coeff_one]
  have h1 : (𝒥                     4 ℤ).coeff 1 = 0 := by rw [hc4]; simp [coeff_one, coeff_X_pow]
  have h2 : (𝒥                     4 ℤ).coeff 2 = 1 := by rw [hc4]; simp [coeff_one]
  have hsup : (𝒜            ((𝒥                     4 ℤ).natDegree + 1)).sup'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     4 ℤ).coeff k) = 1 := by
    apply le_antisymm
    · apply 𝓩             ; intro k hk; rw [𝒞               , hdeg] at hk
      interval_cases k <;> omega
    · rw [← h0]
      exact 𝓪              (fun k => (𝒥                     4 ℤ).coeff k)
        (𝒞.mpr                (𝓈            _))
  have hinf : (𝒜            ((𝒥                     4 ℤ).natDegree + 1)).inf'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     4 ℤ).coeff k) = 0 := by
    apply le_antisymm
    · rw [← h1]
      exact 𝓬              (fun k => (𝒥                     4 ℤ).coeff k)
        (𝒞.mpr                (by omega))
    · apply 𝓫             ; intro k hk; rw [𝒞               , hdeg] at hk
      interval_cases k <;> omega
  rw [hsup, hinf]; norm_num

lemma a_one : a 1 = 2 := by
  unfold a
  have hdeg : (𝒥                     1 ℤ).natDegree = 1 := by
    rw [𝓎                        ]; exact 𝔗                            1
  have h0 : (𝒥                     1 ℤ).coeff 0 = -1 := by rw [𝓎                        ]; simp [coeff_one]
  have h1 : (𝒥                     1 ℤ).coeff 1 = 1 := by rw [𝓎                        ]; simp [coeff_one]
  have hsup : (𝒜            ((𝒥                     1 ℤ).natDegree + 1)).sup'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     1 ℤ).coeff k) = 1 := by
    apply le_antisymm
    · apply 𝓩             ; intro k hk; rw [𝒞               , hdeg] at hk
      interval_cases k <;> omega
    · rw [← h1]
      exact 𝓪              (fun k => (𝒥                     1 ℤ).coeff k)
        (𝒞.mpr                (by omega))
  have hinf : (𝒜            ((𝒥                     1 ℤ).natDegree + 1)).inf'
      ⟨0, 𝒞.mpr                (𝓈            _)⟩
      (fun k => (𝒥                     1 ℤ).coeff k) = -1 := by
    apply le_antisymm
    · rw [← h0]
      exact 𝓬              (fun k => (𝒥                     1 ℤ).coeff k)
        (𝒞.mpr                (𝓈            _))
    · apply 𝓫             ; intro k hk; rw [𝒞               , hdeg] at hk
      interval_cases k <;> omega
  rw [hsup, hinf]; norm_num

lemma a_k3 : a (3 * 5 * 37) = 3 := by
  have h := a_pqr_eq (p := 3) (q := 5) (r := 37) (γ := 2) (lo := -2) (hi := 1)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      have hbp : ∀ K ∈ 𝒜            15,
          (∀ u ∈ 𝒜            3, (-2 : ℤ) ≤ evalC 3 5 2 K ((K + 2 * u) % 15) ∧
            evalC 3 5 2 K ((K + 2 * u) % 15) ≤ 1) ∧
          (∀ u ∈ 𝒜            3, (-2 : ℤ) ≤ evalC 3 5 2 K ((K + 10 + 2 * u) % 15) ∧
            evalC 3 5 2 K ((K + 10 + 2 * u) % 15) ≤ 1) := by decide
      have hK' := hbp K (𝒞.mpr                hK)
      exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨0, by decide, 0, by decide, by decide⟩
    ⟨1, by decide, 1, by decide, by decide⟩
  omega

lemma a_k4 : a (5 * 13 * 97) = 4 := by
  have h := a_pqr_eq (p := 5) (q := 13) (r := 97) (γ := 2) (lo := -2) (hi := 2)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      by_cases hcase1 : K + 2 * (5 - 1) + 2 * 13 < 5 * 13
      · rcases evalC_caseI_eq_windowSum (γ := 2) (by decide) (by decide) (by decide) (by decide) (by decide) hcase1 with
          ⟨K', L', hL', hK', heq⟩
        rw [heq]
        exact ⟨windowSum_case2_ge (m := 2) (s := 1) rfl (by decide) (by decide) (by decide) (by decide) hL' hK',
               windowSum_case2_le (m := 2) (s := 1) rfl (by decide) (by decide) (by decide) (by decide) hL' hK'⟩
      · have hbp : ∀ K ∈ 𝓒          31 65,
            (∀ u ∈ 𝒜            5, (-2 : ℤ) ≤ evalC 5 13 2 K ((K + 2 * u) % 65) ∧
              evalC 5 13 2 K ((K + 2 * u) % 65) ≤ 2) ∧
            (∀ u ∈ 𝒜            5, (-2 : ℤ) ≤ evalC 5 13 2 K ((K + 26 + 2 * u) % 65) ∧
              evalC 5 13 2 K ((K + 26 + 2 * u) % 65) ≤ 2) := by decide
        have hK' := hbp K (𝓗.mpr              ⟨by omega, hK⟩)
        exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨1, by decide, 29, by decide, by decide⟩
    ⟨0, by decide, 30, by decide, by decide⟩
  omega

lemma a_k5 : a (5 * 7 * 157) = 5 := by
  have h := a_pqr_eq (p := 5) (q := 7) (r := 157) (γ := 3) (lo := -2) (hi := 3)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      have hbp : ∀ K ∈ 𝒜            35,
          (∀ u ∈ 𝒜            5, (-2 : ℤ) ≤ evalC 5 7 3 K ((K + 2 * u) % 35) ∧
            evalC 5 7 3 K ((K + 2 * u) % 35) ≤ 3) ∧
          (∀ u ∈ 𝒜            5, (-2 : ℤ) ≤ evalC 5 7 3 K ((K + 14 + 2 * u) % 35) ∧
            evalC 5 7 3 K ((K + 14 + 2 * u) % 35) ≤ 3) := by decide
      have hK' := hbp K (𝒞.mpr                hK)
      exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨10, by decide, 14, by decide, by decide⟩
    ⟨0, by decide, 14, by decide, by decide⟩
  omega

lemma a_k6 : a (7 * 19 * 199) = 6 := by
  have h := a_pqr_eq (p := 7) (q := 19) (r := 199) (γ := 3) (lo := -3) (hi := 3)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      by_cases hcase1 : K + 2 * (7 - 1) + 2 * 19 < 7 * 19
      · rcases evalC_caseI_eq_windowSum (γ := 3) (by decide) (by decide) (by decide) (by decide) (by decide) hcase1 with
          ⟨K', L', hL', hK', heq⟩
        rw [heq]
        exact ⟨windowSum_case2_ge (m := 3) (s := 1) rfl (by decide) (by decide) (by decide) (by decide) hL' hK',
               windowSum_case2_le (m := 3) (s := 1) rfl (by decide) (by decide) (by decide) (by decide) hL' hK'⟩
      · have hbp : ∀ K ∈ 𝓒          83 133,
            (∀ u ∈ 𝒜            7, (-3 : ℤ) ≤ evalC 7 19 3 K ((K + 2 * u) % 133) ∧
              evalC 7 19 3 K ((K + 2 * u) % 133) ≤ 3) ∧
            (∀ u ∈ 𝒜            7, (-3 : ℤ) ≤ evalC 7 19 3 K ((K + 38 + 2 * u) % 133) ∧
              evalC 7 19 3 K ((K + 38 + 2 * u) % 133) ≤ 3) := by decide
        have hK' := hbp K (𝓗.mpr              ⟨by omega, hK⟩)
        exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨1, by decide, 43, by decide, by decide⟩
    ⟨0, by decide, 42, by decide, by decide⟩
  omega

lemma a_k7 : a (7 * 23 * 241) = 7 := by
  have h := a_pqr_eq (p := 7) (q := 23) (r := 241) (γ := 4) (lo := -3) (hi := 4)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by
      intro K hK M
      by_cases hcase1 : K + 2 * (7 - 1) + 2 * 23 < 7 * 23
      · rcases evalC_caseI_eq_windowSum (γ := 4) (by decide) (by decide) (by decide) (by decide) (by decide) hcase1 with
          ⟨K', L', hL', hK', heq⟩
        rw [heq]
        exact windowSum_case1_bounds (m := 3) (s := 1) rfl (by decide) (by decide) (by decide) hL' hK'
      · have hbp : ∀ K ∈ 𝓒          103 161,
            (∀ u ∈ 𝒜            7, (-3 : ℤ) ≤ evalC 7 23 4 K ((K + 2 * u) % 161) ∧
              evalC 7 23 4 K ((K + 2 * u) % 161) ≤ 4) ∧
            (∀ u ∈ 𝒜            7, (-3 : ℤ) ≤ evalC 7 23 4 K ((K + 46 + 2 * u) % 161) ∧
              evalC 7 23 4 K ((K + 46 + 2 * u) % 161) ≤ 4) := by decide
        have hK' := hbp K (𝓗.mpr              ⟨by omega, hK⟩)
        exact evalC_bounds_of_breakpoints ⟨by omega, by omega⟩ hK'.1 hK'.2 M)
    ⟨11, by decide, 61, by decide, by decide⟩
    ⟨3, by decide, 53, by decide, by decide⟩
  omega

theorem main_proof : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = (k : ℤ) := by
  intro k
  match k with
  | 0 => exact ⟨2, by omega, a_two⟩
  | 1 => exact ⟨4, by omega, a_four⟩
  | 2 => exact ⟨1, by omega, a_one⟩
  | 3 => exact ⟨3 * 5 * 37, by omega, a_k3⟩
  | 4 => exact ⟨5 * 13 * 97, by omega, a_k4⟩
  | 5 => exact ⟨5 * 7 * 157, by omega, a_k5⟩
  | 6 => exact ⟨7 * 19 * 199, by omega, a_k6⟩
  | 7 => exact ⟨7 * 23 * 241, by omega, a_k7⟩
  | k + 8 => exact exists_spread_ge_8 (k + 8) (by omega)

end OMA.A345079Proof

open OMA.A345079Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a345079.main :=
  main_proof

