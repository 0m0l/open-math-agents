import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA236511.conjecture.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean (via LTS Wiki)

/-! Bertrand's postulate for primes congruent to 1 modulo 10, proved directly.

Below 2 ^ 64: a chain of 58 primes congruent to 1 modulo 10 with Lucas certificates.
Above 2 ^ 64: two relaxed Chebyshev schemes in residue classes modulo 10. A table entry
(qe, a, k, c) stands for c times the sum of log n over n <= y / k with n % qe = a. Writing
log n as the sum of the von Mangoldt function over the divisors of n turns a table into a sum
of Lambda(m) W_b(y / m) over m <= y, with b = m % 10 and an explicit weight W_b(t). Both
tables have integer coefficients and period 300, and the kernel checks, for all ten classes b
and all t in one period, that  W_b(t) <= [b = 1]  (lower scheme)  and
W_b(t) + [b = 1] <= [t >= 300]  (upper scheme, one tail term psi(y / 300)). With elementary
two-sided bounds for the class log-sums this gives, for psi_1(y) = sum of Lambda(m) over
m <= y with m % 10 = 1,
  0.17628 y - 25 E(y) <= psi_1(y) <= 0.32001 y + (log 4 + 4) y / 300 + 14 E(y),
with E(y) = 2 log (y + 10) + log 10 + 1. So psi_1(2 r) - psi_1(r) > 0.007 r, more than the prime
powers up to 2 r can carry (psi - theta <= 2 sqrt x log x), hence a prime s = 1 mod 10 with
r < s < 2 r. -/

namespace OeisA236511Bertrand10

/-! ### Below 2 ^ 64: the prime chain -/

def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod fuel ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (a * h) % m else h

theorem powMod_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powMod fuel a e m = a ^ e % m := by
  induction fuel generalizing a e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powMod]
  | succ fuel ih =>
    simp only [powMod]
    split_ifs with h0 hodd
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih ((a * a) % m) (e / 2) hhalf]
      have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      congr 2
      omega
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih ((a * a) % m) (e / 2) hhalf]
      have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      rw [hsq]
      congr 2
      omega

def isSmallPrime (q : ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 71 * 71 ∧ ∀ d : Fin 70, d.val + 2 < q → q % (d.val + 2) ≠ 0)

theorem prime_of_isSmallPrime {q : ℕ} (hq : isSmallPrime q = true) : q.Prime := by
  simp only [isSmallPrime, decide_eq_true_eq] at hq
  obtain ⟨h2, hlt, hdiv⟩ := hq
  have hs : q.sqrt < 71 := Nat.sqrt_lt.mpr hlt
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hds hdvd => ?_⟩
  have h1 : d - 2 < 70 := by omega
  have h2' : (⟨d - 2, h1⟩ : Fin 70).val + 2 = d := by dsimp; omega
  have hltq : d < q := lt_of_le_of_lt hds (Nat.sqrt_lt_self h2)
  have hne := hdiv ⟨d - 2, h1⟩ (by omega)
  rw [h2'] at hne
  exact hne (Nat.mod_eq_zero_of_dvd hdvd)

theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (fac : List (ℕ × ℕ)),
      fac.all (fun qe => isSmallPrime qe.1) = true →
      q ∣ (fac.map (fun qe => qe.1 ^ qe.2)).prod →
      ∃ qe ∈ fac, qe.1 = q
  | [], _, hd => by
    simp at hd
    exact absurd hd hq.ne_one
  | qe :: rest, hall, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hq1 := hq.dvd_of_dvd_pow h1
      have hp1 := prime_of_isSmallPrime hall.1
      have heq := (Nat.dvd_prime hp1).mp hq1 |>.resolve_left hq.ne_one
      exact ⟨qe, List.mem_cons_self .., heq.symm⟩
    · obtain ⟨x, hx, heq⟩ := mem_of_prime_dvd_prod hq rest hall.2 h2
      exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩

theorem prime_of_lucas {p a : ℕ} {fac : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hp66 : p < 2 ^ 66)
    (hpr : fac.all (fun qe => isSmallPrime qe.1) = true)
    (hprod : (fac.map (fun qe => qe.1 ^ qe.2)).prod = p - 1)
    (hpow : powMod 66 a (p - 1) p = 1)
    (hfac : fac.all (fun qe => decide (powMod 66 a ((p - 1) / qe.1) p ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hpow' : a ^ (p - 1) % p = 1 := by
    rwa [powMod_eq 66 a (p - 1) p (by omega)] at hpow
  have hcast : ((a : ZMod p) ^ (p - 1)) = 1 := by
    have h1 : ((a ^ (p - 1) % p : ℕ) : ZMod p) = (1 : ℕ) := by rw [hpow']
    simpa [ZMod.natCast_mod] using h1
  have hmul : (a : ZMod p) * (a : ZMod p) ^ (p - 2) = 1 := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hcast]
  let u : (ZMod p)ˣ := ⟨(a : ZMod p), (a : ZMod p) ^ (p - 2), hmul, by rw [mul_comm, hmul]⟩
  have hu : u ^ (p - 1) = 1 := by
    ext
    simpa [u] using hcast
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne hle hne
    have hpos : 0 < orderOf u := orderOf_pos u
    have hqgt : 1 < (p - 1) / orderOf u := by
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 < k := by nlinarith
      rw [hk, Nat.mul_div_cancel_left _ hpos]
      exact hk1
    obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
    have hqp1 : q ∣ p - 1 := dvd_trans hqdvd (Nat.div_dvd_of_dvd hdvd)
    obtain ⟨qe, hmem, hqe⟩ := mem_of_prime_dvd_prod hqp fac hpr (hprod.symm ▸ hqp1)
    have hne1 : powMod 66 a ((p - 1) / q) p ≠ 1 := by
      have hall := List.all_eq_true.mp hfac qe hmem
      rw [hqe] at hall
      exact decide_eq_true_eq.mp hall
    have hord_dvd : orderOf u ∣ (p - 1) / q := by
      rcases hqdvd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : orderOf u * ((p - 1) / orderOf u) = p - 1 := Nat.mul_div_cancel' hdvd
      rw [hm] at h1
      have h2 : q * (orderOf u * m) = p - 1 := by linarith
      rw [← h2, Nat.mul_div_cancel_left _ hqp.pos]
    have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hzq : ((a : ZMod p) ^ ((p - 1) / q)) = 1 := by
      have := congrArg Units.val huq
      simpa [u] using this
    have hmodq : a ^ ((p - 1) / q) % p = 1 := by
      have h1 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hzq
      have h2 := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
    have heq' : powMod 66 a ((p - 1) / q) p = a ^ ((p - 1) / q) % p :=
      powMod_eq 66 a ((p - 1) / q) p (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    exact hne1 (heq'.trans hmodq)
  have hcard : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient] at hcard
  have htot_le : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcard
  by_contra hnp
  rw [Nat.prime_def_lt] at hnp
  push Not at hnp
  obtain ⟨d, hdlt, hddvd, hd1⟩ := hnp hp2
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (by omega)
  have hncop : ¬ p.Coprime d := by
    intro hc
    have := Nat.dvd_gcd hddvd (dvd_refl d)
    rw [hc.gcd_eq_one] at this
    exact hd1 (Nat.dvd_one.mp this)
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hx.1⟩⟩
    · rintro rfl; exact hncop hx.2
    · rintro rfl
      have h0 : p.Coprime 0 ↔ p = 1 := Nat.coprime_zero_right p
      exact (by omega : p ≠ 1) (h0.mp hx.2)
  have hcard_le := Finset.card_le_card hsub
  have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hdmem : d ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hdlt⟩
  rw [Finset.card_erase_of_mem hdmem, Finset.card_erase_of_mem h0mem, Finset.card_range] at hcard_le
  have htot_ub : p.totient ≤ p - 1 - 1 := by
    simpa [Nat.totient] using hcard_le
  have hle : p - 1 ≤ p - 1 - 1 := le_trans htot_le htot_ub
  exact Nat.not_lt.mpr hle (Nat.sub_lt (Nat.sub_pos_of_lt hp2) Nat.zero_lt_one)

def chainOk : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | prev, [] => decide (2 ^ 64 ≤ prev)
  | prev, (p, a, fac) :: rest =>
    decide (prev < p ∧ p < 2 * prev ∧ p % 10 = 1 ∧ p < 2 ^ 66) &&
    fac.all (fun qe => isSmallPrime qe.1) &&
    decide ((fac.map (fun qe => qe.1 ^ qe.2)).prod = p - 1) &&
    decide (powMod 66 a (p - 1) p = 1) &&
    fac.all (fun qe => decide (powMod 66 a ((p - 1) / qe.1) p ≠ 1)) &&
    chainOk p rest

theorem cover_of_chainOk (prev : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ)))
    (hok : chainOk prev L = true) (r : ℕ) (hlo : prev ≤ r) (hhi : r < 2 ^ 64) :
    ∃ s : ℕ, r < s ∧ s < 2 * r ∧ s.Prime ∧ s % 10 = 1 := by
  induction L generalizing prev with
  | nil =>
    simp only [chainOk, decide_eq_true_eq] at hok
    omega
  | cons hd rest ih =>
    rcases hd with ⟨p, a, fac⟩
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2, h10, h66⟩, hpr⟩, hprod⟩, hpow⟩, hfac⟩, hrest⟩
    by_cases hrp : r < p
    · exact ⟨p, hrp, by omega, prime_of_lucas (by omega) h66 hpr hprod hpow hfac, h10⟩
    · exact ih p hrest (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem finite_cover (r : ℕ) (hlo : 131 ≤ r) (hhi : r < 2 ^ 64) :
    ∃ s : ℕ, r < s ∧ s < 2 * r ∧ s.Prime ∧ s % 10 = 1 := by
  refine cover_of_chainOk 131 [
(251, 6, [(2,1),(5,3)]),
  (491, 2, [(2,1),(5,1),(7,2)]),
  (971, 6, [(2,1),(5,1),(97,1)]),
  (1931, 2, [(2,1),(5,1),(193,1)]),
  (3851, 2, [(2,1),(5,2),(7,1),(11,1)]),
  (7691, 2, [(2,1),(5,1),(769,1)]),
  (15361, 7, [(2,10),(3,1),(5,1)]),
  (30671, 11, [(2,1),(5,1),(3067,1)]),
  (61291, 3, [(2,1),(3,3),(5,1),(227,1)]),
  (122561, 3, [(2,6),(5,1),(383,1)]),
  (245071, 3, [(2,1),(3,2),(5,1),(7,1),(389,1)]),
  (490111, 13, [(2,1),(3,1),(5,1),(17,1),(31,2)]),
  (980131, 10, [(2,1),(3,1),(5,1),(37,1),(883,1)]),
  (1960261, 10, [(2,2),(3,1),(5,1),(37,1),(883,1)]),
  (3920401, 17, [(2,4),(3,4),(5,2),(11,2)]),
  (7840561, 37, [(2,4),(3,1),(5,1),(7,1),(13,1),(359,1)]),
  (15681031, 13, [(2,1),(3,1),(5,1),(283,1),(1847,1)]),
  (31361521, 17, [(2,4),(3,1),(5,1),(149,1),(877,1)]),
  (62722811, 2, [(2,1),(5,1),(43,1),(199,1),(733,1)]),
  (125445461, 3, [(2,2),(5,1),(7,1),(269,1),(3331,1)]),
  (250890751, 6, [(2,1),(3,3),(5,3),(11,1),(31,1),(109,1)]),
  (501781141, 2, [(2,2),(3,2),(5,1),(7,1),(71,2),(79,1)]),
  (1003562281, 26, [(2,3),(3,2),(5,1),(7,1),(71,2),(79,1)]),
  (2007123431, 11, [(2,1),(5,1),(13,2),(41,1),(83,1),(349,1)]),
  (4014246721, 29, [(2,6),(3,1),(5,1),(11,1),(17,1),(59,1),(379,1)]),
  (8028493201, 19, [(2,4),(3,4),(5,2),(7,2),(13,1),(389,1)]),
  (16056986401, 17, [(2,5),(3,4),(5,2),(7,2),(13,1),(389,1)]),
  (32113972421, 2, [(2,2),(5,1),(41,1),(79,1),(103,1),(4813,1)]),
  (64227944051, 2, [(2,1),(5,2),(73,1),(79,1),(353,1),(631,1)]),
  (128455884731, 2, [(2,1),(5,1),(233,1),(269,1),(311,1),(659,1)]),
  (256911769241, 3, [(2,3),(5,1),(7,1),(113,2),(181,1),(397,1)]),
  (513823537481, 6, [(2,3),(5,1),(11,1),(61,1),(131,1),(317,1),(461,1)]),
  (1027647074851, 2, [(2,1),(3,1),(5,2),(11,1),(19,1),(53,1),(673,1),(919,1)]),
  (2055294146471, 11, [(2,1),(5,1),(19,1),(43,1),(293,1),(727,1),(1181,1)]),
  (4110588282901, 6, [(2,2),(3,1),(5,2),(11,1),(409,1),(743,1),(4099,1)]),
  (8221176564371, 6, [(2,1),(5,1),(7,1),(11,2),(41,1),(4801,1),(4931,1)]),
  (16442353127831, 7, [(2,1),(5,1),(7,1),(487,1),(593,1),(631,1),(1289,1)]),
  (32884706241641, 3, [(2,3),(5,1),(11,1),(97,1),(227,1),(1297,1),(2617,1)]),
  (65769412482721, 11, [(2,5),(3,2),(5,1),(47,1),(359,1),(599,1),(4519,1)]),
  (131538824952481, 26, [(2,5),(3,2),(5,1),(11,3),(23,1),(79,1),(107,1),(353,1)]),
  (263077649901371, 2, [(2,1),(5,1),(31,3),(103,1),(1823,1),(4703,1)]),
  (526155299792671, 24, [(2,1),(3,1),(5,1),(17,1),(23,1),(37,1),(47,1),(67,1),(367,1),(1049,1)]),
  (1052310599578001, 3, [(2,4),(5,3),(7,2),(89,1),(367,1),(547,1),(601,1)]),
  (2104621199137801, 23, [(2,3),(3,3),(5,2),(7,1),(31,1),(307,1),(1373,1),(4261,1)]),
  (4209242398241401, 21, [(2,3),(3,2),(5,2),(13,1),(17,1),(113,1),(191,1),(521,1),(941,1)]),
  (8418484796478061, 11, [(2,2),(3,1),(5,1),(149,2),(809,1),(2789,1),(2801,1)]),
  (16836969592909351, 7, [(2,1),(3,3),(5,2),(19,1),(23,1),(73,1),(167,1),(1013,1),(2311,1)]),
  (33673939185808351, 15, [(2,1),(3,2),(5,2),(11,1),(13,1),(23,1),(101,1),(109,1),(461,1),(4483,1)]),
  (67347878371616701, 26, [(2,2),(3,2),(5,2),(11,1),(13,1),(23,1),(101,1),(109,1),(461,1),(4483,1)]),
  (134695756743226841, 6, [(2,3),(5,1),(7,1),(83,1),(443,1),(971,1),(2897,1),(4651,1)]),
  (269391513486056321, 6, [(2,7),(5,1),(37,1),(47,2),(233,1),(4547,1),(4861,1)]),
  (538783026972088291, 3, [(2,1),(3,1),(5,1),(7,2),(197,1),(331,1),(1259,1),(1861,1),(2399,1)]),
  (1077566053944127331, 2, [(2,1),(5,1),(11,1),(83,1),(103,1),(197,1),(811,1),(2609,1),(2749,1)]),
  (2155132107888150631, 6, [(2,1),(3,1),(5,1),(79,1),(103,1),(1321,1),(1373,1),(1663,1),(2927,1)]),
  (4310264215776199231, 11, [(2,1),(3,4),(5,1),(11,1),(17,1),(29,1),(37,1),(113,1),(199,1),(823,1),(1433,1)]),
  (8620528431552000001, 7, [(2,12),(3,1),(5,6),(29,2),(67,1),(463,1),(1721,1)]),
  (17241056863103641501, 2, [(2,2),(3,2),(5,3),(31,1),(59,1),(103,1),(1753,1),(2803,1),(4139,1)]),
  (34482113726206257101, 3, [(2,2),(5,2),(11,1),(19,1),(29,1),(139,1),(233,1),(251,1),(1409,1),(4967,1)])
  ] (by decide +kernel) r hlo hhi

open Real Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)

/-! ### comb: identities -/

lemma sum_mul_log_eq (g : ℕ → ℝ) (z : ℕ) :
    ∑ n ∈ Icc 1 z, g n * log (n : ℝ) =
      ∑ m ∈ Icc 1 z, vonMangoldt m * ∑ d ∈ Icc 1 (z / m), g (m * d) := by
  have h1 : ∑ n ∈ Icc 1 z, g n * log (n : ℝ) =
      ∑ n ∈ Icc 1 z, ∑ m ∈ Icc 1 z, if m ∣ n then g n * vonMangoldt m else 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_Icc.mp hn
    rw [← vonMangoldt_sum, mul_sum, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hn'.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_Icc.mp hm
  have heq : (Icc 1 z).filter (fun n => m ∣ n) = (Icc 1 (z / m)).image (fun d => m * d) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn1, hnz⟩, d, rfl⟩
      refine ⟨d, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp at hn1
        · exact hd
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnz)
    · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
      have hmul : d * m ≤ z := (Nat.le_div_iff_mul_le (by omega)).mp hd2
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), by rw [mul_comm]; exact hmul⟩, d, rfl⟩
  rw [← sum_filter, heq, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    mul_sum]
  refine sum_congr rfl fun d _ => by ring

/-- The number of `d` in `[1, n]` with `d * b = a` modulo `qe`. -/
def cnt (qe a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt qe a b n + if ((n + 1) * b) % qe = a then 1 else 0

lemma cnt_cast (qe a b n : ℕ) :
    (cnt qe a b n : ℝ) = ∑ d ∈ Icc 1 n, if (d * b) % qe = a then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    simp only [cnt, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The sum of `log n` over `n <= z` in the class `a` modulo `qe`. -/
noncomputable def Lsum (qe a z : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 z, if n % qe = a then log (n : ℝ) else 0

lemma Lsum_eq (q qe a k y : ℕ) (hq : qe ∣ q) :
    Lsum qe a (y / k) =
      ∑ m ∈ Icc 1 y, vonMangoldt m * (cnt qe a (m % q) (y / m / k) : ℝ) := by
  have h1 : Lsum qe a (y / k) =
      ∑ n ∈ Icc 1 (y / k), (if n % qe = a then (1 : ℝ) else 0) * log (n : ℝ) := by
    refine sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [h1, sum_mul_log_eq]
  have h2 : ∀ m ∈ Icc 1 (y / k),
      vonMangoldt m * ∑ d ∈ Icc 1 (y / k / m), (if (m * d) % qe = a then (1 : ℝ) else 0) =
      vonMangoldt m * (cnt qe a (m % q) (y / m / k) : ℝ) := by
    intro m _
    have hd : y / k / m = y / m / k := Nat.div_right_comm y k m
    rw [cnt_cast, hd]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    have hmod : (d * (m % q)) % qe = (m * d) % qe := by
      calc (d * (m % q)) % qe = ((m % q) * d) % qe := by rw [mul_comm]
        _ = ((m % q % qe) * (d % qe)) % qe := Nat.mul_mod _ _ _
        _ = ((m % qe) * (d % qe)) % qe := by rw [Nat.mod_mod_of_dvd m hq]
        _ = (m * d) % qe := (Nat.mul_mod _ _ _).symm
    rw [hmod]
  rw [sum_congr rfl h2]
  refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self y k)) ?_
  intro m hm1 hm2
  have hlt : y / k < m := by
    simp only [mem_Icc, not_and_or, not_le] at hm1 hm2
    omega
  have hd : y / m / k = y / k / m := Nat.div_right_comm y m k
  rw [hd, Nat.div_eq_of_lt hlt]
  simp [cnt]

/-- Weight of the class `b` at `t = y / m`, for a table of entries `(qe, a, k, c)`. -/
def WN (tab : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) : ℕ :=
  (tab.map fun e => e.2.2.2 * cnt e.1 e.2.1 b (t / e.2.2.1)).sum

/-- The linear combination of class log-sums that a table stands for. -/
noncomputable def FN (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1)).sum

lemma WN_cons (e : ℕ × ℕ × ℕ × ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (e :: tab) b t = e.2.2.2 * cnt e.1 e.2.1 b (t / e.2.2.1) + WN tab b t := by
  simp [WN]

lemma FN_cons (e : ℕ × ℕ × ℕ × ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) :
    FN (e :: tab) y = (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1) + FN tab y := by
  simp [FN]

lemma FN_eq (q : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (h : ∀ e ∈ tab, e.1 ∣ q) (y : ℕ) :
    FN tab y = ∑ m ∈ Icc 1 y, vonMangoldt m * (WN tab (m % q) (y / m) : ℝ) := by
  induction tab with
  | nil => simp [FN, WN]
  | cons e tab ih =>
    have he : e.1 ∣ q := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [FN_cons, ih', Lsum_eq q e.1 e.2.1 e.2.2.1 y he, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [WN_cons]
    push_cast
    ring

/-! ### comb: tails -/

/-- `Tau t`: the sum of the tail weights `tau` with `j <= t`, for tails `(j, tau)`. -/
def tauG (t : ℕ) (tails : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun e _ ih => bif Nat.ble e.1 t then Nat.add e.2 ih else ih) tails

lemma cond_ble (a b x y : ℕ) : (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, if_pos h]
    rfl
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hf, if_neg h]
    rfl

lemma cond_beq (a b x y : ℕ) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    rfl
  · have hf : Nat.beq a b = false := by
      cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hf, if_neg h]
    rfl

lemma tauG_nil (t : ℕ) : tauG t [] = 0 := rfl

lemma tauG_cons (t : ℕ) (e : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    tauG t (e :: r) = (if e.1 ≤ t then e.2 else 0) + tauG t r := by
  show (bif Nat.ble e.1 t then Nat.add e.2 (tauG t r) else tauG t r) = _
  rw [cond_ble]
  show (if e.1 ≤ t then e.2 + tauG t r else tauG t r) = _
  split_ifs <;> simp

lemma tauG_mono (tails : List (ℕ × ℕ)) {s t : ℕ} (h : s ≤ t) : tauG s tails ≤ tauG t tails := by
  induction tails with
  | nil => exact le_refl _
  | cons e r ih =>
    rw [tauG_cons, tauG_cons]
    split_ifs <;> omega

/-- The tail terms: `sum of tau * psi (y / j)`. -/
noncomputable def PsiT (tails : List (ℕ × ℕ)) (y : ℕ) : ℝ :=
  (tails.map fun e => (e.2 : ℝ) * ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m).sum

lemma PsiT_eq (tails : List (ℕ × ℕ)) (h : ∀ e ∈ tails, 1 ≤ e.1) (y : ℕ) :
    PsiT tails y = ∑ m ∈ Icc 1 y, vonMangoldt m * (tauG (y / m) tails : ℝ) := by
  induction tails with
  | nil => simp [PsiT, tauG_nil]
  | cons e r ih =>
    have he := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hP : PsiT (e :: r) y =
        (e.2 : ℝ) * ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m + PsiT r y := by simp [PsiT]
    have hsum : ∑ m ∈ Icc 1 (y / e.1), vonMangoldt m =
        ∑ m ∈ Icc 1 y, if e.1 ≤ y / m then vonMangoldt m else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have hmul : m * e.1 ≤ y := (Nat.le_div_iff_mul_le (by omega)).mp h2
        refine ⟨⟨h1, ?_⟩, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)⟩
        exact le_trans (Nat.le_mul_of_pos_right m (by omega)) hmul
      · rintro ⟨⟨h1, _⟩, h3⟩
        have hmul : e.1 * m ≤ y := (Nat.le_div_iff_mul_le (by omega)).mp h3
        exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)⟩
    rw [hP, ih', hsum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [tauG_cons]
    push_cast
    split_ifs <;> ring

/-! ### comb: the termwise comparison -/

/-- If `W_p + s_n <= W_n + s_p + Tau` for all `t >= 1` and all classes, then the same holds
after summing against the von Mangoldt function. -/
theorem scheme_le (q : ℕ) (tp tn : List (ℕ × ℕ × ℕ × ℕ)) (tails : List (ℕ × ℕ))
    (sp sn : ℕ → ℕ) (hq : 0 < q) (htp : ∀ e ∈ tp, e.1 ∣ q) (htn : ∀ e ∈ tn, e.1 ∣ q)
    (htl : ∀ e ∈ tails, 1 ≤ e.1)
    (hW : ∀ t, 1 ≤ t → ∀ b, b < q → WN tp b t + sn b ≤ WN tn b t + sp b + tauG t tails)
    (y : ℕ) :
    FN tp y + ∑ m ∈ Icc 1 y, vonMangoldt m * (sn (m % q) : ℝ) ≤
      FN tn y + ∑ m ∈ Icc 1 y, vonMangoldt m * (sp (m % q) : ℝ) + PsiT tails y := by
  rw [FN_eq q tp htp, FN_eq q tn htn, PsiT_eq tails htl, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := mem_Icc.mp hm
  have h := hW (y / m) (Nat.div_pos hm'.2 hm'.1) (m % q) (Nat.mod_lt m hq)
  have hc : ((WN tp (m % q) (y / m) + sn (m % q) : ℕ) : ℝ) ≤
      ((WN tn (m % q) (y / m) + sp (m % q) + tauG (y / m) tails : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  have hL := vonMangoldt_nonneg (n := m)
  have := mul_le_mul_of_nonneg_left hc hL
  linarith

/-! ### comb: the kernel check over one period -/

/-- Entries of one group that fire at `d = t / k`: sum of `c` with `d * b = a` modulo `qe`. -/
def incE (b d : ℕ) (es : List (ℕ × ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun e _ ih =>
    bif Nat.beq (Nat.mod (Nat.mul d b) e.1) e.2.1 then Nat.add e.2.2 ih else ih) es

/-- Increment of the weight from `t - 1` to `t`, for a table grouped by `k`. -/
def incG (b t : ℕ) (g : List (ℕ × List (ℕ × ℕ × ℕ))) : ℕ :=
  List.rec 0 (fun x _ ih =>
    bif Nat.beq (Nat.mod t x.1) 0 then Nat.add (incE b (Nat.div t x.1) x.2) ih else ih) g

/-- The entries `(qe, a, k, c)` of a table grouped by `k`. -/
def flat (g : List (ℕ × List (ℕ × ℕ × ℕ))) : List (ℕ × ℕ × ℕ × ℕ) :=
  g.flatMap fun x => x.2.map fun e => (e.1, e.2.1, x.1, e.2.2)

lemma incE_nil (b d : ℕ) : incE b d [] = 0 := rfl

lemma incE_cons (b d : ℕ) (e : ℕ × ℕ × ℕ) (r : List (ℕ × ℕ × ℕ)) :
    incE b d (e :: r) = (if (d * b) % e.1 = e.2.1 then e.2.2 else 0) + incE b d r := by
  show (bif Nat.beq (Nat.mod (Nat.mul d b) e.1) e.2.1 then Nat.add e.2.2 (incE b d r)
    else incE b d r) = _
  rw [cond_beq]
  show (if (d * b) % e.1 = e.2.1 then e.2.2 + incE b d r else incE b d r) = _
  split_ifs <;> simp

lemma incG_nil (b t : ℕ) : incG b t [] = 0 := rfl

lemma incG_cons (b t : ℕ) (x : ℕ × List (ℕ × ℕ × ℕ)) (r : List (ℕ × List (ℕ × ℕ × ℕ))) :
    incG b t (x :: r) = (if t % x.1 = 0 then incE b (t / x.1) x.2 else 0) + incG b t r := by
  show (bif Nat.beq (Nat.mod t x.1) 0 then Nat.add (incE b (Nat.div t x.1) x.2) (incG b t r)
    else incG b t r) = _
  rw [cond_beq]
  show (if t % x.1 = 0 then incE b (t / x.1) x.2 + incG b t r else incG b t r) = _
  split_ifs <;> simp

lemma cnt_succ_div (qe a b k t : ℕ) :
    cnt qe a b ((t + 1) / k) = cnt qe a b (t / k) +
      if (t + 1) % k = 0 ∧ ((t + 1) / k * b) % qe = a then 1 else 0 := by
  by_cases hd : k ∣ t + 1
  · have h0 : (t + 1) % k = 0 := Nat.mod_eq_zero_of_dvd hd
    have h1 : (t + 1) / k = t / k + 1 := by rw [Nat.succ_div, if_pos hd]
    rw [h1]
    simp only [h0, true_and, cnt]
  · have h0 : (t + 1) % k ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have h1 : (t + 1) / k = t / k := by rw [Nat.succ_div, if_neg hd, add_zero]
    rw [h1]
    simp only [h0, false_and, if_false, add_zero]

lemma WN_nil (b t : ℕ) : WN [] b t = 0 := rfl

lemma WN_append (l1 l2 : List (ℕ × ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (l1 ++ l2) b t = WN l1 b t + WN l2 b t := by
  simp [WN]

lemma WN_zero (tab : List (ℕ × ℕ × ℕ × ℕ)) (b : ℕ) : WN tab b 0 = 0 := by
  induction tab with
  | nil => rfl
  | cons e tab ih => rw [WN_cons, ih]; simp [cnt]

lemma WN_group_succ (k : ℕ) (es : List (ℕ × ℕ × ℕ)) (b t : ℕ) :
    WN (es.map fun e => (e.1, e.2.1, k, e.2.2)) b (t + 1) =
      WN (es.map fun e => (e.1, e.2.1, k, e.2.2)) b t +
        (if (t + 1) % k = 0 then incE b ((t + 1) / k) es else 0) := by
  induction es with
  | nil => simp [WN_nil, incE_nil]
  | cons e r ih =>
    rw [List.map_cons, WN_cons, WN_cons, ih, incE_cons]
    simp only
    rw [cnt_succ_div]
    by_cases h0 : (t + 1) % k = 0
    · simp only [h0, true_and, if_true]
      split_ifs <;> ring
    · simp only [h0, false_and, if_false]
      ring

lemma WN_flat_succ (g : List (ℕ × List (ℕ × ℕ × ℕ))) (b t : ℕ) :
    WN (flat g) b (t + 1) = WN (flat g) b t + incG b (t + 1) g := by
  induction g with
  | nil => simp [flat, WN_nil, incG_nil]
  | cons x r ih =>
    have hf : flat (x :: r) = (x.2.map fun e => (e.1, e.2.1, x.1, e.2.2)) ++ flat r := by
      simp [flat]
    rw [hf, WN_append, WN_append, WN_group_succ, ih, incG_cons]
    ring

/-- Forces `x` to a numeral before `f` uses it (the kernel is call by name). -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

lemma force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- Checks `W_p (t + i) + sn <= W_n (t + i) + sp + Tau (t + i)` for `i = 1, ..., n`, and
`W_p <= W_n` at the end, with running weights `wp`, `wn` at `t`. -/
def loop (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ)) (b n : ℕ) :
    ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ wp wn => Nat.ble wp wn)
    (fun _ ih t wp wn =>
      force (Nat.succ t) fun t' =>
      force (Nat.add wp (incG b t' tp)) fun wp' =>
      force (Nat.add wn (incG b t' tn)) fun wn' =>
        Nat.ble (Nat.add wp' sn) (Nat.add (Nat.add wn' sp) (tauG t' tails)) && ih t' wp' wn') n

lemma loop_succ (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ))
    (b n t wp wn : ℕ) :
    loop tp tn sp sn tails b (n + 1) t wp wn =
      (Nat.ble (wp + incG b (t + 1) tp + sn) (wn + incG b (t + 1) tn + sp + tauG (t + 1) tails) &&
        loop tp tn sp sn tails b n (t + 1) (wp + incG b (t + 1) tp) (wn + incG b (t + 1) tn)) := by
  show force (Nat.succ t) (fun t' =>
      force (Nat.add wp (incG b t' tp)) fun wp' =>
      force (Nat.add wn (incG b t' tn)) fun wn' =>
        Nat.ble (Nat.add wp' sn) (Nat.add (Nat.add wn' sp) (tauG t' tails)) &&
          loop tp tn sp sn tails b n t' wp' wn') = _
  simp only [force_eq]
  rfl

lemma loop_sound (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (sp sn : ℕ) (tails : List (ℕ × ℕ))
    (b : ℕ) : ∀ n t,
    loop tp tn sp sn tails b n t (WN (flat tp) b t) (WN (flat tn) b t) = true →
    (∀ i, 1 ≤ i → i ≤ n →
      WN (flat tp) b (t + i) + sn ≤ WN (flat tn) b (t + i) + sp + tauG (t + i) tails) ∧
      WN (flat tp) b (t + n) ≤ WN (flat tn) b (t + n) := by
  intro n
  induction n with
  | zero =>
    intro t h
    exact ⟨fun i h1 h2 => by omega, Nat.le_of_ble_eq_true h⟩
  | succ n ih =>
    intro t h
    rw [loop_succ, Bool.and_eq_true, ← WN_flat_succ, ← WN_flat_succ] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    obtain ⟨ih1, ih2⟩ := ih (t + 1) h2
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · exact h1'
      · have := ih1 (i - 1) (by omega) (by omega)
        rwa [show t + 1 + (i - 1) = t + i by omega] at this
    · rwa [show t + 1 + n = t + (n + 1) by omega] at ih2

/-! ### comb: periodicity -/

lemma cnt_add_period (qe a b n : ℕ) : cnt qe a b (n + qe) = cnt qe a b n + cnt qe a b qe := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have h : n + 1 + qe = (n + qe) + 1 := by omega
    have hm : ((n + qe + 1) * b) % qe = ((n + 1) * b) % qe := by
      have : (n + qe + 1) * b = (n + 1) * b + qe * b := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [h]
    simp only [cnt]
    rw [ih, hm]
    ring

lemma cnt_add_of_dvd (qe a b : ℕ) {m : ℕ} (h : qe ∣ m) (n : ℕ) :
    cnt qe a b (n + m) = cnt qe a b n + cnt qe a b m := by
  obtain ⟨j, rfl⟩ := h
  induction j generalizing n with
  | zero => simp [cnt]
  | succ j ih =>
    have h1 : cnt qe a b (n + qe * (j + 1)) = cnt qe a b (n + qe * j) + cnt qe a b qe := by
      rw [show n + qe * (j + 1) = (n + qe * j) + qe by ring, cnt_add_period]
    have h2 : cnt qe a b (qe * (j + 1)) = cnt qe a b (qe * j) + cnt qe a b qe := by
      rw [Nat.mul_succ, cnt_add_period]
    rw [h1, h2, ih n]
    ring

lemma WN_add_period (tab : List (ℕ × ℕ × ℕ × ℕ)) (P : ℕ)
    (h : ∀ e ∈ tab, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1) (b t : ℕ) :
    WN tab b (t + P) = WN tab b t + WN tab b P := by
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨hk, hq⟩ := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [WN_cons, WN_cons, WN_cons, ih', Nat.add_div_of_dvd_left hk,
      cnt_add_of_dvd e.1 e.2.1 b hq]
    ring

/-- The check over one period gives the scheme condition for all `t >= 1`. -/
theorem scheme_cond (q P : ℕ) (tp tn : List (ℕ × List (ℕ × ℕ × ℕ))) (tails : List (ℕ × ℕ))
    (sp sn : ℕ → ℕ) (hP : 0 < P)
    (hp : ∀ e ∈ flat tp, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1)
    (hn : ∀ e ∈ flat tn, e.2.2.1 ∣ P ∧ e.1 ∣ P / e.2.2.1)
    (hchk : ∀ b, b < q → loop tp tn (sp b) (sn b) tails b P 0 0 0 = true) :
    ∀ t, 1 ≤ t → ∀ b, b < q →
      WN (flat tp) b t + sn b ≤ WN (flat tn) b t + sp b + tauG t tails := by
  intro t ht b hb
  obtain ⟨h1, h2⟩ := loop_sound tp tn (sp b) (sn b) tails b P 0
    (by rw [WN_zero, WN_zero]; exact hchk b hb)
  simp only [zero_add] at h1 h2
  revert ht
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases hle : t ≤ P
    · exact h1 t ht hle
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + P := ⟨t - P, by omega⟩
      have := ih s (by omega) (by omega)
      rw [WN_add_period _ P hp, WN_add_period _ P hn]
      have hm := tauG_mono tails (show s ≤ s + P by omega)
      omega

/-! ### num: class log-sums -/

lemma f_step (x d : ℝ) (hx : 0 < x) (hd : 0 ≤ d) :
    d * log x ≤ ((x + d) * log (x + d) - (x + d)) - (x * log x - x) ∧
    ((x + d) * log (x + d) - (x + d)) - (x * log x - x) ≤ d * log (x + d) := by
  have hxd : 0 < x + d := by linarith
  have h1 : log ((x + d) / x) ≤ (x + d) / x - 1 := log_le_sub_one_of_pos (div_pos hxd hx)
  have h2 : log (x / (x + d)) ≤ x / (x + d) - 1 := log_le_sub_one_of_pos (div_pos hx hxd)
  rw [log_div hxd.ne' hx.ne'] at h1
  rw [log_div hx.ne' hxd.ne'] at h2
  have h1' : x * (log (x + d) - log x) ≤ d := by
    have := mul_le_mul_of_nonneg_left h1 hx.le
    have e : x * ((x + d) / x - 1) = d := by field_simp; ring
    linarith
  have h2' : d ≤ (x + d) * (log (x + d) - log x) := by
    have := mul_le_mul_of_nonneg_left h2 hxd.le
    have e : (x + d) * (x / (x + d) - 1) = -d := by field_simp; ring
    linarith
  constructor <;> linarith

lemma prog_bounds (q a : ℕ) (ha : 1 ≤ a) (J : ℕ) :
    (((a + q * J : ℕ) : ℝ) * log ((a + q * J : ℕ) : ℝ) - ((a + q * J : ℕ) : ℝ)) -
        ((a : ℝ) * log a - a) - q * log ((a + q * J : ℕ) : ℝ) ≤
      q * ∑ j ∈ range J, log ((a + q * j : ℕ) : ℝ) ∧
    (q : ℝ) * ∑ j ∈ range J, log ((a + q * j : ℕ) : ℝ) ≤
      (((a + q * J : ℕ) : ℝ) * log ((a + q * J : ℕ) : ℝ) - ((a + q * J : ℕ) : ℝ)) -
        ((a : ℝ) * log a - a) := by
  induction J with
  | zero =>
    simp only [Nat.add_zero, range_zero, sum_empty, mul_zero]
    have : 0 ≤ (q : ℝ) * log (a : ℝ) :=
      mul_nonneg (Nat.cast_nonneg q) (log_nonneg (by exact_mod_cast ha))
    constructor <;> linarith
  | succ J ih =>
    have hx : (0 : ℝ) < ((a + q * J : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le ha (Nat.le_add_right a (q * J))
    have hs := f_step ((a + q * J : ℕ) : ℝ) q hx (Nat.cast_nonneg q)
    have hcast : ((a + q * (J + 1) : ℕ) : ℝ) = ((a + q * J : ℕ) : ℝ) + q := by
      push_cast; ring
    rw [sum_range_succ, hcast, mul_add]
    constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

lemma Lsum_eq_prog (q a : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) (z : ℕ) :
    Lsum q (a % q) z = ∑ j ∈ range ((z + q - a) / q), log ((a + q * j : ℕ) : ℝ) := by
  induction z with
  | zero =>
    have : (0 + q - a) / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    simp [Lsum]
  | succ z ih =>
    have hL : Lsum q (a % q) (z + 1) =
        Lsum q (a % q) z + if (z + 1) % q = a % q then log ((z + 1 : ℕ) : ℝ) else 0 := by
      unfold Lsum
      rw [sum_Icc_succ_top (by omega)]
    have hdiv : z + 1 + q - a = (z + q - a) + 1 := by omega
    rw [hL, ih, hdiv, Nat.succ_div]
    by_cases hd : q ∣ z + q - a + 1
    · have hJ : q * ((z + q - a) / q) + q = z + q - a + 1 := by
        have h1 : (z + q - a + 1) / q = (z + q - a) / q + 1 := by rw [Nat.succ_div, if_pos hd]
        have h2 := Nat.mul_div_cancel' hd
        rw [h1, Nat.mul_succ] at h2
        exact h2
      have hval : a + q * ((z + q - a) / q) = z + 1 := by omega
      have hmod : (z + 1) % q = a % q := by
        rw [← hval, Nat.add_mul_mod_self_left]
      rw [if_pos hd, if_pos hmod, sum_range_succ, hval]
    · have hmod : ¬ (z + 1) % q = a % q := by
        intro heq
        apply hd
        have hme : a ≡ z + 1 + q [MOD q] := by
          show a % q = (z + 1 + q) % q
          rw [Nat.add_mod_right, heq]
        have := (Nat.modEq_iff_dvd' (by omega : a ≤ z + 1 + q)).mp hme
        rwa [show z + 1 + q - a = z + q - a + 1 by omega] at this
      rw [if_neg hd, if_neg hmod, add_zero, add_zero]

lemma Lsum_bounds (q r z : ℕ) (hq : 1 ≤ q) (hr : r < q) (hz : 1 ≤ z) :
    (z : ℝ) * log z - z - q * log ((z : ℝ) + q) - q * log q ≤ q * Lsum q r z ∧
    (q : ℝ) * Lsum q r z ≤ (z : ℝ) * log z - z + q * log ((z : ℝ) + q) + q := by
  obtain ⟨a, ha1, haq, har⟩ : ∃ a, 1 ≤ a ∧ a ≤ q ∧ a % q = r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact ⟨q, hq, le_refl _, Nat.mod_self q⟩
    · exact ⟨r, hpos, hr.le, Nat.mod_eq_of_lt hr⟩
  rw [← har, Lsum_eq_prog q a ha1 haq z]
  have hX1 : a + q * ((z + q - a) / q) ≤ z + q := by
    have := Nat.mul_div_le (z + q - a) q
    omega
  have hX2 : z < a + q * ((z + q - a) / q) := by
    have := Nat.lt_mul_div_succ (z + q - a) (by omega : 0 < q)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨hlo, hhi⟩ := prog_bounds q a ha1 ((z + q - a) / q)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((a + q * ((z + q - a) / q) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hX] at hlo hhi
  have hXz : (z : ℝ) < X := by rw [hX]; exact_mod_cast hX2
  have hXq : X ≤ (z : ℝ) + q := by rw [hX]; exact_mod_cast hX1
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have har1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq
  have s1 := f_step (z : ℝ) (X - z) (by linarith) (by linarith)
  have s2 := f_step X ((z : ℝ) + q - X) (by linarith) (by linarith)
  have s3 := f_step (z : ℝ) q (by linarith) (by linarith)
  have e1 : (z : ℝ) + (X - z) = X := by ring
  have e2 : X + ((z : ℝ) + q - X) = z + q := by ring
  rw [e1] at s1
  rw [e2] at s2
  have hlogz : 0 ≤ log (z : ℝ) := log_nonneg hzr
  have hlogX : 0 ≤ log X := log_nonneg (by linarith)
  have hlogXle : log X ≤ log ((z : ℝ) + q) := log_le_log (by linarith) hXq
  have hloga : 0 ≤ log (a : ℝ) := log_nonneg har1
  have hlogaq : log (a : ℝ) ≤ log q := log_le_log (by linarith) haq'
  constructor
  · have t1 : 0 ≤ (X - z) * log (z : ℝ) := mul_nonneg (by linarith) hlogz
    have t2 : (a : ℝ) * log a ≤ q * log q := mul_le_mul haq' hlogaq hloga (by linarith)
    have t3 : (q : ℝ) * log X ≤ q * log ((z : ℝ) + q) :=
      mul_le_mul_of_nonneg_left hlogXle (by linarith)
    linarith [s1.1]
  · have t1 : 0 ≤ ((z : ℝ) + q - X) * log X := mul_nonneg (by linarith) hlogX
    have t2 : 0 ≤ (a : ℝ) * log a := mul_nonneg (by linarith) hloga
    linarith [s2.1, s3.2]

/-- The error allowed per unit of coefficient in `FN_bounds`. -/
noncomputable def Err (q y : ℕ) : ℝ := 2 * log ((y : ℝ) + q) + log q + 1

lemma Lsum_entry (q qe r k y : ℕ) (hqe : 1 ≤ qe) (hqq : qe ≤ q) (hr : r < qe) (hk : 1 ≤ k)
    (hky : k ≤ y) :
    |Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) + (y : ℝ) * (log k / (qe * k))| ≤
      Err q y := by
  have hz : 1 ≤ y / k := Nat.div_pos hky hk
  obtain ⟨hlo, hhi⟩ := Lsum_bounds qe r (y / k) hqe hr hz
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = ((y / k : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hzdef] at hlo hhi
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hyr : (k : ℝ) ≤ y := by exact_mod_cast hky
  have hqer : (1 : ℝ) ≤ qe := by exact_mod_cast hqe
  have hqqr : (qe : ℝ) ≤ q := by exact_mod_cast hqq
  have hz1 : (1 : ℝ) ≤ z := by rw [hzdef]; exact_mod_cast hz
  have hzu : z ≤ (y : ℝ) / k := by rw [hzdef]; exact Nat.cast_div_le
  have huz : (y : ℝ) / k < z + 1 := by
    have h := Nat.lt_mul_div_succ y (by omega : 0 < k)
    have h' : (y : ℝ) < k * (z + 1) := by rw [hzdef]; exact_mod_cast h
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hu1 : (1 : ℝ) ≤ (y : ℝ) / k := by linarith
  have huy : (y : ℝ) / k ≤ y := div_le_self (by linarith) hkr
  have s := f_step z ((y : ℝ) / k - z) (by linarith) (by linarith)
  have e : z + ((y : ℝ) / k - z) = (y : ℝ) / k := by ring
  rw [e] at s
  have hlogu : log ((y : ℝ) / k) = log y - log k := log_div (by linarith) (by linarith)
  have hlogz : 0 ≤ log z := log_nonneg hz1
  have hlogu0 : 0 ≤ log ((y : ℝ) / k) := log_nonneg hu1
  have hlogk : 0 ≤ log (k : ℝ) := log_nonneg hkr
  have hlogyq : 0 ≤ log ((y : ℝ) + q) := log_nonneg (by linarith)
  have hlog1 : log ((y : ℝ) / k) ≤ log ((y : ℝ) + q) := log_le_log (by linarith) (by linarith)
  have hlog2 : log (z + qe) ≤ log ((y : ℝ) + q) := log_le_log (by linarith) (by linarith)
  have hlog3 : log (qe : ℝ) ≤ log q := log_le_log (by linarith) hqqr
  have hlogqe : 0 ≤ log (qe : ℝ) := log_nonneg hqer
  have t1 : 0 ≤ ((y : ℝ) / k - z) * log z := mul_nonneg (by linarith) hlogz
  have t2 : ((y : ℝ) / k - z) * log ((y : ℝ) / k) ≤ log ((y : ℝ) / k) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (y : ℝ) / k - z ≤ 1) hlogu0
    linarith
  have hmain : (qe : ℝ) * (((y : ℝ) * log y - y) / (qe * k) - (y : ℝ) * (log k / (qe * k))) =
      (y : ℝ) / k * log ((y : ℝ) / k) - (y : ℝ) / k := by
    rw [hlogu]
    field_simp
    ring
  have hqpos : (0 : ℝ) < qe := by linarith
  have t3 : (qe : ℝ) * log (z + qe) ≤ qe * log ((y : ℝ) + q) :=
    mul_le_mul_of_nonneg_left hlog2 hqpos.le
  have t4 : (qe : ℝ) * log qe ≤ qe * log q := mul_le_mul_of_nonneg_left hlog3 hqpos.le
  have t5 : log ((y : ℝ) / k) ≤ qe * log ((y : ℝ) + q) := by
    have := mul_le_mul_of_nonneg_right hqer hlogyq
    linarith
  have hErr : Err q y = 2 * log ((y : ℝ) + q) + log q + 1 := rfl
  have hlogq0 : 0 ≤ log (q : ℝ) := le_trans hlogqe hlog3
  rw [abs_le, hErr]
  constructor
  · refine le_of_mul_le_mul_left ?_ hqpos
    have : (qe : ℝ) * (Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) +
        (y : ℝ) * (log k / (qe * k))) =
        qe * Lsum qe r (y / k) - qe * (((y : ℝ) * log y - y) / (qe * k) -
          (y : ℝ) * (log k / (qe * k))) := by ring
    rw [this, hmain]
    nlinarith [s.2]
  · refine le_of_mul_le_mul_left ?_ hqpos
    have : (qe : ℝ) * (Lsum qe r (y / k) - ((y : ℝ) * log y - y) / (qe * k) +
        (y : ℝ) * (log k / (qe * k))) =
        qe * Lsum qe r (y / k) - qe * (((y : ℝ) * log y - y) / (qe * k) -
          (y : ℝ) * (log k / (qe * k))) := by ring
    rw [this, hmain]
    nlinarith [s.1]

/-- Coefficient of `y log y - y` in the main term of a table. -/
noncomputable def M1 (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) / (e.1 * e.2.2.1)).sum

/-- Minus the coefficient of `y` in the main term of a table. -/
noncomputable def M2 (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℝ :=
  (tab.map fun e => (e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1))).sum

/-- Sum of the coefficients of a table. -/
def CS (tab : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (tab.map fun e => e.2.2.2).sum

lemma FN_bounds (q K : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ) (hK : K ≤ y)
    (h : ∀ e ∈ tab, 1 ≤ e.1 ∧ e.1 ≤ q ∧ e.2.1 < e.1 ∧ 1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ K) :
    |FN tab y - (M1 tab * ((y : ℝ) * log y - y) - M2 tab * y)| ≤ CS tab * Err q y := by
  induction tab with
  | nil => simp [FN, M1, M2, CS]
  | cons e tab ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h e (List.mem_cons_self ..)
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have hE := Lsum_entry q e.1 e.2.1 e.2.2.1 y h1 h2 h3 h4 (le_trans h5 hK)
    have hM1 : M1 (e :: tab) = (e.2.2.2 : ℝ) / (e.1 * e.2.2.1) + M1 tab := by simp [M1]
    have hM2 : M2 (e :: tab) = (e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)) + M2 tab := by
      simp [M2]
    have hC : ((CS (e :: tab) : ℕ) : ℝ) = (e.2.2.2 : ℝ) + CS tab := by simp [CS]
    rw [FN_cons, hM1, hM2, hC]
    have hc : (0 : ℝ) ≤ e.2.2.2 := Nat.cast_nonneg _
    have key : |(e.2.2.2 : ℝ) * (Lsum e.1 e.2.1 (y / e.2.2.1) -
        ((y : ℝ) * log y - y) / (e.1 * e.2.2.1) +
        (y : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)))| ≤ e.2.2.2 * Err q y := by
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hE hc
    have hsplit : (e.2.2.2 : ℝ) * Lsum e.1 e.2.1 (y / e.2.2.1) + FN tab y -
        (((e.2.2.2 : ℝ) / (e.1 * e.2.2.1) + M1 tab) * ((y : ℝ) * log y - y) -
          ((e.2.2.2 : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1)) + M2 tab) * y) =
        (e.2.2.2 : ℝ) * (Lsum e.1 e.2.1 (y / e.2.2.1) -
          ((y : ℝ) * log y - y) / (e.1 * e.2.2.1) +
          (y : ℝ) * (log e.2.2.1 / (e.1 * e.2.2.1))) +
        (FN tab y - (M1 tab * ((y : ℝ) * log y - y) - M2 tab * y)) := by ring
    rw [hsplit]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ e.2.2.2 * Err q y + CS tab * Err q y := add_le_add key ih'
      _ = _ := by ring

/-! ### The class 1 modulo 10: two integer schemes with period 300 -/

/-- Indicator of the class 1. -/
def ind1 (b : ℕ) : ℕ := bif Nat.beq b 1 then 1 else 0

lemma ind1_eq (b : ℕ) : ind1 b = if b = 1 then 1 else 0 := cond_beq b 1 1 0

/-- Lower scheme, positive part. -/
def loP : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1,[(10,1,1)]),(2,[(10,0,1),(10,5,1)]),(3,[(10,0,1)]),(5,[(10,4,1),(10,6,1)]),
   (10,[(10,6,1),(10,9,1)]),(15,[(10,0,2)]),(30,[(10,0,2)])]

/-- Lower scheme, negative part. -/
def loN : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1,[(10,0,1)]),(3,[(10,7,1)]),(5,[(10,5,1)]),(6,[(10,3,1)]),(10,[(1,0,1),(10,7,1)]),
   (15,[(10,3,1),(10,5,1),(10,9,1)]),(30,[(10,3,1),(10,4,1),(10,5,2)])]

/-- Upper scheme, positive part. -/
def upP : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(2,[(10,3,1),(10,8,1)]),(3,[(10,7,1)]),(5,[(10,0,1)]),(6,[(10,2,1),(10,6,1)]),
   (30,[(10,0,2),(1,0,1),(10,4,1),(10,6,1)])]

/-- Upper scheme, negative part. -/
def upN : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1,[(10,1,1),(10,6,1)]),(3,[(10,0,1)])]

lemma flat_loP : flat loP = [(10,1,1,1),(10,0,2,1),(10,5,2,1),(10,0,3,1),(10,4,5,1),
    (10,6,5,1),(10,6,10,1),(10,9,10,1),(10,0,15,2),(10,0,30,2)] := rfl

lemma flat_loN : flat loN = [(10,0,1,1),(10,7,3,1),(10,5,5,1),(10,3,6,1),(1,0,10,1),
    (10,7,10,1),(10,3,15,1),(10,5,15,1),(10,9,15,1),(10,3,30,1),(10,4,30,1),(10,5,30,2)] := rfl

lemma flat_upP : flat upP = [(10,3,2,1),(10,8,2,1),(10,7,3,1),(10,0,5,1),(10,2,6,1),
    (10,6,6,1),(10,0,30,2),(1,0,30,1),(10,4,30,1),(10,6,30,1)] := rfl

lemma flat_upN : flat upN = [(10,1,1,1),(10,6,1,1),(10,0,3,1)] := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lo_chk :
    (List.range 10).all (fun b => loop loP loN (ind1 b) 0 [] b 300 0 0 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem up_chk :
    (List.range 10).all (fun b => loop upP upN 0 (ind1 b) [(300,1)] b 300 0 0 0) = true := by
  decide +kernel

/-- The von Mangoldt sum over the class 1 modulo 10. -/
noncomputable def psi1 (y : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 y, vonMangoldt m * (ind1 (m % 10) : ℝ)

theorem lower_bound (y : ℕ) (hy : 30 ≤ y) :
    (M2 (flat loN) - M2 (flat loP)) * y - 25 * Err 10 y ≤ psi1 y := by
  have hW := scheme_cond 10 300 loP loN [] ind1 (fun _ => 0) (by norm_num)
    (by rw [flat_loP]; decide) (by rw [flat_loN]; decide)
    (fun b hb => List.all_eq_true.mp lo_chk b (List.mem_range.mpr hb))
  have hS := scheme_le 10 (flat loP) (flat loN) [] ind1 (fun _ => 0) (by norm_num)
    (by rw [flat_loP]; decide) (by rw [flat_loN]; decide) (by simp) hW y
  have hBp := FN_bounds 10 30 (flat loP) y hy (by rw [flat_loP]; decide)
  have hBn := FN_bounds 10 30 (flat loN) y hy (by rw [flat_loN]; decide)
  have hM1 : M1 (flat loP) = M1 (flat loN) := by
    rw [flat_loP, flat_loN]
    norm_num [M1]
  have hCp : CS (flat loP) = 12 := by rw [flat_loP]; rfl
  have hCn : CS (flat loN) = 13 := by rw [flat_loN]; rfl
  have hPsiT : PsiT [] y = 0 := by simp [PsiT]
  simp only [Nat.cast_zero, mul_zero, sum_const_zero, add_zero, hPsiT] at hS
  rw [abs_le, hCp] at hBp
  rw [abs_le, hCn] at hBn
  rw [hM1] at hBp
  unfold psi1
  push_cast at hBp hBn
  linarith [hBp.1, hBn.2]

lemma sum_Icc_eq_psi (n : ℕ) : ∑ m ∈ Icc 1 n, vonMangoldt m = Chebyshev.psi (n : ℝ) := by
  have h : Ioc 0 n = Icc 1 n := by
    ext m
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, h]

theorem upper_bound (y : ℕ) (hy : 30 ≤ y) :
    psi1 y ≤ (M2 (flat upP) - M2 (flat upN)) * y + 14 * Err 10 y +
      (log 4 + 4) * ((y : ℝ) / 300) := by
  have hW := scheme_cond 10 300 upP upN [(300,1)] (fun _ => 0) ind1 (by norm_num)
    (by rw [flat_upP]; decide) (by rw [flat_upN]; decide)
    (fun b hb => List.all_eq_true.mp up_chk b (List.mem_range.mpr hb))
  have hS := scheme_le 10 (flat upP) (flat upN) [(300,1)] (fun _ => 0) ind1 (by norm_num)
    (by rw [flat_upP]; decide) (by rw [flat_upN]; decide) (by simp) hW y
  have hBp := FN_bounds 10 30 (flat upP) y hy (by rw [flat_upP]; decide)
  have hBn := FN_bounds 10 30 (flat upN) y hy (by rw [flat_upN]; decide)
  have hM1 : M1 (flat upP) = M1 (flat upN) := by
    rw [flat_upP, flat_upN]
    norm_num [M1]
  have hCp : CS (flat upP) = 11 := by rw [flat_upP]; rfl
  have hCn : CS (flat upN) = 3 := by rw [flat_upN]; rfl
  have hPsiT : PsiT [(300,1)] y ≤ (log 4 + 4) * ((y : ℝ) / 300) := by
    have h1 : PsiT [(300,1)] y = Chebyshev.psi ((y / 300 : ℕ) : ℝ) := by
      rw [← sum_Icc_eq_psi]
      simp [PsiT]
    have h2 := Chebyshev.psi_le_const_mul_self
      (x := ((y / 300 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have h3 : ((y / 300 : ℕ) : ℝ) ≤ (y : ℝ) / 300 := Nat.cast_div_le
    have h4 : (0 : ℝ) ≤ log 4 + 4 := by
      have : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [h1]
    linarith
  simp only [Nat.cast_zero, mul_zero, sum_const_zero, add_zero] at hS
  rw [abs_le, hCp] at hBp
  rw [abs_le, hCn] at hBn
  rw [hM1] at hBp
  unfold psi1
  push_cast at hBp hBn
  linarith [hBp.2, hBn.1]

/-! ### Numbers -/

lemma log_three_gt : 84 / 53 * log (2 : ℝ) < log 3 := by
  have h : (2 : ℝ) ^ 84 < 3 ^ 53 := by norm_num
  have h' := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h'
  push_cast at h'
  linarith

lemma log_three_lt : log (3 : ℝ) < 65 / 41 * log 2 := by
  have h : (3 : ℝ) ^ 41 < 2 ^ 65 := by norm_num
  have h' := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h'
  push_cast at h'
  linarith

lemma log_five_gt : 65 / 28 * log (2 : ℝ) < log 5 := by
  have h : (2 : ℝ) ^ 65 < 5 ^ 28 := by norm_num
  have h' := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h'
  push_cast at h'
  linarith

lemma log_five_lt : log (5 : ℝ) < 72 / 31 * log 2 := by
  have h : (5 : ℝ) ^ 31 < 2 ^ 72 := by norm_num
  have h' := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h'
  push_cast at h'
  linarith

lemma log_products :
    log (6 : ℝ) = log 2 + log 3 ∧ log (10 : ℝ) = log 2 + log 5 ∧
    log (15 : ℝ) = log 3 + log 5 ∧ log (30 : ℝ) = log 2 + log 3 + log 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]; norm_num

/-- The lower scheme gives the constant 0.1763. -/
lemma lo_const : (0.17628 : ℝ) ≤ M2 (flat loN) - M2 (flat loP) := by
  obtain ⟨h6, h10, h15, h30⟩ := log_products
  have h2 := Real.log_two_gt_d9
  have h3 := log_three_gt
  have h5 := log_five_gt
  have hP : M2 (flat loP) = 19 / 150 * log 2 + 4 / 75 * log 3 + 2 / 25 * log 5 := by
    rw [flat_loP]
    norm_num [M2]
    linarith
  have hN : M2 (flat loN) = 7 / 50 * log 2 + 1 / 12 * log 3 + 49 / 300 * log 5 := by
    rw [flat_loN]
    norm_num [M2]
    linarith
  rw [hP, hN]
  linarith

/-- The upper scheme gives the constant 0.3200 (before the tail term). -/
lemma up_const : M2 (flat upP) - M2 (flat upN) ≤ (0.32001 : ℝ) := by
  obtain ⟨h6, h10, h15, h30⟩ := log_products
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h3 := log_three_lt
  have h5 := log_five_lt
  have hP : M2 (flat upP) = 9 / 50 * log 2 + 17 / 150 * log 3 + 1 / 15 * log 5 := by
    rw [flat_upP]
    norm_num [M2]
    linarith
  have hN : M2 (flat upN) = 1 / 30 * log 3 := by
    rw [flat_upN]
    norm_num [M2]
    ring
  rw [hP, hN]
  linarith

lemma Err_le (y : ℕ) (x : ℝ) (hy : (y : ℝ) + 10 ≤ 2 * x) (hx : 10 ≤ x) :
    Err 10 y ≤ 3 * log x + 3 := by
  have h1 : log ((y : ℝ) + 10) ≤ log (2 * x) :=
    log_le_log (by positivity) hy
  rw [log_mul (by norm_num) (by linarith)] at h1
  have h2 : log (10 : ℝ) ≤ log x := log_le_log (by norm_num) hx
  have h3 := Real.log_two_lt_d9
  have hE : Err 10 y = 2 * log ((y : ℝ) + 10) + log 10 + 1 := by
    unfold Err
    push_cast
    ring
  rw [hE]
  linarith

/-! ### Bertrand for the class 1 modulo 10 above 2 ^ 64 -/

theorem big_case (r : ℕ) (hr : 2 ^ 64 ≤ r) :
    ∃ s : ℕ, r < s ∧ s < 2 * r ∧ s.Prime ∧ s % 10 = 1 := by
  by_contra hnone
  push Not at hnone
  have hrR : (2 : ℝ) ^ 64 ≤ (r : ℝ) := by exact_mod_cast hr
  have hlo := lower_bound (2 * r) (by omega)
  have hup := upper_bound r (by omega)
  have hdiff : psi1 (2 * r) ≤ psi1 r +
      (Chebyshev.psi ((2 * r : ℕ) : ℝ) - Chebyshev.theta ((2 * r : ℕ) : ℝ)) := by
    have hIoc : Ioc 0 (2 * r) = Icc 1 (2 * r) := by
      ext m
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hIoc, sum_filter]
    have h1 : psi1 r = ∑ m ∈ Icc 1 (2 * r),
        if m ≤ r then vonMangoldt m * (ind1 (m % 10) : ℝ) else 0 := by
      unfold psi1
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_Icc]
      omega
    rw [h1, ← sum_add_distrib]
    unfold psi1
    refine sum_le_sum fun m hm => ?_
    have hL := vonMangoldt_nonneg (n := m)
    have hm2 := (mem_Icc.mp hm).2
    by_cases hmr : m ≤ r
    · rw [if_pos hmr]
      split_ifs <;> linarith
    · rw [if_neg hmr, zero_add]
      by_cases h1 : m % 10 = 1
      · have hnp : ¬ m.Prime := fun hp => hnone m (by omega) (by omega) hp h1
        rw [if_pos hnp, ind1_eq, if_pos h1]
        simp
      · rw [ind1_eq, if_neg h1]
        split_ifs <;> simp [hL]
  have hpt := Chebyshev.psi_sub_theta_le (x := ((2 * r : ℕ) : ℝ)) (by norm_cast; omega)
  have hA := lo_const
  have hB := up_const
  have hC : log (4 : ℝ) + 4 ≤ 5.3863 := by
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast
      ring
    have := Real.log_two_lt_d9
    rw [h4]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((2 * r : ℕ) : ℝ) := ⟨_, rfl⟩
  have hxr : x = 2 * (r : ℝ) := by rw [hx]; push_cast; ring
  rw [← hx] at hlo hdiff hpt
  have hx0 : (2 : ℝ) ^ 65 ≤ x := by rw [hxr]; linarith
  have hxpos : (0 : ℝ) < x := by linarith [show (0 : ℝ) < 2 ^ 65 by norm_num]
  have hE2 : Err 10 (2 * r) ≤ 3 * log x + 3 :=
    Err_le (2 * r) x (by rw [← hx]; linarith) (by linarith)
  have hE1 : Err 10 r ≤ 3 * log x + 3 :=
    Err_le r x (by rw [hxr]; linarith) (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = √x := ⟨_, rfl⟩
  rw [← hsdef] at hpt
  have hss : s * s = x := by rw [hsdef]; exact mul_self_sqrt hxpos.le
  have hs32 : (2 : ℝ) ^ 32 ≤ s := by
    rw [hsdef]
    exact le_sqrt_of_sq_le (by norm_num at hx0 ⊢; linarith)
  have hspos : (0 : ℝ) < s := by linarith [show (0 : ℝ) < 2 ^ 32 by norm_num]
  have hlogx : log x = 2 * log s := by
    rw [← hss, log_mul hspos.ne' hspos.ne']
    ring
  have hls : log s ≤ s / 2 ^ 20 + 14 := by
    have h := log_le_sub_one_of_pos (div_pos hspos (by norm_num : (0 : ℝ) < 2 ^ 20))
    rw [log_div hspos.ne' (by norm_num), log_pow] at h
    have := Real.log_two_lt_d9
    push_cast at h
    linarith
  have hslog : s * log s ≤ x / 2 ^ 20 + 14 * s := by
    have := mul_le_mul_of_nonneg_left hls hspos.le
    have e : s * (s / 2 ^ 20 + 14) = s * s / 2 ^ 20 + 14 * s := by ring
    rw [e, hss] at this
    exact this
  have hsx : s * 2 ^ 32 ≤ x := by
    have := mul_le_mul_of_nonneg_left hs32 hspos.le
    rw [hss] at this
    exact this
  rw [hlogx] at hpt hE1 hE2
  have hA' := mul_le_mul_of_nonneg_right hA hxpos.le
  have hR0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hB' := mul_le_mul_of_nonneg_right hB hR0
  have hC' := mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ (r : ℝ) / 300 by positivity)
  norm_num at hx0 hsx
  nlinarith [hlo, hup, hdiff, hpt, hE1, hE2, hA', hB', hC', hslog, hsx, hls, hxr, hx0]

end OeisA236511Bertrand10

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro r hr _ _
  by_cases hsmall : r < 2 ^ 64
  · exact OeisA236511Bertrand10.finite_cover r hr hsmall
  · exact OeisA236511Bertrand10.big_case r (by omega)
