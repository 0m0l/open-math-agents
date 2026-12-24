import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

-- Credit: @Pampasgras

/-! A chain of 58 primes congruent to 1 modulo 10, each verified in the kernel
by a Lucas primality certificate with 5000-smooth p - 1, covers every
131 <= r < 2^64 unconditionally. Above 2^64, the prime gap follows from
matching lower and upper Chebyshev-primorial bounds in the progression
1 modulo 10: 2^x <= P(x)^4 <= 3^x gives P(r)^4 <= 3^r < 4^r <= P(2r)^4. -/

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod fuel ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (a * h) % m else h

private theorem powMod_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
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

private def isSmallPrime (q : ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 71 * 71 ∧ ∀ d : Fin 70, d.val + 2 < q → q % (d.val + 2) ≠ 0)

private theorem prime_of_isSmallPrime {q : ℕ} (hq : isSmallPrime q = true) : q.Prime := by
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

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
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

private theorem prime_of_lucas {p a : ℕ} {fac : List (ℕ × ℕ)}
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

private def chainOk : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | prev, [] => decide (2 ^ 64 ≤ prev)
  | prev, (p, a, fac) :: rest =>
    decide (prev < p ∧ p < 2 * prev ∧ p % 10 = 1 ∧ p < 2 ^ 66) &&
    fac.all (fun qe => isSmallPrime qe.1) &&
    decide ((fac.map (fun qe => qe.1 ^ qe.2)).prod = p - 1) &&
    decide (powMod 66 a (p - 1) p = 1) &&
    fac.all (fun qe => decide (powMod 66 a ((p - 1) / qe.1) p ≠ 1)) &&
    chainOk p rest

private theorem cover_of_chainOk (prev : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ)))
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
private theorem finite_cover (r : ℕ) (hlo : 131 ≤ r) (hhi : r < 2 ^ 64) :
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

/-- Lower Chebyshev-primorial bound for primes congruent to 1 modulo 10. -/
def H1 : Prop := ∀ x : ℕ, 2 ^ 64 ≤ x →
  2 ^ x ≤ (∏ p ∈ (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % 10 = 1), p) ^ 4

/-- Upper Chebyshev-primorial bound for primes congruent to 1 modulo 10. -/
def H2 : Prop := ∀ x : ℕ, 2 ^ 64 ≤ x →
  (∏ p ∈ (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % 10 = 1), p) ^ 4 ≤ 3 ^ x

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hlo hhi r hr _ _
  by_cases hsmall : r < 2 ^ 64
  · exact finite_cover r hr hsmall
  · have hge : 2 ^ 64 ≤ r := by omega
    have h1 := hlo (2 * r) (by omega)
    have h2 := hhi r hge
    have h34 : 3 ^ r < 2 ^ (2 * r) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3 < 2 ^ 2) (by omega)
    have hlt : (∏ p ∈ (Finset.Icc 1 r).filter (fun p => p.Prime ∧ p % 10 = 1), p) ^ 4 <
        (∏ p ∈ (Finset.Icc 1 (2 * r)).filter (fun p => p.Prime ∧ p % 10 = 1), p) ^ 4 :=
      lt_of_le_of_lt h2 (lt_of_lt_of_le h34 h1)
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.Icc 1 (2 * r)).filter (fun p => p.Prime ∧ p % 10 = 1) =
        (Finset.Icc 1 r).filter (fun p => p.Prime ∧ p % 10 = 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hsp, hs10⟩
        refine ⟨⟨hs1, ?_⟩, hsp, hs10⟩
        by_contra hgt
        have hlt2 : s < 2 * r := by omega
        exact (hnone s (by omega) hlt2 hsp) hs10
      · rintro ⟨⟨hs1, hs2⟩, hsp, hs10⟩
        exact ⟨⟨hs1, by omega⟩, hsp, hs10⟩
    rw [hsub] at hlt
    exact lt_irrefl _ hlt

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1
