import OMAReductions.R_oeis_a324385_R1

/-!
# Mixed-prime gaps at highly composite numbers
A bounded exponent certificate forces divisibility by 510510. The
remaining gaps have distinct prime factors at least 19 and 23, and any
nontrivial cofactor is at least 19.

The primality certificates use Mathlib's Lucas criterion and the binary
modular powering method from Loop 4's cyclotomic certificate.
-/
namespace OMA.R_oeis_a324385_R1_H2_R1
open OMA.S_oeis_a324385

private theorem divisor_count_of_prime_power {q e : ℕ} (hq : q.Prime) :
    (q ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

/-- Prime factors of a highly composite number form an initial segment of the primes. -/
theorem smaller_prime_dvd {m p q : ℕ} (hm : IsHCN m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqd : q ∣ m) : p ∣ m := by
  by_contra hpd
  have hm0 : m ≠ 0 := by have := hm.1; omega
  let e := m.factorization q
  let c := ordCompl[q] m
  have hc : 0 < c := Nat.ordCompl_pos q hm0
  have hme : m = q ^ e * c := (Nat.ordProj_mul_ordCompl_eq_self m q).symm
  have hqcop : (q ^ e).Coprime c := (Nat.coprime_ordCompl hq hm0).pow_left _
  have hpcop : (p ^ e).Coprime c :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpd (h.trans (Nat.ordCompl_dvd m q)))).pow_left _
  have he_pos : 0 < e := (hq.dvd_iff_one_le_factorization hm0).mp hqd
  have hp_pow : p ^ e < q ^ e := Nat.pow_lt_pow_left hpq he_pos.ne'
  have hless : p ^ e * c < m := hme ▸ (Nat.mul_lt_mul_of_pos_right hp_pow hc)
  have hge : 1 ≤ p ^ e * c := Nat.mul_pos (pow_pos hp.pos _) hc
  have hcount : (p ^ e * c).divisors.card = m.divisors.card := by
    conv_rhs => rw [hme]
    rw [hpcop.card_divisors_mul, hqcop.card_divisors_mul,
      divisor_count_of_prime_power hp, divisor_count_of_prime_power hq]
  exact (ne_of_lt (hm.2 _ hge hless)) hcount

private theorem prime_candidates_bounded (m : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p ≤ m} :=
  ⟨m, fun _ h => h.2⟩

private theorem prev_prime_prime_and_le {m : ℕ} (hm : 2 ≤ m) :
    (prevPrime m).Prime ∧ prevPrime m ≤ m := by
  exact (show Set.Nonempty {p : ℕ | p.Prime ∧ p ≤ m} from ⟨2, Nat.prime_two, hm⟩).csSup_mem
    (Set.finite_le_nat _ |>.subset fun _ h => h.2)

private theorem le_prev_prime {m p : ℕ} (hp : p.Prime) (hle : p ≤ m) : p ≤ prevPrime m :=
  le_csSup (prime_candidates_bounded m) ⟨hp, hle⟩

/-- The preceding-prime distance is coprime to every composite input. -/
theorem coprime_gap_of_composite {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    m.Coprime (m - prevPrime m) := by
  have hh : m / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hhalf, hbound⟩ := Nat.bertrand (m / 2) hh
  have hbig : m / 2 < prevPrime m := hhalf.trans_le (le_prev_prime hp (by omega))
  obtain ⟨hprev, hle⟩ := prev_prime_prime_and_le hm
  have hndvd : ¬ prevPrime m ∣ m := by
    rintro ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra! hn
      rcases (show k = 0 ∨ k = 1 by omega) with h | h
      · rw [h, mul_zero] at hk
        omega
      · rw [h, mul_one] at hk
        exact hnp (hk ▸ hprev)
    have hd := Nat.mul_le_mul_left (prevPrime m) hk2
    omega
  have hc : (prevPrime m).Coprime m := (hprev.coprime_iff_not_dvd).mpr hndvd
  rwa [Nat.coprime_comm, ← Nat.coprime_self_sub_right hle] at hc

/-- A composite gap must be at least the square of a prime larger than every prime factor. -/
theorem composite_gap_lower_bound {m : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hgap : 1 < m - prevPrime m) (hnprime : ¬ (m - prevPrime m).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m - prevPrime m ∧ r ^ 2 ≤ m - prevPrime m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p < r) := by
  let gap := m - prevPrime m
  have hmnp : ¬ m.Prime := by
    intro hp
    have he := le_prev_prime hp (le_refl m)
    omega
  have hc := coprime_gap_of_composite hm2 hmnp
  let r := gap.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : gap ≠ 1)
  have hrd : r ∣ gap := Nat.minFac_dvd gap
  have hrlt : r < gap := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ gap)).mp hnprime
  have hsquare : r ^ 2 ≤ gap := by
    obtain ⟨k, hk⟩ := hrd
    have hk1 : k ≠ 1 := by intro he; simp [he] at hk; omega
    have hkgap : k ∣ gap := ⟨r, hk.trans (Nat.mul_comm _ _)⟩
    have hbound := (Nat.le_minFac' (m := r) (n := gap)).mp (Or.inr (le_refl r))
      k (by by_contra! hkt; interval_cases k <;> simp_all) hkgap
    rw [pow_two, hk]
    exact Nat.mul_le_mul_left r hbound
  refine ⟨r, hr, hrd, hsquare, ?_⟩
  intro p hp hpd
  by_contra! hpr
  have hrdm : r ∣ m := by
    rcases lt_or_eq_of_le hpr with hrp | hrp
    · exact smaller_prime_dvd hm hr hp hrp hpd
    · simpa only [hrp] using hpd
  exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hc hrdm hrd)

/-- If a prime is missing, replacing part of a smaller prime power by it bounds the exponent. -/
theorem exponent_le_twice_log_of_missing_prime {m p q : ℕ} (hm : IsHCN m)
    (hp : p.Prime) (hq : q.Prime) (hqd : ¬ q ∣ m) :
    m.factorization p ≤ 2 * Nat.log p q := by
  let e := m.factorization p
  let k := Nat.log p q + 1
  let c := ordCompl[p] m
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hc : 0 < c := Nat.ordCompl_pos p hm0
  have hme : m = p ^ e * c := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hpow : q < p ^ k := Nat.lt_pow_succ_log_self hp.one_lt q
  by_contra! hlarge
  change 2 * (k - 1) < e at hlarge
  have hk : 0 < k := by dsimp [k]; omega
  have hke : k ≤ e := by omega
  have hpq : p ≠ q := by
    intro he
    have hed : p ∣ m := (hp.dvd_iff_one_le_factorization hm0).mpr (by change 1 ≤ e; omega)
    exact hqd (he ▸ hed)
  have hpc : p.Coprime c := Nat.coprime_ordCompl hp hm0
  have hqc : q.Coprime c := (hq.coprime_iff_not_dvd).mpr
    (fun hd => hqd (hd.trans (Nat.ordCompl_dvd m p)))
  have hpcq : p.Coprime (q * c) := ((Nat.coprime_primes hp hq).mpr hpq).mul_right hpc
  let d := p ^ (e - k) * (q * c)
  have hd1 : 1 ≤ d := Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hq.pos hc)
  have hdm : d < m := by
    dsimp only [d]
    rw [hme, show p ^ e = p ^ (e - k) * p ^ k by rw [← pow_add, Nat.sub_add_cancel hke]]
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hpow hc) (pow_pos hp.pos _)
  have hcount : m.divisors.card ≤ d.divisors.card := by
    change m.divisors.card ≤ (p ^ (e - k) * (q * c)).divisors.card
    conv_lhs => rw [hme]
    rw [(hpc.pow_left e).card_divisors_mul, (hpcq.pow_left (e - k)).card_divisors_mul,
      hqc.card_divisors_mul, divisor_count_of_prime_power hp, divisor_count_of_prime_power hp,
      ← pow_one q, divisor_count_of_prime_power hq]
    simp only [show 1 + 1 = 2 by decide, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (not_le_of_gt (hm.2 d hd1 hdm)) hcount

-- Binary powering with reduction at each step, following the Loop 4 cyclotomic certificate.
private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) (fun b _ r => (r * r * (if b then a else 1)) % m)

private theorem powMod_eq (a m n : ℕ) : powMod a m n = a ^ n % m := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    unfold powMod
    rw [Nat.binaryRec_eq b n (.inl (by simp))]
    change (powMod a m n * powMod a m n * (if b then a else 1)) % m = _
    rw [ih, Nat.mul_mod ((a ^ n % m) * (a ^ n % m)), ← Nat.mul_mod (a ^ n) (a ^ n),
      ← Nat.mul_mod, Nat.bit_val]
    cases b <;> simp [pow_add, pow_mul, pow_two, mul_pow]

private structure PrimeCertificate where
  value : ℕ
  generator : ℕ
  predecessorFactors : List ℕ

private def checkedPrimeIn (prior : List ℕ) (n : ℕ) : Bool :=
  if n < 1000 then decide n.Prime else prior.contains n

theorem checkedPrimeIn_sound {prior : List ℕ} {n : ℕ}
    (hp : ∀ r ∈ prior, Nat.Prime r) (h : checkedPrimeIn prior n = true) : n.Prime := by
  by_cases hsmall : n < 1000
  · simpa only [checkedPrimeIn, if_pos hsmall, decide_eq_true_eq] using h
  · exact hp n (by simpa only [checkedPrimeIn, if_neg hsmall, List.contains_iff_mem] using h)

private def verify (prior : List ℕ) (row : PrimeCertificate) : Bool :=
  decide (1 < row.value) && (row.predecessorFactors.prod == row.value - 1) &&
    (powMod row.generator row.value (row.value - 1) == 1) &&
    row.predecessorFactors.all (fun q => checkedPrimeIn prior q &&
      !(powMod row.generator row.value ((row.value - 1) / q) == 1))

private theorem prime_mem_of_dvd_list_prod {p : ℕ} (hp : p.Prime) {xs : List ℕ}
    (hprime : ∀ q ∈ xs, Nat.Prime q) (h : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one h)
  | cons q xs ih =>
    rcases hp.dvd_mul.mp h with hq | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hprime q (by simp))).mp hq))
    · exact List.mem_cons.mpr (Or.inr (ih (fun p hm => hprime p (List.mem_cons_of_mem _ hm)) ht))

private theorem verify_sound {prior : List ℕ} {row : PrimeCertificate}
    (hp : ∀ r ∈ prior, Nat.Prime r) (hv : verify prior row = true) : row.value.Prime := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hgt, hprod⟩, hfull⟩, horders⟩
  have hcast (e : ℕ) : ((powMod row.generator row.value e : ℕ) : ZMod row.value) =
      (row.generator : ZMod row.value) ^ e := by
    rw [powMod_eq, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq _ _
  apply lucas_primality _ (row.generator : ZMod row.value)
  · rw [← hcast, hfull, Nat.cast_one]
  · intro q hq hqd
    have hprime (p : ℕ) (hm : p ∈ row.predecessorFactors) : p.Prime := by
      have hh := List.all_eq_true.mp horders p hm
      simp only [Bool.and_eq_true] at hh
      exact checkedPrimeIn_sound hp hh.1
    have hqmem := prime_mem_of_dvd_list_prod hq hprime (by rwa [hprod])
    have hc := List.all_eq_true.mp horders q hqmem
    simp only [Bool.and_eq_true] at hc
    have hn := hc.2
    rw [← hcast]
    intro he
    have hmod : powMod row.generator row.value ((row.value - 1) / q) % row.value = 1 % row.value :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using he)
    rw [powMod_eq, Nat.mod_mod, Nat.mod_eq_of_lt hgt] at hmod
    rw [powMod_eq, hmod] at hn
    simp at hn

private def certify : List ℕ → List PrimeCertificate → List ℕ
  | prior, [] => prior
  | prior, row :: rows => certify (if verify prior row then row.value :: prior else prior) rows

private theorem certify_sound {prior : List ℕ} (hp : ∀ n ∈ prior, Nat.Prime n)
    (rows : List PrimeCertificate) : ∀ n ∈ certify prior rows, Nat.Prime n := by
  induction rows generalizing prior with
  | nil => exact hp
  | cons row rows ih =>
    unfold certify
    split
    next h =>
      apply ih
      intro n hn
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact verify_sound hp h
      · exact hp n hn
    · exact ih hp

private def verifiedPrimeList (rows : List PrimeCertificate) : List ℕ := certify [] rows

theorem prime_of_mem_verified_prime_list {n : ℕ} {rows : List PrimeCertificate}
    (h : n ∈ verifiedPrimeList rows) : n.Prime :=
  certify_sound (by simp) rows n h

/-- The first missing prime determines the entire prime support. -/
theorem prime_factors_eq_primes_below_of_least_missing {m q : ℕ} (hm : IsHCN m)
    (hq : q.Prime) (hqm : ¬ q ∣ m) (hsmall : ∀ p : ℕ, p.Prime → p < q → p ∣ m) :
    m.primeFactors = (Finset.range q).filter Nat.Prime := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hpd, _⟩
    refine ⟨?_, hp⟩
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | he
    · exact hqm (smaller_prime_dvd hm hq hp hlt hpd)
    · exact hqm (he ▸ hpd)
  · rintro ⟨hmp, hp⟩
    exact ⟨hp, hsmall p hp hmp, hm0⟩

private def candidates (q : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (List.range (2 * Nat.log p q)).flatMap fun e =>
      (candidates q ps).map fun m => p ^ (e + 1) * m

private theorem product_mem_candidates {q : ℕ} (ps : List ℕ) (e : ℕ → ℕ)
    (hsmall : ∀ p ∈ ps, 0 < e p ∧ e p ≤ 2 * Nat.log p q) :
    (ps.map fun p => p ^ e p).prod ∈ candidates q ps := by
  induction ps with
  | nil => simp [candidates]
  | cons p ps ih =>
    have hp := hsmall p (by simp)
    have ht := ih fun r hr => hsmall r (by simp [hr])
    simp only [List.map_cons, List.prod_cons, candidates, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨e p - 1, by omega, (ps.map fun r => r ^ e r).prod, ht, by rw [Nat.sub_add_cancel hp.1]⟩

private theorem highly_composite_mem_candidates {m q : ℕ} (hm : IsHCN m)
    (hq : q.Prime) (hqnd : ¬ q ∣ m) {ps : List ℕ} (hnodup : ps.Nodup)
    (he : m.primeFactors = ps.toFinset) : m ∈ candidates q ps := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hprod : m = (ps.map fun p => p ^ m.factorization p).prod := by
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hm0
      _ = _ := by rw [he, List.prod_toFinset _ hnodup]
  have hmem := product_mem_candidates (q := q) ps m.factorization (by
    intro p hp
    have hpm : p ∈ m.primeFactors := by simpa only [he, List.mem_toFinset] using hp
    have hprime := Nat.prime_of_mem_primeFactors hpm
    exact ⟨(hprime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hpm),
      exponent_le_twice_log_of_missing_prime hm hprime hq hqnd⟩)
  simpa only [← hprod] using hmem

private def ValidWitnesses (q : ℕ) (ps ws : List ℕ) : Prop :=
  (candidates q ps).length ≤ ws.length ∧
  ∀ row ∈ (candidates q ps).zip ws,
    row.1 = 1 ∨ row.2.Prime ∧ row.2 ≤ row.1 ∧ row.1 - row.2 < q ^ 2

private theorem candidate_has_prime {q : ℕ} {ps ws : List ℕ} (hv : ValidWitnesses q ps ws)
    {m : ℕ} (hm : m ∈ candidates q ps) (hm2 : 2 ≤ m) :
    ∃ p, p.Prime ∧ p ≤ m ∧ m - p < q ^ 2 := by
  rw [← List.map_fst_zip hv.1] at hm
  obtain ⟨row, hrow, he⟩ := List.mem_map.mp hm
  rcases hv.2 row hrow with hone | ⟨hp, hle, hg⟩
  · omega
  · exact ⟨row.2, hp, by rwa [← he], by rwa [← he]⟩

private def checkedWitnesses (q : ℕ) (ps ws verified : List ℕ) : Bool :=
  decide ((candidates q ps).length ≤ ws.length) &&
    ((candidates q ps).zip ws).all fun row =>
      decide (row.1 = 1) || (checkedPrimeIn verified row.2 &&
        decide (row.2 ≤ row.1 ∧ row.1 - row.2 < q ^ 2))

private theorem checkedWitnesses_sound {q : ℕ} {ps ws verified : List ℕ}
    (hpr : ∀ p ∈ verified, Nat.Prime p)
    (hc : checkedWitnesses q ps ws verified = true) : ValidWitnesses q ps ws := by
  simp only [checkedWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1, ?_⟩
  intro row hr
  have he := List.all_eq_true.mp hc.2 row hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with hone | ⟨hPrime, hgap⟩
  · exact Or.inl hone
  · exact Or.inr ⟨checkedPrimeIn_sound hpr hPrime, hgap⟩

private def witnesses2 : List ℕ := [
  1]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem valid2 : ValidWitnesses 2 [] witnesses2 := by
  unfold ValidWitnesses
  decide +kernel

private def witnesses3 : List ℕ := [
  2, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem valid3 : ValidWitnesses 3 [2] witnesses3 := by
  unfold ValidWitnesses
  decide +kernel

private def witnesses5 : List ℕ := [
  5, 17, 11, 31, 23, 71, 47, 139]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem valid5 : ValidWitnesses 5 [2, 3] witnesses5 := by
  unfold ValidWitnesses
  decide +kernel

private def witnesses7 : List ℕ := [
  29, 149, 89, 449, 59, 293, 179, 887, 113, 599,
  359, 1789, 239, 1193, 719, 3593]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem valid7 : ValidWitnesses 7 [2, 3, 5] witnesses7 := by
  unfold ValidWitnesses
  decide +kernel

private def witnesses11 : List ℕ := [
  199, 1459, 1049, 7349, 619, 4409, 3137, 22039, 1889, 13229,
  9439, 66137, 5669, 39679, 28349, 198439, 419, 2939, 2099, 14699,
  1259, 8819, 6299, 44089, 3779, 26459, 18899, 132299, 11329, 79379,
  56687, 396887, 839, 5879, 4177, 29399, 2503, 17627, 12589, 88177,
  7559, 52919, 37799, 264599, 22679, 158759, 113383, 793789, 1669, 11743,
  8389, 58789, 5039, 35279, 25189, 176389, 15107, 105829, 75583, 529183,
  45343, 317503, 226799, 1587587, 3359, 23509, 16787, 117577, 10079, 70549,
  50387, 352771, 30223, 211663, 151189, 1058389, 90709, 635039, 453599, 3175169,
  6719, 47017, 33599, 235199, 20149, 141107, 100799, 705559, 60457, 423347,
  302399, 2116799, 181439, 1270079, 907199, 6350353]

private def primality11 : List PrimeCertificate := [
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1669, 2, [2, 2, 3, 139]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨2131, 2, [2, 3, 5, 71]⟩,
  ⟨2281, 7, [2, 2, 2, 3, 5, 19]⟩,
  ⟨2503, 3, [2, 3, 3, 139]⟩,
  ⟨2749, 6, [2, 2, 3, 229]⟩,
  ⟨2939, 2, [2, 13, 113]⟩,
  ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨3217, 5, [2, 2, 2, 2, 3, 67]⟩,
  ⟨3307, 2, [2, 3, 19, 29]⟩,
  ⟨3359, 11, [2, 23, 73]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨3779, 2, [2, 1889]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨4409, 3, [2, 2, 2, 19, 29]⟩,
  ⟨5039, 11, [2, 11, 229]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5669, 3, [2, 2, 13, 109]⟩,
  ⟨5879, 11, [2, 2939]⟩,
  ⟨6299, 2, [2, 47, 67]⟩,
  ⟨6719, 11, [2, 3359]⟩,
  ⟨7349, 2, [2, 2, 11, 167]⟩,
  ⟨7559, 13, [2, 3779]⟩,
  ⟨8389, 6, [2, 2, 3, 3, 233]⟩,
  ⟨8819, 2, [2, 4409]⟩,
  ⟨9439, 22, [2, 3, 11, 11, 13]⟩,
  ⟨10079, 11, [2, 5039]⟩,
  ⟨11329, 7, [2, 2, 2, 2, 2, 2, 3, 59]⟩,
  ⟨11743, 3, [2, 3, 19, 103]⟩,
  ⟨12589, 2, [2, 2, 3, 1049]⟩,
  ⟨13229, 2, [2, 2, 3307]⟩,
  ⟨14699, 2, [2, 7349]⟩,
  ⟨15107, 2, [2, 7, 13, 83]⟩,
  ⟨15797, 2, [2, 2, 11, 359]⟩,
  ⟨16787, 2, [2, 7, 11, 109]⟩,
  ⟨17627, 2, [2, 7, 1259]⟩,
  ⟨18899, 2, [2, 11, 859]⟩,
  ⟨20149, 2, [2, 2, 3, 23, 73]⟩,
  ⟨22039, 6, [2, 3, 3673]⟩,
  ⟨22679, 13, [2, 17, 23, 29]⟩,
  ⟨23509, 2, [2, 2, 3, 3, 653]⟩,
  ⟨25189, 2, [2, 2, 3, 2099]⟩,
  ⟨26459, 2, [2, 13229]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨29399, 13, [2, 14699]⟩,
  ⟨30223, 3, [2, 3, 3, 23, 73]⟩,
  ⟨33073, 5, [2, 2, 2, 2, 3, 13, 53]⟩,
  ⟨33599, 11, [2, 107, 157]⟩,
  ⟨35279, 29, [2, 31, 569]⟩,
  ⟨37799, 11, [2, 18899]⟩,
  ⟨39679, 6, [2, 3, 17, 389]⟩,
  ⟨44089, 13, [2, 2, 2, 3, 11, 167]⟩,
  ⟨45343, 6, [2, 3, 3, 11, 229]⟩,
  ⟨47017, 7, [2, 2, 2, 3, 3, 653]⟩,
  ⟨50387, 2, [2, 7, 59, 61]⟩,
  ⟨52919, 11, [2, 26459]⟩,
  ⟨56687, 5, [2, 7, 4049]⟩,
  ⟨58789, 2, [2, 2, 3, 3, 23, 71]⟩,
  ⟨60457, 13, [2, 2, 2, 3, 11, 229]⟩,
  ⟨66137, 3, [2, 2, 2, 7, 1181]⟩,
  ⟨70549, 2, [2, 2, 3, 5879]⟩,
  ⟨75583, 5, [2, 3, 3, 13, 17, 19]⟩,
  ⟨79379, 2, [2, 13, 43, 71]⟩,
  ⟨88177, 5, [2, 2, 2, 2, 3, 11, 167]⟩,
  ⟨90709, 6, [2, 2, 3, 7559]⟩,
  ⟨100799, 17, [2, 101, 499]⟩,
  ⟨105829, 2, [2, 2, 3, 8819]⟩,
  ⟨113383, 6, [2, 3, 3, 6299]⟩,
  ⟨117577, 5, [2, 2, 2, 3, 3, 23, 71]⟩,
  ⟨132299, 2, [2, 29, 2281]⟩,
  ⟨141107, 2, [2, 7, 10079]⟩,
  ⟨151189, 2, [2, 2, 3, 43, 293]⟩,
  ⟨158759, 23, [2, 79379]⟩,
  ⟨176389, 2, [2, 2, 3, 14699]⟩,
  ⟨181439, 11, [2, 83, 1093]⟩,
  ⟨198439, 3, [2, 3, 33073]⟩,
  ⟨211663, 5, [2, 3, 3, 11, 1069]⟩,
  ⟨226799, 11, [2, 11, 13, 13, 61]⟩,
  ⟨235199, 19, [2, 23, 5113]⟩,
  ⟨264599, 11, [2, 132299]⟩,
  ⟨302399, 11, [2, 47, 3217]⟩,
  ⟨317503, 3, [2, 3, 3, 31, 569]⟩,
  ⟨352771, 3, [2, 3, 5, 11, 1069]⟩,
  ⟨396887, 5, [2, 7, 28349]⟩,
  ⟨423347, 2, [2, 7, 11, 2749]⟩,
  ⟨453599, 11, [2, 226799]⟩,
  ⟨529183, 5, [2, 3, 3, 29399]⟩,
  ⟨635039, 11, [2, 149, 2131]⟩,
  ⟨705559, 6, [2, 3, 7, 107, 157]⟩,
  ⟨793789, 2, [2, 2, 3, 29, 2281]⟩,
  ⟨907199, 13, [2, 453599]⟩,
  ⟨1058389, 2, [2, 2, 3, 89, 991]⟩,
  ⟨1270079, 13, [2, 635039]⟩,
  ⟨1587587, 2, [2, 7, 11, 13, 13, 61]⟩,
  ⟨2116799, 11, [2, 67, 15797]⟩,
  ⟨3175169, 3, [2, 2, 2, 2, 2, 2, 2, 2, 79, 157]⟩,
  ⟨6350353, 10, [2, 2, 2, 2, 3, 132299]⟩]

private def certifiedValues11 : List ℕ := primality11.reverse.map (·.value)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem checkedPrimes11 : verifiedPrimeList primality11 = certifiedValues11 := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem valid11 : ValidWitnesses 11 [2, 3, 5, 7] witnesses11 :=
  checkedWitnesses_sound (verified := certifiedValues11)
    (fun _ h => prime_of_mem_verified_prime_list (checkedPrimes11.symm ▸ h)) (by decide +kernel)

private def witnesses13 : List ℕ := [
  2309, 25409, 16141, 177841, 11549, 127037, 80849, 889349, 6917, 76213,
  48497, 533593, 34649, 381103, 242533, 2668027, 20789, 228677, 145517, 1600813,
  103919, 1143433, 727633, 8004133, 62351, 686057, 436571, 4802461, 311827, 3430337,
  2182949, 24012427, 4603, 50789, 32327, 355723, 23099, 254083, 161683, 1778683,
  13859, 152459, 97007, 1067207, 69263, 762277, 485081, 5336057, 41579, 457367,
  291043, 3201643, 207877, 2286883, 1455263, 16008287, 124739, 1372139, 873157, 9604979,
  623699, 6860683, 4365899, 48024871, 9239, 101627, 64679, 711479, 46199, 508187,
  323383, 3557381, 27701, 304907, 194027, 2134439, 138599, 1524587, 970147, 10672187,
  83137, 914737, 582119, 6403303, 415799, 4573787, 2910599, 32016599, 249463, 2744279,
  1746343, 19209947, 1247383, 13721381, 8731787, 96049781, 18461, 203279, 129347, 1422937,
  92399, 1016399, 646781, 7114777, 55439, 609821, 388067, 4268867, 277183, 3049199,
  1940399, 21344369, 166319, 1829519, 1164221, 12806621, 831599, 9147587, 5821183, 64033171,
  498947, 5488537, 3492719, 38419907, 2494781, 27442799, 17463599, 192099581, 36947, 406559,
  258707, 2845907, 184777, 2032799, 1293587, 14229581, 110879, 1219679, 776159, 8537759,
  554383, 6098383, 3880781, 42688777, 332623, 3659011, 2328479, 25613227, 1663183, 18295183,
  11642387, 128066387, 997897, 10977103, 6985439, 76839827, 4989599, 54885599, 34927199, 384199187,
  73907, 813107, 517417, 5691827, 369581, 4065599, 2587187, 28459199, 221747, 2439341,
  1552307, 17075501, 1108781, 12196783, 7761599, 85377577, 665279, 7318067, 4656947, 51226529,
  3326399, 36590399, 23284799, 256132769, 1995827, 21954227, 13970851, 153679567, 9979183, 109771187,
  69854387, 768398383]

private def primality13 : List PrimeCertificate := [
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨1061, 2, [2, 2, 5, 53]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨1637, 2, [2, 2, 409]⟩,
  ⟨1871, 14, [2, 5, 11, 17]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨2143, 3, [2, 3, 3, 7, 17]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨2243, 2, [2, 19, 59]⟩,
  ⟨2309, 2, [2, 2, 577]⟩,
  ⟨2389, 2, [2, 2, 3, 199]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨3343, 5, [2, 3, 557]⟩,
  ⟨3373, 5, [2, 2, 3, 281]⟩,
  ⟨3463, 3, [2, 3, 577]⟩,
  ⟨3593, 3, [2, 2, 2, 449]⟩,
  ⟨3643, 2, [2, 3, 607]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
  ⟨4691, 2, [2, 5, 7, 67]⟩,
  ⟨4787, 2, [2, 2393]⟩,
  ⟨5179, 2, [2, 3, 863]⟩,
  ⟨5197, 7, [2, 2, 3, 433]⟩,
  ⟨5279, 7, [2, 7, 13, 29]⟩,
  ⟨5483, 2, [2, 2741]⟩,
  ⟨5821, 6, [2, 2, 3, 5, 97]⟩,
  ⟨6287, 7, [2, 7, 449]⟩,
  ⟨6581, 14, [2, 2, 5, 7, 47]⟩,
  ⟨6691, 2, [2, 3, 5, 223]⟩,
  ⟨6737, 3, [2, 2, 2, 2, 421]⟩,
  ⟨6917, 2, [2, 2, 7, 13, 19]⟩,
  ⟨7411, 2, [2, 3, 5, 13, 19]⟩,
  ⟨7699, 3, [2, 3, 1283]⟩,
  ⟨8167, 3, [2, 3, 1361]⟩,
  ⟨8273, 3, [2, 2, 2, 2, 11, 47]⟩,
  ⟨8297, 3, [2, 2, 2, 17, 61]⟩,
  ⟨9239, 19, [2, 31, 149]⟩,
  ⟨9791, 11, [2, 5, 11, 89]⟩,
  ⟨9803, 2, [2, 13, 13, 29]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨11549, 2, [2, 2, 2887]⟩,
  ⟨12251, 2, [2, 5, 5, 5, 7, 7]⟩,
  ⟨12281, 3, [2, 2, 2, 5, 307]⟩,
  ⟨12697, 7, [2, 2, 2, 3, 23, 23]⟩,
  ⟨12889, 13, [2, 2, 2, 3, 3, 179]⟩,
  ⟨12893, 3, [2, 2, 11, 293]⟩,
  ⟨13859, 2, [2, 13, 13, 41]⟩,
  ⟨15217, 10, [2, 2, 2, 2, 3, 317]⟩,
  ⟨15881, 3, [2, 2, 2, 5, 397]⟩,
  ⟨16141, 6, [2, 2, 3, 5, 269]⟩,
  ⟨17021, 2, [2, 2, 5, 23, 37]⟩,
  ⟨18149, 2, [2, 2, 13, 349]⟩,
  ⟨18461, 2, [2, 2, 5, 13, 71]⟩,
  ⟨19763, 2, [2, 41, 241]⟩,
  ⟨20563, 3, [2, 3, 23, 149]⟩,
  ⟨20789, 2, [2, 2, 5197]⟩,
  ⟨21559, 15, [2, 3, 3593]⟩,
  ⟨22531, 2, [2, 3, 5, 751]⟩,
  ⟨23099, 2, [2, 11549]⟩,
  ⟨25409, 3, [2, 2, 2, 2, 2, 2, 397]⟩,
  ⟨26947, 2, [2, 3, 3, 3, 499]⟩,
  ⟨27701, 2, [2, 2, 5, 5, 277]⟩,
  ⟨28723, 2, [2, 3, 4787]⟩,
  ⟨30491, 2, [2, 5, 3049]⟩,
  ⟨32327, 5, [2, 7, 2309]⟩,
  ⟨33713, 3, [2, 2, 2, 2, 7, 7, 43]⟩,
  ⟨34631, 7, [2, 5, 3463]⟩,
  ⟨34649, 3, [2, 2, 2, 61, 71]⟩,
  ⟨36299, 2, [2, 18149]⟩,
  ⟨36947, 2, [2, 7, 7, 13, 29]⟩,
  ⟨37337, 3, [2, 2, 2, 13, 359]⟩,
  ⟨40357, 5, [2, 2, 3, 3, 19, 59]⟩,
  ⟨41579, 2, [2, 20789]⟩,
  ⟨46199, 17, [2, 23099]⟩,
  ⟨48497, 3, [2, 2, 2, 2, 7, 433]⟩,
  ⟨48781, 6, [2, 2, 3, 3, 5, 271]⟩,
  ⟨50261, 3, [2, 2, 5, 7, 359]⟩,
  ⟨50789, 2, [2, 2, 12697]⟩,
  ⟨51199, 12, [2, 3, 7, 23, 53]⟩,
  ⟨51971, 2, [2, 5, 5197]⟩,
  ⟨53897, 3, [2, 2, 2, 6737]⟩,
  ⟨55201, 7, [2, 2, 2, 2, 2, 3, 5, 5, 23]⟩,
  ⟨55439, 13, [2, 53, 523]⟩,
  ⟨58211, 2, [2, 5, 5821]⟩,
  ⟨60637, 2, [2, 2, 3, 31, 163]⟩,
  ⟨62351, 7, [2, 5, 5, 29, 43]⟩,
  ⟨64679, 17, [2, 73, 443]⟩,
  ⟨67427, 2, [2, 33713]⟩,
  ⟨69263, 5, [2, 34631]⟩,
  ⟨69829, 10, [2, 2, 3, 11, 23, 23]⟩,
  ⟨72313, 5, [2, 2, 2, 3, 23, 131]⟩,
  ⟨72763, 2, [2, 3, 67, 181]⟩,
  ⟨73907, 2, [2, 7, 5279]⟩,
  ⟨76213, 5, [2, 2, 3, 3, 29, 73]⟩,
  ⟨80849, 3, [2, 2, 2, 2, 31, 163]⟩,
  ⟨83137, 5, [2, 2, 2, 2, 2, 2, 3, 433]⟩,
  ⟨92399, 13, [2, 46199]⟩,
  ⟨93139, 2, [2, 3, 19, 19, 43]⟩,
  ⟨97007, 5, [2, 7, 13, 13, 41]⟩,
  ⟨97241, 3, [2, 2, 2, 5, 11, 13, 17]⟩,
  ⟨100523, 2, [2, 50261]⟩,
  ⟨101627, 2, [2, 7, 7, 17, 61]⟩,
  ⟨103919, 7, [2, 223, 233]⟩,
  ⟨104119, 6, [2, 3, 7, 37, 67]⟩,
  ⟨110879, 13, [2, 55439]⟩,
  ⟨121967, 5, [2, 13, 4691]⟩,
  ⟨124739, 2, [2, 47, 1327]⟩,
  ⟨127037, 2, [2, 2, 7, 13, 349]⟩,
  ⟨129347, 2, [2, 7, 9239]⟩,
  ⟨138599, 23, [2, 23, 23, 131]⟩,
  ⟨142559, 7, [2, 13, 5483]⟩,
  ⟨145517, 2, [2, 2, 7, 5197]⟩,
  ⟨152459, 2, [2, 31, 2459]⟩,
  ⟨161683, 3, [2, 3, 26947]⟩,
  ⟨166319, 23, [2, 137, 607]⟩,
  ⟨177841, 7, [2, 2, 2, 2, 3, 3, 5, 13, 19]⟩,
  ⟨184777, 7, [2, 2, 2, 3, 7699]⟩,
  ⟨194027, 2, [2, 7, 13859]⟩,
  ⟨203279, 13, [2, 37, 41, 67]⟩,
  ⟨204797, 2, [2, 2, 51199]⟩,
  ⟨207877, 6, [2, 2, 3, 17, 1019]⟩,
  ⟨221747, 2, [2, 7, 47, 337]⟩,
  ⟨222337, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 193]⟩,
  ⟨228677, 2, [2, 2, 7, 8167]⟩,
  ⟨242533, 2, [2, 2, 3, 3, 6737]⟩,
  ⟨249463, 3, [2, 3, 3, 13859]⟩,
  ⟨254083, 2, [2, 3, 17, 47, 53]⟩,
  ⟨258707, 2, [2, 7, 17, 1087]⟩,
  ⟨277183, 6, [2, 3, 3, 3, 3, 29, 59]⟩,
  ⟨291043, 2, [2, 3, 3, 19, 23, 37]⟩,
  ⟨304907, 2, [2, 7, 29, 751]⟩,
  ⟨311827, 3, [2, 3, 51971]⟩,
  ⟨323383, 3, [2, 3, 53897]⟩,
  ⟨332623, 6, [2, 3, 3, 17, 1087]⟩,
  ⟨355723, 2, [2, 3, 101, 587]⟩,
  ⟨369581, 3, [2, 2, 5, 17, 1087]⟩,
  ⟨381103, 3, [2, 3, 19, 3343]⟩,
  ⟨388067, 2, [2, 7, 53, 523]⟩,
  ⟨406559, 19, [2, 203279]⟩,
  ⟨415799, 13, [2, 127, 1637]⟩,
  ⟨436571, 2, [2, 5, 149, 293]⟩,
  ⟨444671, 23, [2, 5, 53, 839]⟩,
  ⟨457367, 5, [2, 7, 7, 13, 359]⟩,
  ⟨474319, 3, [2, 3, 3, 13, 2027]⟩,
  ⟨485081, 3, [2, 2, 2, 5, 67, 181]⟩,
  ⟨498947, 2, [2, 7, 157, 227]⟩,
  ⟨508187, 2, [2, 7, 36299]⟩,
  ⟨517417, 5, [2, 2, 2, 3, 21559]⟩,
  ⟨522719, 7, [2, 7, 37337]⟩,
  ⟨533593, 10, [2, 2, 2, 3, 3, 7411]⟩,
  ⟨544963, 3, [2, 3, 11, 23, 359]⟩,
  ⟨554383, 6, [2, 3, 3, 19, 1621]⟩,
  ⟨582119, 13, [2, 31, 41, 229]⟩,
  ⟨609821, 2, [2, 2, 5, 30491]⟩,
  ⟨623699, 2, [2, 109, 2861]⟩,
  ⟨646781, 2, [2, 2, 5, 73, 443]⟩,
  ⟨665279, 23, [2, 17, 17, 1151]⟩,
  ⟨686057, 3, [2, 2, 2, 7, 12251]⟩,
  ⟨711479, 13, [2, 43, 8273]⟩,
  ⟨727633, 5, [2, 2, 2, 2, 3, 3, 31, 163]⟩,
  ⟨762277, 2, [2, 2, 3, 139, 457]⟩,
  ⟨776159, 13, [2, 23, 47, 359]⟩,
  ⟨813107, 2, [2, 7, 7, 8297]⟩,
  ⟨831599, 13, [2, 415799]⟩,
  ⟨873157, 5, [2, 2, 3, 72763]⟩,
  ⟨889349, 2, [2, 2, 222337]⟩,
  ⟨914737, 7, [2, 2, 2, 2, 3, 17, 19, 59]⟩,
  ⟨970147, 3, [2, 3, 3, 53897]⟩,
  ⟨997897, 5, [2, 2, 2, 3, 41579]⟩,
  ⟨1016399, 13, [2, 619, 821]⟩,
  ⟨1067207, 5, [2, 7, 31, 2459]⟩,
  ⟨1108781, 3, [2, 2, 5, 55439]⟩,
  ⟨1143433, 10, [2, 2, 2, 3, 3, 15881]⟩,
  ⟨1164221, 2, [2, 2, 5, 58211]⟩,
  ⟨1219679, 13, [2, 97, 6287]⟩,
  ⟨1247383, 3, [2, 3, 3, 23, 23, 131]⟩,
  ⟨1293587, 2, [2, 7, 92399]⟩,
  ⟨1372139, 2, [2, 17, 40357]⟩,
  ⟨1407323, 5, [2, 7, 100523]⟩,
  ⟨1422937, 5, [2, 2, 2, 3, 3, 19763]⟩,
  ⟨1455263, 5, [2, 613, 1187]⟩,
  ⟨1524587, 5, [2, 7, 7, 47, 331]⟩,
  ⟨1552307, 5, [2, 7, 110879]⟩,
  ⟨1568159, 13, [2, 739, 1061]⟩,
  ⟨1600813, 2, [2, 2, 3, 3, 53, 839]⟩,
  ⟨1663183, 3, [2, 3, 3, 92399]⟩,
  ⟨1746343, 3, [2, 3, 3, 13, 17, 439]⟩,
  ⟨1778683, 2, [2, 3, 23, 12889]⟩,
  ⟨1829519, 19, [2, 139, 6581]⟩,
  ⟨1940399, 13, [2, 79, 12281]⟩,
  ⟨1995827, 2, [2, 7, 142559]⟩,
  ⟨2032799, 13, [2, 1016399]⟩,
  ⟨2134439, 13, [2, 109, 9791]⟩,
  ⟨2182949, 2, [2, 2, 19, 28723]⟩,
  ⟨2286883, 2, [2, 3, 3, 13, 29, 337]⟩,
  ⟨2328479, 17, [2, 113, 10303]⟩,
  ⟨2439341, 2, [2, 2, 5, 121967]⟩,
  ⟨2494781, 2, [2, 2, 5, 124739]⟩,
  ⟨2587187, 2, [2, 7, 283, 653]⟩,
  ⟨2668027, 2, [2, 3, 444671]⟩,
  ⟨2744279, 13, [2, 1372139]⟩,
  ⟨2845907, 2, [2, 7, 203279]⟩,
  ⟨2910599, 17, [2, 281, 5179]⟩,
  ⟨3049199, 17, [2, 1009, 1511]⟩,
  ⟨3201643, 2, [2, 3, 3, 83, 2143]⟩,
  ⟨3326399, 13, [2, 23, 72313]⟩,
  ⟨3430337, 3, [2, 2, 2, 2, 2, 2, 7, 13, 19, 31]⟩,
  ⟨3492719, 19, [2, 17, 43, 2389]⟩,
  ⟨3557381, 2, [2, 2, 5, 83, 2143]⟩,
  ⟨3659011, 3, [2, 3, 5, 121967]⟩,
  ⟨3880781, 2, [2, 2, 5, 29, 6691]⟩,
  ⟨4065599, 13, [2, 2032799]⟩,
  ⟨4268867, 5, [2, 7, 101, 3019]⟩,
  ⟨4365899, 2, [2, 2182949]⟩,
  ⟨4573787, 2, [2, 7, 383, 853]⟩,
  ⟨4656947, 2, [2, 7, 17, 17, 1151]⟩,
  ⟨4802461, 6, [2, 2, 3, 5, 13, 47, 131]⟩,
  ⟨4989599, 17, [2, 37, 67427]⟩,
  ⟨5336057, 3, [2, 2, 2, 11, 60637]⟩,
  ⟨5488537, 5, [2, 2, 2, 3, 23, 61, 163]⟩,
  ⟨5691827, 2, [2, 7, 406559]⟩,
  ⟨5821183, 5, [2, 3, 3, 19, 17021]⟩,
  ⟨6098383, 3, [2, 3, 3, 3, 31, 3643]⟩,
  ⟨6403303, 3, [2, 3, 3, 43, 8273]⟩,
  ⟨6860683, 2, [2, 3, 3, 113, 3373]⟩,
  ⟨6985439, 13, [2, 3492719]⟩,
  ⟨7114777, 5, [2, 2, 2, 3, 521, 569]⟩,
  ⟨7318067, 2, [2, 7, 522719]⟩,
  ⟨7761599, 17, [2, 13, 137, 2179]⟩,
  ⟨8004133, 2, [2, 2, 3, 3, 222337]⟩,
  ⟨8537759, 29, [2, 41, 104119]⟩,
  ⟨8731787, 2, [2, 7, 623699]⟩,
  ⟨9147587, 2, [2, 7, 29, 22531]⟩,
  ⟨9604979, 2, [2, 31, 37, 53, 79]⟩,
  ⟨9979183, 3, [2, 3, 3, 43, 12893]⟩,
  ⟨10672187, 2, [2, 7, 19, 53, 757]⟩,
  ⟨10977103, 3, [2, 3, 3, 97, 6287]⟩,
  ⟨11642387, 2, [2, 7, 831599]⟩,
  ⟨12196783, 6, [2, 3, 3, 13, 47, 1109]⟩,
  ⟨12806621, 3, [2, 2, 5, 599, 1069]⟩,
  ⟨13721381, 2, [2, 2, 5, 17, 40357]⟩,
  ⟨13970851, 2, [2, 3, 5, 5, 93139]⟩,
  ⟨14229581, 2, [2, 2, 5, 711479]⟩,
  ⟨16008287, 5, [2, 7, 41, 167, 167]⟩,
  ⟨17075501, 2, [2, 2, 5, 5, 5, 13, 37, 71]⟩,
  ⟨17463599, 29, [2, 179, 48781]⟩,
  ⟨18295183, 3, [2, 3, 3, 1016399]⟩,
  ⟨19209947, 2, [2, 7, 1372139]⟩,
  ⟨21344369, 3, [2, 2, 2, 2, 23, 31, 1871]⟩,
  ⟨21954227, 2, [2, 7, 1568159]⟩,
  ⟨23284799, 13, [2, 17, 61, 103, 109]⟩,
  ⟨24012427, 3, [2, 3, 263, 15217]⟩,
  ⟨25613227, 5, [2, 3, 3, 3, 474319]⟩,
  ⟨27442799, 13, [2, 67, 204797]⟩,
  ⟨28459199, 13, [2, 53, 383, 701]⟩,
  ⟨32016599, 17, [2, 23, 71, 9803]⟩,
  ⟨34927199, 13, [2, 17463599]⟩,
  ⟨36590399, 17, [2, 13, 1407323]⟩,
  ⟨38419907, 2, [2, 7, 2744279]⟩,
  ⟨42688777, 7, [2, 2, 2, 3, 13, 61, 2243]⟩,
  ⟨48024871, 6, [2, 3, 5, 29, 55201]⟩,
  ⟨51226529, 3, [2, 2, 2, 2, 2, 29, 55201]⟩,
  ⟨54885599, 13, [2, 27442799]⟩,
  ⟨64033171, 19, [2, 3, 5, 2134439]⟩,
  ⟨69854387, 2, [2, 7, 4989599]⟩,
  ⟨76839827, 5, [2, 7, 23, 127, 1879]⟩,
  ⟨85377577, 5, [2, 2, 2, 3, 173, 20563]⟩,
  ⟨96049781, 2, [2, 2, 5, 31, 37, 53, 79]⟩,
  ⟨109771187, 2, [2, 7, 31, 31, 41, 199]⟩,
  ⟨128066387, 2, [2, 7, 131, 69829]⟩,
  ⟨153679567, 5, [2, 3, 47, 544963]⟩,
  ⟨192099581, 2, [2, 2, 5, 9604979]⟩,
  ⟨256132769, 3, [2, 2, 2, 2, 2, 19, 43, 97, 101]⟩,
  ⟨384199187, 2, [2, 7, 27442799]⟩,
  ⟨768398383, 5, [2, 3, 3, 439, 97241]⟩]

private def certifiedValues13 : List ℕ := primality13.reverse.map (·.value)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem checkedPrimes13 : verifiedPrimeList primality13 = certifiedValues13 := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem valid13 : ValidWitnesses 13 [2, 3, 5, 7, 11] witnesses13 :=
  checkedWitnesses_sound (verified := certifiedValues13)
    (fun _ h => prime_of_mem_verified_prime_list (checkedPrimes13.symm ▸ h)) (by decide +kernel)

private theorem support_list_two : (Finset.range 2).filter Nat.Prime = ([] : List ℕ).toFinset := by
  decide +kernel
private theorem support_list_three : (Finset.range 3).filter Nat.Prime = [2].toFinset := by
  decide +kernel
private theorem support_list_five : (Finset.range 5).filter Nat.Prime = [2, 3].toFinset := by
  decide +kernel
private theorem support_list_seven : (Finset.range 7).filter Nat.Prime = [2, 3, 5].toFinset := by
  decide +kernel
private theorem support_list_eleven : (Finset.range 11).filter Nat.Prime = [2, 3, 5, 7].toFinset := by
  decide +kernel
private theorem support_list_thirteen : (Finset.range 13).filter Nat.Prime = [2, 3, 5, 7, 11].toFinset := by
  decide +kernel

/-- If the first missing prime is at most 13, a prime lies closer than its square. -/
theorem prime_near_hcn_of_least_missing_le_thirteen {m q : ℕ} (hm : IsHCN m)
    (hm2 : 2 ≤ m) (hq : q.Prime) (hq13 : q ≤ 13) (hqnd : ¬ q ∣ m)
    (hsmall : ∀ p : ℕ, p.Prime → p < q → p ∣ m) :
    ∃ p, p.Prime ∧ p ≤ m ∧ m - p < q ^ 2 := by
  have hs := prime_factors_eq_primes_below_of_least_missing hm hq hqnd hsmall
  have ht := hq.two_le
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
    interval_cases q <;> norm_num at hq <;> norm_num
  have aux {ps ws : List ℕ} (hp : ps.Nodup) (hps : (Finset.range q).filter Nat.Prime = ps.toFinset)
      (hv : ValidWitnesses q ps ws) : ∃ p, p.Prime ∧ p ≤ m ∧ m - p < q ^ 2 :=
    candidate_has_prime hv (highly_composite_mem_candidates hm hq hqnd hp (hs.trans hps)) hm2
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux (by decide) support_list_two valid2
  · exact aux (by decide) support_list_three valid3
  · exact aux (by decide) support_list_five valid5
  · exact aux (by decide) support_list_seven valid7
  · exact aux (by decide) support_list_eleven valid11
  · exact aux (by decide) support_list_thirteen valid13

/-- The A324385 claim holds whenever at least one prime at most 13 is missing. -/
theorem gap_not_composite_of_missing_prime_le_thirteen {m p : ℕ} (hm : IsHCN m)
    (hm2 : 2 ≤ m) (hp : p.Prime) (hp13 : p ≤ 13) (hpnd : ¬ p ∣ m) :
    m - prevPrime m ≤ 1 ∨ (m - prevPrime m).Prime := by
  let q := Nat.find (show ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m from ⟨p, hp, hpnd⟩)
  have hqSpec : q.Prime ∧ ¬ q ∣ m := Nat.find_spec (show ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m from ⟨p, hp, hpnd⟩)
  have hq13 : q ≤ 13 := (Nat.find_min' (show ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m from ⟨p, hp, hpnd⟩)
    (show p.Prime ∧ ¬ p ∣ m from ⟨hp, hpnd⟩)).trans hp13
  have hsmall (r : ℕ) (hr : r.Prime) (hlt : r < q) : r ∣ m := by
    by_contra hn
    exact (Nat.find_min (show ∃ s : ℕ, s.Prime ∧ ¬ s ∣ m from ⟨p, hp, hpnd⟩) hlt) ⟨hr, hn⟩
  obtain ⟨r, hr, hrm, hgap⟩ := prime_near_hcn_of_least_missing_le_thirteen hm hm2
    hqSpec.1 hq13 hqSpec.2 hsmall
  have hle : r ≤ prevPrime m :=
    le_csSup (show BddAbove {r : ℕ | r.Prime ∧ r ≤ m} from ⟨m, fun _ h => h.2⟩) ⟨hr, hrm⟩
  by_contra! hc
  obtain ⟨s, hs, _, hsSq, hlarge⟩ := composite_gap_lower_bound hm hm2 (by omega) hc.2
  have hqs : q ≤ s := by
    by_contra! hsq
    exact (not_lt_of_ge (le_refl s)) (hlarge s hs (hsmall s hs hsq))
  have hsBound := (Nat.pow_le_pow_left hqs 2).trans hsSq
  omega

/-- Any remaining counterexample is divisible by the first six primes. -/
theorem primorial_thirteen_dvd_of_composite_gap {m : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hg : 1 < m - prevPrime m) (hn : ¬ (m - prevPrime m).Prime) : 30030 ∣ m := by
  have hd (p : ℕ) (hp : p.Prime) (hp13 : p ≤ 13) : p ∣ m := by
    by_contra hb
    rcases gap_not_composite_of_missing_prime_le_thirteen hm hm2 hp hp13 hb with hl | hl
    · omega
    · exact hn hl
  have h2 : 2 ∣ m := hd 2 (by decide) (by decide)
  have h3 : 3 ∣ m := hd 3 (by decide) (by decide)
  have h5 : 5 ∣ m := hd 5 (by decide) (by decide)
  have h7 : 7 ∣ m := hd 7 (by decide) (by decide)
  have h11 : 11 ∣ m := hd 11 (by decide) (by decide)
  have h13 : 13 ∣ m := hd 13 (by decide) (by decide)
  have h6 : 6 ∣ m := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 : 30 ∣ m := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5
  have h210 : 210 ∣ m := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd h30 h7
  have h2310 : 2310 ∣ m := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd h210 h11
  exact (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd h2310 h13

private def witnesses17 : List ℕ := [
  30029, 390389, 330329, 4294259, 210209, 2732701, 2312293, 30059999, 150131, 1951949,
  1651621, 21471449, 1051027, 13663627, 11561531, 150300133, 90089, 1171133, 990989, 12882847,
  630613, 8198147, 6936907, 90180089, 450431, 5855833, 4954931, 64414349, 3153149, 40990933,
  34684619, 450900413, 270269, 3513491, 2972969, 38648593, 1891889, 24594551, 20810759, 270540269,
  1351327, 17567549, 14864827, 193243049, 9459421, 122972827, 104053933, 1352701349, 810809, 10540529,
  8918909, 115945813, 5675653, 73783691, 62432353, 811620793, 4054033, 52702633, 44594549, 579729149,
  28378331, 368918509, 312161833, 4058104003, 60041, 780733, 660659, 8588579, 420419, 5465459,
  4624603, 60120043, 300299, 3903899, 3303281, 42942883, 2102099, 27327299, 23123071, 300600299,
  180179, 2342309, 1981963, 25765739, 1261259, 16396363, 13873829, 180360161, 900869, 11711699,
  9909881, 128828677, 6306283, 81981883, 69369283, 901800877, 540539, 7026997, 5945909, 77297197,
  3783739, 49189139, 41621557, 541080511, 2702681, 35135083, 29729683, 386486077, 18918883, 245945699,
  208107871, 2705402629, 1621619, 21081043, 17837791, 231891629, 11351339, 147567419, 124864717, 1623241603,
  8108083, 105405283, 89189083, 1159458281, 56756699, 737837083, 624323683, 8116208077, 120103, 1561559,
  1321319, 17177143, 840839, 10930903, 9249221, 120240097, 600577, 7807783, 6606581, 85885799,
  4204169, 54654547, 46246181, 601200559, 360337, 4684661, 3963959, 51531451, 2522503, 32792729,
  27747703, 360720329, 1801781, 23423381, 19819799, 257657383, 12612571, 163963783, 138738569, 1803601799,
  1081079, 14054017, 11891833, 154594411, 7567537, 98378279, 83243143, 1082161007, 5405381, 70270183,
  59459399, 772972183, 37837799, 491891381, 416215799, 5410805381, 3243239, 42162119, 35675609, 463783303,
  22702657, 295134817, 249729463, 3246483199, 16216163, 210810583, 178378183, 2318916571, 113513383, 1475674157,
  1248647359, 16232416171, 240209, 3123091, 2642639, 34354289, 1681679, 21861839, 18498479, 240480223,
  1201183, 15615581, 13213159, 171771563, 8408399, 109309181, 92492383, 1202401181, 720703, 9369343,
  7927919, 103062943, 5045023, 65585519, 55495423, 721440673, 3603583, 46846771, 39639599, 515314781,
  25225177, 327927581, 277477183, 3607203559, 2162137, 28108063, 23783743, 309188863, 15135103, 196756529,
  166486319, 2164322143, 10810763, 140540399, 118918747, 1545944381, 75675581, 983782777, 832431599, 10821610783,
  6486479, 84324217, 71351279, 927566623, 45405341, 590269679, 499458941, 6492966479, 32432399, 421621177,
  356756399, 4637833199, 227026777, 2951348399, 2497294717, 32464832377, 480463, 6246239, 5285263, 68708609,
  3363343, 43723649, 36996937, 480960451, 2402383, 31231139, 26426377, 343543171, 16816783, 218618399,
  184984799, 2404802377, 1441439, 18738719, 15855839, 206125897, 10090063, 131171017, 110990849, 1442881393,
  7207181, 93693599, 79279171, 1030629581, 50450381, 655855199, 554954377, 7214407177, 4324303, 56216159,
  47567477, 618377729, 30270239, 393513119, 332972623, 4328644289, 21621577, 281080781, 237837583, 3091888777,
  151351177, 1967565583, 1664863199, 21643221583, 12972959, 168648437, 142702537, 1855133263, 90810703, 1180539359,
  998917889, 12985932943, 64864799, 843242359, 713512799, 9275666399, 454053571, 5902696783, 4994589581, 64929664771,
  960941, 12492479, 10570537, 137417279, 6726697, 87447359, 73993897, 961920907, 4804799, 62462381,
  52852777, 687086381, 33633577, 437236783, 369969599, 4809604783, 2882863, 37477417, 31711663, 412251823,
  20180141, 262342049, 221981743, 2885762863, 14414377, 187387169, 158558377, 2061259169, 100900799, 1311710383,
  1109908799, 14428814383, 8648557, 112432297, 95134979, 1236755503, 60540457, 787026211, 665945279, 8657288623,
  43243181, 562161581, 475675183, 6183777553, 302702381, 3935131199, 3329726377, 43286443183, 25945919, 337296959,
  285405101, 3710266559, 181621423, 2361078691, 1997835751, 25971865867, 129729563, 1686484799, 1427025599, 18551332783,
  908107159, 11805393583, 9989179181, 129859329571, 1921919, 24984941, 21141103, 274834559, 13453397, 174894673,
  147987809, 1923841919, 9609583, 124924781, 105705553, 1374172759, 67267171, 874473599, 739939171, 9619209583,
  5765731, 74954857, 63423343, 824503649, 40360319, 524684159, 443963491, 5771525743, 28828799, 374774383,
  317116781, 4122518371, 201801583, 2623420729, 2219817599, 28857628777, 17297263, 224864621, 190270061, 2473511009,
  121080959, 1574052461, 1331890537, 17314577263, 86486399, 1124323183, 951350383, 12367555177, 605404777, 7870262399,
  6659452781, 86572886381, 51891811, 674593837, 570810239, 7420533119, 363242879, 4722157421, 3995671663, 51943731839,
  259459153, 3372969583, 2854051127, 37102665547, 1816214399, 23610787177, 19978358327, 259718659183, 3843823, 49969903,
  42282199, 549669119, 26906879, 349789439, 295975663, 3847683803, 19219177, 249849577, 211411153, 2748345583,
  134534381, 1748947177, 1479878371, 19238419199, 11531519, 149909741, 126846703, 1649007337, 80720623, 1049368319,
  887927011, 11543051441, 57657583, 749548769, 634233599, 8245036781, 403603183, 5246841599, 4439635199, 57715257571,
  34594559, 449729263, 380540141, 4947022061, 242161903, 3148104959, 2663781103, 34629154537, 172972783, 2248646381,
  1902700777, 24735110359, 1210809559, 15740524763, 13318905599, 173145772783, 103783679, 1349187839, 1141620443, 14841066199,
  726485743, 9444314879, 7991343329, 103887463663, 518918381, 6745939183, 5708102377, 74205331153, 3632428781, 47221574381,
  39956716799, 519437318381]

set_option maxRecDepth 10000 in
private def primality17 : List PrimeCertificate := [
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨1171, 2, [2, 3, 3, 5, 13]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨1217, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1237, 2, [2, 2, 3, 103]⟩,
  ⟨1249, 7, [2, 2, 2, 2, 2, 3, 13]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨1429, 6, [2, 2, 3, 7, 17]⟩,
  ⟨1447, 3, [2, 3, 241]⟩,
  ⟨1453, 2, [2, 2, 3, 11, 11]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨1483, 2, [2, 3, 13, 19]⟩,
  ⟨1487, 5, [2, 743]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1619, 2, [2, 809]⟩,
  ⟨1627, 3, [2, 3, 271]⟩,
  ⟨1663, 3, [2, 3, 277]⟩,
  ⟨1697, 3, [2, 2, 2, 2, 2, 53]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1741, 2, [2, 2, 3, 5, 29]⟩,
  ⟨1747, 2, [2, 3, 3, 97]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨1847, 5, [2, 13, 71]⟩,
  ⟨1861, 2, [2, 2, 3, 5, 31]⟩,
  ⟨1867, 2, [2, 3, 311]⟩,
  ⟨1871, 14, [2, 5, 11, 17]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨1907, 2, [2, 953]⟩,
  ⟨1931, 2, [2, 5, 193]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨1973, 2, [2, 2, 17, 29]⟩,
  ⟨1999, 3, [2, 3, 3, 3, 37]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨2039, 7, [2, 1019]⟩,
  ⟨2081, 3, [2, 2, 2, 2, 2, 5, 13]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨2089, 7, [2, 2, 2, 3, 3, 29]⟩,
  ⟨2141, 2, [2, 2, 5, 107]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨2267, 2, [2, 11, 103]⟩,
  ⟨2281, 7, [2, 2, 2, 3, 5, 19]⟩,
  ⟨2287, 19, [2, 3, 3, 127]⟩,
  ⟨2333, 2, [2, 2, 11, 53]⟩,
  ⟨2341, 7, [2, 2, 3, 3, 5, 13]⟩,
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨2357, 2, [2, 2, 19, 31]⟩,
  ⟨2377, 5, [2, 2, 2, 3, 3, 3, 11]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨2549, 2, [2, 2, 7, 7, 13]⟩,
  ⟨2551, 6, [2, 3, 5, 5, 17]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨2591, 7, [2, 5, 7, 37]⟩,
  ⟨2609, 3, [2, 2, 2, 2, 163]⟩,
  ⟨2617, 5, [2, 2, 2, 3, 109]⟩,
  ⟨2671, 7, [2, 3, 5, 89]⟩,
  ⟨2711, 7, [2, 5, 271]⟩,
  ⟨2729, 3, [2, 2, 2, 11, 31]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨2749, 6, [2, 2, 3, 229]⟩,
  ⟨2753, 3, [2, 2, 2, 2, 2, 2, 43]⟩,
  ⟨2777, 3, [2, 2, 2, 347]⟩,
  ⟨2801, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨2953, 13, [2, 2, 2, 3, 3, 41]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨3011, 2, [2, 5, 7, 43]⟩,
  ⟨3023, 5, [2, 1511]⟩,
  ⟨3037, 2, [2, 2, 3, 11, 23]⟩,
  ⟨3041, 3, [2, 2, 2, 2, 2, 5, 19]⟩,
  ⟨3089, 3, [2, 2, 2, 2, 193]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨3203, 2, [2, 1601]⟩,
  ⟨3301, 6, [2, 2, 3, 5, 5, 11]⟩,
  ⟨3313, 10, [2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨3319, 6, [2, 3, 7, 79]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨3329, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13]⟩,
  ⟨3389, 3, [2, 2, 7, 11, 11]⟩,
  ⟨3449, 3, [2, 2, 2, 431]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨3517, 2, [2, 2, 3, 293]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3697, 5, [2, 2, 2, 2, 3, 7, 11]⟩,
  ⟨3761, 3, [2, 2, 2, 2, 5, 47]⟩,
  ⟨3851, 2, [2, 5, 5, 7, 11]⟩,
  ⟨3863, 5, [2, 1931]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨4003, 2, [2, 3, 23, 29]⟩,
  ⟨4027, 3, [2, 3, 11, 61]⟩,
  ⟨4057, 5, [2, 2, 2, 3, 13, 13]⟩,
  ⟨4073, 3, [2, 2, 2, 509]⟩,
  ⟨4079, 11, [2, 2039]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4157, 2, [2, 2, 1039]⟩,
  ⟨4217, 3, [2, 2, 2, 17, 31]⟩,
  ⟨4253, 2, [2, 2, 1063]⟩,
  ⟨4261, 2, [2, 2, 3, 5, 71]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨4373, 2, [2, 2, 1093]⟩,
  ⟨4441, 21, [2, 2, 2, 3, 5, 37]⟩,
  ⟨4549, 6, [2, 2, 3, 379]⟩,
  ⟨4639, 3, [2, 3, 773]⟩,
  ⟨4663, 3, [2, 3, 3, 7, 37]⟩,
  ⟨4813, 2, [2, 2, 3, 401]⟩,
  ⟨5021, 3, [2, 2, 5, 251]⟩,
  ⟨5059, 2, [2, 3, 3, 281]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5197, 7, [2, 2, 3, 433]⟩,
  ⟨5309, 2, [2, 2, 1327]⟩,
  ⟨5333, 2, [2, 2, 31, 43]⟩,
  ⟨5483, 2, [2, 2741]⟩,
  ⟨5639, 7, [2, 2819]⟩,
  ⟨5651, 2, [2, 5, 5, 113]⟩,
  ⟨5741, 2, [2, 2, 5, 7, 41]⟩,
  ⟨5839, 6, [2, 3, 7, 139]⟩,
  ⟨5849, 3, [2, 2, 2, 17, 43]⟩,
  ⟨5953, 7, [2, 2, 2, 2, 2, 2, 3, 31]⟩,
  ⟨6029, 2, [2, 2, 11, 137]⟩,
  ⟨6053, 2, [2, 2, 17, 89]⟩,
  ⟨6121, 7, [2, 2, 2, 3, 3, 5, 17]⟩,
  ⟨6217, 5, [2, 2, 2, 3, 7, 37]⟩,
  ⟨6301, 10, [2, 2, 3, 3, 5, 5, 7]⟩,
  ⟨6551, 17, [2, 5, 5, 131]⟩,
  ⟨6569, 3, [2, 2, 2, 821]⟩,
  ⟨6619, 2, [2, 3, 1103]⟩,
  ⟨6653, 2, [2, 2, 1663]⟩,
  ⟨6673, 5, [2, 2, 2, 2, 3, 139]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨6857, 3, [2, 2, 2, 857]⟩,
  ⟨6911, 7, [2, 5, 691]⟩,
  ⟨6947, 2, [2, 23, 151]⟩,
  ⟨6949, 2, [2, 2, 3, 3, 193]⟩,
  ⟨7159, 3, [2, 3, 1193]⟩,
  ⟨7219, 2, [2, 3, 3, 401]⟩,
  ⟨7229, 2, [2, 2, 13, 139]⟩,
  ⟨7297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7487, 5, [2, 19, 197]⟩,
  ⟨7507, 2, [2, 3, 3, 3, 139]⟩,
  ⟨7523, 2, [2, 3761]⟩,
  ⟨7583, 5, [2, 17, 223]⟩,
  ⟨7589, 2, [2, 2, 7, 271]⟩,
  ⟨7621, 2, [2, 2, 3, 5, 127]⟩,
  ⟨7687, 6, [2, 3, 3, 7, 61]⟩,
  ⟨7727, 5, [2, 3863]⟩,
  ⟨7753, 10, [2, 2, 2, 3, 17, 19]⟩,
  ⟨7841, 12, [2, 2, 2, 2, 2, 5, 7, 7]⟩,
  ⟨8087, 5, [2, 13, 311]⟩,
  ⟨8243, 2, [2, 13, 317]⟩,
  ⟨8543, 5, [2, 4271]⟩,
  ⟨8563, 2, [2, 3, 1427]⟩,
  ⟨8689, 13, [2, 2, 2, 2, 3, 181]⟩,
  ⟨8971, 2, [2, 3, 5, 13, 23]⟩,
  ⟨9059, 2, [2, 7, 647]⟩,
  ⟨9109, 10, [2, 2, 3, 3, 11, 23]⟩,
  ⟨9221, 2, [2, 2, 5, 461]⟩,
  ⟨9227, 2, [2, 7, 659]⟩,
  ⟨9371, 2, [2, 5, 937]⟩,
  ⟨9419, 2, [2, 17, 277]⟩,
  ⟨9421, 2, [2, 2, 3, 5, 157]⟩,
  ⟨9437, 2, [2, 2, 7, 337]⟩,
  ⟨9479, 7, [2, 7, 677]⟩,
  ⟨9679, 3, [2, 3, 1613]⟩,
  ⟨9781, 6, [2, 2, 3, 5, 163]⟩,
  ⟨9901, 2, [2, 2, 3, 3, 5, 5, 11]⟩,
  ⟨9967, 3, [2, 3, 11, 151]⟩,
  ⟨9973, 11, [2, 2, 3, 3, 277]⟩,
  ⟨10009, 11, [2, 2, 2, 3, 3, 139]⟩,
  ⟨10289, 3, [2, 2, 2, 2, 643]⟩,
  ⟨10337, 3, [2, 2, 2, 2, 2, 17, 19]⟩,
  ⟨10973, 2, [2, 2, 13, 211]⟩,
  ⟨11261, 2, [2, 2, 5, 563]⟩,
  ⟨11621, 2, [2, 2, 5, 7, 83]⟩,
  ⟨11701, 6, [2, 2, 3, 3, 5, 5, 13]⟩,
  ⟨11779, 2, [2, 3, 13, 151]⟩,
  ⟨12011, 2, [2, 5, 1201]⟩,
  ⟨12401, 3, [2, 2, 2, 2, 5, 5, 31]⟩,
  ⟨12611, 2, [2, 5, 13, 97]⟩,
  ⟨12713, 3, [2, 2, 2, 7, 227]⟩,
  ⟨12893, 3, [2, 2, 11, 293]⟩,
  ⟨12923, 2, [2, 7, 13, 71]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
  ⟨13103, 5, [2, 6551]⟩,
  ⟨13109, 2, [2, 2, 29, 113]⟩,
  ⟨13627, 2, [2, 3, 3, 757]⟩,
  ⟨13679, 7, [2, 7, 977]⟩,
  ⟨13763, 2, [2, 7, 983]⟩,
  ⟨13907, 2, [2, 17, 409]⟩,
  ⟨14411, 2, [2, 5, 11, 131]⟩,
  ⟨14783, 5, [2, 19, 389]⟩,
  ⟨15013, 2, [2, 2, 3, 3, 3, 139]⟩,
  ⟨15359, 11, [2, 7, 1097]⟩,
  ⟨15527, 5, [2, 7, 1109]⟩,
  ⟨15787, 2, [2, 3, 3, 877]⟩,
  ⟨15959, 11, [2, 79, 101]⟩,
  ⟨16067, 2, [2, 29, 277]⟩,
  ⟨16411, 3, [2, 3, 5, 547]⟩,
  ⟨16487, 5, [2, 8243]⟩,
  ⟨17159, 7, [2, 23, 373]⟩,
  ⟨17351, 11, [2, 5, 5, 347]⟩,
  ⟨17417, 3, [2, 2, 2, 7, 311]⟩,
  ⟨18493, 2, [2, 2, 3, 23, 67]⟩,
  ⟨18743, 5, [2, 9371]⟩,
  ⟨19207, 5, [2, 3, 3, 11, 97]⟩,
  ⟨19219, 2, [2, 3, 3203]⟩,
  ⟨19559, 13, [2, 7, 11, 127]⟩,
  ⟨19759, 3, [2, 3, 37, 89]⟩,
  ⟨20021, 3, [2, 2, 5, 7, 11, 13]⟩,
  ⟨20107, 2, [2, 3, 3, 1117]⟩,
  ⟨20353, 5, [2, 2, 2, 2, 2, 2, 2, 3, 53]⟩,
  ⟨20393, 3, [2, 2, 2, 2549]⟩,
  ⟨22303, 6, [2, 3, 3, 3, 7, 59]⟩,
  ⟨22469, 2, [2, 2, 41, 137]⟩,
  ⟨23173, 5, [2, 2, 3, 1931]⟩,
  ⟨23689, 11, [2, 2, 2, 3, 3, 7, 47]⟩,
  ⟨24181, 17, [2, 2, 3, 5, 13, 31]⟩,
  ⟨24443, 2, [2, 11, 11, 101]⟩,
  ⟨24767, 5, [2, 7, 29, 61]⟩,
  ⟨25303, 3, [2, 3, 4217]⟩,
  ⟨25763, 5, [2, 11, 1171]⟩,
  ⟨25889, 3, [2, 2, 2, 2, 2, 809]⟩,
  ⟨25981, 11, [2, 2, 3, 5, 433]⟩,
  ⟨26113, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
  ⟨26497, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨26693, 2, [2, 2, 6673]⟩,
  ⟨27179, 2, [2, 107, 127]⟩,
  ⟨27437, 2, [2, 2, 19, 19, 19]⟩,
  ⟨27527, 5, [2, 13763]⟩,
  ⟨28111, 3, [2, 3, 5, 937]⟩,
  ⟨28439, 11, [2, 59, 241]⟩,
  ⟨28547, 2, [2, 7, 2039]⟩,
  ⟨29567, 5, [2, 14783]⟩,
  ⟨29581, 10, [2, 2, 3, 5, 17, 29]⟩,
  ⟨30029, 2, [2, 2, 7507]⟩,
  ⟨30809, 3, [2, 2, 2, 3851]⟩,
  ⟨31013, 2, [2, 2, 7753]⟩,
  ⟨31223, 5, [2, 67, 233]⟩,
  ⟨31391, 31, [2, 5, 43, 73]⟩,
  ⟨31699, 2, [2, 3, 3, 3, 587]⟩,
  ⟨32401, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨33191, 7, [2, 5, 3319]⟩,
  ⟨34897, 5, [2, 2, 2, 2, 3, 727]⟩,
  ⟨35533, 2, [2, 2, 3, 3, 3, 7, 47]⟩,
  ⟨36277, 2, [2, 2, 3, 3023]⟩,
  ⟨36319, 6, [2, 3, 6053]⟩,
  ⟨36599, 19, [2, 29, 631]⟩,
  ⟨37423, 6, [2, 3, 3, 3, 3, 3, 7, 11]⟩,
  ⟨38299, 2, [2, 3, 13, 491]⟩,
  ⟨38557, 2, [2, 2, 3, 3, 3, 3, 7, 17]⟩,
  ⟨39301, 7, [2, 2, 3, 5, 5, 131]⟩,
  ⟨40039, 6, [2, 3, 6673]⟩,
  ⟨40787, 2, [2, 20393]⟩,
  ⟨40927, 3, [2, 3, 19, 359]⟩,
  ⟨42409, 14, [2, 2, 2, 3, 3, 19, 31]⟩,
  ⟨42979, 3, [2, 3, 13, 19, 29]⟩,
  ⟨44507, 2, [2, 7, 11, 17, 17]⟩,
  ⟨45319, 3, [2, 3, 7, 13, 83]⟩,
  ⟨46327, 3, [2, 3, 7, 1103]⟩,
  ⟨46337, 3, [2, 2, 2, 2, 2, 2, 2, 2, 181]⟩,
  ⟨47441, 3, [2, 2, 2, 2, 5, 593]⟩,
  ⟨47939, 2, [2, 11, 2179]⟩,
  ⟨48523, 3, [2, 3, 8087]⟩,
  ⟨49627, 3, [2, 3, 3, 3, 919]⟩,
  ⟨50857, 19, [2, 2, 2, 3, 13, 163]⟩,
  ⟨51349, 10, [2, 2, 3, 11, 389]⟩,
  ⟨51971, 2, [2, 5, 5197]⟩,
  ⟨52369, 13, [2, 2, 2, 2, 3, 1091]⟩,
  ⟨52433, 3, [2, 2, 2, 2, 29, 113]⟩,
  ⟨53279, 7, [2, 17, 1567]⟩,
  ⟨54469, 2, [2, 2, 3, 3, 17, 89]⟩,
  ⟨55711, 3, [2, 3, 3, 5, 619]⟩,
  ⟨56527, 3, [2, 3, 9421]⟩,
  ⟨58537, 7, [2, 2, 2, 3, 3, 3, 271]⟩,
  ⟨59407, 3, [2, 3, 9901]⟩,
  ⟨60041, 3, [2, 2, 2, 5, 19, 79]⟩,
  ⟨60611, 10, [2, 5, 11, 19, 29]⟩,
  ⟨62417, 3, [2, 2, 2, 2, 47, 83]⟩,
  ⟨63689, 3, [2, 2, 2, 19, 419]⟩,
  ⟨65699, 2, [2, 107, 307]⟩,
  ⟨65839, 3, [2, 3, 10973]⟩,
  ⟨66733, 2, [2, 2, 3, 67, 83]⟩,
  ⟨67567, 3, [2, 3, 11261]⟩,
  ⟨69191, 11, [2, 5, 11, 17, 37]⟩,
  ⟨70321, 7, [2, 2, 2, 2, 3, 5, 293]⟩,
  ⟨71437, 2, [2, 2, 3, 5953]⟩,
  ⟨77167, 21, [2, 3, 3, 3, 1429]⟩,
  ⟨79939, 3, [2, 3, 3, 4441]⟩,
  ⟨80077, 2, [2, 2, 3, 6673]⟩,
  ⟨81331, 12, [2, 3, 5, 2711]⟩,
  ⟨83077, 14, [2, 2, 3, 7, 23, 43]⟩,
  ⟨88729, 17, [2, 2, 2, 3, 3697]⟩,
  ⟨89189, 2, [2, 2, 11, 2027]⟩,
  ⟨90089, 3, [2, 2, 2, 11261]⟩,
  ⟨91079, 7, [2, 13, 31, 113]⟩,
  ⟨91453, 6, [2, 2, 3, 7621]⟩,
  ⟨92083, 2, [2, 3, 103, 149]⟩,
  ⟨94573, 2, [2, 2, 3, 3, 37, 71]⟩,
  ⟨97171, 10, [2, 3, 5, 41, 79]⟩,
  ⟨98251, 2, [2, 3, 5, 5, 5, 131]⟩,
  ⟨104491, 3, [2, 3, 3, 3, 3, 3, 5, 43]⟩,
  ⟨110161, 22, [2, 2, 2, 2, 3, 3, 3, 3, 5, 17]⟩,
  ⟨120103, 3, [2, 3, 37, 541]⟩,
  ⟨120121, 29, [2, 2, 2, 3, 5, 7, 11, 13]⟩,
  ⟨120293, 2, [2, 2, 17, 29, 61]⟩,
  ⟨123191, 23, [2, 5, 97, 127]⟩,
  ⟨125669, 2, [2, 2, 89, 353]⟩,
  ⟨127373, 2, [2, 2, 7, 4549]⟩,
  ⟨128461, 10, [2, 2, 3, 5, 2141]⟩,
  ⟨129581, 2, [2, 2, 5, 11, 19, 31]⟩,
  ⟨130241, 3, [2, 2, 2, 2, 2, 2, 5, 11, 37]⟩,
  ⟨131381, 2, [2, 2, 5, 6569]⟩,
  ⟨131839, 3, [2, 3, 7, 43, 73]⟩,
  ⟨133993, 5, [2, 2, 2, 3, 3, 1861]⟩,
  ⟨139787, 2, [2, 37, 1889]⟩,
  ⟨140989, 2, [2, 2, 3, 31, 379]⟩,
  ⟨144887, 5, [2, 7, 79, 131]⟩,
  ⟨147937, 5, [2, 2, 2, 2, 2, 3, 23, 67]⟩,
  ⟨150131, 2, [2, 5, 15013]⟩,
  ⟨152879, 11, [2, 11, 6949]⟩,
  ⟨159403, 5, [2, 3, 31, 857]⟩,
  ⟨159569, 3, [2, 2, 2, 2, 9973]⟩,
  ⟨160159, 3, [2, 3, 26693]⟩,
  ⟨168083, 2, [2, 31, 2711]⟩,
  ⟨180179, 2, [2, 90089]⟩,
  ⟨181717, 6, [2, 2, 3, 19, 797]⟩,
  ⟨182159, 19, [2, 91079]⟩,
  ⟨184309, 7, [2, 2, 3, 15359]⟩,
  ⟨187217, 3, [2, 2, 2, 2, 11701]⟩,
  ⟨192191, 17, [2, 5, 19219]⟩,
  ⟨195751, 3, [2, 3, 3, 3, 5, 5, 5, 29]⟩,
  ⟨203429, 2, [2, 2, 50857]⟩,
  ⟨210209, 3, [2, 2, 2, 2, 2, 6569]⟩,
  ⟨211927, 3, [2, 3, 11, 13, 13, 19]⟩,
  ⟨216779, 2, [2, 283, 383]⟩,
  ⟨225079, 3, [2, 3, 7, 23, 233]⟩,
  ⟨225217, 5, [2, 2, 2, 2, 2, 2, 3, 3, 17, 23]⟩,
  ⟨225221, 2, [2, 2, 5, 11261]⟩,
  ⟨226697, 3, [2, 2, 2, 43, 659]⟩,
  ⟨234653, 2, [2, 2, 11, 5333]⟩,
  ⟨237277, 5, [2, 2, 3, 3, 3, 13, 13, 13]⟩,
  ⟨240209, 3, [2, 2, 2, 2, 15013]⟩,
  ⟨240587, 2, [2, 120293]⟩,
  ⟨242603, 2, [2, 101, 1201]⟩,
  ⟨243073, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 211]⟩,
  ⟨243401, 3, [2, 2, 2, 5, 5, 1217]⟩,
  ⟨250853, 2, [2, 2, 7, 17, 17, 31]⟩,
  ⟨254827, 3, [2, 3, 3, 3, 3, 11, 11, 13]⟩,
  ⟨259163, 2, [2, 129581]⟩,
  ⟨266933, 2, [2, 2, 66733]⟩,
  ⟨270269, 2, [2, 2, 67567]⟩,
  ⟨271499, 2, [2, 29, 31, 151]⟩,
  ⟨278237, 2, [2, 2, 7, 19, 523]⟩,
  ⟨284659, 2, [2, 3, 11, 19, 227]⟩,
  ⟨296767, 6, [2, 3, 3, 16487]⟩,
  ⟨300299, 2, [2, 53, 2833]⟩,
  ⟨300851, 2, [2, 5, 5, 11, 547]⟩,
  ⟨305759, 11, [2, 152879]⟩,
  ⟨314599, 3, [2, 3, 52433]⟩,
  ⟨330329, 3, [2, 2, 2, 157, 263]⟩,
  ⟨341017, 7, [2, 2, 2, 3, 13, 1093]⟩,
  ⟨343543, 3, [2, 3, 31, 1847]⟩,
  ⟨356443, 3, [2, 3, 59407]⟩,
  ⟨360337, 5, [2, 2, 2, 2, 3, 7507]⟩,
  ⟨367033, 5, [2, 2, 2, 3, 41, 373]⟩,
  ⟨390389, 2, [2, 2, 17, 5741]⟩,
  ⟨420419, 2, [2, 210209]⟩,
  ⟨440911, 6, [2, 3, 3, 3, 5, 23, 71]⟩,
  ⟨450431, 11, [2, 5, 31, 1453]⟩,
  ⟨454079, 13, [2, 89, 2551]⟩,
  ⟨462109, 2, [2, 2, 3, 97, 397]⟩,
  ⟨480463, 3, [2, 3, 80077]⟩,
  ⟨489901, 2, [2, 2, 3, 5, 5, 23, 71]⟩,
  ⟨495151, 3, [2, 3, 5, 5, 3301]⟩,
  ⟨495323, 2, [2, 167, 1483]⟩,
  ⟨501131, 2, [2, 5, 7, 7159]⟩,
  ⟨517507, 2, [2, 3, 11, 7841]⟩,
  ⟨540539, 2, [2, 270269]⟩,
  ⟨578077, 2, [2, 2, 3, 67, 719]⟩,
  ⟨585577, 7, [2, 2, 2, 3, 3, 3, 2711]⟩,
  ⟨591749, 2, [2, 2, 147937]⟩,
  ⟨600577, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 23]⟩,
  ⟨626713, 7, [2, 2, 2, 3, 26113]⟩,
  ⟨630613, 2, [2, 2, 3, 3, 3, 5839]⟩,
  ⟨658783, 5, [2, 3, 3, 36599]⟩,
  ⟨660659, 2, [2, 330329]⟩,
  ⟨710569, 7, [2, 2, 2, 3, 3, 71, 139]⟩,
  ⟨714227, 2, [2, 181, 1973]⟩,
  ⟨720703, 5, [2, 3, 3, 40039]⟩,
  ⟨731981, 7, [2, 2, 5, 36599]⟩,
  ⟨765319, 6, [2, 3, 229, 557]⟩,
  ⟨770767, 3, [2, 3, 128461]⟩,
  ⟨777247, 3, [2, 3, 281, 461]⟩,
  ⟨780733, 2, [2, 2, 3, 3, 3, 7229]⟩,
  ⟨788287, 5, [2, 3, 131381]⟩,
  ⟨810809, 3, [2, 2, 2, 43, 2357]⟩,
  ⟨840839, 37, [2, 420419]⟩,
  ⟨900869, 2, [2, 2, 225217]⟩,
  ⟨910909, 6, [2, 2, 3, 3, 25303]⟩,
  ⟨960941, 2, [2, 2, 5, 23, 2089]⟩,
  ⟨990989, 2, [2, 2, 29, 8543]⟩,
  ⟨1009007, 10, [2, 73, 6911]⟩,
  ⟨1027693, 6, [2, 2, 3, 3, 28547]⟩,
  ⟨1051027, 2, [2, 3, 59, 2969]⟩,
  ⟨1081079, 19, [2, 540539]⟩,
  ⟨1082161, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5, 167]⟩,
  ⟨1129133, 2, [2, 2, 19, 83, 179]⟩,
  ⟨1135133, 2, [2, 2, 163, 1741]⟩,
  ⟨1138637, 2, [2, 2, 284659]⟩,
  ⟨1156151, 19, [2, 5, 5, 19, 1217]⟩,
  ⟨1156711, 12, [2, 3, 5, 38557]⟩,
  ⟨1171133, 2, [2, 2, 113, 2591]⟩,
  ⟨1201183, 3, [2, 3, 107, 1871]⟩,
  ⟨1207769, 3, [2, 2, 2, 223, 677]⟩,
  ⟨1225643, 2, [2, 11, 55711]⟩,
  ⟨1249247, 5, [2, 223, 2801]⟩,
  ⟨1261259, 2, [2, 19, 33191]⟩,
  ⟨1301297, 3, [2, 2, 2, 2, 81331]⟩,
  ⟨1321319, 17, [2, 660659]⟩,
  ⟨1343743, 3, [2, 3, 281, 797]⟩,
  ⟨1351327, 5, [2, 3, 225221]⟩,
  ⟨1377847, 3, [2, 3, 3, 41, 1867]⟩,
  ⟨1396517, 2, [2, 2, 11, 17, 1867]⟩,
  ⟨1413481, 7, [2, 2, 2, 3, 5, 11779]⟩,
  ⟨1441439, 19, [2, 31, 67, 347]⟩,
  ⟨1443523, 7, [2, 3, 240587]⟩,
  ⟨1450861, 7, [2, 2, 3, 5, 24181]⟩,
  ⟨1541539, 2, [2, 3, 3, 3, 28547]⟩,
  ⟨1561559, 17, [2, 107, 7297]⟩,
  ⟨1564721, 3, [2, 2, 2, 2, 5, 19559]⟩,
  ⟨1591267, 2, [2, 3, 113, 2347]⟩,
  ⟨1594031, 19, [2, 5, 159403]⟩,
  ⟨1621619, 2, [2, 810809]⟩,
  ⟨1651621, 10, [2, 2, 3, 5, 27527]⟩,
  ⟨1681679, 17, [2, 840839]⟩,
  ⟨1704929, 3, [2, 2, 2, 2, 2, 53279]⟩,
  ⟨1729727, 5, [2, 101, 8563]⟩,
  ⟨1801781, 2, [2, 2, 5, 90089]⟩,
  ⟨1891889, 6, [2, 2, 2, 2, 23, 53, 97]⟩,
  ⟨1921919, 23, [2, 17, 56527]⟩,
  ⟨1951949, 2, [2, 2, 89, 5483]⟩,
  ⟨1981963, 5, [2, 3, 3, 3, 17, 17, 127]⟩,
  ⟨2021471, 7, [2, 5, 11, 17, 23, 47]⟩,
  ⟨2029369, 14, [2, 2, 2, 3, 11, 7687]⟩,
  ⟨2102099, 2, [2, 43, 24443]⟩,
  ⟨2162137, 5, [2, 2, 2, 3, 90089]⟩,
  ⟨2178263, 5, [2, 47, 23173]⟩,
  ⟨2220311, 11, [2, 5, 239, 929]⟩,
  ⟨2270267, 2, [2, 1135133]⟩,
  ⟨2312293, 6, [2, 2, 3, 233, 827]⟩,
  ⟨2338291, 2, [2, 3, 3, 5, 25981]⟩,
  ⟨2342309, 2, [2, 2, 585577]⟩,
  ⟨2402383, 3, [2, 3, 367, 1091]⟩,
  ⟨2465621, 2, [2, 2, 5, 43, 47, 61]⟩,
  ⟨2477471, 17, [2, 5, 29, 8543]⟩,
  ⟨2512369, 17, [2, 2, 2, 2, 3, 3, 73, 239]⟩,
  ⟨2522503, 3, [2, 3, 3, 3, 3, 23, 677]⟩,
  ⟨2545363, 2, [2, 3, 3, 41, 3449]⟩,
  ⟨2642639, 17, [2, 1321319]⟩,
  ⟨2702681, 3, [2, 2, 2, 5, 67567]⟩,
  ⟨2732701, 2, [2, 2, 3, 5, 5, 9109]⟩,
  ⟨2802797, 2, [2, 2, 71, 71, 139]⟩,
  ⟨2882863, 3, [2, 3, 3, 160159]⟩,
  ⟨2972969, 3, [2, 2, 2, 19, 19559]⟩,
  ⟨3123091, 2, [2, 3, 3, 3, 5, 43, 269]⟩,
  ⟨3153149, 2, [2, 2, 788287]⟩,
  ⟨3243239, 23, [2, 1621619]⟩,
  ⟨3303281, 3, [2, 2, 2, 2, 5, 157, 263]⟩,
  ⟨3331093, 2, [2, 2, 3, 89, 3119]⟩,
  ⟨3363343, 3, [2, 3, 19, 163, 181]⟩,
  ⟨3410171, 2, [2, 5, 341017]⟩,
  ⟨3468463, 6, [2, 3, 578077]⟩,
  ⟨3513491, 2, [2, 5, 73, 4813]⟩,
  ⟨3523519, 6, [2, 3, 3, 195751]⟩,
  ⟨3603583, 3, [2, 3, 3, 3, 66733]⟩,
  ⟨3643639, 15, [2, 3, 79, 7687]⟩,
  ⟨3783739, 2, [2, 3, 7, 90089]⟩,
  ⟨3832919, 17, [2, 1097, 1747]⟩,
  ⟨3843823, 5, [2, 3, 337, 1901]⟩,
  ⟨3903899, 2, [2, 1951949]⟩,
  ⟨3955267, 2, [2, 3, 3, 7, 31391]⟩,
  ⟨3963959, 23, [2, 17, 23, 37, 137]⟩,
  ⟨4042943, 5, [2, 2021471]⟩,
  ⟨4044517, 14, [2, 2, 3, 7, 89, 541]⟩,
  ⟨4054033, 5, [2, 2, 2, 2, 3, 3, 47, 599]⟩,
  ⟨4146211, 2, [2, 3, 3, 5, 23, 2003]⟩,
  ⟨4204169, 3, [2, 2, 2, 17, 19, 1627]⟩,
  ⟨4294259, 2, [2, 41, 52369]⟩,
  ⟨4324303, 3, [2, 3, 3, 79, 3041]⟩,
  ⟨4335577, 5, [2, 2, 2, 3, 7, 131, 197]⟩,
  ⟨4335581, 2, [2, 2, 5, 216779]⟩,
  ⟨4391887, 3, [2, 3, 731981]⟩,
  ⟨4459451, 2, [2, 5, 5, 89189]⟩,
  ⟨4624603, 2, [2, 3, 770767]⟩,
  ⟨4684661, 2, [2, 2, 5, 29, 41, 197]⟩,
  ⟨4771433, 3, [2, 2, 2, 19, 31391]⟩,
  ⟨4804799, 29, [2, 97, 24767]⟩,
  ⟨4945609, 17, [2, 2, 2, 3, 3, 149, 461]⟩,
  ⟨4954931, 6, [2, 5, 641, 773]⟩,
  ⟨5045023, 5, [2, 3, 3, 17, 16487]⟩,
  ⟨5285263, 3, [2, 3, 23, 38299]⟩,
  ⟨5374861, 2, [2, 2, 3, 5, 29, 3089]⟩,
  ⟨5405381, 3, [2, 2, 5, 270269]⟩,
  ⟨5465459, 2, [2, 67, 40787]⟩,
  ⟨5675653, 2, [2, 2, 3, 3, 37, 4261]⟩,
  ⟨5765731, 3, [2, 3, 5, 192191]⟩,
  ⟨5855833, 19, [2, 2, 2, 3, 3, 81331]⟩,
  ⟨5945909, 2, [2, 2, 769, 1933]⟩,
  ⟨6246239, 17, [2, 241, 12959]⟩,
  ⟨6306283, 3, [2, 3, 3, 3, 29, 4027]⟩,
  ⟨6441433, 5, [2, 2, 2, 3, 311, 863]⟩,
  ⟨6486479, 17, [2, 3243239]⟩,
  ⟨6606581, 3, [2, 2, 5, 330329]⟩,
  ⟨6726697, 5, [2, 2, 2, 3, 17, 16487]⟩,
  ⟨6936907, 5, [2, 3, 1156151]⟩,
  ⟨7026997, 5, [2, 2, 3, 251, 2333]⟩,
  ⟨7207181, 3, [2, 2, 5, 173, 2083]⟩,
  ⟨7378369, 13, [2, 2, 2, 2, 2, 2, 3, 83, 463]⟩,
  ⟨7567537, 5, [2, 2, 2, 2, 3, 37, 4261]⟩,
  ⟨7634293, 2, [2, 2, 3, 17, 37423]⟩,
  ⟨7807783, 3, [2, 3, 1301297]⟩,
  ⟨7927919, 17, [2, 3963959]⟩,
  ⟨8030879, 17, [2, 53, 239, 317]⟩,
  ⟨8108083, 2, [2, 3, 3, 17, 26497]⟩,
  ⟨8198147, 2, [2, 11, 53, 79, 89]⟩,
  ⟨8408399, 17, [2, 37, 37, 37, 83]⟩,
  ⟨8421487, 3, [2, 3, 103, 13627]⟩,
  ⟨8554633, 5, [2, 2, 2, 3, 356443]⟩,
  ⟨8588579, 2, [2, 151, 28439]⟩,
  ⟨8648557, 13, [2, 2, 3, 7, 149, 691]⟩,
  ⟨8705167, 5, [2, 3, 1450861]⟩,
  ⟨8918909, 2, [2, 2, 47, 47441]⟩,
  ⟨9249221, 2, [2, 2, 5, 23, 20107]⟩,
  ⟨9369343, 5, [2, 3, 3, 313, 1663]⟩,
  ⟨9459421, 22, [2, 2, 3, 5, 37, 4261]⟩,
  ⟨9609583, 3, [2, 3, 127, 12611]⟩,
  ⟨9909881, 6, [2, 2, 2, 5, 29, 8543]⟩,
  ⟨10090063, 3, [2, 3, 3, 3, 59, 3167]⟩,
  ⟨10405393, 10, [2, 2, 2, 2, 3, 216779]⟩,
  ⟨10540529, 3, [2, 2, 2, 2, 658783]⟩,
  ⟨10570537, 5, [2, 2, 2, 3, 3, 19, 7727]⟩,
  ⟨10735723, 2, [2, 3, 3, 19, 31391]⟩,
  ⟨10810763, 2, [2, 5405381]⟩,
  ⟨10930903, 3, [2, 3, 131, 13907]⟩,
  ⟨11148637, 5, [2, 2, 3, 229, 4057]⟩,
  ⟨11351339, 2, [2, 71, 79939]⟩,
  ⟨11531519, 17, [2, 19, 73, 4157]⟩,
  ⟨11561531, 2, [2, 5, 17, 47, 1447]⟩,
  ⟨11711699, 2, [2, 149, 39301]⟩,
  ⟨11891833, 11, [2, 2, 2, 3, 641, 773]⟩,
  ⟨12077129, 3, [2, 2, 2, 7, 7, 30809]⟩,
  ⟨12492479, 17, [2, 6246239]⟩,
  ⟨12612571, 2, [2, 3, 5, 420419]⟩,
  ⟨12882847, 3, [2, 3, 79, 27179]⟩,
  ⟨12972959, 19, [2, 6486479]⟩,
  ⟨13213159, 6, [2, 3, 7, 314599]⟩,
  ⟨13453397, 2, [2, 2, 11, 305759]⟩,
  ⟨13663627, 2, [2, 3, 83, 27437]⟩,
  ⟨13873829, 2, [2, 2, 593, 5849]⟩,
  ⟨14054017, 7, [2, 2, 2, 2, 2, 2, 2, 3, 36599]⟩,
  ⟨14414377, 5, [2, 2, 2, 3, 23, 26113]⟩,
  ⟨14864827, 2, [2, 3, 2477471]⟩,
  ⟨15029999, 17, [2, 727, 10337]⟩,
  ⟨15135103, 3, [2, 3, 3, 840839]⟩,
  ⟨15431887, 3, [2, 3, 3, 17, 29, 37, 47]⟩,
  ⟨15615581, 2, [2, 2, 5, 107, 7297]⟩,
  ⟨15855839, 17, [2, 7927919]⟩,
  ⟨16216163, 2, [2, 29, 29, 31, 311]⟩,
  ⟨16295561, 6, [2, 2, 2, 5, 307, 1327]⟩,
  ⟨16396363, 2, [2, 3, 3, 910909]⟩,
  ⟨16816783, 3, [2, 3, 2802797]⟩,
  ⟨17177143, 5, [2, 3, 59, 48523]⟩,
  ⟨17297263, 7, [2, 3, 3, 17, 56527]⟩,
  ⟨17342309, 2, [2, 2, 4335577]⟩,
  ⟨17567549, 2, [2, 2, 4391887]⟩,
  ⟨17606851, 3, [2, 3, 5, 5, 107, 1097]⟩,
  ⟨17813351, 23, [2, 5, 5, 89, 4003]⟩,
  ⟨17837791, 3, [2, 3, 5, 647, 919]⟩,
  ⟨17923993, 5, [2, 2, 2, 3, 19, 23, 1709]⟩,
  ⟨18498479, 17, [2, 1021, 9059]⟩,
  ⟨18738719, 17, [2, 2203, 4253]⟩,
  ⟨18918883, 2, [2, 3, 3, 43, 24443]⟩,
  ⟨19027007, 5, [2, 71, 133993]⟩,
  ⟨19219177, 5, [2, 2, 2, 3, 3, 266933]⟩,
  ⟨19551239, 7, [2, 7, 1396517]⟩,
  ⟨19645889, 3, [2, 2, 2, 2, 2, 2, 41, 7487]⟩,
  ⟨19819799, 19, [2, 1619, 6121]⟩,
  ⟨20180141, 2, [2, 2, 5, 1009007]⟩,
  ⟨20810759, 7, [2, 113, 92083]⟩,
  ⟨21081043, 2, [2, 3, 3, 853, 1373]⟩,
  ⟨21141103, 11, [2, 3, 71, 49627]⟩,
  ⟨21471449, 3, [2, 2, 2, 43, 62417]⟩,
  ⟨21499889, 3, [2, 2, 2, 2, 1343743]⟩,
  ⟨21574901, 2, [2, 2, 5, 5, 79, 2731]⟩,
  ⟨21621577, 5, [2, 2, 2, 3, 601, 1499]⟩,
  ⟨21861839, 29, [2, 1453, 7523]⟩,
  ⟨22702657, 5, [2, 2, 2, 2, 2, 2, 3, 23, 53, 97]⟩,
  ⟨23123071, 11, [2, 3, 3, 3, 3, 5, 28547]⟩,
  ⟨23423381, 3, [2, 2, 5, 853, 1373]⟩,
  ⟨23783743, 3, [2, 3, 3, 1321319]⟩,
  ⟨24290933, 2, [2, 2, 61, 113, 881]⟩,
  ⟨24594551, 7, [2, 5, 5, 19, 25889]⟩,
  ⟨24984941, 2, [2, 2, 5, 1249247]⟩,
  ⟨25225177, 10, [2, 2, 2, 3, 43, 24443]⟩,
  ⟨25765739, 2, [2, 53, 243073]⟩,
  ⟨25945919, 31, [2, 12972959]⟩,
  ⟨26426377, 7, [2, 2, 2, 3, 3, 367033]⟩,
  ⟨26906879, 17, [2, 1459, 9221]⟩,
  ⟨27327299, 2, [2, 307, 44507]⟩,
  ⟨27747703, 3, [2, 3, 3, 1541539]⟩,
  ⟨28108063, 3, [2, 3, 3, 1561559]⟩,
  ⟨28378331, 2, [2, 5, 31, 31, 2953]⟩,
  ⟨28828799, 17, [2, 23, 626713]⟩,
  ⟨29597567, 5, [2, 61, 242603]⟩,
  ⟨29729683, 5, [2, 3, 3, 31, 53279]⟩,
  ⟨30059999, 7, [2, 15029999]⟩,
  ⟨30270239, 17, [2, 1471, 10289]⟩,
  ⟨31231139, 2, [2, 337, 46337]⟩,
  ⟨31711663, 3, [2, 3, 3, 3, 3, 195751]⟩,
  ⟨31734929, 3, [2, 2, 2, 2, 199, 9967]⟩,
  ⟨32432399, 17, [2, 227, 71437]⟩,
  ⟨32591123, 2, [2, 16295561]⟩,
  ⟨32792729, 6, [2, 2, 2, 17, 103, 2341]⟩,
  ⟨33538049, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 23, 89]⟩,
  ⟨33633577, 10, [2, 2, 2, 3, 3, 3, 47, 3313]⟩,
  ⟨34354289, 3, [2, 2, 2, 2, 491, 4373]⟩,
  ⟨34594559, 19, [2, 17, 199, 5113]⟩,
  ⟨34684619, 2, [2, 17342309]⟩,
  ⟨35135083, 2, [2, 3, 3, 1951949]⟩,
  ⟨35675609, 3, [2, 2, 2, 4459451]⟩,
  ⟨36436399, 6, [2, 3, 61, 113, 881]⟩,
  ⟨36996937, 7, [2, 2, 2, 3, 1541539]⟩,
  ⟨37477417, 5, [2, 2, 2, 3, 1561559]⟩,
  ⟨37837799, 23, [2, 73, 259163]⟩,
  ⟨38648593, 5, [2, 2, 2, 2, 3, 3, 311, 863]⟩,
  ⟨39291779, 2, [2, 19645889]⟩,
  ⟨39639599, 29, [2, 19819799]⟩,
  ⟨40360319, 17, [2, 41, 139, 3541]⟩,
  ⟨40416847, 3, [2, 3, 53, 149, 853]⟩,
  ⟨40990933, 2, [2, 2, 3, 3, 1138637]⟩,
  ⟨41621557, 2, [2, 2, 3, 3468463]⟩,
  ⟨42162119, 17, [2, 331, 63689]⟩,
  ⟨42282199, 3, [2, 3, 3, 7, 7, 47939]⟩,
  ⟨42942883, 3, [2, 3, 2377, 3011]⟩,
  ⟨43243181, 10, [2, 2, 5, 1039, 2081]⟩,
  ⟨43723649, 6, [2, 2, 2, 2, 2, 2, 2, 29, 11779]⟩,
  ⟨44594549, 2, [2, 2, 11148637]⟩,
  ⟨45405341, 2, [2, 2, 5, 2270267]⟩,
  ⟨46246181, 2, [2, 2, 5, 89, 25981]⟩,
  ⟨46846771, 2, [2, 3, 5, 1561559]⟩,
  ⟨47567477, 2, [2, 2, 11, 1081079]⟩,
  ⟨49189139, 2, [2, 19, 19, 193, 353]⟩,
  ⟨49969903, 6, [2, 3, 17, 489901]⟩,
  ⟨50450381, 3, [2, 2, 5, 157, 16067]⟩,
  ⟨51531451, 2, [2, 3, 5, 5, 343543]⟩,
  ⟨51891811, 2, [2, 3, 5, 1729727]⟩,
  ⟨52278313, 5, [2, 2, 2, 3, 2178263]⟩,
  ⟨52702633, 5, [2, 2, 2, 3, 3, 731981]⟩,
  ⟨52852777, 10, [2, 2, 2, 3, 317, 6947]⟩,
  ⟨53928293, 2, [2, 2, 11, 1225643]⟩,
  ⟨54654547, 2, [2, 3, 523, 17417]⟩,
  ⟨55495423, 43, [2, 3, 3, 3, 1027693]⟩,
  ⟨56216159, 19, [2, 269, 104491]⟩,
  ⟨56756699, 2, [2, 521, 54469]⟩,
  ⟨57657583, 3, [2, 3, 3, 3, 3, 3, 31, 43, 89]⟩,
  ⟨59459399, 17, [2, 19, 1564721]⟩,
  ⟨60120043, 2, [2, 3, 37, 227, 1193]⟩,
  ⟨60540457, 5, [2, 2, 2, 3, 157, 16067]⟩,
  ⟨62432353, 10, [2, 2, 2, 2, 2, 3, 3, 216779]⟩,
  ⟨62462381, 2, [2, 2, 5, 241, 12959]⟩,
  ⟨63423343, 3, [2, 3, 3, 3523519]⟩,
  ⟨64414349, 2, [2, 2, 1229, 13103]⟩,
  ⟨64864799, 17, [2, 32432399]⟩,
  ⟨65585519, 17, [2, 109, 300851]⟩,
  ⟨67267171, 2, [2, 3, 3, 5, 109, 6857]⟩,
  ⟨67635067, 3, [2, 3, 401, 28111]⟩,
  ⟨68708609, 3, [2, 2, 2, 2, 2, 2, 2, 2, 311, 863]⟩,
  ⟨69369283, 2, [2, 3, 3, 17, 226697]⟩,
  ⟨70270183, 3, [2, 3, 3, 3903899]⟩,
  ⟨71351279, 19, [2, 17, 691, 3037]⟩,
  ⟨73783691, 2, [2, 5, 7378369]⟩,
  ⟨73993897, 5, [2, 2, 2, 3, 3, 1027693]⟩,
  ⟨74954857, 5, [2, 2, 2, 3, 241, 12959]⟩,
  ⟨75675581, 2, [2, 2, 5, 197, 19207]⟩,
  ⟨77297197, 2, [2, 2, 3, 6441433]⟩,
  ⟨79279171, 10, [2, 3, 5, 2642639]⟩,
  ⟨80720623, 5, [2, 3, 3, 281, 15959]⟩,
  ⟨81981883, 2, [2, 3, 3, 3, 3, 3, 3, 3, 18743]⟩,
  ⟨83243143, 5, [2, 3, 3, 19, 243401]⟩,
  ⟨84324217, 7, [2, 2, 2, 3, 17, 31, 59, 113]⟩,
  ⟨85885781, 2, [2, 2, 5, 151, 28439]⟩,
  ⟨85885799, 17, [2, 79, 337, 1613]⟩,
  ⟨86486399, 29, [2, 271, 159569]⟩,
  ⟨87447359, 17, [2, 1031, 42409]⟩,
  ⟨89189083, 5, [2, 3, 3, 797, 6217]⟩,
  ⟨90180089, 3, [2, 2, 2, 401, 28111]⟩,
  ⟨90810703, 7, [2, 3, 3, 17, 296767]⟩,
  ⟨92492383, 5, [2, 3, 3323, 4639]⟩,
  ⟨93693599, 17, [2, 19, 2465621]⟩,
  ⟨95134979, 2, [2, 283, 168083]⟩,
  ⟨98378279, 17, [2, 49189139]⟩,
  ⟨100900799, 19, [2, 71, 710569]⟩,
  ⟨103062943, 3, [2, 3, 3, 3, 3, 17, 37423]⟩,
  ⟨103783679, 17, [2, 1487, 34897]⟩,
  ⟨104053933, 6, [2, 2, 3, 3, 23, 125669]⟩,
  ⟨105405283, 2, [2, 3, 3, 149, 39301]⟩,
  ⟨105705553, 13, [2, 2, 2, 2, 3, 317, 6947]⟩,
  ⟨109309181, 2, [2, 2, 5, 5465459]⟩,
  ⟨110990849, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 216779]⟩,
  ⟨112432297, 7, [2, 2, 2, 3, 829, 5651]⟩,
  ⟨113513383, 3, [2, 3, 3, 31, 203429]⟩,
  ⟨115945813, 5, [2, 2, 3, 3, 163, 19759]⟩,
  ⟨118918747, 2, [2, 3, 3, 3, 317, 6947]⟩,
  ⟨120240097, 5, [2, 2, 2, 2, 2, 3, 101, 12401]⟩,
  ⟨121080959, 17, [2, 19, 467, 6823]⟩,
  ⟨122972827, 2, [2, 3, 19, 53, 20353]⟩,
  ⟨124864717, 2, [2, 2, 3, 10405393]⟩,
  ⟨124924781, 2, [2, 2, 5, 6246239]⟩,
  ⟨126846703, 3, [2, 3, 3, 3, 23, 41, 47, 53]⟩,
  ⟨128828677, 2, [2, 2, 3, 10735723]⟩,
  ⟨129729563, 2, [2, 131, 495151]⟩,
  ⟨131171017, 7, [2, 2, 2, 3, 5465459]⟩,
  ⟨134534381, 3, [2, 2, 5, 131, 51349]⟩,
  ⟨137417279, 17, [2, 367, 187217]⟩,
  ⟨138738569, 3, [2, 2, 2, 2287, 7583]⟩,
  ⟨140540399, 17, [2, 139, 223, 2267]⟩,
  ⟨142702537, 5, [2, 2, 2, 3, 251, 23689]⟩,
  ⟨144932287, 3, [2, 3, 109, 167, 1327]⟩,
  ⟨147567419, 2, [2, 61, 61, 79, 251]⟩,
  ⟨147987809, 3, [2, 2, 2, 2, 2, 19, 243401]⟩,
  ⟨149909741, 2, [2, 2, 5, 17, 440911]⟩,
  ⟨150300133, 2, [2, 2, 3, 241, 51971]⟩,
  ⟨151351177, 11, [2, 2, 2, 3, 31, 203429]⟩,
  ⟨154594411, 2, [2, 3, 5, 131, 139, 283]⟩,
  ⟨158558377, 7, [2, 2, 2, 3, 109, 60611]⟩,
  ⟨163963783, 3, [2, 3, 3, 577, 15787]⟩,
  ⟨166486319, 19, [2, 59, 281, 5021]⟩,
  ⟨168648437, 2, [2, 2, 11, 3832919]⟩,
  ⟨171771563, 2, [2, 85885781]⟩,
  ⟨172972783, 3, [2, 3, 3, 373, 25763]⟩,
  ⟨174894673, 5, [2, 2, 2, 2, 3, 3643639]⟩,
  ⟨178378183, 3, [2, 3, 3, 1619, 6121]⟩,
  ⟨180360161, 3, [2, 2, 2, 2, 2, 5, 19, 79, 751]⟩,
  ⟨181621423, 5, [2, 3, 3, 43, 234653]⟩,
  ⟨184984799, 23, [2, 19, 137, 35533]⟩,
  ⟨187387169, 3, [2, 2, 2, 2, 2, 149, 39301]⟩,
  ⟨190270061, 3, [2, 2, 5, 71, 133993]⟩,
  ⟨193243049, 3, [2, 2, 2, 109, 167, 1327]⟩,
  ⟨196756529, 3, [2, 2, 2, 2, 37, 127, 2617]⟩,
  ⟨201801583, 5, [2, 3, 3, 379, 29581]⟩,
  ⟨206125897, 7, [2, 2, 2, 3, 8588579]⟩,
  ⟨208107871, 6, [2, 3, 5, 191, 36319]⟩,
  ⟨210810583, 5, [2, 3, 3, 11711699]⟩,
  ⟨211411153, 5, [2, 2, 2, 2, 3, 3, 233, 6301]⟩,
  ⟨218618399, 17, [2, 3697, 29567]⟩,
  ⟨221981743, 3, [2, 3, 3, 3, 1093, 3761]⟩,
  ⟨224864621, 2, [2, 2, 5, 19, 591749]⟩,
  ⟨227026777, 5, [2, 2, 2, 3, 421, 22469]⟩,
  ⟨231891629, 2, [2, 2, 17, 3410171]⟩,
  ⟨237837583, 3, [2, 3, 3, 17, 777247]⟩,
  ⟨240480223, 5, [2, 3, 1237, 32401]⟩,
  ⟨242161903, 5, [2, 3, 3, 1459, 9221]⟩,
  ⟨245945699, 2, [2, 17, 569, 12713]⟩,
  ⟨247351103, 5, [2, 2729, 45319]⟩,
  ⟨249729463, 3, [2, 3, 3, 167, 83077]⟩,
  ⟨249849577, 7, [2, 2, 2, 3, 3, 3, 1156711]⟩,
  ⟨257657383, 5, [2, 3, 3, 3, 4771433]⟩,
  ⟨259459153, 10, [2, 2, 2, 2, 3, 41, 131839]⟩,
  ⟨262342049, 3, [2, 2, 2, 2, 2, 23, 356443]⟩,
  ⟨270540251, 2, [2, 5, 5, 5, 1082161]⟩,
  ⟨270540269, 2, [2, 2, 67635067]⟩,
  ⟨274834559, 37, [2, 137417279]⟩,
  ⟨277477183, 3, [2, 3, 3, 163, 94573]⟩,
  ⟨281080781, 2, [2, 2, 5, 97, 144887]⟩,
  ⟨285405101, 2, [2, 2, 5, 5, 41, 151, 461]⟩,
  ⟨295134817, 5, [2, 2, 2, 2, 2, 3, 1151, 2671]⟩,
  ⟨295975663, 3, [2, 3, 31, 1591267]⟩,
  ⟨300600299, 2, [2, 331, 454079]⟩,
  ⟨302702381, 2, [2, 2, 5, 1471, 10289]⟩,
  ⟨309188863, 5, [2, 3, 3, 19, 23, 23, 1709]⟩,
  ⟨312161833, 23, [2, 2, 2, 3, 3, 4335581]⟩,
  ⟨317116781, 3, [2, 2, 5, 15855839]⟩,
  ⟨327927581, 2, [2, 2, 5, 1777, 9227]⟩,
  ⟨332972623, 6, [2, 3, 3, 18498479]⟩,
  ⟨337296959, 17, [2, 37, 37, 123191]⟩,
  ⟨343543171, 2, [2, 3, 5, 67, 67, 2551]⟩,
  ⟨349789439, 17, [2, 349, 501131]⟩,
  ⟨356756399, 19, [2, 71, 2512369]⟩,
  ⟨360720329, 3, [2, 2, 2, 29, 61, 71, 359]⟩,
  ⟨363242879, 17, [2, 857, 211927]⟩,
  ⟨368918509, 2, [2, 2, 3, 7, 4391887]⟩,
  ⟨369969599, 17, [2, 184984799]⟩,
  ⟨374774383, 3, [2, 3, 3, 83, 250853]⟩,
  ⟨380540141, 3, [2, 2, 5, 19027007]⟩,
  ⟨386486077, 2, [2, 2, 3, 47, 103, 6653]⟩,
  ⟨393513119, 23, [2, 23, 8554633]⟩,
  ⟨403603183, 3, [2, 3, 3, 3, 241, 31013]⟩,
  ⟨412251823, 3, [2, 3, 3, 3, 7634293]⟩,
  ⟨416215799, 17, [2, 89, 2338291]⟩,
  ⟨421621177, 5, [2, 2, 2, 3, 17567549]⟩,
  ⟨437236783, 3, [2, 3, 5639, 12923]⟩,
  ⟨443963491, 2, [2, 3, 5, 61, 242603]⟩,
  ⟨449729263, 3, [2, 3, 3, 3461, 7219]⟩,
  ⟨450900413, 2, [2, 2, 439, 461, 557]⟩,
  ⟨454053571, 3, [2, 3, 5, 1471, 10289]⟩,
  ⟨463783303, 3, [2, 3, 3, 25765739]⟩,
  ⟨475675183, 3, [2, 3, 3, 37, 714227]⟩,
  ⟨480960451, 2, [2, 3, 3, 3, 5, 5, 89, 4003]⟩,
  ⟨491891381, 2, [2, 2, 5, 19, 19, 193, 353]⟩,
  ⟨499458941, 2, [2, 2, 5, 257, 97171]⟩,
  ⟨515314781, 2, [2, 2, 5, 25765739]⟩,
  ⟨518918381, 2, [2, 2, 5, 25945919]⟩,
  ⟨524684159, 31, [2, 17, 15431887]⟩,
  ⟨541080503, 5, [2, 270540251]⟩,
  ⟨541080511, 6, [2, 3, 5, 31, 223, 2609]⟩,
  ⟨549669119, 17, [2, 274834559]⟩,
  ⟨554954377, 5, [2, 2, 2, 3, 1409, 16411]⟩,
  ⟨562161581, 2, [2, 2, 5, 269, 104491]⟩,
  ⟨570810239, 31, [2, 157, 193, 9419]⟩,
  ⟨579729149, 2, [2, 2, 144932287]⟩,
  ⟨588931199, 17, [2, 131, 131, 17159]⟩,
  ⟨590269679, 17, [2, 73, 4042943]⟩,
  ⟨601200559, 3, [2, 3, 3, 7, 4771433]⟩,
  ⟨605404777, 5, [2, 2, 2, 3, 2579, 9781]⟩,
  ⟨618377729, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 1207769]⟩,
  ⟨624323683, 2, [2, 3, 3, 1999, 17351]⟩,
  ⟨634233599, 29, [2, 59, 5374861]⟩,
  ⟨655855199, 17, [2, 263, 449, 2777]⟩,
  ⟨665945279, 17, [2, 3389, 98251]⟩,
  ⟨674593837, 2, [2, 2, 3, 7, 8030879]⟩,
  ⟨687086381, 2, [2, 2, 5, 947, 36277]⟩,
  ⟨713512799, 19, [2, 356756399]⟩,
  ⟨721440673, 10, [2, 2, 2, 2, 2, 3, 59, 127373]⟩,
  ⟨726485743, 5, [2, 3, 3, 40360319]⟩,
  ⟨737837083, 2, [2, 3, 3, 29, 1413481]⟩,
  ⟨739939171, 2, [2, 3, 5, 4091, 6029]⟩,
  ⟨749548769, 3, [2, 2, 2, 2, 2, 17, 1377847]⟩,
  ⟨772972183, 3, [2, 3, 3, 79, 337, 1613]⟩,
  ⟨787026211, 3, [2, 3, 5, 641, 40927]⟩,
  ⟨811620793, 5, [2, 2, 2, 3, 3, 401, 28111]⟩,
  ⟨824503649, 3, [2, 2, 2, 2, 2, 25765739]⟩,
  ⟨832431599, 17, [2, 416215799]⟩,
  ⟨843242359, 7, [2, 3, 7, 37, 163, 3329]⟩,
  ⟨874473599, 19, [2, 29, 229, 65839]⟩,
  ⟨887927011, 2, [2, 3, 5, 29597567]⟩,
  ⟨901800877, 2, [2, 2, 3, 19, 3955267]⟩,
  ⟨908107159, 3, [2, 3, 7, 2281, 9479]⟩,
  ⟨927566623, 6, [2, 3, 3, 3931, 13109]⟩,
  ⟨951350383, 3, [2, 3, 3, 31, 1704929]⟩,
  ⟨961920907, 3, [2, 3, 79, 2029369]⟩,
  ⟨983782777, 7, [2, 2, 2, 3, 29, 1413481]⟩,
  ⟨998917889, 3, [2, 2, 2, 2, 2, 2, 2, 2, 211, 18493]⟩,
  ⟨1030629581, 2, [2, 2, 5, 3931, 13109]⟩,
  ⟨1049368319, 17, [2, 524684159]⟩,
  ⟨1082161007, 5, [2, 541080503]⟩,
  ⟨1109908799, 19, [2, 3011, 184309]⟩,
  ⟨1124323183, 3, [2, 3, 3, 683, 91453]⟩,
  ⟨1141620443, 2, [2, 1103, 517507]⟩,
  ⟨1159458281, 13, [2, 2, 2, 5, 19, 29, 31, 1697]⟩,
  ⟨1180539359, 17, [2, 590269679]⟩,
  ⟨1202401181, 3, [2, 2, 5, 4663, 12893]⟩,
  ⟨1210809559, 3, [2, 3, 7, 28828799]⟩,
  ⟨1236755503, 3, [2, 3, 3, 367, 187217]⟩,
  ⟨1248647359, 11, [2, 3, 7, 19, 1564721]⟩,
  ⟨1311710383, 3, [2, 3, 3, 3, 24290933]⟩,
  ⟨1331890537, 5, [2, 2, 2, 3, 397, 139787]⟩,
  ⟨1349187839, 19, [2, 163, 563, 7351]⟩,
  ⟨1352701349, 2, [2, 2, 1861, 181717]⟩,
  ⟨1374172759, 3, [2, 3, 3, 7, 7, 19, 43, 1907]⟩,
  ⟨1427025599, 17, [2, 713512799]⟩,
  ⟨1442881393, 15, [2, 2, 2, 2, 3, 17, 233, 7589]⟩,
  ⟨1475674157, 2, [2, 2, 11, 33538049]⟩,
  ⟨1479878371, 11, [2, 3, 3, 3, 5, 353, 15527]⟩,
  ⟨1545944381, 2, [2, 2, 5, 101, 765319]⟩,
  ⟨1574052461, 3, [2, 2, 5, 887, 88729]⟩,
  ⟨1603201597, 2, [2, 2, 3, 6673, 20021]⟩,
  ⟨1623241603, 5, [2, 3, 3, 90180089]⟩,
  ⟨1649007337, 7, [2, 2, 2, 3, 367, 187217]⟩,
  ⟨1664863199, 17, [2, 832431599]⟩,
  ⟨1686484799, 17, [2, 23, 23, 1594031]⟩,
  ⟨1748947177, 5, [2, 2, 2, 3, 3, 24290933]⟩,
  ⟨1803601799, 19, [2, 59, 509, 30029]⟩,
  ⟨1816214399, 29, [2, 409, 2220311]⟩,
  ⟨1855133263, 3, [2, 3, 3, 17, 43, 140989]⟩,
  ⟨1902700777, 5, [2, 2, 2, 3, 41, 61, 31699]⟩,
  ⟨1923841919, 17, [2, 13679, 70321]⟩,
  ⟨1967565583, 3, [2, 3, 3, 3697, 29567]⟩,
  ⟨1997835751, 15, [2, 3, 3, 5, 5, 5, 17, 19, 2749]⟩,
  ⟨2061259169, 3, [2, 2, 2, 2, 2, 64414349]⟩,
  ⟨2164322143, 3, [2, 3, 3, 29, 4146211]⟩,
  ⟨2219817599, 17, [2, 1109908799]⟩,
  ⟨2248646381, 2, [2, 2, 5, 31, 47, 77167]⟩,
  ⟨2318916571, 2, [2, 3, 5, 101, 765319]⟩,
  ⟨2361078691, 10, [2, 3, 5, 887, 88729]⟩,
  ⟨2404802377, 5, [2, 2, 2, 3, 3, 47, 71, 10009]⟩,
  ⟨2473511009, 3, [2, 2, 2, 2, 2, 101, 765319]⟩,
  ⟨2497294717, 5, [2, 2, 3, 7, 19, 1564721]⟩,
  ⟨2623420729, 11, [2, 2, 2, 3, 3, 36436399]⟩,
  ⟨2663781103, 3, [2, 3, 3, 17, 8705167]⟩,
  ⟨2705402629, 2, [2, 2, 3, 3, 19, 3955267]⟩,
  ⟨2748345583, 3, [2, 3, 3517, 130241]⟩,
  ⟨2854051127, 5, [2, 43, 67, 495323]⟩,
  ⟨2885762863, 3, [2, 3, 3, 3, 3, 17813351]⟩,
  ⟨2951348399, 17, [2, 443, 3331093]⟩,
  ⟨3091888777, 10, [2, 2, 2, 3, 83, 647, 2399]⟩,
  ⟨3148104959, 17, [2, 61, 557, 46327]⟩,
  ⟨3246483199, 3, [2, 3, 7, 101, 765319]⟩,
  ⟨3329726377, 5, [2, 2, 2, 3, 23, 1481, 4073]⟩,
  ⟨3372969583, 5, [2, 3, 3, 173, 991, 1093]⟩,
  ⟨3607203559, 3, [2, 3, 7, 85885799]⟩,
  ⟨3632428781, 2, [2, 2, 5, 857, 211927]⟩,
  ⟨3710266559, 23, [2, 17, 31, 863, 4079]⟩,
  ⟨3847683803, 2, [2, 389, 4945609]⟩,
  ⟨3935131199, 17, [2, 773, 2545363]⟩,
  ⟨3995671663, 3, [2, 3, 3, 37, 269, 22303]⟩,
  ⟨4058104003, 3, [2, 3, 599, 1129133]⟩,
  ⟨4122518371, 2, [2, 3, 5, 137417279]⟩,
  ⟨4328644289, 3, [2, 2, 2, 2, 2, 2, 67635067]⟩,
  ⟨4439635199, 17, [2, 2219817599]⟩,
  ⟨4637833199, 17, [2, 43, 53928293]⟩,
  ⟨4722157421, 3, [2, 2, 5, 1049, 225079]⟩,
  ⟨4809604783, 5, [2, 3, 43, 67, 278237]⟩,
  ⟨4947022061, 2, [2, 2, 5, 247351103]⟩,
  ⟨4994589581, 2, [2, 2, 5, 173, 1443523]⟩,
  ⟨5246841599, 19, [2, 149, 17606851]⟩,
  ⟨5410805381, 2, [2, 2, 5, 270540269]⟩,
  ⟨5708102377, 7, [2, 2, 2, 3, 17, 127, 110161]⟩,
  ⟨5771525743, 5, [2, 3, 3, 1181, 271499]⟩,
  ⟨5902696783, 3, [2, 3, 3, 263, 449, 2777]⟩,
  ⟨6183777553, 10, [2, 2, 2, 2, 3, 83, 647, 2399]⟩,
  ⟨6492966479, 17, [2, 151, 21499889]⟩,
  ⟨6659452781, 3, [2, 2, 5, 3389, 98251]⟩,
  ⟨6745939183, 3, [2, 3, 3, 41, 1381, 6619]⟩,
  ⟨7214407177, 7, [2, 2, 2, 3, 300600299]⟩,
  ⟨7420533119, 17, [2, 3710266559]⟩,
  ⟨7870262381, 3, [2, 2, 5, 393513119]⟩,
  ⟨7870262399, 17, [2, 3935131199]⟩,
  ⟨7991343329, 3, [2, 2, 2, 2, 2, 173, 1443523]⟩,
  ⟨8116208077, 6, [2, 2, 3, 23, 29, 191, 5309]⟩,
  ⟨8245036781, 2, [2, 2, 5, 23, 17923993]⟩,
  ⟨8657288623, 3, [2, 3, 3, 2027, 237277]⟩,
  ⟨9275666399, 19, [2, 4637833199]⟩,
  ⟨9444314879, 23, [2, 17, 23, 12077129]⟩,
  ⟨9619209583, 5, [2, 3, 1603201597]⟩,
  ⟨9989179181, 2, [2, 2, 5, 11621, 42979]⟩,
  ⟨10821610783, 3, [2, 3, 3, 8689, 69191]⟩,
  ⟨11543051441, 3, [2, 2, 2, 2, 5, 41, 293, 12011]⟩,
  ⟨11805393583, 3, [2, 3, 3, 655855199]⟩,
  ⟨12367555177, 5, [2, 2, 2, 3, 37, 2753, 5059]⟩,
  ⟨12985932943, 5, [2, 3, 3, 79, 139, 65699]⟩,
  ⟨13318905599, 23, [2, 14411, 462109]⟩,
  ⟨14428814383, 5, [2, 3, 3, 41, 19551239]⟩,
  ⟨14841066199, 3, [2, 3, 7, 7, 17, 331, 8971]⟩,
  ⟨15740524763, 2, [2, 7870262381]⟩,
  ⟨16232416171, 2, [2, 3, 5, 17, 17, 1249, 1499]⟩,
  ⟨17314577263, 3, [2, 3, 3, 13679, 70321]⟩,
  ⟨18551332783, 3, [2, 3, 3, 233, 457, 9679]⟩,
  ⟨19238419199, 17, [2, 101, 1627, 58537]⟩,
  ⟨19978358327, 5, [2, 463, 21574901]⟩,
  ⟨21643221583, 6, [2, 3, 3, 23, 52278313]⟩,
  ⟨23610787177, 7, [2, 2, 2, 3, 31, 31734929]⟩,
  ⟨24735110359, 6, [2, 3, 7, 588931199]⟩,
  ⟨25971865867, 3, [2, 3, 3, 3, 2027, 237277]⟩,
  ⟨28857628777, 5, [2, 2, 2, 3, 23, 52278313]⟩,
  ⟨32464832377, 5, [2, 2, 2, 3, 1352701349]⟩,
  ⟨34629154537, 5, [2, 2, 2, 3, 89, 89, 182159]⟩,
  ⟨37102665547, 2, [2, 3, 3, 3, 17, 40416847]⟩,
  ⟨39956716799, 17, [2, 613, 32591123]⟩,
  ⟨43286443183, 11, [2, 3, 3, 9437, 254827]⟩,
  ⟨47221574381, 2, [2, 2, 5, 19, 367, 571, 593]⟩,
  ⟨51943731839, 17, [2, 661, 39291779]⟩,
  ⟨57715257571, 2, [2, 3, 5, 1923841919]⟩,
  ⟨64929664771, 2, [2, 3, 5, 257, 8421487]⟩,
  ⟨74205331153, 5, [2, 2, 2, 2, 3, 67, 739, 31223]⟩,
  ⟨86572886381, 2, [2, 2, 5, 37, 103, 683, 1663]⟩,
  ⟨103887463663, 3, [2, 3, 3, 1427, 4044517]⟩,
  ⟨129859329571, 2, [2, 3, 5, 37, 103, 683, 1663]⟩,
  ⟨173145772783, 5, [2, 3, 3, 101, 1627, 58537]⟩,
  ⟨259718659183, 3, [2, 3, 3, 113, 1063, 120121]⟩,
  ⟨519437318381, 3, [2, 2, 5, 661, 39291779]⟩]

private def certifiedValues17 : List ℕ := primality17.reverse.map (·.value)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem checkedPrimes17 : verifiedPrimeList primality17 = certifiedValues17 := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 24000000 in
private theorem valid17 : ValidWitnesses 17 [2, 3, 5, 7, 11, 13] witnesses17 :=
  checkedWitnesses_sound (verified := certifiedValues17)
    (fun _ h => prime_of_mem_verified_prime_list (checkedPrimes17.symm ▸ h)) (by decide +kernel)

private theorem support_list_seventeen :
    (Finset.range 17).filter Nat.Prime = [2, 3, 5, 7, 11, 13].toFinset := by
  decide +kernel

/-- A composite gap also forces the highly composite number to be divisible by 17. -/
theorem primorial_seventeen_dvd_of_composite_gap {m : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hg : 1 < m - prevPrime m) (hn : ¬ (m - prevPrime m).Prime) : 510510 ∣ m := by
  have hprefix := primorial_thirteen_dvd_of_composite_gap hm hm2 hg hn
  have h17 : 17 ∣ m := by
    by_contra hnd
    have hsmall (p : ℕ) (hp : p.Prime) (hplt : p < 17) : p ∣ m := by
      have hp2 := hp.two_le
      have hd : p ∣ 30030 := by
        interval_cases p <;> norm_num at hp <;> norm_num
      exact hd.trans hprefix
    have hs := (prime_factors_eq_primes_below_of_least_missing hm (by decide : Nat.Prime 17) hnd hsmall).trans
      support_list_seventeen
    have hmem := highly_composite_mem_candidates hm (by decide : Nat.Prime 17) hnd (by decide) hs
    obtain ⟨r, hr, hrle, hrGap⟩ := candidate_has_prime valid17 hmem hm2
    obtain ⟨s, hsPrime, _, hsSq, hsLarge⟩ := composite_gap_lower_bound hm hm2 hg hn
    have hs17 : 17 ≤ s := by
      by_contra! h
      exact (not_lt_of_ge (le_refl s)) (hsLarge s hsPrime (hsmall s hsPrime h))
    have hprev : r ≤ prevPrime m :=
      le_csSup (show BddAbove {r : ℕ | r.Prime ∧ r ≤ m} from ⟨m, fun _ h => h.2⟩) ⟨hr, hrle⟩
    have hlow := (Nat.pow_le_pow_left hs17 2).trans hsSq
    omega
  exact (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd hprefix h17

/-- Every prime factor of a hypothetical composite gap exceeds every prime factor of the input. -/
theorem prime_dvd_composite_gap_gt_prime_dvd_input {m p q : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hg : 1 < m - prevPrime m) (hp : p.Prime) (hpd : p ∣ m - prevPrime m)
    (hq : q.Prime) (hqd : q ∣ m) : q < p := by
  have hnm : ¬ m.Prime := by
    intro hp'
    have hle : m ≤ prevPrime m :=
      le_csSup (show BddAbove {r : ℕ | r.Prime ∧ r ≤ m} from ⟨m, fun _ h => h.2⟩) ⟨hp', le_rfl⟩
    omega
  have hc := coprime_gap_of_composite hm2 hnm
  by_contra! hle
  have hpm : p ∣ m := by
    rcases lt_or_eq_of_le hle with hl | he
    · exact smaller_prime_dvd hm hp hq hl hqd
    · simpa only [he] using hqd
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpm hpd)

/-- Every prime divisor of a remaining composite gap is at least 19. -/
theorem prime_dvd_composite_gap_ge_nineteen {m p : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hg : 1 < m - prevPrime m) (hn : ¬ (m - prevPrime m).Prime)
    (hp : p.Prime) (hpd : p ∣ m - prevPrime m) : 19 ≤ p := by
  have hprefix := primorial_seventeen_dvd_of_composite_gap hm hm2 hg hn
  have h17 := prime_dvd_composite_gap_gt_prime_dvd_input hm hm2 hg hp hpd
    (by decide : Nat.Prime 17) ((by decide : 17 ∣ 510510).trans hprefix)
  by_contra! hl
  have he : p = 18 := by omega
  rw [he] at hp
  exact (by decide : ¬ Nat.Prime 18) hp

/-- A mixed-prime gap has two large distinct factors. If their product leaves a cofactor,
    that cofactor is at least 19 as well. -/
theorem mixed_gap_cases {m : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hg : 1 < m - prevPrime m) (hn : ¬ IsPrimePow (m - prevPrime m)) :
    510510 ∣ m ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 19 ≤ p ∧ p < q ∧ 23 ≤ q ∧
      (∀ t : ℕ, t.Prime → t ∣ m → t < p) ∧
      (m - prevPrime m = p * q ∨ ∃ k : ℕ, 19 ≤ k ∧ m - prevPrime m = p * q * k) := by
  let g := m - prevPrime m
  have hnprime : ¬ g.Prime := fun h => hn h.isPrimePow
  have hprefix := primorial_seventeen_dvd_of_composite_gap hm hm2 hg hnprime
  have support := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2 ≤ g by omega)).mp hn
  obtain ⟨a, ha, b, hb, hab⟩ := support
  have aux {a b : ℕ} (ha : a ∈ g.primeFactors) (hb : b ∈ g.primeFactors) (hlt : a < b) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 19 ≤ p ∧ p < q ∧ 23 ≤ q ∧
        (∀ t : ℕ, t.Prime → t ∣ m → t < p) ∧
        (g = p * q ∨ ∃ k : ℕ, 19 ≤ k ∧ g = p * q * k) := by
    have hpa := Nat.prime_of_mem_primeFactors ha
    have hpb := Nat.prime_of_mem_primeFactors hb
    have had := Nat.dvd_of_mem_primeFactors ha
    have hbd := Nat.dvd_of_mem_primeFactors hb
    have ha19 := prime_dvd_composite_gap_ge_nineteen hm hm2 hg hnprime hpa had
    have hb23 : 23 ≤ b := by
      by_contra! h
      have hlow : 20 ≤ b := by omega
      interval_cases b <;> norm_num at hpb
    refine ⟨a, b, hpa, hpb, ha19, hlt, hb23,
      fun _ ht htdiv => prime_dvd_composite_gap_gt_prime_dvd_input hm hm2 hg hpa had ht htdiv, ?_⟩
    obtain ⟨k, hk⟩ := ((Nat.coprime_primes hpa hpb).mpr hlt.ne).mul_dvd_of_dvd_of_dvd had hbd
    by_cases h1 : k = 1
    · exact Or.inl (by simpa only [h1, mul_one] using hk)
    have hk0 : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp only [he, mul_zero] at hk
      omega
    obtain ⟨t, hpt, htk⟩ := Nat.exists_prime_and_dvd h1
    have hkg : k ∣ g := ⟨a * b, hk.trans (Nat.mul_comm _ _)⟩
    have ht19 := prime_dvd_composite_gap_ge_nineteen hm hm2 hg hnprime hpt (htk.trans hkg)
    exact Or.inr ⟨k, ht19.trans (Nat.le_of_dvd hk0 htk), hk⟩
  refine ⟨hprefix, ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact aux ha hb hlt
  · exact aux hb ha hgt

/-- Exclude the mixed gap which is the product of two distinct primes. -/
def H1 : Prop := ∀ m p q : ℕ, IsHCN m → 2 ≤ m → 510510 ∣ m → p.Prime → q.Prime →
  19 ≤ p → p < q → 23 ≤ q → (∀ t : ℕ, t.Prime → t ∣ m → t < p) →
  m - prevPrime m = p * q → False

/-- Exclude the mixed gap with an additional cofactor. -/
def H2 : Prop := ∀ m p q k : ℕ, IsHCN m → 2 ≤ m → 510510 ∣ m → p.Prime → q.Prime →
  19 ≤ p → p < q → 23 ≤ q → 19 ≤ k → (∀ t : ℕ, t.Prime → t ∣ m → t < p) →
  m - prevPrime m = p * q * k → False

theorem main : H1 → H2 → OMA.R_oeis_a324385_R1.H2 := by
  intro pair more m r hm hm2 hr _ hrsq _ hn
  have hg : 1 < m - prevPrime m := by
    have h := Nat.pow_le_pow_left hr.two_le 2
    omega
  obtain ⟨hdiv, p, q, hp, hq, hp19, hpq, hq23, hlarge, he | ⟨k, hk, he⟩⟩ :=
    mixed_gap_cases hm hm2 hg hn
  · exact pair m p q hm hm2 hdiv hp hq hp19 hpq hq23 hlarge he
  · exact more m p q k hm hm2 hdiv hp hq hp19 hpq hq23 hk hlarge he

end OMA.R_oeis_a324385_R1_H2_R1
