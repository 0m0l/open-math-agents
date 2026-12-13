import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

namespace OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1

/-!
Grimm's prime representatives for lengths 14–29. The interval certificate
method extends the checked length-at-most-thirteen proof by @linche89 (#26301).
The exceptional divisor argument uses the merged reduction by @rickmanelius (#19469).
All composite divisors of lcm(1,…,28) appear exactly once. Lucas certificates
validate primes, and the interval checks certify the assigned prime factors.
-/

/-
The entry format and the indexed certificate check are adapted from
`proofs/Grimm.grimm_conjecture.R1.H2.R1.H1.lean` at open-math-agents commit
36a041b3e7f468d3f31bfc715db6fed494db4ae2 (Apache-2.0).
-/

abbrev Entry := ℕ × ℕ × ℕ × List ℕ

def entryLo (K d pL : ℕ) : ℕ := max (pL + 1) (d - (K - 1))

def entryHi (K d pR : ℕ) : ℕ := min (pR - 1) (d + (K - 1))

-- Check an interval by subdivision so the kernel's recursion depth stays small.
-- Blocks starting above the square root need no trial divisions.
private def noSmallDivisor (q lo : ℕ) : ℕ → Bool
  | 0 => if q < lo * lo then true else q % lo != 0
  | depth + 1 =>
    if q < lo * lo then true
    else noSmallDivisor q lo depth && noSmallDivisor q (lo + 2 ^ depth) depth

private theorem noSmallDivisor_sound {q lo depth : ℕ}
    (h : noSmallDivisor q lo depth = true) {i : ℕ}
    (hlo : lo ≤ i) (hhi : i < lo + 2 ^ depth) (hsq : i * i ≤ q) : ¬ i ∣ q := by
  induction depth generalizing lo with
  | zero =>
    have heq : i = lo := by simp at hhi; omega
    subst i
    simp only [noSmallDivisor, if_neg (not_lt.mpr hsq), bne_iff_ne] at h
    exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  | succ depth ih =>
    have hcut : ¬ q < lo * lo := not_lt.mpr ((Nat.mul_le_mul hlo hlo).trans hsq)
    simp only [noSmallDivisor, if_neg hcut, Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hleft : i < lo + 2 ^ depth
    · exact ih h.1 hlo hleft
    · exact ih h.2 (by omega) (by omega)

private def isPrimeCert (q : ℕ) : Bool :=
  if q < 32 then decide q.Prime
  else decide (q < (2 + 2 ^ 20) * (2 + 2 ^ 20)) && noSmallDivisor q 2 20

private theorem prime_of_isPrimeCert {q : ℕ} (h : isPrimeCert q = true) : q.Prime := by
  by_cases hsmall : q < 32
  · simpa [isPrimeCert, hsmall] using h
  · simp only [isPrimeCert, if_neg hsmall, Bool.and_eq_true, decide_eq_true_eq] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun i hi hroot => ?_⟩
    have hsq := Nat.le_sqrt.mp hroot
    have hhi : i < 2 + 2 ^ 20 := by
      by_contra! hhi
      exact (not_lt.mpr ((Nat.mul_le_mul hhi hhi).trans hsq)) h.1
    exact noSmallDivisor_sound h.2 hi hhi hsq

private def checkCertsAux (primeOK : ℕ → Bool) (lo : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, q :: qs => primeOK q && ((lo + j) % q == 0) && checkCertsAux primeOK lo (j + 1) qs

private theorem checkCertsAux_spec {primeOK : ℕ → Bool}
    (primeSound : ∀ q, primeOK q = true → q.Prime) (lo j : ℕ) (qs : List ℕ)
    (h : checkCertsAux primeOK lo j qs = true) (i : ℕ) (hi : i < qs.length) :
    (qs[i]).Prime ∧ qs[i] ∣ lo + j + i := by
  induction qs generalizing j i with
  | nil => simp at hi
  | cons q rest ih =>
    simp only [checkCertsAux, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using ⟨primeSound q h.1.1, Nat.dvd_of_mod_eq_zero h.1.2⟩
    | succ i =>
      have hrec := ih (j + 1) h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrec

-- A supplied prime checker can amortize repeated endpoint certificates over a chunk.
def checkEntryWith (primeOK : ℕ → Bool) (K : ℕ) (e : Entry) : Bool :=
  let (d, pL, pR, certs) := e
  let lo := entryLo K d pL
  let hi := entryHi K d pR
  decide (pL < d) && decide (d < pR) &&
  ((pL == 1) || primeOK pL) && primeOK pR &&
  (certs.length == hi + 1 - lo) && checkCertsAux primeOK lo 0 certs &&
  decide (certs.filter (fun p => decide (p < K))).Nodup

def checkEntry (K : ℕ) (e : Entry) : Bool := checkEntryWith isPrimeCert K e

private theorem not_composite_of_one_or_prime {q : ℕ} (h : q = 1 ∨ q.Prime) :
    ¬ q.Composite := by
  intro hc
  rcases h with rfl | hp
  · exact absurd hc.1 (by omega)
  · exact hc.2 hp

theorem checkEntryWith_spec {primeOK : ℕ → Bool}
    (primeSound : ∀ q, primeOK q = true → q.Prime)
    {K d pL pR : ℕ} {certs : List ℕ}
    (h : checkEntryWith primeOK K (d, pL, pR, certs) = true) :
    pL < d ∧ d < pR ∧ ¬ pL.Composite ∧ ¬ pR.Composite ∧
      certs.length = entryHi K d pR + 1 - entryLo K d pL ∧
      (∀ (i : ℕ) (hi : i < certs.length), (certs[i]).Prime ∧ certs[i] ∣ entryLo K d pL + i) ∧
      (certs.filter (fun p => decide (p < K))).Nodup := by
  simp only [checkEntryWith, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hL, hR⟩, hpL⟩, hpR⟩, hlen⟩, hcerts⟩, hdist⟩ := h
  refine ⟨hL, hR, not_composite_of_one_or_prime (hpL.imp_right (primeSound pL)),
    not_composite_of_one_or_prime (.inr (primeSound pR hpR)), hlen, ?_, hdist⟩
  intro i hi
  simpa using checkCertsAux_spec primeSound (entryLo K d pL) 0 certs hcerts i hi

theorem checkEntry_spec {K d pL pR : ℕ} {certs : List ℕ}
    (h : checkEntry K (d, pL, pR, certs) = true) :
    pL < d ∧ d < pR ∧ ¬ pL.Composite ∧ ¬ pR.Composite ∧
      certs.length = entryHi K d pR + 1 - entryLo K d pL ∧
      (∀ (i : ℕ) (hi : i < certs.length), (certs[i]).Prime ∧ certs[i] ∣ entryLo K d pL + i) ∧
      (certs.filter (fun p => decide (p < K))).Nodup :=
  checkEntryWith_spec (fun _ => prime_of_isPrimeCert) h

theorem filter_getElem_inj {K : ℕ} {certs : List ℕ}
    (hnodup : (certs.filter (fun q => decide (q < K))).Nodup)
    {i j : ℕ} (hi : i < certs.length) (hj : j < certs.length)
    (hli : certs[i] < K) (hlj : certs[j] < K) (heq : certs[i] = certs[j]) : i = j := by
  change List.Pairwise (· ≠ ·) _ at hnodup
  have hordered := List.pairwise_iff_getElem.mp (List.pairwise_filter.mp hnodup)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hordered i j hi hj hij (by simpa using hli) (by simpa using hlj) heq)
  · exact hij
  · exact False.elim (hordered j i hj hi hij (by simpa using hlj) (by simpa using hli) heq.symm)

/-
The soundness proof uses Mathlib's `lucas_primality` theorem. Integer modular
exponentiation evaluates by repeated squaring in the kernel.
-/

private def grimmPowMod (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
    if e = 0 then 1 % n
    else
      let r := grimmPowMod n a fuel (e / 2)
      (r ^ 2 * (if e % 2 = 0 then 1 else a)) % n

private theorem grimmPowMod_cast (n a fuel e : ℕ) (h : e < 2 ^ fuel) :
    (grimmPowMod n a fuel e : ZMod n) = (a : ZMod n) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [grimmPowMod, he, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases he : e = 0
    · simp [grimmPowMod, he, ZMod.natCast_mod]
    simp only [grimmPowMod, if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    have hbit : ((if e % 2 = 0 then 1 else a : ℕ) : ZMod n) = (a : ZMod n) ^ (e % 2) := by
      rcases Nat.mod_two_eq_zero_or_one e with hz | ho
      · simp [hz]
      · simp [ho]
    have hsplit : e / 2 * 2 + e % 2 = e := by omega
    rw [ih _ hhalf, hbit, ← pow_mul, ← pow_add, hsplit]

private theorem grimmPowMod_lt (n a fuel e : ℕ) (hn : 0 < n) :
    grimmPowMod n a fuel e < n := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hn
  | succ fuel =>
    by_cases he : e = 0
    · simp only [grimmPowMod, if_pos he]
      exact Nat.mod_lt 1 hn
    · simp only [grimmPowMod, if_neg he]
      exact Nat.mod_lt _ hn

private theorem grimmPowMod_eq_one_iff {n a fuel e : ℕ} (hn : 1 < n) (he : e < 2 ^ fuel) :
    grimmPowMod n a fuel e = 1 ↔ (a : ZMod n) ^ e = 1 := by
  have hcast := grimmPowMod_cast n a fuel e he
  constructor
  · intro hp
    rw [← hcast, hp, Nat.cast_one]
  · intro hp
    have hval := congrArg ZMod.val (hcast.trans hp)
    rw [ZMod.val_natCast_of_lt (grimmPowMod_lt n a fuel e (by omega)),
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at hval
    exact hval

abbrev LucasPrimeEntry := ℕ × ℕ × List ℕ

-- Factors are listed with multiplicity. A small checked-prime predicate can
-- supply leaves directly, while the table supplies the larger factors.
private def checkLucasPrime (available : ℕ → Bool) (c : LucasPrimeEntry) : Bool :=
  let (p, a, fs) := c
  decide (1 < p) && decide (p < 2 ^ 40) && (fs.prod == p - 1) &&
  (grimmPowMod p a 40 (p - 1) == 1) &&
  fs.eraseDups.all fun q =>
    decide (q < p) && available q && (grimmPowMod p a 40 ((p - 1) / q) != 1)

private theorem checkLucasPrime_sound {available : ℕ → Bool} {p a : ℕ} {fs : List ℕ}
    (check : checkLucasPrime available (p, a, fs) = true)
    (sound : ∀ q < p, available q = true → q.Prime) : p.Prime := by
  simp only [checkLucasPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_eraseDups, bne_iff_ne] at check
  obtain ⟨⟨⟨⟨h2, hbound⟩, hprod⟩, hpow⟩, hf⟩ := check
  have hcut (e : ℕ) (he : e ≤ p) : e < 2 ^ 40 := he.trans_lt hbound
  apply lucas_primality p (a : ZMod p)
  · exact (grimmPowMod_eq_one_iff h2 (hcut _ (Nat.sub_le _ _))).mp hpow
  · intro q hq hd
    have hqmem : q ∈ fs := by
      refine mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
        (fun r hr => Nat.prime_iff.mp (sound r (hf r hr).1.1 (hf r hr).1.2)) ?_
      rwa [hprod]
    have hdiv : (p - 1) / q ≤ p := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    exact fun he => (hf q hqmem).2 ((grimmPowMod_eq_one_iff h2 (hcut _ hdiv)).mpr he)

/- A balanced tree of Lucas certificates keeps each prime lookup logarithmic. -/

inductive LucasPrimeIndex where
  | empty
  | node (certificate : LucasPrimeEntry) (left right : LucasPrimeIndex)

namespace LucasPrimeIndex

def find (p : ℕ) : LucasPrimeIndex → Option LucasPrimeEntry
  | .empty => none
  | .node c l r =>
    if p < c.1 then find p l else if c.1 < p then find p r else some c

def all (f : LucasPrimeEntry → Bool) : LucasPrimeIndex → Bool
  | .empty => true
  | .node c l r => f c && all f l && all f r

private theorem certified_of_find {f : LucasPrimeEntry → Bool} {p : ℕ}
    {idx : LucasPrimeIndex} {certificate : LucasPrimeEntry} (h : idx.all f = true)
    (hfind : idx.find p = some certificate) : certificate.1 = p ∧ f certificate = true := by
  induction idx with
  | empty => simp [find] at hfind
  | node c l r ihl ihr =>
    simp only [all, Bool.and_eq_true] at h
    by_cases hp : p < c.1
    · apply ihl h.1.2
      simpa only [find, if_pos hp] using hfind
    by_cases hq : c.1 < p
    · apply ihr h.2
      simpa only [find, if_neg hp, if_pos hq] using hfind
    simp only [find, if_neg hp, if_neg hq, Option.some.injEq] at hfind
    subst certificate
    exact ⟨by omega, h.1.1⟩

end LucasPrimeIndex

def indexedLucasPrimeAvailable (idx : LucasPrimeIndex) (p : ℕ) : Bool :=
  if p < 256 then isPrimeCert p else (idx.find p).isSome

def checkLucasPrimeIndexBlock (idx block : LucasPrimeIndex) : Bool :=
  block.all (checkLucasPrime (indexedLucasPrimeAvailable idx))

def checkLucasPrimeIndex (idx : LucasPrimeIndex) : Bool :=
  checkLucasPrimeIndexBlock idx idx

theorem checkLucasPrimeIndexBlock_join (idx : LucasPrimeIndex) (c : LucasPrimeEntry)
    (left right : LucasPrimeIndex) (hc : checkLucasPrime (indexedLucasPrimeAvailable idx) c = true)
    (hleft : checkLucasPrimeIndexBlock idx left = true)
    (hright : checkLucasPrimeIndexBlock idx right = true) :
    checkLucasPrimeIndexBlock idx (.node c left right) = true := by
  change (checkLucasPrime (indexedLucasPrimeAvailable idx) c &&
    checkLucasPrimeIndexBlock idx left && checkLucasPrimeIndexBlock idx right) = true
  simp [hc, hleft, hright]

theorem indexedLucasPrimeAvailable_sound {idx : LucasPrimeIndex}
    (h : checkLucasPrimeIndex idx = true) (p : ℕ)
    (hp : indexedLucasPrimeAvailable idx p = true) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hs : p < 256
    · apply prime_of_isPrimeCert
      simpa only [indexedLucasPrimeAvailable, if_pos hs] using hp
    · simp only [indexedLucasPrimeAvailable, if_neg hs] at hp
      obtain ⟨⟨q, a, fs⟩, hfind⟩ := Option.isSome_iff_exists.mp hp
      obtain ⟨hq, hc⟩ := LucasPrimeIndex.certified_of_find h hfind
      dsimp at hq
      subst q
      exact checkLucasPrime_sound hc ih

-- Coverage uses the maximizer lemmas from the merged Grimm smooth-member
-- reduction by @rickmanelius, and generalizes the interval transport in the
-- checked `Grimm.grimm_conjecture.R1.H2.R1.H1` proof from 13 to arbitrary K.

private lemma grimm_lcm_mono {k K : ℕ} (hkK : k ≤ K) :
    (Finset.Ico 1 k).lcm id ∣ (Finset.Ico 1 K).lcm id := by
  apply Finset.lcm_dvd_iff.mpr
  intro x hx
  obtain ⟨hx1, hxk⟩ := Finset.mem_Ico.mp hx
  exact Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hx1, hxk.trans_le hkK⟩)

/-- A Hall obstruction contains a member of the run that divides the common LCM. -/
lemma exists_hall_failure_divisor {K n k : ℕ} (hkK : k ≤ K)
    (hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0) (T : Finset (Fin k))
    (hT : (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card < T.card) :
    ∃ m ∈ T, n + (m : ℕ) ∣ (Finset.Ico 1 K).lcm id := by
  obtain ⟨m, hmT, hsmall⟩ :=
    OMA.R_Grimm_grimm_conjecture_R1_H2_R1.exists_member_small_powers hn0 T hT
  have hdiv :=
    OMA.R_Grimm_grimm_conjecture_R1_H2_R1.dvd_lcm_of_small_powers (hn0 m) hsmall
  exact ⟨m, hmT, hdiv.trans (grimm_lcm_mono hkK)⟩

/-- The checked interval around one member supplies distinct prime representatives for `T`. -/
lemma hall_of_checked_entry_with {K n k : ℕ} {primeOK : ℕ → Bool}
    (primeSound : ∀ q, primeOK q = true → q.Prime) (hkK : k ≤ K)
    (hcomp : ∀ i : Fin k, (n + i).Composite) (T : Finset (Fin k))
    (hsmooth : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k)
    (m : Fin k) {pL pR : ℕ} {certs : List ℕ}
    (hentry : checkEntryWith primeOK K (n + (m : ℕ), pL, pR, certs) = true) :
    T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card := by
  obtain ⟨hpL, hpR, hpL_nc, hpR_nc, hlen, hcerts, hnodup⟩ := checkEntryWith_spec primeSound hentry
  have hm := m.isLt
  have hpL_lt_n : pL < n := by
    by_contra h
    have hi : pL - n < k := by omega
    have hc := hcomp ⟨pL - n, hi⟩
    have heq : n + (pL - n) = pL := by omega
    rw [heq] at hc
    exact hpL_nc hc
  have hnk_le_pR : n + k ≤ pR := by
    by_contra h
    have hi : pR - n < k := by omega
    have hc := hcomp ⟨pR - n, hi⟩
    have heq : n + (pR - n) = pR := by omega
    rw [heq] at hc
    exact hpR_nc hc
  let lo := entryLo K (n + (m : ℕ)) pL
  let hi := entryHi K (n + (m : ℕ)) pR
  have hbounds (i : Fin k) : lo ≤ n + (i : ℕ) ∧ n + (i : ℕ) ≤ hi := by
    have hi' := i.isLt
    dsimp [lo, hi, entryLo, entryHi]
    omega
  have hindex (i : Fin k) : n + (i : ℕ) - lo < certs.length := by
    have hb := hbounds i
    change certs.length = hi + 1 - lo at hlen
    omega
  let f (i : Fin k) := certs[n + (i : ℕ) - lo]'(hindex i)
  have hfactor (i : Fin k) : (f i).Prime ∧ f i ∣ n + (i : ℕ) := by
    have hs := hcerts (n + (i : ℕ) - lo) (hindex i)
    change (f i).Prime ∧ f i ∣ lo + (n + (i : ℕ) - lo) at hs
    have hadd : lo + (n + (i : ℕ) - lo) = n + (i : ℕ) := by
      have := (hbounds i).1
      omega
    simpa only [hadd] using hs
  have hsmall (i : Fin k) (hiT : i ∈ T) : f i < K :=
    (hsmooth i hiT (f i) (hfactor i).1 (hfactor i).2).trans_le hkK
  apply Finset.card_le_card_of_injOn f
  · intro i hiT
    have hn0 : n + (i : ℕ) ≠ 0 := by have := (hcomp i).1; omega
    exact Finset.mem_biUnion.mpr ⟨i, hiT, Nat.mem_primeFactors.mpr ⟨(hfactor i).1, (hfactor i).2, hn0⟩⟩
  · intro i hiT j hjT heq
    have hidx_eq := filter_getElem_inj hnodup (hindex i) (hindex j) (hsmall i hiT) (hsmall j hjT) heq
    have hbi := (hbounds i).1
    have hbj := (hbounds j).1
    exact Fin.ext (by omega)

/-!
Factored enumeration of possible exceptional run members. The earlier
length-at-most-thirteen proof by @linche89 (#26301) checked the composite
divisors of a fixed least common multiple. This variant proves coverage
uniformly from a list of prime powers rather than enumerating integers
up to that least common multiple.
-/

private def factoredValue (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun q => q.1 ^ q.2).prod

private def divisorKeys : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | q :: qs =>
    (List.range (q.2 + 1)).flatMap fun e => (divisorKeys qs).map fun d => q.1 ^ e * d

private theorem mem_divisorKeys_of_dvd {factors : List (ℕ × ℕ)}
    (hprime : ∀ q ∈ factors, q.1.Prime) {d : ℕ} (hd : d ∣ factoredValue factors) :
    d ∈ divisorKeys factors := by
  induction factors generalizing d with
  | nil =>
      have heq : d = 1 := Nat.dvd_one.mp (by simpa [factoredValue] using hd)
      simp [heq, divisorKeys]
  | cons q qs ih =>
      have hprod : d ∣ q.1 ^ q.2 * factoredValue qs := by
        simpa [factoredValue] using hd
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hprod
      obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow (hprime q (by simp))).mp ha
      rw [heq, divisorKeys]
      refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
      refine List.mem_map.mpr ⟨b, ih ?_ hb, rfl⟩
      intro r hr
      exact hprime r (List.mem_cons_of_mem _ hr)

private def compositeDivisorKeys (factors : List (ℕ × ℕ)) : List ℕ :=
  (divisorKeys factors).filter fun d => decide (d ≠ 1 ∧ d ∉ factors.map Prod.fst)

private theorem mem_compositeDivisorKeys_of_dvd {factors : List (ℕ × ℕ)}
    (hprime : ∀ q ∈ factors, q.1.Prime) {d : ℕ}
    (hd : d ∣ factoredValue factors) (hc : d.Composite) :
    d ∈ compositeDivisorKeys factors := by
  have hne : d ≠ 1 := by have := hc.1; omega
  have hnot : d ∉ factors.map Prod.fst := by
    intro h
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
    exact hc.2 (heq ▸ hprime q hq)
  exact List.mem_filter.mpr ⟨mem_divisorKeys_of_dvd hprime hd, decide_eq_true ⟨hne, hnot⟩⟩

private def factoredLCM29 : List (ℕ × ℕ) :=
  [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]

private theorem lcm29_eq : (Finset.Ico 1 29).lcm id = factoredValue factoredLCM29 := by
  decide

private theorem factorPrimes29 : ∀ pair ∈ factoredLCM29, pair.1.Prime := by
  intro pair hpair
  simp only [factoredLCM29, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def EntryReady (entry : Entry) : Prop :=
  ∃ primeOK : ℕ → Bool, (∀ q, primeOK q = true → q.Prime) ∧
    checkEntryWith primeOK 29 entry = true

private theorem readyRows {primeOK : ℕ → Bool} {rows : List Entry}
    (primeSound : ∀ q, primeOK q = true → q.Prime)
    (hchecked : rows.all (checkEntryWith primeOK 29) = true) :
    ∀ entry ∈ rows, EntryReady entry := by
  intro entry hm
  exact ⟨primeOK, primeSound, List.all_eq_true.mp hchecked entry hm⟩

private theorem readyAppend {left right : List Entry}
    (hleft : ∀ entry ∈ left, EntryReady entry) (hright : ∀ entry ∈ right, EntryReady entry) :
    ∀ entry ∈ left ++ right, EntryReady entry := by
  intro entry hm
  rcases List.mem_append.mp hm with hl | hr
  · exact hleft entry hl
  · exact hright entry hr

private theorem hall29FromRows (rows : List Entry)
    (hkeys : rows.map Prod.fst = compositeDivisorKeys factoredLCM29)
    (hready : ∀ entry ∈ rows, EntryReady entry) {n k : ℕ} (hk : k ≤ 29)
    (hcomp : ∀ i : Fin k, (n + i).Composite) (T : Finset (Fin k))
    (hsmooth : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) :
    T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card := by
  by_contra hbad
  rw [not_le] at hbad
  have hn0 (i : Fin k) : n + (i : ℕ) ≠ 0 := by have := (hcomp i).1; omega
  obtain ⟨m, _, hdiv⟩ := exists_hall_failure_divisor hk hn0 T hbad
  rw [lcm29_eq] at hdiv
  have hkey : n + (m : ℕ) ∈ rows.map Prod.fst :=
    hkeys.symm ▸ mem_compositeDivisorKeys_of_dvd factorPrimes29 hdiv (hcomp m)
  obtain ⟨⟨d, pL, pR, certs⟩, hmem, hd⟩ := List.mem_map.mp hkey
  dsimp only at hd
  subst d
  obtain ⟨primeOK, hprime, hchecked⟩ := hready _ hmem
  exact (not_lt_of_ge (hall_of_checked_entry_with hprime hk hcomp T hsmooth m hchecked)) hbad

-- Each digit stores four payload bits and one continuation bit. Eleven
-- digits suffice for a signed difference of primes below 2^40.
private def packedNat : ℕ → ℕ → ℕ × ℕ
  | 0, word => (0, word)
  | fuel + 1, word =>
    let b := word % 32
    let rest := word / 32
    if b < 16 then (b, rest)
    else
      let (n, tail) := packedNat fuel rest
      (b - 16 + 16 * n, tail)

private def packedFactors : ℕ → ℕ → List ℕ × ℕ
  | 0, word => ([], word)
  | n + 1, word =>
    let (q, rest) := packedNat 11 word
    let (qs, tail) := packedFactors n rest
    (q :: qs, tail)

-- The stream is a preorder traversal. Each prime is described relative to
-- its parent. The largest prime factor of p-1 is recovered from the others.
private def packedLucasTree : ℕ → ℕ → ℕ → ℕ → LucasPrimeIndex × ℕ
  | 0, _, _, word => (.empty, word)
  | depth + 1, n, parent, word =>
    if n = 0 then (.empty, word)
    else
      let (delta, rest) := packedNat 11 word
      let p := if delta % 2 = 0 then parent + delta / 2 else parent - (delta / 2 + 1)
      let (a, rest) := packedNat 11 rest
      let (count, rest) := packedNat 11 rest
      let (fs, rest) := packedFactors count rest
      let c := (p, a, fs ++ [(p - 1) / fs.prod])
      let (left, rest) := packedLucasTree depth (n / 2) p rest
      let (right, rest) := packedLucasTree depth (n - n / 2 - 1) p rest
      (.node c left right, rest)

private def packedLucasIndex (n base word : ℕ) : LucasPrimeIndex :=
  (packedLucasTree 5 n base word).1

private def lx0n162 : LucasPrimeIndex :=
  .node (769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3])
    (.node (499, 7, [2, 3, 83])
    (.node (379, 2, [2, 3, 3, 3, 7])
    (.node (313, 10, [2, 2, 2, 3, 13]) (.node (281, 3, [2, 2, 2, 5, 7]) (.node (269, 2, [2, 2, 67]) (.node (263, 5, [2, 131]) (.node (257, 3, [2, 2, 2, 2, 2, 2, 2, 2]) (.empty) (.empty)) (.empty)) (.node (277, 5, [2, 2, 3, 23]) (.node (271, 6, [2, 3, 3, 3, 5]) (.empty) (.empty)) (.empty))) (.node (307, 5, [2, 3, 3, 17]) (.node (293, 2, [2, 2, 73]) (.node (283, 3, [2, 3, 47]) (.empty) (.empty)) (.empty)) (.node (311, 17, [2, 5, 31]) (.empty) (.empty)))) (.node (349, 2, [2, 2, 3, 29]) (.node (337, 10, [2, 2, 2, 2, 3, 7]) (.node (331, 3, [2, 3, 5, 11]) (.node (317, 2, [2, 2, 79]) (.empty) (.empty)) (.empty)) (.node (347, 2, [2, 173]) (.empty) (.empty))) (.node (367, 6, [2, 3, 61]) (.node (359, 7, [2, 179]) (.node (353, 3, [2, 2, 2, 2, 2, 11]) (.empty) (.empty)) (.empty)) (.node (373, 2, [2, 2, 3, 31]) (.empty) (.empty)))))
    (.node (439, 15, [2, 3, 73]) (.node (409, 21, [2, 2, 2, 3, 17]) (.node (397, 5, [2, 2, 3, 3, 11]) (.node (389, 2, [2, 2, 97]) (.node (383, 5, [2, 191]) (.empty) (.empty)) (.empty)) (.node (401, 3, [2, 2, 2, 2, 5, 5]) (.empty) (.empty))) (.node (431, 7, [2, 5, 43]) (.node (421, 2, [2, 2, 3, 5, 7]) (.node (419, 2, [2, 11, 19]) (.empty) (.empty)) (.empty)) (.node (433, 5, [2, 2, 2, 2, 3, 3, 3]) (.empty) (.empty)))) (.node (463, 3, [2, 3, 7, 11]) (.node (457, 13, [2, 2, 2, 3, 19]) (.node (449, 3, [2, 2, 2, 2, 2, 2, 7]) (.node (443, 2, [2, 13, 17]) (.empty) (.empty)) (.empty)) (.node (461, 2, [2, 2, 5, 23]) (.empty) (.empty))) (.node (487, 3, [2, 3, 3, 3, 3, 3]) (.node (479, 13, [2, 239]) (.node (467, 2, [2, 233]) (.empty) (.empty)) (.empty)) (.node (491, 2, [2, 5, 7, 7]) (.empty) (.empty))))))
    (.node (641, 3, [2, 2, 2, 2, 2, 2, 2, 5])
    (.node (577, 5, [2, 2, 2, 2, 2, 2, 3, 3]) (.node (547, 2, [2, 3, 7, 13]) (.node (521, 3, [2, 2, 2, 5, 13]) (.node (509, 2, [2, 2, 127]) (.node (503, 5, [2, 251]) (.empty) (.empty)) (.empty)) (.node (541, 2, [2, 2, 3, 3, 3, 5]) (.node (523, 2, [2, 3, 3, 29]) (.empty) (.empty)) (.empty))) (.node (569, 3, [2, 2, 2, 71]) (.node (563, 2, [2, 281]) (.node (557, 2, [2, 2, 139]) (.empty) (.empty)) (.empty)) (.node (571, 3, [2, 3, 5, 19]) (.empty) (.empty)))) (.node (607, 3, [2, 3, 101]) (.node (599, 7, [2, 13, 23]) (.node (593, 3, [2, 2, 2, 2, 37]) (.node (587, 2, [2, 293]) (.empty) (.empty)) (.empty)) (.node (601, 7, [2, 2, 2, 3, 5, 5]) (.empty) (.empty))) (.node (619, 2, [2, 3, 103]) (.node (617, 3, [2, 2, 2, 7, 11]) (.node (613, 2, [2, 2, 3, 3, 17]) (.empty) (.empty)) (.empty)) (.node (631, 3, [2, 3, 3, 5, 7]) (.empty) (.empty)))))
    (.node (701, 2, [2, 2, 5, 5, 7]) (.node (661, 2, [2, 2, 3, 5, 11]) (.node (653, 2, [2, 2, 163]) (.node (647, 5, [2, 17, 19]) (.node (643, 11, [2, 3, 107]) (.empty) (.empty)) (.empty)) (.node (659, 2, [2, 7, 47]) (.empty) (.empty))) (.node (683, 5, [2, 11, 31]) (.node (677, 2, [2, 2, 13, 13]) (.node (673, 5, [2, 2, 2, 2, 2, 3, 7]) (.empty) (.empty)) (.empty)) (.node (691, 3, [2, 3, 5, 23]) (.empty) (.empty)))) (.node (739, 3, [2, 3, 3, 41]) (.node (727, 5, [2, 3, 11, 11]) (.node (719, 11, [2, 359]) (.node (709, 2, [2, 2, 3, 59]) (.empty) (.empty)) (.empty)) (.node (733, 6, [2, 2, 3, 61]) (.empty) (.empty))) (.node (757, 2, [2, 2, 3, 3, 3, 7]) (.node (751, 3, [2, 3, 5, 5, 5]) (.node (743, 5, [2, 7, 53]) (.empty) (.empty)) (.empty)) (.node (761, 6, [2, 2, 2, 5, 19]) (.empty) (.empty)))))))
    (.node (1051, 7, [2, 3, 5, 5, 7])
    (.node (919, 7, [2, 3, 3, 3, 17])
    (.node (853, 2, [2, 2, 3, 71]) (.node (821, 2, [2, 2, 5, 41]) (.node (797, 2, [2, 2, 199]) (.node (787, 2, [2, 3, 131]) (.node (773, 2, [2, 2, 193]) (.empty) (.empty)) (.empty)) (.node (811, 3, [2, 3, 3, 3, 3, 5]) (.node (809, 3, [2, 2, 2, 101]) (.empty) (.empty)) (.empty))) (.node (829, 2, [2, 2, 3, 3, 23]) (.node (827, 2, [2, 7, 59]) (.node (823, 3, [2, 3, 137]) (.empty) (.empty)) (.empty)) (.node (839, 11, [2, 419]) (.empty) (.empty)))) (.node (881, 3, [2, 2, 2, 2, 5, 11]) (.node (863, 5, [2, 431]) (.node (859, 2, [2, 3, 11, 13]) (.node (857, 3, [2, 2, 2, 107]) (.empty) (.empty)) (.empty)) (.node (877, 2, [2, 2, 3, 73]) (.empty) (.empty))) (.node (907, 2, [2, 3, 151]) (.node (887, 5, [2, 443]) (.node (883, 2, [2, 3, 3, 7, 7]) (.empty) (.empty)) (.empty)) (.node (911, 17, [2, 5, 7, 13]) (.empty) (.empty)))))
    (.node (991, 6, [2, 3, 3, 5, 11]) (.node (953, 3, [2, 2, 2, 7, 17]) (.node (941, 2, [2, 2, 5, 47]) (.node (937, 5, [2, 2, 2, 3, 3, 13]) (.node (929, 3, [2, 2, 2, 2, 2, 29]) (.empty) (.empty)) (.empty)) (.node (947, 2, [2, 11, 43]) (.empty) (.empty))) (.node (977, 3, [2, 2, 2, 2, 61]) (.node (971, 6, [2, 5, 97]) (.node (967, 5, [2, 3, 7, 23]) (.empty) (.empty)) (.empty)) (.node (983, 5, [2, 491]) (.empty) (.empty)))) (.node (1021, 10, [2, 2, 3, 5, 17]) (.node (1013, 3, [2, 2, 11, 23]) (.node (1009, 11, [2, 2, 2, 2, 3, 3, 7]) (.node (997, 7, [2, 2, 3, 83]) (.empty) (.empty)) (.empty)) (.node (1019, 2, [2, 509]) (.empty) (.empty))) (.node (1039, 3, [2, 3, 173]) (.node (1033, 5, [2, 2, 2, 3, 43]) (.node (1031, 14, [2, 5, 103]) (.empty) (.empty)) (.empty)) (.node (1049, 3, [2, 2, 2, 131]) (.empty) (.empty))))))
    (.node (1201, 11, [2, 2, 2, 2, 3, 5, 5])
    (.node (1117, 2, [2, 2, 3, 3, 31]) (.node (1091, 2, [2, 5, 109]) (.node (1069, 6, [2, 2, 3, 89]) (.node (1063, 3, [2, 3, 3, 59]) (.node (1061, 2, [2, 2, 5, 53]) (.empty) (.empty)) (.empty)) (.node (1087, 3, [2, 3, 181]) (.empty) (.empty))) (.node (1103, 5, [2, 19, 29]) (.node (1097, 3, [2, 2, 2, 137]) (.node (1093, 5, [2, 2, 3, 7, 13]) (.empty) (.empty)) (.empty)) (.node (1109, 2, [2, 2, 277]) (.empty) (.empty)))) (.node (1163, 5, [2, 7, 83]) (.node (1151, 17, [2, 5, 5, 23]) (.node (1129, 11, [2, 2, 2, 3, 47]) (.node (1123, 2, [2, 3, 11, 17]) (.empty) (.empty)) (.empty)) (.node (1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]) (.empty) (.empty))) (.node (1187, 2, [2, 593]) (.node (1181, 7, [2, 2, 5, 59]) (.node (1171, 2, [2, 3, 3, 5, 13]) (.empty) (.empty)) (.empty)) (.node (1193, 3, [2, 2, 2, 149]) (.empty) (.empty)))))
    (.node (1279, 3, [2, 3, 3, 71]) (.node (1231, 3, [2, 3, 5, 41]) (.node (1223, 5, [2, 13, 47]) (.node (1217, 3, [2, 2, 2, 2, 2, 2, 19]) (.node (1213, 2, [2, 2, 3, 101]) (.empty) (.empty)) (.empty)) (.node (1229, 2, [2, 2, 307]) (.empty) (.empty))) (.node (1259, 2, [2, 17, 37]) (.node (1249, 7, [2, 2, 2, 2, 2, 3, 13]) (.node (1237, 2, [2, 2, 3, 103]) (.empty) (.empty)) (.empty)) (.node (1277, 2, [2, 2, 11, 29]) (.empty) (.empty)))) (.node (1301, 2, [2, 2, 5, 5, 13]) (.node (1291, 2, [2, 3, 5, 43]) (.node (1289, 6, [2, 2, 2, 7, 23]) (.node (1283, 2, [2, 641]) (.empty) (.empty)) (.empty)) (.node (1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]) (.empty) (.empty))) (.node (1319, 13, [2, 659]) (.node (1307, 2, [2, 653]) (.node (1303, 6, [2, 3, 7, 31]) (.empty) (.empty)) (.empty)) (.node (1321, 13, [2, 2, 2, 3, 5, 11]) (.empty) (.empty)))))))

private def lx163n161 : LucasPrimeIndex :=
  .node (1973, 2, [2, 2, 17, 29])
    (.node (1627, 3, [2, 3, 271])
    (.node (1493, 2, [2, 2, 373])
    (.node (1439, 7, [2, 719]) (.node (1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]) (.node (1373, 2, [2, 2, 7, 7, 7]) (.node (1367, 5, [2, 683]) (.node (1361, 3, [2, 2, 2, 2, 5, 17]) (.empty) (.empty)) (.empty)) (.node (1399, 13, [2, 3, 233]) (.node (1381, 2, [2, 2, 3, 5, 23]) (.empty) (.empty)) (.empty))) (.node (1429, 6, [2, 2, 3, 7, 17]) (.node (1427, 2, [2, 23, 31]) (.node (1423, 3, [2, 3, 3, 79]) (.empty) (.empty)) (.empty)) (.node (1433, 3, [2, 2, 2, 179]) (.empty) (.empty)))) (.node (1471, 6, [2, 3, 5, 7, 7]) (.node (1453, 2, [2, 2, 3, 11, 11]) (.node (1451, 2, [2, 5, 5, 29]) (.node (1447, 3, [2, 3, 241]) (.empty) (.empty)) (.empty)) (.node (1459, 3, [2, 3, 3, 3, 3, 3, 3]) (.empty) (.empty))) (.node (1487, 5, [2, 743]) (.node (1483, 2, [2, 3, 13, 19]) (.node (1481, 3, [2, 2, 2, 5, 37]) (.empty) (.empty)) (.empty)) (.node (1489, 14, [2, 2, 2, 2, 3, 31]) (.empty) (.empty)))))
    (.node (1571, 2, [2, 5, 157]) (.node (1543, 5, [2, 3, 257]) (.node (1523, 2, [2, 761]) (.node (1511, 11, [2, 5, 151]) (.node (1499, 2, [2, 7, 107]) (.empty) (.empty)) (.empty)) (.node (1531, 2, [2, 3, 3, 5, 17]) (.empty) (.empty))) (.node (1559, 19, [2, 19, 41]) (.node (1553, 3, [2, 2, 2, 2, 97]) (.node (1549, 2, [2, 2, 3, 3, 43]) (.empty) (.empty)) (.empty)) (.node (1567, 3, [2, 3, 3, 3, 29]) (.empty) (.empty)))) (.node (1607, 5, [2, 11, 73]) (.node (1597, 11, [2, 2, 3, 7, 19]) (.node (1583, 5, [2, 7, 113]) (.node (1579, 3, [2, 3, 263]) (.empty) (.empty)) (.empty)) (.node (1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]) (.empty) (.empty))) (.node (1619, 2, [2, 809]) (.node (1613, 3, [2, 2, 13, 31]) (.node (1609, 7, [2, 2, 2, 3, 67]) (.empty) (.empty)) (.empty)) (.node (1621, 2, [2, 2, 3, 3, 3, 3, 5]) (.empty) (.empty))))))
    (.node (1789, 6, [2, 2, 3, 149])
    (.node (1721, 3, [2, 2, 2, 5, 43]) (.node (1669, 2, [2, 2, 3, 139]) (.node (1663, 3, [2, 3, 277]) (.node (1657, 11, [2, 2, 2, 3, 3, 23]) (.node (1637, 2, [2, 2, 409]) (.empty) (.empty)) (.empty)) (.node (1667, 2, [2, 7, 7, 17]) (.empty) (.empty))) (.node (1699, 3, [2, 3, 283]) (.node (1697, 3, [2, 2, 2, 2, 2, 53]) (.node (1693, 2, [2, 2, 3, 3, 47]) (.empty) (.empty)) (.empty)) (.node (1709, 3, [2, 2, 7, 61]) (.empty) (.empty)))) (.node (1753, 7, [2, 2, 2, 3, 73]) (.node (1741, 2, [2, 2, 3, 5, 29]) (.node (1733, 2, [2, 2, 433]) (.node (1723, 3, [2, 3, 7, 41]) (.empty) (.empty)) (.empty)) (.node (1747, 2, [2, 3, 3, 97]) (.empty) (.empty))) (.node (1783, 10, [2, 3, 3, 3, 3, 11]) (.node (1777, 5, [2, 2, 2, 2, 3, 37]) (.node (1759, 6, [2, 3, 293]) (.empty) (.empty)) (.empty)) (.node (1787, 2, [2, 19, 47]) (.empty) (.empty)))))
    (.node (1877, 2, [2, 2, 7, 67]) (.node (1847, 5, [2, 13, 71]) (.node (1823, 5, [2, 911]) (.node (1811, 6, [2, 5, 181]) (.node (1801, 11, [2, 2, 2, 3, 3, 5, 5]) (.empty) (.empty)) (.empty)) (.node (1831, 3, [2, 3, 5, 61]) (.empty) (.empty))) (.node (1871, 14, [2, 5, 11, 17]) (.node (1867, 2, [2, 3, 311]) (.node (1861, 2, [2, 2, 3, 5, 31]) (.empty) (.empty)) (.empty)) (.node (1873, 10, [2, 2, 2, 2, 3, 3, 13]) (.empty) (.empty)))) (.node (1913, 3, [2, 2, 2, 239]) (.node (1901, 2, [2, 2, 5, 5, 19]) (.node (1889, 3, [2, 2, 2, 2, 2, 59]) (.node (1879, 6, [2, 3, 313]) (.empty) (.empty)) (.empty)) (.node (1907, 2, [2, 953]) (.empty) (.empty))) (.node (1949, 2, [2, 2, 487]) (.node (1933, 5, [2, 2, 3, 7, 23]) (.node (1931, 2, [2, 5, 193]) (.empty) (.empty)) (.empty)) (.node (1951, 3, [2, 3, 5, 5, 13]) (.empty) (.empty)))))))
    (.node (2281, 7, [2, 2, 2, 3, 5, 19])
    (.node (2113, 5, [2, 2, 2, 2, 2, 2, 3, 11])
    (.node (2039, 7, [2, 1019]) (.node (2003, 5, [2, 7, 11, 13]) (.node (1993, 5, [2, 2, 2, 3, 83]) (.node (1987, 2, [2, 3, 331]) (.node (1979, 2, [2, 23, 43]) (.empty) (.empty)) (.empty)) (.node (1999, 3, [2, 3, 3, 3, 37]) (.node (1997, 2, [2, 2, 499]) (.empty) (.empty)) (.empty))) (.node (2027, 2, [2, 1013]) (.node (2017, 5, [2, 2, 2, 2, 2, 3, 3, 7]) (.node (2011, 3, [2, 3, 5, 67]) (.empty) (.empty)) (.empty)) (.node (2029, 2, [2, 2, 3, 13, 13]) (.empty) (.empty)))) (.node (2083, 2, [2, 3, 347]) (.node (2069, 2, [2, 2, 11, 47]) (.node (2063, 5, [2, 1031]) (.node (2053, 2, [2, 2, 3, 3, 3, 19]) (.empty) (.empty)) (.empty)) (.node (2081, 3, [2, 2, 2, 2, 2, 5, 13]) (.empty) (.empty))) (.node (2099, 2, [2, 1049]) (.node (2089, 7, [2, 2, 2, 3, 3, 29]) (.node (2087, 5, [2, 7, 149]) (.empty) (.empty)) (.empty)) (.node (2111, 7, [2, 5, 211]) (.empty) (.empty)))))
    (.node (2207, 5, [2, 1103]) (.node (2143, 3, [2, 3, 3, 7, 17]) (.node (2137, 10, [2, 2, 2, 3, 89]) (.node (2131, 2, [2, 3, 5, 71]) (.node (2129, 3, [2, 2, 2, 2, 7, 19]) (.empty) (.empty)) (.empty)) (.node (2141, 2, [2, 2, 5, 107]) (.empty) (.empty))) (.node (2179, 7, [2, 3, 3, 11, 11]) (.node (2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]) (.node (2153, 3, [2, 2, 2, 269]) (.empty) (.empty)) (.empty)) (.node (2203, 5, [2, 3, 367]) (.empty) (.empty)))) (.node (2243, 2, [2, 19, 59]) (.node (2237, 2, [2, 2, 13, 43]) (.node (2221, 2, [2, 2, 3, 5, 37]) (.node (2213, 2, [2, 2, 7, 79]) (.empty) (.empty)) (.empty)) (.node (2239, 3, [2, 3, 373]) (.empty) (.empty))) (.node (2269, 2, [2, 2, 3, 3, 3, 3, 7]) (.node (2267, 2, [2, 11, 103]) (.node (2251, 7, [2, 3, 3, 5, 5, 5]) (.empty) (.empty)) (.empty)) (.node (2273, 3, [2, 2, 2, 2, 2, 71]) (.empty) (.empty))))))
    (.node (2417, 3, [2, 2, 2, 2, 151])
    (.node (2351, 13, [2, 5, 5, 47]) (.node (2311, 3, [2, 3, 5, 7, 11]) (.node (2297, 5, [2, 2, 2, 7, 41]) (.node (2293, 2, [2, 2, 3, 191]) (.node (2287, 19, [2, 3, 3, 127]) (.empty) (.empty)) (.empty)) (.node (2309, 2, [2, 2, 577]) (.empty) (.empty))) (.node (2341, 7, [2, 2, 3, 3, 5, 13]) (.node (2339, 2, [2, 7, 167]) (.node (2333, 2, [2, 2, 11, 53]) (.empty) (.empty)) (.empty)) (.node (2347, 3, [2, 3, 17, 23]) (.empty) (.empty)))) (.node (2383, 5, [2, 3, 397]) (.node (2377, 5, [2, 2, 2, 3, 3, 3, 11]) (.node (2371, 2, [2, 3, 5, 79]) (.node (2357, 2, [2, 2, 19, 31]) (.empty) (.empty)) (.empty)) (.node (2381, 3, [2, 2, 5, 7, 17]) (.empty) (.empty))) (.node (2399, 11, [2, 11, 109]) (.node (2393, 3, [2, 2, 2, 13, 23]) (.node (2389, 2, [2, 2, 3, 199]) (.empty) (.empty)) (.empty)) (.node (2411, 6, [2, 5, 241]) (.empty) (.empty)))))
    (.node (2521, 17, [2, 2, 2, 3, 3, 5, 7]) (.node (2459, 2, [2, 1229]) (.node (2441, 6, [2, 2, 2, 5, 61]) (.node (2437, 2, [2, 2, 3, 7, 29]) (.node (2423, 5, [2, 7, 173]) (.empty) (.empty)) (.empty)) (.node (2447, 5, [2, 1223]) (.empty) (.empty))) (.node (2477, 2, [2, 2, 619]) (.node (2473, 5, [2, 2, 2, 3, 103]) (.node (2467, 2, [2, 3, 3, 137]) (.empty) (.empty)) (.empty)) (.node (2503, 3, [2, 3, 3, 139]) (.empty) (.empty)))) (.node (2551, 6, [2, 3, 5, 5, 17]) (.node (2543, 5, [2, 31, 41]) (.node (2539, 2, [2, 3, 3, 3, 47]) (.node (2531, 2, [2, 5, 11, 23]) (.empty) (.empty)) (.empty)) (.node (2549, 2, [2, 2, 7, 7, 13]) (.empty) (.empty))) (.node (2591, 7, [2, 5, 7, 37]) (.node (2579, 2, [2, 1289]) (.node (2557, 2, [2, 2, 3, 3, 71]) (.empty) (.empty)) (.empty)) (.node (2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]) (.empty) (.empty)))))))

private def lx0n324 : LucasPrimeIndex := .node (1327, 3, [2, 3, 13, 17]) lx0n162 lx163n161

private def lx325n161 : LucasPrimeIndex :=
  .node (3257, 3, [2, 2, 2, 11, 37])
    (.node (2903, 5, [2, 1451])
    (.node (2741, 2, [2, 2, 5, 137])
    (.node (2687, 5, [2, 17, 79]) (.node (2659, 2, [2, 3, 443]) (.node (2633, 3, [2, 2, 2, 7, 47]) (.node (2621, 2, [2, 2, 5, 131]) (.node (2617, 5, [2, 2, 2, 3, 109]) (.empty) (.empty)) (.empty)) (.node (2657, 3, [2, 2, 2, 2, 2, 83]) (.node (2647, 3, [2, 3, 3, 3, 7, 7]) (.empty) (.empty)) (.empty))) (.node (2677, 2, [2, 2, 3, 223]) (.node (2671, 7, [2, 3, 5, 89]) (.node (2663, 5, [2, 11, 11, 11]) (.empty) (.empty)) (.empty)) (.node (2683, 2, [2, 3, 3, 149]) (.empty) (.empty)))) (.node (2711, 7, [2, 5, 271]) (.node (2699, 2, [2, 19, 71]) (.node (2693, 2, [2, 2, 673]) (.node (2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]) (.empty) (.empty)) (.empty)) (.node (2707, 2, [2, 3, 11, 41]) (.empty) (.empty))) (.node (2729, 3, [2, 2, 2, 11, 31]) (.node (2719, 3, [2, 3, 3, 151]) (.node (2713, 5, [2, 2, 2, 3, 113]) (.empty) (.empty)) (.empty)) (.node (2731, 3, [2, 3, 5, 7, 13]) (.empty) (.empty)))))
    (.node (2819, 2, [2, 1409]) (.node (2789, 2, [2, 2, 17, 41]) (.node (2767, 3, [2, 3, 461]) (.node (2753, 3, [2, 2, 2, 2, 2, 2, 43]) (.node (2749, 6, [2, 2, 3, 229]) (.empty) (.empty)) (.empty)) (.node (2777, 3, [2, 2, 2, 347]) (.empty) (.empty))) (.node (2801, 3, [2, 2, 2, 2, 5, 5, 7]) (.node (2797, 2, [2, 2, 3, 233]) (.node (2791, 6, [2, 3, 3, 5, 31]) (.empty) (.empty)) (.empty)) (.node (2803, 2, [2, 3, 467]) (.empty) (.empty)))) (.node (2857, 11, [2, 2, 2, 3, 7, 17]) (.node (2843, 2, [2, 7, 7, 29]) (.node (2837, 2, [2, 2, 709]) (.node (2833, 5, [2, 2, 2, 2, 3, 59]) (.empty) (.empty)) (.empty)) (.node (2851, 2, [2, 3, 5, 5, 19]) (.empty) (.empty))) (.node (2887, 5, [2, 3, 13, 37]) (.node (2879, 7, [2, 1439]) (.node (2861, 2, [2, 2, 5, 11, 13]) (.empty) (.empty)) (.empty)) (.node (2897, 3, [2, 2, 2, 2, 181]) (.empty) (.empty))))))
    (.node (3079, 6, [2, 3, 3, 3, 3, 19])
    (.node (2999, 17, [2, 1499]) (.node (2953, 13, [2, 2, 2, 3, 3, 41]) (.node (2927, 5, [2, 7, 11, 19]) (.node (2917, 5, [2, 2, 3, 3, 3, 3, 3, 3]) (.node (2909, 2, [2, 2, 727]) (.empty) (.empty)) (.empty)) (.node (2939, 2, [2, 13, 113]) (.empty) (.empty))) (.node (2969, 3, [2, 2, 2, 7, 53]) (.node (2963, 2, [2, 1481]) (.node (2957, 2, [2, 2, 739]) (.empty) (.empty)) (.empty)) (.node (2971, 10, [2, 3, 3, 3, 5, 11]) (.empty) (.empty)))) (.node (3037, 2, [2, 2, 3, 11, 23]) (.node (3019, 2, [2, 3, 503]) (.node (3011, 2, [2, 5, 7, 43]) (.node (3001, 14, [2, 2, 2, 3, 5, 5, 5]) (.empty) (.empty)) (.empty)) (.node (3023, 5, [2, 1511]) (.empty) (.empty))) (.node (3061, 6, [2, 2, 3, 3, 5, 17]) (.node (3049, 11, [2, 2, 2, 3, 127]) (.node (3041, 3, [2, 2, 2, 2, 2, 5, 19]) (.empty) (.empty)) (.empty)) (.node (3067, 2, [2, 3, 7, 73]) (.empty) (.empty)))))
    (.node (3181, 7, [2, 2, 3, 5, 53]) (.node (3121, 7, [2, 2, 2, 2, 3, 5, 13]) (.node (3109, 6, [2, 2, 3, 7, 37]) (.node (3089, 3, [2, 2, 2, 2, 193]) (.node (3083, 2, [2, 23, 67]) (.empty) (.empty)) (.empty)) (.node (3119, 7, [2, 1559]) (.empty) (.empty))) (.node (3167, 5, [2, 1583]) (.node (3163, 3, [2, 3, 17, 31]) (.node (3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]) (.empty) (.empty)) (.empty)) (.node (3169, 7, [2, 2, 2, 2, 2, 3, 3, 11]) (.empty) (.empty)))) (.node (3217, 5, [2, 2, 2, 2, 3, 67]) (.node (3203, 2, [2, 1601]) (.node (3191, 11, [2, 5, 11, 29]) (.node (3187, 2, [2, 3, 3, 3, 59]) (.empty) (.empty)) (.empty)) (.node (3209, 3, [2, 2, 2, 401]) (.empty) (.empty))) (.node (3251, 6, [2, 5, 5, 5, 13]) (.node (3229, 6, [2, 2, 3, 269]) (.node (3221, 10, [2, 2, 5, 7, 23]) (.empty) (.empty)) (.empty)) (.node (3253, 2, [2, 2, 3, 271]) (.empty) (.empty)))))))
    (.node (3581, 2, [2, 2, 5, 179])
    (.node (3433, 5, [2, 2, 2, 3, 11, 13])
    (.node (3343, 5, [2, 3, 557]) (.node (3313, 10, [2, 2, 2, 2, 3, 3, 23]) (.node (3299, 2, [2, 17, 97]) (.node (3271, 3, [2, 3, 5, 109]) (.node (3259, 3, [2, 3, 3, 181]) (.empty) (.empty)) (.empty)) (.node (3307, 2, [2, 3, 19, 29]) (.node (3301, 6, [2, 2, 3, 5, 5, 11]) (.empty) (.empty)) (.empty))) (.node (3329, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13]) (.node (3323, 2, [2, 11, 151]) (.node (3319, 6, [2, 3, 7, 79]) (.empty) (.empty)) (.empty)) (.node (3331, 3, [2, 3, 3, 5, 37]) (.empty) (.empty)))) (.node (3373, 5, [2, 2, 3, 281]) (.node (3361, 22, [2, 2, 2, 2, 2, 3, 5, 7]) (.node (3359, 11, [2, 23, 73]) (.node (3347, 2, [2, 7, 239]) (.empty) (.empty)) (.empty)) (.node (3371, 2, [2, 5, 337]) (.empty) (.empty))) (.node (3407, 5, [2, 13, 131]) (.node (3391, 3, [2, 3, 5, 113]) (.node (3389, 3, [2, 2, 7, 11, 11]) (.empty) (.empty)) (.empty)) (.node (3413, 2, [2, 2, 853]) (.empty) (.empty)))))
    (.node (3517, 2, [2, 2, 3, 293]) (.node (3467, 2, [2, 1733]) (.node (3461, 2, [2, 2, 5, 173]) (.node (3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]) (.node (3449, 3, [2, 2, 2, 431]) (.empty) (.empty)) (.empty)) (.node (3463, 3, [2, 3, 577]) (.empty) (.empty))) (.node (3499, 2, [2, 3, 11, 53]) (.node (3491, 2, [2, 5, 349]) (.node (3469, 2, [2, 2, 3, 17, 17]) (.empty) (.empty)) (.empty)) (.node (3511, 7, [2, 3, 3, 3, 5, 13]) (.empty) (.empty)))) (.node (3541, 7, [2, 2, 3, 5, 59]) (.node (3533, 2, [2, 2, 883]) (.node (3529, 17, [2, 2, 2, 3, 3, 7, 7]) (.node (3527, 5, [2, 41, 43]) (.empty) (.empty)) (.empty)) (.node (3539, 2, [2, 29, 61]) (.empty) (.empty))) (.node (3559, 3, [2, 3, 593]) (.node (3557, 2, [2, 2, 7, 127]) (.node (3547, 2, [2, 3, 3, 197]) (.empty) (.empty)) (.empty)) (.node (3571, 2, [2, 3, 5, 7, 17]) (.empty) (.empty))))))
    (.node (3739, 7, [2, 3, 7, 89])
    (.node (3659, 2, [2, 31, 59]) (.node (3617, 3, [2, 2, 2, 2, 2, 113]) (.node (3607, 5, [2, 3, 601]) (.node (3593, 3, [2, 2, 2, 449]) (.node (3583, 3, [2, 3, 3, 199]) (.empty) (.empty)) (.empty)) (.node (3613, 2, [2, 2, 3, 7, 43]) (.empty) (.empty))) (.node (3637, 2, [2, 2, 3, 3, 101]) (.node (3631, 15, [2, 3, 5, 11, 11]) (.node (3623, 5, [2, 1811]) (.empty) (.empty)) (.empty)) (.node (3643, 2, [2, 3, 607]) (.empty) (.empty)))) (.node (3697, 5, [2, 2, 2, 2, 3, 7, 11]) (.node (3677, 2, [2, 2, 919]) (.node (3673, 5, [2, 2, 2, 3, 3, 3, 17]) (.node (3671, 13, [2, 5, 367]) (.empty) (.empty)) (.empty)) (.node (3691, 2, [2, 3, 3, 5, 41]) (.empty) (.empty))) (.node (3727, 3, [2, 3, 3, 3, 3, 23]) (.node (3709, 2, [2, 2, 3, 3, 103]) (.node (3701, 2, [2, 2, 5, 5, 37]) (.empty) (.empty)) (.empty)) (.node (3733, 2, [2, 2, 3, 311]) (.empty) (.empty)))))
    (.node (3833, 3, [2, 2, 2, 479]) (.node (3793, 5, [2, 2, 2, 2, 3, 79]) (.node (3769, 7, [2, 2, 2, 3, 157]) (.node (3767, 5, [2, 7, 269]) (.node (3761, 3, [2, 2, 2, 2, 5, 47]) (.empty) (.empty)) (.empty)) (.node (3779, 2, [2, 1889]) (.empty) (.empty))) (.node (3821, 3, [2, 2, 5, 191]) (.node (3803, 2, [2, 1901]) (.node (3797, 2, [2, 2, 13, 73]) (.empty) (.empty)) (.empty)) (.node (3823, 3, [2, 3, 7, 7, 13]) (.empty) (.empty)))) (.node (3877, 2, [2, 2, 3, 17, 19]) (.node (3853, 2, [2, 2, 3, 3, 107]) (.node (3851, 2, [2, 5, 5, 7, 11]) (.node (3847, 5, [2, 3, 641]) (.empty) (.empty)) (.empty)) (.node (3863, 5, [2, 1931]) (.empty) (.empty))) (.node (3907, 2, [2, 3, 3, 7, 31]) (.node (3889, 11, [2, 2, 2, 2, 3, 3, 3, 3, 3]) (.node (3881, 13, [2, 2, 2, 5, 97]) (.empty) (.empty)) (.empty)) (.node (3911, 13, [2, 5, 17, 23]) (.empty) (.empty)))))))

private def lx487n161 : LucasPrimeIndex :=
  .node (4603, 2, [2, 3, 13, 59])
    (.node (4253, 2, [2, 2, 1063])
    (.node (4091, 2, [2, 5, 409])
    (.node (4007, 5, [2, 2003]) (.node (3947, 2, [2, 1973]) (.node (3929, 3, [2, 2, 2, 491]) (.node (3923, 2, [2, 37, 53]) (.node (3919, 3, [2, 3, 653]) (.empty) (.empty)) (.empty)) (.node (3943, 3, [2, 3, 3, 3, 73]) (.node (3931, 2, [2, 3, 5, 131]) (.empty) (.empty)) (.empty))) (.node (4001, 3, [2, 2, 2, 2, 2, 5, 5, 5]) (.node (3989, 2, [2, 2, 997]) (.node (3967, 6, [2, 3, 661]) (.empty) (.empty)) (.empty)) (.node (4003, 2, [2, 3, 23, 29]) (.empty) (.empty)))) (.node (4049, 3, [2, 2, 2, 2, 11, 23]) (.node (4021, 2, [2, 2, 3, 5, 67]) (.node (4019, 2, [2, 7, 7, 41]) (.node (4013, 2, [2, 2, 17, 59]) (.empty) (.empty)) (.empty)) (.node (4027, 3, [2, 3, 11, 61]) (.empty) (.empty))) (.node (4073, 3, [2, 2, 2, 509]) (.node (4057, 5, [2, 2, 2, 3, 13, 13]) (.node (4051, 10, [2, 3, 3, 3, 3, 5, 5]) (.empty) (.empty)) (.empty)) (.node (4079, 11, [2, 2039]) (.empty) (.empty)))))
    (.node (4159, 3, [2, 3, 3, 3, 7, 11]) (.node (4129, 13, [2, 2, 2, 2, 2, 3, 43]) (.node (4111, 12, [2, 3, 5, 137]) (.node (4099, 2, [2, 3, 683]) (.node (4093, 2, [2, 2, 3, 11, 31]) (.empty) (.empty)) (.empty)) (.node (4127, 5, [2, 2063]) (.empty) (.empty))) (.node (4153, 5, [2, 2, 2, 3, 173]) (.node (4139, 2, [2, 2069]) (.node (4133, 2, [2, 2, 1033]) (.empty) (.empty)) (.empty)) (.node (4157, 2, [2, 2, 1039]) (.empty) (.empty)))) (.node (4219, 2, [2, 3, 19, 37]) (.node (4211, 6, [2, 5, 421]) (.node (4201, 11, [2, 2, 2, 3, 5, 5, 7]) (.node (4177, 5, [2, 2, 2, 2, 3, 3, 29]) (.empty) (.empty)) (.empty)) (.node (4217, 3, [2, 2, 2, 17, 31]) (.empty) (.empty))) (.node (4241, 3, [2, 2, 2, 2, 5, 53]) (.node (4231, 3, [2, 3, 3, 5, 47]) (.node (4229, 2, [2, 2, 7, 151]) (.empty) (.empty)) (.empty)) (.node (4243, 2, [2, 3, 7, 101]) (.empty) (.empty))))))
    (.node (4441, 21, [2, 2, 2, 3, 5, 37])
    (.node (4339, 10, [2, 3, 3, 241]) (.node (4283, 2, [2, 2141]) (.node (4271, 7, [2, 5, 7, 61]) (.node (4261, 2, [2, 2, 3, 5, 71]) (.node (4259, 2, [2, 2129]) (.empty) (.empty)) (.empty)) (.node (4273, 5, [2, 2, 2, 2, 3, 89]) (.empty) (.empty))) (.node (4327, 3, [2, 3, 7, 103]) (.node (4297, 5, [2, 2, 2, 3, 179]) (.node (4289, 3, [2, 2, 2, 2, 2, 2, 67]) (.empty) (.empty)) (.empty)) (.node (4337, 3, [2, 2, 2, 2, 271]) (.empty) (.empty)))) (.node (4391, 14, [2, 5, 439]) (.node (4363, 2, [2, 3, 727]) (.node (4357, 2, [2, 2, 3, 3, 11, 11]) (.node (4349, 2, [2, 2, 1087]) (.empty) (.empty)) (.empty)) (.node (4373, 2, [2, 2, 1093]) (.empty) (.empty))) (.node (4421, 3, [2, 2, 5, 13, 17]) (.node (4409, 3, [2, 2, 2, 19, 29]) (.node (4397, 2, [2, 2, 7, 157]) (.empty) (.empty)) (.empty)) (.node (4423, 3, [2, 3, 11, 67]) (.empty) (.empty)))))
    (.node (4517, 2, [2, 2, 1129]) (.node (4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]) (.node (4457, 3, [2, 2, 2, 557]) (.node (4451, 2, [2, 5, 5, 89]) (.node (4447, 3, [2, 3, 3, 13, 19]) (.empty) (.empty)) (.empty)) (.node (4463, 5, [2, 23, 97]) (.empty) (.empty))) (.node (4507, 2, [2, 3, 751]) (.node (4493, 2, [2, 2, 1123]) (.node (4483, 2, [2, 3, 3, 3, 83]) (.empty) (.empty)) (.empty)) (.node (4513, 7, [2, 2, 2, 2, 2, 3, 47]) (.empty) (.empty)))) (.node (4561, 11, [2, 2, 2, 2, 3, 5, 19]) (.node (4547, 2, [2, 2273]) (.node (4523, 5, [2, 7, 17, 19]) (.node (4519, 3, [2, 3, 3, 251]) (.empty) (.empty)) (.empty)) (.node (4549, 6, [2, 2, 3, 379]) (.empty) (.empty))) (.node (4591, 11, [2, 3, 3, 3, 5, 17]) (.node (4583, 5, [2, 29, 79]) (.node (4567, 3, [2, 3, 761]) (.empty) (.empty)) (.empty)) (.node (4597, 5, [2, 2, 3, 383]) (.empty) (.empty)))))))
    (.node (4967, 5, [2, 13, 191])
    (.node (4789, 2, [2, 2, 3, 3, 7, 19])
    (.node (4691, 2, [2, 5, 7, 67]) (.node (4651, 3, [2, 3, 5, 5, 31]) (.node (4639, 3, [2, 3, 773]) (.node (4637, 2, [2, 2, 19, 61]) (.node (4621, 2, [2, 2, 3, 5, 7, 11]) (.empty) (.empty)) (.empty)) (.node (4649, 3, [2, 2, 2, 7, 83]) (.node (4643, 5, [2, 11, 211]) (.empty) (.empty)) (.empty))) (.node (4673, 3, [2, 2, 2, 2, 2, 2, 73]) (.node (4663, 3, [2, 3, 3, 7, 37]) (.node (4657, 15, [2, 2, 2, 2, 3, 97]) (.empty) (.empty)) (.empty)) (.node (4679, 11, [2, 2339]) (.empty) (.empty)))) (.node (4733, 5, [2, 2, 7, 13, 13]) (.node (4723, 2, [2, 3, 787]) (.node (4721, 6, [2, 2, 2, 2, 5, 59]) (.node (4703, 5, [2, 2351]) (.empty) (.empty)) (.empty)) (.node (4729, 17, [2, 2, 2, 3, 197]) (.empty) (.empty))) (.node (4783, 6, [2, 3, 797]) (.node (4759, 3, [2, 3, 13, 61]) (.node (4751, 19, [2, 5, 5, 5, 19]) (.empty) (.empty)) (.empty)) (.node (4787, 2, [2, 2393]) (.empty) (.empty)))))
    (.node (4889, 3, [2, 2, 2, 13, 47]) (.node (4817, 3, [2, 2, 2, 2, 7, 43]) (.node (4801, 7, [2, 2, 2, 2, 2, 2, 3, 5, 5]) (.node (4799, 7, [2, 2399]) (.node (4793, 3, [2, 2, 2, 599]) (.empty) (.empty)) (.empty)) (.node (4813, 2, [2, 2, 3, 401]) (.empty) (.empty))) (.node (4871, 11, [2, 5, 487]) (.node (4861, 11, [2, 2, 3, 3, 3, 3, 3, 5]) (.node (4831, 3, [2, 3, 5, 7, 23]) (.empty) (.empty)) (.empty)) (.node (4877, 2, [2, 2, 23, 53]) (.empty) (.empty)))) (.node (4933, 2, [2, 2, 3, 3, 137]) (.node (4919, 13, [2, 2459]) (.node (4909, 6, [2, 2, 3, 409]) (.node (4903, 3, [2, 3, 19, 43]) (.empty) (.empty)) (.empty)) (.node (4931, 6, [2, 5, 17, 29]) (.empty) (.empty))) (.node (4951, 6, [2, 3, 3, 5, 5, 11]) (.node (4943, 7, [2, 7, 353]) (.node (4937, 3, [2, 2, 2, 617]) (.empty) (.empty)) (.empty)) (.node (4957, 2, [2, 2, 3, 7, 59]) (.empty) (.empty))))))
    (.node (5113, 19, [2, 2, 2, 3, 3, 71])
    (.node (5023, 3, [2, 3, 3, 3, 3, 31]) (.node (4999, 3, [2, 3, 7, 7, 17]) (.node (4987, 2, [2, 3, 3, 277]) (.node (4973, 2, [2, 2, 11, 113]) (.node (4969, 11, [2, 2, 2, 3, 3, 3, 23]) (.empty) (.empty)) (.empty)) (.node (4993, 5, [2, 2, 2, 2, 2, 2, 2, 3, 13]) (.empty) (.empty))) (.node (5011, 2, [2, 3, 5, 167]) (.node (5009, 3, [2, 2, 2, 2, 313]) (.node (5003, 2, [2, 41, 61]) (.empty) (.empty)) (.empty)) (.node (5021, 3, [2, 2, 5, 251]) (.empty) (.empty)))) (.node (5081, 3, [2, 2, 2, 5, 127]) (.node (5059, 2, [2, 3, 3, 281]) (.node (5051, 2, [2, 5, 5, 101]) (.node (5039, 11, [2, 11, 229]) (.empty) (.empty)) (.empty)) (.node (5077, 2, [2, 2, 3, 3, 3, 47]) (.empty) (.empty))) (.node (5101, 6, [2, 2, 3, 5, 5, 17]) (.node (5099, 2, [2, 2549]) (.node (5087, 5, [2, 2543]) (.empty) (.empty)) (.empty)) (.node (5107, 2, [2, 3, 23, 37]) (.empty) (.empty)))))
    (.node (5227, 2, [2, 3, 13, 67]) (.node (5171, 2, [2, 5, 11, 47]) (.node (5153, 5, [2, 2, 2, 2, 2, 7, 23]) (.node (5147, 2, [2, 31, 83]) (.node (5119, 3, [2, 3, 853]) (.empty) (.empty)) (.empty)) (.node (5167, 6, [2, 3, 3, 7, 41]) (.empty) (.empty))) (.node (5197, 7, [2, 2, 3, 433]) (.node (5189, 2, [2, 2, 1297]) (.node (5179, 2, [2, 3, 863]) (.empty) (.empty)) (.empty)) (.node (5209, 17, [2, 2, 2, 3, 7, 31]) (.empty) (.empty)))) (.node (5273, 3, [2, 2, 2, 659]) (.node (5237, 3, [2, 2, 7, 11, 17]) (.node (5233, 10, [2, 2, 2, 2, 3, 109]) (.node (5231, 7, [2, 5, 523]) (.empty) (.empty)) (.empty)) (.node (5261, 2, [2, 2, 5, 263]) (.empty) (.empty))) (.node (5297, 3, [2, 2, 2, 2, 331]) (.node (5281, 7, [2, 2, 2, 2, 2, 3, 5, 11]) (.node (5279, 7, [2, 7, 13, 29]) (.empty) (.empty)) (.empty)) (.node (5303, 5, [2, 11, 241]) (.empty) (.empty)))))))

private def lx325n323 : LucasPrimeIndex := .node (3917, 2, [2, 2, 11, 89]) lx325n161 lx487n161

private def lx0n648 : LucasPrimeIndex := .node (2609, 3, [2, 2, 2, 2, 163]) lx0n324 lx325n323

private def lx649n162 : LucasPrimeIndex :=
  .node (6047, 5, [2, 3023])
    (.node (5669, 3, [2, 2, 13, 109])
    (.node (5503, 3, [2, 3, 7, 131])
    (.node (5431, 3, [2, 3, 5, 181]) (.node (5399, 7, [2, 2699]) (.node (5351, 11, [2, 5, 5, 107]) (.node (5333, 2, [2, 2, 31, 43]) (.node (5323, 5, [2, 3, 887]) (.empty) (.empty)) (.empty)) (.node (5387, 2, [2, 2693]) (.node (5381, 3, [2, 2, 5, 269]) (.empty) (.empty)) (.empty))) (.node (5417, 3, [2, 2, 2, 677]) (.node (5413, 5, [2, 2, 3, 11, 41]) (.node (5407, 3, [2, 3, 17, 53]) (.empty) (.empty)) (.empty)) (.node (5419, 3, [2, 3, 3, 7, 43]) (.empty) (.empty)))) (.node (5471, 7, [2, 5, 547]) (.node (5443, 2, [2, 3, 907]) (.node (5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]) (.node (5437, 5, [2, 2, 3, 3, 151]) (.empty) (.empty)) (.empty)) (.node (5449, 7, [2, 2, 2, 3, 227]) (.empty) (.empty))) (.node (5483, 2, [2, 2741]) (.node (5479, 3, [2, 3, 11, 83]) (.node (5477, 2, [2, 2, 37, 37]) (.empty) (.empty)) (.empty)) (.node (5501, 2, [2, 2, 5, 5, 5, 11]) (.empty) (.empty)))))
    (.node (5581, 6, [2, 2, 3, 3, 5, 31]) (.node (5531, 10, [2, 5, 7, 79]) (.node (5521, 11, [2, 2, 2, 2, 3, 5, 23]) (.node (5519, 13, [2, 31, 89]) (.node (5507, 2, [2, 2753]) (.empty) (.empty)) (.empty)) (.node (5527, 5, [2, 3, 3, 307]) (.empty) (.empty))) (.node (5569, 13, [2, 2, 2, 2, 2, 2, 3, 29]) (.node (5563, 2, [2, 3, 3, 3, 103]) (.node (5557, 2, [2, 2, 3, 463]) (.empty) (.empty)) (.empty)) (.node (5573, 2, [2, 2, 7, 199]) (.empty) (.empty)))) (.node (5647, 3, [2, 3, 941]) (.node (5639, 7, [2, 2819]) (.node (5623, 5, [2, 3, 937]) (.node (5591, 11, [2, 5, 13, 43]) (.empty) (.empty)) (.empty)) (.node (5641, 14, [2, 2, 2, 3, 5, 47]) (.empty) (.empty))) (.node (5657, 3, [2, 2, 2, 7, 101]) (.node (5653, 5, [2, 2, 3, 3, 157]) (.node (5651, 2, [2, 5, 5, 113]) (.empty) (.empty)) (.empty)) (.node (5659, 2, [2, 3, 23, 41]) (.empty) (.empty))))))
    (.node (5849, 3, [2, 2, 2, 17, 43])
    (packedLucasIndex 20 5683 0x6e2109051884432c621083738c4330e82095873886779462198332944211461b8842112831086260c42110a7394422086b18c4450e8528c42288332884198a831084b18c42115671084217c42108fb18c6220990)
    (.node (5927, 5, [2, 2963]) (.node (5869, 2, [2, 2, 3, 3, 163]) (.node (5861, 3, [2, 2, 5, 293]) (.node (5857, 7, [2, 2, 2, 2, 2, 3, 61]) (.node (5851, 2, [2, 3, 3, 5, 5, 13]) (.empty) (.empty)) (.empty)) (.node (5867, 5, [2, 7, 419]) (.empty) (.empty))) (.node (5903, 5, [2, 13, 227]) (.node (5897, 3, [2, 2, 2, 11, 67]) (.node (5879, 11, [2, 2939]) (.empty) (.empty)) (.empty)) (.node (5923, 2, [2, 3, 3, 7, 47]) (.empty) (.empty)))) (.node (6007, 3, [2, 3, 7, 11, 13]) (.node (5981, 3, [2, 2, 5, 13, 23]) (.node (5953, 7, [2, 2, 2, 2, 2, 2, 3, 31]) (.node (5939, 2, [2, 2969]) (.empty) (.empty)) (.empty)) (.node (5987, 2, [2, 41, 73]) (.empty) (.empty))) (.node (6037, 5, [2, 2, 3, 503]) (.node (6029, 2, [2, 2, 11, 137]) (.node (6011, 2, [2, 5, 601]) (.empty) (.empty)) (.empty)) (.node (6043, 5, [2, 3, 19, 53]) (.empty) (.empty)))))))
    (.node (6389, 2, [2, 2, 1597])
    (.node (6247, 5, [2, 3, 3, 347])
    (packedLucasIndex 20 6053 0x63108820c0a318c4512ce31084529ca210c62a0c42191a310c619884210be21084b3884236055108a2e14a211041b8842108a3794631084638f83108310cc4210c628062210c41d8c621896b188422a8533946221cf72946220d94)
    (.node (6317, 2, [2, 2, 1579]) (.node (6277, 2, [2, 2, 3, 523]) (.node (6269, 2, [2, 2, 1567]) (.node (6263, 5, [2, 31, 101]) (.node (6257, 3, [2, 2, 2, 2, 17, 23]) (.empty) (.empty)) (.empty)) (.node (6271, 11, [2, 3, 5, 11, 19]) (.empty) (.empty))) (.node (6301, 10, [2, 2, 3, 3, 5, 5, 7]) (.node (6299, 2, [2, 47, 67]) (.node (6287, 7, [2, 7, 449]) (.empty) (.empty)) (.empty)) (.node (6311, 7, [2, 5, 631]) (.empty) (.empty)))) (.node (6353, 3, [2, 2, 2, 2, 397]) (.node (6337, 10, [2, 2, 2, 2, 2, 2, 3, 3, 11]) (.node (6329, 3, [2, 2, 2, 7, 113]) (.node (6323, 2, [2, 29, 109]) (.empty) (.empty)) (.empty)) (.node (6343, 3, [2, 3, 7, 151]) (.empty) (.empty))) (.node (6373, 2, [2, 2, 3, 3, 3, 59]) (.node (6367, 3, [2, 3, 1061]) (.node (6359, 13, [2, 11, 17, 17]) (.empty) (.empty)) (.empty)) (.node (6379, 2, [2, 3, 1063]) (.empty) (.empty))))))
    (.node (6599, 13, [2, 3299])
    (.node (6521, 6, [2, 2, 2, 5, 163]) (.node (6451, 3, [2, 3, 5, 5, 43]) (.node (6427, 3, [2, 3, 3, 3, 7, 17]) (.node (6421, 6, [2, 2, 3, 5, 107]) (.node (6397, 2, [2, 2, 3, 13, 41]) (.empty) (.empty)) (.empty)) (.node (6449, 3, [2, 2, 2, 2, 13, 31]) (.empty) (.empty))) (.node (6481, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5]) (.node (6473, 3, [2, 2, 2, 809]) (.node (6469, 2, [2, 2, 3, 7, 7, 11]) (.empty) (.empty)) (.empty)) (.node (6491, 2, [2, 5, 11, 59]) (.empty) (.empty)))) (.node (6563, 5, [2, 17, 193]) (.node (6551, 17, [2, 5, 5, 131]) (.node (6547, 2, [2, 3, 1091]) (.node (6529, 7, [2, 2, 2, 2, 2, 2, 2, 3, 17]) (.empty) (.empty)) (.empty)) (.node (6553, 10, [2, 2, 2, 3, 3, 7, 13]) (.empty) (.empty))) (.node (6577, 5, [2, 2, 2, 2, 3, 137]) (.node (6571, 3, [2, 3, 3, 5, 73]) (.node (6569, 3, [2, 2, 2, 821]) (.empty) (.empty)) (.empty)) (.node (6581, 14, [2, 2, 5, 7, 47]) (.empty) (.empty)))))
    (packedLucasIndex 19 6607 0x7288670d0e7188820fc4110ca310882160421088340c42287e20ac3b58c6211443bb4a2108a3471621084230c3428c62114c1b8c42108a559c63110e2c084210a03188630dc621085338c422085b10443f946218958)))

private def lx812n161 : LucasPrimeIndex :=
  .node (7573, 2, [2, 2, 3, 631])
    (.node (7177, 10, [2, 2, 2, 3, 13, 23])
    (.node (6971, 2, [2, 5, 17, 41])
    (packedLucasIndex 20 6803 0x6318c452b063108820cce710ce328c42108cd0f1a7108826082278c4211ca211c970dc4212205188632084218d62f88455862210c43c0c42188e71084228d819884215c6310c6710441d9463108460d8b30fc6218950)
    (packedLucasIndex 19 6977 0xc4218607108a318c631084738b6b2944438f821084c0cc62110419882717c75108a299442108a34403118c44187021084b5ac4313c621087458c4221582108421186b104af28c43306652944211866f9c631084239550))
    (.node (7393, 5, [2, 2, 2, 2, 2, 3, 7, 11])
    (packedLucasIndex 19 7187 0x1884221c5468c422183f5884310ce528c4530b051884229c38588420ec6210842109050dce31884530b6510849e082543442189e318c422896188c4310e03108652082215c6210ce72886278c621889339c4220914)
    (.node (7507, 2, [2, 3, 3, 3, 139]) (.node (7457, 3, [2, 2, 2, 2, 2, 233]) (.node (7433, 3, [2, 2, 2, 929]) (.node (7417, 5, [2, 2, 2, 3, 3, 103]) (.node (7411, 2, [2, 3, 5, 13, 19]) (.empty) (.empty)) (.empty)) (.node (7451, 2, [2, 5, 5, 149]) (.empty) (.empty))) (.node (7481, 6, [2, 2, 2, 5, 11, 17]) (.node (7477, 2, [2, 2, 3, 7, 89]) (.node (7459, 2, [2, 3, 11, 113]) (.empty) (.empty)) (.empty)) (.node (7499, 2, [2, 23, 163]) (.empty) (.empty)))) (.node (7541, 2, [2, 2, 5, 13, 29]) (.node (7529, 3, [2, 2, 2, 941]) (.node (7523, 2, [2, 3761]) (.node (7517, 2, [2, 2, 1879]) (.empty) (.empty)) (.empty)) (.node (7537, 7, [2, 2, 2, 2, 3, 157]) (.empty) (.empty))) (.node (7559, 13, [2, 3779]) (.node (7549, 2, [2, 2, 3, 17, 37]) (.node (7547, 2, [2, 7, 7, 7, 11]) (.empty) (.empty)) (.empty)) (.node (7561, 13, [2, 2, 2, 3, 3, 3, 5, 7]) (.empty) (.empty)))))))
    (.node (7963, 5, [2, 3, 1327])
    (.node (7759, 3, [2, 3, 3, 431])
    (.node (7681, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]) (.node (7621, 2, [2, 2, 3, 5, 127]) (.node (7591, 6, [2, 3, 5, 11, 23]) (.node (7589, 2, [2, 2, 7, 271]) (.node (7577, 3, [2, 2, 2, 947]) (.empty) (.empty)) (.empty)) (.node (7607, 5, [2, 3803]) (.node (7603, 2, [2, 3, 7, 181]) (.empty) (.empty)) (.empty))) (.node (7669, 2, [2, 2, 3, 3, 3, 71]) (.node (7649, 3, [2, 2, 2, 2, 2, 239]) (.node (7643, 2, [2, 3821]) (.empty) (.empty)) (.empty)) (.node (7673, 3, [2, 2, 2, 7, 137]) (.empty) (.empty)))) (.node (7723, 3, [2, 3, 3, 3, 11, 13]) (.node (7703, 5, [2, 3851]) (.node (7699, 3, [2, 3, 1283]) (.node (7691, 2, [2, 5, 769]) (.empty) (.empty)) (.empty)) (.node (7717, 2, [2, 2, 3, 643]) (.empty) (.empty))) (.node (7753, 10, [2, 2, 2, 3, 17, 19]) (.node (7741, 7, [2, 2, 3, 3, 5, 43]) (.node (7727, 5, [2, 3863]) (.empty) (.empty)) (.empty)) (.node (7757, 2, [2, 2, 7, 277]) (.empty) (.empty)))))
    (packedLucasIndex 19 7793 0x294622188310862388421084212061b884210b82a88470e0e2108532944220963d884215c6210cd058843121a210c41d86631888358c4210842394900cc42189821084418be2108635882514ce51084211d84db46218d5c))
    (.node (8209, 7, [2, 2, 2, 2, 3, 3, 3, 19])
    (packedLucasIndex 19 7993 0x728c6228621c14621084239c330cca2189e1e8c431120510961a0c421103138627108827946318c42398bb10447c1442108a30e163108825862310c619884210f83108422958318c42118a1face2108a319463111c3b882b2fda21157c)
    (packedLucasIndex 19 8219 0xc42110a180c6210842394331544212c42108832c0e318c42319831086238622108830eca310c6298c42110e4e0c421878318c631186b68c42208eb1084228c7c39c62108ca21c4210ca3108820cca212c37688422fca210930)))

private def lx649n324 : LucasPrimeIndex := .node (6793, 10, [2, 2, 2, 3, 283]) lx649n162 lx812n161

private def lx974n161 : LucasPrimeIndex :=
  .node (9281, 3, [2, 2, 2, 2, 2, 2, 5, 29])
    (.node (8863, 3, [2, 3, 7, 211])
    (.node (8647, 3, [2, 3, 11, 131])
    (.node (8539, 2, [2, 3, 1423]) (.node (8461, 6, [2, 2, 3, 3, 5, 47]) (.node (8429, 2, [2, 2, 7, 7, 43]) (.node (8419, 3, [2, 3, 23, 61]) (.node (8389, 6, [2, 2, 3, 3, 233]) (.empty) (.empty)) (.empty)) (.node (8447, 5, [2, 41, 103]) (.node (8431, 3, [2, 3, 5, 281]) (.empty) (.empty)) (.empty))) (.node (8527, 5, [2, 3, 7, 7, 29]) (.node (8521, 13, [2, 2, 2, 3, 5, 71]) (.node (8501, 7, [2, 2, 5, 5, 5, 17]) (.empty) (.empty)) (.empty)) (.node (8537, 3, [2, 2, 2, 11, 97]) (.empty) (.empty)))) (.node (8597, 2, [2, 2, 7, 307]) (.node (8573, 2, [2, 2, 2143]) (.node (8563, 2, [2, 3, 1427]) (.node (8543, 5, [2, 4271]) (.empty) (.empty)) (.empty)) (.node (8581, 6, [2, 2, 3, 5, 11, 13]) (.empty) (.empty))) (.node (8623, 3, [2, 3, 3, 479]) (.node (8609, 3, [2, 2, 2, 2, 2, 269]) (.node (8599, 3, [2, 3, 1433]) (.empty) (.empty)) (.empty)) (.node (8641, 17, [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]) (.empty) (.empty)))))
    (packedLucasIndex 19 8663 0x5108620e05f1086218c6218c333884211463c0822260a3108450dc5359c6222ce20949b39463108c24d033288441206210c3728c622096718842108e51c0411307d108a398c42108ad38b2210c42bac63108462926208958))
    (.node (9067, 3, [2, 3, 1511])
    (packedLucasIndex 19 8867 0x388420d0a21084518d6310c6b68c42114e2c0c421948b108ef0cc6218ce18944310a62a884311e819884220c5459c42209e518844306652886d170621087c6ac4310ae31086b68c62114a4b8c62108423acb369462209b0)
    (packedLucasIndex 19 9091 0x1884328b01f884198ce5188423343f6884220c7c288431070718c4419c5b1084b1084318a6710845e0842107021084418ae71884431ca2108831e1a318c4518a8518c44186e2a8c4332d631884550be3108662fca318c4230974)))
    (.node (9733, 2, [2, 2, 3, 811])
    (.node (9467, 2, [2, 4733])
    (packedLucasIndex 20 9283 0x198c4319063108452ad6b18881b0b6b2884418f85188441106210c33688431ac3110841b86e510ce4a146218c3c0cc6211042d944212c421084519303d88420ec6210885151a7188821dce72888778c4218b651086237c6318c42309d4)
    (packedLucasIndex 19 9473 0xc6318c42120e380b2210c41b9c421106f18842108ca260631084231c5438c4311c31108af28c6220c7b394621144680822260331084f15462188e52886b150e51084230c34108421084240d67108e3f946218c5b108424fc631884510638))
    (.node (9931, 10, [2, 3, 5, 331])
    (packedLucasIndex 19 9739 0x18884220c5c104a1d94a31884612da310c4381ca311061c084218d6209c570fc621885f18c6311446e0c42110ac38c43187ed688627946311063e2c62108ad1606310c67104ab108421fca3108862fce318c4232974)
    (packedLucasIndex 19 9941 0x20883828c4360b618884310a672944439a0b18c62289820ac3728842187a3108820cc41292871084c18c4211563bb4421885f2884319b83188445b0e51088278c421885358c43193e2094fb1884310610)))

private def lx1136n161 : LucasPrimeIndex :=
  .node (11087, 5, [2, 23, 241])
    (.node (10631, 11, [2, 5, 1063])
    (.node (10399, 6, [2, 3, 1733])
    (packedLucasIndex 20 10177 0x14420cc5c104a1d8c421883718c62108421094d240e31884529031188630cc4210c629944212c311084211864c084211062e2c4218961b8842787a310c4381442306e1988451f0621084211ce728843106e7388421186698c6219cf329442209f8)
    (packedLucasIndex 19 10427 0x167188850f04210853104ab3884311782086e3c0c6210846387e7108421186328c63188c325c6310cc8a07a210838104a1d8c63108a20cce710ca3e3462110a2c344210d6310887388421084618be2108632dca528c4230934))
    (.node (10861, 2, [2, 2, 3, 5, 181])
    (packedLucasIndex 19 10639 0x84210a0208663f86651888759c63108a2340a310c62a084212da710cc1d8c42108421084a592e1e8c42208f8188420e1a310ca2d884210ce518c45197031086c18c62218372946221d6318842108e70cc4111f631884229d74)
    (packedLucasIndex 19 10867 0x188420e0331886a0cc421086518c6228c3c38c4318b031084b18842114e498aa21087b1084220d3c6884310e021086318c421866189c42208b05946311444188420fc4112c4210c62b8c63108a246d62109d0)))
    (.node (11549, 2, [2, 2, 2887])
    (.node (11321, 3, [2, 2, 2, 5, 283])
    (packedLucasIndex 20 11093 0x1b8c422098b18c6228c3738c43186ed28c4419202108630e0a528c6233567188422a8e51086214c4139602108428144212d621088315c631088227031188631ec6210d4480be210c42b8c42111a73884319667108e9f8c4218654)
    (packedLucasIndex 19 11329 0x31188650c0a310c6b1884221c5b688471f0411070310842f9ce3188a5387e510d6298842108a3360412870210842108e358b2212c373944338f073884228c50188421084738b65288671ac62108a71ece310ca6d8c42189b8))
    (.node (11831, 7, [2, 5, 7, 13, 13])
    (packedLucasIndex 19 11551 0x1084261c4218837294421146b104a383462188d00f4421886718c62298370c4a311066b8b621155410442e1ca211041b884211065b9c6211047c1c63108462b0e528c4538ee71084f188421ed631084211d4ab94a3188463065c)
    (packedLucasIndex 19 11839 0xc462110a3a344210ae1b8c62234e510843e1ca3188aa20c62108462ac6210c335884210847186e5108622d033108620d1621156d108620ec621147438c4318b0310862f8c6218ce1888421ec4210c6598be210998)))

private def lx974n323 : LucasPrimeIndex := .node (10169, 3, [2, 2, 2, 31, 41]) lx974n161 lx1136n161

private def lx649n648 : LucasPrimeIndex := .node (8387, 2, [2, 7, 599]) lx649n324 lx974n323

private def lx0n1297 : LucasPrimeIndex := .node (5309, 2, [2, 2, 1327]) lx0n648 lx649n648

private def lx1298n162 : LucasPrimeIndex :=
  .node (13033, 5, [2, 2, 2, 3, 3, 181])
    (.node (12541, 14, [2, 2, 3, 5, 11, 19])
    (.node (12329, 3, [2, 2, 2, 23, 67])
    (packedLucasIndex 20 12049 0x7d10844a2c63108a2394421106f10842108421084262c58188431103d109a328c621084738667294a228853108422d042108b06884a5884213c6210c45c0c6310842109253aca5108a31e0621084568b618944358c621088727c421088374c41106d4)
    (packedLucasIndex 19 12343 0x8221e162108451ac33388657946311062c0c4218f8210841d94a31106b18c42115449944211e8518c62118e1814a2108461bd631084539c3d10862251a7108453216b18887388221cc6210c4b1884236ce31084233574))
    (.node (12821, 2, [2, 2, 5, 641])
    (packedLucasIndex 20 12553 0x1084318a831886214ca31884510665108e682c62188746884211461d87a310c6199c4211063d86e2115301084260c6318c42388e5108421186b104a3c0c4218837294631084758a8310844287e2108630ec631888525c6310c46b9ca21b9dc)
    (packedLucasIndex 19 12823 0x3884541c6311042d94a51084618d6310ca4c084218c38188463b4e2188532884310e6310866a14420dd0b108635882278c6311042a1c6318846287031086b18843106e518842286a5f8c62108ad1dc421097c)))
    (.node (13537, 7, [2, 2, 2, 2, 2, 3, 3, 47])
    (.node (13313, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13])
    (packedLucasIndex 20 13043 0xc4219838388467ac6311063d8c42108a5340a2108831c0a310d61f86621087b38842108c31fc6310842109075703118c44186020945738c4311ca510da3e0825587a210c428082215ce310ca3d8c4219877288421084739662089f0)
    (packedLucasIndex 19 13327 0x10441a0c421885b0c442307631084429703a884561462108421092b0cca510c4b0f442108a30dda710882360a3188820e0a31088a0fc31108621ace31106483463188a220c4219c3f288625884218c7b1644229a6d1884229574))
    (.node (13789, 7, [2, 2, 3, 3, 383])
    (packedLucasIndex 19 13553 0x71084c188421dca5294455ac33108623e0e3108862146310842386cb1884338aa510c4b108421084718a8188c42218585884278c621885b1084220c9828c6220c3c59c42108c30ec3138c44186621086325c591086244ce211dfc)
    (packedLucasIndex 19 13799 0x42108834062210883194621885338c422187c10842440a31084211ce199ca21886318c621184898c421ab8718863161ad10c41d86231084231433588422d0a310cc4104ef68c622145b108420dca210845323e2a884220dd4)))

private def lx1461n161 : LucasPrimeIndex :=
  .node (15173, 2, [2, 2, 3793])
    (.node (14699, 2, [2, 7349])
    (.node (14419, 2, [2, 3, 3, 3, 3, 89])
    (packedLucasIndex 20 14071 0x16510c481084211462bac621104299ce7188a199f019b4432a04128a651084228c6b38c4428be318863370e51884230663e1463108a216c4113ca528c45197020b43b188431228728c4438665108421084248c731884265c412ab63188443077c)
    (packedLucasIndex 19 14423 0x310863a07e2108835b44258a621084211863c12e21089418c4318ee5109631884210842124a4b86e3108824f042109871884411c37108441ad62114b010843196020945f0fc4228ce310842306c6d8c42197e528c4418610))
    (.node (14947, 2, [2, 3, 47, 53])
    (packedLucasIndex 19 14713 0x59c431068510843f8c62189631084229cd438c62114441644213ca518c623083f10441b8b6211cd038c4313033108a3d86e7108827b4a3108a23f0991084280c42110a198622109e51886a1dc5f1083147ca212ddc)
    (packedLucasIndex 19 14951 0x510844187018944312d621084230c373884310f0d388621404210962089e5188621eca318c421090b340a3108820c04210c61d946311062d8ea210c4582c6218c3c694a22066b108420dc4210c65b8c63108a23dc6210842315f4)))
    (.node (15671, 13, [2, 5, 1567])
    (.node (15439, 3, [2, 3, 31, 83])
    (packedLucasIndex 20 15187 0x1ca51084630681f88421146b104af28c63188cc1f0e212c3458c42108c5586e3188831ec6210c41b8c42108421084259cdc10441a0c421066b1086215ce71884232cd00dc4212ce210842109031406210963188422945f1884211542f9462108ab44c6210df0)
    (packedLucasIndex 19 15443 0x38c4310a8b18c4429c4128c621084232c30108421e0332884410ce71888514ca51884211c3727c312884228d3018843241a2108830ed65188830fce2114941084220d871084f2946220c3f0cd6219473188432a6e71084228dfc))
    (.node (15973, 7, [2, 2, 3, 11, 11, 11])
    (packedLucasIndex 19 15679 0xa2108380cc421076310842108e716c9f1096583463108462b041127651084418e6b188620dce310cc18406310c41e1c4211061b87e210c42f88421160b59444121a31888b388222dc6210d6198c62114c7994420f5d0)
    (packedLucasIndex 19 15991 0x21084c28c42218b30f46311064f882556162114702884658842108a3596621149710446c3462110445944223063108a70f4421068310842118a3a34a311181994a2108421092358ea2114d318c42114e3d9c6219590)))

private def lx1298n324 : LucasPrimeIndex := .node (14051, 2, [2, 5, 5, 281]) lx1298n162 lx1461n161

private def lx1623n161 : LucasPrimeIndex :=
  .node (17377, 7, [2, 2, 2, 2, 2, 3, 181])
    (.node (16829, 2, [2, 2, 7, 601])
    (.node (16481, 6, [2, 2, 2, 2, 2, 5, 103])
    (packedLucasIndex 20 16253 0x3108621c06210ce72944438c63108821605b1084c28c431ac63188421090a39442188376884211466c2c62108463b07d108620dca21088318c63188a21c059108e1d8c42188900c4421883b1884324ca51088226ce310c4599ca31884610610)
    (packedLucasIndex 19 16493 0x34422870310844face21885f164a219d1c0c462108ad1d06210845287e21084228c7b3884526ca318c423197438c63108477906210c43d8c4210ee510833440a31884211ce180667108821cc6210c93108431876b1886355ca518c451067c))
    (.node (17137, 5, [2, 2, 2, 2, 3, 3, 7, 17])
    (.node (17033, 3, [2, 2, 2, 2129]) (.node (16979, 2, [2, 13, 653]) (.node (16901, 2, [2, 2, 5, 5, 13, 13]) (.node (16871, 17, [2, 5, 7, 241]) (.node (16831, 6, [2, 3, 3, 5, 11, 17]) (.empty) (.empty)) (.empty)) (.node (16943, 5, [2, 43, 197]) (.empty) (.empty))) (.node (17011, 2, [2, 3, 3, 3, 3, 3, 5, 7]) (.node (16993, 10, [2, 2, 2, 2, 2, 3, 3, 59]) (.node (16981, 2, [2, 2, 3, 5, 283]) (.empty) (.empty)) (.empty)) (.node (17021, 2, [2, 2, 5, 23, 37]) (.empty) (.empty)))) (.node (17093, 2, [2, 2, 4273]) (.node (17053, 2, [2, 2, 3, 7, 7, 29]) (.node (17047, 3, [2, 3, 3, 947]) (.node (17041, 7, [2, 2, 2, 2, 3, 5, 71]) (.empty) (.empty)) (.empty)) (.node (17077, 2, [2, 2, 3, 1423]) (.empty) (.empty))) (.node (17117, 3, [2, 2, 11, 389]) (.node (17107, 3, [2, 3, 2851]) (.node (17099, 2, [2, 83, 103]) (.empty) (.empty)) (.empty)) (.node (17123, 2, [2, 7, 1223]) (.empty) (.empty)))))
    (packedLucasIndex 19 17159 0x16310c618082559c42188532944358f81f8c6220983108442926d3944430d63108871dca210883550a21345c17c62188e7108a318c42115c2a084213037108ef188430fd6b10caf28c6220cbf6b46221950)))
    (.node (17981, 2, [2, 2, 5, 29, 31])
    (.node (17657, 3, [2, 2, 2, 2207])
    (packedLucasIndex 20 17383 0x3f108441868518844507e3a884310ce310cc3a0c62108423ac5418c6318c42124a598aa310c61b94a318c4618b61b884312b020898188c631144b18842238770c442188bc1084220de528c4211961c0c4229c4110ce318c42308b33946220cf31084220db4)
    (packedLucasIndex 19 17659 0x9310862150a2108421084250c61e8c43107e20887c68c4330705188632fc6310cc1b9ca5188a23cd6b108827c031108a2e0c631084239c3f10842108c31fca31084211c33370e310ca418c631146199c421883769442108c31cda310c6a9884210614))
    (.node (18307, 11, [2, 3, 3, 3, 3, 113])
    (packedLucasIndex 19 17987 0x18c42108cd21c42108a50dc42108531644229b8738c422883818c6222c3728c433ad631884231c3f16c421106880be21145c0c4e2108a37b4621084628be518842286e5c1ca3108a6160370c44328e6198c42208775944211464b884212ee310844586dc)
    (packedLucasIndex 19 18313 0x66310c63e1ce318c46187e1bb4433076310844292031086626062108853b4a211042b9ca3108423b49f2884220d1c10441a0c6218c5338c62114c4b8c421084210842130a7e0c4218787188422a83f0f44211062f87e21084518a6b2886b4fca518c4518634)))

private def lx1785n161 : LucasPrimeIndex :=
  .node (20183, 5, [2, 10091])
    (.node (19457, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19])
    (.node (19087, 19, [2, 3, 3181])
    (packedLucasIndex 20 18617 0x2ca21ac54188421ec6318842108490dce738844116020b4b0588420dc3f2886e78c6218cdb0c463108a20c38189c432868318844107e19b4422085718c63108472af05108e2b9ca311063e344211062b8c421885f28c422289f594a2114418cc413877c)
    (packedLucasIndex 19 19141 0x38c4318e072886b0dcb910842bb46311065a08222f06210cc19b4425876318c42288bf0c4a3108a7540e31088260c421956310841b94621985858c62214705946211441f884210e61b8c4318ee18944332e652884410690))
    (.node (19763, 2, [2, 41, 241])
    (packedLucasIndex 19 19471 0x1546218d84b88420dca52888718c42110a3a07e3108820c0a210c42b9462108423ac776884310a67108aee066510c41c0c421866d108421186b59c4368a831084c5946222c5338c42108470cc37294a3108c227ca210c48b86631084568634)
    (packedLucasIndex 19 19793 0x1a21084518a0518c4419e6188842108c31fca318842108496b28310862606e51888c0cd672884518c5f1886327ce21151428842218380cc421106b0dc4238f6210847a2c42108a34e04210883794a3188423b43768c422093b694631144d9884210738)))
    (.node (20879, 11, [2, 11, 13, 73])
    (.node (20479, 3, [2, 3, 3413])
    (packedLucasIndex 20 20201 0x42108946944330ae518c44186e310844c07e710cec18842108424156d18c622ac93108431876198c4329f0518c422883018c4311c412ac316884419305108621cce718c4529385288422987f18c42114a1f884218cbf16c421106698c4218654)
    (packedLucasIndex 19 20507 0x2c62108aa34042108533544228c3118c42118e4e0842110680c4e3110a4f86eb10ca369c6211442d87e510c49e0822250a5188830dc37188631ed631884211ca5c07a3108820e04110c6210c41b9463188423ac77588431063f38843106f4))
    (.node (21163, 2, [2, 3, 3527])
    (packedLucasIndex 19 20887 0x62210c6c1f44210765188421084248662d87eb10d49c14621b03868c4318a6529462108eb14c3f188622fc621095c17c42120330cc4313c6210c3738c4338f87108a81ec6218c33108421146318c63188c21ec621084211ce6b94421897c)
    (packedLucasIndex 19 21169 0x34422a033188422949310443f8c421aa052884228d0d10843d88421084238c571884310b620893c3884540c6210842120a726442188618ac62238d418843160e318c421090d0cc41117e2088b368843123eb28844106b8)))

private def lx1623n323 : LucasPrimeIndex := .node (18593, 3, [2, 2, 2, 2, 2, 7, 83]) lx1623n161 lx1785n161

private def lx1298n648 : LucasPrimeIndex := .node (16231, 3, [2, 3, 5, 541]) lx1298n324 lx1623n323

private def lx1947n162 : LucasPrimeIndex :=
  .node (23017, 5, [2, 2, 2, 3, 7, 137])
    (.node (22229, 2, [2, 2, 5557])
    (.node (21859, 2, [2, 3, 3643])
    (packedLucasIndex 20 21521 0x1994a2218342884310a63e884b19ca3108423ac7058842414a5188a359ce3108a52cce31888714c631884231d3c6ac42114c1a1c42108a35fc371084228c3b0c4631106ea07a310845292651084aa1442108a31862310c4b68c62108cb55c6210c4fd8c4210774)
    (packedLucasIndex 19 21871 0x5188620e0621156d1884229563188661f042108500fc421106298be510c4338c42218971884211433450e528c6230cf80dc63110a299463108460c47b28c4319f872886d1506318c63189060cca2108830dda210c44b884218c30d8c4228710))
    (.node (22639, 6, [2, 3, 7, 7, 7, 11])
    (packedLucasIndex 20 22247 0x421085058c63108c627c42109ed28c42288d42884b3d042108451bd651884233837188432bb62a9443306942884d170412ac551086215c621084232d3c17c6218ced1084c39c4328e631084210842494e210841d946218ddb1084318694)
    (packedLucasIndex 19 22643 0xfce21887c39442108c618b6310c619884210f82f884220d142884634ca31884510665108e8f88250c60208902108441bda3108453ac6210cf0288421084718b82088bf288427b46311183bac422a7e718c4418698)))
    (.node (23767, 3, [2, 3, 17, 233])
    (.node (23399, 17, [2, 11699])
    (packedLucasIndex 20 23021 0x710841c1c4210842109230ece518c45187e6d88453d0a528c451168528842108e318c6218d63108440fcf738c4221950188432878208853108422cc415b30188c42208eb10842294502884312c3d10841d8c6210842108425ac5338c631146184c3158844106b0)
    (packedLucasIndex 19 23417 0x518c62108483860d108a338c62108cb3fc4210c6aa08253703318c6228ce20896d1084431f6518c441a78b38c6228881e9c42209ed1884429c332884228c7c18c42208981084319662a88420ec6310842314f36944311f6310844286d0))
    (.node (24043, 2, [2, 3, 4007])
    (packedLucasIndex 19 23773 0x1084260c420c43718842388251f075108621e0a310ccb18843106e31084439fe21086356163108850f0e3108423143768c63108c20cc4139b020885438c422143f0cc4218837394a2108c31cc3358c4412a62d884310630)
    (packedLucasIndex 19 24049 0x188421f06210dc70cce2108a32dc63188452a681e88421e042108371084319f6518c4419aeb588620d2852944430b81b884310e6b1886358c6211049e1c4211063c0c62108460cc3728c42228bf39c621144599ca5188a60c26510844187b0)))

private def lx2110n161 : LucasPrimeIndex :=
  .node (26153, 3, [2, 2, 2, 7, 467])
    (.node (25307, 2, [2, 12653])
    (.node (24953, 3, [2, 2, 2, 3119])
    (packedLucasIndex 20 24571 0x84210f031886214c63108850dc31188422ac9c1646218d8728c422889f0c4a211042b9463188423b833394a220958188420f03d1884410be318c422883f0dc42188d82884b0dc59388621c0e518c6231cf728c4318ee20889b39c63108472a361e9c4328718)
    (packedLucasIndex 19 25013 0x310864688450eca31088727d652884519e831884410603108621ec63188820cc313884410767188624d0621084211d43a34e3108a539442108461ac31108a280aa310c61e35a2110429944269662108441936518c63118679ad621084618678))
    (.node (25717, 2, [2, 2, 3, 2143])
    (packedLucasIndex 19 25309 0x12e2114bc58c42114e4988220ec62108853c0412a0a31884232c3f0dc421106339c6311442d9442108421084258d103884236037388671ec421086518c4431a0b3946229c9c0cc63108ad2fc6210c41f884211a6198c431ba67188421084850798)
    (packedLucasIndex 19 25733 0x14421885c38c63188c717c33188620dc6310c6ec1c6219c8b18c441966518844587e49884312c411238510843c06251084230d62094df18c432ab0528c42118e43884313d6518c42318f3104e2bb46218dd31884310730)))
    (.node (26927, 5, [2, 13463])
    (.node (26561, 3, [2, 2, 2, 2, 2, 2, 5, 83])
    (packedLucasIndex 20 26161 0xc4210e8198c42108c72fc631084210849287e2108441b684988476344213c6210cbb108431876318c622955c0c463108a60c0e210c46f9c62110c1f884212a819b44328e6718c42108485920518842119a19944212c421084230cd30fc631106bd9ca21084618690)
    (packedLucasIndex 19 26573 0x51084468a85188421084212961b8c6318846286620947029442108c31c042108b30c44268a621086366cb9109a1b50e210983d8843106e1b9442114c1b88421178518c42108e70f1a71088217c7d108621ec4110ae310866d94a3108a1b0610))
    (.node (27367, 3, [2, 3, 4561])
    (packedLucasIndex 19 26947 0x518c421084839203108a1f88221ece21084211c69c1462108a1890db10841b94420e8bf104e1d8c621104de2c6311062a0c4219c4110c63188453a78b108442b063188822ece21084518a62a944310ae189462219bf1644228718)
    (packedLucasIndex 19 27397 0x1986221898710863194a5188a316c75108622c0a5108821e16510c45987e210c42b8c4211167b8c4218832e1ce2188345884719462108a72fc3f1884229d50694430c45c18c422083325c4228c6210845693e2f884220c30d8c42186f4)))

private def lx1947n324 : LucasPrimeIndex := .node (24551, 7, [2, 5, 5, 491]) lx1947n162 lx2110n161

private def lx2272n161 : LucasPrimeIndex :=
  .node (29741, 2, [2, 2, 5, 1487])
    (.node (28729, 22, [2, 2, 2, 3, 3, 3, 7, 19])
    (.node (28319, 7, [2, 14159])
    (packedLucasIndex 20 27793 0xc6218c8d3944413c6210cf3108425f04110703108670dca318c42109019a365288671fd67188830c30510833470b91084b1084220de5188422b45469c63114c72944310e0318842118a1fac421084618a62089d7188456dd6528c4510a14)
    (packedLucasIndex 19 28349 0x188421d06310842314371884330ee18884220cdc38c62209831086214ca310c6b1884311762089303744258a8199c4329a6318c6210842494772884313a05188622066210c46dac422ac751084418ae1b8c4220831d94421077c))
    (.node (29251, 2, [2, 3, 3, 5, 5, 5, 13])
    (packedLucasIndex 19 28817 0x146211041c3563108a258c621b47b1884221cb428c43111621283b1884311aeb1084419363108618e1a31884231430108421ec4110f67388421186b8062310c638084211062b8c631884612c3358c4412765188422adb30dc4210754)
    (packedLucasIndex 19 29269 0x19862211044a34a31084638b62094570c46311166a1ca3188a30e04128761894621154298c4269262108421186ce0667188834d04168ce528c4211da6b8aa210c4881c4211f0318c42298b328c43187e1fac4329f61f8c4220831d944210a1c)))
    (.node (30809, 3, [2, 2, 2, 3851])
    (.node (30323, 2, [2, 15161])
    (packedLucasIndex 20 29819 0x3108623c062108b328c422083f108423e042108451a1631884211d4b0f46218d6d1884410ee2108632f033388620e1a21159b1084214cb3108afe146310846392e318c42289500c4423076b18842294e21084abaca21084238c359862518881a8a50)
    (packedLucasIndex 19 30347 0x10442e2c4211065bac62110a2f946318c4238958108422f0e71884211ca1f88421084238c9b28c431a263108445067c0f44218838288421ace31884631c42108451a285188632082215ce31888516c97108622cc312886b6dc4110710))
    (.node (31307, 2, [2, 11, 1423])
    (packedLucasIndex 19 30817 0x3884310e018884519c6310842386e7688431368d38c6228c82c884b19ca310846693e51084228c730f4621895829463188cb0e1a72884513c6210d4b99c6219d9c108420e0631084211ca598aa310c42d94421084619be3108447bf61f8c43187dc)
    (packedLucasIndex 19 31337 0x18842114e3e344210be4b88421fc63188824c0412b041112e20945329442108c31cce3188836f1a31084539302f8843123e21084f16c62110cac0b6510c3f4084218c5768c6211443d8c4212c631084211cafb8842106d8)))

private def lx2434n161 : LucasPrimeIndex :=
  .node (33679, 3, [2, 3, 3, 1871])
    (.node (32693, 2, [2, 2, 11, 743])
    (.node (32203, 2, [2, 3, 3, 1789])
    (packedLucasIndex 20 31817 0x3d28c44310e3108850cc412ada210c4680ea310c642944352c4210c67b87e71088217ca210c418d0e510ce1a0c421883f108427b4a3108a64d062108421090b0cc331084380b22108831ec41286e1888422fc5b388625fc41106f4)
    (packedLucasIndex 19 32213 0x7b108a9e34e21985f1044b1084211465e2ca21084630e031086710443d9ce2108a31cc6318c62309f00f5a2194340fc422b6e72886218aa310885751621088326042108b718c42108421084b79ca210c44d9c621b031f8c421079c))
    (.node (33161, 3, [2, 2, 2, 5, 829])
    (packedLucasIndex 19 32717 0xd2946228c821084228cb718843137e210841a50a318c423083028c431ada3108820fc42108db10449e1c6318c4618a8318844117620887358c62114cba07a510c42e084210c3338c4418f63108621ec63188830c2619884310710)
    (packedLucasIndex 19 33179 0x104ac36c425936310862387a51084519b068884214062119631086236c62108b318c6211441a51a211c381084220c3b18843388223e06310ca380ea21085f6884215ce71888a3fc31588650c6e318c44107f0)))
    (.node (34739, 6, [2, 11, 1579])
    (.node (34211, 2, [2, 5, 11, 311])
    (packedLucasIndex 20 33713 0x318c6228c7428c422096718c441866210844a34a211042e0b2510ce318842114eb0fc631106abad631104fe1462108ad1f0a212c37388427b4a3188a23e1a21087b0dc421084238d1439c42108c326ca528c6311cc4f87e510ce9f94621bdfb1884310a78)
    (packedLucasIndex 19 34213 0x4129b05108e298fa21088319ca518c4611a051886320c4218893104ab108420ec99188623e06210885450d71084299442188d328c62218328082199e83108623b4e2108a32dca31088244c6310ca1d7c3318c4430b34))
    (.node (35419, 2, [2, 3, 5903])
    (packedLucasIndex 19 34763 0xc62108a50f0a510842108491bae318c62118a2d88220d6021084c0dce2189e3108472884d3dca2109f068c4329f0210841b86651084230c6310848a1b621093869c4310a62a944220873188435cc6210845286732944310a90)
    (packedLucasIndex 19 35423 0x3f18862214a311043b882714ce2108833d0310c442209b418c42208d759c42108c3194631104dbac63110c1fc0421090718c62118419b44228e6d18c42108eb2703f18863617221155716442107651884210848386618aca2218f728841886b0)))

private def lx2272n323 : LucasPrimeIndex := .node (31769, 6, [2, 2, 2, 11, 19, 19]) lx2272n161 lx2434n161

private def lx1947n648 : LucasPrimeIndex := .node (27791, 7, [2, 5, 7, 397]) lx1947n324 lx2272n323

private def lx1298n1297 : LucasPrimeIndex := .node (21517, 5, [2, 2, 3, 11, 163]) lx1298n648 lx1947n648

private def lx0n2595 : LucasPrimeIndex := .node (12043, 2, [2, 3, 3, 3, 223]) lx0n1297 lx1298n1297

private def lx2596n162 : LucasPrimeIndex :=
  .node (38239, 13, [2, 3, 6373])
    (.node (37049, 6, [2, 2, 2, 11, 421])
    (.node (36467, 2, [2, 18233])
    (packedLucasIndex 20 35923 0x1ce3108462b16210c65bac63108423945328c6318c6241dbc18c4312782a8c4318f631884228661b8c42189bf0dca211041b60a51888316063188423143310445f944212f8b1084418be2108441960310844f88220ec621088a3dd6718c42309f72884210847187bc)
    (packedLucasIndex 19 36493 0xe310c4c104a4b88224cc6210c4fe1ca211043e1463188421205514da31888235da510c314fca310de19f03338c422883816c62110a4f8ea210c42bac62108a56516210903108624ec3728c44106ed38c44387e1e88419ba6d1084418778))
    (.node (37663, 3, [2, 3, 6277])
    (packedLucasIndex 20 37057 0xe310842108425143c0c462108423b47b18c4319ae71084ba0667188818b28318c42118e3b8842106e7108421186ef884218c35c1462108a1b870210843d86e210863108672603f10842bac6218c98188421084729ee31884412c37188630cb63108442aaeb1884430ab8)
    (packedLucasIndex 19 37691 0x5ac42209831086cb9a22108372884d0de0d59c4438f0b2946228d631086236ce51888225c31188630c7031084428e8199443316621084299ca219d3018c431a285108cf1f46218c5338c42215531056dbac4210770)))
    (.node (39551, 7, [2, 5, 5, 7, 113])
    (.node (38861, 14, [2, 2, 5, 29, 67])
    (packedLucasIndex 20 38287 0x72946228cd01884310a6d38c44292e1e8c432ae87394443a0a310ccb58c422147b1884258c42110a7e0821e8f0518844686570cc42108a31aca318c461867068c62108c54dc421095418c6221cff694a222c5728c4352be2c9c43106ff2944310bb8)
    (packedLucasIndex 19 38891 0xa318883207a310c47104ab0c4e211066808224e04110a672884410c9f1886376ca210c41960a5188453860510967b94a5110459866b108820ce8739c622958510841b8ea21143898c63108462966b188670d76718c621084850e9c))
    (.node (40163, 2, [2, 43, 467])
    (packedLucasIndex 19 39581 0x2c6210842120e8a084210c621185f58c431af03108421084210965260421085359ce221c3b394a3108c246ce510c4fc2c63188a30c0621088d0cc41106e1b944358f85188630c0a210c43986e7188830fd621143199ca2108461ab61e8c4328a34)
    (packedLucasIndex 19 40177 0x41293052944473c6210c771044b8084218d06b884537da310ce6d8c421896189c63114418e03338842118a1a14421106398ea310c44b8c421a28210844c0c631884212141f88421084212065f9442108a375c3318c422943999c4238bfc)))

private def lx2759n161 : LucasPrimeIndex :=
  .node (43037, 2, [2, 2, 7, 29, 53])
    (.node (41801, 3, [2, 2, 2, 5, 5, 11, 19])
    (.node (41233, 5, [2, 2, 2, 2, 3, 859])
    (packedLucasIndex 20 40841 0xc4210e021086317ca51084230c6718c6228d5c18c42114a480842108a315ce31884511da510845192e19884312283108a1808421084210842109a33ec5b18c44287e1886221ad740c46218c7b18c6211448a144211061b9c421883b39c62209530f4421899b2944310754)
    (packedLucasIndex 19 41257 0x1c42108a3608421084212063f946310842120330cca2108d82884211462e0c42110a1987eb10c46f8ea310c67b862310cc18e04110a031084198b6210c44d9463111a9e0b2510c41c0c6310846296631084cb9c423876189c62114c1a6c4110b14))
    (.node (42403, 2, [2, 3, 37, 191])
    (packedLucasIndex 19 41809 0x58c62114a1e0b621083739c433bbe209c37e0c62188f03944338c62108850cc751084ad9c62108ab6e05f188621605b1084228c3b188460fc375886b2f0621155868c42108c1a966528c63119e1b8c421ae6198c42108472b6e518844307f8)
    (packedLucasIndex 19 42451 0x8421068b10843db4e2108a334c6310cace1722108b01056339463108470dc5318c435166b29462118cdc0c62108a51f1a51084230c61b8c622085f68c4339e0210841a14a311061f86221147f18c62209bf288420db631084428b5c)))
    (.node (44371, 2, [2, 3, 3, 5, 17, 29])
    (.node (43759, 3, [2, 3, 3, 11, 13, 17])
    (packedLucasIndex 20 43049 0x1884221cb418c621084729e618944330ae1f9462235580dc62108ae21442110ceb9c63108a20cc4128aeb188620d68b5886b340631088217ce51884510665109a680fa210913164421891c1084318ce528c45106e3108619fc41287b3388421084718e70)
    (packedLucasIndex 19 43789 0x518c62108e720ea310ca8d88421106b6b4433a78210841a2ca219c376884237c551886216da5288423199858c42115a4c2ce5188a35fc6210913188431069818c4318782c8c42218e189c42108c33dc331086225da21084518757394a31884730af0))
    (.node (45161, 3, [2, 2, 2, 5, 1129])
    (packedLucasIndex 19 44417 0x621095c188457ed6b18845113e7108620d7820885069c62114a8d9c422bda528c4550ee1988470cb82088b40fc42123e1994a220962108441af82a9c42209141084210847192e210843d86e21093f38c431869b1084318af0)
    (packedLucasIndex 19 45197 0x6310c44e066d1888659c6211044f884213202094540f4621953b28c42108c71dc421085f59c4220831e084218c32e084213d6518c42328bb0dc4213683108619f042108975884211465f9442108461871f28c42115a28eca528c45192b4)))

private def lx2596n324 : LucasPrimeIndex := .node (40829, 2, [2, 2, 59, 173]) lx2596n162 lx2759n161

private def lx2921n161 : LucasPrimeIndex :=
  .node (48907, 2, [2, 3, 3, 11, 13, 19])
    (.node (47269, 6, [2, 2, 3, 3, 13, 101])
    (.node (46679, 17, [2, 23339])
    (packedLucasIndex 20 46051 0x1e8c42114a5a1c422a2619884310ca310cca806e310c47834e5188a325c6210ce5288663dca212dd028c4221c901043115c6210c3098842106941884225c5b188632d0a5188830cce728845127e5188445176710841d5c3358c4418b78)
    (packedLucasIndex 19 46681 0x39c422087c16c4211067b8be210c42988255606210c7439462108421243d2eda211563e884310f62089b4188431078b38842108e334c991886235c415ba05188622e0a3108455ac3f1886327c7d108a9f87a310c61d4c631084538b50))
    (.node (48049, 17, [2, 2, 2, 2, 3, 7, 11, 13])
    (packedLucasIndex 19 47303 0x84211f01b884310763e8c4310b621084228d701884311a8518c63118e298c6210842120e1988223ece518c4211c3d0c68d18c62108e516162108862dc3358c422b4ff27c42189dc188423c093108a18cca2108451a26208977188430c7e4c8c4318ef0)
    (packedLucasIndex 19 48073 0x38c62108c292301b94421146b1544229b65108625d05b10862370a2109e2a8c62208e1b9c432b6eb288661470210842118618d0312884228c530fc3310c41b944239b0210842a0c42110a5f9462108ad3cc31688664fce3188820e6e2c8c4328e1c)))
    (.node (50387, 2, [2, 7, 59, 61])
    (.node (49627, 3, [2, 3, 3, 3, 919])
    (packedLucasIndex 20 48947 0x1a51888a21ce318842120a1f8842108421206ef8b22108830c6831886b61a2210c46d944210c6210c479aca21ac30a084210a81f9c4311365188422acf327c42136831084228662d944269602088b31544218861b9462218b318c62108ca0f2e51884410af4)
    (packedLucasIndex 19 49669 0x1084211461c2c62188e510963d9ca21106ac07e211d540cc62198eb394a22887368c621144cb9c42108421084258c37814423a6051884412c6210c35bac42386d80dc3710ca280c421883728c631084240623d946219c77688420ff631084428b18))
    (.node (51109, 10, [2, 2, 3, 4259])
    (packedLucasIndex 19 50411 0x2884b0e05f18862388250dce710c41bd03d10841a0c62108463ac551886314da3108450cc3f1084319b071084980c6311063b86221085f294431220b3884211862812e510c46987a518845392e310842108e55cc621383d9ace51884610e74)
    (packedLucasIndex 19 51131 0x1442116821084369ca3114e79884218dfc0c563108a262ca31884238622dac422b3e2f8c6220c38b8f6210858c0842130311886536ca31084211c552ec412be02d884220d702884618c421889768c421084773b6209437f9c4238b78)))

private def lx3083n161 : LucasPrimeIndex :=
  .node (55441, 38, [2, 2, 2, 2, 3, 3, 5, 7, 11])
    (.node (53639, 11, [2, 13, 2063])
    (.node (52807, 5, [2, 3, 13, 677])
    (packedLucasIndex 20 51977 0x66310ca7808421084618a6b2886225c59108a7c1ce311062a07e318845112e318c6318c42128eef8c421084212167986221083da0c62194831884432ae518842108e1893eb39442118c1bc093108a4bac42106742644211061d946219c5358c42114310d3e3108422943ff87a21084518f30)
    (packedLucasIndex 19 52859 0x421084211c6aa1ce5110418cd6210c43394a3188c30e20d18c62108e71d0a3188421090b14ce318c623087769c4328fe3108619f1ab1884511a01e884220c531044316c62110c48066b10ca58066d10cc19ec5f188422947b38c6220d1b39c4220957394a21084718b5c))
    (.node (54583, 5, [2, 3, 11, 827])
    (packedLucasIndex 19 53653 0x155621889828c43107e1e88420cee189c43387b4394a511447a1c42127e188c6311443d8c42108aa4dc421083aa0c421084659f872886737ce310c6cb88220d60b108622c031188441366208621d8c42188bb25c42107bf4dc4210e5c)
    (packedLucasIndex 19 54601 0x3a884d4503d18c4229961b8c4311266e884313a821084228c38104e2bace7188a354ca210c41c6ce211856e07ab10882150a528c4530ee3e884247ca510ccfc346219c38394a3108470d8bb2e44228ae3188623dce310c61dec331884410b78)))
    (.node (56873, 3, [2, 2, 2, 7109])
    (.node (56099, 2, [2, 7, 4007])
    (packedLucasIndex 20 55469 0x15442188380fce311042d884218d1f2884211461a416b38c45592018884310762c8c4310ee2a944339a6518842118356506210c46a0f621084518ae3108622ece710c4980f6310c419b442188b439c422087f294a3108c62ec411063f288420c2e19b44328b94)
    (packedLucasIndex 19 56101 0x1b8c42114e1e0c63108460c4e7108631ecd110844c07ab10ca6c1c62110a19cce2114b70fca311049b882514e0b3886d0d16518c6230d631086247c311884412f031086982ca5188463871b58c43506e5188666cc59108421186dd8c4218eb4))
    (.node (57737, 3, [2, 2, 2, 7, 1031])
    (packedLucasIndex 19 56921 0xc42108462860b2884228c9b188430cc4210c66c0ea310cc40c4621887b38c631084241597108424fc631088215203a88425c062108850cc5510846f8c621883982c423bb851084418c751886358c42108467061317c4210a9318c631884710eb8)
    (packedLucasIndex 19 57781 0x63108822603128842118c3d944268e6318c42118ef80c42108421084259c821084228c7325c62188eb3886734c6210845286540c46218990288431a2e718842119a29ac6218d74108422c0a318c4231834d9c4228e631086555c591884229c3ad944258fb4)))

private def lx2921n323 : LucasPrimeIndex := .node (51973, 2, [2, 2, 3, 61, 71]) lx2921n161 lx3083n161

private def lx2596n648 : LucasPrimeIndex := .node (46049, 3, [2, 2, 2, 2, 2, 1439]) lx2596n324 lx2921n323

private def lx3245n162 : LucasPrimeIndex :=
  .node (62099, 2, [2, 61, 509])
    (.node (60077, 2, [2, 2, 23, 653])
    (.node (59263, 3, [2, 3, 7, 17, 83])
    (packedLucasIndex 20 58657 0x39463108c220c4218833388450dc3d1084cc0c62108a7350e73884518bed2884411662094df1ec6218c3081c42108461a033294422896208863108627c0a31888b0fc3169c4412e0d18842108e51ec621183718c62209730dc63108a20e6618944338b3c)
    (packedLucasIndex 19 59273 0x1994421146ac0c631084628f6b188655eda210c41961631884510e8d28c6311982d884212762d94431136718842108e1886380dc42287031886216ca2108451875329443107d80c44238701f884220ded28c42108e76cc3710842b8c4218a1b3884310e38))
    (.node (60961, 7, [2, 2, 2, 2, 2, 3, 5, 127])
    (packedLucasIndex 20 60083 0x7188655604110fe5188622fce718c6230d5c1f4621104381c423bc3d1886559c63108a227c42109d00c4422bf8199c4328f6b1086255c331084228c39c3462108a52cd6b188833516210961e9c421146ef8ea2108451aae210842efca31884511314)
    (packedLucasIndex 19 61001 0xd1884428e051086264c6210c7b59c62114c19c1621087016442297e510961b86273888274c4210857c0c62108a57f0a31088216da2109e518c6228d501084220ddc294a2108c32cc371084f594a3114619fca21083cd8c421084210842109a188ef0)))
    (.node (64187, 2, [2, 67, 479])
    (.node (62987, 2, [2, 7, 11, 409])
    (packedLucasIndex 20 62119 0xc6219484c8845186631884211dc6b8be5108824f03d1084418702a8c4318be528c44106672884419667108ae80c4219458594a3108c216d621087b15442108461a28710841d9c631084212141e403138c6229dd31884221c9f388421084718e7b6884567da728c4519690)
    (packedLucasIndex 19 62989 0x294430c4b45884220dd30c5a511042987eb108820d20528c62118e9e07a710ca299442108a33ed6310c6fd9323108820f383108667c0e210c639ac63188a31ece3108823f06318845107f00f4621104fb9ce710846192e210842fcc37108a1bfc4169774))
    (.node (64849, 13, [2, 2, 2, 2, 3, 7, 193])
    (packedLucasIndex 19 64189 0x1ec63110a41d4a21104368c4333b62c944220836c146218c381084318be2108421186317c621885b0c4a5108461ae0d108a818c422089f5ace21144398c421b205108e4a0c6211043b86e21088315c751884412267188660ea6318842108421084c28b18)
    (packedLucasIndex 19 64853 0x66528c4530602108421084210842109e31ac6311047104a2e0b218886b2c05b108a318c631084758f67188672cce518c42109018ab0718842294f8188420cc3138844127e3108620d3031086ec07e210c44d9ca3188aa6fce2115fb3884220c56b86671884531330)))

private def lx3408n161 : LucasPrimeIndex :=
  .node (70199, 17, [2, 35099])
    (.node (67967, 5, [2, 17, 1999])
    (.node (66733, 2, [2, 2, 3, 67, 83])
    (packedLucasIndex 20 65647 0x7188422943c28c42219375884220d1359c4328a3c105a7a0c62108ae7dc42109ed29462118366fc4210852c144218831e07a510c3f59ba210c43188430e042108830dc421097438c6220c9f104a1b9b62109ff0dc63188a215b671084418fb4)
    (packedLucasIndex 19 66853 0x188431d03f108620ec6310dc799ca5108a37e0a3108860d781e8c6311461b7da7388822dc6210c3a98c42108423947ae344211062806651884510661f9ca2238631084439b871084c18c621144199aa211457d94421889b0c4621ad5f2644210f1c))
    (.node (69073, 10, [2, 2, 2, 2, 3, 1439])
    (packedLucasIndex 19 68059 0x318c44130331084b986e7108820cbe518844107f02884b2d0631088255ca31084538657108420c7e2108439f05b28c4439f04988454cca31084538f6b28c63118c18e1631884211ca1e0663188820dca310cc3b93e21091f0c4a21883cbac4238b58)
    (packedLucasIndex 19 69151 0x3118842108e50d6020943746c421079b1884220661f70a210842109030c68210844b884218c7b388450c6eb38c441079018842114aae0c6318842394e5108631ece510c47a08252d0a51888b0dc62108f32884312ee198c42108424283c99c4210e18)))
    (.node (72077, 2, [2, 2, 37, 487])
    (.node (71161, 11, [2, 2, 2, 3, 5, 593])
    (packedLucasIndex 20 70201 0x6e88431068210842108481b26518c622bcbf68c43387541884222ce318c462861f0c44228a6b394421186f18c6210842124310db83e8c431870189463108ca0cee3108442ae64f8c43387f018c422097318c435b28528c631084870b6209566888431065b59c4330a7f2e44210f54)
    (packedLucasIndex 19 71167 0x2ce3188423945838c62208970fc63188a346c4210839c1ca318c42388380c4a211042bb4a31084238b85fac62108421092727ce2108830c6819ac63114c8c0c62108a52ec3d10961b8aa510c4be0aa318885607a310c68dac421885718842214f738c62114438cc972886189290))
    (.node (73351, 3, [2, 3, 3, 5, 5, 163])
    (packedLucasIndex 19 72101 0x16b188830ca82f884313c3728c4229c9f28843107f40cc3310c41c0c42307970f462188e1b944358aed594622a850a35a5110efc144268f651086256cdb18862162031086ea1ca5108a218fa310ccb18c42209db59ce220877d8c4210846292f8)
    (packedLucasIndex 19 73361 0xa210883770591884429c551084418e6318865261a71884211ca3a08221b4a518846106136944359be3188631520710841a0aa310c47fac4210b7b1884221474c144218907288421196398c6318c4610f6199c62108ca3dda3188453123318c43313fc)))

private def lx3245n324 : LucasPrimeIndex := .node (65633, 3, [2, 2, 2, 2, 2, 7, 293]) lx3245n162 lx3408n161

private def lx3570n161 : LucasPrimeIndex :=
  .node (78989, 2, [2, 2, 7, 7, 13, 31])
    (.node (76369, 11, [2, 2, 2, 2, 3, 37, 43])
    (.node (75577, 17, [2, 2, 2, 3, 47, 67])
    (packedLucasIndex 20 74587 0x2a88452c0d51084b1084318763a8c6220c7c588421084719f020b43b18843107e1f8843122e2d8c42114a1ce05b18c441938d28866186671884510ee728842108e30ef0310861aec3718844286f40fc621885b1084220c6518c44107530f4a3108a615be31884411294)
    (packedLucasIndex 19 75583 0x18c62108c761ca218831bace518c46306e688c43186941056580c42110a899c6318c4611ee1b86631118599462108463871c0c4a211043c0c63108a224c4129a63108422a95c0fca2108a30e03168c62294772884214c55388441276208835f8c4210ab8))
    (.node (77477, 2, [2, 2, 7, 2767])
    (packedLucasIndex 19 76471 0x3158c622888d394a22b9e3108679884218d1c27c62194868884310be210842f94421895b18c4318ad458c6220dbc59c4329ee2089619ac42108c30ee03109c98146219833288421084718e62c8c43106fb1084318b5f28c6210847392f4)
    (packedLucasIndex 19 77513 0x5108620e05b28c44387532946211543b8842110629616728c4230883188633dcd71886335cdb1084e98ea71088316b831084781ca21ac6318c42108e50cc7d1084881ce211041c084218de1894621084738a5f29442114e2d4c63188830d6e2c944371a7c)))
    (.node (81517, 2, [2, 2, 3, 6793])
    (.node (80233, 7, [2, 2, 2, 3, 3343])
    (packedLucasIndex 20 79031 0x318842119cce06251888358c421887b6b46220834c0c6218cd418c421084728be729462108e1babe21084419b620943ec0622108451a1a518c4211ce184da510d430f462110a1871651888258c42108a715b07288670cb62a9442208bf0f44218859988270c6e2a8c4311678)
    (packedLucasIndex 19 80317 0x593884413303108621dd652884230de31084210842128e9e0c6218832e14a2110429882b26c6210cc1aeca310d82ae0621084211ca46b4432ac33108622cc7b288674703d18842108e71c03718c42288371884222c5ff866318842314bf28c42115628ec5528c4431734))
    (.node (82799, 13, [2, 41399])
    (packedLucasIndex 19 81647 0x510862550a310cc199ca5108461b26b38c4418638288421084718684b8c4311ce710caf28c4338b1f3884717781e8c42108cd3c05518c6228c30b94a311042d884218c35c08220d702094f710442b8ea310c61aece528c6211c42a5d621084529294)
    (packedLucasIndex 19 82811 0x1e8c4221830c084210c6310cc298c62108a50c20210842a06e21084518aeb18c422885b0f5621887b3884220c72a1ce311043a0842106371884210847293e2a884220c38c0b2310c62c34e7288a225c37108a4b87a21099328c6211441e4c4128e38)))

private def lx3732n161 : LucasPrimeIndex :=
  .node (89137, 5, [2, 2, 2, 2, 3, 3, 619])
    (.node (86533, 2, [2, 2, 3, 7211])
    (.node (85223, 5, [2, 42611])
    (packedLucasIndex 20 83939 0x18c63108c67d0a3108453ac3d18c4419c9328866550a310c61c082d45da310c41bfc6310c43dace3108423b495834e21084238c31835a311049bace21ad3318c42114a1ad0a3108456ace310c619404110f621084210842109630ec6211433f882515e6188c63108472921c)
    (packedLucasIndex 19 85243 0x312886217042109eb28c42288bf18c6318847323051884410638188421084210842134a1988220d7652884228c3df944211063af16310c619c0e21084230c5f0c44211063d88250cf0b58c422885ec0c42187e2f884226c621084578e330cd6511042bfc5f28c4439a10))
    (.node (87977, 3, [2, 2, 2, 7, 1571])
    (packedLucasIndex 19 86939 0x6210c41b40e2114730fc621084629c5f108624e1631084211c310c3089884310ca310c6b6ac63108c20e6e189462108cb0f381eac432a11b108625cc4128ae7188620e20b188630d781888420dc552944439f63188442871b0c4a318c4668a5f69443112b0)
    (packedLucasIndex 19 88019 0xa310ccf806e2106e29884218c3b2946220db83c4621888198663110a72cca21896d38842118639862d188822d042108b459ce211441d9ca31104187c4110750104a1c1c421067b58c42108c524ca2109ff188431e76528c421084839a3c)))
    (.node (92111, 13, [2, 5, 61, 151])
    (.node (90437, 2, [2, 2, 23, 983])
    (packedLucasIndex 20 89153 0x18c4310e8b18c62108480dc5f1d462108a527c42108834c1951084f8346218856d884218c5310441aec552884228c90a344211068814a5108a23ec3758c4413f62a8c42114e1d6062108456861310441bd0e21084211c6eb8b63108823884218c39b884210a9318c431939c)
    (packedLucasIndex 19 90439 0x189c6311443834a211042b94a318c42121a29ccd71886215e01e9c4220850a0625188820e665c884312d6210851f866728c4511390188464f0a518c4230836987ed10ce359463108470c438a0c6218d83109a3d9c63108a20f2e310844286fb0f44228a570cc4211758))
    (.node (93371, 2, [2, 5, 9337])
    (packedLucasIndex 19 92369 0x188422153468c6221c53f87e3188834dc31688651c70b38c6229883188422b83769ca3108c627ca210c4b1ec421069016c621adf0105a3394a31084240a4cd8c63188a5760b918863206e2108451bc631084539c3f2884412ce210857f8c4210b54)
    (packedLucasIndex 19 93607 0x1b88472d0a2108bf104429884212e03e8842140421085f1084226ce51888214c3d1884433704f884220dd0588452cc42108451bc6210887570a510c4380c421b7e2f884d6dc5b108418fca21083cd94a31084659354)))

private def lx3570n323 : LucasPrimeIndex := .node (83873, 3, [2, 2, 2, 2, 2, 2621]) lx3570n161 lx3732n161

private def lx3245n648 : LucasPrimeIndex := .node (74551, 11, [2, 3, 5, 5, 7, 71]) lx3245n324 lx3570n323

private def lx2596n1297 : LucasPrimeIndex := .node (58631, 19, [2, 5, 11, 13, 41]) lx2596n648 lx3245n648

private def lx3894n162 : LucasPrimeIndex :=
  .node (100981, 7, [2, 2, 3, 3, 3, 5, 11, 17])
    (.node (98017, 7, [2, 2, 2, 2, 2, 3, 1021])
    (.node (96557, 2, [2, 2, 101, 239])
    (packedLucasIndex 20 94649 0x310c44328683e884220c3716da211042efce318845112f438c421143a0cf05288625fce710ca3986e3108870d76310842bd1a3108820cb851084228c7b28842dbc62106218e042109e528c422885ca084218d331884217c6210899f932210854d8b621084519f70)
    (packedLucasIndex 19 96581 0xe210c4fc0aa210c42987a710ca318c631084769301e8c42209d81044ad9ce3108460c4ff0f442110618ddab18c423085be35651084618683d8c42208b318c6311461bfce5188861630210842a61651088278c62110c1b9ca5188423ac56987e310c44adc4129bd4))
    (.node (99401, 3, [2, 2, 2, 5, 5, 7, 71])
    (packedLucasIndex 20 98143 0xa52888a0e3821084698c421869b108420fb07f884560c4210842120eb99aa310c42db4a51084238de1b8c42114310c70189c63108c20f1b3108a7d8c63108a20c261f9c43387185884220c5f2884211466c2c6219497188425cc331884411b671886316e61888431123c)
    (packedLucasIndex 19 99439 0x2f8c422083c0dce2189fb0c4e21084618f62c88450d78210841a0c42188db28c43117e31886215b62f8842108c31ef8d18c42118a6a084218c31b87e31088a24c4128a30388452c06210c7b18c63108c214c6310c62dfc4158f1728c4319b58)))
    (.node (103919, 7, [2, 223, 233])
    (.node (102461, 2, [2, 2, 5, 47, 109])
    (packedLucasIndex 20 101027 0xb29462118e5a0842133e3108625866d18c45186706ace3114a40dca21891f388420c6652884412c3310842e7041131621153318c631084739ca210c4b808421106f99463110439c041106b318c621144b3546219c7898b63108855fc7d1884411754)
    (packedLucasIndex 19 102551 0x189c4211465e0842116e718842295131ec6218c7681c62110ac0f4421065b1084220c3b0fca3188a33dd651888214f0898c431878d2944228836b9442108461a3e18884220c56a0c4239307294446966710842108e30ece71888527c31108a2e7c4128f30))
    (.node (105359, 7, [2, 11, 4789])
    (packedLucasIndex 19 103951 0x6e510882406e310c42b7ca310c4b59c631084750b7c28c4312a0208833b8b2212c370c4a21897f388421478d394a229838104a18fc3f2886b0d3e78884d1f682d9c4310634394a318c4731ae9a88425884218c31bac63108a625be2f8843117fc)
    (packedLucasIndex 19 105563 0x8227c06210937104a19dcb910841f403728842108e315063188852fc315946228dbf0fc42392e5988420f783108625606210c5359ca3108c20dc6318c42108492865059c42108471863017c421136528c4210842128310ebe31084428adf58c62108470dc5eb94a51884611eb4)))

private def lx4057n161 : LucasPrimeIndex :=
  .node (113591, 7, [2, 5, 37, 307])
    (.node (110807, 5, [2, 17, 3259])
    (.node (109013, 2, [2, 2, 27253])
    (packedLucasIndex 20 107509 0x4f44259302ab443106771d5a2194f7588420fb8318c421196ec0c42194370c4e310842386e716c4218831f9aa210c44bc17f1084cc0842108421206cf87a518842306efd8be310d61ed1a518c4211d6b59c62214740c4311884531b6d38c4459e65108620cbe71884410b3f59c631884711370)
    (packedLucasIndex 19 109169 0x3359444106bc1084220df3394a518c4738b7316c421887be0be21084230cd80c4e510846187bf6944211462b87e51884510bf3188432c60710862634621116b58c4318ee5108ebe346311169e084211063d92e210663394a3108424062bfac6318842120a1aec5928c4418abc))
    (.node (112207, 5, [2, 3, 18701])
    (packedLucasIndex 19 111029 0x104331504210c61bcc4110a64b94422083a806e310c6ae062d5888218c42188e710844186370fce3108a20ce020883bc2c62108460fc5b594436bc5918c447a2851083140b2210c4ef8aa210c44d87a318c45186f31884310eff2884339a70)
    (packedLucasIndex 19 112327 0x1e2210c498146211043d946218833288431075028846170a31884211ce198627294453326718c422a85f188431065469c63188c3214a21104eb86231084551ca210c419409910841ae0d11886524c752884228c58d9c6219437d88421065b0fc42116f8)))
    (.node (116689, 7, [2, 2, 2, 2, 3, 11, 13, 17])
    (.node (115331, 6, [2, 5, 19, 607])
    (packedLucasIndex 20 113621 0x1c621958518c63108e24ec6210c531d46211043960a310c44104a8f862d388870ea6210842108421084213862fb44211062d703d588623e0e510c41dec421084230c7b0fce219455c1ce318c4610a61e8c62114418e033694422ac61e8c4319262108630de6208891f9442317bc)
    (packedLucasIndex 19 115363 0x59108ac24d621949746c421071b2884220c3de2c6211041e0b231084232c5339ca31144195c5f108e1a5c6310c43a4031108441a785188630dc5f18c4418ee5108c6814631884239d740c5a3188a325c631888347ca3188861ceed108418fc4111670))
    (.node (118057, 10, [2, 2, 2, 3, 4919])
    (packedLucasIndex 19 116707 0xcca318c46190551084228c6b3946311841b4da210c42850e310cc19705b1084f28c431ac3718c42118a19cc7d288621d605108421186980c621104759ca2108471869f69ce2108c30ef04b88422c0751886224da51088256c621083498c421a857d9ce718c4629370)
    (packedLucasIndex 19 118061 0x394a318847110a210662b9463188a257cd110842d60332884228c341084210842124631ec6218837164a311065f8663188831c60d18c42118a1c0827194a318c421092189ee728c422ac50a1462188851086216a67188618866198662108a30e26b18c4410bb70c44229e34)))

private def lx3894n324 : LucasPrimeIndex := .node (107101, 6, [2, 2, 3, 3, 5, 5, 7, 17]) lx3894n162 lx4057n161

private def lx4219n161 : LucasPrimeIndex :=
  .node (128657, 6, [2, 2, 2, 2, 11, 17, 43])
    (.node (124249, 7, [2, 2, 2, 3, 31, 167])
    (.node (122347, 11, [2, 3, 3, 7, 971])
    (packedLucasIndex 20 120077 0x842108a360b2210834b8b271888339e2210837a062d188423287425c42108a30c36188c4328a5f6884574ce51084211c649704129785109618cce2108830cbe518842119c2a7041287651884431f0b108621cc551886314d6728c4211c3d15a6310848dfc4112efc)
    (packedLucasIndex 19 122363 0x163108850f167188423345c9946218877105638e03768c6228c7c18842108cb0d6e72884418e7f1884311762a9c432965818c4318e8210847bac4210846186e5108620d604f884211463e3222109b7154a21b5b755c4213a62a884310f130dc4229a38))
    (.node (126227, 2, [2, 63113])
    (packedLucasIndex 19 124351 0x6e8c433077c0f463110619fc41113652946310842486c39d0a518c6311c65c35a7110ef18c431b2e2089570cca21ac78a0aa310c4c39ce7108c27ec9f388621946211043ec1a718c4211d61c14a3110c1b9ce318c461ba61bac6211441f88421161f2884319a5c)
    (packedLucasIndex 19 126323 0xe518c6210901b10631084528617188433066d1083716683d884220c98288431136318c631184799c4218856f932210c44a50331084418b81e9c4338e532884220c7327c6218663cc0931884229435e1ce21887699c63108a266c6210837face528c461133f0cc4212ab0)))
    (.node (132851, 2, [2, 5, 5, 2657])
    (.node (131071, 3, [2, 3, 5, 17, 257])
    (packedLucasIndex 20 128693 0x62114dc3946318c47106e310863c4c3338c42118a3ef1a3108421084251c702884b25c4111f63108443939317c3310c498703f1084418703108659b4631884212163b88421069058c421084241437d87e2114508084210be71086234d6310ca28ec6210c41b7da72884511250)
    (packedLucasIndex 19 131101 0x38842108c31403d18c42298531d46311061d4c6210845292b42946220c36e2ce518c4618a7f18c433866210842108e31536d108a4ef1ab28842318540f4a3110419944218834997221143fa08222603329462118310cce510daefaca219cfb38c62115a2ddca31084539278))
    (.node (135209, 3, [2, 2, 2, 16901])
    (packedLucasIndex 19 133117 0x4c8843117889884310f3b2884215c312946228c908066b388451a0a3108860cc5b2886d18c42108423a8bb1ece21b5fc10441970330c46311443d5ce518c6230c5b0f5a211043f405b58c4410603108620f3e2a862211043d9ce21885a9ac62110a69dce2108451abd8)
    (packedLucasIndex 19 135479 0x172310c61a50621084538662c88420ee63108620f70b28c63108e20f0412bca518c6230c3ffaae21143d9aca2108a32c60d18c6211846a3565288a214e621084b16c4210ab40c4e51884650707108e1a7ce21146318c4210848386ff28c421084738b7f38842108421084b19734)))

private def lx4381n161 : LucasPrimeIndex :=
  .node (145879, 13, [2, 3, 41, 593])
    (.node (141079, 3, [2, 3, 7, 3359])
    (.node (138683, 2, [2, 69341])
    (packedLucasIndex 20 137303 0xf46218cfc18842114a2d86e1b8861b8a62108632f04210c6c38c4210842415fb38c4331c3d1084f0fca3110330fe031086983567188aa386218886567c6210c30e0c4210bfb0c4e51084618e1827d6219437b94621883498c4218879bb44210842120a1d4c3f0dc4311ff8)
    (packedLucasIndex 19 138869 0x18842114a2bc033108eef882b1862518c4211ce19f0e310cac18c6318c421084263473b944218857294631884212561ccd6b3888227f052884410f87288671cc3118c621084828b3b25ca219c97e1462188d44d44218859b94a31084210921a93e3d944211466f8c42108466967b17c422a334))
    (.node (143257, 5, [2, 2, 2, 3, 47, 127])
    (packedLucasIndex 19 141269 0xc63108423b436e0c6218c7af882d0dca21187dc0c4210701888420dce510ce9f9463110c1cfd6211c7fc0f6211c7c1084218623188860ccb91084418a9824ca2188381084278fa31088254c373886726c6210c439ec3d28c441127c)
    (packedLucasIndex 19 143357 0x3565188461120198c43186e3188630cc4210832e06e510842318386884214c4210875f87a71088a1666d6886755e8518842119a2a06251084211c659882215c5b68c441ab02088d010842147e31086216dad2944510f9f188430e6672884411f70)))
    (.node (149893, 2, [2, 2, 3, 12491])
    (.node (148193, 3, [2, 2, 2, 2, 2, 11, 421])
    (packedLucasIndex 20 146291 0x421085018842114ab0c4e318c461871b18c422083dc1462189580f4422877328c42114eb17c6218c5299442108a334a0d18c421194f8356318c46332e710841d86671884211d418609f108624fd631088a5d0a2109621086318aa310c4394ca518c4230852b8c4210846296bc)
    (packedLucasIndex 19 148199 0x1eca21104be0662108830c36528c441875f3746219870a0c621bc740fc62110419ac4228f64c9c4220834face5108a314e07f8842670621087b18c6210842109471c2ec8884318eb069ca221df8104e3694a3108470c56188c4318bbb18c4221491f9ca51884631e1c))
    (.node (152147, 2, [2, 127, 599])
    (packedLucasIndex 19 150107 0x18c422083c28c4350f5f104419dc97108e4f71621098d38c62108e50e6e528c422883ff87e1b8844106e210842108e31ff8528867150e21088317c4210845192e2108419d06210887151621145f2884215d67294623183cb92e310c4297c41112b0)
    (packedLucasIndex 19 152183 0x18c4310b0718842108eb16267288620f2e2a884199ef00cd62194782946220c9f2884b0dee3188626dc6310c649703d18c441306210842108492b662f884219462110e2bf062108877604128a5b59ca318847313e5294a21184f98fa318885166631084429a14)))

private def lx4219n323 : LucasPrimeIndex := .node (137251, 3, [2, 3, 3, 5, 5, 5, 61]) lx4219n161 lx4381n161

private def lx3894n648 : LucasPrimeIndex := .node (119813, 2, [2, 2, 7, 11, 389]) lx3894n324 lx4219n323

private def lx4543n161 : LucasPrimeIndex :=
  .node (164449, 7, [2, 2, 2, 2, 2, 3, 3, 571])
    (.node (159589, 2, [2, 2, 3, 3, 11, 13, 31])
    (.node (157321, 7, [2, 2, 2, 3, 3, 5, 19, 23])
    (packedLucasIndex 20 154699 0x41107940c46318c6238d532884310aeb39462108e1d378ca8842340e210862f8c4221831d866510c44d7d6510c47c406318c6311c63850e310ca1a6c7510844306e1f944220857e1ce5108467afe6d884220dd40dc331888317cdb1886765d97108a3dfce211cb8b944212a90)
    (packedLucasIndex 19 157327 0x3f188650f0631088225d6318c4211ca1c5c4210851e0c421084638781b8c622085cf8c6318c6238830f9262108f7104e4f70411207b688625884218c5bd8c4258bb00f44218c3468c431865b58c4220870d966310c4185c31188631f66b108441a634))
    (.node (162821, 11, [2, 2, 5, 7, 1163])
    (packedLucasIndex 19 159617 0x4c94436a06310842315b36884267da310c66cc03328c42118350cb8d28c63108e60e36718c44123e518c622883af8c6311043ec0e528c6311c4458c42209d339ca311563a4c5b10844196100fc4210f01e88421084240c34988225dc9928c44306331ec62108a75d662cac4313ad4)
    (packedLucasIndex 19 163019 0x209431a2ca219c631884229537108426604210905108c1e5ce211cd316c63108465bbeb18842118351d30518844586101084278663188453061f108420db0198c4310b50104436aca3108c658c631104396c3f1084418b971884311a14)))
    (.node (169567, 6, [2, 3, 59, 479])
    (.node (167261, 2, [2, 2, 5, 8363])
    (packedLucasIndex 20 164471 0x415868d38c63108e53944211068b8c6211049e356b11042807e5188830d6e710849f8aa310c42ddca310c65971a7108821f041106d7388453d3e8c8841ba3d438c631084758a5f59c421084718afc2884d75c6210836f944210e7328c4220939b87eb108451be54)
    (packedLucasIndex 19 167437 0xb28844106b82946211441b862318c421090b5fce31084230623d616710ca3e34631106b38c422389f108420fbe3a946211442bd16518883151a318c451b2e2086e998c42108a50e78b1084228cd818c42208ed39442108e30f6e5c8c4221d1b10443dfc330cc4311a5c))
    (.node (172031, 19, [2, 5, 17203])
    (packedLucasIndex 19 169583 0x3318c44107b41884524c3f1084211861afc63108423143e80c4218a181f43710ca318842108c70cce21085ed8c421084629a300cce3108a26c05b188630dca518c451bb6210841e6163108820f687108a4c7c9f188650dcf118862143651084418b3f108431a6b4)
    (packedLucasIndex 19 172049 0x21084ce1442112333884318a6510964b60e310cc4f705f1884411e6b108a338c42114372ca6b388623578f8884b6d0a310845387331044698c4218850c1ba710ce28f0421088315da31088265c4210c63f7c33108421084818bf70cd631884611fb8)))

private def lx4705n161 : LucasPrimeIndex :=
  .node (185723, 2, [2, 92861])
    (.node (179549, 2, [2, 2, 44887])
    (.node (177601, 11, [2, 2, 2, 2, 2, 2, 3, 5, 5, 37])
    (packedLucasIndex 20 174821 0xe718c6230835e14621883359ca5108c278c42189942884310f0189ce21144e98b2510da315462108aa15661f9443116141084240842106e3a94421146387d631084211ca68e0a310c41fdc31188631fe05108630dfe21084398c421925b18c42208d3b9322108451b238)
    (packedLucasIndex 19 177623 0xa31884511b8528c4460ef310842108c30ec6310c63e7195108620fe820885699c4218c3b38c4318a9b3946310847593b85884211461961ab108830ed35188620f6651884410ab8104e1a504128be7108a3d8b6210c41a5da518c42109071e6e5288441169c))
    (.node (182467, 2, [2, 3, 3, 3, 31, 109])
    (packedLucasIndex 19 179563 0x27c42188701043379a2310c618ec313884411a5439c6220c8d18c441071b28c62108cb15ee6a884313f62aac43116381644228a8d188623b2221145dd9c4218878808220ef83108428ec7b18842295f7388431077f59ca318847316d328c4332a78)
    (packedLucasIndex 19 182603 0x69ca310847164581884221c58986621089199442188dcc0aa19886260c6318c631884a12be210842ffca210c44bdc631084231512e0b6728882150e2114b359c42108c317c75108441871810562a1c4210a931884312be72884418e7f0f4311884528adb0fc4212350)))
    (.node (191861, 3, [2, 2, 5, 53, 181])
    (.node (188519, 7, [2, 11, 11, 19, 41])
    (packedLucasIndex 20 185737 0xfa518882671a318c4211ce1e7c7d1084228c5718c4220853a0c63108a215f8518c441ac3118844287b328c430d471b9b6310c64ff0d1288624c0412bfe518863146e7108439706210c5bb8c4218b7c25c62108a50de6b18c6228c78d884218c5cbb4e318c42394bbf884213718)
    (packedLucasIndex 19 188707 0x58c431867c28c42108c198a63108618eca210845186fc1084260c6219459fac621a8ff688452c2e5294a3188ea457831084bc1a2210c469fce318c423143377c4229abc69443333071886347c99188620dc3d3946229c3498c42110a9cdc552884412f14))
    (.node (194479, 3, [2, 3, 32413])
    (packedLucasIndex 19 191899 0x5108e3df037588670dca210836d8f6310845287303fc621104180623108860dce528c421090b16ae5108620fee21084210848193dc1884210842415900c2e2109eb29463188e258c42108462967418842260e31888374c6210ca284c316946228ddf5aca31146685c41127d0)
    (packedLucasIndex 19 194483 0xfc621898b1884410a1b104436aca3108c214b8188c42108c70f163108820dce518c62108495aa6208874b8aa211493c35a711045a082226c6318c421090e27fe71084228cbca084218c53a082256d6b188423347ed94423923f6884189e773444213ff0)))

private def lx4543n323 : LucasPrimeIndex := .node (174799, 6, [2, 3, 3, 3, 3, 13, 83]) lx4543n161 lx4705n161

private def lx4867n161 : LucasPrimeIndex :=
  .node (207923, 5, [2, 11, 13, 727])
    (.node (203311, 3, [2, 3, 3, 3, 3, 5, 251])
    (.node (200713, 5, [2, 2, 2, 3, 8363])
    (packedLucasIndex 20 197507 0x1a510c3741fe310c61adce2109e6a8c4310e1428c4318ff0354a2188b199463108a244c37188632426b394a2108e34ea8d29463108e220621888421186b1544239ee7108c8e346218ce5c88420f302a86221889b98c6211043eccdd108e1e6ce318c423183198c422aed8)
    (packedLucasIndex 19 201203 0x1084220c5c0c4a3108a20f7e518c422896310842d50371884410b7818c62208bb108421146f5946318842434f3f9c4211067e60631084211d67c0c4219c4110d6b1884530a5018c4310f81e884255c33108a1e6ce31088b27c5910862167e188843116d4))
    (.node (204947, 2, [2, 7, 14639])
    (packedLucasIndex 19 203317 0x104439503128c4432c3368c62118472884220c3829463108c62084211ee73884228d1310441d4c590f442208ba80c4218885108360d7e310867164e5110e1f40a3108870c683108663862d2884230c62f9c6221c39f944210a136884310f70)
    (packedLucasIndex 19 205187 0x311884430f8e9884188da728c4211c3f1776318c6229499e08221e062108421084950b9b294430c43ef8c63188a33cce21088334382c884310a0b10842108e30d766e88450ec3f28c6211845bd1a71884211d43e08220eca518c62108497226310863efc411173f0c44212a50)))
    (.node (216289, 11, [2, 2, 2, 2, 2, 3, 3, 751])
    (.node (211151, 13, [2, 5, 5, 41, 103])
    (packedLucasIndex 20 207941 0xcc62108ab0ee82108630e26318862386e7288870e685108312e602a88420ec6318c63188421098a59c6218cbdd8c63108a246e051886b0e0621089327c4218874d8c4210f3c3884211469d87a510ce3dd05528844122e318c631084858ee2108469fc63108822fbe3e8843133f0)
    (packedLucasIndex 19 211433 0x59c631884243d87108e2987a2108421084919e5328c435263018c42108c50ff01f9443107970c431388871576518c4229856d862b2944539b7c10842108c31e7818aca3108ca156e518c42119a198aa510cc2bf06210c46a066d1084518b5f18842108475177316ce2188b39a32210c47f7da3108860d718))
    (.node (218783, 5, [2, 109391])
    (packedLucasIndex 19 216317 0xc4e2189051096b10842187a31888d2d20b2884410b3c0c4621893768841e87df25ce311062e7c6210cb5e1ca518c6239c38374a21866eb8c6311042b7c5558c441165838c42114a1b705910862187e310c66bace511042b5d6738c45196b36aca21084732258)
    (packedLucasIndex 19 218797 0x2a6310c62a0c421887fd9ba31888214e6d1884411f3068c6210842414300dc421889b188450c762108630c2e2d944221c97e0c421930d108620cee1eb442114c998beb1888334e0189c422087ba0c4219432db4e311041f88221f3eb394a311847e5c5518c441b3d4)))

private def lx5029n161 : LucasPrimeIndex :=
  .node (234599, 7, [2, 7, 13, 1289])
    (.node (227699, 2, [2, 17, 37, 181])
    (.node (224921, 3, [2, 2, 2, 5, 5623])
    (packedLucasIndex 20 222059 0xe310c62d7041292e20889b594a310842407e4af0a21084230d020895b1884221d570dc62110ab188430e7820b477a172210883588250ec5918c42289b068c4310b7f288461d3020883d986271088214c5b5944458f3b1f56211066dfce738845132b4)
    (packedLucasIndex 19 224969 0x14a518c4618a849946220d970fca219c6318c421084828f9028c422089fe06631888525c7518c62288e2094b198c4210842394bae2ca318c42120311c1621143bd86671084211c6ff8c421084628f5c1884320fa2108830fbe188c6210842124a72884312c33108469fc3d18c4412294))
    (.node (230941, 2, [2, 2, 3, 3, 5, 1283])
    (packedLucasIndex 19 227707 0x318c442878318866156eb38c44506fb4dc4211063f406211c7ec0c422866189c4211462a6c7d388651fe63a8c42114e7dd0e3108860e60738c42288e210842108e3156e210842b503f1884229c3680c42112170fc63110a198be2108831fa65c9443112172cc422b218)
    (packedLucasIndex 19 230959 0x18842215d415442188b0f944218862f8c6220cf380c42111a210c62a4c6310c619aa621088359c4239b701884310a940c462108a53fc4210c659b442107501084220c3a834e318c467161f18c6220c3d99ca318842109219875369ca5188c3242e598c432b330)))
    (.node (240607, 5, [2, 3, 3, 13367])
    (.node (237737, 3, [2, 2, 2, 29717])
    (packedLucasIndex 20 234613 0x163108820de87388620de6210843eec7518c6228cbbe2ae211459a0be21084230c3ef9ce3188423a99710842167e4c8843117901644218854388450ed6728c6211d42e6c4111ad80cd6211041c7ce318c4231453c1ce718c4239830f884212aed1084228c58dace31106796cd71884412ef0)
    (packedLucasIndex 19 238591 0x3d38842108e340fa51088258622108631086a5e042108832603d2886716a631084439cd11086255c421084211c66cc06210c42af16318c6211c42a5c5b2884228d6ae88451660d28c63108480f4305946311464b8c6318c46117671084228d5b68c43316531084319af4))
    (.node (244711, 6, [2, 3, 3, 5, 2719])
    (packedLucasIndex 19 240853 0xb108498082716661e86221084630a620885ea2ea210c42835652884610bd71084220c7eb8c6318c423b439b8c42108a545f871884430a8d2886216b6498842108c30ee63d946220d13a0842106b01884312c6310c6198842112f728c42108475b3d3154a3188a20c6fc)
    (packedLucasIndex 19 244721 0x164e219431e14421885df9c6211041b94a318c4210927342020885c1644211061d8c4218afb28c42218f9bace3108423959f81ca2188f818842143e3188621dca211c54e144210b8199ca2108470c43bd88250e761f8c4220851b884218c95f8aa3108452a7b0)))

private def lx4867n323 : LucasPrimeIndex := .node (222011, 2, [2, 5, 149, 149]) lx4867n161 lx5029n161

private def lx4543n647 : LucasPrimeIndex := .node (197479, 3, [2, 3, 3, 3, 3, 23, 53]) lx4543n323 lx4867n323

private def lx3894n1296 : LucasPrimeIndex := .node (154523, 2, [2, 77261]) lx3894n648 lx4543n647

private def lx2596n2594 : LucasPrimeIndex := .node (94477, 2, [2, 2, 3, 7873]) lx2596n1297 lx3894n1296

private def lx0n5190 : LucasPrimeIndex := .node (35911, 12, [2, 3, 3, 3, 5, 7, 19]) lx0n2595 lx2596n2594

private def lx5191n162 : LucasPrimeIndex :=
  .node (265193, 3, [2, 2, 2, 33149])
    (.node (255839, 11, [2, 11, 29, 401])
    (.node (252383, 5, [2, 13, 17, 571])
    (packedLucasIndex 20 248719 0x3188626146218858f9ae2108618b4a3108c616703e8c622085282c42110628ecb30c4430cc37288421db671084431a941043f4c0e510cc9d8842108461969b388472fe05188443123b17c4211f1c188430fee2d946221c331eca211047dcc6318c4519b1f188430c2b0)
    (packedLucasIndex 19 252449 0x27c421067418c631884711d6728842319e3108421183d14b81e8c631144c0cc6218ce52944410cb9188442bb65108c2cc05f108a7c1463108423ac58fb44211063dcc4111ad0344a21104ea1ce7108421206f24c62108aa65269e884277cb310846ffc63188820d294))
    (.node (260011, 3, [2, 3, 3, 3, 3, 3, 5, 107])
    (packedLucasIndex 20 256181 0x718c422983ce1a2710c41c6c97108441acdb108a1f603318842108480c45be07a5288451b7619946311443bfc3710845a7c621093fe0be518c4530fb8594a318842407ab188430c2e3108418e0621088525c3f1884410ab02884310bf728c42108cd0e2e21084584c5b164433965b0c5651884613b70)
    (packedLucasIndex 19 260017 0x13231084528e0528c422a83c988251ac631084239c9ba0665188818927c0fc4211061c4c6310c45d9c4211064aeda2128d580aa2108830d0991084418b172884310c3339c6228c5be2c6218c7018842114a9e6ca31888c247e3108638cce21084519e7b188460e27c)))
    (.node (274489, 7, [2, 2, 2, 3, 11437])
    (.node (270271, 7, [2, 3, 3, 3, 5, 7, 11, 13])
    (packedLucasIndex 20 265207 0x4210915c08255aba210c41b94a21084632b0310842119a3e50a51888235ae8d944358b3f688451ff61988431b63c5746218c3069c621084758ee1f9c4220c539882b1cb820945698b22108831c303108a2b4c3768c42118adb866518845117770fc62108462a2fb0f43d188830c6f0)
    (packedLucasIndex 19 270547 0x1ca3111e5fd0e31088b1dee310842118a1b8c6211043de0e210c41a1c63110edf9c4238a7718c431129b1084220cf8c08250d04210c65b8c62110a2e7c6310882266031086c24c6218872dac421106f28c42108cd0cae21084987c6318845136f4))
    (.node (281207, 5, [2, 140603])
    (packedLucasIndex 19 274843 0x84211063970a310c46c6c4210c6369462208dae34a218621a07a21085718c6318c471b3651884431f3f17c4218832ac03d18c63118c3a35671884611adb188423cd6210c47860d7388656706310c43d4d6210c41b944211067a7cb91084211867bdda3108820cb14)
    (packedLucasIndex 19 281509 0x2108483fc621b4e2d94431646d18842294f8108431b09f1084418a3f28c63108470cc330cda5288a27cc3138c422895fe084218c33a0b63108850f7e199c63108c244c6210c72a1ce219479c0c421985338c433867718c4310f7338c422089c9ac422a7b4)))

private def lx5354n161 : LucasPrimeIndex :=
  .node (302837, 2, [2, 2, 75709])
    (.node (294523, 3, [2, 3, 191, 257])
    (.node (288907, 2, [2, 3, 179, 269])
    (packedLucasIndex 20 284633 0x8220fe8210841d8ea310cab18c42108c52c306bac4328fdc154e211042b4ddf109633946318842125a3fdc421091481aed10c4494093108a31884220625dccb310845e403358c44113bb28842108c327a02f884220c532944312c421088327a6318c631184baccd1108620c2d8)
    (packedLucasIndex 19 289727 0xdca3188463168728842108481b3619f44228b971f56311063d61672944211c6382d63188461165f0fce211067b8b221084230cdad946218db583565188423b8581884328be1894a31884711f9f294422095d816631884571a01f884559e2210c46f87e198c4229891fb462110ab84c3318c442bf50))
    (.node (298349, 2, [2, 2, 74587])
    (packedLucasIndex 19 294529 0x1a2114bc0cc312884230c54f8c42108a72f3e729462108eb44e8318842108e71d3071884432367108a31884331613394a311466871ab28c623085429442108c314b6b1886374c631084538e540f4421883468c4210842124331d3e1b9c42114639b66310c44e5c7b28c440c4d298ea3108452baf0)
    (packedLucasIndex 19 298369 0x18c62108472903168c62108e716762c88450d3eb28867242831884470ad415442122ed28c445867768c6220cb698f671884579eb00fc42108a3140751084359ca518847117d738c421084210842135e894035888456d0e318842108425066a98be5288821cc6310882642e1888421146ad5ca3108820df18)))
    (.node (312469, 2, [2, 2, 3, 13, 2003])
    (.node (306763, 7, [2, 3, 29, 41, 43])
    (packedLucasIndex 20 302843 0xf6b1084518f071084228cb7155a3108a517fe528c422989fe066210c42e51132886b5a32210c4b388421d2e7388652d681f88462c601894a2114431646218c776944313a88c884220c571884312b03a88421dee20943e98c4211165afd62108832fee18b4a3108c20c374)
    (packedLucasIndex 19 306781 0x528c4410eb80dc311088234269a8c43187e2094d6c084218cfbe0842106bb29443117e5c884254be188c63188c55ff04c9c6220835e14621ac3718c4312e63188441137c0c462108ab1da8518844513170c4a21084238d14d88251e7e3108668fd5d2886d0db34))
    (.node (320219, 6, [2, 29, 5521])
    (packedLucasIndex 19 313949 0xa2108d059ca31884750a7f18c42228b6d8fa2108fec066d3884230c346b565115cde6c971884410b331546218c9df94a52946238c35be0a210c449703328c621084858a570dce3108a50cc75108a2ae16728c4210902a90421083717ca2108a30e362db4430dc7abb44212b7f188430c21c)
    (packedLucasIndex 19 320237 0xc621084239430c084218c9499aa21086518844312b0288460ea018884220cf7108422676310864a4c63108826470209c59a0c42188330cda219562c9c4220936e1ca518c6212041c1c4218c3d9932510da6b4d63108453af62d8aa2195909b4a318c42120310d3f8)))

private def lx5191n324 : LucasPrimeIndex := .node (284243, 2, [2, 7, 79, 257]) lx5191n162 lx5354n161

private def lx5516n161 : LucasPrimeIndex :=
  .node (346421, 2, [2, 2, 5, 17321])
    (.node (336463, 6, [2, 3, 7, 8011])
    (.node (330383, 5, [2, 13, 97, 131])
    (packedLucasIndex 20 325597 0x73886716b01b884220c9ab8c421983edb46219cdac3565288461216212cb328842108c31cfe3188421084850a3b18c431979418c63108c2260550cc430cc5718c6220c95d8b631884211cea940e211cb99b4e2108a335a02d8c42218759926310c6498ea21088335be518c42108480fd91b8c63108a20da50)
    (packedLucasIndex 19 331391 0xb28c422887074c4211a6d18c6211842e7c3f38c62118c3bc03d18842118a98511b108620c6e31884229c5b105a986c421095880c42188b4104a1a4c4210c63694a318c470e8358146218c3ce07e510d61dec42108f6b9442108a32ea6310966d4cd7108620d6dc))
    (.node (341543, 5, [2, 389, 439])
    (packedLucasIndex 19 336491 0x1084318701f9463108c21ef6689c4310a61f884310ff844c621888189ca5188c30cc7d2884228d32f97221084518fe718842118314e784cac43112f417c62110a1b5ce31084211d4297ce71084519b301f46211046cc03359ca22a9b71f43f10ce1d8c42188d9b86e71084230db299663188820d370)
    (packedLucasIndex 19 341557 0x38c42108c515a85108441875f34442108a30ecb328c4418ab8154421070788842114669ac621b073ba6e510c3115ca310c66ff0621087c188421de65108621c3e198c621144dad1ab38c6230c8310862346e310842108e53944218961888420d2336ac63108cf0ea90)))
    (.node (359069, 2, [2, 2, 89767])
    (.node (352711, 6, [2, 3, 3, 5, 3919])
    (packedLucasIndex 20 346561 0x1fac62108cf1d0621088517d6728c4210901e97fb0f44229b9038842218b0a172210c4b9b442397eb108a7a7ce211c30a70a510c41c06e1b9c441069718c6220c99f9c42397f42cca2188539884210a9c0cca3108421092e272e7188441133325c3f10d62bed5d1086236ee1f9c62108c50cb30)
    (packedLucasIndex 19 352739 0x2a94a21144ba0c631084659bbf16ce2108a314c75288623d20b2884410f82c884b0dc3169ca2288d1bb5a5110ea8dce310c41a4a0310842118a4c0842108a33f66510846987e518845322f0188420f04110feb28c44196534d442188bdf946211148e6c59388620d230))
    (.node (366811, 2, [2, 3, 5, 12227])
    (packedLucasIndex 19 359101 0x5b28862da0b91084228c3b5d462198d4b8b2718c451061aa06e2109baa3442108421092364c592946228cbb15442108a36efe4b8c42108c50cf1038842108c32507d28c4418f6518c4228625e4c6310c66fc0621084529e10394a318c4240833288471666510842298f6d8b25188836f66518c42108eb0dfd8)
    (packedLucasIndex 19 367069 0x1c42108a30d0a318881987bf394a5188cb15be688c432b334104a1a706318c4211ce9dfc3f188422945f69ca31084240661adc42109dfa2ca21a91ca07a1e8c4431c4112dab3884211c64a5135108621fb8d68c4228877108431861b28c433133f16da7110adb5c7d688620ce9c)))

private def lx5678n161 : LucasPrimeIndex :=
  .node (398477, 2, [2, 2, 13, 79, 97])
    (.node (386117, 2, [2, 2, 83, 1163])
    (.node (381239, 11, [2, 11, 13, 31, 43])
    (packedLucasIndex 20 373459 0x1084220c34188433636739442288631886336782a8c4221436e0c4218be18b4a3188c327fe4994a22062ea4c6318c4211d41e530b188422b87ea0623108456a77b27c4268fe518863547021086344d3d10848de0931886338be1e886517c412aeb71044e9cd13108620e794)
    (packedLucasIndex 19 381529 0x3884310f9c188421084728b33188422deed108a8a603f18844306980f442108a30d26d288620ef621084418ed31884235e0198842262059944338a6710844307b310442d709f18c44397dc38c62108cd0dca3108820eee510842108e3346e1f944220933d88220c654))
    (.node (392251, 2, [2, 3, 5, 5, 5, 523])
    (packedLucasIndex 19 386297 0xf43d10c4818c6310842124a7108421fe61f9ce311464861ab18c421090722c4210c31188441063598ea211431b8b22a8c4410657c1bad10c4587063108821ef62088731546318846112381884221c74374421106358c6221ce2c9c4329a53688421146f8ec37188630d69c)
    (packedLucasIndex 19 392699 0x188422148518842108eb14c3d1886224ae5109a59c0410fdfc18842115619fe6710843dac421106186c6210c35e41a31884211c331538189c631084243493f86221084518e69e8c43113100cca518c4238882c884217d6210897f87a2108d6f8c4211e17188430ca58)))
    (.node (415691, 2, [2, 5, 11, 3779])
    (.node (408403, 3, [2, 3, 3, 3, 3, 2521])
    (packedLucasIndex 20 400391 0x1b88420c30189ca318847312930fce311064f87a21149ae2c421106280b23108820cf53188430de631084450b3f0fc62108a70dff8388422147c288433be6ae8c4329c41106343546211049cedab38c45127742884188a62108632f7e51884229c33b7c313884210848307f7394a2114330eedc)
    (packedLucasIndex 19 408413 0x3d1886a2e701b9ce2108471877b104310dc312886224f019e44218974e06272946231c32dec4210853104abb7ca210621f6603108442903368c62108e50cc411269728841ba6d80c4a3108a21cf821084196d67388822dc5958c4418e971884d5eae5988470c2f4))
    (.node (420613, 2, [2, 2, 3, 35051])
    (packedLucasIndex 19 415697 0x146218c8b1884410ee1e9442108c316ee1e884311e5c69ca5108471a03f2884228c6184462188b998c42188be994a219d9fc2ca219c7c80c42197e1b9463188cd46fe5109699e0e528c63108490fc821084418ae739c62119ca99fe21343ab9ce5188a19b63f69ca318c4763f34)
    (packedLucasIndex 19 420683 0xc5a71884611042108831ed6211499b944211bfc16462108a527e0738c4419c35d884514ca21084230c9fb9c4218cffc37e21062cc2d6b188a21fbe31084997c62108309716b288864062210995f9bad10c42b8c421931b44c62110418c6e2a8842108c314a5c)))

private def lx5516n323 : LucasPrimeIndex := .node (373453, 2, [2, 2, 3, 31121]) lx5516n161 lx5678n161

private def lx5191n648 : LucasPrimeIndex := .node (325571, 2, [2, 5, 7, 4651]) lx5191n324 lx5516n323

private def lx5840n162 : LucasPrimeIndex :=
  .node (454763, 5, [2, 7, 11, 2953])
    (.node (440893, 2, [2, 2, 3, 3, 37, 331])
    (.node (434597, 2, [2, 2, 108649])
    (packedLucasIndex 20 427403 0x18c62108424153a807e3108822e7eb39c62118472884211465dd07d18c42289340c4421885759c6318842124ad986e2109770cd6518c460cd52e2ca311161d61a31884528ee51084419f530eee2108fe81ca518c42109219b6e318844106380f442286332884319af716442108a36de62c94431275b18842108cb0fb5c)
    (packedLucasIndex 19 434699 0xa5288451a041106170c4a21ac730cce318842120345578318c4210842128e1e0c4211ed30c4421885dd87e210851f94621862ccf062108dc1884224ca210ceac7c6210c4fad0a3108871570b108429afe210c41a5ca31884210849592f32946221c30bcce3108820dab4))
    (.node (450431, 11, [2, 5, 31, 1453])
    (packedLucasIndex 20 440903 0x13e310cc9ae0592886d177621084b10443a60ff18844106b41543310ca4d86618946211944eece2114f0ba6e211433c4062118540c463110a2db44218895f8c4218939a07a310c45acc93688441a69859ce22143a99c4211061a7ce510842109060c2930fc4212bf7388450fa70)
    (packedLucasIndex 19 450451 0x9e884211461bf031108a79ec6210c43d9c6311047ff042109380c4e5288423ac3744c4218856b9463188423b8f5b8b27288455a7dc3946220cb80fc62108a1d0f7318842386621147ce2ca318c4210921e91672946311c41efcb328c44117b7345a219c34994a2108461933b28c431b738)))
    (.node (471241, 19, [2, 2, 2, 3, 3, 5, 7, 11, 17])
    (.node (461891, 18, [2, 5, 11, 13, 17, 19])
    (packedLucasIndex 20 455291 0xdc621951ae14a2188370f43110ca2bcc99188422951aa0c62110c40c44210ae4c8c4319c55388620e6e2d944339ab068842108c355f831084198aab1088226ce31888244b81894a31146b6ace3108472a290594431336199c42108471bd6528c621090d452e1e944220832e4c3f188650efd8)
    (packedLucasIndex 19 464089 0x31084229c54a084218c9bd87a1b886517c59108a58c063188830f16b108822c7620887fdb7e21088345f6598841e863ac1fe210c44a1b63108456afd3288421f3eb58c441bff439ca31084759383e8c42115c3d9ae310c62edc9710842a6c596884228c39acc6318c631890a0fb74))
    (.node (479639, 29, [2, 17, 14107])
    (packedLucasIndex 19 471253 0x394a3188421243d0f16728c6311c63afc63188820dbeb38862276871086226307388671b4a318c421092e0ebeb18c63108485133f1084319f1039c631146d9404210913f9c421883b38c431bb3428c431333c5746211045c4c415936718c422899abb5631884212141e43e21086317b18)
    (packedLucasIndex 19 479701 0x5108621e04111797188455c26310842118a187a01e9442114c89f0412ad671088246f6310849b6ce31084231439e41a2108834c202108633ee6718c4418b651084419fdc28c4220857e34a518c423889ff8be72884550dbf18863176e2088318ec42108830e3f8)))

private def lx6003n161 : LucasPrimeIndex :=
  .node (527843, 2, [2, 7, 37, 1019])
    (.node (508297, 5, [2, 2, 2, 3, 21179])
    (.node (497423, 5, [2, 73, 3407])
    (packedLucasIndex 20 489061 0x344421106c28c42114e4e7c421088374ca21095fc084213a7c39c62114429b56528c4632fe3108619ffe4b9c4338751808224ee831086224ee1e8c42108c527c750cc4211468b704128eb355c4211068b41ab28c6211c310da6209c6518c63108480cd1998c62188329dc33288670f274)
    (packedLucasIndex 19 498343 0x108423df821084f594a318c4240932994631106a9c06213472c0821b8feb28c6228c73b862d388821dee209590c084211bf829462208da994a211042bb4e518842120316cf020945068c4319bdb46442188b799c6218cb7d8c4218834a6c631888215a58))
    (.node (518017, 7, [2, 2, 2, 2, 2, 2, 2, 3, 19, 71])
    (packedLucasIndex 19 508301 0xd6884228db3a22651888b4f6e51886225dad1888554f0ea884220cf2814621b0531884220622dfc3d2884228cf598aa31888254f818ac631084243484f884220de310842108e5167672886e4678518c42108ee6ee818b4a5108c21cbe18884310a67888457466310842108eb0de971084216370)
    (packedLucasIndex 19 518689 0xb39463108480f48718c631184798f6528845132b325c420ddbbe3aa510c42e0c421956198c6220cd2997231088724aeb2884229c33f70421084211c6acd0a318c63109020cc330c4e5114e5d7ce31888365f8528c4430ed418c42108473866df884214d6210c43bdca2108830e633288420f394)))
    (.node (546509, 2, [2, 2, 317, 431])
    (.node (536849, 3, [2, 2, 2, 2, 13, 29, 89])
    (.node (532951, 15, [2, 3, 5, 5, 11, 17, 19]) (.node (531173, 2, [2, 2, 37, 37, 97]) (.node (529097, 3, [2, 2, 2, 66137]) (.node (529051, 2, [2, 3, 5, 5, 3527]) (.node (527851, 2, [2, 3, 3, 3, 5, 5, 17, 23]) (.empty) (.empty)) (.empty)) (.node (530227, 5, [2, 3, 3, 3, 3, 3, 1091]) (.node (529751, 17, [2, 5, 5, 5, 13, 163]) (.empty) (.empty)) (.empty))) (.node (532159, 3, [2, 3, 11, 11, 733]) (.node (531331, 13, [2, 3, 5, 89, 199]) (.node (531299, 2, [2, 211, 1259]) (.empty) (.empty)) (.empty)) (.node (532949, 2, [2, 2, 13, 37, 277]) (.empty) (.empty)))) (.node (533719, 6, [2, 3, 3, 149, 199]) (.node (533711, 19, [2, 5, 19, 53, 53]) (.node (533543, 10, [2, 29, 9199]) (.node (533509, 10, [2, 2, 3, 23, 1933]) (.empty) (.empty)) (.empty)) (.node (533713, 5, [2, 2, 2, 2, 3, 11119]) (.empty) (.empty))) (.node (535637, 2, [2, 2, 17, 7877]) (.node (534889, 31, [2, 2, 2, 3, 3, 17, 19, 23]) (.node (534883, 3, [2, 3, 239, 373]) (.empty) (.empty)) (.empty)) (.node (536281, 13, [2, 2, 2, 3, 5, 41, 109]) (.empty) (.empty)))))
    (packedLucasIndex 19 537379 0x990cc430c5b2e0aa710ce2f882557662108630c2fc3743310c43840a5108821cc3159c6311862a5c4110f3f1ece3188a2777819866711041ef0a211db0b88221ace518c62121c18720209434e0c4211ad71ec4270da528c62109070e2e18e44218832cfca3108820eb34))
    (.node (556891, 10, [2, 3, 5, 19, 977])
    (packedLucasIndex 19 546967 0x3108662f7831086b0c5ab188463325317c6318c4638615a0c6311044bd03339463108e677a64fb44328e6d59c62108e54cee210841c5b0529463108483938310849bcc42109659884264a01f8c63188c321c63188a50cc421084518e97108420ec9728c443871fd8c42108ad0f2f4)
    (packedLucasIndex 19 556931 0xc62108aa613e310c4b59c6318842125aad4ca5188826e70210846ac03d1084ecfc31388661aca518c6212046acda728c6311dc1ac28310842295d80dca31106b18843106b1f94a211041c72031086f8707d59444107970c4e219c9b1ec62110af8fc33388441073af8fa51088216bd4)))

private def lx5840n324 : LucasPrimeIndex := .node (489053, 2, [2, 2, 122263]) lx5840n162 lx6003n161

private def lx6165n161 : LucasPrimeIndex :=
  .node (609979, 3, [2, 3, 101663])
    (.node (586897, 5, [2, 2, 2, 2, 3, 12227])
    (.node (579611, 2, [2, 5, 149, 389])
    (packedLucasIndex 20 568091 0xe2109d41646218c30a7ca51888216c42108830d2902884d4df07108e686c55108635882254b651084228c3ad40e518c4211d61e07e21093cd94421084238c379b4e71104bb50e318c6211c46b8b65108451a6f82884258b221084230c3737442188339dc9910844186daf8842108a316a1c)
    (packedLucasIndex 19 580631 0xa210627fd0631888314c63108421084212d44fdc6210c46b40a310d8bd406211573188421154b0c4631116bd6c63188452b3500f462108465a2f4394422086310861b7da2114bf807a71084230cbea07e510ce368c42115eb17c3d1888b2ffe6e9c6220dfbd87e5108820d79c))
    (.node (596707, 2, [2, 3, 11, 9041])
    (packedLucasIndex 19 587087 0x210841bd15710847d5c3f18c4419cd5108418c283108442863de062718c621090d35e6739c4413c9f188630c7fb3884221838ce0a21091ea07e310c66e6ce31884531ee1fb462108c53da0b18c44507820947098c42108a517beca884220d35f87a2108830c3571eca3108a20fffc)
    (packedLucasIndex 19 596899 0x1eac421146e870412b3b72884234fe1e9463114419de8739442288340f4621943fb866310ce697c3d2946228cfbd9ce518842386e1ccf83108643fc631104796c631084529c3159ca21184c860311884210842109675f3031886a14c63188451061cf884212ff759ca51884240aae94cdb2886216e30)))
    (.node (630919, 3, [2, 3, 3, 35051])
    (.node (620849, 3, [2, 2, 2, 2, 38803])
    (packedLucasIndex 20 610469 0x3318c4419209b8c4318be1f8c6220c7fb944212a3415433188453103368c63108e20c77f164a21104b0dbe210831a6ca21088314e9c1884222c52c0b2318882353e5108c36ace31884711ab8108421e6651886b1eb0210843faca528c4239cd6da36310c43dec33394a2108e66de6d388620dfbc)
    (packedLucasIndex 19 621611 0x6318c6318c421084d2878d394a3108e247262c8c4329ad7164422bf1028c621084210941b86ddc066189c6211846b6da310c313cc4210836fed6718c6230c3df606310882370e31084568662088b0ba6e31888634e09a9c42208345944312c421088318679188630dca3188860cb7f0fd65188a70cbd8))
    (.node (642581, 2, [2, 2, 5, 19, 19, 89])
    (packedLucasIndex 19 631993 0x510847bf1bf108441ad73108a3d6c6210caaed0d51086224783188631ec7d68c422897398c42292771884e0c3740c46211041e3be210898f94621895bbac422bfb44f4621862ea503118842294970fc621104df944218830afc31188441071cb8842108a316ab0)
    (packedLucasIndex 19 642613 0xa318c42108493905f388671b56518842121c1eec416873fa084218c500dd631884610a13264e3110afdcc631084529ee31086d0cad41084234a82088b2b8821f86e5288622df8cb884224283108654ea67108a346c62108a754ae7108625eb61e88420fefc)))

private def lx6327n161 : LucasPrimeIndex :=
  .node (703789, 2, [2, 2, 3, 223, 263])
    (.node (676037, 2, [2, 2, 169009])
    (.node (666889, 14, [2, 2, 2, 3, 37, 751])
    (packedLucasIndex 20 653761 0x20898310862ffc6310c68fec3088843107b7e0b2188c422887059ca518c473af570dae2108df98c421949c986eb10ca1bda821084418a0d38c62298d70fda51104786c6310842108492ae301884217dab28c6311c41dd0a3188421084939eb72944220d75b9c4211061dfce3108452bed71084214fb8)
    (packedLucasIndex 19 666901 0x8421084238d1c28c42115618ec75108a5e5c3d58c4413af4594a31884212437208421106b104a1d7c413935338842108421084260c31e5031294a2118649d0330c4a3188c20ca97394a318c47186e31084195a87188622e1a528c631090a0f7e518844326330e2a211456987e21084211c61b6f64b884715234))
    (.node (690689, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 71])
    (packedLucasIndex 19 676043 0x4210870188431167f18843323df0dc42189ffc0be52884230d7a80c621b593b88221ece2108835ebe3108421084838716a0c422860598c430cc3c9b442108461975b105688f0331084228c329c13d108418e7eea88421ece2108830cabf6ace5108473065cd88251de18)
    (packedLucasIndex 19 690719 0x3f1084aec099108a1846e31084b87c631888a0ee7017ca219d37a0b25188455af57154421106f0c4a318c421092e4e26310841adf82aac62108c18867828c63108c21ec3f294622889198c42189308146311164b40d738867373e51886627ca210744cecb328c422883ed7c9f1086216adc)))
    (.node (734159, 17, [2, 331, 1109])
    (.node (718241, 3, [2, 2, 2, 2, 2, 5, 67, 67])
    (packedLucasIndex 20 703819 0xb6710c41966051083d0e39329462108cd0cc5f288621435c10842108c33fb85108441867b39c6220ce4988454426210849cf0e310ce1b60d718c422b431db4a21887f154621897e807e210c4b84c3d388655c703e8c622095dd9ce71084618773188425d7e1bad622083bbdcb9688671ced8)
    (packedLucasIndex 19 720703 0x1ab28c6311cc3e0b2210c42f866210c4cc5ca31084570a34c07a210c41ed0e518c451a2df1eca3188a665ae1fac43107d36aca5188473877781e2510c4dd70a210845187d31884214ca3108825fb019aca5188cc0c06310ca4faeab10ce2adce21083b0f4e31084212162a7ee1b9ce7108c215f7c))
    (.node (746129, 3, [2, 2, 2, 2, 46633])
    (packedLucasIndex 19 734171 0x3884310f9c59c63108424283718843306b49aba510c3116f5c0f46218c83188623ebe1894622083354ca211042b9ca310846158ffc2c621883c16c42108a37f3e3188422957abbbe210c41de2831886d157851084587c993886214c421089ed88220ef93374a3108aa157d4)
    (packedLucasIndex 19 746153 0xd7188637cb072884410613b9fe21084519bd30fc42106f7e084212ad80fca2108a33476318c6228c933444211061946e210841c6e83108651f06318c623083dd8b22108830c71b18c6220c33bd0590fca2218378c07d5884228cbdd86ed10ca4b8b22108378cc336ac62118a1ae365288621cb94)))

private def lx6165n323 : LucasPrimeIndex := .node (653749, 2, [2, 2, 3, 157, 347]) lx6165n161 lx6327n161

private def lx5840n648 : LucasPrimeIndex := .node (566879, 11, [2, 13, 21803]) lx5840n324 lx6165n323

private def lx5191n1297 : LucasPrimeIndex := .node (427381, 10, [2, 2, 3, 5, 17, 419]) lx5191n648 lx5840n648

private def lx6489n162 : LucasPrimeIndex :=
  .node (825919, 6, [2, 3, 137653])
    (.node (794491, 10, [2, 3, 5, 71, 373])
    (.node (774181, 2, [2, 2, 3, 3, 5, 11, 17, 23])
    (packedLucasIndex 20 762409 0xb671088364a8b98c4318bff69ca311463b87ab388821db8d1084228d11c34621887759443586f2d8c621104dcfca210c42c7e82a884220c7c104ab39c422091dd9c42123f028c62208b29862210c45b5063108455a36209c3495ce2108b7f87e1b8c441a65f264311888314ed4)
    (packedLucasIndex 19 778049 0x1463108a60f06310c429ace518c62120310f21358845146500caa310c61ad683188441265f1ed63108a217c6210c41ae26310861fcb818b567114ec37463108a214362d87e21899cd884218c35ac09f108ac10842108c31b4e528c6238df8d94421106f18c42108cb1673f18c63188421094a1e690))
    (.node (812869, 6, [2, 2, 3, 7, 9677])
    (packedLucasIndex 20 795337 0xc62110c428c63188ca25c6310c65bdc5f10847cd04110a7ae144213c6210c7199c4218853fdc631084528e9dc32a21083439ca5108c237c5538c42288b2b8c631084628674a34a518c42109219aadf0cce7108461ab180fc62108aa592e310c61f6d571884412b5359ca518c4718794d861710862163d8)
    (packedLucasIndex 19 812921 0xe510d46a6053d8842186272946211c41a6263a866219c39c60e210c4c812e510c46acce51088247d6210c4195f6198c6222839ce1ab38c42109056126b3888224ee1ddc422a3f70cca3110edd6037288620d0a2108833fa6d28c4410f6189ca31884243519d9721988650c31f15463188a31469c)))
    (.node (853933, 5, [2, 2, 3, 71161])
    (.node (838693, 2, [2, 2, 3, 3, 23297])
    (packedLucasIndex 20 825947 0xf1188655e70b38c63188e35cbe510961b882274b02f88420e7d826442108421206384c37188673dd67188860e7ff46ca21b43dd4062108453907b10842118619f6e1e8c42208934dc4228692a0c62188ffb9b6310c6dcc16b10c42c5c752886189abf6b4433b73b6ace318847106ba9882d17258)
    (packedLucasIndex 19 838711 0x370dda211447c1b6b108821866d2946230c939a32210845192941544218902c94a2108c62d76d1886516ef318842108c754764b86221947ba704210832dc07b108af694631158b58c4220959e062d2944211c61a146311063fec9728c422a897987e728c6230d5f6884188a989baa21088317754))
    (.node (869179, 10, [2, 3, 31, 4673])
    (packedLucasIndex 19 853949 0x8421203359463108ea34b65288672cb6b39c62108e55d78cb8843126d818c4318af724c3110c45aec5f1884211969bccb910842bcf031086981323188821d2eb18865663e518866143d04d442108a360b22c884411b73104a895ca510c41b9e2710ca294be3188631c654)
    (packedLucasIndex 19 869203 0x3108446b6bc18c6318c62124c3b86621088318c42106f82e442188941884324d7310844187df9863918862666e5109a3af78b388672d03d18c42118ab16c6219850d86673944230c37dd030e88420d3fc16c6311061c5c4158763a8c422183586d7f1886214a9b0f442108a31e3fc)))

private def lx6652n161 : LucasPrimeIndex :=
  .node (944777, 3, [2, 2, 2, 7, 16871])
    (.node (914951, 7, [2, 5, 5, 29, 631])
    (.node (903211, 2, [2, 3, 5, 7, 11, 17, 23])
    (packedLucasIndex 20 888047 0x38843126d8108422fc9f1086245aed39c62108e51533c288421084240d0b18c441133717ca5188a35862b38c6211ccf9ec6210c33ff06210cc40cc3128c4211d61c52e7f8c422085b464a218838e60e310cc7b93231888217a0188845476631084429267288620c6d7188430e7bb1f433108821d2bc)
    (packedLucasIndex 19 904157 0x62d28c6211cc5c14420c45317c42108461bebf6cc42108a30dad468845246020943af926710cef68c433271f16ce5188a60ded41d4621958b1884429762a86271104bdec9328c42118310e7f828c42114e5a2c421885f1d4a211041dcc9758c4459a7b7c462110a1effe198c63108c515a50))
    (.node (929023, 3, [2, 3, 67, 2311])
    (packedLucasIndex 19 915253 0x15d28c441903eb8845346e2f8842587e21084519b1038842108c30ea581543318c4518f61b8c422083f4f44218852a5c7d18842118a38d28d59ca2108e31f03f5884228c77b944218d1ad862510c4f9e06210842109054da0d1884410670b8c42110e2f8c62108462a73b0dc6219836efca3188831cf74)
    (packedLucasIndex 19 929557 0x1131884410f501084318a63ab4a22085f9884213a300e3a2106e4ed03f6886214bb727c621bc5b288431161f164e211042c4a0528c622bd3ce146318c461061998bed108822dce718842109050cbf41d4621084639f740cc6318c423bc3296c5539c4411a37104a7efc99288670f3db108421f630)))
    (.node (982789, 6, [2, 2, 3, 81899])
    (.node (965759, 7, [2, 29, 16651])
    (packedLucasIndex 20 946489 0x20887818842114a71084218c6218cb8c084212b346ac42108c326f6208625bb4e7188a356be1f9462209fce26a21097681fe5188831ed6728c6310906373651886246681e9462218530cda71884238621dc20788c42114e29766188c431ac62108871629f18842114a19fee3108662fe58)
    (packedLucasIndex 19 965773 0xcc42132344dc6211042c7ca210c42b946318842109219861ea1a2210c44c1262a886534c621088555be1e86221084212062eec416875ca0c42188d5a14423befb1884310f62d8c431065fa07e2108830c63c46c63108a27ceed2884228c53104418df671084428afab862d1088326310))
    (.node (1002913, 11, [2, 2, 2, 2, 2, 3, 31, 337])
    (packedLucasIndex 19 982801 0xc5a218837de031188422a978b9c62110c1987a2114579506210cac6884214d65108822c6651886316c970fc4220979e34e211041a2267108820ec5938c62288d5f8c421863281c4213ef4394a318c42109418923b3c43310ca318842108c1b3f53288421fb970f563188ab2cb1c)
    (packedLucasIndex 19 1002917 0x5c884220c7ee132b188830dc5f3946229c59f9ce3188a216f851083a4e3818ace211441ddbe51884411af739c62108cb6d6e7108621d61c10442b406310c6d9cce21084518e631084dbe0d7108441aa904f4421883bbdce210842315e5188422b554d88277ffe7188631d7b4)))

private def lx6489n324 : LucasPrimeIndex := .node (888011, 2, [2, 5, 88801]) lx6489n162 lx6652n161

private def lx6814n161 : LucasPrimeIndex :=
  .node (1094803, 2, [2, 3, 182467])
    (.node (1060453, 5, [2, 2, 3, 3, 3, 3, 3, 1091])
    (.node (1040057, 3, [2, 2, 2, 29, 4483])
    (packedLucasIndex 20 1021019 0x1faca511446a51a7394450fde310867a4ce31884211c363d78d394a31084859b83188630dc6211953b86e310c47bfd131886217a3816c62188741884217dab38c6311ce2c6b619884220c7ad41371086214ca212d1a80fa21085f588421deeef88450e6b31884221c7bfec38a88452e3f8)
    (packedLucasIndex 19 1040059 0x3d108441a09928867756e19f44210c3169c63108e20c2b038c421084750e0710841dace518c421092290652f8c4211162f5ca31884530bbd8144238b5c5884524662108633dfe21086316fdc18c42114a1ac703188630cc4210974f9c63108a50d65b10442f6a671086227e74))
    (.node (1076399, 7, [2, 538199])
    (packedLucasIndex 19 1062343 0x69b188622e681b86221945f16d65110e318842114a4fe0a21084533e5c594a5114e39866188c621084829663e8aa311041cde6df8c422083b9f1651084230c7c104430c56528c423997cdaba510c42ae6820b43de1ae318c451ace3108820dda518c4211ce1efd672946210901d0ed9d9aa51888c1e350)
    (packedLucasIndex 19 1076401 0x189ca51084240c346aca518c471ac6210c46c4ca310c66d403d28c6228c74ff163108821566bf94430dc531084318efbd8aa21149edc075294441203df88454ccb318c42118e18c761e8c4328650a06b11084418a8d29463108424ad57d88250ea1f104331e7618944220c329cca3188831eabc)))
    (.node (1141139, 2, [2, 570569])
    (.node (1118219, 2, [2, 181, 3089])
    (packedLucasIndex 20 1094809 0x119688622528318c4410fb31f4421883769442114c4ac0a2108835ee87188651ec316ac62108e558be310cc2cca6498842114649ff02d444212ad40fc62110a7c6d5718c441125b1884221c33b6033108a98ed53188443073c8356b18842387e1c5667188650cd6210c41cfbe3108620fa3f108422c2f8)
    (packedLucasIndex 19 1118261 0x73918862160b32886244b631884229491d88256db018b4a318c4711686a946220cbb108420ebf71884222cd19baa21085acf16528c63108497106210842314930fc42287b2b8821887b781b65108822d0316aca21184b104478fc3110842e4ae7288671435b108422d210))
    (.node (1161269, 2, [2, 2, 290317])
    (packedLucasIndex 19 1141171 0x4128650e0c6318c6318842130a286e69a88421ec33e884220c518703359462108480f49c10441b88270ced70cce218916f8b61e88620effc38c422088728c62108480cc53d6c6212d93b944210e10e0c4230a8518862457e1988455c66739462119c38fca210c43bd3e510862277d4)
    (packedLucasIndex 19 1161289 0x8421106c2884b59262c884412c3bd88425fe85188620c0412ac590c44220873d8ea19ac4428f621084419a705fc6218d81e884312ce710c41bd26518844706f7a07a31084211d41e7687f8c62108c75efe2108630ec5b18865146775744210e38d94a2108a62fb50)))

private def lx6976n161 : LucasPrimeIndex :=
  .node (1275107, 2, [2, 7, 91079])
    (.node (1222651, 3, [2, 3, 3, 5, 5, 11, 13, 19])
    (.node (1201201, 31, [2, 2, 2, 2, 3, 5, 5, 7, 11, 13])
    (packedLucasIndex 20 1178101 0x6d8c431bffc2884313c9f68c422983cfdc62108423143f9e0d528c422889c1544238f62c866211042e4c33c884556765188441061aa1c6318c421203116618188437e263108422bdb2b88421079fa0a79108a1d8c4219433c416729463109066fb63dac63114429866528c63109021423b1f4a311144b53e19b4e5188c23d2fc)
    (packedLucasIndex 19 1202009 0x7531084d9d0a2108fcb8aa710ca398c42110e88d03f10844186fca1ce31106de5ce71888339442686fcf93e710dc2e6282a9442208b4288461ff66e944211461e5263e8842177b40fc421084238c340d762108830c75b28841ebc6210d35987a31084211ca4a56e739ca3108e62fed8))
    (.node (1247107, 2, [2, 3, 7, 23, 1291])
    (packedLucasIndex 19 1223591 0x528c4229831940413aa9f0d62212c7b574e21104ad50e510ce7c07e1e944438fe898c4331753b92e18944410b3f1f44212217c1ca5108a2340311084418a6384442127d3108427420209502a9443686e208999f8aa310ce5994631884613ad3188460eef0)
    (packedLucasIndex 19 1248061 0xb21f8c4418b5ea27a310882587a718c453ba6fd8c4221836be03118c441afb00c5a528c4239830d7c631088556363188637e36b5884228c5af4063188830c6fc154a511041d4ae1954420f46d394a31084858bd9c126310c440fd65188460c85b588426e3621086315ce310882273f726462108ab2ebb8)))
    (.node (1318169, 3, [2, 2, 2, 164771])
    (.node (1297873, 5, [2, 2, 2, 2, 3, 3, 9013])
    (packedLucasIndex 20 1275121 0xea738c4518b0598c431a2975884277ae209437ae04210834a606210c419d7651886e5a3631084231c34acc4110afdc07e51084519286886621889b0c56518c421203f7476310861a730210842108481bc5918c421196f9516728c62108490cd1fd87e1b94440fde2a8c431be7724c4210ed7b87e19886b27b7c)
    (packedLucasIndex 19 1297927 0xf442188540c462110ab18c63188c2463e20883edd0593886260c42187e739c4468e7b0ce6210c44b8842108421084258c7ac0aa21083439c42108c30e6ff4dc42108a31dbe9e8c42114a1e7f0b10841e768718c442861c99aa21088317ce210842109030f3b71884311257faca5108a23c29c))
    (.node (1345973, 2, [2, 2, 97, 3469])
    (packedLucasIndex 19 1319687 0x6210c41b6f82a9c4311bfb108431876310868ec0a213854ce063188850dbb318842206229ac6218854d5c6310c63fda03a884b0eb342e56219432bec63108820ce7f0fc421887c9e05b2884228d3280825743e19e44228e62c8623108465265f2cc6210842120372dbbb25c3f1888637ab0)
    (packedLucasIndex 19 1351327 0x10842437e510da1956e310863db56718c421205b0e35816aa210835b604110612d9a27108451876718c6229435cec3088c4220855fc0a2108381884312c35e8c43137d7104376ff02d9c4220c70188452ed6210c45b7c4210835b6c7d288621ce531084227abc)))

private def lx6814n323 : LucasPrimeIndex := .node (1178087, 11, [2, 7, 13, 6473]) lx6814n161 lx6976n161

private def lx6489n648 : LucasPrimeIndex := .node (1017473, 3, [2, 2, 2, 2, 2, 2, 2, 7949]) lx6489n324 lx6814n323

private def lx7138n162 : LucasPrimeIndex :=
  .node (1492261, 6, [2, 2, 3, 5, 7, 11, 17, 19])
    (.node (1423243, 2, [2, 3, 3, 37, 2137])
    (.node (1405751, 7, [2, 5, 5, 5, 5623])
    (packedLucasIndex 20 1372403 0x588422604129a631084428e1bd94423977e827a3108866520310865dad67108a315e5f58843133131d4552888d25a586ace518847112078884534a62108630fe774dc4218855cd0e5108821e66d18c4430f3c1044f0c5a518c623896310842108424a8509cc6210c7587da51888a2d6d0)
    (packedLucasIndex 19 1406039 0x6210c4c28c622185b4dda21104fe4ca310c6195a07108a1e760738844106b2f944218cb79a263188830f61f188431e2581646218c849884576be3188630cc4210c6eff037d8c433060a986621b4371f4a51104c8dcd7108e1cdee318c6311841b47e51886a1ef98))
    (.node (1458599, 7, [2, 47, 59, 263])
    (packedLucasIndex 20 1423997 0xc4211141c08250db535944211461d5ae3d9463108c21c634374a311141dca8d18c44186f3d884210ae18ace3108424283bc4d1b18c6228873ae0b968844106daa066d38c6211c42ad3673886217c37d944330ab8c0c6211041e66eb1884229c3ccf0e210c4196eeb18c42119c49bb2210858bdcdd58c441963df8825476b4)
    (packedLucasIndex 19 1458601 0xdb0cc432a6f459c6310842124311dce5108821631f2cc63108a62d7140c4a3108a67f386e944220830c6c4110ae9e8c622183095c973886225e7c1044c188422e7621086325ae51086254b0ba9c622083c6aca518842406eb1884324bdb1f4e2110619d2e2a9462108ce54ee310866342f8)))
    (.node (1548359, 7, [2, 7, 110597])
    (.node (1524931, 3, [2, 3, 5, 11, 4621])
    (packedLucasIndex 20 1495511 0x6a88420ea7010842108c31cbe1b884220cd368c43107d8c0c42108460e8381884339ce5288a20cfd318c422083af4c4138bdee0822140398884b14c42108451869d98c6218851c507d17c4220837d7ca31884510b70e14420f451adce31888235c372886716e53188422147187c42108833f7f4)
    (packedLucasIndex 19 1525421 0x19862d1084238c501884354d62108832ebe310842108421096f3628f88c4310632e066d28c6311cc7fcc4210c61b94a211044d466189ce3188c52cabc1d4e7288a72d68d18842118e29ee62088d30f46318c4238859fd06310ca6a34a2110633446218cb6d884211f6788c4318f7ddace5188421203d24798))
    (.node (1580027, 2, [2, 7, 112859])
    (packedLucasIndex 19 1548389 0x1b88454ea81e884220c3b27c6219593d8c421883ee40a210c42c6f051084418c3f0cc622096318c6210842109671665727c62110a497786a8c422087fe1462108ae672e188627108a21ac6218db2a12eb108820d7300fc421887c8ec3d58c6228893108420fbdf38843106339882b37314)
    (packedLucasIndex 19 1580041 0x188c42218319704110775f9265288823dc372886b0efdc5884220c7c1f5a5188a20effb154e31084652ad3388420c7db18c42108ca1e31c38c62208369c05f1084228c38fec992886b0dc5b988420ebb01f4a211042eea8b39463188424b456d94a21ad10b879118863177bf394a5114c39fbe1e884237294)))

private def lx7301n161 : LucasPrimeIndex :=
  .node (1767149, 2, [2, 2, 441787])
    (.node (1682449, 7, [2, 2, 2, 2, 3, 35051])
    (.node (1640929, 7, [2, 2, 2, 2, 2, 3, 17093])
    (packedLucasIndex 20 1610293 0x1c4229609e94622085b1084318e5bd9bad188832ce580c4423b0d5109a2f88250c73346c42108a334c5f164631144297306d92e219c9be0c62108a50dbd739c422085be5c9310842108e324b7c294436add91086224e8310862147370c4e2108421084a18e6187c631104fc7ca310c64beee51886c3e634)
    (packedLucasIndex 19 1642187 0x82240aa19886d55d35688620c3b70dc63110c3f6b81f944210847197f01884310a3af94421885769ca318c4212433357e1886231084629295807a2108308f0a210c4a8fc7d68844137df2e4a3108a1b0712a066728c631090a0f1a73888617cd12886226e9738845176b716ca5188a2162fb35c42108a35469c))
    (.node (1724389, 2, [2, 2, 3, 143699])
    (packedLucasIndex 19 1682477 0x1ad2884538b8b1084418763188631471f1884315a5c0dce3108465a282f88451862d38c421090b0f75b188430f7d310843196f4a08220d27c18c431879dd87e210c46f9ba3108862eb7426442108a30d7f01644218855a4c30fac4329662108630d7f31884237e971884356bb4)
    (packedLucasIndex 19 1726693 0x16c4210e0d108371ece210c43f4763a5c4211253e1ca5188a7240552886214c336ace211864bcc33108e2ad76528844116b1812e4b8862167fc288471cbe208621d8be31088b1da05994a3114c5c1aeb18845292e3108440f43dc4c4110fb899ca3108a188bb8fafe310882463d0)))
    (.node (1837837, 5, [2, 2, 3, 3, 3, 7, 11, 13, 17])
    (.node (1801817, 3, [2, 2, 2, 225227])
    (packedLucasIndex 20 1767187 0x288431363c4dd6218833ecc3d0f4a211442ecc6210c99af06210d34c082214c57b884310cd5188634d6618ace31884243438a70631884211da5cd075f8841e8c330c4a31084241dbed8c4218b97a0c42186f0d9ae18884228c379603f18c4428799f9b6528886163530fc4218837b7d6210c4497369e88424ff10)
    (packedLucasIndex 19 1806407 0x14621bc32ff17f108ab87c93109630cce528c42120365d20b18842118adbd055588421186b1f47510ce3faea5188830ff530f43128c4211ce3a5a02094508c05b108441a29f24ca3108423b45b0c5a219438970d52884228c38c7033388650ec3159ca3108e214abb0f463110330e33b0c5a318c4210921a9afcf92e21088354bd4))
    (.node (1872097, 5, [2, 2, 2, 2, 2, 3, 19501])
    (packedLucasIndex 19 1838671 0x1a728c63108490f48209463108422b5f8d8b621062fcf09f188422ac54b504128e618ac63188421243445b6b2886b1c3132884220c95cf0b910844a7202f87e211047d87eb38c623085f25c621897477ca21b45bf715728c443071bd9a22f8844106e1e8622108a316fdf58c42108c5257b32884246b38)
    (packedLucasIndex 19 1872109 0xb3946318842486240cda718842120a19cae6b884312e1315442687d6c06e31884510a84c8c6220c939884218c69e8c6220875e7d6310c46867818b4a518c4718701986621887f28c4358bb5f9ce311145a7782086e3e066189c63108e60d2db1ea2210962108630fbb75fc421891acfca3108825f7f0)))

private def lx7138n324 : LucasPrimeIndex := .node (1607233, 5, [2, 2, 2, 2, 2, 2, 3, 11, 761]) lx7138n162 lx7301n161

private def lx7463n161 : LucasPrimeIndex :=
  .node (2076629, 2, [2, 2, 31, 16747])
    (.node (1988353, 10, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 863])
    (.node (1950107, 2, [2, 975053])
    (packedLucasIndex 20 1917329 0xc5ab38c461104111367f9462108c188a5cf8842108a3167fc1543f108820d0751884411c421088319c6218837cfce310c42a6b8189c622085835c621887b58c62108472abbb1cea211450ae0e3188834f7e9b88454fa819862710842399e31084429c552884412a5b588422df7324c3310882347f8)
    (packedLucasIndex 19 1956239 0x188418b042108832429358842187e51884511a9ce0822150a210c4398c421b3b30c3e2108831c363d8847156fc58c4220830f50a529462309619862b1884239478acd3d10843c5a8518c6310842128e182ae2107a299e221084230cb6f884218c51c7d571084211864cd7e189ca318842124333c314))
    (.node (2033189, 2, [2, 2, 508297])
    (packedLucasIndex 19 1989679 0x34e3108a50fff81884310662a884719462108ab1e6dc38c422343c69c4328e6d18c62108e52c36ba9c433a65728c622087dc7042108831735810563f866189463188e354b631086577a07188671e67c188433861f108a4feca310842334f4bdc59108621efbf0fce3108a25d6bc)
    (packedLucasIndex 19 2033201 0xc4621a9d3a27a211434ecc631084210849297ed394a31084248be1adf0b388421084818e021086337e66a8c43113b0d884218c78cdc63108824735c1ece2108a33404210c61b944218c30e5c4210c61bff82087e3beb818b4a51084240db2d9c4228e62cac621084241477ecdb3188632f7571884754bbc)))
    (.node (2187161, 3, [2, 2, 2, 5, 54679])
    (.node (2125181, 3, [2, 2, 5, 59, 1801])
    (packedLucasIndex 20 2078497 0x3188441278b5aca311981f8822246d70fc6218cb7a416310c62c0c421084629c592884411e56d8b6210830cdcdd394443a330e34e528c63120e2c1c631084628a549aba310c67f5ca211c90ef0a318c631084250664f866189ca2108eb6670718c421084850665c884218c421899ab8c421084212167defe718842108eb46310)
    (packedLucasIndex 19 2125219 0x63108822679c0fda21084628c6310c470c3a710ca1f5282d8c422183c264421084238c7324c6218c53bdc412abfb2e463108a21da581884221473fd0550c46220c370cda718c6238c7f85c412aa32a0c421084239c37de0ff188621ced7105a1d8c63108a20df9f0c5a728c42389b5b5c591084210842128619437c))
    (.node (2228687, 5, [2, 227, 4909])
    (packedLucasIndex 19 2187193 0x8226062d58c42109050dedf18842214e4c8843106f8a14421885b960753886277feb10841d8b6310842314b39cdbf1886234ad428841b3ef42884310e77d94a311065987a3108821d2341f46218c3a8f05f38c4211945adc3d1884410bed594a31884810fbed87fd1886224f1b0fc62108a745e10)
    (packedLucasIndex 19 2228711 0x9a9c43122831086216c752944410ed6da6e210883266b868c4331ad0574421887acdc313884228c3b6fce3110a6b6c63108862473818c63108472abb43884220c3b0c56728c6239c7fc7d1918c44193bca166318c451916510ce3e7be8d94430d562d884311bed18c6318c42488d685d6b388421090354ef4)))

private def lx7625n161 : LucasPrimeIndex :=
  .node (2487097, 5, [2, 2, 2, 3, 3, 34543])
    (.node (2362159, 3, [2, 3, 3, 131231])
    (.node (2322497, 3, [2, 2, 2, 2, 2, 2, 11, 3299])
    (packedLucasIndex 20 2272397 0xb6310842314904f4a21b471e5c311084fcece51084230c91cc0e510842109031df9428c63114619b567294423a86185c6219477ecc5918842286c5f7e06d866511044bd6849946211445e6c411136728c621084248746b51ab394621090188633d88250c6dc38843106e210863273df18c6318842124a2bef62d88452779324c42108a364b18)
    (packedLucasIndex 19 2322569 0x1994a318c42125c1835a218661d86e3108820eff71084220c53d403169ca2108481ab0d28842108e31cc316ace311861be264f9c4220c3ea5d621084230cbcae05f38c44106f3c06eb3888217b135fc621103624cb9108a2fc70210842beb04c8b22108a3153330f4a528c461967b39442108c61c33318842262f31084254bb8))
    (.node (2422727, 5, [2, 751, 1613])
    (packedLucasIndex 19 2368043 0x4111fb0388450ff531084220c730c4621945df505f68c63118641084220c9fefc421084230cbf0c56728842120cf18842234b0bc0e211c7c1084318f618ec42287f7988421084618abaa07e31884232c9d8f0ff10846d8b621084230c7eecddf18862276970c3a510ce5fea6310842108e57725c)
    (packedLucasIndex 19 2422741 0x14a5108a2150550cc621084729f30f884218c7bfccb91f44312eb0c26a210c42eee0d588652cc3f10842108e30e63739462114c2f42619e4a219cbbd70421091a8356528c6212142bfee210844192e210842c5a87108622d13528c422ad18e4c33108acd5ce710c41d6be718c622887196c621088574698)))
    (.node (2595787, 2, [2, 3, 432631])
    (.node (2552581, 2, [2, 2, 3, 3, 3, 5, 29, 163])
    (packedLucasIndex 20 2487113 0xa2108b7cc05b2886d25cd710848ce7e71084adc70898842108c30e7b069ca5188421243314bf718c6211441b8b23108451583a86cdb1f44328fb4a0c4219592a1ca3110c19866d5944211c6318c4318771e0b6728886367e31086f8704210c63bd7e528c4211961b86e7188452be9f1ece211067c57e598625108a25fe58)
    (packedLucasIndex 19 2556419 0x5510862172b82e4423bc930c462234331084220c3bb403bb8c422083010442b9c63188a517b5b0dca211041b8842108a3346740e3a210c439db018b4e3188424285cddc9918c42288374d462108460dc5cf606210c44c08221fc33694a3188e36cb67188422943ce5ca310886342b344ca5188ac46b18))
    (.node (2645359, 3, [2, 3, 440893])
    (packedLucasIndex 19 2595793 0x21084228c5baf04168a62108630dbb310445a768ae9c4211466b70621084538f619b567188c539a259886236b6d594631884249cfed70f118c422888728c6229c332884312c4110f50a2ce718c42120afd405918842118a1952e19f462110470cc421106fe7ca31084211c3125e535884236694)
    (packedLucasIndex 19 2645371 0xf43d28c4510b30c07e18884411661988470cb7f0dc426921780c422b7fc104ab39c4220877b9fe2108451babb39462218bb8d09716c6211442eeb83d944312cb9108421186b388451f1a528c631084251c7c0c5a728c6239c5d86c62108421084212ca885a65188623eb61b884220c5e8dd631088274e74)))

private def lx7463n323 : LucasPrimeIndex := .node (2271307, 3, [2, 3, 378551]) lx7463n161 lx7625n161

private def lx7138n648 : LucasPrimeIndex := .node (1917017, 3, [2, 2, 2, 29, 8263]) lx7138n324 lx7463n323

private def lx6489n1297 : LucasPrimeIndex := .node (1372391, 11, [2, 5, 137239]) lx6489n648 lx7138n648

private def lx5191n2595 : LucasPrimeIndex := .node (760769, 3, [2, 2, 2, 2, 2, 2, 11887]) lx5191n1297 lx6489n1297

private def lx7787n162 : LucasPrimeIndex :=
  .node (2984521, 29, [2, 2, 2, 3, 5, 7, 11, 17, 19])
    (.node (2846479, 6, [2, 3, 474413])
    (.node (2762761, 17, [2, 2, 2, 3, 5, 7, 11, 13, 23])
    (packedLucasIndex 20 2702701 0x7f932218664dda01b8842242170cda2194bf2cc3f288872463010842108c32506210d94bb4621885585c5918c6229c5fafc4129a1e80c631084628f9d80c4218893104a59fe6d108421084819bfee06618b4e211842d676510842d768b394a318c424985b16d621895fd9c62108421084a0d85b8cda310c4b8eae31886375fd4)
    (packedLucasIndex 19 2771333 0xe3108450fc381f62210663d9c4218875bfd1318c4229894b61a729463189031f06210854fdca2106649fa63e946210847593e51084419b37a07a310c63a0aa738c45186e1e8c4311a3ad94421084632715c0c63188a216058e884313c316aca3108e735f3314e6212c3fdece5108835dbb346563110619fa74))
    (.node (2935433, 3, [2, 2, 2, 37, 47, 211])
    (packedLucasIndex 20 2846491 0x6aca318c42124e2a0821e8ae3109a8af2e3188655fbd414f2210834a604111be310841ffee518c4418699d87e1f884411a56e0ea31888235ab40f44218953dcc5b38c4418a619aca51884241d54851ad1088215d6310842314798c1df28c4410e3ad8fa2a884211862f862b108451961bd9323188850c356f86618b4a3118e1c7618)
    (packedLucasIndex 19 2939291 0x38c435be901884311d5d2884228d62f88451fa3c18c431b0a310cc3db56528c6212045cf3e3108620de9758842114698de0cb9c4310a3081ca311044b77e189c62208bef8822273b40f4e2110619f28498b251104b0fc421084619a63e8c6220833eec5b10842108e3377df0c4e518c621092b44a7c)))
    (.node (3160063, 5, [2, 3, 3, 17, 23, 449])
    (.node (3063059, 2, [2, 1109, 1381])
    (packedLucasIndex 20 2999543 0x31394a318c4831b8718844106e18b4a51884241c33bfda318c4211ca4fc307108620d15710845b8b5b1886336eb718c4310a6518c4228933bf0d7188422943d940e710c4698c4218838b8a9b108441929fa34421106318c431125d834e2194730cdab18842120350d2533884224bb70cc4229a56f88255e750)
    (packedLucasIndex 19 3063083 0x1df5886547f9c1666210c418c7620883b18c63108421084261473ad07d188631479c18c6211443eeee598aa2108a34fc7558c42118a28ff6188c6220cd18606210c4c105af1f46218cb8efc6210cdad50b31546221499b60751556220854afc7ac884278eab188826c35316c63108a246a7b16463110a1bfeb0))
    (.node (3229189, 2, [2, 2, 3, 59, 4561])
    (packedLucasIndex 19 3160103 0x1e8842108c3276d05fc62110c1afee5108441bc330c4631884212563b7b06b944338a7ac075518844293b2f9322f884410763108429fa61f94a2114478da81e884240c6318c62120a1b92e3108450c45ca6c6210c5cbc09728c42119c1dd381bed62194dfffc33e8c4318ee2c88421d7973fca5188a31ca97388426e298)
    (packedLucasIndex 19 3229207 0x2d94a211441bce89e944211469b676b108310dc55288624de9018842108472860310842294770da251088335a37108431867b994631104bdcf0bf9462208f0c082d26c3159c631884828fbd99462186279cb851084228cb9e506210c3fb5c6210ce18b567288ce2e7b31884221cfabecb3188637cf90)))

private def lx7950n161 : LucasPrimeIndex :=
  .node (3656593, 5, [2, 2, 2, 2, 3, 3, 67, 379])
    (.node (3464183, 5, [2, 47, 137, 269])
    (.node (3380197, 2, [2, 2, 3, 281683])
    (packedLucasIndex 20 3306713 0x3884310b94c146218c3ce4c421088378fa51884232c9b8c06210842314798c0316aca3108e60d7b718c42114a1f9c4211063ccbe5c862210846193f580661894a3188e20f059294a211843d8b619944412f931084245ffc18842108c72679718c42208b0940d7108441925fd8bed10ca3d8842116199ace7288a18ba7999442110c1bded0)
    (packedLucasIndex 19 3403391 0x16463108a20e2d06ace528c4718f70f9ca31104599c62110c3def05188633ceb00caa21083cd4cb327c42208618946220d1984ce318c42108496aabec0c63108a2260b3164431136318842108ea1ee1f18c421154af76020862c28841986ef886e219458c6cdb5884211865f944210842109235dfb710842743bc))
    (.node (3552103, 3, [2, 3, 3, 197339])
    (packedLucasIndex 19 3466867 0xc42110a3a0aa318842109054dc3d6884410ef499c422977ee06790c4432863fe08226cbe518c6228890f6ca51884231c328fcb32884228cdc9e0753944210848186b6e1ba718c42308b6a5cb92884228c5310445b72820945c6b5a31146759443393b499ca3108465975df861d108441a7d6b8c6211041a5b34)
    (packedLucasIndex 19 3552137 0xf158c6228d9f81ba51088225c42108832df3339c631144ef5b03188441120318c44192e31886225fd30f4a21106fb4cd528c4430614d50931ec6220c32ae0621285ddcd1938c42289535944358bd5e0c4219830464e2108a517aff17c4211061b862d394a211c67adee3e9c42108c32439710842753b8)))
    (.node (3837217, 7, [2, 2, 2, 2, 2, 3, 39971])
    (.node (3730651, 10, [2, 3, 5, 5, 7, 11, 17, 19])
    (packedLucasIndex 20 3659717 0x1130f44331a1ce0c631084628661e88425d313108425d7503884220d19a4055108625926d10c4b108431a339b946211048cef0318c442b0970fca220663993231084233d9dbaae51884550e70808250da1b58c4222836b703b8884311f63188621ff371d442686d9d8b2318c42308738dc7539c62108ea46798)
    (packedLucasIndex 19 3734617 0x18c6311466a1442188970dc42110a2ed2e1b8843113188082d153f84f463108a21eda310c489cfe2c87e3188a21563318843286d9c40d728c4419771c066d5946211c3e4721f1884350b6499443123968066189c631084828f8310844393ea988421084240c9abcc6210c5987cb31886275f730c5a528c62120c1aef18))
    (.node (3936967, 3, [2, 3, 11, 59651])
    (packedLucasIndex 19 3837241 0x188842108c63c3341084255b6718c63188e30dc551886324bb810446d7683188633ac422ac3089c4211466dd2619866d188a30c350a07a310882257b868c6311443e77e4c88420ec621084211ca3eee01c746218d30ad03159463188424b45af7dbf18842118a1b862d38c631090e4fab718c42114a89ffe2c8c42114a1a76d0)
    (packedLucasIndex 19 3946799 0x738c4418e8718842294b1c4d3558c44187939bbe210c46eef82108486ac42114a4a6b63d8845187e3108421084938b6d2886b54f3827c4229281bac6211442987a51888624e5b18c62114c9f7b8b394a318c4249882d884188dab29462108497073c988221c357588450c39cb86e510c41ade78)))

private def lx7787n324 : LucasPrimeIndex := .node (3306707, 2, [2, 13, 89, 1429]) lx7787n162 lx7950n161

private def lx8112n161 : LucasPrimeIndex :=
  .node (4499351, 17, [2, 5, 5, 29, 29, 107])
    (.node (4249361, 3, [2, 2, 2, 2, 5, 53117])
    (.node (4129651, 3, [2, 3, 3, 3, 5, 5, 7, 19, 23])
    (packedLucasIndex 20 4037881 0x32e2108451870f88c6220c930fca2108a3562373884310672fc06210cc29430518844106619862b2944658da3108421090a14ab74d44218870fe041154dfc71f10dc43127337546211041b8627294631084968b3da344228ff6fa26310c63ffa819ace51884240621e66629ec4211e5c9ac63108a62427355c5b10ca9cda6d59ca31084248661b63f0)
    (packedLucasIndex 19 4144121 0x42109020945bb6d6b5946211cc1b862d38c621084979396e1c421106cceb01e8622188bf1f45510c41dca6ae944220999e6cd5154a220833bc70318866340e318c423385da7c42108b4b4c3d28c441a23fa062d5946311d43e06792884228c9b0f43118c4569a92d93e51884510736f884212e3c99ca31106197f5c))
    (.node (4374373, 2, [2, 2, 3, 17, 41, 523])
    (packedLucasIndex 19 4249391 0x7a518c4211ce4d4f02f8843106bcf8b23108823f71f164a211049a4786d8c622085868c4220896dec9718862388252c7ff17d63188a34e6d00cda718c621204c18c43187e710847cdeeef946220d94970a31888217f182884b37bf310843187631886317f930c5a728c42120330ef3cdb4a311062ae350)
    (packedLucasIndex 19 4375799 0x1ae31084528706a88421084212461e7662a88421862b39463109060f6d436c75188830c0b318c42118e6de3e1e87a21084618770d9e2b588873ea170f43358c623083087b8310863a062d394a311c61996651084210849587d1b8842107d880be2a8c42288f8a60e710ce3f946218cbd94d3518c42118aaad2e4c9c621156f9fbe1e8c62114a1fdb3c)))
    (.node (4712443, 7, [2, 3, 7, 29, 53, 73])
    (.node (4604609, 3, [2, 2, 2, 2, 2, 2, 71947])
    (packedLucasIndex 20 4499359 0x1f6c63110641084215c631084231c9e85cdd1ec42209bda41a5188451325438843193dc987e51888625c331886265263d884311778e07eb10caa8ce0b188631f2170cfa510c42b8ea5188861f2900f563108a20dda728c631084252c55df06210d1296ca318c4231c7b0c5672946238933b5c9ed884775f1f26662106e1ff6d0)
    (packedLucasIndex 19 4618879 0x19944220cfab703f0cc63114675fca21885717ca311064eca05108620f7bc28c4312e6528c42288358ccff35c430f43dffda2106298670286c4210bd9a0c6218cb3ffca51888c1cb5b38c421084240668b7a03188633705f58c4419663e9462108c744b5f18c42108421084262c99cfc42108835d7731f4a311041c4ab8))
    (.node (4867481, 3, [2, 2, 2, 5, 121687])
    (packedLucasIndex 19 4719593 0xa310882150313886214ca210c4294f631084a9f706bac432a07b18c44106e3108ccb5eedf8c6311443b8aa1f94445bf95a07a2114f3de0a31084230ae8d6ca310c67b86651888326f345ace3188c315f141644211061da36310c61bc79b25ca31884650affb884218d7fc5d6210c42ae6d8)
    (packedLucasIndex 19 4883759 0xe21084518a0498c42114a2f8be3108421084929ef3f87e51884210907672383944311bdd8356718c6210921fa73b17c3f18881a8ee2088df84d371884411f1fe061d10842118619e7f80dc4212edd98a7b18844393efd9c4220977df037d884220c705884b1eda7108821d65739c421084719a3cda7a518c4560a51cfc5b29463118e2de3b0)))

private def lx8274n161 : LucasPrimeIndex :=
  .node (5569211, 2, [2, 5, 103, 5407])
    (.node (5266823, 5, [2, 11, 53, 4517])
    (.node (5161187, 2, [2, 1031, 2503])
    (packedLucasIndex 20 5032151 0x8994a3108c20c04210c636ace518c62408d6ecc3df884313214a34425967ea35672946212143e76e6dac62108ce0dc33694a31884831693dbbe318c4512637c06221088317f5024ce219d7384c931086214317108431b67ec062d29462108493ac6210c3c0cca511164d866718c4232c73cdd621088324b771ec6211041e4e13104a29e750)
    (packedLucasIndex 19 5161229 0x20b4fbdf05b18c42289b2b8b27108451bdab28c6310842507adbd034d88420ea980ee2510cc79f2e2a94a221c7f38c431861a87c6210c37f5782c8c6311542a5b81e884311714bb2e3108452aae1886231884629734a0821f8ed6e13e210c45e6ee2108635fc551084418ed899442127b3d8c42110a19c678))
    (.node (5408311, 3, [2, 3, 5, 41, 4397])
    (packedLucasIndex 19 5267837 0x18444218836af03159c6318842494309eee51086344c4128614ae0411317324c433bc6212d39c6c59288441077fd9c421373be0c42108a73f16211497273a21099697c4110679970631084529a07108623f31f2cca3108a21da971884221c7195c931eca211441bc3ff1d72210c42ad610)
    (packedLucasIndex 19 5408323 0x82b2deb03543710ce2fac4229efaf92e3188857f774104551d6d00f4a3110c4e6363a9ce3188473069c98c4218eb9d9c42189379716310c65c0c421339298c421883316d67110e1a57b446567110a1b6a01f8c43116b198c421893b16ca31104dff267108620f2f398622107a2ff358)))
    (.node (5911921, 13, [2, 2, 2, 2, 3, 3, 3, 5, 7, 17, 23])
    (.node (5726459, 2, [2, 2863229])
    (packedLucasIndex 20 5591297 0x16b10ca2fdf8518c4411e50d92e318c4211ce4f87e198842118c7967818862210842120681884724c3710842108e326bf754c62110cdb53620883ad5606d88426ca78374422ac308884310c336aca3188ec1f6dc188434fbd7188434fbf8108421084240c3717c4218854b6ca21093f86c991ec421146187fd33c4a311041ecef4)
    (packedLucasIndex 19 5768393 0xa51088a1cb9c108431a26188842563774f46218db1ae03d0f4a311563e4f8d5946318842129c186be31084428be518c63188421096198f9598c63110a4ee389a8c42108472bbd280c42188d98fc42108b738c42108ca367181ec62188543884220de19aca5188421243d6737f1884211565deee598843107d6f7d6210c4387ef8))
    (.node (6099601, 11, [2, 2, 2, 2, 3, 5, 5, 13, 17, 23])
    (packedLucasIndex 19 5920171 0x3d0cca318c4711edda0c4210842120adb6f62c8c431966518c42119cdbe305188620f063108825ba6310c48b5667f8843123bff93e31088215f36806e318c631884910e81f9463108c62ed3515443107def8b2710c49dd703188636ee851886a25c751886547f3b27c42188b2bcc95e884567efb29462114c1dc7b4)
    (packedLucasIndex 19 6104687 0x1884310e03108442acb9188631577b18c6211447e670df8c42114a3feb8689ca22183c95ee5108e4b871d10843ff76d394a31884212962ddb3c0f4e21084628e7280ea73944211c63188435b463108421203f0d79c154a311063b5f01874e21943b0c4e528c63109223c35317c63188a31dbb716463188a22661f2884a7c358)))

private def lx8112n323 : LucasPrimeIndex := .node (5014579, 2, [2, 3, 173, 4831]) lx8112n161 lx8274n161

private def lx7787n648 : LucasPrimeIndex := .node (4037863, 5, [2, 3, 672977]) lx7787n324 lx8112n323

private def lx8436n162 : LucasPrimeIndex :=
  .node (6906883, 2, [2, 3, 1151147])
    (.node (6607487, 5, [2, 23, 379, 379])
    (.node (6418913, 3, [2, 2, 2, 2, 2, 200591])
    (packedLucasIndex 20 6249101 0x8994436868310864bdbe528c4418f618b4e518c4242897ed09f6884210848197820946718c42118375e66df94622093ae7c4112ad7e062d38c631084959167288872d7fb0cfa3108820cc7bc88450e2b0a14421179398b6210c4dd5a019b5652884711adb988250ec7b0f4a3108c70c7fbf884210a99e7c6210c43ec2d0)
    (packedLucasIndex 19 6435371 0x10561ace02d87e211044b884211061a429b24c3710ca1ac694294430f5019862b288421206316a2310c4bdebe310841986ff108625efbc16463110a9e73819aca518c62408dacfc7b388620ec3159c6318842494dae41190dc4211465eee81c74a2199f2eec4210c6b104ab9e66710844186f7bece518c6311dc38f7f8))
    (.node (6760379, 2, [2, 3380189])
    (packedLucasIndex 20 6610159 0x4210c6c0f4621985318842229368cc4110618c40e71088314e104f442108a37862d59462109019a37738c42208538ec3159ca318c4839673c1c6218c3c2884310c621143185b67108630c617c1ce2108a50cadf986e310c6195bfc18c43187309b4a2108461a2e3d8c4220832bcee18b56318842124a1d42db27fe2107e2f4670)
    (packedLucasIndex 19 6760399 0x58c431aab4c0655288441065299c42296e318c6228c32cd113588623db940c3ab10882462f31043d1b56728c6210921b9edcf8842108a30d7d4e0625188822c61075462110c76ace528842124631884546ed03884261ba310c66d76631084429d73108623d29b17c421379af87e510c41defb8)))
    (.node (7351343, 5, [2, 3675671])
    (.node (7104221, 3, [2, 2, 5, 355211])
    (packedLucasIndex 20 6906917 0x1462198db8f0e21087f8dc5b109a359ca518c621094199bf481722106e4c62031084451c339884310c316ace3188e3263b30fca2108a35f2f84f4e21104280c421985338c4332af1dafe31884510739970d12644329364f9463188471329ac084212af6f86bd3884411ee2108630ceb7d866198c44287d686c6210ca3e4ef0)
    (packedLucasIndex 19 7104241 0x3108a5c1c621a99eccca3108860c3da992e1988650f7b5814a2108a32d062108331084264ad34f49f10da39e7e1e8c432bed2a1c421887c16662108619b4e518c424085185261bfc4268a549d1a71884211ca186e906aca318c4210942b179f98fa31888746d62108451867385dfb1086216bb8f9462110c49fa38))
    (.node (7534801, 11, [2, 2, 2, 2, 3, 3, 5, 5, 7, 13, 23])
    (packedLucasIndex 19 7351349 0x3a87e2186618e2900cc3138c62108492963cd8c4218be318c44196508166b188826cf7427c621084239470d4da21087b0fce71084238db3dec55154a222c30a6b02088380dbe310845286dbaece21145f0c442286dbd50a310c618cad0108420ea1755ca3108463a361fb4a5288c188632cec31394a318c424883fec769a87e31104396a9c)
    (packedLucasIndex 19 7548241 0x62b28c631084251c3c0fc62188772cc5f10ca2bf6e8c8aa218913961b316c42208948e1a2109389dcd128c4472b5398c4210842120a4a6767108e1c5f343884220d051086218c421ac6210c41c0c421878728c42108eb0fd1b1084211864ee7ee9884211466a4be318c42118a18f6f758c6211441e7ed8)))

private def lx8599n161 : LucasPrimeIndex :=
  .node (8652593, 3, [2, 2, 2, 2, 13, 17, 2447])
    (.node (8139589, 6, [2, 2, 3, 678299])
    (.node (7936139, 2, [2, 7, 7, 47, 1723])
    (packedLucasIndex 20 7685497 0x38cc42188faa604168763108624fa571884221d3eaf1fb2886b170e3108423147b0ebe3188850daf9987a318c62109018b3bc99c4210e1afe1950cc4220833edf02d8aa3110a8dfee310846d8c42108462a399c0842112e2a87e210846187b4e062d38c631084929c33294a2118419433b4dda711049bc665108620f359987a710ce3c4a9c)
    (packedLucasIndex 19 7953389 0x19dce219cb40cc3169c6211c47154421106884ae7108624427c58c43287831884410f1f9b46311061988421084238dd5cec3088c431863eee0a52884511a0310843f56eb188654f63b17ea210c4de4305c8c42108475860210844d8b2d18c4518738c6c30b944211468ccfe6bb4e2108c30e73d987a710c43defdc))
    (.node (8386949, 2, [2, 2, 2096737])
    (packedLucasIndex 19 8139611 0xcc422aa7cc2c62108a52fda72946318842507a5fca61e88425677c388421631c108423dc5510842108e347697108422fb5f1ece211041dd61c3445f18c451ba54a1e2b288870d613f946218c7b0cce528c631092b0d61ea063b108620e0a2109fc9cc5b18c42288e2108630d73f9aa61f8c4410a73c5ca310c64c6778)
    (packedLucasIndex 19 8386979 0x3d884266e74108427f23b15723188821525b388421146194354177a310c646ace528c624195bafd751886b0cc421088325ebb3946220df2ed03169ca31084249321c1462108a714c5b188620cfb9987771884430e55e7063108826f302d88421db3b15562108461867cdfc631084231dbdd96621147bdcb62d8622110459f2d4)))
    (.node (9152527, 3, [2, 3, 1525421])
    (.node (8914799, 11, [2, 4457399])
    (packedLucasIndex 20 8652601 0x598c621084751b8cb94a2208619862b18c62120a1d6b9b0ce63188820faf381262c946228cbab70410cc5716c63188a20eb72d8be2a8c42118e5d766208850b4e83e884541c421084212069a5e651084f18c431a699e2c62108423a832bc763eaca221c32bcf019aca518c42125cfc626689ca22187ad7d971084195e931084256bd70dc4211063856d0)
    (packedLucasIndex 19 8914811 0x62d29463108490fc9c6544228692bfc412ae56b8a1b10841fd61c0dea210c43e07e210857188460cadaf88273e27b1084214bba8232210c42e0c42108423957b154e511161affff18c431871fa405f188622144233ffeb9663a8c6228c330c562108a35926710ca28577b0caa210c4385794))
    (.node (9448639, 3, [2, 3, 1574773])
    (packedLucasIndex 19 9152531 0x210845e082217c9f164431273bba367188830c2138063b108625eb3c0fc621084638690ddc6210da4992d3108abd7be52886714abe808220e71ce0fb1188656fed70f3231888316ca210c4dfeb83a9ce51884730a1d814421063e94c6210c42fb56728c63109264f2b37eca311062be33f16b6310c649ce98)
    (packedLucasIndex 19 9533879 0x731108441a7bda0c42117659ac4210842124a1efb7b4d4a219c72b7b0728c441071cf50d11d462208db87cd728c4412762d87a3188423b438ec2639ec42107f8e4033688625665c2884a0c6ff5fca31118798f673884510650c0b2710ce8a7f85993e21ac9faec42108f735442108461a29ff94621084239df9ecc5910841e7b58)))

private def lx8436n324 : LucasPrimeIndex := .node (7685467, 2, [2, 3, 71, 18041]) lx8436n162 lx8599n161

private def lx8761n161 : LucasPrimeIndex :=
  .node (11012401, 17, [2, 2, 2, 2, 3, 3, 5, 5, 7, 19, 23])
    (.node (10392521, 3, [2, 2, 2, 5, 259813])
    (.node (10094713, 7, [2, 2, 2, 3, 420613])
    (packedLucasIndex 20 9784759 0x738867773f04f4a2108a30c65d99263d86622085718c6221c319d6029e5621947835ce219cdb15442189bdf6c6210839c66e9bac4338b19ef03118c441b336e1462189131ec63108a21435ab9ae31084528e91ae07539c421084248de19862b28c421207a55ff80c46218c5318842234e5108627423f38c4221890d7aed59c6318842128a4f6e74)
    (packedLucasIndex 19 10140583 0xb2318c4230899a603d108ab8dee4c86619888536c42108451ae54a2c4218833b460728844106e1c7442108a345d6518845107f1acc4138b7fbd06310c41aee5826462188f9d6c421084211c61d87a188c4429f51e0b2d108451aa1580c4229c4112d671084230c51fe7e318842108424943dae2e210843fd67c))
    (.node (10744277, 2, [2, 2, 277, 9697])
    (packedLucasIndex 19 10392553 0x62108871df3c188435fa3f58c4331ae510841f6b342cc421071cfc16318c6211ca1a5f731f2e310ca3b94421071d9ec621084233c5dade8599462108c198b04b8622194619b56718842407e28eef70c4a2110449c2145946222dd88e0631084528fddbbe2210c4b2644213b12f87e7188822679eb87e2107a5e4ffc)
    (packedLucasIndex 19 10777433 0x24c62110c184b5818c4318610fcd573884211863f862d28c631084251c3596a0b108620cf1ba0b511084228d1a84cf138c4411afcf88220cf30dac63108421084a28bf8fe03d108330e063188423155aedc75294a21184b39c433ab7681261eb442289740dc42110abacb67108a4fcee20885dafca21095bccc6210c41ef6b8)))
    (.node (11757223, 3, [2, 3, 3, 641, 1019])
    (.node (11356531, 7, [2, 3, 5, 378551])
    (packedLucasIndex 20 11032039 0xcc42108a34da10374a218831947e8c86e711043d8842110618cb1817c631884210927570f110862588223eadf288420ea9c9866198c4228851fd306acc422867de409f18c42108e2f931df9c421084212061d862b394a3189032661c0f46218c5fbe7631086217efbc0c63188a31dc3fe88420ea14d87e21088317efbf862d594a2109030e2dff866189c631884248ea68fe94)
    (packedLucasIndex 19 11411363 0x55b9c42208f8b70b36884410690ddc5f154421084718f64c9c43386919513d2886215eb00c56528c63109266ca5b6884237c38a8c43107bcc4cb90dc422085afcf83188630c03a98c622091b2cc421106394abb0dae211c78cda83a8c4318f819884226dab394a3108490ddd4c7c9718c62108482bff6b9261f884411290ccc33108a6953b8))
    (.node (12209423, 5, [2, 227, 26893])
    (packedLucasIndex 19 11767529 0xe210833eeb018884220c3aeffe31084458f6310861d7b700c5ab18c6210922ab0b91884211964f8662108830c39b98791188630c795b86fb38c4418f9ebd0a211c3817c421883ca4262095f8c5c991644310b7ced06210c3810843197e2108630d639d94631106ebd2619dc4211064c5ff714ba210c46e4678)
    (packedLucasIndex 19 12252197 0x6210c48d72820885894fe9e946220c3f10442c4af858c62114a6e14a518842386e3d862d594631890b26ebf38c6220d18e7ca2106228473c28c4318f97ad0e211c3717ea510c4195793108420e393c084218c385884311f631886216f337ec3d1088215da31884210849296b3ffce21084211c65c4278)))

private def lx8923n161 : LucasPrimeIndex :=
  .node (14536393, 5, [2, 2, 2, 3, 13, 46591])
    (.node (13498057, 7, [2, 2, 2, 3, 3, 3, 11, 13, 19, 23])
    (.node (13123081, 21, [2, 2, 2, 3, 3, 3, 5, 29, 419])
    (packedLucasIndex 20 12697777 0x75d88450e0621087b188422066fbce6510841e73941044c28c6220c9f294430c436b7b67f87a211042b8c421084628e9d860e2108830d0a310dadfeb651086218b6188c441ba10a12e71084518761b9c6221434e7b818b4e318c42109450e33a99c4210f64b87e21084238c3de4eeb18844307d19fd6210c65a5eb8)
    (packedLucasIndex 19 13123111 0x210842118619729838842108c37529b28c622305b2cc9710882753fc0d62210831be099108620c2d0b87a7108451876718c44296f4f86621143cafb821084228d051086225bf5d882218c4219896fea8310861e066d59ca311cc28d762c9ca211441b8842108a31c31d98c42112dfdec330c4a518c42124e7cea14))
    (.node (14040809, 3, [2, 2, 2, 1755101])
    (packedLucasIndex 19 13520779 0x5918863240a318c6230cd71543d588820e337b88251771ce1e21988618af34c14426ac90b8843107bee6c9f17c6220d79a6dab394a3108490cc5be6f89a884313bb6e062210c41d473317ce7188a63fc9f588651e75780c6310846393819546218c77688456d6f7288466dbb728c4359317fdd6310c469d310)
    (packedLucasIndex 19 14040811 0x14a3188a30e2b0a066210845193619862d2946238d64b9ce3108c51e3f4e144230b8188c42114e498622108f7a4c311884438754acc55c946220c9394b01e884310bd7bf0d5188630dbfeb882d17d3d588650de17e34421106c0cc3139463189024e7370c22510c590dc9cf884275e1b0f44211064ae27310445ee3f0)))
    (.node (15655637, 2, [2, 2, 479, 8171])
    (.node (15142051, 2, [2, 3, 3, 5, 5, 7, 11, 19, 23])
    (packedLucasIndex 20 14549527 0x631884211cacbfe018b56518c62406e9dd7eb108e59944211069df28310861e0821e8c3159ca5188424b454defe2108631c25ddae62114dd9720728c4470bb6bf07088c42114a29575716c6211046b94421084238c52b5b018884220c59e4d58d884216a5018c43293e2d88451ef5bb87bf28c4410655f4c421089fee66208629efb10)
    (packedLucasIndex 19 15176387 0x596944438b829e462108460fc37cc362d9ca221cbec4c6310845387b7cf09910862260e51088226d9118c44186388edb31084229554bcc621085ed7602094548c781e8c4311ca2106c39a263108452bf938062210c4bb5a8d9884224fb1d9442108a344c7cb88425db7b38c621084728e7dd4ca310c489ca10))
    (.node (16166141, 2, [2, 2, 5, 808307])
    (packedLucasIndex 19 15655643 0x5f59c622a83c176e2108830dca210c418cb973884220c76b5b8a99c432b119108620dc9f108441b7bcf94a21084238c531c22d10c4df4702f4c42112819884236c5910842118629c3bf0dd631084239c76dfb01f944311a18a12e21085cfc76b10844197e210863343173746211044bea330f4a2187e7d6a38)
    (packedLucasIndex 19 16166147 0x252a210662b76b46ace518c42109429073296ce211c7b5744218839966051886f241a31084210842507a1ed6bb18c4330f1097d3d0fc4368794d6c589944220cf1d530718844106dadf0e2114b32e4e71084238c33ac361ecc4228a75e603eb88431079af604110c371884431c53d884220c3cdd6620887a863619862b2944212065b6fdc)))

private def lx8761n323 : LucasPrimeIndex := .node (12697753, 7, [2, 2, 2, 3, 317, 1669]) lx8761n161 lx8923n161

private def lx8436n648 : LucasPrimeIndex := .node (9781201, 42, [2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 19]) lx8436n324 lx8761n323

private def lx7787n1297 : LucasPrimeIndex := .node (6249059, 2, [2, 79, 39551]) lx7787n648 lx8436n648

private def lx9085n162 : LucasPrimeIndex :=
  .node (19399379, 2, [2, 53, 197, 929])
    (.node (17760641, 3, [2, 2, 2, 2, 2, 2, 2, 5, 27751])
    (.node (17179319, 11, [2, 13, 313, 2111])
    (packedLucasIndex 20 16731959 0x3fc6311041c35672946310921d06b6efda210c430cc3159ca311de1ade5416c621104180c4210ef7f86f528c4410b7af4c3f108621eabbf884211b38a40336aca318c4838a81dec62108ad38fa710882166b1b8c62108a5166b2e146311046ed36ae9442108c33771c1043d0d2f9d92e210c4b10446ee3e498c4328ef39cd6210c45962dc)
    (packedLucasIndex 19 17179361 0x3f38c6229475aee071886238825792e5188833e65c0fc62108421214bac70210841f463717c551884211ca7108425d6970c5a7294621092b24f19e066d59ca21090634055188442926187c4228658e4dd51084418ef79f16b39c4230856b4f82daca21084240c7db6a66a884245c6210c56b62e310843bdf3f0cee310c49dd6b4))
    (.node (18591071, 13, [2, 5, 79, 101, 233])
    (packedLucasIndex 20 17895139 0x17c4229283a9ce518842406c298b22c8c4410b75dcc9f1884428bf7ad0621084232c56ed682f8b22108a359c423bc6211456eeaeba8c622087d97e8528c4418a14d604110c3359ca318c424a910cccd118862a8f7edf03159ca318842129a4e6e5b1043327377c2362d8c44106e19b4e528c62430bd9dc38e86621889cddf618ace528c42124592f278f9a21988421186af72bc)
    (packedLucasIndex 19 18673177 0x12e73884211c61a0e7718c4418e3a86d3d1086218c4218e3a9e031594a318c4212835240552884410aeb394a318c4210961d079fe7c3d108441b6f6987e21085cd620518c6228953e67819b56528c4240833a566b99a2219562ccc4218833a628510847a0c42110a499442106f5ced63108452b3b19aa61e8c4412ef1d7c6310c4ddd354)))
    (.node (20860643, 2, [2, 11, 11, 86201])
    (.node (20322199, 3, [2, 3, 3, 3, 13, 28949])
    (packedLucasIndex 20 19399411 0x7388671f09f108311fca3188831739b992621084519357ac04138a55ed16510d639c69f2e442287619862528c631092214abdb862d5946310849396b7bf03710844a26e310c6199ce21084212064dff3f35c62108462937fde05b38867186618aca31084249c3584201ddca3188a22ce32f8b2318c450d16310842294789d2e9e944220913adb66fec6218830f67f0)
    (packedLucasIndex 19 20322227 0xd12646220c3cffe019f46210842394fe86ca310c66b865559c4411fd8a08220d3f7c144211064b9ae19884412af198c63110a1a7f130e2a2108832f75b837e310cc1cee3c0cda528c621084a1cc5bb6b61b884188a61a6c4211062ddbd016ce3188a24504112ce21088317fdbf8c42110ef9f7e3e9c42114c4acadf16ce21084212068a563c))
    (.node (21729889, 7, [2, 2, 2, 2, 2, 3, 3, 197, 383])
    (packedLucasIndex 19 20996959 0x61d3944228839e5706a8c62108cb34e149882226c3159ca3188421289734e32a0c42188728f70318c63108e21c750faea3108820dc3169ca518842486c3ed39b0cc4229bdefe0a31888e163fce07e212db9bfc4158f6b388441373d807a310c440ce6310c629866d59c62108495221bf9ba21084518f76b5c3398c4221876cef6710847d4618)
    (packedLucasIndex 19 21853999 0x310861e14425a762f5c42189f5adc308884211463bc75825ce7110a98f307108621a6a1f8c6228c77645a218931f4c3159ca518c4249854b7703a9463188c30c0330c56518c62408f7dcee4a7c6218ce887c4211efbac03710844b4f786546311068dde631084439b6d188632f7bbb861710847beedb18842114adf5614)))

private def lx9248n161 : LucasPrimeIndex :=
  .node (26246173, 2, [2, 2, 3, 37, 59113])
    (.node (24154409, 3, [2, 2, 2, 79, 38219])
    (.node (23279261, 2, [2, 2, 5, 269, 4327])
    (packedLucasIndex 20 22604419 0xd36d28883a8754c40e211c618aca518c621094e58f9718863160330c5a5188421243620aa1e944430aed59ca518c62498d4aebe209c36f5ee1f884255ff6a13ff2886d41f3f108311b567294621084a1543ccc667188622ca3ec1ca218832e46eb8d4422865c9f06310c6cb7a67f87e3108a20d7b5baae21084230c32ec36ef8be3110c594b532944211468bcfdc)
    (packedLucasIndex 19 23401349 0x188451e2d0c0bb7188442ac3cc866311047388450e06310c63bf6d86543710ca1a72ff14a6310cc71de6510c43bf6df25ca21a89cd6602f9ca3114e5adbf028c62114429866d59c631890b387a18886224ef0a08221504210861986272946312062c46b32884211465f8b271084211c6bbfbb328c6318c631246e8431c))
    (.node (25160857, 5, [2, 2, 2, 3, 7, 149767])
    (packedLucasIndex 19 24154441 0x67910845853100c5ab28c6310921b0758b4c4128ae4b8c622083ac6f8d59ca318c42128521505f28c441a264c9c62108c556af3d9fe4c8c6229c55dcf67188442bff7dd0ff10962bef740cfa71084230c5b87665ac44210e631086216e3180c4210842120aadd3051884228a629e61b17c3110da1dae631088256ebf14f63108822cb9ddb5a5110488c6d4)
    (packedLucasIndex 19 25351463 0x2944211465808223dc37108a3ce67328c42108c189ad7ff0ff1ec4220982a9c4220870c5ae31884229592fec7d28861b86e1f88421f378a0a73108a3c08421084238c6d59ca518c6248850947eba8c6220c7c8f38198c422087bc7e0cf6c42292dbdfc412ac3d9884310f799fce210c43e4a1718842115abf5e34)))
    (.node (28632223, 3, [2, 3, 3, 29, 54851])
    (.node (27096301, 6, [2, 2, 3, 3, 5, 5, 7, 11, 17, 23])
    (packedLucasIndex 20 26246237 0x4c9c432875bbf0336ac6318842129e1b4bfb164a5188a314c6210842307e1b4e546cce7188a24c03d39ca229d175fc7b1888346f970d36528c4511252a5ca211cfaf5f83afca311045d6b7c104439cf9f0c4e318c4660a619e463108a21ce95e1fe1f9c44122fb9a6a19884411611f70751086224b3b10445b92e310ca68c73f1d2e518883477f598661894a318842129af9cfd8)
    (packedLucasIndex 19 27448163 0xcc62108ab2d062108452931cd5ce7188452a2b08cc6211d9de7e0b38c42118a8c0c4211162f8c42108463867395c421083cf6261bd4a5110333df56c1b64c88441130208aa298842108a3167d1f86bd38842118648c3d41f623108450f514374e21893b0caa51084230c98d6ce718c63189051efbef8c6218d5dac2e31084eef290))
    (.node (29845169, 3, [2, 2, 2, 2, 23, 81101])
    (packedLucasIndex 19 28632257 0x2b111096680655264435966b2884228cbaed761b86e5110e9fe6bc6546218c3fbee02f8aa51084238c64c87a311047104a1fe2130cc31594631084935454dee0188842c97178e0421087f2946211441f7e1b17c6311165e5e740c6a4f8844123b7bd057b8842108471871f97c311084418a64987e511048edf7b24ae2108835d3d6f88421084238c35dd710)
    (packedLucasIndex 19 29845213 0x7db0cc6220c5f8d381f94421084718bdd9dca3108818a6e1f86e2108a32f6d5e071d1884211946beb987c43718c45506dd9ec5e9884220d570c5a211046bee3b0caa3188833fb32c1c4228682a946222851c4fe728c6228851d7b6498c42114a49cedc0fae310c6c164621104acf637374a52884238c570c5ab28c6310926172f8d8a3d6886256670b86d7154430dc37fdfb4)))

private def lx9085n324 : LucasPrimeIndex := .node (22604399, 11, [2, 29, 29, 89, 151]) lx9085n162 lx9248n161

private def lx9410n161 : LucasPrimeIndex :=
  .node (37442159, 29, [2, 13, 131, 10993])
    (.node (34234177, 5, [2, 2, 2, 2, 2, 2, 3, 37, 61, 79])
    (.node (32594741, 2, [2, 2, 5, 61, 26717])
    (packedLucasIndex 20 31201787 0x1ba310885240621083f1ec7b1ec4410a10fcc5f2884411736ee0421093786f8728c62108e1d1356dfc4210c66d932510ce9bc7b35d46318842395d1cd389a94a2208341cf6210c47ce3d70dd6310842120a2f862d394631884250f47ce6540c5ab3944210923277d1b8b2b28c423089df4a078ad6711442fbf61f944430eb79cc34d8c42208b9f7e63a8b22195778cee208834b5f30)
    (packedLucasIndex 19 32687597 0x842108a340c42116619b56518c6212441def9f18c63108c637ad1e0c427375bc132510c42c7bfb0cc4211067d946219dbb97c6310c63edf1c24ca2108a33403310845f9a5f2886236bbddbe22f884228dbaf5383d8842108c30d0f58884310be9a9ca211443d6b5335c6218c370c3a310c419e734d87e1e884228c37a5278))
    (.node (35521193, 3, [2, 2, 2, 7, 634307])
    (packedLucasIndex 19 34234229 0x33c8c42108cd232e52884230c7f35c62108a51d670daab7108a4a56fc1643310c41b6a542cda3108a21f250d8b6510c44d8c62108a70db56f862d394a310842507a5973b838c621144480c4231e64bb44211462ac7d71084237bdfa26a51884513739ce0e210c62d76f30ea6710ca698fa31084211cadcead31884254e769944218c3abef50)
    (packedLucasIndex 19 35521207 0x163188831475ea1c42122b7ecc9768c63108e50fc4210997c46829eda2195139d0e3108823eab3fac421891f74ce2110489d768d9c6220912ce3819ace518c6210941d0785188632cdd318c42288d7e476ef9c4312bdead03689ca22083f9d38689c6221513b4e631084229c370cda729463109222f7f4b9463108421084a0c5ffc7ae528c422883e87afc)))
    (.node (41441399, 17, [2, 181, 114479])
    (.node (39139129, 17, [2, 2, 2, 3, 3, 7, 79, 983])
    (packedLucasIndex 20 37442191 0x4c87a2108a361ce7108a21de1ed9ae2108df8ebe1efca21895697705c88454071d28c422a9318cd6518c6232c3738c431165095c410dd75a5a0208661d7a9c1de621084518fd6fcd750cce22089b0c56528c631084258743f5f1839ca2206a1b869b17c4311f16ff03d28c441873995c3f0cce2209137544218836f4a1f46ca211045cda33594622183e8c7b0)
    (packedLucasIndex 19 39369289 0x330c56718c42124a1e1662c8c4211942fb56728c6310842587a39dbb339c4310618ce38599c42208588da019ace528c421094189739f4c4110c330c5a728c4240642c473f18c4220911de3818b56518c4210941f8604b8662188b70fe6310c64a6f3324c7b0cc42118618e751c06eb28c4211ce9c7a07188422b51f28c42108cd47ad0fa322108834e6970c722d8844106b4f7a620b43ee7b9c))
    (.node (42902501, 2, [2, 2, 5, 5, 5, 5, 131, 131])
    (packedLucasIndex 19 41441401 0xd28862c9a93ce13569c4411a748cc332884418f65108469d3941884310e031086715621e88621862d59c631884911bb385c7cb8c42114e9c63983566710ca4a26e528c6211d43ac3170fc63188423955bcfbeb188421194e86b9c1f4e219d906ace528c6210942a869ebcc590f4a311442cfb770dc3310ca4cf677188437437198ea1e8c4228836cd6f8)
    (packedLucasIndex 19 42948349 0xba8c422095dd6b0d28842108e337a70f884218de19b56518c421094737a7ae0ff518c4478f8c85c421887f0cc31594631884913bf6c5cd527c62108cb263ba9863b28c44107f484f0518c4410bd6ed059294421186b27c4228c621084230bc1c0c42110a180b331884411fe2fb442209f9d42e2d44421084238cbca4ae1e8c62114a2f5eb3574e219c38a5a14)))

private def lx9572n161 : LucasPrimeIndex :=
  .node (56241943, 17, [2, 3, 229, 40933])
    (.node (50702921, 6, [2, 2, 2, 5, 67, 18919])
    (.node (47805613, 2, [2, 2, 3, 547, 7283])
    (packedLucasIndex 20 45426133 0x66d394a310842507e4e0be31888216ca51084210903763fd9866211836ffa501044584b38162e710ca1b88220ddd91d4a221cb09c2e3109acbdbb428841b8e99ae03d18c441bed886c975884429f6bf8f63188a37db1de2ea21084230cf7575a211043fdf9818c42208bf0f4a3108a1f1a9cf5cdd16c4211469c7e770cc621104196e53b862d59c631084251452c7b78)
    (packedLucasIndex 19 47805617 0x316aca518c42488300f4420fc7f29462219b5d5361ddc42188328c63828843187d0b406310c45c42170dfe5188836fbd6dbe2498844107d0c5dab394631884212c310d69fcc03d10841a146318842121a5b46f716c6211041b86618b4e318842486c5b4a5c28c42209300e6221084518d5338c4411bfad4d3739c62118ce9677b0e72310c418527cd884218c55b6270))
    (.node (53117347, 2, [2, 3, 59, 181, 829])
    (packedLucasIndex 19 50702923 0x2a944311286a866d188a246c4210c628fedf18842114acd67700e2a6e8861eaad6fd09f39442118679ce770cfab10882786618b4a318c4248956b7ee19b56728c42124310c73ae70e211cf80fc621104d98f6212c909feed1084efda9c0cc316ac62108492b06318c62308bb108431a3b794c5f294631184198aa5108820f25a9ed5d394622a855847b0)
    (packedLucasIndex 19 53117371 0x6231888215ad4e0b510fc42208db6aca5288c61bb23a8c4228836be6fc1084220d128e68b99c63108c6443b9d9ba718882392ed10ca8947bf46c631106184e10c062b394a31884250661e0c421866b5884228c75bca671084eb46f41f4420dc31c630518c63188e20c6b5fec631084550a619b4e528c63124618e31b0c56728c631084258b629f77c994621b076a6af0)))
    (.node (62990953, 15, [2, 2, 2, 3, 2624623])
    (.node (60386003, 2, [2, 30193001])
    (packedLucasIndex 20 56360257 0x5b38c4428a82a8c431ab59f5c550f4622385afe268c8c42209b5cdf86ee46211161e1463108a22fcd10fc62114c3f7fd3344420f4d9cfbe5108310da7fe50b93884228d3016c42593639ec6211047d7f570dd6b1084238c39afbfc156ed10ca4ff3534ddad10846193fd840621084211ca6b86550cc4220839de71758c4211544ff6730cc316ac63189020f67df4c5f18c422887bfd618)
    (packedLucasIndex 19 60386077 0x1a211431f72780dea3108850df55d9c4210be3e9443106fad61ab394a318c42508901084220cbd8e76b18c6228cbdd6b62c87e211045f52d36cc422863986f021084211863c0821b8ae318c4410bbb84d63108867e751a3aa718845122d6bc055c8c6211445c7bb31043d0ec36f8623108a645af0d8c621883ccc33f16da21885ac5b3c))
    (.node (67151687, 7, [2, 7, 41, 116989])
    (packedLucasIndex 19 63488879 0x6210cd058c42219d30e7231888b2c7b7f9e23188831765acc0d71884410752ad0931084228d731044bafa5f388420ea57b866d59ca5189060c7b5ef03f108335cbf5e2ce21104197a5199fe3d94441545314f621084230c32f4b5c1e3e21084518f86d86e21acb71f4e311067d7fdf25c421269eb7c3328c44507d1943618ace518c621084b1545f8c394)
    (packedLucasIndex 19 67151701 0x73946228975ffa0198627294631892b3e296fb2e21087f28c4359f14dd03f0fc6210842414dc388470dca510c499e73f7ec9f188825cbbcd884211062fe77e80e15388622d774c2ba310ca1d5a3df86110fc430f45f15aab10ca1d5a51e065528c4410ef7af03159ca518c621294aad39f1eb2b1088247c5f0f44220877bdae318c62108ea0ff7de7d13294a21084248c5dc6b38)))

private def lx9410n323 : LucasPrimeIndex := .node (45349201, 22, [2, 2, 2, 2, 3, 3, 3, 5, 5, 13, 17, 19]) lx9410n161 lx9572n161

private def lx9085n648 : LucasPrimeIndex := .node (31177577, 3, [2, 2, 2, 421, 9257]) lx9085n324 lx9410n323

private def lx9734n161 : LucasPrimeIndex :=
  .node (90852257, 3, [2, 2, 2, 2, 2, 11, 199, 1297])
    (.node (79361123, 2, [2, 61, 89, 7309])
    (.node (75482549, 2, [2, 2, 1733, 10889])
    (packedLucasIndex 20 71580617 0x2095f0efe8789722108461bbbc9ecb7b884189363d9c62114a19c655a07e310842108493905916462108ca0e3f08fcd527ca2108c35877116c43286e208838fc37039442108c6560d11884229c53374a3110688ca5339c42209119538ea8c422085094b61b8c631146284a981084318fd6bcc5298c622083ddd3b7154420c450953e51083d0e2d59dc588b4622087c84bb4)
    (packedLucasIndex 19 75482557 0x1262f88620cbfee70621084211c33743b298c63188a214c336ace518c42499d0ed6818b567294421258828842108421246db9c4218834e571f188432ac6310c4284b16a0c4219586b86221104ad8c6218974b5eed18c44186d78e685988456d271e0c4218831bcedb67b6310c42da261f884228db49d6ee98843106d78eae6b884220c7596338))
    (.node (84987769, 7, [2, 2, 2, 3, 73, 179, 271])
    (packedLucasIndex 19 79675969 0x2f94a5188c36ead3a32e6d9c44116dba4c42108df18c42208b6e52018b56528c6210941fab0208663d9c42188fdd43e4ffc6211042ad612f9c6318c63109221f37b84157294a2287428c679a1462198b096eecab222188618ace528c631094a2c271807f3188441078198c421084242cf70cf2318c4231831843d30f44238773a676195463108a215a36efc9739442288b2a73b8)
    (packedLucasIndex 19 85804919 0xf7c884220c70e670cb8c4221531dd2ed1884229497352e3108824c77fa35a71884632a09bace711449d8842108421084a197d7c5c53c862211041efbb7d8b73688621d6d5c40b95ac62118a5e76b8188425e310d9c621084669feb1084228d78c6e021084228c940d623e88671fc330c567294624185ce73e187c6311061fce9f987e31084568635b6661845a218873ae338)))
    (.node (104303159, 7, [2, 31, 521, 3229])
    (.node (97349569, 13, [2, 2, 2, 2, 2, 2, 3, 507029])
    (packedLucasIndex 20 90852313 0x31084429f07108441ba388fc621088d74f70b8c421883cacf182e437108825c0a21088337c621084528a559d2e7f8b63108a26fed2b92e51084519232b4783a88421146a8573c0fca310842121a19f6d1bb442188db16ca21985def6140c76b9886198f6198667108a20ce3f84095e8c42114accea1f3fc311084211c62baea3108820e71dadc5b594421084818efe9ce6738c6228cbe86b94)
    (packedLucasIndex 19 97349653 0x1d45f1084230c58e7b7c25c3718c4231510c7e63e9c43396e485ca311048867943c4b9588820ff33dc0dd188660de94bfc62134d73d2a510c42be655d8b6188c42108e51fbb7c703689ce2114419c2f6e37f31084197372dbe22f8c42118a3d8673188631661acc062109708538318844306bc9de66b932219c9b15aa3108825c21f9861f18c441927bfdee899462208d4c525c))
    (.node (111546443, 2, [2, 7, 7, 163, 6983])
    (packedLucasIndex 19 104303161 0x1f8c62108421254c17f22108830ecb918866156d8a5c621089a843542cc6311046a07db1d443106eca9443687df9fa6210844186d7c6be2108632e2398c1751ec621144cec270252a7188451127fb4cfdd8841f8f671086224fffc14a219c358cf7c0cc31694631884252c34e779b14e6310c64986ff10842108e30d633efd350cc42108c30c630afca21084230c7afcab0)
    (packedLucasIndex 19 112326479 0xe21087c4c2a210c43f862d59ca518849106b19ffe1efc42188749f2fc0d371108377da15a1261f9442118629d7bfface2108a325c92e884313ed0ccc9928c4458e5bf7a86d4ca3111a42884626c56c8c42108cd4ff39b86bb44c4220894d5e501562189c443b15d5ac44596678944211464e735f1084220cf755da211044a6af2f86618b56318c4249499bd35c)))

private def lx9896n161 : LucasPrimeIndex :=
  .node (168725657, 3, [2, 2, 2, 11, 1917337])
    (.node (140408087, 5, [2, 7, 13, 771473])
    (.node (128707421, 2, [2, 2, 5, 6435371])
    (packedLucasIndex 20 118982869 0x1f9c42208d01043d7979b188630cb3d8ec35d944220cd79c2140cc422af97fe03fe8c4312f75e5c3f1083115c591543d18c461af98bfca310c429ca3ca07dae88451e651d5031d9e2211041873b4d93e4f8862186618b4e518c42486c1873bbe379d1084418763108a2b5a97e06df1884410613aefe2f4c62110a70e6251084518e3896b620b499f7f330cc3159c63188425351bd6218)
    (packedLucasIndex 19 128707427 0x2362f944228930152221347f2946220c98ef2fb1cb218884412315bd386d8aa31084669bdeed03159ca518c6210961b869ad4b6185c63110a5fa6a51888337bf6f86e318c4518779d5601ac4422868518c622b0f71f4a3111858471999b63e8c42288da8ea7c0c728d8865142198f0751084197f36d884218c5f0c5ab394a21084a18a10ccb619862d29463189233df93b7c7db9c622195ae5a78))
    (.node (152108819, 2, [2, 76054409])
    (packedLucasIndex 19 140408101 0x33db1884428a5eb7a81e8c4220894a4277154330c4421186998aa2a8c4411294877071084228c71efff00c6ab1088214355adc53db442114c3f86618aca518c42128571c7d0cec92b8c6311465962d8c2c42188dc0da272884230de1cc462108460f47fb7a1b0ea5f108e4bcf73c1c6219c94feebc0cc31394a318c42509f0c6fe51086215c316ace518c4212833253fbe4c31d9443116f6863e6a86621895bb567c)
    (packedLucasIndex 19 152977967 0xd188422943fdde540c567294631884258f4787fd599462188d726567388a53c3fefe0330c5a728c4210941fb702f4c42108a32ddf118c42294b8b6a1f27d63108a2542d8d87a5188823d759cc04158abfeda820883c8eb576ccd710c311ece210c41e475ee0c42116820947f1884b173d3a4c38e9462108477121587f62a8c4319251c5aeddf4a21895fa73d8)))
    (.node (200783603, 2, [2, 19, 599, 8821])
    (.node (182530531, 7, [2, 3, 3, 3, 5, 7, 13, 17, 19, 23])
    (packedLucasIndex 20 168725707 0x294a3108c60e674a40a51088334b34dcd13109a1d8c42194d2cd3d418845260a2118570c5ab394a3189265f3febaea5188831efbabfca310c46d737c80be318c4230979dee0b288660de30ccc971884410be18b56728c63109420de31a503f0cc4329a62b646310846293b2ec308d8c431abb785ca21066cd88421263384f61f5ce3188a314b5cffc621097edd630)
    (packedLucasIndex 19 183783577 0x16210c47c4ab3a062d59ca51884250ea5bc3f8f9c6210846696619b56729463125e5bc61282c6311042c12993886234c5f0fc62114c1dfb7998b2212c78d5bd73fc7b28c451169997b8cb8b621104c2e462110e2d8b55288661d795b5c31108a5ede53807e5188421084970608d97231084628bed59ca518c621084c16490f6a1f6884220c7b0c3a18886554a39dec42109d385278))
    (.node (220641349, 6, [2, 2, 3, 18386779])
    (packedLucasIndex 19 201286781 0xff7c42188999c294164375ac4529b5dc6e66bac621084729262088daee6f8188430e0412a268d9c42108421256294a11d9ce518c46312b5cc3e3188635ee7cf7033108458e7b780842108a30c232acca51888347cddc9c62208308ce743884211463e1442188bf0cb791086217b1986c3aa884227e55c6c621088534771a7c6210842339bfb4298)
    (packedLucasIndex 19 223092827 0xa510c42e0aa31888217d533946228d14d4353188431375794a01e8c622085a95f5c0c5ab3946310842592e3f56339869b28c62288f31f4e211042d4afef884211b17ce785108623715ba8c430d433156ed108451867f9cb6d108a2bf33ba144211067a2c42127e185c55188821e675f5ce31888334715b6da210c48ed2f398821e865884e58)))

private def lx9734n323 : LucasPrimeIndex := .node (118982839, 3, [2, 3, 13, 1525421]) lx9734n161 lx9896n161

private def lx10058n161 : LucasPrimeIndex :=
  .node (386122301, 2, [2, 2, 5, 5, 3861223])
    (.node (301930169, 3, [2, 2, 2, 37741271])
    (.node (270415597, 5, [2, 2, 3, 11, 197, 10399])
    (packedLucasIndex 20 247118257 0x3108622e0dd0fc3d108a264c31caca311461dd6539884211068b763ca26a199442118c3a6e3bc06618b4a518c6212843a4259d9462189133546211043a6e5699a21f8c6311866c6ebde1462108423b89055c3310c44d86618b56518842128e4d761df8842108461be7fbc609b88421146b0fee710ce1be61ce06618ace318c421096a17b7284c59a946222c7b6ace528c631084260ac1be61cf862d594a318c4212c5a0d73fe53e1ecc4210846187509fed0)
    (packedLucasIndex 19 270415601 0xe9884211461a2ea211492dfe3b108421b7f31886f24b7fb5071987a5111a9806618b4e318c4210962a9234dcbe1e44421106b3884714611e6c971884429a54ec3829ec63108423a89c28c422091318c4329fdde56e2bdc3d10c418e2deac15738c44587d18df819862d394a21084a1867db5b3718843106e198627294631884258aa1f463f98c63110419e3798dc931f44328b349c77c))
    (.node (343219801, 13, [2, 2, 2, 3, 5, 5, 7, 11, 17, 19, 23])
    (packedLucasIndex 19 301930231 0x7f87ed388a55c219be03989c42108c32d7b194c36f8662188b72646218cb5ec71824d631084628651b6e380f46218d94f47ff1faa1e886198763108660ca36dd761b47621083eb53bde06d13884412382087e30cdab394631084258624dff5edace3110c1853b1c50b917c43123dda5302c44e5188a72579dbcc9328c42108e746cbd894436a3dda6769a944220c32dd272f867738844107fff579c)
    (packedLucasIndex 19 347677111 0x37e510c3a1e2d1940ddcb46221877ede9f1043f1fdb8a946220c77ee2d81884328f8ef932211043f86618b4e518c621296cf53f59aea3d9c6228c34a4e7db946218854a7b93e0c62199959663436c6311068fd69899ae51084231917188436a3f5adb8cb8b27188a35d16518c631890376c421085e9463725c62108af2f6faa6ca310cc1ad2feded3518844107d08ee1c)))
    (.node (521515793, 3, [2, 2, 2, 2, 7, 89, 113, 463])
    (.node (446185703, 5, [2, 19, 11741729])
    (packedLucasIndex 20 387987533 0xd62788844116819dc7b0cc422889b0c5ab394a318c4a0cd32b43df0df6210836c467880be210c48d6e3dc062d59ca318c4212c3d25290e6c3d0f46318c473066d99c4211468d6e5498b21f94443b3df9d381e94a2108c64c04158c330c5a72946210941b2fd7863e3de442108a30cf53cf78b98b221104f85353b8c42108462be14d72818884313261f946220d5e8fe3f15463110af85370b8a7b288621629fefa62ac43d2884519253b63b0)
    (packedLucasIndex 19 446185769 0xad918c62108e52706210cbf956db1884310718e635b10441f5fdeb4042108319c69aa06618b56528c6249830cd23af869b1d443586e5108c1bc61d97ca310c62bea9f8603cc884220c540ff3d10844d862d59ca51884212c332d2b086c5abcc420fc39dfbb880c42113f99ea8a99ce2108c30ceb7b6a6b10847d8aa310845593f99ef64f8b25188a3152f985be485c4228f9ccee9c))
    (.node (594914317, 2, [2, 2, 3, 3571, 13883])
    (packedLucasIndex 19 521515811 0xcdab394a318c4a0cc8688c4210842415fb2e431188830c2b2f77618884310a12f635857463108a60dbf4b5f8ff64e2194f785a7744da5188a33dc5aa946220c36fd2f59aa6718c4211d41f5a9e8e032e44a2189049b44329a6310842108ea16b1d9c363109a3bffb2ac13d1084419b369fe0510846c42b4f8662108db1ec42108421084a19b36a4f63188631dffd957618e59118845112b19f2b4)
    (packedLucasIndex 19 594914351 0x3884310f86b932711047b86e211436e563df8639d8841e8b9cb565017c3f10ceadea5ac0c6218c7ce67789884211065994a21895bd4e177549f0dc44292f89fbdc17a621084211c6197ff0cc04168761f8c4220832b66d6b9ef93884228c54a4ff88177310848de77cc14a2186c18c612fcc4210c61dba6310c68de79099c4211063bd2708fc330c5ab2946210941e1630e7e74)))

private def lx10220n161 : LucasPrimeIndex :=
  .node (1745944201, 23, [2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 13, 17, 19])
    (.node (1043031593, 3, [2, 2, 2, 73, 283, 6311])
    (.node (845404559, 29, [2, 263, 1607233])
    (packedLucasIndex 20 704503841 0x35d88451c2bad4f019862d59c631884a33ef995b6518c44513e4caca2219f7ccb98154a210846327868884310f6710841e7a38dfd750cc43107d0cd6d7267a310c64c7e5184094c9c4211462c62d7bd0e7388451073ccfb9b2884225c55bb5a221439e67f9c084218d64bb5a221c3428842108c60dffee47e18884211462b861739c6211841c77d29ec33108449561795c3f38c4419e72ed75c)
    (packedLucasIndex 19 845404561 0x330c567294631084b154900f7e1888620c6e3109638c73094c4210c64c6f9dcf1df28c44192019b56728c631084260a41ade95f5c7d1643f108a258ef10ebe218893c6b9df88222e3ff97f05108c6c0b2210b630cc316ace51884250f42b6bdec6c6210c79b4e50a1a25188820ca9c8d7018b56728c631084260b63a669bb4c7d10848b87715ac6228c32a723ad86351884429edd9d31318c431afbba4a3c))
    (.node (1274816449, 29, [2, 2, 2, 2, 2, 2, 3, 3, 3, 313, 2357])
    (packedLucasIndex 19 1043031641 0x4994622289aec3d0a146218c53dd63df9a27188862cc330c56728c631084263453dd657a066d59ca518c6212cc4776ab108822dc316ace528c621084c17850d57f59882225293deee2087a8a6a1dcc05ffd4423b03f28c6210842109673ccb1d9c4330f9ccee9b10842114698fa928e05898b65188a20ebbff630739442118c1d4bb387d350cca21084240c9b0fee198c622b43aeffd9daba5108824c7d494e62f8c431b2df8d25c)
    (packedLucasIndex 19 1338557183 0x6a9663108423951ae469ec1bb31d442208ffd5f3dd8fb117c6220853153651884511ffabea7c0cdab394a3188421305221c4229be1954e311063cf27297cf1108311f232d47ed108b374bf18cf03108621cf33eee858ec63110a38ef94e7c3ceba621acf7104438ef95f506318c423091865c3310ca9d86b128844122d5fe6172eae21084518bffee61f5c7631084569ab584fb37ce2d188830c77aedb18)))
    (.node (4227022799, 31, [2, 683, 3094453])
    (.node (2677114409, 3, [2, 2, 2, 409, 818189])
    (packedLucasIndex 20 1784742959 0x8fe4a219c5c65e631888514c336ace528c631084c15518c5ef5b8c4219830cd23b8f055188663e733b6781862e5188836fff4d5ae9ee44210f6ff64e2108a33e733b7f66e8c43286b9c6250a06618ace528c621084c0e882f94622095f154e71104694e52bdc3a9884d0c718fd3bc354a31106aaf330c7ca310c4aaf330ec0410f47f0fae9b946228c9daf7b0b87a210955e6639d867918c631084212941bffdcc5ae51086215e719de9c)
    (packedLucasIndex 19 2677114441 0x19862d59ca318c42598b41f4590fc42108e31fc330c5ab294631084261c36e6f5594c94c9ce311442de29cb7f051886a0cbdbec35c688450c6b8967b315ee1e8c42118a7b8a1ff8c62115c197b7d8ca651886615293ff27810842251f4b87e21b43b164621104edeb79aec36b74621883cafa52d60a2107ecd6a169d0330c5ab394631084b15436e6f5594c6210d53154e5108a266b50b6a61bec3718883172b38dab71884527f98e4b94))
    (.node (8031343319, 29, [2, 43, 2549, 36637])
    (packedLucasIndex 19 4227022819 0x51884413e071886247c33e946220c98c5ff6c4ca310886457d7ac79836ba710ca3a675e84b07864a2108a317737a6ad328c43112e2a8c4328e99d7a14986618ace528c63108426b4d29ca5ba507ac9c433a16310ca49884218c63108429ce5ee5f0210844187f4ceebb80b5118c445077ff66b2b8822a8c330c5ab394a31084b16c3fa677696c3c894622349b8de9dffd351ec3d1103f45abfce6b8)
    (packedLucasIndex 19 8031343373 0x28c4332602087a30cc316ace528c631084d17c32dce1ddf23b45fbd38c441871ef6f9fd7b85188621c7bdbe7f2e06618b56728c6310842693e1efb74ccbb33744210c330c5ab394a318c42606438f7b7cfed70cc316ace528c621084d24c9fe6393962019862d59ca518c42130552d09b88f61988822dd7338c4433a7fa5ed4f865b99ce311561c7bdbe7e547551b28c451a29fcd29ca06796884411b568c278d94621887b0cc316ace528c4210981ea29fcd2b7b86d1d9462114e2e7a1eeef970caa9b884211863df6d995618)))

private def lx10058n323 : LucasPrimeIndex := .node (704503781, 2, [2, 2, 5, 199, 177011]) lx10058n161 lx10220n161

private def lx9734n647 : LucasPrimeIndex := .node (247118243, 2, [2, 7, 17651303]) lx9734n323 lx10058n323

private def lx9085n1296 : LucasPrimeIndex := .node (71580599, 29, [2, 349, 102551]) lx9085n648 lx9734n647

private def lx7787n2594 : LucasPrimeIndex := .node (16707641, 3, [2, 2, 2, 5, 417691]) lx7787n1297 lx9085n1296

private def lx5191n5190 : LucasPrimeIndex := .node (2702681, 3, [2, 2, 2, 5, 67567]) lx5191n2595 lx7787n2594

private def lx0n10381 : LucasPrimeIndex := .node (248707, 2, [2, 3, 3, 41, 337]) lx0n5190 lx5191n5190

private def grimmLucasIndex : LucasPrimeIndex := lx0n10381

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx163n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx163n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1327, 3, [2, 3, 13, 17]) lx0n162 lx163n161
    (by decide) lx0n162Check lx163n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx325n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx325n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx487n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx487n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx325n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx325n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (3917, 2, [2, 2, 11, 89]) lx325n161 lx487n161
    (by decide) lx325n161Check lx487n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (2609, 3, [2, 2, 2, 2, 163]) lx0n324 lx325n323
    (by decide) lx0n324Check lx325n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx649n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx649n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx812n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx812n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx649n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx649n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (6793, 10, [2, 2, 2, 3, 283]) lx649n162 lx812n161
    (by decide) lx649n162Check lx812n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx974n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx974n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1136n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1136n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx974n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx974n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (10169, 3, [2, 2, 2, 31, 41]) lx974n161 lx1136n161
    (by decide) lx974n161Check lx1136n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx649n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx649n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (8387, 2, [2, 7, 599]) lx649n324 lx974n323
    (by decide) lx649n324Check lx974n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (5309, 2, [2, 2, 1327]) lx0n648 lx649n648
    (by decide) lx0n648Check lx649n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1298n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1298n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1461n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1461n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1298n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1298n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (14051, 2, [2, 5, 5, 281]) lx1298n162 lx1461n161
    (by decide) lx1298n162Check lx1461n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1623n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1623n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1785n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1785n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1623n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1623n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (18593, 3, [2, 2, 2, 2, 2, 7, 83]) lx1623n161 lx1785n161
    (by decide) lx1623n161Check lx1785n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1298n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1298n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (16231, 3, [2, 3, 5, 541]) lx1298n324 lx1623n323
    (by decide) lx1298n324Check lx1623n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1947n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1947n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2110n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2110n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1947n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1947n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (24551, 7, [2, 5, 5, 491]) lx1947n162 lx2110n161
    (by decide) lx1947n162Check lx2110n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2272n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2272n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2434n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2434n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2272n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2272n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (31769, 6, [2, 2, 2, 11, 19, 19]) lx2272n161 lx2434n161
    (by decide) lx2272n161Check lx2434n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1947n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1947n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (27791, 7, [2, 5, 7, 397]) lx1947n324 lx2272n323
    (by decide) lx1947n324Check lx2272n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx1298n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx1298n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (21517, 5, [2, 2, 3, 11, 163]) lx1298n648 lx1947n648
    (by decide) lx1298n648Check lx1947n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n2595Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n2595 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (12043, 2, [2, 3, 3, 3, 223]) lx0n1297 lx1298n1297
    (by decide) lx0n1297Check lx1298n1297Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2596n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2596n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2759n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2759n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2596n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2596n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (40829, 2, [2, 2, 59, 173]) lx2596n162 lx2759n161
    (by decide) lx2596n162Check lx2759n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2921n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2921n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3083n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3083n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2921n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2921n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (51973, 2, [2, 2, 3, 61, 71]) lx2921n161 lx3083n161
    (by decide) lx2921n161Check lx3083n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2596n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2596n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (46049, 3, [2, 2, 2, 2, 2, 1439]) lx2596n324 lx2921n323
    (by decide) lx2596n324Check lx2921n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3245n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3245n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3408n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3408n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3245n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3245n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (65633, 3, [2, 2, 2, 2, 2, 7, 293]) lx3245n162 lx3408n161
    (by decide) lx3245n162Check lx3408n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3570n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3570n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3732n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3732n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3570n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3570n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (83873, 3, [2, 2, 2, 2, 2, 2621]) lx3570n161 lx3732n161
    (by decide) lx3570n161Check lx3732n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3245n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3245n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (74551, 11, [2, 3, 5, 5, 7, 71]) lx3245n324 lx3570n323
    (by decide) lx3245n324Check lx3570n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2596n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2596n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (58631, 19, [2, 5, 11, 13, 41]) lx2596n648 lx3245n648
    (by decide) lx2596n648Check lx3245n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3894n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3894n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4057n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4057n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3894n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3894n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (107101, 6, [2, 2, 3, 3, 5, 5, 7, 17]) lx3894n162 lx4057n161
    (by decide) lx3894n162Check lx4057n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4219n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4219n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4381n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4381n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4219n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4219n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (137251, 3, [2, 3, 3, 5, 5, 5, 61]) lx4219n161 lx4381n161
    (by decide) lx4219n161Check lx4381n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3894n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3894n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (119813, 2, [2, 2, 7, 11, 389]) lx3894n324 lx4219n323
    (by decide) lx3894n324Check lx4219n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4543n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4543n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4705n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4705n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4543n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4543n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (174799, 6, [2, 3, 3, 3, 3, 13, 83]) lx4543n161 lx4705n161
    (by decide) lx4543n161Check lx4705n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4867n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4867n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5029n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5029n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4867n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4867n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (222011, 2, [2, 5, 149, 149]) lx4867n161 lx5029n161
    (by decide) lx4867n161Check lx5029n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx4543n647Check : checkLucasPrimeIndexBlock grimmLucasIndex lx4543n647 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (197479, 3, [2, 3, 3, 3, 3, 23, 53]) lx4543n323 lx4867n323
    (by decide) lx4543n323Check lx4867n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx3894n1296Check : checkLucasPrimeIndexBlock grimmLucasIndex lx3894n1296 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (154523, 2, [2, 77261]) lx3894n648 lx4543n647
    (by decide) lx3894n648Check lx4543n647Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx2596n2594Check : checkLucasPrimeIndexBlock grimmLucasIndex lx2596n2594 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (94477, 2, [2, 2, 3, 7873]) lx2596n1297 lx3894n1296
    (by decide) lx2596n1297Check lx3894n1296Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n5190Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n5190 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (35911, 12, [2, 3, 3, 3, 5, 7, 19]) lx0n2595 lx2596n2594
    (by decide) lx0n2595Check lx2596n2594Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5354n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5354n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (284243, 2, [2, 7, 79, 257]) lx5191n162 lx5354n161
    (by decide) lx5191n162Check lx5354n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5516n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5516n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5678n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5678n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5516n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5516n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (373453, 2, [2, 2, 3, 31121]) lx5516n161 lx5678n161
    (by decide) lx5516n161Check lx5678n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (325571, 2, [2, 5, 7, 4651]) lx5191n324 lx5516n323
    (by decide) lx5191n324Check lx5516n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5840n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5840n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6003n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6003n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5840n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5840n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (489053, 2, [2, 2, 122263]) lx5840n162 lx6003n161
    (by decide) lx5840n162Check lx6003n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6165n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6165n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6327n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6327n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6165n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6165n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (653749, 2, [2, 2, 3, 157, 347]) lx6165n161 lx6327n161
    (by decide) lx6165n161Check lx6327n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5840n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5840n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (566879, 11, [2, 13, 21803]) lx5840n324 lx6165n323
    (by decide) lx5840n324Check lx6165n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (427381, 10, [2, 2, 3, 5, 17, 419]) lx5191n648 lx5840n648
    (by decide) lx5191n648Check lx5840n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6489n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6489n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6652n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6652n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6489n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6489n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (888011, 2, [2, 5, 88801]) lx6489n162 lx6652n161
    (by decide) lx6489n162Check lx6652n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6814n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6814n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6976n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6976n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6814n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6814n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1178087, 11, [2, 7, 13, 6473]) lx6814n161 lx6976n161
    (by decide) lx6814n161Check lx6976n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6489n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6489n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1017473, 3, [2, 2, 2, 2, 2, 2, 2, 7949]) lx6489n324 lx6814n323
    (by decide) lx6489n324Check lx6814n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7138n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7138n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7301n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7301n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7138n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7138n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1607233, 5, [2, 2, 2, 2, 2, 2, 3, 11, 761]) lx7138n162 lx7301n161
    (by decide) lx7138n162Check lx7301n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7463n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7463n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7625n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7625n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7463n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7463n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (2271307, 3, [2, 3, 378551]) lx7463n161 lx7625n161
    (by decide) lx7463n161Check lx7625n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7138n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7138n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1917017, 3, [2, 2, 2, 29, 8263]) lx7138n324 lx7463n323
    (by decide) lx7138n324Check lx7463n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx6489n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx6489n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (1372391, 11, [2, 5, 137239]) lx6489n648 lx7138n648
    (by decide) lx6489n648Check lx7138n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n2595Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n2595 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (760769, 3, [2, 2, 2, 2, 2, 2, 11887]) lx5191n1297 lx6489n1297
    (by decide) lx5191n1297Check lx6489n1297Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7787n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7787n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7950n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7950n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7787n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7787n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (3306707, 2, [2, 13, 89, 1429]) lx7787n162 lx7950n161
    (by decide) lx7787n162Check lx7950n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8112n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8112n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8274n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8274n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8112n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8112n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (5014579, 2, [2, 3, 173, 4831]) lx8112n161 lx8274n161
    (by decide) lx8112n161Check lx8274n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7787n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7787n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (4037863, 5, [2, 3, 672977]) lx7787n324 lx8112n323
    (by decide) lx7787n324Check lx8112n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8436n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8436n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8599n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8599n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8436n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8436n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (7685467, 2, [2, 3, 71, 18041]) lx8436n162 lx8599n161
    (by decide) lx8436n162Check lx8599n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8761n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8761n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8923n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8923n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8761n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8761n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (12697753, 7, [2, 2, 2, 3, 317, 1669]) lx8761n161 lx8923n161
    (by decide) lx8761n161Check lx8923n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx8436n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx8436n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (9781201, 42, [2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 19]) lx8436n324 lx8761n323
    (by decide) lx8436n324Check lx8761n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7787n1297Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7787n1297 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (6249059, 2, [2, 79, 39551]) lx7787n648 lx8436n648
    (by decide) lx7787n648Check lx8436n648Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9085n162Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9085n162 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9248n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9248n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9085n324Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9085n324 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (22604399, 11, [2, 29, 29, 89, 151]) lx9085n162 lx9248n161
    (by decide) lx9085n162Check lx9248n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9410n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9410n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9572n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9572n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9410n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9410n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (45349201, 22, [2, 2, 2, 2, 3, 3, 3, 5, 5, 13, 17, 19]) lx9410n161 lx9572n161
    (by decide) lx9410n161Check lx9572n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9085n648Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9085n648 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (31177577, 3, [2, 2, 2, 421, 9257]) lx9085n324 lx9410n323
    (by decide) lx9085n324Check lx9410n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9734n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9734n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9896n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9896n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9734n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9734n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (118982839, 3, [2, 3, 13, 1525421]) lx9734n161 lx9896n161
    (by decide) lx9734n161Check lx9896n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx10058n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx10058n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx10220n161Check : checkLucasPrimeIndexBlock grimmLucasIndex lx10220n161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx10058n323Check : checkLucasPrimeIndexBlock grimmLucasIndex lx10058n323 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (704503781, 2, [2, 2, 5, 199, 177011]) lx10058n161 lx10220n161
    (by decide) lx10058n161Check lx10220n161Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9734n647Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9734n647 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (247118243, 2, [2, 7, 17651303]) lx9734n323 lx10058n323
    (by decide) lx9734n323Check lx10058n323Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx9085n1296Check : checkLucasPrimeIndexBlock grimmLucasIndex lx9085n1296 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (71580599, 29, [2, 349, 102551]) lx9085n648 lx9734n647
    (by decide) lx9085n648Check lx9734n647Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx7787n2594Check : checkLucasPrimeIndexBlock grimmLucasIndex lx7787n2594 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (16707641, 3, [2, 2, 2, 5, 417691]) lx7787n1297 lx9085n1296
    (by decide) lx7787n1297Check lx9085n1296Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx5191n5190Check : checkLucasPrimeIndexBlock grimmLucasIndex lx5191n5190 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (2702681, 3, [2, 2, 2, 5, 67567]) lx5191n2595 lx7787n2594
    (by decide) lx5191n2595Check lx7787n2594Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lx0n10381Check : checkLucasPrimeIndexBlock grimmLucasIndex lx0n10381 = true := 
  checkLucasPrimeIndexBlock_join grimmLucasIndex (248707, 2, [2, 3, 3, 41, 337]) lx0n5190 lx5191n5190
    (by decide) lx0n5190Check lx5191n5190Check

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem grimmLucasIndexCheck : checkLucasPrimeIndex grimmLucasIndex = true :=
  lx0n10381Check

-- Input bytes run from the least to the most significant end of the word.
private def packedRowNat : ℕ → ℕ → ℕ × ℕ
  | 0, word => (0, word)
  | fuel + 1, word =>
    let b := word % 256
    let rest := word / 256
    if b < 128 then (b, rest)
    else
      let (n, tail) := packedRowNat fuel rest
      (b - 128 + 128 * n, tail)

private def packedRowFactors : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, n, word =>
    let (tag, rest) := packedRowNat 6 word
    let small := tag / 2
    let p := if tag % 2 = 0 then small else n / small
    p :: packedRowFactors count (n + 1) rest

private def decodeRows : ℕ → ℕ → List Entry
  | 0, _ => []
  | count + 1, word =>
    let (d, header) := packedRowNat 6 word
    let pL := d - header % 256
    let pR := d + (header / 256) % 256
    let factorBytes := (header / 65536) % 256
    let payload := header / 16777216
    let base := 256 ^ factorBytes
    let lo := max (pL + 1) (d - 28)
    let hi := min (pR - 1) (d + 28)
    let certs := if factorBytes = 0 then []
      else packedRowFactors (hi + 1 - lo) lo (payload % base)
    (d, pL, pR, certs) :: decodeRows count (payload / base)

private def rows0 : List Entry := decodeRows 32 0x1606113e04222913054a5e0a0e07090f060a11d504164a0e060a05070909040615b1040a09070516060e0513090b0d0d08067704261607211a06560e370a0b020a17f31106050e040504020185040e0a060505020401a1041605064a05020440ebcb053a090a0d0e2101b20416060c0a0202e8ed04038e0192260e6a06163a070a02c6494a051f4114080a03b4e9040a05072616060e09070533310d060812ff040a054a2216060e01926a02ba0b520f060803e89b04160e062e050204159d220e410b6d4a0907041a31263e0a09630d235207163a06330507111b0a1219d9090e050a0616050704090604018f040a09073a018e06221a073e760d52210e1501ca1615080c04feb7040a0516066a650e090904061be104332e43053a0a0f45071a0b06261613153e1976050e211b252256071d1d1a0421cd040e0916060a11071a09040601bb0622042b11166d0a09070e0b060625c704161a13050b060e05070a0b020a01d1040605160e05040201fd160e562203813301da0739049a041711076a3e1a7a05130a03be061b041405f2c1041a0507090b250f41161576196a0e3e115e224a0a060517021620e705063e1a0405040227db041a0a07050e060b0507090b020a01dd0d1a0a13220e0433053e116a060d020c2cb10a07111a040e09061609040601f7040a2107050f061a0516110b0e0d080602ab11070a22190e5e063a1a0d520407050f040c3a85040f1107051a06220e070a160d0d080602c3060a05070e22040706020387042609060e05020403b5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows0_checked : rows0.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows0_ready : ∀ entry ∈ rows0, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows0_checked

private def rows1 : List Entry := decodeRows 32 0x40192390a1a6a0601c2650e4a165222111301c51b79160e0602a2990506210a040504020ccf04370a17520f0506091a254a0e0716261922053e411512040fa31106050a04050402550d3e0a071d1a490b0522210f0416090605260e4a0507291712061189060a0507090e040702065f040a09070516060e0513090b0d0d0c0273220a090f1a3a161306b20192063e5e0fea21038e040e019e07119e33311d120603c5f18d09070404f206ca05de5207be090e0d3a76070556060b02965e02ce2e1a0f028613220b26049e01c5166a3e6d02d3410a300a3213ddfb040e0a060905020417f1df043e01860e060a5e6a090a04060184f90e02aa01eb6a2304171d0704e10b6d09d2094a0a04ca0602ae055b2201860d3e05815605163a01b2050296117a03a55209079776331a019e05072906ca2601da019203e22e451e181ad9bd040701866a06333a22052e0a0e4a13110b0d120c060194cb040a210e0605040201b3ef0426051f0922060e0a37050b080407e9041a055e01a60b0d0e52130a56060e080622f5814901fb0507110e041a0901a3050b062e3e070a13060c01c2a7040e05066a05020401eb9b0507040b061a41260a0e190b0a020a9d22090a01e202ae2e17043a2602863e0b02810e05520601c2051a716a018e01925e13651661251e020286f1041a0913050b060e22070a0b08040bb7063305130916043a1a26050b0e5205070a11060c0deb040e0906050502044d02ba060a0e0406040229a1c70506090b040e1601c20a0a060401e5d10a0704266d1602963a051a065e057611330e120a080295fd040e0506110502040c8b310e760609220407020602b6d70907040e0616050a090904060dc10513210a060e09220409060410ad060a0507090e040706025b040286050a090e01d602aa1a070516060b056a018615060c0396a3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows1_checked : rows1.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows1_ready : ∀ entry ∈ rows1, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows1_checked

private def rows2 : List Entry := decodeRows 32 0x40a3a06090502040fefaf04561607050e0601b205070a0c060658a9040a1606050502046af50407090a0605040204d3050701810a06520913040a040677bf04160a07092e060e111a050b0804059911071a0e061605130a22040b040806a5060a05070405020423139a03e7110a0d0f090f8e1523ba02a13a0e019759018e1a13d6047f220ae6260b52162e760607ce038e0bce2c042002c499f70401c23a0a4a52310f3e01860902ba06160e2e05140e040e8ca106048e01ca130e0a197a01e207040f3e10060811888d040a76070e3a060702065efb1a0382040676049e2552220e0502ce5e0a0502aa39150e041389870401d6560e0516612205370a4a060e06086a910d0a090e0552042205073926060d020c0180bd05060916042e11130a09040605cb04018e391a0501ce03c601b2052b09160d07ce214a0a0286019e07be561f01b10f253a3e07226a0e7604b201c72e5e060f1107330c2018f8932207042e0d3a01ca0a050e191a15071101da0616093e01a6181204018ae5041a3e018e1163060292260186050a0e100c0201a881060a0507090e0407020607a70d3a0a13041a19167a07410e060d080601bbe31107050a060e050704090406089516060e26313e1537090f0d0a2107051a04110c0609f104070e0a0605040237210e01a60a861901d60416713e060a096a0501ca07ee3a5e137a01fb551d0c0c1dbcc5042e05133a1a060f5207150296163e0e0a5612060c01a48304160a4a018e0e061a01c256090d080401c6c70937040a0605040208d104220e0a0605040201ddf5040a05060e05020409d30407160a060504020bd7060a040e0505020441

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows2_checked : rows2.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows2_ready : ∀ entry ∈ rows2, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows2_checked

private def rows3 : List Entry := decodeRows 32 0x18e160501a3760e04019e028107050a06110c020baafd0a070e520622161a110f040b06063f8b041605071a22063a0e070a0b06064caf0416090e060a11130509060403a9110a0e1a19221507216325260916560186047a6a13094a060f3e07151c0c1055ad05130426061611070a0e1a0b040803db060a04071605020404bf0906050a0405040219093a03c60a045605079e019e07820e01c203f6061615040c11ddb5c1040a05065e05020462d5e70405a20507090a0608060277b8db040a01b206260602040598dd060de6157605c201d6220a03be05ba054a0403ca1d07028601b21607fa1a0e152301c102ba2602960389172e2c08180185bfb1047a2207110a0607060205e6f7060a0507115601b576392201860b163e1a0e041302100783ab2106050a04050402278d06334a133905963d1a7a01fe0bba0a018e018602ea02c60409b20e1b0c0801aec985062e04071a4a560a01c2523a0c080407cbc30a067a02ae160b01c2561d5e043a05263e0e251310020998870d0a2113053e061a1d07260b165e2e0e041102103391060a09070501a603e14a7a3e02920b161a220e043a491602120aa2b5041a05373e0e06018e21070a0c0606399304075622520a261a096a060b060645970413050a060504020381060a055e019216820409020601cea7e301c13356073a3e045e1107050e0604b2038a371602e65503be090a051c0c0c08fc95040a211605019206520e264a5e250e020c0aedf104018e6a07110e0d1609130a76060e06083cb74a06160a040504020c91b3040a09063a05020443c501c2330507044a06260913050a01c10f0c0251e1040a050709160607020603c7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows3_checked : rows3.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows3_ready : ∀ entry ∈ rows3, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows3_checked

private def rows4 : List Entry := decodeRows 32 0xe810a267a2201c2042b02c610b6250b09071d018e06161a02e6090e0d1d16024faceb060a1a01a6763a0408020603b9cd490b0507041706520913050e316a0507162602ea3e01811f019e4a193a1501c72201861a0b038902ae2e01920a2d0c1a0496c9054a390b0d5216070463493a050a112606172913051a3e0e0507091b1804179f0a06053e040e053a1609060404d5bb1a06050a0405040219fd040a1106050502041fb90506160a0405040201af04f20a4a7601a66a0414a27a135e0e062cda1a3e291502100cd581d30602ba01c54a09049e0402e6110e050a52110c0246bda5310bba0401af765e019e0a01814a6a3e0603f6049e01a301da7a1652692601e20f2202ae051f019201a60e563a1a05079e31082a55a8c10506018e0a0406040203dae705073e0a060192417a040a04065fada30d0a0913050e03e12e3a0709220401e21a0715761901b226060181160d1d02180492d5040e7a07050a060706020582b10407050e060a0513260906041bf729070e04b6060a055603de0f040d06067cd8df0401925113560e1601da0507048103a6061a6a3a2e0a310f01b2018e291d120605b5f907410286041b0e4305029231522202fb263e0d6a1a0a1d02fe3a04ca150192110f0d160901eb4a2706019e0507090b02ea0f01b207028537261006c88505060e0a0405040224c3045e05370e1606221a520a0f01910e060807aaef040a11070e2e0622054a4147161a09371511021028e90e06050a0405040231b5040a0506210502040293067a0a13355e193e160e038a02fe0405ea0901c2018e1a3a01ce0503be290f0d2012080193aed91d0a1604aa0d7a042b0501e2061a0192430e120c0406b48f0407091a0601a6160e01c23e1904b6050a717a02ea1729522263610b05262e1f041807e0e3040a0906160502042b9504560901da0d0a520e0516060c060608d5c909062617565215071a2e0d0b1137160f044a053a410a0e171602309f041a4a5e213e06160926050b31220e130a1102103ab3040f1107051a06220e070a160d0d060802c5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows4_checked : rows4.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows4_ready : ∀ entry ∈ rows4, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows4_checked

private def rows5 : List Entry := decodeRows 32 0x4060503020227043e0e22160a0607040401ae8f04061603020207c904132616060a052209090802099504070a0e06050204330507040b061a41260a0e190b08040a9f04070e0a0605020439040609030202452237290e1a7a160661aa069a04018e03c601865201da0d0a038207fa051d120458d38bc5060b093a0e01860402da050708f60a2e100c0203edad83310a3a52260ca6060cba07810f967a0b160daa1a0e0416021004d59bc70a061a07a6160b04b207018e2e04260901da4a0e6115100219fbd11601d6049e17f63e0ffa043a1113049a0a1903de01ce0703be03a60e018e0905ba6a221a01921505960ff604f2264a03c1432e3f061b06f67a390c20059bbcf50676042e3e52190a05222102c609960f08061d82d30506110a040504022390d70a01ce093a040e22260502860601fe1d3e6a0b1614060c01c3c122520404b62505fe5901fe054a065e0bba01ce3a3e09d20a110718de038a018e1a1d019e02ba01861618c6118a0e02ea30121006e8ed99051a210a067a09070409040625f9cf047a5206a2190a1a01b256018e01b502ce3907260b1676049a0e290bce0606f6211f4a6a2e2506182df8a319161d06110292223a292b0526040b1a1302ce018e0a2e1107050e01ca56054f01a122180601ffd50401ca2207050a0608060233ac890402ba0a01b205019e060e050192520f0804029ddf1a06090a0405040202d9f30a071152250e1a073e2206261d37090b0411060c0f850d0b04ee060e02c604525602ae210a02c5110c020887c6ef0906079a01f3043a1507092e0d0a3e1316068a4a140c062cece90f6a1a6501da0403be3a0a03f6762256019e2b350382520b05133903e20608da1107160e49265e0701a12a360636a5b5040a7a062105020402ae930404b63a220dbe0a6a0709098206160e3702e60b1915060c3cd6ff060b05070e2204029601ca37050a310f0c0202d1d902fb02811a06172e071d26019123050192290f04038e215b0292760e5615073e16220a01ce01d6052824040398e504562216090a0607060211e3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows5_checked : rows5.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows5_ready : ∀ entry ∈ rows5, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows5_checked

private def rows6 : List Entry := decodeRows 32 0x40a050621050402029104061103020209c2e9043e0916060a6a0e0509080234ff0e161a3e045609060a09080240930506090a0405020402e50401861a0e3e0a0608040447d9040605030202038f040b1606051a0a07040403e30406090302021504060a03020201c2c2e11106019e0a0406020408bac7050a018156253e040605763a0b0e1326523d12080a0a9ebb260b0406092e0a4a110e053e190d040a38fd040a0e06210504020bb8d104520507090a063e1116653a0e0d0a043fd704018e0916050b060e05260a0c04084d8b0416090e060a11130509020803ad1513161a040b09018e4a0f0a7a050602ce0b0e01865e1365180e080efba5060e0416019206040253a3043a1106050e0a07040464e705060a1a0405020404b105060403020270d504220916050a060e052e290b040804f304060503020205f7060a0507040504022101e2060a160406020411d7c30456051a5e16060e21130a0b040862b50616110a3a0f0401ca7a1a21019e0e0b4a0705130a08779104160a07092e060e111a050b0a020597040a09060505040201859304060a03020205e5040b112b2d22063a051a0e0b0d2609160a0f31130a0a0781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows6_checked : rows6.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows6_ready : ∀ entry ∈ rows6, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows6_checked

private def rows7 : List Entry := decodeRows 32 0x4060503020201c3525e1a06050e0407040406e6cb04561d07110b0d2e090e0a1b614a0506393a255e1607520f1a0b0537411d100e25ed0e061116040502042de9040605160e05020401ff2206040e0d019e160a3a0a0802339b09070422060e160a09090802029d0506110e04160a071a09020802d90406050302020f0a5211067a01ce040804040ad1d3a77107be0509d61903c615062103a6250b093a019e7a0a3e16131a0e0d6a2256260cba041702ba1f048e1b02960f2d08283b99f121070a7a043e1a01c21601e20d260e0703f6019e02ae01860506091b140247d59d0e3e210b01862609060a018e040d0804038eeb0e564a220401a611061509a23a0cfa050a01e1130808508cb75e06410b4a7622370a01b2040c020a03bde104220a063e050402049bcd04225e3e060a090e2609080217bb2504ca0286063e4a040b0296370e1a0a10040a68df830d018e0413053a060a050e2e0c0a0204c6f50f1902ce038e0a2e56047a2907221b01c10e3e131601ce3d76710726331a52050601a102ea0d4a018603be1d2c200805c1d111061a0a040502041ed75e0a0e371102ba043a0906221a02a10f0a040694d315060952220b41131d1a0a3a1607110e0411021022a506220437051a190b050e01815e0a0e0a0429c111060403020201e74a06093a043e21070a0902087be4d50f7a1a09070503820401b21607223e0d566a520a3a19170e1f019202c62e01da29060523200205b0f3044a16062602da0a08040406c1f704060a03020224a10403ca39071601d6066a050e0a0d0a0207a4850906052204018e05160a0a020828c30e0a097a04165106560908023187

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows7_checked : rows7.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows7_ready : ∀ entry ∈ rows7, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows7_checked

private def rows8 : List Entry := decodeRows 32 0x506163a040502040ad5019e0602fe16040702042fce8d0e130a01d6041a7a063e1602ba0d08040288fb41061a7a0405020402c0df0406110302020df90506092204163e520e1a1901fb05375e0f0a12021002e6bd0406050302020fcb210622260405020412ef040611030202690e0608c602da0407020407cccde50a038a1a0186160b1901920502ba513a7a760906050a9a040bae019e2e095e0d0e01b1073525100e2aa4e3043a1a048e160a01ca03be053701c905b60e0192520602ba1810023398a70506560e04260a1305090208029cf10902ce0a04fa043a050609220d0ec201a102aa4a560e0b16071a1a080e399b95046a2e060e01a602a109040402beb30401ce0e06220604020381b711130a0e04263a064109080210e10c82060e1a0406f602ce07ce05526133164a3a3e0a1502104ae8b90e03be2106050292192e0a3e111a040b16070513040e03a0af563e03d20a018e2e17310b520e225e0402da4a0292163a2601e2050186511a0d02aa01fe060526260203f8830513160b043a2607156a060e2e0a090f0e0215f5040e3e061105040204b3a90e06051a3a3e152b226a040a16131d0f020e18bf04060e0302021dd304060903020201a5040f02e10603ca521903e20e6a1102e60d0a0901ca350fca07ee02ba223a260b160a8e2e373e1a7a5629042c58b5cf04061103020203ec8904260186060e06040204d3d5043e09060505040219f305220a3e0416410602920a08020599df49162206110e040704041cf909130a0186040e0506260a08022385

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows8_checked : rows8.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows8_ready : ∀ entry ∈ rows8, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows8_checked

private def rows9 : List Entry := decodeRows 32 0x2106050e0405020407cf760b041a220382066a09019e1d5e06814a0513048901a60d3a04820a7a09ee160aca150701c21b0d0e093e051701f12f16102280f7040e05064105040201bda1040a09760601da513a01d6260e160513028112020e01e58d16060e26313e1537090f0d0a2107051a0411021009fb6d019222060e1a040804040280870406210302020b910907040e0616050a090908020dbd040e0906050504024b0e3a0a01a60401908a0996064b820e08023598a0c30a761a3e1603c6040bf20e07652e03b101e201da063a16100202a881b50401921a05a21601860d3e0e130a14ce192605064a6a250292290702ba1d100802e6aa91045e11062e0504020fca9705fe0602ae3e040702040390be930406019204020211b4e50f221a15072e17040b0926053b03e101ce4a37160a0d03e20691076504b26a05de0506018e520d038a3e130e02ae310b03e5563a0f049d372210158a8104060503020275a721061a0192043a0a01860e0b0208048bdb8f0e4a0a0382046a01ce06110b080216e2c93e1a05ba060901a6040904041bc895290705170e0b7d072256046301814a160b191b2e0751522501920906053a6101861a3739260d01fb01b13e050f01da2f454f410b551709130a391a1a0199b30f0d03f651072e170e02ba2604ee21520463048222163a3102863e0729018e1a0ad64106565e19019e0a13712c20081ee79f0a0f051a160b0d3a0e01a3655e0422050601d113100201abb90e220a02c6523e4a063a01ca040d080401cfc50e370a26041a220605090802098305060403020204eaf7a90e130a019e0405c201a606050c08021af4bf0407d63a067606040220c9d3042e52060905040201b5a5040602da04020224b499044a21060505040201cacf04061603020201f5a3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows9_checked : rows9.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows9_ready : ∀ entry ∈ rows9, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows9_checked

private def rows10 : List Entry := decodeRows 32 0x4061103020235a9040602aa04020201ee86c10e070a2e25018616060502ae044a3e01a603c11308080aace704260516223a01b50f018652050b191b0e3702c101ce0602864a0a038a03d20191171a6a392516080cc3db04019e05062e06040245dd0e3e0a04f2041605061a0a08020e80b10f0d01920a16051b040b26071101c2060f5907050b1a01862e1329220d173a0e052120024df70e52053a0901d604019b1122050b06561d0701a15e161a090a051a16025eab040e0507110b061a2613152e1622050a09111002048d04f214b63fd2060bc604ee4a3a08c676038e04e60e02da166a1a12a60a08922214a2260b04019e2e373ec11b5e522e043825ff84f95e0e0a01fe0d199204fa06040c080201d3b7ef04aa01b202c607e9072e16019105b63e0bba220296045603a13a2d0192760f055e5205ce019e06b2390a05018e03812602ba0e0905fe6a0b01b1061a128202e940201001fff9c3019e01a3157a04520506263a01fd2e56070505a2190e165e1a3e0a1b08100b90b51a070e3a0d5222130a01b23e4a05061116be04130e04029e87e91a13166a043a05070a22250e038e060296110e020cb7ff05130a4a0d2601a6063a0e06e101c22207093e040b16131a18080e0f879304223e060e05040253e5040e52060905040202f68a9d0e061a06ee019156152b09019e04029216018e01c501ce79522207260a01e2173a07019224021a10a1eb1a0e0a038e0402c621061d0b080213d88f041a050a114a260f29075601d6060b0e01a33e13040e6dc902e901b2018e5e220e0d05b602da01a33e1a040186050a038204b2250f51670505ba060b16525627100e1680cd047a090a220e060704047abb040e41066a05040201949f04061103020206b909063e019e040e0a164a0a020803ba8c8b6a0602860e04520a1601ca0b0208139cad21130a6a040e05061109080217a2a90d1a01a606560f490b0507225e046a1626053e312e050729766d01f30e0a051f1c020181bf0e06040302021a80db044a0e160d56523a0a0f01c101c2760659110e020190dd410715170452050a11224a0f265e163a610b0e3e1a01920618081001af99

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows10_checked : rows10.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows10_ready : ∀ entry ∈ rows10, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows10_checked

private def rows11 : List Entry := decodeRows 32 0x40a09070516060e0513090b0d0d0a047501ca06041a160e7a0a050a0208048aad0906050a0405020416db040a091a060e1622050908021bbf040a0e06110504020199040f0a1a163e060b0e26090b0a021edd0913041a0605020401ab04161a13050b060e05070a0b040801cf050604030202090e01da0a019e040a823a065e0c08020289f9a2cf08f65e16b20601c23e04109e0a070e0f04080bc887890506040302020dffd2d54a0ae6090606c601ce040a04044df2f3760605220402860a03de0e0b02080fd2b6df03d2064a3a0d069a0a22029601d6610b1602c61a0f0411ba1107260b0e3e45130cc101e20d0f2602205787f9317a050622038e2508e60a073a0bea4a521602da1a0286040bf2566706a2038a0e019e2e263e04fa0d01c22b042069b285560382029206054a04521502d70389049e0d0b1602861a0f0a5e0501fe21220e173a3e262e6a018e28042204cac30a4a2e170e0b265e2266a60402960daa01ce160b3a1a523e01a12fd209d201ca560605259231261a0414bac7cb0506092e0405020471eced043a0506110504020189e8e90d3e760602fe2601ca01fe15567101b20d3a161a054a0401ce22076a01860e1711070a7a196326042005feff1a01d66a0a132e01f30e018e26077a03be0401861101ca160ad62201921d1302c13e0d01da0906055201912b2004019a849b047a0501b21622061a0e019e15038a01fe02e601a60a0901e20d1a100406d99d03c1130a26195605061104fa041a3a070e110808088dd96d6a2606052f1a3a15130e01923e0b1622560f0a1b0573090b041711018e2e1f041a2d8f0192041b4a162e03c60e1d8a2602c622208a0a0f1a521dae0b563a3902ae1540fa616a050633d6272c021896d4cd0e2e0a7a04167606050908020186c6bb01b206053e0406020401a2f09f05061102ba7a02ea0a370e16610b26071a0f04130210078ab95e0609560405020401b684fd630d1601c913052f0e0b2622096a0401c21a02967a4a06527601a301a1170d01ce01890a2e3e019128200407f58b223a210605019e0408040409caaf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows11_checked : rows11.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows11_ready : ∀ entry ∈ rows11, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows11_checked

private def rows12 : List Entry := decodeRows 32 0x40e0526060a16073909020806b316061a01c20406c603e2070a0c02081cc8bb065e040e09050402019efd05072e0b0401b209160a02ba1a6305067a264a520e5601c2018e19018301da2211211a0201c0b9040e0926052e061a160709330d3a21220a11100208af0e0186210b041609060a0a080201d78b0416050e1a0a0607040409ad0406110302020ba9060a040e050504023f0a071176040e0de606050a080204c7c8a30e3a1a0705c1038e040f01ce0705b6018e3102ae2e160a520619100419afd56d33110e0501d60a06c6050604260d0f0a041edbb10a06050286040e052e210a020801aaf7040602e604020222a9f319561a06042302ae7a293e1d4a310186051609630a2e02813a220b0e1c100a01bf85043a11018e01e23e060e26160a0d0a0201e7a10416050a060502040a8756060a0e040502042cf1ef0401e276160e0a0608040401f9e904060903020202aeb506270a07110e0d0b09163a52042e051a09333e0f260715170a0e0d930a073a0e04221a0601c20a080202d1ff41062e1a040e05160a0908020ed904562216090a0607040411e504060e030202630404f252072d0f01e20b05061101860a7a3a1605028607ee0e018e071a1d0a0e3586c90556160b040f4106152e5e3a0e0a110f080802a79f0416091a01b20a0602aa05019e296a0e10040a02e5b304160a060e0504020fc515060e3a0d01fb090705018604227a161a0b55019e1101a30a190214038fb91a0a050e3e2e1507092204332106160f0e0211af0906040302021583

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows12_checked : rows12.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows12_ready : ∀ entry ∈ rows12, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows12_checked

private def rows13 : List Entry := decodeRows 32 0x5061116040e0a072209020804c90507090b5202c6165e0a038a0402ea0e063e01da0d1701c92b051a0e0814b3e104061a03020271c76a0626019204630a160956250b0e077610020e0189bb041a0506090e0d07040405fd0417050e09332501ce11019e0a1a16018e0506216a3a1610040199d111060403020206d704220e0616050402088b0406090302022d7602a103de0c8a13aa2e01f30e02ae26038e45448a07e60a35072c8117926a03e20de652560b3105a2050601925e7a4a2101ce1d3a019e04f21607069a0f209e35f2223704e6018604068a5d07091a119e0f5252201ff4f9f53e06050b6101c24a03a60a10fe6d01a6561f1a52192e223a26038a0e16097a051b040f23022801b1cdd30a0604e65619523a070ca14a045e1606ca1a0e04fa15021001d6ffd7019e041b26075216065e02aa3e2201b2610f1a1f7601c2018601ce0a73052e190b01920e018126260209acc102da041b01d6072e160e3a2656018e04ee4a0f1a2202e1522506f60a01a63e0a9a3103f6050602ba02ea3d2b220401f0a5a50e071152042209060a0908020ab9a3050a115e0d631a07165602a10b0e220905c23d01da760604f23a3e05fe03a607042114080cd2e704062103020246b1041a0506069a0a3e08040402ba9d890406050302020dd4df040a09067a05040210c4f35606040302025c856a060a3e0405020412bdf9041a210e3a0a0607040466ef019e01a3090b0d56211a0452494a0e0a1101d60d262906351814027cc304070522060a050e0909080205b505d1520e07090b4a1704810665068a196a050a71019e1601ca293e5e0186610b22132601920403d22e07051a497a2e0a2002f3adff0192630402c60902920602ba03c101da05ba01fe79163a0e5602fe0d01e252070a2110081092d9390a0506de1602e6040603be01ce26334102da0e5608b917080a13c5e504071126060a760e050908026ce303b1018e0a6a09170d5e2106054a04079e02aa070e3e7604fa0286071a3a03d27a01fe1622250a1415ec8f0e07561604019e3e060a0a080279c9051a01890b564a16070a26490186050601d10f0d3a292201c23e0e6a2e07091b040f220222019395

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows13_checked : rows13.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows13_ready : ∀ entry ∈ rows13, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows13_checked

private def rows14 : List Entry := decodeRows 32 0xd2204062e0504021fff038a160192018e3e2e52043a26132203ca02ad02ea0907560b06e11a0e070a4a019e07a6110605272002018eeaa7050621018e04060204069af101c1170506523a1a019e517a0e01d6160b02960756019202ad1b223701860a0420041607c29d291605260e5605372252041a7a07053a493e1d0701862e0617690a056a311e1a0429eb041a11061605040208b3b75206163e040502042ee104060903020238cd04060503020202bb04060503020216e5e9af01b206110e046a0a0a9a050b02087eeea9520e118a063e01c20402ea0a07050e04080199c8f50e0601a602960407020406d6d30d018e078106048202fe1901da02e60e05b60782250b160ec21a068a0a09b20502aa2602df4a02ae225615038e04522f042001abd1bf01e2060404020207bb990901ce0a04b60401b2560602c65e220e4a07051308080984a51a0e160b49220526045e0652090a050f018676150709160e0832a30406029204020201e0b9ab3e071601e20401fe018e03be7604b2610e05060901ca0d7a0a0292053a4901fb1a2e0281240e0e09e18d044a3a061a0e0d0704040be8890426410a1d5e061b3a07110f25525907053e0e4a1a37092e0d161107151d041a41df52060e038e313a01c20701891a7a0b02e1074a02c60a019201a6372602ea04162e225623021a0d99fb1a070a01c2042e0506090a080249bd01b207040e0676050a110a080258f9040e210a1a220607040403ef05f607f102ea16072e1ada0d0e1bf64a22018e0a171a0703de3302960de2092b153b08a1560506049a01a603ca038e5152050bba4901860503e23e0eae045e019e6a267a310f5d02e63a01da250bea4f203e0289a0ed0406050302020bc49b028106040402020dfaff190e0506167a040704044dd901c10e2206019e02ae040a04040fcd9d04060503020256eb3a060e1604050204698f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows14_checked : rows14.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows14_ready : ∀ entry ∈ rows14, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows14_checked

private def rows15 : List Entry := decodeRows 32 0x40a224a062e510e0509020816ed018e12813e01ca162e08e60d038a0e372204fa04562d062102ea25068a093a018d5204821a02da0a090f7a2b34046682e5041609060e05040204b7e304060503020205afa711070a0e04560506210908021df104065e03020206809505070a16040e09060509080221b3043e110a1a0e0607040428b704060e03020201e158b6061102964b8206b20192070e6a3e5e1604b61a0f0a019f8a2256264a04172e0701a10ef22563280220019fc8e1c90f251a0a0bf2050192045e26132238ba02ad0f0ac92e160b0a9102c60e01e23e01d601da7a410605018e3a1d9615077130200806f8849f04060503020208b2feb30406090302022edec50e070a560401864a0601b20b080209b1bab902aa06762e04060204349eaf044a090605049e26220a520e0c04083f9e830e0722263101d601ca06093e0d019201a1071d3a02960b16671a630a4a09135e3304170556291b527629082002dff508e606090ef21a52069a01920e56018e06de163a01c20f0a1b220186260b04172e0707be24021a0ca391ad01d60752170e0b264a225e0403f6110382160b562e1d6a0cc10ac201ce3a6906053e3106a215073905f601c20b02e11a0501ca0a341a1044a7db04760181062606040252d8bf05064a1a0405020403cc9904223a06097a561a0a5e0e0b04085cb5dd01da060556040602040482ab04060503020204eecf0406110302021b890e070a17a2043e02ea06160b08020ec0e5fb04019205061604ee0d09040450ddbd0506048e108e0402960a070e0c020861dcf91d2e7617525626060501861902ae15070e5e6d0b09071a7a0a019e221601fe3e04210816049fef09ee0608f61702da0e9615070e0ac2042201813a1602ae0a1802106d9ccb0e4a0a22613a05066a16040b080404dfed040f1a67090b25173a071502865e01c205067a26166a22073e5201da330507690e0a22101005dfe9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows15_checked : rows15.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows15_ready : ∀ entry ∈ rows15, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows15_checked

private def rows16 : List Entry := decodeRows 32 0x90a3a7631172e072201c26d0b21261a4a04526a13110b0601e209676516018e0e210220019ffb01a606051a8602aa3e15070e06ee6d0b01d61a52630a3a221316139e041d021605ca93c301e20601b202c60d03a601a102ae0e1604018e2e4a110f0a1802101f86b505de06161a0406020425cb9111062d522e260a070e1a256a0916050f0411021001d19709064a079a04048e16075e52250b03c67a220f0a1a563a2602e60e1b02162a81931a06092e0405020401e9e5042276060281160d3a0a070e0c0408029b810426110a0516060704040ca70a01aaf61a07160b0401ce0514b606a201c23fd221be048e06053e0bc6108e150e2cb623100871fd8eeb01911b0a070917040b2608ef22567904f21a01fe160b253e09199201b2019e04fa2e05ea06068a4a0e291c0404faa7cd05065606ee040f0a018e01d601b2098101c20e261a15020e05ffecc9410607d60e044a0a3a110a020821b19f139e4a0a220401e23a06050e310d080406da97bb090e0a5e038e05f60506040b080225a7fd046a1a4a1601b225018e3e265601fe06220e0a111410022d95b905220a0e042e21060509080201fbaf5201b25e060e01d6041a0a070ec20286250b16070515040e08e29ed7038a0601815e040e0a06ee520c020830e5c105038e0e4a6d1a01e202c6040f6126050a095206140e043b88ad6a1a0a3a040e01860601da0b080202c8db07be01860a560d6311061a01a603826a0e04b2019203ca6d038e162b05049e01f13e0522263a0d172e05ba01c205de044a3108224281e704233a07162e060f117a150286193e1d0a2176221a290e0518100802efb1041a05060e05040203bcdd04060503020213ab3f491665048e0e7a10ce3a2601c2224a0a5e1a019252560431c215ae0715171901fe05060ac203f63e2940040aaea4a1040603c604020239d587040fea0292060e3a31560a07018e266d0b21071a14040e45e6fb2e063e26040f0a070501a6497a0e01921a11020e0384bd018606213e040e0a07560a02084e82910402aa110a4a2202897a15072e02ea0e0b3a071a17060f051326525e01923e07161b4923041c03b2971a16220b047a05523a26060e02960a05100e02048dcb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows16_checked : rows16.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows16_ready : ∀ entry ∈ rows16, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows16_checked

private def rows17 : List Entry := decodeRows 32 0x16060403020202df040a112205019e060804040c9f87043a1107053306160e220a0b0a024491052e040b0d7a11076516066a050a211a5501a622132d52310e5d07091c021a52bd04060503020203cb0a26225e060e0507161a040b020a5c970a070e16190b0526040f060b0804048104220916050a060e052e290b0a0204ed0906050a040502041b0a21be1a019e160b6d03d20e0a8258b601b20403b8ae050605b61a1002069debe7ed0a2e1a07167a0403820e5e02c104aa16b202ba090601a617100222d8959b10810637fe16ce2a963e15075609ca040b16071a06ee0a019e2252097a0e01da2e248a04e61b266328024c29fef7ff02aa4905fe0a567a170e05ea0901da223a040f1a07160b4a2e03c10ae61508921907e65206112606c629200401e9d8d922019108c66501fe2e1704562601a30503c60a01e21a07160186049a02da0e074a527666d23e06018e2952022ef7a49d0e070a0ed204138e0906226a4a3e763a15b9120808028597eb01fe251b765e26170e0b053e4101d60a221a07164a01913a01c57a2901ce0d04aa08f2060502ce0428260402bc968f04065e0302020ddfc96a06411a040502043dafd6e10d5606f6060186760409040402d5c6c704060db6040202039dbabb0405fe05063a06040211fcfd0408c611ba0602c608040203ce8cd12e06051a04220a01e20e0a0208148bd704063e03020218a98b05067a22040502040187ad0e561b64813a2e08960417a22602ae2204820a01fe1a40fa01923e02a13fa21d1602ea5e0d02ce4a06052a2c0248c3fde77604b6050601ce520d3a0a070e4a3e04ee05071a0f3d172201a3260b0414a20502925602c6162e2704400393d3b101b24a26060bae160409040403e8d0dd02da06019e173101d61502ba0e0286040186019202ea16260a2e2201a3029602ae55220216159fab160616da3a0401c20a560e0b020804a28ef704064103020217dfa152060901920d167a019e1d22042603e2071a0f0a06f60901d602da6a0e1d02161cdf8d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows17_checked : rows17.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows17_ready : ∀ entry ∈ rows17, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows17_checked

private def rows18 : List Entry := decodeRows 32 0x506110b0d1609260a3e040b020a13992d1f2e0afa040dbe0a132206b2018e1603f63a091b01b508f67107520b0f8e3e760e01a1561a0dda4a061d1701912e1a0a55d9b104521a0e02860a0608040403dcf704063e048e01da01860a0e160c080204c1ab060a050e161a04070404198d04160502ae060a7a0e3a0a08020585a111260a4a042216060e0902081c87090e520a06561a070409020821fb040e0916060a11071a09020801bd0a060e02860d5606f6074a018e16c17a16071a01e2041602100dd6d8e9040a02810603de0704024c8eff0506c6110e0d3a6a060a01fe0401ca038226561308085c9293040a09072e52060e4a167a0b0d0d0a040480e50b2201d676070402ba3a562603c34a5203ca07a61a02da3e230e0b410701b20186060f0516116a02e65e39070a019202a131200a66fdd904165601da060a050e6a0a020804bd8f040a02aa060e06040205b5e305060a22040e211f520902081e95565204061a15ba0a04e6068a0e050b02ce11040a0186d5cd0d3e0186070e4a04038a0501e201810a062e3a166a15100205edbb041a26163e01fb066a05075102ae2501a60e0a0514040e078b9f0a16110e060b1a5205018e040c020a27b91a01d61516018e0e01c201ca11070503d20401862202ea213a060f09130a1e041407f5fd060a2216040504022c8b04060a03020235af040a2107050f061a0516110b0e0d0a0402a90a06050e044a050186160a0208019f93db0a0e01a6160401fb0506390b080206f5dd0463411602c60b06018e0e1a0a0d0a0208b09904077a560191333a16090f065e211a260b0e01862d070a76252e091f351d0e0e2ecf16060902e64a02861a070e03a6490a050721223d02ba3e26049e0b0402c66a3a2921140809aeab610f041a0976060a0e07050b0408348d0a070e520622161a110f040b08043f89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows18_checked : rows18.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows18_ready : ∀ entry ∈ rows18, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows18_checked

private def rows19 : List Entry := decodeRows 32 0x40e0906050504020ddb0406160302023d9ba30506160e04760a070509020802d4d5047656132226064a050701860b0e1a110715166a0f050a21181602039cb104063e03020211f70e061a160405020403ccf305070e33043e0907150f312205260916061a0a0705150e081485041a052e413a060f3e070526560b0e0709160a13041018a11106050e04050204018726522202ce560f1a0a1602fe019103a60405a23a0bae0d08f602e606038a01c0ee0192138e055e0e337a2a140a5fdeeddf0e0701fe3a3e049e05060a2e040d08040494e8f901a63e09ae06090b04e6260281560476492586160a1a0e3a1804100584ff850192048e2906266a03815605070e3e0401ca163a1a0a191704101c85c304220a06057602ba0b05de02ea0e0e040805d0efef310e1a0a164a5e2e042201c26a193e0506111210021fabe90e01da018601fb042622060a0c080225f8b50402ae3a0e052e617a76070a52060e040a01d3930f02c5329206a20a2e3e0e02ea0404ca223a0d52049a0716248a02863db205ce1a07d67a0d02aa0906156a069a2d280407aed79b018e06091a0d4a11070a02960402ce1601b2210e019d16021028fe9d0f03820a6a01bb2e0186040daa09524505de3101b77607163b250bba261f0503e21904824a0e1103c67a0b09073e02c606018e03e51a01ce0dd70d07fa2202ea3a41201431ced901912e0a07091a060b5e0e5276040e0a0402948f040a090604fa06040237b9eb05060403020202b4cd050656019204029209070a0b020802f5c90a0e053e063322074a26040b020a109f2613041ca6190f1a1f3a0296065e0a16029202da0c810bde050e091b140208da89fd0a01d60e1603822e044a038e067a7656100a0430b88b047a01c20e0516063a0501ce0a04ee2610040a3ad1af0a062e16040b6a070e09020802c6a9040e5205f60d0b1122049e04b2061705079e1a0a02aa01c202ea1326019e161f021641c4ad040a16062205040202ecdb0407018e01b2063e01810e0a0c080203b9bf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows19_checked : rows19.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows19_ready : ∀ entry ∈ rows19, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows19_checked

private def rows20 : List Entry := decodeRows 32 0x41605064a018e2e0804045ffd0e07a60a018e313a0506091a041fb606a1071613080803acbef5029206052e0406020412d0d3019b02c502c63e4a2e7604048e5e131603be0a63090705018604c108ba1d0607e91a0d02ae110e03de26522b2c0416c6d7040601810402027dc105062207ee1601920a071a4a490b0502e6520e04140210199aa501860a5e1a163a653e390286064a1107050e04130210018ca3040a0501ce063e52070e0a020801a9e7040a212e0605020407b106a20e76060975ba0409040444b1bc8d0401ce0e06019207040202fccafb0296060e0ffa3e02e60a01c208925e0401fe1602ea1a16020e03ccdadf05891b0a0e01921704520913225e08c601da1a3e1647253a0881074a048201a92605061104e601a602da7a0296052e1c081483f901a6062252040e0a02fe3e0b02080482f4bd04231a0e160b2e7603e2070a05ba01e2019e01d606057a2218100416b1cb1a04b616330e220501b202aa3a0402922106053e02c6260a5e111a0e081b8cef19560e062601c2040804040196e907fa063a3e0292048e0a0705308e0415ba16179e0192018e02ad0f221a2604e619170e07068a26021a05a1ac8101920601d6058101fe05ea17018e02df2603be2201ce0405de4a04b2162e02a13e051a3a520d01a6110a1d01861903c66a01ca06c10f250b07c97a5d04ca0e3f2e101da3a70404ee0e060506040223b89b04060903020201c59d1107650e521a0506214a04220a038e0510080827cdf10d0e11060501b20408040401dcb70906050e041a0a0709090208028aeb0506040302020bcd0db6560a0afa0409ca7a065e160e0e0804069be2c71a4a0909e3047a7607155601c25e3e0a018e160605ce0e072e190e0822ccd10406f604ca06260e1609040429f0fd09060403020201e98b4a0a0e06ee0601e2049e02ae21059602923301da071a2204049a05132602c60d01b22e076a16048e28021c2ee7d7040601810402020284c1045201817f7a170602aa1a5601ce22255e09071601923a4a050a0902ea0e1e160402bbad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows20_checked : rows20.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows20_ready : ∀ entry ∈ rows20, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows20_checked

private def rows21 : List Entry := decodeRows 32 0x40186110a523e0663154a018116250b0e2e1a13040e44c701e106564a195e0a0e1a1bfa040b3a0701c512020e02b288af0d0b260e224a0405a252071a0b255e2116150f19048e050a113e061b16040da7a9040609170d4a0a070552490b0e1a160f020e108df50556041a0d2e260a050e060b080459d30601c206c626050f5e069a1a0711220e164a070502920a3a029601eb01990b042004161280bf0401ca16060e06040264990e0a0926041601c2060576493a05077110020e79a504060503020205a30f03c61b0a072e04e6040bae2601908a227a3d4a1a1be22d08f60996520e0702e63e58b66cc60292060502ae313a038a02963909be4b8201c0ee1606b203be75ba0192437c1003dedaa4db019e064a25e20407020414e88cdd4a01d91b151fd62e52040b760382224ade0a0f1a01af07c93e253ee602960709ae14861901b2050602aa01e20d07a629070add01d65e33167a690ffa04e602ae3a6a01a5260e07fa5d0bc60a8103f602c502e65320261998fb99018606053a04060204018c9bcf4a07925e0607be01ca040a04041c94afab02aa059607a606095e04220a2e0e0e0408019cdb8d040aca0286063a07040201bdda8904561a261602ae019102aa0e01d63a01860605a2520a052219191004089fdf040603be04020224e9b4870e3a0a02fe0415a22e0602da12ba0d1296293e01c515080801ccf79156060903f6263e0a071d1a4903c603de07210f0408da2201a605330e162e0186295e07cd0f25022601f889bd29072617048e1a01c20192223e040f1107163349019e0e075e018e067a090a02aa211a020ae4cb0a0e09071601fb04c1038a1d222903a6040eae1a060513c2191910040295a1972206028104f20d2e019e561d52040b160701c201b20a2321132601fe0e1a04ca075122021a0c878102da06091a040602040ecbed0d4a2e06052604070404519b0404e605065601c216038229075e019201860b03e216fe1a0e0a1a04102bc2b1f10a5e1a0703a64a04160e0192038e03f60d6a11060ca616100201f298b704521606018e07fa048e01860a108e0e10040802a596eb6a03b11b15071627044a7a2e2205960a0f1a43110b5201920e56650792263e03e50601da2420020cdfcd050601fe0ee60407020402c7d5e102c60605520401ca0a160e0b02080e9fc70d220906055604766573393a038d0b216a1a02ea0a0186051311160e05ce2e522601ce01da0f26043e119fbb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows21_checked : rows21.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows21_ready : ∀ entry ∈ rows21, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows21_checked

private def rows22 : List Entry := decodeRows 32 0x6018604070916252e7107155e1926050a02e103de3a224a760e1a100803dff11a52050611160407040410debac901e205ba4a061a160406de0a02c60e0f04085d939f04063a03020270e1b3041a0506565e163e0a520e0b040804f3c50e07153a196a09a206038e764a160a079a1d3e1a07ee05048e068a63041d08107e83b904223e0a0501d606165e2e0e0c040805bdaf01ca0a018601da04b6049e15060e1a2501ce223a05267903821613213e0402e62e075223021a06d183043a22060905040224f50401a60ed2061df26a0d0f293e3a5e0bc675ba0e108e1a560a19041002d5f7acc106ca0602ae630403a601924a3e0c820e0b16071a02960a0f22132605a20d01d63a0703de1b52762702380eeef6e75e070a520d0e01ca061b8a09d2040e080411ffc5db1d06093e0402c6512b0502ae2604e6164a1a5e0a019e223a02860e311752077a1b11dd01862502266493dd19a6062105ce0d3e0a5e019e0bde01915216071a25b204564116be260e0ae6222e7603913a40ca02ae290220148ec6b102fe05f60a4a0d2211062e02da0452150701a604ee02960e1606c61a1c080e6ff7f7019206040402020187c0ab2206760e04048e0a07050a020805f28d04060bf20402021aa6dc852102ce1601a60401b25607511a060e7a0a05120e020192b0c30d0186110601a61a19019e15524a0292040b1607263a0a0f2213090b7601f30e0dee3e03a601d91b28043401b1998705060403020207da910405ea01ca060e3a1a09040401c685b504018e1a060506040208ce931106040302020ab69711070a22190e5e063a1a0d520407050f08083a81050e7a6de60d3b05de060402e60ac202965e03f609523e1607a6071a0d8e0a018622019e260b76632e2a8a654a3a43e23008521f8aece30e01da160602ce01d60402ba0a07050f040801acff9501d91b0a3e2e4a0d0b5216220a8e0401b21a0702ea06f62501ce01fe0fea04ca16aa02927605062102aa0e0286263a7d301c0801d1b4f116070a03e2040e3a06050a0802098db702c501c23e3a2e0482310b2613096304521a0792050b03f95e05074a0bf2018616090a0523610bc60e01bb0901ca0606ee02aa2b3511ba019e15ee05132201e256411c1601ea86b30407220b060f019202aa15029231160e0a09120e020a96c50506040302020ca8e1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows22_checked : rows22.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows22_ready : ∀ entry ∈ rows22, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows22_checked

private def rows23 : List Entry := decodeRows 32 0x407090a0605010504d60906050a040503031a050a2101b20d16291a0401a6060b0e075e110907748a04060e0301030586060a0e3722160426052b1133250d0509068e060a05070405030322190a2613111a04160e22050b060d030b06ea040605030301260406090301032e110652019205b64a15071df225860402ae16561a6a0a02ea2213263a0e0290c62e76038a018603826329022012d9c3b7c705062101fe01a603c64a070e5601c225e216071a05af0a3a223e260b041701e207521b2e03a62602206888bfd1520a911b0a14962e560414863e13226a79261a28fa1601b22502c60e071501d2f630813a7a0602ba01ce37fe2c52047dfce7fd0f041b07e92e0daa170e04fa3a0ae62202920a0f1a0892160b497a01c507e60186038a52019201b906760286315e152639313e0805bd8a8b0f049a0ac2019ca102da2e01ce0e0b26135601da040f1a521607927616aa19a666d20a01aca63e08921106222c2002018ce5ecd70e138e0a03e20414ce050601810d0802068fc7c10419aa1d9e0602fe08040207b4c2ad01a6561b3a670286160601864a038203f601da040f1a019e2d05a202920cea0e0752029601e50b8a3e0a0502ea5e2e15077609822501ab05ba0705a563792604ca059b110b5503de0907651b22048e4f2620299edb01c92ab22e520e0a2601ca2201fe040f21038e160b5621a61a0701ce0295ee6a0189e6090601c2018601c12b1a0401b88f84a3041a3a06090504020880d3d505061a1eba0db624ca290701a60296019103f6164a090e0a01ce221307ee3e04172e04b2039126021a09d8afb102b1060501c23a1b02aa070e0db202fe0b166a3e0f0a05c21a26090b045e4104ee5222021a35f6f70f6d0afa01c9072e6a02d103a62601da0905f60405ea2207160eae492bb201ca08c61a4a11ba0ac2090601925602c60db21507038901862513c2038e07053a0a0c8a055209c10b0e76049e0704fa3e0a910f5234340aeaa5f30e07047a060ec2520a049e0b08023ca38504018e0aa60a41220609040448fba104061a0302020396874a019ae606f6063e0290c60d1756070e028633d601c20502921a02e60a02ba221326038204038e2e018e01c91644ad029631043a01d9cbf9b50f02c505ba0a075e019e0403f62616220eae3d01da1a07566a762e0e04b6513e0d06a21fd6060527200209bafa930456110603d20604020bb9f297050604812e04260a160e0a02083fde810bf20dbe1a0a072e05de042202b11323f25309ee1609a2070a8e0b5e03be3907152eb2469101ce050605a24a16da04ee01fe3a1d17490ee63e01c2038e0e08f63ec20956260b05a1049a5d0752766a0bc65122220ce6ace53a0605018601c1038215070e16045201e2561a0f0a150210479de31106165e044a0a01920e0a0208569da7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows23_checked : rows23.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows23_ready : ∀ entry ∈ rows23, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows23_checked

private def rows24 : List Entry := decodeRows 32 0x41a0507090b250f41161576196a0e3e115e224a0a0605170f0920da040e0916060a11071a09090101b6114a040a0605030306acc604060a03010323aa4a0a041a060503032ae20407090a0605010501ee043a0e07160a060703052fe60907040a06050303028a040f1107051a06220e070a160d0d090502c20406050303010e0502ae0609a2068a2e5603f63a2605ba220e3e7605c20dbe1601860f520ffa01c901d60501b202d10b0413097a3d02864a07050a01ce175e1a513a3f0f0181d7960a060403030105d1da040a3a01860606010506e9d20a13093e060e26070409090125fe060a2201a30406050107d0b6060a04070e0503032aba04061603030133b209070422060e160a09090703029e4a0b063e352e1603be02c52602810a0502aa6a019e05bd1a1101920d01c23a56018e029203c605c20402ba0e0b0d2e1f0509fcee092e040a0605030337c241261a0b060e045e0a090703439a041a11061605050102f604762106160505014b8e04071a0b060e09070a09010903a2091a040a0605030303fa04060903010316053e0a06c60e03d25606040b09010be5820426410a1d5e061b3a07110f25525907053e0e4a1a37092e0d161107151d150941ce3e07040a060503034fb604060a03010303ba0e37050b191604060a4a2552221f1d0f070958e2040e210a1a220607050303ee

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows24_checked : rows24.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows24_ready : ∀ entry ∈ rows24, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows24_checked

private def rows25 : List Entry := decodeRows 32 0x54a390b0d5216070463493a050a112606172913051a3e0e0507091b091317ae0a06040301030182060e04072105030304c4b21a260e220d16092e050f0652054f090b046a41130a151501199e0406090301031ec60913041a0605030301aa093e042206164a0a090903072292040e0916060a11071a09010901be11060403030101e60506040301030a1d0b1a573a2e1601b2252706b2220192530e0fa23e04d35e018e0fea474103ca038e0186062a82040292019e11ba0d4a119e7f653baa610482050a3901fe6d235626767a16d929ab01e203e2524d3d1b078be29a060f050a11220d7a0e1a04f21606ca04b605de6a5204ca07be4a1106ee042e1920170327bbf604260a0192060601052fe3be0601ca01860a040705010289f206038a090a0406050135b2fa043e4a0b060192210e15221917050a01c25e0d03822926050f160b01a6071a1f011b02a9964107040b06520501ce510f0d26220a051a0e02fe1501864a18031302e7de04060a0301030fd2063a1a1609335e0e01a6371576190fa2040a52099625160f0545ea82060a2113040505010384ce060b040709260a07030503d6b60a060403030114ba01920a5e22061a01c9070402da01c1560513090e3d150909048de2040a224a062e510e0509010916ee060a1107040505011bd6040a0e0611050303019a0e1a1502fe01b216050a02ba6a0d01ce01a13704048206330507110f01a61e0f0952c38e040a02ce3a06562902fb056a3e3305160e11010f03cba2060a09130405050104abfa041a052e413a060f3e070526560b0e0709160a130f051896060a04137605030304edae0a06040303011b82

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows25_checked : rows25.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows25_ready : ∀ entry ∈ rows25, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows25_checked

private def rows26 : List Entry := decodeRows 32 0x260e110a061609070409090101a3c2040609030103078e04133a01b2060a110e050a01091fdede0907042f02a11a01b20a090f0d01c201e23e05760e0b1622018126066309072e0b31171d24032501b0d2490b052e01d60e047a5222050b06029605074a261a0f3a0192053e1901ca0a1316211b0301d5ea1107043a0605030309a6028116041a1901925206110e256a0a070511030d01eefe0e2f190b05431a0f0a260907050b06222d13291b0d0f111f2e3e49160407211f1f030ab21a06040303010cca0406090301034615260881220601b20aca1a14d2160a6a054a139a3307cd0f21019204521901da0e5b112315070588b3ee04060e0301031c98c20e0704560605ea7a0a01e20b030722909a091f0552312e044a7601da0d0b3e073a270a16050e11560d220913018d01d60602aa051f1a0f2627071d01bdf60906ab02ce03e25e0f0401860901a602aa0b71220501ce06173e0e04810b0d4a3a260a02e6162e451f1a0f0d2c073326928e01d6075633063a09130401ca01c10f221f092e6d02ba0e164a1b3e0b057f21260a23590701c57a1a28091b01d4a2260e050b01911a05160a02ce0d0186028106054a193e0473111913030280fa1106040303010b960a2671221a02920903a601ce1606018601b2070905c20e1b113a045e190f07ce02ba4123150731f0a60406110301030295ca09760452063a050a1a09030702d0820406090301030ece316a040e7a018e0d0b01814a1d1a06160501a6110a0d3a52263e1a031502f7c60513210a060e09220409090110aa0413410e060a093a1a09010913e20e06040303016e0676040e11166a0b0901a301ca02ce0a10030b3af98a1607094a25633a0704038e0601f30e0a5211090702c88602a116040701c20e060a1113050d0309038d8e0e16045e0605030311a20e060403030103bbea060e04070905030313a6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows26_checked : rows26.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows26_ready : ∀ entry ∈ rows26, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows26_checked

private def rows27 : List Entry := decodeRows 32 0x4064a03010374e609060a1604050303058a0907041a0605030316d5fa050f613305371a01ce04265622766a490f050701ca160d01d6395b523a313e0a0e590186060b21071d2921097e961a0e0401e206163a0a710a03070198de062e0a07210e251a0907053a040d030b06d20407110e060a563701860a010901aada04070a1a0605030307b60a070e3e0d0b1613050f04220507210b0617091a1515011508fe04070a0e0605030332050e110a065e03c610ce040b090123baeb8204060903010301c5abce0e09d63e0a4a2e060f151311220d5e261a051602ae0db205a22b090b0d109e1106de0407be1926350301eef1b6060e01810a0502ce3a05f604028601b21009030ab1ba067a041303be0a8e05ba0a090e4a0e0309028afee22501da391a051606527a0e220b0d01b22107045605892e050a1101ca3a1d11090bcdee06220437090503030e86d6690a3a019e060f22072e4a2533711a05167956050e410b0d26095e041c1b014e9a04cd0bce09028f052e061a65264a222576716a0596160a0eda350e7a0fa201fe560bba04e60426270102dd928a0d0e1a0a4a3e060192040701c20d09030f97863e07044a061a050a110e0d02c6291601da11030d12b08e19260407412f250b090e3e01ce063a1a1339330d225607150f1601925e0a2e1f031b66a20407113a0d02da090e01a623061a4a767a563e5e02922615018e162e350a221f011b14c4ea3e060403030172a60601b2040726060303018aae090604030301068201da7609028f053a31160404ca093e06048201920e16824a0a19090b039ccfc60603825e2b210b0d06a20901c704524a02da04b20197038a038e6d03f6160702e62e01a93a03be2211260a0e0904f205561a01a601c5360b1f11f8aa04074105fe060b090e01923a0a0d010b15dbe22101a3043e0606030378ee16018e0408c63e5e050a560f02fe1776520502ea0e0b0501a601b226060f3a220501861a24031b18a2e604221176060b3a2b05170a4a6a1a39330d2e01fe26160f193e01b21f01a67a0e20012101878a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows27_checked : rows27.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows27_ready : ∀ entry ∈ rows27, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows27_checked

private def rows28 : List Entry := decodeRows 32 0x40701ce03c6060b090e05049a0a0e010b06b1ca045e560e220b063a114a0a0b0b0123c6060782160e3e0b02e603a611070403e21917050a01ca1a0d01a63a074a1d0b0d019ed9d6046a1a16060a760e3a09010906f39a520e110a0601d60916040a090108ad923e16041309260d0a110e051a060d030b2ebe065604220905030309aaf60913047a0622050a160e523a01a1070510030d33fa0401a60a07211a6d0b090e0516060e030b3ef216060403030102de25fd2601d62202920e061a07d61601a116aa553a02860a053e04f203a60429ae4a21150319aa83a602ba260389220603ca111a049e160a128202e603de210b0e2e0903f6041d1501018cfaca061486760a5e0e019e01fe040702810f090301aad182018e3e04038a0607030307b5ce2203e201c21a6a160602920513090a0d02da3e0704230e3a0192018601811e110701bedac604061122250a09070e09010908a5aa0a01920902c6250e261a0516793a22377a3e0d5e0906041715010a84e20a07090e250b2607054a0416561a410b060f09072e15011537ee040e094a060a03de0dda1d0b010901f9b1be56060e01fe16019e01da2609220d0b05b60703a63e0401ca1a076a0b3a522e130a7661231b030aebf20401c2113e06524a562605ce0a01e2019e13093a0d1a1103ca1501ca162e0e5e01b2270d2401390d908a15371122040b09073e1606630507090b0d5e0e130a15150149860e06040303010ed5de040f0a56213e0d0b39762e6a0616220e090b4a13031151d20907040e0605030362ea0906050e04260a130909070304a60a260e96220e0b038a1a02fe04fa06089605ea16117601c20cf6018e08e60402ba3a22150302a6ddb20601b2045e0192018e16038e0e130502aa0a12030b0ce89e065205070e0a0d4a1137040f190d0b030fc1c62106050e04560a3a1109070356aa044a5207be060a090192160b010911ab921901b215062101a66d0b164f1d5e0a224a130947041701812e1a6a0e1c170360be

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows28_checked : rows28.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows28_ready : ∀ entry ∈ rows28, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows28_checked

private def rows29 : List Entry := decodeRows 32 0x60f3a07090b04160e130a0b07050e82040e0906050501054e3e1a0e33043a1601a60a0f0652051f6910050b02dc9e09430e0b063a05070a0f041a1656050f0b050f92040a11060505010512aa04010101660e070a16494a1a065256040b0b0114be040a09070516060e0513090b0d0d0d017204010101018a04010101061901ce040703826a07fa0b090e053a061706c61a4a0b0d22048226560f162e050a03a123031b01b1a6978a08f6060404030107dada860601d604073a06030309aab78e4a060403030133f7a25522690a052e1602da01d626049e1aba17f60b3e1a0ffa019e0602aa3a0e217a2501ca049a01c2042835010ab6f9ea065e0402ba090603033a85a6050e090a3e2621048e0476060c090346a1ae04062203010303878204b61a490fa205fe2e01b10f062609224a560e01b25e160bba129601ce0f3a0a3e1a8a09d209ae0413212a27030dd1dab2050e090a060cee41038e043a490d09034bf39e312604131a02aa060a560e018e0d03095bf0c606520901c22603d2165e1502966922250b02ce07018e01f30a01862e0e211a0d3a090704241d0103ffaa520a051a160f152601d60cba0d01c23a3e0556065e01ca0e220b0d03f60901a304211b0166d8921d02d331330507590f049d26223a050b042e02ba163e02aa01b2630906019e02fe01fe1a0a4a09038201920b520e052f1f0904bbbe0401ca02da019701862e160f221a113e3a0b0e6a0501a60626052b028601b20d2311130a01925e27270305b3e604061a0301031e8a410604030301108f8dde0d01b2110a2e0fbe0601ca0407a63e01c22552160e068a17090959d9d2166a0402ea0191018e4d0a5e630d1702c156051b0e05fe3a221152060f3e2605f6331a05a201a62703216ccaea04067a03010304dca606019e04166a06030379adfe09070416610292050a090e060c030905a3b2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows29_checked : rows29.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows29_ready : ∀ entry ∈ rows29, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows29_checked

private def rows30 : List Entry := decodeRows 32 0x11767a0e0622166a0a26043a563e050f0b05628e040a22060505010504a2054a2901860407fa210a051a060e52075611050b1385d2040a091605018e060e0507090b6d0e010d69fe56061116040505010180a605060916042e11130a09050505ca0d0a0907050e061601863a1a0b040e0d01018fb211071a0e061605130a22040b0b01069e040a09131a3e060e0516090b250d010d07c6040101012a05063a07a6040e0a37050a0505038585c259028f053a01c1222e0703821b01b20a01ca070502fe0605ea056a21560406de019e074a01c203b12f0505ef01e9160d1b06e25205230e2601fe018e5e02ea01b53e1a0705ba46172310f58e03c60a1a52262e1607049e01e202d1220513090286060e0281075603ca49273e07514a04241d0114bcf615130e3a040b11072e0f0a7a4a562116061a09133e22310f051f591b051771fa06018e6503e70e03a6043e4107053a0a10070716f1a2520e091a0d1611070a5e01d92e3e062122041211017fae018e22110b040e09070a01da060d0507019a960401010106da252e0e061a263a221556113e018e164a02921d1b03c6527a05c2090a041d19011df6ca0401010101a6c60616710a0501a601d96a3a0e210286041a095e26140d0501c9ce04260a061a05010508e20402ae0a060506010501e1aa2206110b040e09130a09050509e6051a0a3e044a090605220e0b05070bee060a040e05050105422103d21501f3060f050a01e25e0402aa0e07164a07ee0b05523e1a0b0b23af866d02ae0281520e26062215132e1a0d018e093e053a0a01e2564a090b04765e01a31622190501c4ea3a070e0b061601ca130a0f040c0b0101eea2040a0906050501050aae019501a61a019b062e09070501bf0e01867601a316560d0f211f0501ce4901920a431101b20401ab097f0502da018e6a2d4a393a6d1b1152153e2226055b212f55412519028aa6040101010bca

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows30_checked : rows30.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows30_ready : ∀ entry ∈ rows30, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows30_checked

private def rows31 : List Entry := decodeRows 32 0x4010101468a060a05070e220407070103860601fb5e0e1a16045609131d0a610e07070dcd96060a4a370916040707014bda044a2113160e062605070a0b010b5bd20a070e16190b0526040f060b0b0103fe0a070e1a0656019e3e160f040c0b0166b60401010104ba041a21070e0a0607010705b2040101011e0fea2e4a0a052601c12213aa03ca0e1a038e1607e601860507a6063e522a82213304767a029201ce28190515a3a6ce0401010176b3e20402fe11260502c6790f06ca019204fa0a061a3907152231048e050e162e0d1f0119018faaba04010101069dd6045e290709a2019e3a0e0cfa22091601b21b03c10382050b192605060a2e02960c821a4a1d25011d01a098ee0e071a02ba0604ee01b10a02aa26197a01ca01a301e11b2e1601ce01da562204fa029605075e3a04281d0106fbc20401d63e06055e01d9630a5201b23a0d1a3901ce054a01f1766a0e162e251e011908b79a040b262e05220a0f05070916061a0e07156a191301132ef604ca0fa20286108e040ae63e0a4a03be520f150996029607fa6d0b02ce071a227926050e162e0627051901d1be862517090a3a0e61019e15370902d3045e2e07054a060f050741161a1b0d0d098dea520a0956043a02c11302ea3e060e4a2601861603be15050d0b83a206161107050e0a3a0501a3210b040e0d013dae0616211a02ba0e0a01ca3a131102aa04100d010ca9a6040186110a523e0663154a018116250b0e2e1a13011144ca042201a6075e1a060e0507110a3a0e010d53820401010103ce1d01ca1a3b0d2e7a0a1282260622166a0e01862501920901ce055e03e104b60501a34a04b204561104823a2b350501f7c9aa01920702c60e061601da070a3e040e0b010ae1e60a061652040b260702da0a05050d83ee0401010148c207cd2e410e0526065e03ca13711a0d4a160701d601b202a13e6a0a09049a0401da03913705069a7622050703d22d190b0ec88a15070e1a253e16073a0f0601c205131101a6042e09070a1711055186

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows31_checked : rows31.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows31_ready : ∀ entry ∈ rows31, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows31_checked

private def rows32 : List Entry := decodeRows 32 0x44a1607053a01da0f05220a01860d1a0e060513011103eac60401010115aa5e01da048e0b02ce2e04b202a7152606223e0a0e07be0d12ba01c906e2051604c101860507019e52040ff602fe372d07fa3a560501b201a102861a3b1f0d5f9c9a0602e60a0701d60e190b1a137a3a040f0d010491f606232d01920389520d1b513e260f490a0501ca018102ba045e69377a0b164a050701c93a256a01e11a05221901ce157f03f12e0d0b09070e3813250581be0456213a052e060e1a070a0b010b1bf20402c6111a220b490e1601920a01b20610010d05ccfa0a3e050e06220516111a040b0b011f9604162207263301860e05070a7a060e010d25de04161a13050b060e05070a0b010b01d2056a1a0b0d2e164a152606220e01970e9e01a616e5173a2b3e019e6107a605019202c603de04018e08c65202da0a492f1f070f999bca1602961527312201920a091b02ba2e01a103ca3a527a5676071163043e0901a30a9a06de0602c60bae07019e01ce06bd1a111f5e2319260e048b02e13c171754c9c6750601fe26048e2f0186130a02e601ca2203be1f090e6d01da03910705b66a10b64a0192135209b2043a02ba56050b01915e1d05ea293e7a1a0181018e052301e2038e7607162e250b69038202fe4e351f66b0ce0403d2564a0e0a0608010704b9e205561a018e062e160703f5261901d6050a112202ce02860e03e204fa02ba5e03a63a2b0905a204271d0172b6aa060a6a372e4a0407070104fce604823a0e0a091a0d1651060501ca493301ce3e01e1019e041813010682ee060a266a3a0e0407070121c2310e053a0c8201a60406c66a5e1a0b4907d606f6060a1607ce19070d0195d0f2040f091a02920b316a0e0701921706038a210a352201a6261537167a0d0b09070521012f06c0de060a02aa7601fe0f04260952051a0e0f070707f086061629076a521a0b1d072e3e04018e110e0526191b05070a17253a091f052231200d132bea06160a07053a01910b1d6a3e22041a210e0502ae7a150d0708e6d20401010130fe040101013ba6040f1107051a06220e070a160d0d010d02ca040cea03ca0e5202aa063a03e2160a0f010b01b0eb9e0192076901e206521113562619221d0a3e1a6d6a2902a705048e3a330513162e0401ce21038e050e49291f0707d8927a0705019205c20a4d16018601da043e068a13050b0602963a0e02c152564a09261d223101a6019e375e2e0d0b1a0705300b1d09a7aa060b3e161126040f095e056a2e4a0e070a11070b33e651073e520601b2163a018102860401c20292070522048e170e072903820d1a210a0296230b110ab3be043e21130e0b061605074a636d1a560a0511011139f2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows32_checked : rows32.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows32_ready : ∀ entry ∈ rows32, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows32_checked

private def rows33 : List Entry := decodeRows 32 0x40e2116220a0607010702deb2040101010f9e0a070e3e06163a1304820f040c0b014481ee062e0a3a055e0191160e3e091a040e0d0102fac2060b05263e01b20403be1101e2764a02ea1a01da160a0f3a02fe01d65b4d220e20071303ca9a0401010113f604160e131a0a0607010704808e040e411a050a0607010716a2060a1607090e040707011afa0401010101961d071a3e0d05b6590e0a263123052a8202c61b3a3ba201a15e01a603de03c601fb01908a10ce099604fa044a4b8207057661ce018e04b6077a17061b08c602920522192701ce52162e079e0b0ac90702da51252b6ab0c186162b03c62619220bf20a711a0d09a201c9019e2e05af06e10b01e20701da05b6046a3a13050b193e560702c10d8e251b39061192235e7a03a60e593b171704d082ea0e0db21a01ca05a22e160601860b8a19223e0a521b250cee29109e14ce09b2310b2606de09329204281d0105ccd4a20381224a0a3902da0d175102ce050f060b5e05f62101c2047a3e0286050b01b203d2050707e901f3019e01d6561f05232652018e0e163a0d2e1a048e01c53e131d1f94ae043a02ae373e5e060f050a8e01c91605ba03c6711f05029219260a0e02da2e4a019e1a072225011d06a0fca63e060e1a25160a01b2054a613a05130186220413110122e9ca0e071a0b6d2e16060a56192603e25b0ca17a0d1701c90704b2019e6a0b05de2209029604241d012a948201a60a0e1a251651222e63060b055e21760412110101eace040101010897b69e160e65260622050a03c12e4a3a293e03820f561a6a019201ce048e041c17012dc5920401e2114a01a63a060e051a0a160d0f010d3790aa16061501ca31223501c20e02c60d1701a107523e493301921a1102da0401d609133a0b01c1018e01862e0a566d4a711f26231933171302b2e60d175101c2018e0e0602aa0ad60701814a0403c656135e0b311a019e3a0a1625200d0d3dcebe0401010102d6f2050a0e260616290702c60f520b3e01b24a1a04131101039f8a04010101128601c5071a1601da2e3e06152619220506ab0e520d03be0a3a1d8a0f019104b20505d7093ba204261d0109d5eed201b20e0a2661220506161a2556039106a2019e2e193e05c204d301a609a2040d8e0952050b4a01ce02aa02da292d170b35e8fe0a060501da02aa5207d6073a0cee04177613053301c13e0505fe2602ae161a0e1f018e2219250b134193a60416113e050b060e05070a0b010b02eaca042302da08c605163e01c23a5e0a06f60d02c60292028f03a607822226150e092e02fe069a1a061d28012948e8b20401010103959e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows33_checked : rows33.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows33_ready : ∀ entry ∈ rows33, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows33_checked

private def rows34 : List Entry := decodeRows 32 0xa03ca050e060b3a074116040c0b011394de06019e050a0e1a1626293a050f310b054a0922041413016ad23a078201da0186162f0eae7f15270622051f0482098202e60aaa019e03a65663311a0513594a045e02aa03e2050ff6490f354302fe0ee60d3e7a028f6a2301ca260a0e092e2507fa1101a609ee4d1d2503dc8d820403ca096a02ae0b060e4a160a0d010b14d9ce0408f6038a0703d25e02a103be1604b20a05c26a038e7106052219177a0e411a25333a077625011f1987b6041a2e370556060e16260a0b010b018bba061a0a0704f20e01910b16560901fe04100d011c80e20a07220e061a16373a018e040c0b01019bee042609130516060e051a0a01ca02aa0f010d01bcd604010101089a23f216aa1a07a60e2e163a1526062256019202fe01860d170a3e0501889204f203de14b603a63fd2799a042b2b014bfe89f217b612820e5602e60cd61603de76266122050a5e1a063a512e01fe01921903eb199203f604fa02aa04293b0103a6efde56071a4a062e1614860a03c676221d5b0902d35e26520e05ce3e019e09b206b201fe717a04251d0103fff386060b523e0901e20405c226038a3a0a0e10070716a0ea520a08c11a25162902da01b203ca0605a24a1309630419f2212216be0b0e1e110704bc8fd23a028f0901d60d162e0192453e494a0e07038e01da0402ae02967f050b3101fe05220a176d1a21060563192601a61306ca31111718effe0404e63a070e0b08f609d601c2070a160d1a11063e1501111e8ea6050a1101fe06163a2e055602a10e22073e260401b27113050b1952018e2b0186176d1a01b91f1d27111101a7ca060a0e075201860408070105ec94ba0401010120c3d6051a0e0286062e1601da02aa4a6122050a263a5501b201fe01a6038e03e2494702c607411b04261d0127b09e040f21074a018e063a0e1a51160d2e560a01d622019216011301db92040e03820704b20a060901072c819a060b7a0e1101d6042e22561d0b611a053e0a162514070d01f4f60402926a0e050b22277a070a170d7621061a0f3a01a6155e162e564a2607018620012b02a8be2e0b05260e1a04222137050a193e050751160613070d0cf204163e02ba019e0cea3a6a0e0703ca0186061b4a0a052219265207562e03be02aa1a15ba0525012506f49896060a050e6a3a041602865e01c501ce019211070726b8da05521602df0d2e02fe1326018e0e23050a4101b2250f01864a6a763101da02b501a309270401ca212b053e49170507068a3a01a603be02c95b5e220606ca15019e092f05f5331a0701954a1d292ec4d2040101010282fe040101013481b6060a01c22e760e0408070102a1ba

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows34_checked : rows34.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows34_ready : ∀ entry ∈ rows34, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows34_checked

private def rows35 : List Entry := decodeRows 32 0x506110e040505012a860407090a0605050101ea040e0a061a0501050894da0416050e110a060707012db6043e090a051a06019e26160e0c010b36fe040a2107050f061a0516110b0e0d010d02b206161107050e0a3a0501a3210b040e010d3dba0506110e04160a071a09050502d604071a0b060e09070a090505039e040101011214b605ba1a09e301862e590e01908a07ee06230510ce3fd21b01da7a099607019e799a4904fa0a8201ce0ec13e0427b25e13054a03820f056a4b8206ca07fa05ce0bc60a052219261529ae16520d76693a04ee531d1d0493f2c59e0e3e1a3302da0a8e16060a261922051f04fa1b251701da070502aa08f605b65e4a16b20596045201c2070aa66a2e0f109e073a02e60d02d305ba5b05230c81049e152b59028601923301d1071d4d1f2f17908e9206230ff60a06911b0d01ce2907767a02a132920501d60907ee0402ae2a9613050b3a0f05074a01a6523e3907be248a2226566a7f162e0ca602fe1a05de0e3e131d1bffa5aa520a9a76330601ca160e5e019e31235605f6392e01da1701a1070501e24a260ae601a3113a04049e06c60701ce7a04c105c205049a0a170d1a10d1028608f22205b6421f13019be5e604560907223a019119f202864a0a1603de1a0e06051501111fa4edbe160e15260601c203f65b038e1a5202ce0a070501da019122055e03d22e041e170101ae8ff20404b62276038e0b4904e608e6070a170d03a60e06ab0bea199a4a3e5206162e02da01d61a07028628012901d2e48a046a0901864a0b0601b252072916261a0e0a049e3a191601130995860405ce093725920b610f05071a3a251fd6710a02ce2218de2601920e162e060ae64a521d24011f28f58f96041b113a2e0b01d90f050701a103ca7a560e0a01da2231261506160186255e018e1a06ee24011f01e3d9da043e21370501e21a0f5e02aa5108f6067603890a26225604ee01a60e162e018e3a6a071d24011d0293d1d20e01861101fb0605ce1602fb0192028661225e0a3902e62517513a050f1902da3e13762e045202fe072601d601ca6301fe07291a56351d0d0bfdfe01865e2102aa01ca2e160e0a26061b01921f393a2501fe058103f63e0f194a01da03e71105de046a09075203c602a163051a56170d038a03825b223b1d1102b488b6043e114a01e20b190e0503820a16060f010d0db2ba01c5260189330d2e01b17f0a3b0602aa0501b2078101e225174a674d0f311a56370906ca0403a621019204fa0b5e029206f5073a160d01ce6a5b0501da01c107d601ca0e592f6d221101df1d4c351d109bb2040101015a9e1d08921604b2522e1dae06152656223a0a711a02ae01da290740fa0f01c13ba26a02da097a0406ca33d607050b0f990e051cee018635290b30ada99a0402e60907a6050d8e060e0501c2292e6d03ca02860a0292221626155e3a0e96068a331a070add270129028d8cf66122051f391b25019e0a0706e20e060cee056a01b201ce0401a60902ea3e1603b101ca05018e764a2608f601e15b52235e3a1502a7112e2501fb1a431d3d132b02c5e0be040101010e94f24a018e069101fe2216d601ca0702ba0f0dbe0b05019e5e3e04521101b25601ab060f050702da3a251b160a0503d23126150e01892e098201da1a071d3c111d02ec89fa0e01bb1a01a6029602ea7a060a2201ca06e2521f76018e02c506c602c1072d0186190b01ce13029102ce0403be2e163e0b02a10f05029229381d0b0fea96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows35_checked : rows35.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows35_ready : ∀ entry ∈ rows35, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows35_checked

private def rows36 : List Entry := decodeRows 32 0x15220e1a060b096a01a6630a52052609160401ca02913a150296560f4a3e01d620110b02a6aa2e0b05260e1a04222137050a193e05075116061313010ce61d1301a10192062e3e0e01a626019122150701ca560d1a018e4a3a0f0a06f6050186160b04252b013990f60401010102bdfa01c206018e0e313a0a1601da260476210705120b050380f20401010110de413a150e066a160a1122040b0b0103ae961606090a0405050112da05060a1a0405050116d2040a09070516060e0513090b0d0d010d7e169e01b2560f0a018659074a26062205072901ce0d3e215b7603c63a079203be07a60de60382041ac6092b056a0f8139ae0501a352160d1b5e0702960e49277d019702e12e5510b21a7a05ea4c2523098f90c602ae0a0e0186043a039106de520192019e048205134101f3063e0901c209a2220a9126052e1605a20d0a821a0bc6052f051d32dfaa060e06c64a090a040807013db6e2040e0906028606010502d5ee7d061a01860d2e0a070e262205de05018e3a5e02ad1603ca0bb302da0b099904b20503a67a01fe044a02e63e052d1d0544d3e6040b110701c5019e0601d62e3702fe0e3a1a22560a15011102fe8a0e0a260192046a4a06050a050503cec205070e33043e0907150f312205260916061a0a0705150511148e05065601ce0406050159e3de01b10a3a1a49221507415e0e16092e0502ce040f01e207760b063e01e107651f170503f3d20401010104dcea0a07110e040b3a06520905051aa60a071a0e043301c202ae053e0603e202ea1356160d2221075219051105a3fe0e06096a040505011db2045e560e220b063a114a0a0b070523ca0401010101c60a06090e04162102aa01860b05056a8d9204160a062e05010504cebe1606110a0405050105cae60913050b060f1607292e0452710a053a1926150e3e150b0b1f8a0404ca0e063a060105069ef2040a16060505010522de

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows36_checked : rows36.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows36_ready : ∀ entry ∈ rows36, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows36_checked

private def rows37 : List Entry := decodeRows 32 0xa375617190e05073a2204018e3e07160b06120b0701d29e040e2107160a0607010709920401010128e7c2190a05162e0e04521a07050b060d070701e38e0a13057a0e0b05076a1a0416264a01923e6102ae01c5372901fe063a110186562249220b130292f6041611070e0a060701070bfa0a3e1a0296060b018e0e094a04018641076a163a140b0702b3a20a130522040e0507213a060b0b010dae0a0e053e063322074a26040b0b011096060a0507090e040707015a05a206091c920412ba0a765e0c05053fe9f3ea0e4a1a01e209d601d63a0a16ce2601912215068a2e5203c6166a06ee5e0186067605073e049a04272b0102e39ba60401010103adffae160e01c23301862201ce070a1a261709062e0f313e1507019202ba040b0281070521170512d9820a07090cf6040b02ba5e02ea27ea064a0513221609a21a0e019e651b051103e0caca0401010114f2c615070e1a0616113705c201920a01a601da07760b0415110119a5ce0a063a2301d90b018e072e1a3d160913050e3101860507224a0456411f051e1705018ce21d76293e0d2e0f8e0a02da2601d92201d6070e27de0616090fa20501ce0286038a1a108e093a0427430104f4ba9205060a52040505011ba9be046a7a3a0501b207c10f1a3709160602aa0e3e5e224901a6050a02e12e4a1e01192189e60401010101b88a050a6a1a0401920186073e0292220e0502da1117067a01c207053a0afa260502ae162e0d1b11561d28052924fbf21a07412e04223a01861501e2310e050a09160613050d01cdde26070a018e0401fe1a06050b050501f9860616090a220e3a1a15070926040b110705110d050aea0d2e090e05260a225216391a0601a61103e7153e4a7a2d04b2088101b20415a201c956068a25190505e6dbfe110a0292272e2202ba4307811a01da0b05ba1301fe0f065e2d3e3a330404fa560702fe2f191601e2028f524a0d1b0e07052302ce2605760938171720a5b202e6060a028604070501278bca040b0907051606523e3709260d1a0e070a224913011301d9c60a049a413a0403de0906220b05052bd89e0401010101f392

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows37_checked : rows37.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows37_ready : ∀ entry ∈ rows37, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows37_checked

private def rows38 : List Entry := decodeRows 32 0x63e2d0a0e1a0d048229370286225e1601c2070901e2041713010bbfd204262e07050b060e0501a30a0c010b3ffe02ea06e21106f60d2e560615260dc1227a0186038905ce0d038e16134a0f019e3307a652216a040296090ff6050b02fe0f139e01a30a09d6018506ca3e07fa04b6233a2701c20e111a0d02ae0901b201da511f3b029dd4ce1d1301a61a01d601e211065e26492201c21f2e01da019d038a0a3705637a0b053a097604164107018e0b3e5205039f510186018504b60e0197052302ba27152b096a0d0b03d14a1d48291d0cb5e20602ea0a01ca050e0381261602ba0904f204120d010f84ba0401010153d60a16050e06221a07213e040b0b0110e6ee040101015dc206220a01a3160e01c11a05070956040f0d01719a04220916050a060e052e290b010b04f601d57f1a0792062f59019e0a2602a12201ca07a60961920d01d60de601920502ae0e03820503de06a25604119209018e051ac608c63e1d52294a02da7a2101d302aa2301d9761507162e0d6a029201da3a512f292dcbd2de045e213e1d3a1907fa6a03e70fd116062e090a0522108e265202c6594a0bae0e1a135623011d01fddcd2062314ae0a111a01921629370502aa52331d09b2118a07ce04263e3a01c20b02ba11c602ea560e170d1b091f052203b130131302b391ea190b05070e059604029201a603d202960a061207070dada60401010102d7a2fe050a01811a6a162901a30e01c2060b054a01e202ea041611010ef6b20405af02c6075e6a063a0e264a160d1a090a051301111288ca019163220a091b06170e6a5e019e3a01ce522b117a042309071d3e018626761329160d1a111f0527131164c60501eb210b01c22e16071526019123050a018602c60d17563a01e204fa0c8201ce0501a64a1a047a029206c6050b0652179e5e01c917019d01fe111f052201d9270e07d63e08a306f60183097f054e291d03c0f2d6051301f90a0d038e164a01e226062201fe1f018e3a03be0e761304b201b201c1331a07090286042e112b01ca3e192e290713c29a0622260a41089202aa160e76053e01fe0b4a2b3a049a0417130117d092040101010183be0401b2394f038e01fb61563a0e0a160d059622061a1501111ab3f6051a01890b564a16070a26490186050601d10f0d3a292201c23e0e6a2e07091b040f1107050b19271d070192fa060a7607090e0407070101b1f2042e1a0e220a0607010707de060a56070901d6044a0e0cea01a61603ca1107070492c1da040f0901ce05160601da0e038e01c93a0d1a110a01b22201d9262e0703e21e01171788b63e131a0b0d2e3901920a019e05c22276060902d32604ee51160e5601863a0501da04810f042525011bf5fe04010101019bb2060a0e02862216040807011f9aba01c50a01861a062e02960e054a220b050771160414110101add6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows38_checked : rows38.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows38_ready : ∀ entry ∈ rows38, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows38_checked

private def rows39 : List Entry := [
  (155610, 155609, 155621, [2, 61, 38903, 51871, 29, 31123, 3, 7, 17, 17291, 5]),
  (3579030, 3578989, 3579071, [151, 8461, 6257, 715801, 29, 155609, 27961, 97, 17, 188369, 1069, 87293, 673, 109, 79, 275309, 596503, 43, 178951, 547, 907, 511289, 173, 239, 162683, 70177, 571, 659, 2, 743, 631, 1193011, 1789517, 5, 101, 11, 1789519, 71, 22369, 229, 596507, 31, 7, 269, 89, 37, 3, 19, 47, 131, 894763, 23, 41, 715811, 13, 397673, 59]),
  (139230, 139201, 139241, [61, 15467, 13, 5, 23201, 107, 17401, 7, 13921, 73, 1289, 17, 47, 9281, 11, 10709, 23203, 23, 6961, 31, 151, 19889, 5801, 5569, 67, 4219, 34807, 29, 2, 37, 19, 46411, 43, 27847, 3, 19891, 6329, 191, 59]),
  (3202290, 3202271, 3202301, [11119, 17, 1601137, 5, 7, 13, 533713, 19, 223, 118603, 139, 457469, 59, 640457, 1031, 3, 263, 227, 2, 73, 800573, 823, 1601147, 131, 29, 65353, 11, 355811, 31]),
  (2645370, 2645359, 2645371, [5, 41, 1322681, 7, 3, 317, 311, 839, 11, 151, 2]),
  (60843510, 60843469, 60843547, [83, 31, 1170067, 12168697, 921871, 23, 1901359, 821, 389, 227, 1690097, 659, 113, 43, 269, 13, 10140583, 163, 121687, 293, 1471, 37, 67, 1361, 30421753, 20281169, 29, 79, 2, 101, 181, 3793, 59, 89, 5070293, 107, 1489, 55871, 23767, 47, 10140587, 53, 2172983, 5, 30421763, 17, 281683, 19, 11, 3, 179, 2645371, 1861, 61, 292517, 233117, 7]),
  (6930, 6917, 6947, [1153, 11, 173, 769, 3461, 7, 577, 277, 3463, 2309, 433, 13, 2, 29, 1733, 2311, 3467, 19, 17, 991, 3469, 257, 347, 631, 3, 53, 31, 5, 23]),
  (159390, 159389, 159403, [2, 19, 17, 13, 79697, 71, 37, 7, 79699, 89, 5, 11, 3]),
  (131670, 131641, 131671, [9403, 14627, 32911, 113, 37, 47, 11, 7, 2633, 13, 23, 173, 65827, 5, 2351, 31, 21943, 11969, 29, 14629, 65831, 2687, 3, 17, 43, 43889, 32917, 353, 2]),
  (3028410, 3028379, 3028423, [199, 29, 101, 137, 79, 23, 6257, 7, 31, 19, 42061, 139, 1514197, 5, 15451, 178141, 47, 275309, 67, 112163, 269, 89, 43, 73, 61, 227, 378551, 557, 2, 59, 26107, 37, 17, 13, 15773, 432631, 1514209, 336491, 53, 11, 3]),
  (117810, 117809, 117811, [2]),
  (2709630, 2709611, 2709643, [8363, 17, 67, 29, 7, 31, 83, 246329, 5, 37, 1354811, 387089, 112901, 53, 1354813, 113, 19, 13, 2, 109, 21169, 903211, 59, 541927, 349, 269, 1354819, 100357, 67741, 11, 3]),
  (2238390, 2238377, 2238391, [373063, 11, 5, 82903, 401, 7, 3, 447677, 31, 746129, 559597, 37, 2]),
  (51482970, 51482939, 51482999, [3677353, 107, 97, 211, 295879, 23, 1170067, 419, 431, 19, 71, 557, 47, 691, 137, 79, 73, 139, 397, 5720329, 41, 61, 13, 10296593, 953, 17160989, 6435371, 157, 2, 31, 563, 17160991, 25741487, 29, 536281, 6217, 25741489, 307, 2574149, 53, 8580497, 389, 37, 3, 25741493, 17, 733, 109, 5, 7, 11, 2238391, 8580499, 197, 12870749, 43, 3677357]),
  (90090, 90089, 90107, [2, 23, 101, 59, 107, 37, 1877, 61, 19, 47, 5, 11, 15017, 13, 7, 3, 45053]),
  (2072070, 2072053, 2072087, [1036027, 5, 163, 159389, 41, 188369, 313, 8527, 60943, 863, 19, 414413, 271, 690689, 518017, 233, 2, 31, 259009, 139, 37, 82883, 172673, 296011, 1036039, 17, 59, 11, 3, 13, 7, 138139, 157]),
  (1711710, 1711687, 1711753, [11, 81509, 171169, 90089, 587, 47, 37, 114113, 7, 353, 285283, 155609, 17117, 43, 855851, 244529, 73, 342341, 23, 570569, 59, 41, 2, 463, 149, 17, 855857, 342343, 67, 181, 239, 63397, 42793, 61, 285287, 131671, 113, 29, 855863, 31, 11887, 19, 5, 3, 38903, 197, 285289, 342347, 13, 89, 122267]),
  (39369330, 39369289, 39369361, [191, 647, 378551, 2549, 6561551, 23, 571, 1874729, 181, 233, 223, 113, 17, 47, 257, 557, 31, 659, 157, 486041, 19684661, 5624189, 151, 1574773, 19684663, 29, 89, 1811, 2, 2315843, 37, 13123111, 67, 827, 383, 5624191, 43, 61, 1968467, 743, 6561557, 59, 6277, 2624623, 19684673, 2011, 3, 19, 5, 7, 11, 463, 53, 7873871, 13, 4374373, 71]),
  (1531530, 1531499, 1531549, [139, 170167, 13, 306301, 255251, 103, 34807, 233, 153151, 293, 89, 90089, 41, 102101, 7, 117809, 255253, 11, 2393, 131, 59, 137, 3, 61261, 765763, 61, 191441, 1109, 2, 43, 382883, 19, 765767, 157, 31907, 331, 373, 379, 73, 37, 47, 117811, 3907, 5, 765773, 17, 29]),
  (35225190, 35225171, 35225209, [326159, 233, 739, 5, 7, 208433, 53, 227, 307, 479, 61, 19, 37, 7045037, 17612593, 11741729, 8806297, 199, 2, 41, 4403149, 3209, 17612597, 7045039, 2935433, 487, 29, 431, 83, 11, 3, 13, 1093, 2348347, 2027, 17, 489239]),
  (29099070, 29099069, 29099101, [2, 23, 454673, 347, 61, 269, 109, 4157011, 107, 3233231, 5, 2645371, 113, 2238391, 89, 1939939, 163, 17, 22453, 19, 2909909, 7, 11, 29, 3, 59, 13, 79, 2078507]),
  (669278610, 669278609, 669278651, [2, 67, 5659, 317, 334639307, 1801, 587, 29, 1777, 1063, 33463931, 101, 9221, 31, 401, 1784743, 334639313, 17, 227, 19, 5, 7, 11, 23, 3, 133855727, 13, 47, 47805617]),
  (450, 449, 457, [3, 11, 113, 151, 227, 5, 2]),
  (10350, 10343, 10357, [431, 2069, 7, 3449, 13, 79, 5, 11, 647, 3, 31, 19, 2]),
  (8550, 8543, 8563, [89, 1709, 4273, 3, 2137, 83, 5, 17, 1069, 2851, 7, 29, 2, 43, 11, 317, 107, 1223, 1427]),
  (196650, 196643, 196657, [7, 67, 98323, 11, 47, 29, 2, 13, 211, 65551, 98327, 5, 3]),
  (7650, 7649, 7669, [2, 1093, 1913, 2551, 43, 1531, 11, 13, 7, 23, 5, 47, 1277, 79, 479, 3, 3833, 17, 71]),
  (175950, 175949, 175961, [3, 251, 1571, 89, 87977, 13, 2, 179, 97, 7, 5]),
  (145350, 145349, 145361, [2, 191, 18169, 13, 11, 7, 3, 137, 72679, 31, 5]),
  (3343050, 3343037, 3343051, [631, 477577, 5, 13, 1671521, 11, 3, 668609, 7, 1114349, 417881, 647, 2]),
  (5850, 5849, 5851, [2]),
  (134550, 134513, 134581, [67261, 14947, 199, 5381, 3203, 5849, 1051, 44843, 11, 4639, 37, 19219, 137, 8969, 67, 79, 17, 73, 31, 151, 67271, 83, 2803, 71, 67273, 43, 33637, 157, 2, 197, 139, 44851, 1373, 1583, 11213, 239, 3541, 14951, 29, 47, 41, 13, 33641, 8971, 61, 53, 7, 3637, 13457, 1447, 1979, 23, 3, 5, 647, 19, 67289])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows39_checked : rows39.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows39_ready : ∀ entry ∈ rows39, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows39_checked

private def rows40 : List Entry := decodeRows 32 0x291307ce0e01c101e2050652220426110701920b1902ba16370a1a0b0b39be9a0a4a050e060b0516113e040b0b0102bff6040101010b94a78602810e152601d916560a714a018607e629131a02fe0676050701e22e041d17013e8cea02863e29160503f60604f2050705de7a045605c108f61a0b038a0f0513520bea03d2260e0a02aa2206e12a0d134b96a20401010103a2ae01e21f0e01b216019201a156221a193e0501fe11170405b64a07079a0b063a048e07970a24110b5482a6063e5201a302da223a0b05018e1a170401c211072e0b1901a6057a161b0d6a0e0a05220d1103d3ca2901a6050e31562207766a041b048126160b06019e3a375101d60d231a0a0501e202a1230b1304b682043a0a1a050e190b2607212e065e09071622310f051329560d190d0d18ce0406de09073e0a0608010701e3fa9dd6060a2e02aa05ea0e0409070109f4cf9a0e07ce057a094a046a560706ee261902c61d370a52018e019201d60601b2221281038201c207162e01e5331a13052e071f0bffd992042e07d605c20e0a0609010742e2be0502da1a22062e1603ca018e263e0c8a050a139e02ce4a170e374552190b01e202a73a0296042643010db4aef60406a20e02ae050a060901074acffa018e019e3e048226038a560e01fe0db601a60b01ca073903be0404ee2104e6050a3a7a051302c602ba0622091f07e63f08f60f5e09d6162e01c26a1a13053e111d5aaaf20e56527602aa02fe050a091b01cd1651131d02963e7a2e26413a0403ca0901b20522064a6a3729170d1a211f4d2d171103f6de06160a130556520e01b201865e04ca04078201da0701d67a31190d0711c4bdae167a0a26062202da1f210f0d02fe2901a302ce3a0e02860507038a6a04018e0281075e2e1a25170761cb820501a60933038e2e1603e24a7a01d922350601e201ca02c603f60a131d0daa01c1049a261a09630401921107520b0e2f1f077690da06160a01a33a2e190b1d07018626041a01da0e050b61160d070591b606160a01e256018e190b01c5072102ce043e1a0e01a601b2038204f26a1302993a04b2230d0d018483ce060a3e01d60e02c60409070105dee201c21301a601fb0d2e16070a0f491a2206563e0e01f3293705520381473a07090482044a260292050b6a2a290706f9ba040e0922050a0607010726d6060a0e070908f20408070114dcc8c2045603c616050e063e2e5e0a0c010b73aa8e7a4a1a3a6a1601997615630191223e0a0903f60603d2148103e70501c2190e0fea26029217045202ae01ca01e20b612f1f07018bcdf604e622520a111a0292019e295603be049e060b05072e17040f3e07260b1904aa0e3a1623130b0688fa047a41073e0b06230e4a019e05ce0d3a560a0504aa522602ae0703892e2204ca1a07be1624011f019c84a205161a330601d60907152603820f3e1f092201c201b20e2e053a760a02aa018621520423250106e4ae

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows40_checked : rows40.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows40_ready : ∀ entry ∈ rows40, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows40_checked

private def rows41 : List Entry := decodeRows 32 0x5371a01ce04265622766a490f050701ca160d01d6395b523a313e0a0e590186060b21071d2525057e92040e050a16260607070105be01ca3e0407211a060a090e019e0d070518be8e0401d60a07050e06162e1a110c010b0188a204630507095206560e3e0a16190d070701a4fa040e090a0516060701070796040e22065e05010501b8ae0a0e091a063304161d0905050882043a0e0a09162e223e06050b070509da04070e0a060505013621be131a1c92019e01921606152701d92303d20a048e520a8216be58b601ce01b20f3a018603b8ae3e0905c20406b6a605b627b2050b5e06de563701a116e60d1b394a762203822602962b592e0d12ba0d816a0e54352f0cbbd7cfda590e0a2608f622038205b605ea1b5e06e205815604aa7616b22e02ba0596110192043a01a652050b01c20f051329069a3e04b2068a06052326e901b2018e2b16019e109e331a134a48171f45b0aab60401b28e37fe02ae16ce038e2a966a3e3729160d1a0e0a2622061a011353fdeffe1d136902ba0d0f8e160e15764a225d0a07815e0603822903e708920f315607e63a523e0401b221049e2611aa06c62e0513511701ce1b07d67a018e04c30dc101861505c2019e01920d01fb1a049a01c5501d2503d3b1b2041dda018e56051ca6190f31da130a04f20608ba393a7a15ae03b126150e162e028601fb1a4a5e2701295deec8ba04010101048aafd675029603891b7a2251048e2603be193e04aa0708f25e0403e20904b602ce03d20604ee05762916038e3a01e10a564a01d952049e0e01b12e08e6331a131d3e111f04f8ac9e04235e6a050b1903ca0501865116061a0e0a0526221501131bbf9201b21a8a763a2fd22e1606152609d2222ab20a0e019201ca1708e61a038e04ca563e05076a5204271f017adfadc20404b201861a764a060e053a0a162e0f010d05ab8d8e03b123051f0e523a160a812602ba05af1901da050702e6028604018e0db63e051a6101924a01a30a560d0186710604b22207a933131306baf4f606160a37050e1a0b05fe2e095e040e0d0123f9fa041a02c66a0508da193e05135116065e0e0a05130111079c99a2040101012897ae043a3e03a6050b610e0501920a16060f010d30d29604010101028eda01fe131a01b240fa2e01922b3e2604c1233fa206391b165602ea02da5e08f21901ca02ce7a4a16be0416e60906ca05019e33d60f0292130a3f0d1b0ac21f018e222dc927150e0b9e069a0d15a2691cee03f652291d019187fbce2901ca050f760b04b607091604069a01ce02e65202ae19563a07a60a6a0d1a03c6064a223e2604ee0e092a0b1706a7a6e20a6a050e0601924a01ce263a040d0b0107d1a1ba1d01ce1a330602c6049a2b5601c21622050a2e1b0d048e261301b20e194a050702da038204251f012abed60404f216da523a0aa6060e01c2160a0f010b08c49dee040101012fbec2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows41_checked : rows41.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows41_ready : ∀ entry ∈ rows41, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows41_checked

private def rows42 : List Entry := decodeRows 32 0x401010106f2fe0506090b042221070a09050526b2062e110e35260a2208f606f601e1330d10b2520186151a1601da3e1f7601e20420190101abb2e252071a0b0401a60286070a16310e05062e1b0d13050d07b9ee041a1606050501050982d6040a16061a050105329a056a0a3e1603d2090602ae0e311a15227a17040b3a07051711050a8ac20506211604560a074a090505388e0506110a0405050143f6041a11061605010502fa040eae05c206028610b6191d9e0a7f06f63a0d1a4a6a018e222d81267a39ae160e0d2201191badb1d2060b9e0a018604814a040e03de3a050f070501989dfe15371a5e01d62e16075208ba0a01c2057a09018306c601f3214a018d26193e3a1f6a0f04019e01da0701fe0ff60ac10b01ca13038201a6060e5603de0522493f1f1301b8a4a606222601d6111a0d0a2e3a526a03e1561d074a760403f67a0e1502aa191d13070881ca0601e20e22090a0408070101cdfbb2042e560601da0f313a0a1309160e1a6a019e0513011108fa9e05070a1a0e162206055e260f15019202aa01c2040b396a051811050aebc6040e0a06220501053caa0d1a0aaa04f7056a5603f60a01ce05ce1daa04038e02ae0715ba0186063e04e613068a160e250d0d028dab9a3e2e018604ee0d0b1602ce4a260422038a2b0904e601e2170281130e04f2761a560a3a0f062525010bdaf61a07260b040f3e0703f54a31049e6a0a09160d018e01a10602ae22490b01a6038e0e2e3d048e095e052905250e96be042e21060e0501054ef201d6060a3a040605010febfa040a0e07053a06070107589606019e050a0e1a1626293a050f310b054a09220414070d6ade0407090a0605050104d2062e01d60292052601e20a0507091a3d5619fe5e2d02e619018e050e5152043a09161d02ea6126190702bea7b6063a0a0709038a0401ca0e16050d07050debba316a018e0a0e170401a65e070501e2063326131614070b10e0b25e06410a040505015d9e0a1602ba073e0e040296049e04ca155e064a02c6226a16070b12dcd604010101689a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows42_checked : rows42.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows42_ready : ∀ entry ∈ rows42, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows42_checked

private def rows43 : List Entry := decodeRows 32 0x3a01864a22090e045211018e02ea330601b2051301a16a161a01890a051d071104f6da0416090e050b063e22130a0b010b1bb6040f5907053306760e56295e01da0292110a3a224926019e1a01e12e160b0901a35222011f7ab6c6044a16521d01d6063a761301da0f0d17090a05220e1a1507018e1a011705a9aa4a37090a0d2e01867a153a06223e1f21270d0f291316018e6a521d1a0903820403ca410e055626271f0706b8e2041a3e16050a0607010723ee040101010799e63e0e114a0d6a29131d17611a223a090f042e11071652065e35130a1b110b288a040e0181073a0a0608010730c204010101028e08f61c9202e66a0409b2038a12ba01c0ee52060eae138e7609165e5605c20765227a26050a01b12e4a58fa1a02920e2f051d01bfbddbbe049e049a0909820402ea520705fe07ce190e05131116061b03de01ce06e22204c126053a0a5601c23e1a2e1d2c051d08a9d1f23e0609ae0b043a11070a0a05050a89fe8a060cba162b0502ea019122053e4a1a0a0296019e13050e01923a048e02ba512e0405ba261f6a261905388b86043e090a7602da060f155e05de1602ea1a0e27ea051501110ba1dfde043321070523062e051311160d1a0e07154a0981263a0a221801173ed7d20e01a369038a05c2260de6019205230a3a0501a602aa1a01da1701861303f501c27610da4d1f5e52047a5107054a04f2470501d64117061b03892201e203be3e019e056a162e05fe05ce56028f1d4e1d1f4bf0ea02ae063a260402fe09560a0b050503a6a60a0fa2049a1b0d2e160e248a2606223db2038a05ce3e1a01e207d6108e7a1daa1906e202aa3a114a045629076a2d25050eddaeb60d0a3e1a0aa60e062e0552018e0b040f0d0151fcba0617095603e20e3101920482071a0292045e210a03c6267a63153a11160d0b3e01b202c62211d2270d13639db20401865207761b062e051309160d3a0e070a221a14011304a89e1a070e02ea0d16410a053a6a566506111092042204fa0192051911056ef3d60a3701b91b0d3a1606052602e93e0507220b1a01f30913150f01c152052e09038e0476019e6705038a03c60e01fe018621563d331d0d04e99a65070e01ca06160913221a0a7605018e093e0413110105eb920401010120be1d0bb31a06de062e3a3e0296264a225e7a0e01e216099602920a02da52188102ba0bde01b20904aa040b1115a2052e2b0511b493fa0e370996049e01fe166a06052605d12201d65e391a01855203823e0a038a3a0ae64a0197038e04f204291d0160f0961622049e0703891a02e60b1152050e0605c27a028601c226044a09070a5603be01a63a5b0925130b75a2de0622050703c11a0a3a09134a0e7626050729029604151301058cd2040186520a05f602fe060e1516210e010b018388da150701b1019204018e22070501b2060f0516090b0d56713a6504aa49262d0a41049a5e3e1a370e27051d05d9b6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows43_checked : rows43.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows43_ready : ∀ entry ∈ rows43, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows43_checked

private def rows44 : List Entry := decodeRows 32 0x401010122bef604019e4a26018e22060e051301a1520d1a390a05561616011301bffa0401010106d8fdea1d01a301810b0d02ae090e0a267a220506393e0d01ce1a3a160f1933057602925604221f0125a1a6064a0a02ba1a0e190b02ae04f2211604100d012d8dae2913050f060b05073a1604260281070501fb190e05560a170b0b01fb8203e50a0e018e1a767a1302960f6116053e095e041b220707ee33060f019202c63a21110b32b4ca0402aa5e071a56060e3a130a0c010b0298c65113050e194a0556163a0422090701ce0b31633e060a1a0d180b0d02d3ce0a131a0e060b0507163e040b0b010ee201da01921a5e0d2f7a02ae152706234c8e0a521b0d08b73e03de0514ce06a20b4a567601fe0402ce11119275ba0eae1907e605018e0e01ce0d02fe091ac6019e2208c62602860cd6162e5510b63a01e202ba52251d0188e2f89a0417aa01925e050e617a05a23e0a019e0601da113a2e2249261507fa16766a0b1a0bb302aa25011d05f995f604379a0e260ffa0a060901070799b5be045221029204e603f601a63e0e03d27a17061a090a0522562e6507161c01172887f2040f2207520b0601920e1301a11602fe1a3e0a051401110885e8fa0408e609077a2e060186051356160d01925e0197056a0e2601da06ee08922201ce0a1a01ca4a26011d2ce396450192091b01b20e02aa019e3a4a5601c20292074102ae0423090dbe3e3302c601da26130a165e1a2106050f222d11133699de0401010102add20402fe3a7a0e0a060801070ac2d88206173a13525e190e01a60286210ee60401da392e01860b3102ae03c67f6a4a01ca019e0d810a1d224926150716567a02da01b91a04ca360d1f3ac6ce01fe2201da0a526a4a16260e051a063304ee049a01b201d60419130146f0b603810b0507690f043a1107052e062756018e01a1165e0f09019705220191520a073e01da1a0b260e5d29071d038aba01e26a01890b0d2e16070a2611b91b050e2101ce0d1701c907e61d7a523a350709019e0408f24101b24a0b01a908f6221a018e17038e3e0906053a25114f9be2040192090e01b24a062205130a160d0f010d03b8ee0401a609070e266102ce4a1301c9160d02c61106053e03f95e151a01c22e01e50a5603e70525011d0495d604010101179a0391130afa0186195209ca01d67a630401ce5e4a04fa3a06109e050cea2922ca01a61a01ca0a3e2203ca260e07112e038e02ea1608ef02c6380b1d0cb7c58e04019e018e2b1601ca196a05ce01ce0a07d60d4a2e06052202a1261501da02ae01860e0b1a038e052801294599a20402da26070e0a0608010753e1fa0401010103d296040ed20e0706ee0296019e0ca616060a2302ae1b4104ca059656029226653e01da2e0d5e1a372227011d5dcfae060a05160922040e028107050b190e0707048982

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows44_checked : rows44.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows44_ready : ∀ entry ∈ rows44, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows44_checked

private def rows45 : List Entry := decodeRows 32 0xa130501ce060e05038a093a040d0b0118d1c2042e52073e16066a0e130a0b010b01898e0a7f0503de02da0b050703c13e041b560a8e4a473101b25e131601a60e6a1a061bfa227a2615019e3a2e0d01fb038905bf05320b1f04e490de291a1d2f310b048e02fe090e04049a21073e4a060296051316049e0d02ce01860a2e22098126018d01927a2b0b171aced2040e1107160a06070107209bea04131a17190b2e0e2676066a0907160a01c1120b0701b3a605373a33042e019e07152622049e350a01a6170d3e0e130502ae03a60b01c21a06c62306520901af1d0b5e6a069a160489018e0d04fa210186453a2b112480fe060a01ca221601e2041a0e01a6052e1910070701c8b2047a11019e260e064a16130a0c010b01f2ca0a131d2f190b05431a0f06260907050b0e222d13291b0d0f111f2e3e4916040721210b170ac64a10ce1a0b0625be590e08f62609962203f60a7604f20d1702e604fa3e01fe58b66a6cc60186029223ba0403e2090702ae09b26102ce3a0286038a01a602965e7112ba09be234b822701c0ee1192162e06b25203be3775ba581d3b07bdb4c9b602e12b049e2601da2276049a561b06162905b6050f03810982052e019e25be043e4a0725e202ea1917aa056a5217018e089201921f05233a270a0e0ca601c21d9607ce1a01a31d47172929d099ba1d06de1a0b062e160e3e4a49223ee60a029601c20d13fa09ae329214860f313301b2520906c604272b0132b1f6b202a12201fe0a0e1a061603912604fa0f192e0556018601ca041913010298b79e1d7a1a0b062e162b222605fe02c637b60a0e520186038a3ec113050f4a0b0792675e01d604251d0138a8ded60401010102b9b69a069a060e1a4a160a02960502ae31520aca3e02866a04563a03d2057a192201a613039117049e1b391f019e0186262e111302fbb4920401010110bfbe0d175113350f08e64a0501bb01ce04f2045e03be02ba051a3102fe761301c9170ef201ca3a06052207a9260a0e162e520b09373e340d1d49d2e88e04089202da4a12ba0b190e1296130a160611010d0399eea204ee01a3049e01920d1a160e0482018605ba22521f01b2267601f30a130de601d6068102920501da5601c20401fe114f03f65e060f3e01e201a1170d3c1d0d03f092fa06160a02da260e190b7a07111a040e0d0115c996038a0a0e02862216514a03a6019e0610920eae761a520417110104aac2ae0d172913350f06038e05072201ca043a048105c204f21a1901922e13019e165601a60e0a52250d11188e82040101011d97da01ca0a0e018e06161a13050f190b4a3a2e220413110101a2b60401a656019e01c2330601ce038213510a820d1b5e0a019222018626150e03e22e16fe0b1a04ca1628011d5784e3e25e29e31a0ae60d1bee03a60e0a2601a62202ea063e5601920bc6038e09a203f60f19166a07213a04281d0103e4b0ee06226a028604ca1a0d15ba01c20cee050f190a52019201b113fa043e018e03c607fa4a048e02da018601c7293a108e1b261f0523760292160e01812e02965603de01a302ce45133b04caadd6045e01da3a050b190f01c2160a03be01861a0e060522019118011319bf9a1d018e1a0a0d2e110e152601ca04fa03d2064a5e0d02921613220f09ee0b050bce09038a0402aa01fe0aa60ee6018608f60ed20502b35237290b058fabc201fe0e652604c101da0506391a3a01d60a130522190192057a02c62e0416090752018e6a05af01ca1305a92b170b1cbf8e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows45_checked : rows45.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows45_ready : ∀ entry ∈ rows45, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows45_checked

private def rows46 : List Entry := decodeRows 32 0x401d65910f75e0b310f4a13290286019216220a0505de490a9a560e262e06331a01a31d24011d01acbace0a165e0e060b263e0956040b0b0107bfe20401010121bcf5920401921a07160b06049a06de03ca2905de02c63a01e10a052249262e2b115203a601a6596a0e26013501baa6be1d160281330d2e0903f602ae08e606222d04f20e06de0d5201a1130fe20f05de0a057a3e1b04263a56050b10c1630508f603de0bce1a361f0d01e1c2e60401010109e78a0401010101fc86f20d2e0a018e050e060b22163e06b2040f0d010afade041601861a01da22060e049e260a0e010b0da28604130563613e3a2e221a0616115e050b190e05130a150b0b49ea050e018e3301c22e05de02924a263fd202ba050a211a21be1776799a0502e8a2048e01fe01a6070ed202c0ea04019e1df206de6a02ce1902da1d13510192061b3a11925e220bc62775ba07160ae6108e0eae0bf229ae5657252905abeed982060b050e06ca3aee040ae602ae0701c50a068a1307071dddedce060a0e4a01ca3e0408070123ff8bb6060a05070e260407070101c8a7ba0e0a03a61b01e25601a606f30503f63a0b05029619a602ba044a410705ce471904aa3e19f222018e061b019e1f0bde01b202a126523ee6162e0d331a079725b2401135289d8ce2050a02fe04b6061701d601da4a01b2190b2207213e043a01b906a202da08e612b1565202ae29170d1a01a61f04ee01ce0296260e07165e06c62e6908ef053e111f01dfefee01a627051f091a061602c113038201860e02ae0503be019210ce040f2604ee05226106c603de04e629170d56520a0afa301311028f80d604018e7603ca0e0a060901070be49a01b2160a01860e01e2060b0504ca1a0f04110d0134cdb88a591a01a626062201b20286560d8e0d1601a1132e07a6038a0ee6069a6a7a14d20452090e050a068128170702a4e186060a01860e213a0408070102e2b28e060a0526094a040707010fb4a204010101038c8aea060b018e02c61a04b6040e0907050a01c1110707119ca6190b050482210e041a01ce22050a060f070714ecae043e3a0e1a0a0607010774820401920e0702e60a060901073e95d9c6178104ca0a26062203ca1f11160d763e3a0503d20e0b01da075901a6042e02ce5601d6019e03c61b8a02ba01c7018e2f170b02d9feaa0a260e4a060b7616090f040b0b0103a2e9e20622050a161a0d63511303e2262e0b0e433a7a04141301129aee5e0a091a0d09b24a130bf206ca060b1607115604018e097a220ed201c103e20bc6130e23110b03d48ce60401010114ad8a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows46_checked : rows46.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows46_ready : ∀ entry ∈ rows46, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows46_checked

private def rows47 : List Entry := decodeRows 32 0x416050e1a0a0607050309ac04070a0e0605010534040a01a656614a15130e7a0d1a5e07050f16223e263a0b062e69131517311e012101e894060a0507040505010a8c060a2207160e040703050c9c0406090303014404220a06260505010dd4040e0906050503034c060a0507090e040705035c040101010401a601ce01d11ba601b22f06f62b6cc6260622050a0ed202d303b8ae7602923e0502c0ea1923ba0505c22108a7ce0401da5206b6a6019203e205b6019e4a27b2293a0d1b1df21f2586235e2702ae0e162e5609b21a01a36a581f3b25b386ef8e047a413a01fe3e060ae62e524a5e0d09ca02ae0a562201c22625e20e1606b20d02ea1a370add26012501d090ffa22601d61a01fb28fa2e160e0a0192492202c60601ca760d11ba2907ee01d2f63e608106c63a077a560429250101fbf9cffa0401da7601b202860b060f5e049e2916261a0e0a052206c61801130afa9496040101010299cbd9ae040101010c9f8f821d048e1a1083062e160e0aca3b4903c604823e0192099604aa170286130510ce08f20a19aa5e1d9e29c604019e02fe03e205561963338e04b63a01d602ce1b2603d25201ca22018e1504ee07c907920d7a0d81761d552f1d0ee984da160e05a20ee6029201e20cea06221b0d56521302960f260b0b8a073e4a040792096702ea0b5e018e2e6a29170d1a761f09827a4903c60a03ca05ba3b171752bdb61d1a414a038e2e16061526562221a60a0e03ca0d1701ce130295ee636a04f20189e652111b04261d0102f09e88c6069a038e0901fb0d01b24a0e15a226492205067a02ba56170a130514d206f60b35073a01d60409ca1104b2050892018652051a02da0192762e3908d701ca2301912712ba018e164725171081a7aa492205060e4a0d160a134d3a02e601c205028609760403821a018e1eba01fe0db60f24ca3e51260d28130d13b0dee21d01a311330d3a160e0a0cd6062203de1f39029205fe17512e054a191a055e26019e042325016bedee05ea229704e610920d2e160e0eae26019101c22bb27601ca1ac608c6170a224a0f11ba520ac207113a0401a6019206560b02c60f0db26a29170d2ef2069108da1a411f1115d4cbe605060e0fbe0d160a137a04b62e01ca0ec207521a0415110178c68a1d03e73a3e522e160e151a4911c64a0a01e1220d1702da06ca0576060b018e070aa6099604251d010191f6c204276907050b063e05132901f3222e3a0a02ba4a4956260e1601ce0d330901a31a21011f06ac8e3a02da1a165e2e05ce08f20a2649220782060e1b02ce52297a050f4a0b019ae616be06f676043b3e16e60290c601a61901922d06ca5636290b03b397f2ea562b0a277604c301c21f161b04b67a01a1133e01a6193a06a206e21fd6018e045e09069a050b01ce2e05f602e60ca64a52019202ce02ae1aba224926150e038a04aa06331a07a601d649171d12f5f4a6766a1a0cd20d2f03f603cf52029601b2230501923902d34a03a60a01ce05630613fa5603ca2111ba0418ae03d207053e0bae0f0501a6018e1192162603c103c605224953aa07fa0e7a2e0d0ebb3a02ea02aa521f2916f3e4ae04170881072e5e060f261301da3e161a0e0a052202a11601137fbc82046a05a204f24a1606018e04ee520a223a1a0e0aa62d16011119ccd9ca0e01a31a01920d6a090615262206f6057a038906b20d5e02c602ce760f162e05073a23040896090701860a03810f038203be29331d0b018ebbc6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows47_checked : rows47.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows47_ready : ∀ entry ∈ rows47, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows47_checked

private def rows48 : List Entry := decodeRows 32 0x310a6a0704160607050341b4040a0e1605260607030502ec09065201e21626018e22028604aa046a11075e17790f053a210b4a1a0e070a1f19030cd98c0401a605060e06050146d404521a16063e050e0a09010955c405130426061611070a0e1a0b030903dc3a07040b061a1601a30a0e190c03095fcc040e0507110b061a2613152e1622050a09110909049404060e03030105840906050a040501051c1556043e250e11077a6a7904ca0286164a08960d01ca09060a2601ce16be2d2e5e521a23031b0283aeac3126052239560a1a018106050e01b201920501a33e2e045e1601da051c15030ba3b405060e170d02fe0a130501b23152050716029604263a01fe01860b19560503f6511a0d230f0f0dd3a4064a042e26018e0d0a160e050c09034bfc02c50b040e0502ea06560513019e0b0d1601921a0a636a1703110fa0ec051a0a2e040192093a0501a6060e150716110f0154f40476160a050e0607030566e4060a04071605050104bc060e05c207040a02ba09050313f9dc0476050e110b067a16130a1a4a0d09056f840e06040303010186b4040e1613050a0607030505ec0452161a0533065e0e560a0b030901969c0537040b060e1a070a09030706c404060a03010307f40406090303012c3126050a0903ca3e1b16028606c64a060b03d27a56018e040e1a13050b07ee1f150517ca845206160e0d0b09133e6a0401d64a431a0b6d0f113a0a01ce19190f0901839c0401a30a3a06060105019eec05060403030106f4160a043e0605030301b1c4042e1a0e220a0607030507dc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows48_checked : rows48.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows48_ready : ∀ entry ∈ rows48, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows48_checked

private def rows49 : List Entry := decodeRows 32 0x4077a560191333a16090f065e211a260b0e01862d070a76252e091f351d011b2edc0513040e0605030302845602da01860a01c21a0d02ea03911602fe230401e205074a0296060f04e607050b523e0e3722261d010988e4043a6a0601812e251a0a070516310b0e370912090932bc0516040e060503033d8c0506110e04160a071a09070302d404062203010344a405060403030102fc04060503010303cc040609030301142a8205de040b0617e6019e01a311ba3e1902c63a0a119e13fe01fd03de01c9223baa2601c10e162e0902ba1a5e712e032d0e97c4b4061a521604ca01860a0e4a07210b06ee038204132e3e31170f054ef7ec066a050a040505015fc6fc06560437050b01c13a050e0a0c03090493e40407050b0605ea220e01b2048e038216110a1d3e02961601116ae5f405019e04220601fe4a07150f493a019216411a552e2903e74526310e2d01ca09760a01e201c226032504d2ac041a3a16053e06760503e7018101e20d260e0715220191018e520a091c0f0905cfbc0506040303011fa406563a02e6019e2e160ef2112665225e07ee05c201ce01a61a6d3e292b7601e23106ca0fa201c20413fe0a3b520cea09960e49331d09018bd4842501ca0407056a063e050e1a2e761621018e0a13030f06899c0a060403030107acec04060503010328f4040602da040103089bc4060a0507040505012ddc6a37018e3e045e110a0552490f152221260d1a0e130501920619130537ac04060e03030102b40406048202e6160aaa650e09760d4a211a1d5601a622052611473a2e0ca6370a20011b01a5869c060a0507040505010796c4250a0407053e0607030508d7f409062617565215071a2e0d0b1137160f044a053a410a0e17090f30ac01c1160a22040192253a764a050e060f050909dadc040a053e060501053684

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows49_checked : rows49.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows49_ready : ∀ entry ∈ rows49, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows49_checked

private def rows50 : List Entry := decodeRows 32 0x6520413052601da0a220e090c030902c78405070422062e110a050e190b03090e9c090e06e20a065e0516040a09013fbdbc02e107153f190e050a11520d1704072e01ce02ba0b4a2b01b23a066a11131d0b192201c21a01e2163e290d1702e1a4066a090e3e0b311b01ca018e04262501fe160a05631903ca1a37111b0b0d03abd404063a03010312cc7101c201ca0b1a2e018e6306264a07090b04171101eb3a56190f051f03de221603820a0702ea0286313301920e5201863d311f0b03ddfc16060403030114e40406050301031994090e050a0616050704090901018c1d0a4101ce061796040e523a313e01da07391207090a90e7dc02ba1303ca5e060f05018e044a6d09820e0a0513090738b1840401a65601d661029605ea077a4a0604aa01e21a052619220382133a0bde162e0e0a52049a3e26012944a0b40e060403030102fbec060b051a11160a7a02ce3e03e2335e220e13041311014ca49c3a0a113e2563047601ca0186060b0e132211070903a8c409070e0a3102ba3e13040f060c09030481f404060503010316ac111605c208e60e56350a21520602aa04075e08923108961d1a07ce1b0d0963e0cc01da07050a0602e60507040b090104ab94050a110e061a046a5209070305a0840a2b0522190b05377116062e0907050e1a26053a041515011d9c1a01a3050a61019e6a01920401fe060f090305ef8c041a0507090b250f41161576196a0e3e115e224a0a060517150320d4060e56262116044a3913220b317a052b0a11110127c4041a0a07050e060b0507090b030901dc3e07050a0601867607040a090175f294060292040e038e019e3133162e3902860a11030b05908c160e0404aa067601c20a6a0b0307069a9c04135e0e2e0a05070916060b010b22c40416050f048e3e050709520601ce01b11a560b190f019e260a5e252e0e1f223a3121011d06f7d40e7a04160605030326cc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows50_checked : rows50.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows50_ready : ∀ entry ∈ rows50, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows50_checked

private def rows51 : List Entry := decodeRows 32 0x1d93e0576110f04170913260b062305071a3a02ae0f4a0a0502ce5e018e0e52018116225601f92b01862a111301e9cc0406160301030a940616050a110e0d6a04071a0b09032dabf43e060403030101fcac047a0a0601e206030302b1bc04070516061a2e0e0a0909010da40401da0389221a0b01913a050e0a01b20d4a21061d1b16170b0902d5b40a131a0e060b0507163e040b010b0eec0907050b040e05060a160d0b090311fc04060e0301036410ce01838a0437e6052f9e3e3305309f5603e20617111a5217e6079e220526019e3a162e07820a357a0e2a035346f5d6840507047606050303038ad79c06de018e04059607be01b2310b050e0901860606ee411a560b49225207039101d6162e3a0a4a26031b03dde2ec0601d6261f094a160f018607052201e20b2e1a0281170a3e090e02ce563a03a605f65204241d0114e2f47a06040303010495fdc4066a0401ce56060303179bdc2207045e060292110a050e190c03091c8dac0407054a060a050e09090109019cb46a01e205962e2d0e0a260eda221a06ca0602967a160fa202ce01fe02aa5601c20bba02da04e609ee044a052b1b0305baa49401922e041a060603031eae8c04064a03010324e09c1a13045e0605030301ccc405070422060503032989d401d94a050a3e1a0d3a04130522060b050e018e13090901e4cc01b206040403010294dc0d2e0426053a060a1a0e090b03090c84350a162e0601860cc126052201da0b9e761a1156049d01e2090e3a0b6101a603e51304231b0106b99f8c0606f6043a522e4a0b02da0e04b2160a10030b23f0d4090e260a0616054a0406ee0d0c09032bb7c404063e03010301f1dc060ae6040bb308c608030330c5cc05070402ae06018e21019776165602ea152e3a1b0e3e09522d220a0f4a076a0b1a01da7124031f028e94

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows51_checked : rows51.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows51_ready : ∀ entry ∈ rows51, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows51_checked

private def rows52 : List Entry := decodeRows 32 0x64a160e03ca0a2204ee0507040d0b010ce39404260a3705160622050e090b0309478c7103d2251a018e2e05630626078222165e0e4a3e7a153a02e66a03a60a21069a0d019204048e03e2281f0302bdb3ac0506040303010de6b4490e01d6061102fe04760a3e050d090310daa41607040192060603035cfc04761d01d61102e60607fa3e02a7050382611b56520e172202aa111f0501b23a01e21a07019e07e6550286093705260a4a05165e01fb2537111b12d5ec190e050a116a065e04167a0b090367f401a6130422060603037de404070522060a050e0909010905bc02c12616aa220e01ce3a1a028616060f09073e179604f203ca03a607041ef629ae019e4a0a0526150732d486cc062712822202e64703de018641161513fa0e3e5d0a110ca603f60f040792056a524a05ce019e0912ba049d09ae3a1a02ce0982192e0526108e3915150299f5945e070e0a06038e01fe26040f0d0d090302d5a2840413038a04b6060a0507090b01090eeb9c0407455217d10b3a0286019208ba060e028101eb050b7a03c61d225101da162e090a1a3e01ca26012902fdb58c053a042e0601c2210a220a030710cad40406050301031489c4050e04019e0622110a1d0a03076fdc04b607050a0609ca0537041da20e0e090303f2e2fc0e0a2e1a2501860406760a070315d7e451131a2201920e01da04ee41160605fe3904e601a60a3126057f043a01c25e216a3e2215071aa094042e050e060a1a3e0909010901928c050a0e049a01e201ce041305563101fe05072208da0601b203a102c63e0b520f05267a03d2162e391a02aa7604c12e07271dabbc0e060403030101a3a404370e52220b0507090f0a263a075e0183060286056a019e23162e018e01970501fe1a23012701c5d404070a0e0605030308cc0cf60a0e4a065e040702ba07ce3a0b05131612070904cdbae43a2605220e0b161a112e3d03be01e207050292067601b2070409ae5e01a601920a018e23150719d0bc04060e0301031f838c09070e0b01912e566a04160626210a0510090701acd401da6a040b3103de0506b20a0e060e090322d6a4043e160a02810e06221a076a0c090301c0fc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows52_checked : rows52.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows52_ready : ∀ entry ∈ rows52, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows52_checked

private def rows53 : List Entry := decodeRows 32 0x11260a4a042216060e0905051c84040a0e0611050105019c0e0765760403de3a0a1601c2061a29561d11050b05b8bc040a1a071663066a0907050b0e0d010d1ea405070a4a3a0e1106051a040b0b0124d404161a13050b060e05070a0b070501cc0a072d0e01910b4a221a76043a5216560b06630507513e6d18110728fc0401010101e4040a0506210501050294040101010c09ae05de018e2e0603ca03c62605ba2201860b03a61a52160a4a01da0e0501838a315601ce01ca0401a60d0192038237e66a1ef607fa361b0902e2ccae947106de0603820186168201ca0ca60a2e7a2202da0b0e1a1104d3152ad61963051f08f63b4a0e9e04070501d608d1760507920903c63d02fe08813e1d0b0192230526516a16189a01b203c33a2f524e5d2f0fb5b48c0e458e1a3a092e06038e01a102924a22560b01fe03c63e160a5e092605018e01c13b8601d6130421820d2a1d0312d4ee9c01da0f05524a01926d2e0403ca052603810b049a7f093a0a1605b61a0e0b492256038201b204b6060292090ac73501fe12b132092f67eec43e13c21a330ffa2e019e76062602aa01923a0b0e048241167a6a490f01ca0a049a2201c20cea045e050186610b4a2b03de312b0914edf3d4060b1d1a3e160a22520e056a6101e25e0704121101748acc0407d676019e060a050e090b0109018cc2dc057a043e06038e221f05019e2601ca1516111b554a0286019202c6520a0e2d0701fe331a2e7126031f068e841a3ce2047a2505b6410a051da21903be151618de560e0b038a225226060f03e22e6913fe0d767127032b1ba3b4e41116019207ce060e0cee0a01814a038e52043e3a140d030197e6bc26060403030101b7e18c0d33018e05bf03e57601f101b201862201b90b0e5241430401da190f3a5b11019e0d03be0a07051b01ca5e052e562606019211131d0b1a233e07058163163b0905ba05431b1b07fed422160a0a9a060e03f61f11018e02c50482043a05140d0301cdb0a4019e0e02fe0a062e1a07040b090108f6fc041a019206b2060a050e090b01090ae7cc0506040303013c94063a041605050303209e9bbc0e3e350a3a02aa0d1651260522190b01b21a2101ce0604822e2b0fbe06f63105de01ca370402fe07a6292f0301b3b3a4040702ea3a0606ee018e0e2602860a0f010b01d995d4062e02c1130522190a561a01a6028602fe018e090e01ce0b1601860513041e170109b8cc019e070402920612826a11860563192208c605fe21160e0b09823a05260a0f052e5901921a01ca5228031f01f2dbfc038201861a33018907056304263e1302960b065e01ca071501f301d922050a11560d4a0e133a5201c102ae02922b092e01e201a611166a018e193a21110ac6e4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows53_checked : rows53.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows53_ready : ∀ entry ∈ rows53, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows53_checked

private def rows54 : List Entry := decodeRows 32 0x40a3a065605010501c49c0401010108c4040a07fa0641060105268ba45201a60a0e0d166a060556041a150711100b0501d3fc062e050e019e760d223e371d3a4a0b055e561a0a01d62107160b041b19010280cc040101010b940416050a3e22060e01c91a760c010b029ee4040a0537114a060e092e1a0b160d010d0cbc040101010f8c1106050a04050501543e06a20a76192e5e06ab112601b22229049a051a0e1605070952060f3a5607a64a04221d01068a8b84040e06de06019e07010521ea9c060ae60a134a0e040b050296110d070528f9ec043e0a062105010501e3f4040101012de2c441060e0a0405050101fedc110a0e0192492e160701810f0d6a0952261a044a0507018e33220f2176153a067a1d5b113e0d261f0702b4ac0a130522040e0507213a060b05070db40616520ef27a3a05c2038211130e1a04019e050a02ce3e02ba190d073bed94527a050f040b0537019201b2065e091a050a4a0f01ca0729220d260e5b16566a20051902cd8c040e0a061105010503939c061a110e050a0407070111c411060501a6044a02ae1a0a0b050503c2d404160507220b0d0f213e151a062e0e0a11110d0513cc040a4a13110f061a090722160e0d010d17dc1106050e04050501018404fa4a0a170e2e051f412603d222297a03e51a563e1d018e0903be0601a601e2165e02ae04251d0146de8c018e37110e0622096a3a1a0a01ca01e201d6560b4a2e11161552041b17010389d47a071d02ea04160503e701810f06018e019e3a050b0e1a050729220d3e4a03c3562e19260a071127052303dcc44106050e04160a071109050514dc0a01fe565e192e1d1341263d17090601ce1a0191520192070e3a16019e2101ca01b20f042423010494cc0e06050a040505011794

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows54_checked : rows54.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows54_ready : ∀ entry ∈ rows54, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows54_checked

private def rows55 : List Entry := decodeRows 32 0x1860a5e1a163a653e390286064a1107050e04131101018c94060a0e3722160426052b1133250d0707068c044a56071103de25049a39163a03d201c17a050609220d260a070e2e01d901c20501ca01b22501251b9aac040101010197b406630a07093e0d1a0e16053a040d0d0101b7a40401010107fc063316070e1a0402ba05373a0a221709071512070b01ccec0a070e3e0d0b1613050f04220507210b0617091a15150b0b08f4040e1a22410a060701070ae4040101013c038e01920a5607e6260186220902ea07a65e06177d07520e2a82079a4105de654e8e043a761f7a02aa02920f01ce17e60501f3019e1a01c503e709018e11ba27209e3e162e494619192ac6cd9c03c101861a0fae07be763e5e1126062209d6130a02c6610892068a1f03c60f06ee3a5103820501920401fb05370181522e6303a601bb018e1601911b06de072903e20d4a210e2d47251701ece7c40622019e070e1a02ae1601ca6a018605af0d01ce110a050aa6041a1301029ed4f40691261a02863e05962d068a018106f601ca2229133a2e01860a050701990f01b56a2156050b044a0501a30391760d0e018e1f03821604c101e2018d01af09230d01c21106f32d01920602fe350701e1501d1f0cbbac062e049a0a4a26038a3a2206e20e1a31160502fe01a60f239501864107050b04018e5e135125190502c0b1dc5e019e0a2e0403e2050602810c05050df784045601d6133e06de067a09225e1603b11a0e018e0a03c65218011310eeb4063a160e5e6a0a2e3e261d1a019117050729220d7a2101b20552041b19015dec713e018e12c60a2e01867f3a2676220901e20e01920191170506ca04ca1a0fa26a028601c2108e5e040b0ae613fe01b25606019e4a01af03be16523b1f0d03a2fc8c4933160e11260a223a1a1d0b0656019e0729636d02ba1101ca05a502c6041e1901129bd403c13a151a192e03e50a02b17a0d2201c901a60e06ee06160507520f3d5e11375626041b75070581281d051686c40d2209131d019e06173a3e094701c2264107152e0401e2055b01d1520d0f01c9075e1701da560e07091a0a3b4a01a6160b193213197adc711f055601d92e160e4126060b02ba131d2209b11701ca04b23a0a251a210702aa03d204241d0118d2cc0616050a090e0d2251130501c2040b01860721130d050189941a02960e0b06160526290f253a110a056a04019e223701a618110501a6843a060533041a05070a090505079c041656062105010503ef92d4050e0192260d2202c6070a1a063a2d019701da520d4a01a1133e0892041605071121170515c3cc040101011a87dc062229161d1a56334a5209630a3e01b113055e0426052e3a0186250e091f051f130b0191841122049a0b047a01da019206a1526d0f0906069a06ee761a0a4a0902960d2603d20e052e1609823507712a05291d90940401010101a28c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows55_checked : rows55.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows55_ready : ∀ entry ∈ rows55, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows55_checked

private def rows56 : List Entry := decodeRows 32 0xa070916250b5e52053e0401a64a3701b1330d0f09263a038e01da02d31d060904e62203e2567f01862e190b1a070e2f0b1d07d58c0a07090e060b11130556046a0522160b6d263a2e65150b0b2ad416e10707be6f192f12ba08ef039101c206e222090a1601ca098109ae01865e090f0d0b019e06523e0401ce0ff60702fe02926d4a590707fa068a3a05c20e5b096a01b22602c12b02862e1a0b0507714f252b01beb8b40404ca05133e1a060e1601ce0a0d010b08a3ec0a1a090e06330281018e02ba01c204165e2601d10b6d0f7a01fe151b0b0b0a82fc0a07090e250b2607054a0416561a410b060f09072e150b0b37e40e56450b492e052b05c2260d4a01da5b01c502da03de3e6522091a160b110382053a046a02c613210a0602ba018902861503be0191351d0d0b99f44a7a0a070963060b21131a2e04019e0507111625220907151b01a63e0e76591f0d113eac041a163a220b060e26070a0b010b4bbc0401010103a40e9e071a472dc92e2d073a260e223e0a019e1bb201c11607a601ce0976064a02c6179603de6a04271d011eb2b794042e3e4a110a0607010701a9938c0402860e01a602ba3356260906151602a11a5e0a392205ea18011301cce19c04018603d207563e0602ba397a65167602d3050a262201da3a01a102da0e52490b1a071124011f08f3c4040f0507210b018601e20e070a16311a05060ec214011101e4ecd40401010109f9cc040101010c85dc042e051301860a06080107438401d608e64a038203f92f03e502fe5127019d2201c25b05079261170e520901da060a0c8202aa01a61bb2040c8a06c6136a019e5e038a69089215160191018607d6089606f605f6552602ce1a562e07ce3e050711542f1d02aba1e4043a0e07110a060701070d81bc0402ae4d6a110e5203a609070a170601a6051f3e223a02fe5126161a190b01c5072122011d0fe08c06226a0a525e1a1615263901ce0d332e3a3e63041b018e07210b0e1b130757d4060a3e0192220f0405f61a01fe414a0e10070711cda40401010161fc060a1a0e05220456050771336d0d070776cc0401010105940602ae1613050f0405ce0cea0703ca0b0e3e52070a15070b02e1d6bc040101010fb0a40401010112ced4060a21072601b20408070167cc3e0a521a06018e01b20716223a0e0281070286560415110114e6fc040e3e16410a0607010773e4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows56_checked : rows56.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows56_ready : ∀ entry ∈ rows56, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows56_checked

private def rows57 : List Entry := decodeRows 32 0x28143044a192e01e2375163260192591f3e1a0e04b615225201da0d0a111305049e0627563a410b16048201892b152f350b05bce4040a7a07055e060f0513112616220e071511070b1ebc01dd063a1b250b04826a1d06de0401e205137a0e1a5e09ee070a0a9a161d0b0d018883dc060a114a1a01da0416050702810b0e0f070705f584063a3e7a01b252041a03be13210b01e2170e074a6a02ea2605a50a01da22161f07130794b40401010127ec063e7601b27102ba2505a2694a157a612205028f095e0e263a1a052e160a05070421011d08809c04520e3701810a060801072cc40d0a111a0401860608070135f4040a2107050f061a0516110b0e0d070702ac02c6071a079a3a2e160e02c1260602ce01a605de03de0b8a03c61703f50701908a6a10ce4e8e099601838a04fa01c204524a37e64b820a0d0f092f9e76173e049a018e019704b6220d277a0190db2d2f5602aa3503e208c6581d2501d4e1828c01e1561a3a197a160e039126019e222e0a0add1b065e150701e20f0d019201da1305b6018604261f0109a085d40e261a01ce492e162b511192062214ce0a09b21b6117150703820f06de0aa611018e32923e04261d010b99a8c4160e01a12e02ce22090a1d1a3a171503a65e0f063341522602ea041b17013ea8dc6a0a05a202e60601f31507090f7a3305fe04ee0502ce0401da3a0702ae226d633e565e4a03be02d31d5b0925e20a8e2603910e162e05ba0b1a0701e13c112f0cc1f8cc0e01a61a0b4902c616108b0a2601b2048e09064a5201c101f33a07090f252e01866a223e04251f0145d394040192055e265602c50f5202920a2231761d5b038a05a20d0e963e06162e4906de1a070e24011f54a8842e0a01c51b31161507090f06524107762304260513110b0d0e094a656a02961a1d1f2201c20d26111303d59c0c8202ce056a01fe2e160e0286260622090a01a63a0bba3e108e1a091bb204e65e018109ee050b8a04049a054a01d1330d0c8a0192070ae601ce018e3c250d10aeecbc0404b6051a410b253a09070a04ca063e01c55b69220d262e0e160bde5202aa0507712201255b8aa4045201e213211a060e01a6070a1603b110010d6ea0d40401010104e5cc06160a070ad6630d03d20281134a02e6041a03c622560b250e5e07156a611e0d0d7b9cfc0616151a220e2501c2113a0552047a053703a6330d0f09670a019e2e1c0d0d05ade4047605073a019e255601ca01d60a160602ea0e028f0916011106be94043e0526111a0d0f093a0a1606220e1f09110111248c0401010113abdda4560e06a12606a222019e062e1a3101e20a0705c20f16089201a606f609a25e042017016bd1fc04261606ee760b060e09070a0c010b0182a6cc0401ca16132126060e09070a0c010b05d594049a07090e063301ca0ae60516044a22118602da7a08c60f09070a1b0b0b0191d0e40e071a0b1917750601a1260d3f091f1d2e1604c301a6074a0f0d0b01811305170403c60502ae110b223a09018e0a5e61019e3e03c309361d1106aabc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows57_checked : rows57.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows57_ready : ∀ entry ∈ rows57, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows57_checked

private def rows58 : List Entry := decodeRows 32 0x404ca050711222526019e160a02ea061b56028f09028603c601c206f10e762e01d601fb1a5e03c128012926a9bc7a0735330601b24d0e0a223a76095b1d1a613e1507095e4a561126162e041e1d0101d5a40a069a0906de253e1601924a018e0401b23a1a02aa01ce060e09070ff61d0b0b07b89a84714f03e5561976050e0a2606222e161a049e01913e3a07018601da0d0b5213051b04221d0129b39c04010101328eec0e0705331a02966a06262f0d22091f1d018e3e521507019e0f164a11130527043a3501922e766d0f09075601b23101fe1d0a592301e53f02c12b053b1d170296f402a14a151a590f063a115201fe04aa04018605160d816a220e0902aa0a1d0d0b3881c40422051611019e7a0e09070a01e2060f010d02b7dc0a071a0e060b21370516040b0b0102f9ac0a26220e060b11070516040b0b0110b402fe2b01864a192e16130a263e2209060188921a04f25203de03ca14b620d20e6a3fd213799a01d6044ae6051ef60bc60b29ae332b070197fc93e41601bb01a127062201fe018e01921b31170a0ca619925603f60b04fa2b02aa0bde047a05079205ba2e0d3a096a3e0e521b13fe4a01a604c305ce2651019e03e501b21902df1a12ba01864a171d06cddfbc11071a1393062e2613523a0e2205ce0a3e4a019e1609b2038e06b202da01fe0b01e103d27a01da04281f0107ffe68c045e05c237260a060801072cc1d40427ee19f213410a0601a616be5215160e1a051f0915011108f89fa40e5206f62601920bc60189063e1b01911705e5075605de0d0b038e3a01da0f042302ae018b02960b01fd03a60901c21517611a01fe76093f22270a071605c201d9332e4a4145172531dffc060a01a607056a040e04e6223a0b0d0f07073c9ccc0401010102cf9403be0702ea03e204b62e16130c82260d22090a051d9e0606de01a609ca029602ba0d1bb25201a301863a043e051da2210c8a01fd15a2090706c601e2310f0a825b0901c24a270e072d2f56019e051a03f651251d0bd8a8f4040101014187ac0622038e0a03e23e0191160e2602c6019e0d0b018102fb1a4a041a13014ee0bc0401010103b6a402da6703de01a605892e2d073e260d0ae6690a050e9e061722049a018604ee01e20e1101ce055e0401c21d37038205f60d5204b2561a160191392b0d5882b4041a2e07220b06018e0e070a1601c10f010d03e9ec311615070e1a2522028107056304018e029201a36a56063a095215173e4a260a7a210d1104d0fc0401010119e410ce3e1a02ae01c22e06ee070a260cf62201925b0506de0608f615160910da08e647215e055204560e1303f105ce02ba301d070de8b0ac040f1609ae02860b060ae60e01a60a0f010b4cf1b401810aaa1a02ea492e1d2601861606226a0a76526103ca01da560e3a02c50b11074d02e604251f015d89a40402ce050e110a060801070485fc02c6071a0e01da2e01a66a0a812604079a03c61f5e1b01910f0a03de09160d5601e106b2052206272b016882ec0401010104c2f4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows58_checked : rows58.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows58_ready : ∀ entry ∈ rows58, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows58_checked

private def rows59 : List Entry := decodeRows 32 0x401b2214a0e0b065e0522513a163e090a2612070b548c05130426061611070a0e1a0b0b0103d4061a01ca760501b204160e03de0a0e070510a9b42107153a040e050a1176060b05075aec0a06050e04333e07110905056dfc041a0a062605010504e4040101017af4041a21070e0a0607070105ac0401010106bc060a050704050105240e4a1a4e8e062e167f0a260d22019e01838a799a02ea019129de04fa560a8201d601ce01c23a01ca3e018e042c1d0108a7e58abc0e2ad61a0192493f2d02a701da270d22090a02aa198e08f61605b601af5e0bde06018616b20e9e05960183fe0402c6521301c20b0d7a3e01d66a20e62e1b1d76109e230d263a079202e64a25172ea09ca404018602ae21822a960b250f09071517061b1d0a09220d1af64a0e162e52331a077122011f37fecad40413aa049e03ca06c60b0d5e01ce737a5609811b0e060922049a01a60a02fb1601d6194a1a3a2627012502b7cbcc71061a01fb01d92e160e05fe2601ca0de2090a0add01d6049a0fea150e96090f01c202ce760cea050183da0431e6565e1101da0d27ee01893e3a1702a1019e19f21f028603f64a01e202ae7f522f03de226a0703c1551f1d3ec9dafc038e0dc71a2e060cba160e0a260d0daa096a01da5602a1038a2201e209635e3e03d213018e01b204281f0102dc9fe4095b1d1a01c1170296077a6a048e0b1107053a042604b607d6220192063e038e019e151601911b0e0a08e62b111103a5c8940401010112aa8c09d2018e150701ca3a060b8a563ce20502ea04029205ce7a11049a6d0e259205b61501b201c1521d0a09220d261a1da2162e4901fb1fd603be01e13b0d2551ea9eac3e07ce16e602c6063a160e0a260cee22092e1d019e03811a048e4a090f038e0b115205198e04261d0103c7b3b40d22090a0e01fe02a11615073a4a060b1103c6051a0416130104a7a3a4160e01a156062209028f1d07e631260a019e3e0f250b1a03be2e018e041d170117fbfc06160a018e01da0e07cd02e62104822201d604019e6a3a111a0d01c2520703c6018604c1240d0d04e890ec01fe160a2e02e60e065201a613055604100d011ae4f40e0701e26a491a162b4a522207ce26061d09ae6101f30a3a5605af6d0b110706ca2304231f0120b6e4090a0e3a061615076a0f0d0b2622051a0411110101b4bc01e11daa1a33062e01da0e51260d2240fa028f1d018e038102860a07165202da0b113a7a29de04271d0160dad2b4057f01a6260fbe227a0a0e02d301915209a205de590f01ca5e7601a305019e0420e602e602fe110b07a66309070d8e01923e1b163a092301c25651062e4a01d96a1a07028645171d049a99ec71071a33492e019e2b0a01e20d2206e2060e1b165e0cee520902e66a0b01b20701ce1704242501058bc0fc01ce223a1f0e1a1607ce150186090f0d0b1137053e045605074101ca0602ce02ba4a0a23130b1ca9e40a07090e06165e133e0fea040c0b0105d893f416060e1a316a155601ce0f250a224a02ce038a041411011fd4ac

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows59_checked : rows59.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows59_ready : ∀ entry ∈ rows59, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows59_checked

private def rows60 : List Entry := decodeRows 32 0x11060a02ae0406050104ccd4220e410b6d4a0907041a31263e0a09630d235207163a06330507111b170519cc0401fe050a1a0ad6060e01c23702ae0f010b72a1ec0a56052f040192054f21038e3d0e091305523101c21d071a22162641062e1e051704fbf4044a0a0741160d0e09520501a6060e010d0681e4018106050a0406050121bc21072201fb041a05060a0a050506dcac0401010125b40a061a1604260507410905052da4040605160e05050101fc0de60603820f0401a60a07111682550b093e6a01921e811a39ae3696092202c526520186162e1905ba350e5e2c051f129ea18c01ce2e1a0f19079a2d019705b6260622018e02ce054a01c116055e02ae01fe0a3e0e0701860b04271d0165bed4062e1607116a250a01d60ae605018603e1267a3706c601fb4a56110e155e040782051f07810bea0d3a05f9029603de019b311a52070922018e3919137aedc4040a0e061105010505abdc02da6a151b12b11704b25b09019e03a60f7a0701fe0292043a4a0702e60aca0605c20902fb05160381028605220e01862526110a04ca2e1901da1a02ea213e112b0189a7cc0401b21507215e0d3e038913019e16061a01d60e2e0b6d2602fe4a0a1c011705fc94260601920e0402ce6a7a0a0b0505079d840e060a2604050501289c561a01ce018e040e05019e0a0482060f050701b3c7bc760e154a041b3e1f03c12e0d019e01c901a3051601920b3501b209220626215e2d0b190f561a0a27051f07e7a40a070501860402da050e21260601d609131d163114050d09b9d4046a15073a0e06335201a305160a0e010d34cc0402860a4a01c20e02ae6a091a3e160610010d0ac7fc11066a0a040505013ae4040e3a06210501054794060a05070e2204070107038c050e294a5e1b9a110a3e01da0401921607410f0656018601a3051a0b0b01d49aa4028106050a04060501099cfc0513160b063e2102ea3a26040e050a01b2520d130b070b95cc06260a0e2e0192044a5216018e0d07053e94040a04ca060e0601050cbde404220a061605010545bc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows60_checked : rows60.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows60_ready : ∀ entry ∈ rows60, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows60_checked

private def rows61 : List Entry := decodeRows 32 0xa13092606333a0e2201d6040c0b0103a4bc0401010112a41601b271070509be041a054a3e0a0601a601da130e15070b51cf84063a2e071d6a045e52071a0e0d7a09370a11070b03c69c0401010104a5ec04261607211a06560e370a0b010b17f4417f050b062e05070e263e3a1a0a02960f1602ae1513018e01c2550b114f4a170422018602ba01810b0d2a1f0704e6c4045e0a37092e0d33410e3a16061a0522710b0d130d071adc060f0a1322160d0b0e072652040d0d0120ac0401010101b40de6130a02865208da16065604ca2a8219b629079a03820cfa01c16f0505de05a26302ad0fca114e8e1c9202da043e12ba3a019226c67601a65e5b05177a01860e02aa4a2202922601812b15a22e01ce06ee1a17e67156431f7fd3e7d40e5b1a0b8a03c62c86162b6a2606ee225e05a201861b061776038209470d2f3e0192049a08da04560505ef11019e0d0f2901a301ce1703810a3a5201c2232e274a02a704fa0b03a6481f1905c6b6cc716a1a53062e02860e04e101922523018e01ce018d3e3101f314de0a095e0d4a01a60aa60504ca0405ea050704e629c202fe078256130516611b1d075222263f1f1306dbfedc0401010125b284111f0cf619b60452152202ba02965e0a02ea3727ea3e01f10bde0e07090b252622812b162e09a207a61a0602e62d052b07c195940e130a23196a2d064126250aa652071d1a5e1605019e220f3a56212e054a041f1d0129e58c040a86050604f207010532cb9c040b560701810292060f09130516261a0e070a02ea2e1601130299c45606ca27de01a604ca2f160e11260fa222096a01ce4b0a17038a01c21a018e108e52115e3a0cfa040186051f069a760ae66306de13fe03a601fe3e331d7a090bde062707be019e2d2e4a048e05048b04b1511d1d09e8f4a4040a05061105010536d2fc0622095e0e03de31161a01a32901865603ca210a053e041713014293cc5606050a0405050102f0940bc91a5e05b6610de20513090f06236a03d2350b040bde01920701863a0d02863e0fca0292162203a60e070901d602da26214a2d2e0a36111949f7e40181060a3e04060501039bbc0a6a018e01ce045201fe019e1a4a060e0901a3051601a617050d03f28c1106265e04220a1a2109050515d4192e01a60a212607cd2229070e1a0601867a131601da04b23a10810701b20b042019010bcdb7fc0401010140cae43e070286170403e2050703be018e066301ce37160b264a1d3a01c9222501d602810a038a2e02da5e1a04af0e2c051d4e9794760605160405050103b38c043e0a061105010557b0bc0296221a019219018e02c601d356266d2e16071d1b610b4513019e0f0a173e070576040186050702c101da060e09028f3a311d0b03e6a4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows61_checked : rows61.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows61_ready : ∀ entry ∈ rows61, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows61_checked

private def rows62 : List Entry := decodeRows 32 0x2860a0e1a06019e165201c201d60d02ae113e01e20186043a05227a0b4a0f2601a301ca24110b16ffa40416266a2e01fb060e09220a0c010b7ffc6504d307a609be060b4103f66a560411d2029601ce1101fe0ff60e09131505ba02fe761d0a139e2202c5261a4a09d62e160ad606ca133e370b1f04bba99c0402ce1604ca01810192060e018e370a10010b18ebc40a018e160e060b1101c204f21a040e0b011e88f4063a0a13160e0d331a4a053e040d0d0101a7ac040a82056a161a060e09370a0c010b21cddc6a0a0e23615665370916060b522e0501b2044a05019e220b0d1a3e13151d110b01bb844a16050b192e22063a5e02c501d6591f0e019e02ae6a1a1309520d0a110756019204221d0101e2b416060e26313e1537090f0d0a2107051a0411110109ec1101ce1a0b192e16760de6260622094a02ae2eb60e01f3038217960904b203de0a06a26a3a5e042731015b97a5bc25817f028602b77601922d0cfa0a262523091f02da0e6101f30186018e0901a604cd3301b2070552040f5e2e410b3e02e6394a3a049e315607fa066a2207cd07a61fa107160de20a9a7a1a0982114e1d1f03fbb9a46d22090a02aa1a521665130e01ca065e118a0707ce0a820418130104e6a3d40d0b01e10705963a0407a602920e01a62e03d2018e0296130a17561a050609224a08f25102ba162707171adacc110635473a2f6a04b67a2601fd049e091f119e1b31162201a3018e208a05a202921c8107053e0418a2052b048201d60d059602fe130a5e611b051f01da0f01862702e601e22d2e0e0aca1a1305b64e253105aec5fc0407be0507220a060801071dece4060a5607052604070701249194040e222e110a0607010701c98c0c8209be01ce02aa09019201a6018e4a1bb20e2eb604188e7a0c8a02920a06c60fbe09371516063e52019e179e225e260391038a2d2e1a048201fe0892213e0d1f0781e5ac0d0a110702860e04562e3a211a060e07072784b4040e0502ae1a0a060801072fa0a42522090a01e202ae2e17043a2602863e0b02810e05520601c2051a716a018e01925e1365166126130d0286fc0401010134e7ec06160a4a2e02fe0d0e11071a22040e0d0102a5f4041a0556410a0607010702e3e4060a3e07050e040707010fbc0d01da112b01d6170440864a05ce049a01920cea018e01a6130a079a03ca3a051f038e220e2602c11605c22e06471a131131071f08a583b401d6131a0b19163e070a81266d224a0a04e66a0602c6150292093a2e0e01c207051704049e1d07110b01ce2b29072e90ec046a050716473e06b20904aa1506e2061a260a09226d3a01b202c6052e19520e764122012b37ebfc0a130e160601921101b2050f040d0b0102b6e40a130e02aa02860b22561652045e0507019e3306140b073eb4f42e0702962606019e0901974a1a220f157a096a0d0b01e1071602da042f050e110a3e22170702dbac

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows62_checked : rows62.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows62_ready : ∀ entry ∈ rows62, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows62_checked

private def rows63 : List Entry := decodeRows 32 0x1990603de1a313e22370e06ee0d01d60296049e038a4a0a7602ba26110b0416093a018e24110b10b6ac040101015bb40609be02da06de0507e6040e0a8e16210a0d12070703988b940402aa05160e5e0d7609130a028606813e019206092205f5261a0701ca1d011711df8c040f1a7a094a01b20b03c15203f6160626050e110b03be04ca09370a5e611e0d0d15bd9c060a11070e160407070177c4040101011880d4060a2107220e040707010185cc040a4101861601fe060e019e071a0b0d10070701a1dc040b112b2d22063a051a0e0b0d2609160a0f3113070d078406a2131a0fca01908a2e160e512610ce231be24e8e3a02d30996171c9201838a095e04fa02da58b601c201867a0412a60552413e060f029637e612ba174b8201e211920a06b222252701922b019e52e21926c602ba2f9e7158292504fea386a401b213352e0614862d2b3e26252201d601921d1b01da4a049a377a5205b608da028101865d41a20452e2050711566a63018e7615163a1b5e0a1d96236d27510e02ae6cde19019e1a1303c14b1d2b1be090fc0e131a4a062e162b01a606e206de223a0a07ce02c6311715018e090a82329226213e52428e04261f0121cbf9cc160e01923e05f62205ea0a05961a01c12e02ba52093a060b1102ea5616d6041f170101bafa940401ce1ca601da01b2520618a20913651602ae1a0e0a0917011125c5e9e40e131a561904aa162b01a1266d16b203de0a02ea5e060296156a090f224a02aa3e079e3a0425250101d0f9bc0652090a1d1b311665374a0e02960b21073e04fa040e9e03d20192110a860d0f049e5e153a261a0dbe56226a07cd2e131301fcf88c040101010affd40e06068a52192e161bb2512604e622090a1a0aaa0381563a09ee092eb60d0cfa08e60b8a3e1b0401e202ba049a2101860d188e0ef24a1511d204f13b1f0d318cc5b40401010102919eec0e130503ca062f04f22b01a102aa6d230926049a038a05ba161513760f0d3e04810701da02c6043a355201ca0b01e26309376a1761561d0a09224a5e7a02ae2d2e01a60b7d131a471f2f02cae1fc042605074a0b060e1a5e0a16310d010d0eb0e40681170a3701890f063303d102e67603ca0407ce08da1a210bde03c60f7a2201920a82565201b21f049a01da6d2601860e162e5e3a45130691390d2f02f1d6f47101eb4a0b0603be2d2b0581266d6a090a1a068a3101b22e3a090e0d3e01da52055e04018e05c27a110b0d0f5601a3221603a601d601c50197093a1d111089ac0402fe057611520d1a091301fe1706221d019e09266d02ae0a0e162e01ca4a5e01d603c124011d13babc06160a2e090e0d5e11073a01a6040e0d016ca4040101013a8397ec0e131a0b05c25205fe2b3a260622090a1d1b01a601da03f506f601921609a20b115e054a043e02ae072e0b0d8e049e04ee03d204fa35250b02c2f5f40405b603c626048e03e2066a108e06ee153e761b1d1f0296166d0ee60a2b4d2e19018e1a130e26011d0386f3e40622590a0e1a5204b2151356630d1626074a2e0414130110ffbc0401010103b4f2ac220a0e1a03815215373a02da067611167a029604230503c66a01860d2e07c902ae153e314a1d1f0928111112ffb4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows63_checked : rows63.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows63_ready : ∀ entry ∈ rows63, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows63_checked

private def rows64 : List Entry := decodeRows 32 0xe04ee1a02ae3a2e05065123252607ce0a038a5e03810bc601e237094a1601865207225604251f0172fcb40401010104ffec0a0192090e06561a018e0516040d0b0116a8ce8c0601a67637090f0d0b01e21a2e16047a050701b202ce03ca0e02c6130a4a311f0d0d7c99d404f276090e0d1a05de077a06c604019e56070b810b08f62601fe3e153a038a01e21d0a0922256a52060bea2e03d24a161371320b1f0196acc40401010106c4dc0a52090f01fe0b2104aa2d1b042305b601864a0a820d0f079a01c715049e0601ce3a6a048e0cf62226160e052e191a02fe02aa5e340b2501a884cc0401010107a79409060e26611a0a01a32201fe0d019276166a5e0414110108ec8404010101319c1103ca1a0e14b62e08f220d206a226062201c20a029204aa3fd2163a3721be55fa799a5e048e01d6054a042b1f0103c7f4bbac210ca61a01fb19920f2d5601b22703f623019e1f0502d304fa17157f2e0bce02aa5205ea0bde763e040286057a068a470d01da4a07925e02ea060fae050a0922252602c13a16038219330e6a114d3b2513e99eb4043a0e07560a0607010717ffb2a404632e5e07d607a605c26a3901a3029216061a050a4a22038a05ba01a6070e1f01170185c4fc139e7602ce0292062e1609820e266d019e01891f521a3117151301e209ae04cd3e3a070296019204220527ee1118a219f2565e371501f301c14a3ee60a093e2b111ae8ddec04018606a2220e07be064a092e151602961a050a06c616011101959ff4040eae04ee3e410b04e60fca09220e763a1b260a090f25079a02c607162e0602ce1a131124011d01b4d5e4390a02961a06167a0e2e22260b0181073a02e6045203ca07114701b21c110707edbc5207e60a03e701b205fe01862eb65e3a04ca04aa047607821a01da188e0d6a01d61da27a1661079e050c8a08f6220626029215a20a8e2e190e75130ec23d0d292388fadc060a038a076a1a040fae0e070481560d10070701c396840381160a0e2608f2060b114a01c50f8e04110d0101eca1b40e73048e04b202c5223a0a2e4a31161513395e0d52018607260f043e1a0701da01c2062317070aa2ec07be049a053301862e0e04ee522601e2038a02d906018e2331171501ce03893a0d0b415e02ce02ae044a3e01c21a0b557601a601a301b21703820f04f205f66a1b25270a2216019e04b202860556019250311d0288879c01d60a710702c6029204019e051a01810b0603de76130e172201fe02ba1f6901c2562601a1018e163e01a933049e13113007470bbdc4060a110e048201da040907010df2f4042601c507110b061a090e0a1601c10f010d4dac0d16115208f20e0402aa05560ac24086063a03f6370a16070b29b991840402ea562b03c6049e06520909ae0e1a86028602aa3e0a2e165e26510ae6053a0999331a01a67a27011d01e6d49c060b029202e62d3e0403de520702ae6a01ca01863a161501b201c126051f56220e08960a038201d62e1902df1a13018e30071d02979bec040101010c91f404160e0701815e0d01fe3e060a0d010b02b888c4042202aa02860602da4107523e0a0e05074a2e0d140b070dc8dc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows64_checked : rows64.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows64_ready : ∀ entry ∈ rows64, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows64_checked

private def rows65 : List Entry := decodeRows 32 0x1b11f0186560463155e4101a60d6f392205260602d3053a09331676213e0e2e19521a0a4a25051f01fca41606260b042e05070a0905050afc0656410a1a0e0407070130fc9c610a019213042e0602960e3a050b220f0d010290c401c51a090a0d02ba110e0416060d0b0102c9f4040a09260d0f2e070516060b0e1a110f0b050eac050a091a0d1676070501da060b0e07225204120b0702f0dc260f5207042e060b0e13051a0a0d010d108425520a0e05171a0b3a13395e0426110716472e1b22073e4a0619130713b4040101016c048e561a02da0a822e160658b62601ce5bd601b20a1d01ee823a28a6018601ca03b8ae4a02f57a11018e05c20682e6046a06b6a60705b612a627b20f0901a615175e1b0e5202d9226d01fe02c14ae616e62f193e35019271581f2918f7af9fb405ea3a1a08da5e6a160e0a8126062204aa0a761b16b206ee2e0e9e02ba3e059641a2210183fe01920cf6042b2501018ae0d4ec01d62228fa0a4a1b3101c25201a3090f06428e408107050aca0401fe01b28e018637fe0b02ae3a16ce2182038e762a96266a1f3e02ea6d7a510e162e1905ea1a135642131d01a7fbdffc0e8101921a330603d2162b51068a07cd2208920a1d1b6126562e07e60f3a16d652073e07fa044a01b213aa410b049e05af019903ca11aa08e606c622ab0e1f0909b225432f1307a6e2e402e602ce029602aa7617220cea66d201920d0b03f10183da055bd6043a1dda31e6018e01ce060e095e1ca605ba311b1d0a31da4a252601b227ee162e0399521a3e7142113501bbdd90f40426b60507220b0d01866a130a0a9a4a1b06a2063e2e02ba26760e1606f63a331a1330de24011f0894dfac261f0e1a31163e1304aa0f0d0a08f23a5e01a60402ea03e206110e9e04b60eae02ce07d603d217221b04ee01920905fe7631111309f0d8bc019e060e1a0292170a7a0902e60d0b02b1070502c60409b222075e0b6a52093e1517312e03ca260905f60186038a01a12b160ad64a01fb35038e713b111f36fea40e1301920cfa01ca2e160608e6261a22038e0b8a04ca1f865604ee3e3ce20904aa0d0a6a02ea5201ee82042b250101f5bedb84042e04b20701860b060e763e0a16610f010d0ad69a9c0426018e070db63a060e09130a1601c110010d0cf5e9ec041a05073a26060e09370a1602fe0e010d47f3f403c1018e5601fb062e160e3a2616e53e090a02ce01e2611a76048208c602ae2203ca11ba01d60502aa042a1f010eb8b2c43a0a0e02aa061615370902920d1a2e5605220413110150aedc713a0c8a01ce562e160e0a109202c51b520604820296315e26130901da06ca0b1a220501b204261f0161a4ac26170a02ae090f0d01a61106054a04028605077a0b0d0e0189131a1731038201ca3e09019e6d3a02c12b1601922e224d5671320d25049db471133501fb062e560e0a2602da225e1f08f21a3101ce01ca3a02ce01867a0b4a29de1628a604261d0102a28ff79c052b51260622090a1d1a7606b21503e704b60f0d4a112e06e206ee043baa069a20e601ce3e02e602ea5202fe02ae0cee317a561f3a0a9a07a608e6160e6a01861933351303c646171d0ccecdc40192134a3e01ce0b261603ca01c2047605070bae05b601a603de01da3703c6199a31019e0e0a092202ea038e048e2b0de62e0603e21a3a02ae390b2b0fa2c2f40a01a3090f0d2e02da160382260408e60556019e0b0d0f59133a0cd201c11a01c501ca01d622065e510e522b0b1754fdac0405ba04f20716da0b060e3a02920a0f010b1188bbdc090a0e1a063a7a4a093e02ce029601b1038a0501d6040a9a050702812203be160901a3150fae2e1b1d03c6562c11115efd84

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows65_checked : rows65.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows65_ready : ∀ entry ∈ rows65, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows65_checked

private def rows66 : List Entry := decodeRows 32 0x261701b20701861a313a05133e560423048102ae056a06270507511701ca05af090a054a221b0e76162913110de5fc043e220a4116060e2913050b010b4ce4760701e2160401d605060a0b050502d6e5c40556520e0601e206c12e15019e043e01a60a02867a0d0f3a1a161a0b0b0ef3dc0a07053a040b1a06160905051285ac04018e0a07163a060e1a13050c010b64b401c2130a01da0401867a05ef2d4a0601ca151a3a3e0d0e0916052201f11d0b0d1495844107161a046a56075101a606634a0a053e2e01e20e0722170511709c040101010187ec040a1a062105010505f4040a0eae060e06010536dae3a402ae3a1601fe0296260622093e051a0e08f20b9e132901c201860f08810a4a6a0421190102b0bbfc0603a66a5e0e0b0452019e07820a260d10070702f0c8cc4a070a0e0401ce03f6067a0b050510839411060a0e04050501039bf6e40a070522040b2e065609050511f4bc0a7605a54a0e2e0186072201da043e09075e1a26561d3a2901fe019201ca02aa0601c2018e1626310115d78c040e1126050a0607070178d404010101049ad6b43a060e0a0405050117b5ec0405ba05131a7a0d0f2601861503be06761d02da3e1b0d5e07e90e4a17610b049e3a6a220a521101d6162e192c0d191cacfc0a070526040e2e6a417a061a01ce1305163a12050d019de40a073a3e040e0506018e0a05051fd7f40401010101b0ac7a0735330601b24d0e0a223a76095b1d1a613e1507095e4a561126162e041e051901d5bc1107043a0605050109a406160a01da52048e040e3a0192110e070504fcceec01a107fa3501fe0e0b5d0701a62701b52207c907051a06815e3a5207e93e0d17110a038a08f2042f01ca0701e106ee01850b0913050f01f11b56018e01921606264a07029201e22e0f01d6028f01b14f231f1bd6f4028137040f02892e4d1f02c603de0e22293e0516610a6a02ea018e019e064a71262d0b1a24250121c0e4043a050a260e0601d62916019e0d010b01babc042202961f049e0f04ca7629135e01fe061a4a0702c605ce0a0e6a0705163a1f011925b9ac0a07050e061605222102aa040c050701d0b4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows66_checked : rows66.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows66_ready : ∀ entry ∈ rows66, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows66_checked

private def rows67 : List Entry := decodeRows 32 0x401010109edb4060a2107050e0407070136ec0a130905b6060e02ba09be050e96040daa1d1a160b0d160b0701f4ed8c0a130901ca0633116a051a040e4a5e160b52120b070ad2d40a3a0e261a16110703823e04038e03ca0701810b0601da0913561a0b0b0cf1c40401861a0e3e0a0608010747dc520a1606b2310f151a095e4a01da0e060505de041411010eb3cc040a11160e3e06070701509404160e0701c20a060801076184040e0507110b061a2613152e1622050a09110111049c0410b20a06038a07010502fefbb6fc388103821a09ee1928be04f20a01fe2625223a2e0e04aa3e16050192049e6a0609be1108da09825e0401b202ea56522f350510d3a3e4040101011493fc94040a05ba062606010570968c198119b60556040b3e52114a060f762202da0a02ba1a0e0296291a051116c3bfbc1106057a040cd20a07410a05057dafa407e9070e1a061610da1326018e0a3a2207520b041411010197e1d40401010106cccc21064a0a040505011dbadcec3a0a056a1903c6164a3e261a220aa60701c55615ee019e2e02c6090e0605de018e071504aa043b050596212b2b0501a3f8f40407925e07410286067603c601eb26167a09ee01c50729223a01c2210a1a2e195615370e24012501c6bae4190b160e213e06221a071d0b561703be2e29260d4a5e0a0501da041b190108d0bc211f10920dbe040cd6220bde04fa5e01920a09130501ca06019e1d3a527a25261a0e162e3e14ae4a0fca018e2c051f01dde7ac1106038e0a0406050109d2b40616766a090e018e271101ce3e1b0422050a56038201fe01b20192019e05171a3a264a0292250d110bd6a4040a05061105010540fc08e1371a5702892e099601da0292270a2302da01af0e1630813f02ba130bde048e01b26a111f04aa3c8e044a15072103be15a2760901c70529ae09b101d63a5e05ba2256263e060eda0ef2068a0fa2355271521d3722e8a7f452060382263e220a070e1a3a0b0ae608924a08f202ad108e038e071602aa040ef205077a24170501c1e0ac0401ca4a0a1108da060e1613560d010b01eac5bc040a05062e0501050a99a4040a01860652060105028691b4043a0a06220501050bb2ec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows67_checked : rows67.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows67_ready : ∀ entry ∈ rows67, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows67_checked

private def rows68 : List Entry := decodeRows 32 0x9062603c63103de153e220f01e26a2101860501da0401ce0516110a0d0f5601a6155e7a1b0e1f7608964a0bea03912b7d2e03c96f1a03e701e13a111d44fdec090a0e1a062e655616220d0b11070502ba0412110102fff401c14a01e23e3a0e060a11560502ae0404820511d22101d6160daa1a01ce151f0d0b0db1fbd43105a20a13090e761602920756018604520502ce113e06632e04ca01a63a0381200d0d4ac2cc0622560a0e1731261501c202ae3e04f23a411a1601a6041713015a9adc154a090f0d0b3a3e1602e6041b260703f6018e0d0186090603f55e31521a1f09225603c60a0e05270b1703f68404161a0a822201ca0d0e07ee6a0a520610010d64e994041602aa4a5e6a060e1a019e0a0d010b04b18c0a13090e060b1601923a03c6040d0b0105a79c06220a13090e0d0b161a3e26040d0d011dc4521796350b192f1604b20a2703de230901d314ce1b06a217156a4a2b823a0b765e01fe3ec20401bfea02ce072101ca0602ea75ba130eae3e311a07e601a60922018e260e0701ce2e190b02fe01ba87115025470291c5f0b4043a17aa0e01920b060ac2092e0a13d601c11a7a1f05a2223e2603de02e6161f01170bf2abec040192379a0706915206068a0ffa0286019e163e1a050a02e6220e1b01130eb2eafc0a82260e0b190a8e16074a0192252204820a051a06028676132e56059647113a0503c604241d01508fe4047a1d18a2220b0d04e6520e1517048203de01920a038910da252602c106162e02fe038a1a373e270129108bd1f4060a01d607050f96040e08e607be11330d11070759c6ac0d0a01812602ae0e040bba2207110b061007076cb3bc090a2e1a61161513563a7a33038a07053e044a050e260b0618110704dba4045202fe188e3a0b7a1a0e0c8a038e0daa029201b20506048e2206c6260a0fbe162e194a5601a31128011f1585b0842d070a262522524a5e7a311a0e1301a601e2028601fb41060ee63e0406b201da56710b2e038201863a1516612c170d758d9c019207fa6a474a2f03820292265601fd23090a35048e0616651304ee01ce049a03be01b20701d61a0414b6052b11760d15ae0902ae018d038e13c1520502da092205ad019e3e0703ca2e0e01837a08ba05f6521d2b018de0ec0403e23a01c22102df0d4a091a0a01860e3e26065622018e0f02c10192161e01170694f40d3e11070e220403de08f20701810a06100707019eb7c4090a0552311615130e76060b4122052e0411110106f1dc043a01a61a1101b20601860e560a1601c111010d08abac3e16041309260d0a110e051a060d0d012eb4043e01ce40865e0a0609010718ef8a9c0e3a5102862e22560a2d02d301c24b038a135e05ea0d08f23e43050f0413d6019e049e018e01e7550192161301ca16ce311a6a1f05ce2301ce2608e10707d601d61906ee4a0602f148172b018ab2c4215e03824a192e05430e14ce01da22090a051a188102ba01dd1306f652553304ca07053b041602da6a04e10b0d0cf602ce1301a601c206038e0501d309233e038a019206b2762619029203ca04aa3a4f2f2501a7c3f426226a0a01a61b31520401b2092f0d0b212b05028606160507713a0d5e0913150f01e21a054a2e230e29131307a4ac060a4a0e0501b20408070101bb9edc040a1102da2201a606090701089284

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows68_checked : rows68.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows68_ready : ∀ entry ∈ rows68, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows68_checked

private def rows69 : List Entry := decodeRows 32 0x4101a31a560e2e0506ee515e250f090a01ce221605c204049e090192038a0b114a3a019e0625250131a384060a410705160407070102929c043da61a0e560daa0a8e03a64a160a760611010d09c8a1bc060a11070e01ce04080701359da4060db6038252096a03f60a1a16050b8a04018e1d2621038e0d56590e03ca1e0d0b40b7d4110e0516042705070a5e254a1a1f2d63313e15132e3a550b260676038a22019e6a071101860d262b0702e6cc0401925207110b3a160e3e1501d60604826a0a069a1501114881fc043e160e01e23a06561a0703c10b01a61709520a223116070d0390e404176a0a1a02e601c1261501860902da160b0e01fe05220618130103e594040a1a220e4a06070701158c045603e212a61110b20d01bfea02ae5209b22ad201c11b02ce0a3a220626038a0e162e02960b1a37e601e12b01290efae992ec040dee3e52e24a01b20d3a25e21302ea03ca311a17aa0a09220626520e161e011753a0b2f40e018e1a0186192f13fa0a8209ae3a3292221486061d7a615e653e01b20f520b11428e06c64a0401bcce0507260b038e019201e2130a173115ee379a05ea07a62f86256a01a12b162e190b01fe05962af1511d2564e3ece404260507113e060f3a1305ba17611a521f09227a01b20a0e1619011704b0eebc09060e1a4a3a1502ce07920f22565e0701d603820401a9e60501ce07be331ca67a01ca01da0a1601b21b01c552092e111170d1bdac094a1d1b02aa16153e05960f96079e7a07a63a0502fe042e0507210cd206635e1303f556761a0e0a2229111104f2ecb4078101a3353a4a2e160e0a2cb6029601d6091f02ae1b6101da52130aca05ba3e33028604fa2676042f86560e9e0ec10b03d20bba0901927a01ce311a220601a60cba25278e06a12b2d2f049e02b7355e71511d1d05f6e8a40401010120fefc0e09ee050b192e160601a1262522690a1d6a08e602ae4a0b8a090f3e01da01ce1a04f23a042529010193a5d09c03c12e03de0a3a049a1603a6018e6a048e2302fe1f0ee603d21a0186651315a23e0d04aa5e07050a860404fa08920702da02a34a06b212ba04b615523106ee0e0596129622252601a1062d24ca019e0b0501a60691551d2506b3dcc401b23726019e762e162b1a04e625220de60a01d6018e0c8101a6029213090e01da0b5602c601c27a0415ee01fe3a210792019d14b603f6525e17063b1d0d07e0a5f4160e5e7602da22260a01c50b8a3102e615137a0f0d01da21073e6a042e050602aa0b0d03e2091301861a4a2b170d2b92ac0401010108d584dc0407d63a018e08810b05c20f04f27a0a1631220e062e160111309c84044a0502fe2122063a1a761517312601a60a0901c22502c6560e162e19038205377122011d3aafb431160a134a0e060b2e01a62256040e0d0102c4ec042ad201a607564a019e3e01c2130a16b206048201ce1f038222252601a10e0a82161903be1a375e28011f01ae89c7c40bc60e038e26062203f61f1d1a312e0a5e6a630d02aa414a3a36fa0416053e0ca60ef202ae13d60913152a170b07c8e1dc0622090a0e1a313aaa2613523a01920b160713fa5e041613010994dbac0a133e0e060b162e0576040b0b0132feb44a0ae65e0d8e192e02920e0a262516be221f1d1b09ee01921501c70901b20bce0b1107038a01e2042302aa0701fe019e0aa60f0ee67601866a08f61a0ed23e09018e0601ce520fb70556160b05a511863a5125250a9ed7840a16090e060b02c602962e0ad604563e22113a0d0f5203c6018e1a0b0b38fe9c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows69_checked : rows69.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows69_ready : ∀ entry ∈ rows69, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows69_checked

private def rows70 : List Entry := decodeRows 32 0x7101a31a6a192e050601a101fe038d02fe090a0e265214ae151309162201da4156057a04241f0102d8f59c152e26160602ba11075601c20404aa050705ba0b0d0f03de13019e01863a1a0e0a22220b110effc4041a0507410482060e1601b20a02ce3110010d42f9eaa4046a01927a1a520d0e16130a5e060e010d02f4ccfc044a26019e3a0b56018e0913151a160fbe01c50a092208f65203de0e0bce2e0601fb053e01e126011d03c385cc04160507561a060e5e3a0a0b010b13ce94043e0567038e1605b601927601861a01b2063a520a5901e22526220e7a2e079a01ca0504d37126011d03f88de4042e0507110a065601d62202aa02c66101921a4a5906c625265e0e3a029204a96a761603ca25011f15f5bc02fe0a0e3e7601e23a16091a0603c601ca5e0526041511011ac48c04163a0e062622071a520a0b0b010193d44101a31a3321be08a32d55fa7626799a22095e02e8a20f960e1701fe01d601a63e0d0a0ed24a02c0ea37ce04049e019e071df201bfea06de01ce6a4ae602ce11fe315602da1f3906ee25018e01a107162e0601ca351ef63a5829290ad7ddb2841102fb14d26a2e18de160bce0a01d602aa22018606051a05ea05c2150bde090bae760b06ca01e23aee2f0407ee0ae6028602ae3a0d018e03897a17aa17068a1b0501d303a6049a2526019201da0e564a335207923e551f253bbbdb9c4a0b01ca073e04e604018e053a1b8a01920601b209d213379a26561a050a0922255e0e07162e06ee523502fb08e62e074347fe96ec21371a0a193e162651029601e2220906051b06810e15130921a20d03c671070ba501d60401c20502a7210b2e2c1d070390cef402960b19a6019202ba520406ee4a0e01817a0d0b8a05ce27ee0a02da311b04aa18a23e3a19f2262256162e06331a01a3019e32072b50ba99c40d0f9641073e5e04049a3a01862e4706a2079a02da2208e66a061a560a527602ae26514a1616fe1901fb0e09db01a62f072503bfdfdc11370e018e222e165e05817a255603822601861a02d1019e02ae6a092303be05ba01920710ce16b20405de1d0eae4a0bba04ee3a09060a1701c105a206c61f03de412511049e81ac01a60a050e03811615130902ae043e2202e6052e0626018e52764a03ca1d110717c8b4210bb3053301b22e3e05fe07fa2701862210ca2eb601e216a60617153a0901a604ca0b018e04aa1d0f96045605760bf20a078205f6091a02fe3da60e0cea4a188e03e22325260bce6a162f01d6331d1da21152311f699af094060a7a1a14d20e0408070104c9c28c040f050701a614b6063e0e130a16610f010d05c4e49c0401ca053e0e0a060801071ee8c406160a5e05ea0ef202ce2201ca0e051a04110d01069895d40401010122b8cc256a3e1f05019e31161506f3092604820b4101da76520405a21a0701ce0a060aca09018e01a6170e28130d29d8dc040a01a656614a15130e7a0d1a5e07050f16223e263a0b062e69131517310f051f5222111101e8840411fe019202aa0e3e0d1602e65601ce0f0ac23da6050a02962206265e3a09ae2e03f6761a01a32128012b7cabb38c2101a30e08f21902e6762e3e263a22090603d21a0ac10bba151301da11aa0d0a160701a605c204271d0105b3fcd4163a113e0e0a9a04260503de01810a0610070706c5d3c40602863a077a0f044a0507110a0e0e070724b5dc1106b21a33192e09b2038e4a262517920bf20a06ca1b018629f615220e3e0d01b22107560f0402da018e16110b062e250707a899cc046a050e210b062209130a0b010b28da94

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows70_checked : rows70.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows70_ready : ∀ entry ∈ rows70, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows70_checked

private def rows71 : List Entry := decodeRows 32 0x4060a03010312d8040611030301680a0701e263060b05162201ce04018601a63e563301c10e4a3a291a090d03d0a80407091a0d0a220e053a060b070514980e06051a3a3e152b226a040a16131d0f090718b81106050e040501050188041a260a050e060703051ba8040a0e06110505010198040e0916060a11071a09070301b805060403030108040101014ae68dde9c06ca0e9e1a5e063a160e019e260596226a0a3aee1b615625be0183fe092e01920b110cf6052eb20428430103a0a1fec4062301d2f60a0e1a01c0811606c6133a04e60d4a7a0aca56029604260501fe02ba01bcce01b28e018e01ce0186155237fe1b1d1f092202ae38131303f7f39ff43a23038a0a0e1a06188e01ca13019201d63e0b2e07fa051a8a0402e601da4a762601b201c2028613aa151601c1561d1f5e22049e2f51108b03e53a131715f4a8ac0401010104b397b2dc03c101a31a7a138e0892160e07a6270601da03e20a3e1b61521501b214ce5e0d221107054a04760526b6048101e70d049a09131517561b3a1f0905ea252601a10186089618c66a0cd235372e4c3b2f18be9e84043e2202ea02fe2f8603e205de09260a173102d301c50e9e338e108e04b6233a06162e02ce331a07d60e2a011f1dd289b40403a6079209b2110b062602ea1315165e1a0e0a2e049e6a18011301a4faec0e3ce203ca01da192e2d060a2625220295ee1a01c54a6a1704f202ea0189e60f96523a2101ee8235068a043e050701c20b0d56018602925e1606813b2b0d05e0bc918c041af209ca2e211a060e09130a16018610010d2082ced40401010126e1bdc431160a018e090f066a2607019e01e20456051a112e0d0e01c2131501f33a1e0d0d01d7dbdc11ba170a01d60ac20e0d0b2102aa7a2304028601a60701920b1a0f56019e153e02c64cb21d062201ce6a26514a162e190cd62ef23a0ca1370d2b2ba997cc0401010101f18c9403c13745058b192e2d0e02da019206ca02ae091f766a06161502b3018e520d0b0aa601b2099604f2041b050702814a3a05a2221315173e18a21a02fe090ad603a603e201a12b03e501fe190a0aaa2601ce511f1d02a3ed84162b0a6a252676061d04823152221a09630d5601924a053a0401fe4d2e01d10b0d0e091315177a07823e1f091b255e51069f03e53417170cd89c163a1a3c8e02ce2e520e51267a22090a1d1b4a05f61529de019ae60f060b06f628a6765e04251f0106e6afe5d47a0602c12625223e0a0e1a31259a3a2e06a205c21636fa1fd606ee018e56041f170125ebe8cc713705a5334a2e03a60e0a028601ce22091f01c51b0612d213fa16560a9a3a5e4101c211ba6a045218ae7603d20b0d2609133e5ebe0bae1a1d05b6092301a63f1d132de7c8dc252202c92e0e1b02da0ffa15160963038276112605188e043a2d08e610810b0d4a01a6560a0596019e1a1d06019904aa250ff601da2b3e6a0289523537713e131d01fef8840a0fea01ce0e063a11070516040d0b013399b39406914a1a3319069a5e0e0a2602ce01b276061d1b1611c62e038a090f0d0ad63a01d6225204251f01029cf78c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows71_checked : rows71.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows71_ready : ∀ entry ∈ rows71, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows71_checked

private def rows72 : List Entry := decodeRows 32 0x60a0407160503030182e804220a060e05050105d8043e6a07212e0d0a5e26162201f11b1d07090b3a01c241061508ba4a521a560e202f0119b2980407050b061a050e0a01ca2e0c010b018da80401860926250a4a0e5e16067a0537223a52120f0301ab8804070a1a0605010507b804060a03010301bf9804161a060e05050108a80416050a060501050a8804070e0a060503033856038a04063e7649018e0a3a21520d167a0e6a13030f0486dcd87a2b02810b065309260e2301b2078201921a09019b02c502c63e4a2e7604048e5e131603be0a63090705018604c108ba1d4307e9560d02ae112203de27523e1b1516c6e80a37090f0d02920407029607d6063e26073a0b01fe1601861a1506e23122561f0905b603f62e01a10e3504f2192d07291ba6c8260a018e0e066a6513040a09010197f8051a0a1601c23e2206050e05893a150704110f011ec1d8040a0501ce063e52070e0a010901a9e8040a760e1601a60608050301cdc80a070e3e0d0b1613050f04220507210b0617091a1515070f08f8063e0add1a05c26a0d4a040e0a0d090327f3b8043e7a0616562501c20a071a02ba4a0b050e0913050d01de88290e0501fe02a10b0507391a04261613050a06130d05028ce80407160a060503030bd80e06160a0405030302acb806270a07110e0d0b09163a52042e051a09333e0f2607151715030d88050a040e06562907050903070fe81106050a040501055804071a0b063e092b1501b207ee17050a0e01ce0d06b203912205261602fe052e01da2203192f948801d6064a0b040e1a070a0a07030286b8190f040292213a0d019e39018e05230627561a09330d01b23e1301a601861917051f224a02c5019226077501da0e5e0513096a0a0f116705164901c21d2e01fe401d1902bdd8063305130916043a1a26050b0e5205070a1109090de80922044a3a2e155201d92601fe0a11170d02d329130e0286610b0501da5956065e1a073e7a01a93b0516018e2c210902e3882e061a0a040503030fb8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows72_checked : rows72.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows72_ready : ∀ entry ∈ rows72, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows72_checked

private def rows73 : List Entry := decodeRows 32 0x16073e0a060e0537040909015db80a070e16190b0526040f060b010b04880407050e060a16029201810b01091291c804060a03030164f8041a0e26190a0501a32116060c010b7a9804070a0e0605030305a80507040e060503030188c804060503010305f83a060533041a05070a090901079804060503010328061a01861602ea3a0a0e0501da2a820b05de02ae041315170f031caf88e80604ee03820a047a25090503019defd802ae0a6a0cfa095604520e02da054a0610090501bf8df8562e040a0605030308a7c8053e0405b60d04e60907150e3a07e605ea0a221a0615030f01d5cbe80a3f1a562101972d0f01d92615072e230e018301da160576060f050186090b019e018e04522203d23e291f0509a4d8260a040186060603030b9ef80422050b066a050e0a263e16091a1d0f010f3ec8760a01e21a610e06ca070fa209d6060b040713fe140d030297a8880a06040303010c92b80601d6040a050603030ed9d801c2330507044a06260913050a01c10f050951e80a0e04b203e21922057a041a060d090310b7883a06051a04630a13092e0d0b0e5e050f0d035bb8194a04070e3e250a0907019222060e05096ed804060503010304e8067a0a0e0b9e0ee601d9160505c2040f0b0102ca8cb8041b09060501e22e636501ce09170d02860e01a3055e7901a601b22b02ce3e2501923a1a0a2f01c2220516560f02aa02fe01a102ea35360f1b0ead880a03de0401e20d0b09133e4a062605019e161a0e14030f11afe804062e03010360d8040a0192019e06163a0e760b010913b5b80a060401ca190b053a0e0a09016c88

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows73_checked : rows73.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows73_ready : ∀ entry ∈ rows73, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows73_checked

private def rows74 : List Entry := decodeRows 32 0x1910b0e1a02da3e0a01ca21060522193a521604141101058e8806160407220503031cb80407051a490b052b3a01f33d0fbe01b2371d0a86062205261663252e410a5202ba0e2201277efaf8061b054a167a0d0f29263e2231019e0e43093a0a02ae2176520b1902aa2d1a04201d0105c2c804072601a6060a01fe0e160b010906d7a80d0f297605223133044a091a0626410e050b1916052e0a1717012598038207044a063e1a0a02860e613a6522019212030d07bbf806220437051a190b050e01815e0a0e030b29c81a0e160b49220526045e0652090a050f01867615070916090d32a804060503010302980e5b139a2e160daa01c92605231eb10b050ac23905ba0a06f601810ed201ce038a019206ee17967a0401860de50bae525e3a01d6614a3e338701da02d30d767122052702e905f62d0641018e1a17ce09501b1f14a1cfb8018e3a040e4a019201d903be098203c6108e01b20616091a050a2e225226291f031570e288196a07fa028f01ca2e04038a294a3a2201910e051a09163d01c22601863e02921902c605060a2635010188c0e80407050e060a7a077609010905f7d8046a050e060a0556210901090198c8b81a1f566a16018e01c9262e01920e0b05063a520a0f21073e0b4903f601c5220402fe76231b0306d18804071d04ca0601a6055e410f0a16091a220b0e1301110883e8063e5e0e09160422412e1d336a7605070a260d1311032cd805c22608e6220e6a5603f61a160a018e41068a524a060afa02aa0ac2041b0d03d25e1282089226150701c7c1980d019e0413052e060a0e01fe410d030908d6a821071d2676561a0704630601b2520a05018e0e1309090ac0880406050301033ab80d0b222e1601ce0626052b560b02c53e0943044a01c123019e5b6a1a0192760a01d601fe5e0e3305077a2a1b090bde984a13041a067a090a0509030741a82216150f61267a06096a043a0a07050186490e1a07019e170d094f8804060a03030103b81a049e07812e520596019e27050e4a0b0d1b09070418c60296019201861f7602ea0d05ba0a04d3055601a9330507415e01b57a594f053e6a2201c5262902860aa61621063506de0589491b3f01ebe4a8042e3a3705471901ca0292070a160e6a038e06019e150b070aa098040604aa0401030cb4b80e13053a044a05060a090901458806019201e103a6055e3a01e2050e04221603be090a1d160b070defa80652044a160e190a0513210b03094d98

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows74_checked : rows74.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows74_ready : ∀ entry ∈ rows74, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows74_checked

private def rows75 : List Entry := decodeRows 32 0x416220609019e0d0e0a3e3a0c090303d3982116050b042605220a2e060e591f050f090714a80a260522313a160e095e049d4a21071d0b1904ca6a13043e0d761a06051d15075ad7e8047a051a060a05131609010903f8d87a130416060e01e20a050a030704e2f8040a2e52062622160556190e051a6a0f07091ac804018e0a1a01b222190e4a074104b2063e3907350b1616031105aae805060a3a040503031dd804560a061605030323f804161a13050b060e05070a0b0b0101c803c60e050a062be601838a07040d0901018debac8839209e060b214a160f0a2656221104ee0e1a019e43038202e609813a050197092e0d3e0409b27652197a0501c2212e1f090695aeb8018e0704260606030307bbc5d8046a05018e0626050e01b20afa0a17091a1d0b019e222e13293a161b011729c5e80401a60508e64905b6560e03be220a3a0a8e01eb1d04e605ba11c60526290296162e211f1a760627012f08abfb8801810e050a060bde6a0292040c09012eb7b80403f65e3e01d9018602920e21260a17091a01c50b31019e055201c904ca162e01813a354a0626011d389ad8067629130552310b1d1a22160a3a210e050b5e2e05370417170102b8e80601ce02961f7a2e160afa0fa21a02ce2201fe09d602aa0756170a02920bba0ac202da3304e6019e09ee52043a4a3e091f050e018e3551090af4c8a83e160a5e060e053a019201da2e049e04071a120d033cdc983e0e050a063a051a0409090149c0b8043e5e52194a0502fb02811a0a162e071d26019122050192290f06038e215b0292760e23012703998801c2161503a6060e050a0901860d02ba041322130d035293a803b12e0e01da09160a01d63e06353319563a070402962502c6095e221a6a1e110903c9980422051b190a01d60e260382061609071d331a13011104a9b82e0604030301188801c105ba01a60a1601c2064a040705018e04ca0b6a0e211709090cf2be9806f6070402c60607030347e1a8063e040706ee06030356ef88043e351f6a01ce264a01c95e0522310b1d1a097606038e01810e160b02fe2705070a221d0103e3b80ae607043a061608c60a050e3e0d0309618b980d2e040702ae16060a018e0e410d0309049ca8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows75_checked : rows75.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows75_ready : ∀ entry ∈ rows75, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows75_checked

private def rows76 : List Entry := decodeRows 32 0x4060503010319c6a8040286410e05160601da26070a0d0b01018e9801920704160606030304fae6d80416053a060a04ee0e1a0a01091bcce80426210e02fe0b0607e676070a0d0b0121b4c80a0701926a060b050e214a040c010b01b9f8045e1605ba060a02aa0e210b010925abd805018e1a019e060f16260556310b1d13092e0a522102a76a22494a5e070e018604211b0301cfe8061a04072216190a050e01810c030901fbc81606260b042e05070a0909010af80d05a2043a1ef60e060a019e074a0e030965a88d980a2613fa220e0b3e1a2e16060f21760ca63a03f65e1d02960419150104b3eaa804060e03010305aac4880556040e062e038a0a04b60b03071dd6b805018e040f0601fe220a524a0e0d030905faea98050a0902aa3a01a6043e2e08960e02fe01c202da41560616221a050b01911e07112195a8213a01860b0401920503e70a26220e090605120907289388044a0a06019e06030301dfb804061da204010307e5c5f8018606040403012bafc801da3b04ee260181067a53763f05fe22715604e6018601a601c71a0f6106c64d1f0902ba0e03820a073a1b01c203eb5e37410ca60401f33e730501b20eae23052b520482162e4a03c31d01d608894e273934c0a80e4a760b4901e205060a02aa040d090302a498050a212e047a6a264502ae03b10e050709018e06523a13049a7601e23e1a2216201b013ad6f80a070563561a050701812e04163e13227a310e352629520618011702c6c8220a0e2e0403be295e0563266a05070956061a2113053a190f0501ca161d1b01038ba80d3e0a071d1a490b0522210f0416090605260e4a05072917031511980e16b2160a08e601b25e06040c0901099af5c8042e09ae0e060a01a602ba01920d010933a0f804164101d6560b060e05070a0c0b013e869804370e0382060b260741760a0c010b02d9a806b21604071d04824a0a0501ce523a065607be1a7a03be0e18031145acc80382560e520401fe22160a0f0d5e6a06051109070381f8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows76_checked : rows76.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows76_ready : ∀ entry ∈ rows76, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows76_checked

private def rows77 : List Entry := decodeRows 32 0x452221359018e0601860e07050b491a05160a13011138880401010102b80a16760e041a03de01ce3a0286060e05070af0f8042e0a0e1a7a060b163a019e0c010b3cc80452090e1a0b0616056a0a01a6250e070749a804160e0a091a0607010703983a07520b040e561a0a22060b0b0151f8040a050709160607010703c80906050e04260a130909050504a80906050a04050501181a02ae522e160f0a264a2201da2be60e5e090601838a45be6105a2561f01ce10da01ca02ce040701a6291b0305c598dca808f60e3a3e0602ea0e9e05f604018e0d1a86090a01d60f2e1809091eeae8980406218204010325a9dcb82e07040186063e090a260e06810d030901cfdd881a0a01812e01850f7a266a28a601910b1d0601ca22da04ee5ce6049a0e0e960b01c204aa0cea0704525e06de0901a63e6301c10f8e15164a1b5508e603de76052702e901fe0292018b01ce05b63a01d622511b2b29dbe7a81a018e3e564a0e0a262207520bde061b09166a2e01c101a601e202925e04b60d23040705241b0301e8959801810e050a0622050fa2040b0901029985b804073e01d6060a038e0e220b01090c9c8809d20f050a1a02c63ce25e042aea7a02e6493a05b60e018102964a160901861da23e312203be26290f062e18de0197561682099934091d36c6e9c8053a211496160f01922607ce220601da018602fe0cee170a6a02810e4a049e038e1a52028604261b0102afccf80601a604070506030302efc2981601e2043701da22310b1d038a3a17062e210e019e0b1901c203be260a1d17010ffda83101860e04f203f6160a09be2106018e02ba05891de604821a041a1101039ae0c804370501ca4a0296050e211a0a160382221d02c601922e05262905af061d011711edf84101ca3a0b4901fe054a045206049e01920a06b20f5e5615160905a20e1a11070521091315cf98043a0501b2060a560e1a0a010978a80601aff2019205c20ae16a7601b20a261daa22da02ae01c20e4f0913aa01b50186028102a7054a02da03d23a1b9a0403be1603de091f050f14a15215019e1cee0bde55018e1122055604ca0f04b62e05c1331a3b02ba562f1f40bcb6f86d6a0401e2164a060a050e3e0c030902e6e6c802e10e523e6a2705078204560d1702ea0a3a0f04c101fe06ee049e018e1b060b2622028620fe790f052e5e161a4a038930093d03b2aba8253a0402ae0516060a4a0e7a0c030912f19806337a2e3e0f0a2601c201d602910b0e1a09070ae64a0dbe16051f019e01da0d22da042202920c8a01b23a12822b6a3f1186321b0b03e5b7f84a019204762522160a520e060c0309158dc8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows77_checked : rows77.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows77_ready : ∀ entry ∈ rows77, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows77_checked

private def rows78 : List Entry := decodeRows 32 0xa16353a02a126050e223e018601da01b1374a1a6a5e050702ba0f25170199060502fe04241d010388b80d3e0a071d1a490b0522210f0416090605260e4a0507291713051188165201a1631a06ee018606053a0401a60a0707fa0792250e01810a86051d0b0b4c96c80907560b04161a13293a0d0e210a0503c60612050d03a7f801d67a410e0602e61601a30a1a040e0b01048198040a05062e05010516a8040b1637091b0a0f3e0701fe6a491701d65603913a1a26760e052e06019e52223921011d04bdc805160a0e042e225b053e060b0b0118f8040a1a071663066a0907050b0e0d0d011e980913041a0605050101a807a6060a02ba040705010c949688040b1d03be06de2f063e019e0e051619018e0286130a220d2601c201862d0f0dc104b61a08ba2e27011d43d4b8063a4a0a0e260407070151f3d806225102a7051a491602c66a01e12e0a263a37050e04523e072903c601fd1e130703c7e809060a0aaa222e165b018e260d0bae03910e051a0f994a6a3a0ca1233d03c603a6130501920401ce05073e2b2f055bc5880e070a7a04038a0506090a050503fdb80a0e3a0382040b7a01a63922060d050704e8d8045e0a37092e0d33410e3a16061a0522710b0d1301131ae8040a019e060906010577daa8610e2d1a09260a227107054a2e17053e5201d67a6a0903c31d049a04018e15560901b76d0b019201c201b216062d190d059a98040f02862605330601da0e370a03d20d10070706a6b809130a0186040e0506260a0505238801890e05048203812e16131a260d5e11073e6a0a22050721018e0401e2093701a656060f4a1f02ae281f050785a80a061a3a04222e130e0905052798041a0a064a0501052fb80907040a060505010288562e3e370e26018e1611049e03be1a019e129601a60701e207e604525e1302ae6a0663050a02aa176d291907018dbc980e1f2101c2163e29065202e6043a051376170a130b070693a8045601dd0e09038e03f63e028101921d03be061a018e13019e0a3a04b60901da152e1623011907b98809060e0a0405050129b8067601b25e0e0a0408070108a99805070e0b042209130a16060b0b012ea8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows78_checked : rows78.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows78_ready : ∀ entry ∈ rows78, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows78_checked

private def rows79 : List Entry := decodeRows 32 0x710602861a49260a0e21220d0b0901a3166a041311010298a8060a2207160e040707010c98040dbe4a13561a0d16210e03de02da493e049a0a712206263a029203d22e038102867a070925012936b4d8040b16760501a60601e20507092e251a0e070a13070b02aee819018e0a070e02ce063309073a0f040f0d0102eec8260f5207042e060b0e13051a0a0d0d010ff806760a071602e60d2239131a03ca045202ba0e090b6d160d070399d804562216090a0607010711e8060a09130516043e0e071a26220d070715c8040a09070516060e0513090b0d0d0707780a064e8e478604563a37760b0505558d9ab801c1019e089202fb068a02aa3d2303c6071d1a06ee2e3a04ee01a10f038202fe095b019201a6044a03f57a095e6d0a028107520cf6067601c55603a6223e26018e0e1601ca02a119aa3502ba06de4e191d03d9cf8809520aa60b0401c20502da02fe179e0d0f410a055e06018e0e0711220d05de02c67f162e03e101a61a02ea392c052904bda9e8092e0a02aa043a4a06090a050518f6d8040101010580e3b8040a03e206090601051bee8804230a018601d60ad6250e3e0706de17791a7a3a1176220ac25e06162e06e11f011921dce80906520a0405050101bbd8108e065e1a0406050106c5f89801d91602ba07210e0602921a3a02c63e047605070a150d0524b7a806165e07210e6d4a5601d626038e04018e1a0a3a140d052c8d88395e019e2f0602aa2d7f3a0b1a2211070e6a01c2174d0a018101860d1b29132e01b2047a01e24a0901ca01b56302ae265216193e1d3702ba230d3a351301f5b83907225e0ac22e160e01ca2604b201fe3a03e20a06f649171a0641560d3e02aa7a03d2520433054f09291f0531a598090601c21a040605010292a809136a0b0426019e060a0a050502cc88041605073a0e252209070a56060d0d010eb8050a4a6a0d7604b205c20506c6043e2d075603825205af410705330482161d01863a2202e626090e02962e061a861a079e02aa330b2b07dea5a83e0608922e040cf60a03e7090c05052b87985203de0503d2045e0516297a060e260a3a11050b348fb83e07160e25018e09070a01d6040292260609120b0502a2880406ca7a0a1602ba060f0cc1019e522201d91a0e43111601113aa0a8050a410e065e01a63a05220456050716100b0502c498

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows79_checked : rows79.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows79_ready : ∀ entry ∈ rows79, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows79_checked

private def rows80 : List Entry := decodeRows 32 0xa3a5e0e0602fe09163e26040c0b010faa98110a0e1a19221507216325260916560186047a6a13094a060f3e07151c110b55a819760a038a019e0f063a52073e7a0401da01ce130ff6160d0e02fe1a02921e0d0b02fcf0e8495e0a02aa7a01a6163301e905bf054a0402ea04ca07096f2501e23e071a01c22e6a0e0601b12201ce2601c92b055202ba3a054339350d1f10c7d83901ce0502e602a12e050e0a07ee06221106ab3a2601ca526516048163018e1a02ba0701c26a042729011485f80401da76075633060f0181018615263a171d5b11220d1a0a0e056a160b05073920011d6fc811060e0186165615072103ca03820b09133a1a0405966a4a02c6332552413e0a20110b16b3e80a07410e063e1a222e16040b0b017cd8061a0a2202810e0d330926050296040f0d010196f8062e0a07210e251a0907053a040d0d0106c8060a03de7a6a0e040807013ce4eea82d2e0a260e2276060cfa1a19161507416a018e0b03893a0504ca041b170102d2a6980402ce0286070e0a060901070399c2b80401fe0e1303d2520d07ce56060a164a1a02ba1f71227a17011311e7886d0e05a207052304048e1d6a0901ce0d7a41060a1601861a01e21f221c071103c9d9a86a1f051a01d9176503f62e3a067a4a220508f6045e0502fe09038a76019e0e07151601ca3e560a01a629111113f398065601ce0a051a3e163a220781266d0382019e07050f044a051309330e1d1307188bb8060a0e1305028604080701018688040e0c8a1a06c60a0609010704d6c3c81604ee2926062203be05f61a0a8e1901a60a07028109a225049a090e051b04523a3739018e0d2617071a82f81a01fb3913057a043e02ae02a72601da6a3a2101b20a17525e03a60611220d0186069a018e162e0e03d201a607092e071d1fc09804261a01a3018e0a0609010701afa83a01df0501e204c12e16222901c20602c671028f0504e66a03ca01a60e07e102ea01925607e6761d069a043b05f601d61a0a01fe09ca01815e4a5201da23050197111b0d2602ae1302ba3e7a0b1d0709502931239ac8060a0937050f043e051a09220e0d070701c3f8060b093a2201c2040f5613091a0d01fe0e01860a1601d917070d01ed98040101010aa8060a0905ba0e3a0408070105c3acf8048e2e1a3e3a4a1d01a301c9160d22110a0501a64905de5201ca0e5e0602e601b913050f04251f011ee0c80d2202b103c301e21a028903e202ea07018601a6060b01da0705018e04019e05263e5604aa0bae068a071603c6491b02c60a11237605ce297a0e2e01c2038e3507029643131f259da806223e0a051a16560e4a41520d33267f01b217042e0507390b6d1a130701cf98060a02860e563e0408070129cdf80401d60e4a3e0a0608010701e7c8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows80_checked : rows80.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows80_ready : ∀ entry ∈ rows80, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows80_checked

private def rows81 : List Entry := decodeRows 32 0x250a0906049e220416263e0e0b3a0e07070af9c81106051b0401920a267a4a0d0e09225e3a1a161d2e090b251811073cf8060a0e3706de1a04080701029087b80a0e213a0601a61a0701da56040d0b010bea88061a0a071604b67a0e01b2375205f604100d010ea8e80a521676061a09260501ca040e0501c7090b0d130b074fd8019206565e19048e0a0722038a0e03ca09018e05019e04633e1a165201b21e11071080b804072e160d0a090e051a060b0b015988040a0e5601864a060807016be80401010104d80401010103a9c2849815b902e61a02fe0603ca160e29260d2201e203c31d1b19560a2e01da04ca2501a605b63e018601ce04291d0112c08ba80d220382521d018606de170aa607210f018e333292133e3b0401ca05260901c2059602ce4a071504ee07be05fe02860a6a230601d602fe0e162e02a1179e1a05ce3a42132516b2d18806225e0a0e1a05f616657601810f5202aa260702ea16aa041813017cd1b8040101011983f1980412a605070933065e01923a0a17561a1d5211068a0d26290e161a0117018ba6a80401010101a8d0880401e22607090b250f21071516061a0e0a1112011107aab801a602920db20b0bba2e160e0a2606221101971bb22cda04e67a5e019e02810f09ee1a09520b8a0cee040982049a3a090b4a5603a13e6501da193a290d20ddd8f80407e604b613097606520181071502ea4917aa3a1f11220d1a0a0e1603d201c20b3e07038925012901b694c84916263a05ba7a0d038e091a0501860405fe520701e2018e253e4103e20a170602920e03c301a6220d290d1301dcc1a8041a053e01d67a0626215201e216492e0e0a3a220d15011309cb980401ca1a3703c601fb063a560715164901a60e0a5e15011101f6b9f849160a562163061a09135206c604227a0296090b6d3e03a602c665171905ba0e5e11220d110adbc83907050b522e16062904820d1b3e0a0e04b601b202966a074a01c225337a0705079a0403be762209260d633a1a019e174931250d0cfca804010101489839071a7604c11640f20e04b22606221105c201c57a16d9521501c2213a6d06c63ba24a050192045e0513093e0d0f0186018e0a331f0b26d7bac80e071a0b613a01e27f3e270d2205c202861d4a12c901fe08920701a66306f60a09a2135e560401b20502c60d8e0cf603d20f21076a3f0602ea1d12ff11232e2629167643351701d7a3f80404ee2613595e06ee019e7607150186491a1d0a11220d0a8201c906052e06817a16070e24011d0284cd9804019201ca07160292252e41560a3a3e1a0e0611220d1601130baaa8111f0e1a018e5e650701ca3e0ae60b09132d03e204049e4a3a018906ca11860f02da167a07d608c605961d01fe1102aa0d260a22052e0602ba6a0701c23d112902a3a1c8040101010cd4f8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows81_checked : rows81.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows81_ready : ∀ entry ∈ rows81, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows81_checked

private def rows82 : List Entry := decodeRows 32 0x40101014cd2f804018e0507097a02c51601813e0a019e191a0e061115011103aac80a0702e10e067a4a13018e47a20423d201b2163a01da1a0f02aa0701ce5603e2200b0d0ef0b4880a2e160e064a09071a05ea040c0b0152e6b80a07e6260e066a09130505a2041a050708f60b3e0f038a071605d3191c0b0d649dd80a1a210e060b09072616040b0b0104ade80401010170838804038e220186090b060f2107019e01927a2e520a11160d1a290e01e21c011704efb8043a0513260b060e21160a0b010b05f2d8041a0507090b250f41161576196a0e3e115e224a0a060517011720e80401ffd20e3a090a0609010702aff8a7c801920e35336102c616760a260ca622199206561a03f63e155e04fa4a5504ca02aa02960bde47ce041bfa7a07090b0792301d070d9bbef801f9071a0a019e2e1601ce09b20de6038e2206b20602da7601fe171501af03c10192260b7a0701da5e0452053e0902ce5504fa210702864a490e051f018e560d6a3a01e22d2f188133352b094c1f1f0fffcc98040101015983a803ca169e1a0192062e221305a2267607ce4a0a09821b491615072101860d01ab0389018e0505c20415ee27ee2b19f2048e253a018101fe0e17039909b201a66a16be01da5256295e2d2f40ca01ce01c20709521d2511f0bec83e6a1a7a02a1079e16070a260d2e560605de01b21917150e038e0dbe3a08f601da01a61d5204262b0163bff80d0a090bb36a01d604560e2604e64a2207fa3a061516191a055b028602960d1f071378b998220a01d61a191615073e6a060286264a0503de040e051301b20b019e1c1107059ea809071d9e33062e06de1ac20a7609ca2302960ac202ba6a19161bb204b2520eae02c50b0186073a4a0401921a13090e1da2018e41070c8a1703f95e15a2038711220d2606c63701e22f6101fb1d7a0a82502b1f17b0d1e801d9160a070e01ca061a0913052e040f0d0101828ed8067a6903824a7604260513093e3a108e0e1a0a1601c216070d019dc0f8060a090e053a0407070106ecc80409b201c2070e3a6d1a0382070a16194a220604b215011101b084e8060a01d6070501b20409070107d3d84916040e04813e0d0a0901ca01c51a06100d0109a1f8060a1a3e050e0407070133c809071a6a0e2e08f616b2292606221105ba10da038e08e61fda0a01b241165e3a097f5276042525011bd0e0d87a06ee2e260622115b03e21a0e04ee15526a17250a3a07053e0402da1d09db160b09ae2317070199e2e8044a050701ca0e0607be0181070a0e010b01ba92c86a160907050e0401c202ce01a3092e0601862103820a16070b088bf85e02ba1a1602a12e0e04e60286260652110a2d019e1901b2560703c17606b23e0943220f0425290101d085d8040101010985e8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows82_checked : rows82.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows82_ready : ∀ entry ∈ rows82, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows82_checked

private def rows83 : List Entry := decodeRows 32 0x4165e060905010501a898060a0507090e0407010707a80404aa16060e06010520d2e8046a050a4156060f29073a1a220b0e2e09110d0501b5d8050e163a044a090a1d5e060b0b0101dbf80906050a0405050109c80967050a06019205070402c60e01a641028f05018e190f2216111a2526395e019e2e028602aa2d7f3a29054301f5e80e07044a060505010ad82e0b05260e1a04222137050a193e05075116061301130cf804010101480401010110cfca94f8042f02c6018e520b251bfa01c21a86153a191b0e063e2201d6260a2b1601922e4a1a073924011d5cc0b8c87a071a01fb09812e160e329208e63b8622115b01da1b01d6170a07215e6d3a07ee07050ac20401b201864a02ae01ca2182522a96071502c6491b1d2611230d7eba293e2d02920601c2356a394c1d1d6ffd95a80192230ae61f1d1a058909ee02ea07410f0616aa3a13052704029213aa0186049e0b03ca0f06c63e1552194a0e0a01ce222602ba7a02a71638131704ef979815b95ce601d633049a2f160e29260614a2111f1d1a01c217ce02ce3a7605c20cea0b09130183da4a047a31e652560b5e15ee2106de01da01f3191b27ee01a62234be3e270a02a72d2e04c133019e0f8e19f252251d7d93b5f8041ebe05130912a60d0f4a070a01f30602d3221f3a560d26290e166a6101fb1a018602ae24012505b8bfc80401010106cb90a8042e05136a01e23e222101d60a018e01861a1d064a01fe038e56290e161d011724d498041a02922aea05ce0982060e2102e60a1601d913010d01a3d4bcd804010101078ee6e80401010108cec6c84901f31501c2763a03be0b2e26018e02ce044a0507521a250f02fe068a15171907fa1d3e02b122062f0a0e162c0d172ff7f83909be0552612e160e0a26060dda01da02ba5e04fa0f991702e61de6410f04820b221a01d63e04271f0109d0a1d802e65b1d04aa06175203c601a601b22506c60907563a041a0501a33e220d0f4101ca7a164a02ba0e0a01e22b111135c9e80401010140edc80601e26a0a0e4a1916150192262e220b09071a5e0415130102e8f80401010101c1b5a4e8043a20e601e202e601b20602da214a1502aa07a61a01c50a11160d260d8e0e019221011708b4b3d80402c6055601a604ee060e21160a0e010b0a9781f807ce0e294b018623115b1d1a192e150721266d0b093a1609ee04525602ae0901920d01c2018105d701ca6a061b02ce0a02ba224a01b203b908ef053b171738d3c839561a330dbe2f050629260d05ce115b0e1b019e7a01dd01da5e632503e23e22da0fea17ce0417052252049e02920f410c8a4a018e161b1d3a029640fe1282270a7f31be2e6a06ca018601bb394d2f1d0bb0a7e80416057603be0b6d0f2e2203c6028606038e0e0a3e03f652262902a705170981561a07392401353fa8d8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows83_checked : rows83.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows83_ready : ∀ entry ∈ rows83, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows83_checked

private def rows84 : List Entry := decodeRows 32 0x40b050701ca3e3d0e2237760b3a1a5e07516a1601b2029606052e56230a13392001250999a8040101013398044a01fe16093e0604aa1a130ad6019e07fa11fe0e079201c2226d2602ae0a052e0381173a0a8615b929011d01e4c3d80a019e052f6a0b01fe0e3e2606225e073a0b19018e0513161a56048e091f2e02da04221d0109f7e8063303a603e701da0e0a56261a051604100d010c83c809070a16041a05060909050542f8391603e202ce1a2e0a0e6a266d0b01b1071d4a791b0513413a0d17220703f504820476560609261f050db8d8050a214a0d16293e057a063305070923040f1a13050b1901921d0751019e7626090e225261250b194ae80401860a06090601055ac8091a040a0605050103f803c6130a01863a2e01da0607922656220e077a1a07a61605038a0de634a64a079e038202ba1d5204281d0124bcc2980a0709265e2202ae2b01fe05ba56177d01a32e0b0d05c20186071503d2041bf6051f3a06c65506f60cc103be7a4a06de0e76018b526a0605fe01923e160b019e03821a06f3048247172301cafda806048e29735e01b2040e0782070901920a09820e81370bea16191a3a6a2622029621071301f5db880d01e2090a0501ca0405fe2e520e02ea3e3321130516791a0503c6028622061f07130ad7b8065e220a029202aa040907010292cf9852130401c2038102e62d1f760e6d3f0186072e01ca066f3a132101a63d0f097a0504f2166a01b2038a294a0d038e410a5e17191a3e070691562526019e01e2220f02c64323190bf8a801920382043e060705010eba880a07260e043a055e3e52060b050750b8096a1d0dda6105ba0a029b090e6d221101fe053b061705059b56761a6301ce07018e3e0402ea1d1f091186019e1b01a11282048204aa197a05073a04c30896266907162e02ce079a5e134a4b231f02e78ef81601d639267a2201e26a152e191a0505f67601da065e29049a4a05ba040e35018e3e07d63d3a07815601860a192d170d0fcec8090601860e0406050112f3a8040186050a0606050169980404b65e56050b062202860e0a1a4a0f0707158ff86a3a0401ca0652050a09632e1a5e370192160e3e05071117051175c8040a0e063a050105018ea80906051a040e0a070909050506980292131a0f01e22e050a0926042251524a1b5e0e1b9a37211602ae05de3e6a01da0b0623250103a8b4c8044a050a160e0602aa01a137018e0e010b12b9f802ea160a07267604330e560907fa060f070716ab98040e0a06520501057ca8040e0a0604ca06010518fbc80906050a04050501018af8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows84_checked : rows84.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows84_ready : ∀ entry ∈ rows84, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows84_checked

private def rows85 : List Entry := decodeRows 32 0x40f0507018e16064a0e135e56191a050a01b104b26d16011306c8f804132156060b090e053e0a0b0b0124c81606b201b21301e1048e0d0b090709be0e0401861a0dbe0904aa066a3e370a1f0d0b01a39e88064a0a762e01ce0d1a0e01a66a16040f0d01078cb80401010108cbd8043a0e07160a060701072fe8047a0e520186019202ba1a0281060a5e1911010d09cd88040e1a56090a0607010735b80d0a2616520e0422053e0933060d070740d8040a0e1605260607070102e803812e160e092605de2205a20701c51b06170fca02ae210a4e8e4a1c92478602da02c60404ee3e5612ba59da3a0f019201a326c607ee761a01a6075e2301b527092b2d01e77a46191901ffa7cfa80a01a608da3a040b564a0949e20bdd1bf6217a019e16191a0e5e512202c52601ce062d3e06812605190b8ced98612e160e14de049a062211075e1a19174a5201a601b20aa601fe090a266a041f19010db7fdb80e130a06ee01c1018e7a063e5e562251071d1a1916262e019201ca3d018602ba02aa0533042525014ae4880cf60619b60a040705010f82aaa80422050a093e03e26a01a15201ca01f3191a01b207112e0626090e165e0c8102863503d2029926011d53ca980a0705019e04260a8606090b05056596b80401c20a0756260d0e028122029216061a1d07110b2516011304b3880402ce018607090fe2060e069a371a0a0ae612010d13d1e8c8041a0a06090501056da5f8560a03ca01d6410e0605b609038e3e029604120d010184a7980901b20a04e604019e050609019201e20f264a0516195e0e01ca1122049d1e051305e0a80616227a6a0e03d2018e1a520a038204100d010193efc8040a05062205010506b6f802b1070e331916053702c10f061a018e0a01ce3a045e522601fe1a110507e49819160513210e043e26565e0b062e2207293a1a63410a051719190d0d2ba80407ee050a15a2038e060e06a1135e0f010b179aeff8050a3a0e061601c92e0552040b050cf604fa120b05018195c8043a0a5e0926060e03be16018e0d010b019caea8164a6a0e0901ca6d220391018e01921a190b0513760f042e0901d67a0b063e0502922901fe2663210a03d22b190b06e6983a07052204163e06ca03de6a7a018e210a0501d6061a0e02ba4a1a051101aee0f8041601860a0904b2060e05811301da0f010b07ccc8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows85_checked : rows85.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows85_ready : ∀ entry ∈ rows85, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows85_checked

private def rows86 : List Entry := decodeRows 32 0x1c202fe0e02aa192202ae16210f3e0b01e226018603a60406a23a07093306637a1315049a4a1a1d0a02b12b11112dfec80a16040e560b0901860502ea06222d7a260b6a0f2e370286180b0b01fff81513018116060b6a7a560aca04028611d201da02964a01ce0186213701fe01920ff6018e1a0a11222526290e05ba2e02fe3e7601eb39360b2f08f6d2b80401ca02ce02ea160b060f028113019201d6192e5e0a018e1a6d26290e05019e3e0b2d135225011d31d7881513210e060a04f26a1a260401b20507090b160f52374a1b5e190b0d3c91e80401010102ced81904ee0de23701810f0604823e160501c20404b20a82059609766a0e02e14a0a200d0b439bb8041a4a070901fb060e16038a0a0d010b02f688193a0426210e0d0b560296019202aa0601f305070901861a22415e0a02ce161f0d0d03c4e804160507220b0d0f213e151a062e0e0a1111011113d802ae06ee1a079e062e03e507038226179622110a04b21b03de3db20e7a06a23c9a6a52563e5e01da0401d09e050711920b0d4a21018601a616018e01c2051f11767c85271ac613fa40862f08c63a188e0bae0cd6544f1d01b6aecaf802da130e05c201c101e2166a0a26018e22111f01a61a067a653a01b21dda0d03d20904ca5204e604281d0107f6f2c80401010109ccc7a816072956262211089b051a1917151303c17a0d01ca0596073a3e042707a601fe029205fe0601d601a6372e1703d20e018e0a0296232536171335b5980d0a09223e0e047618a2048e090b060f07070add8bf801c203f61a47063e02da3a29260de552110a03d201864a16152201e201920d04f202ea08f6052e0402ce07be0e096a0d301d073bd9c80d3e092b263b0452054a0dbe0b0d03e202c6370a16191b048e01975e01ca0601fe6a072d2e220e1a04ca3a2b071d48a2a8040101010392980401c2188e567a02ea0c8a34c202921a0e018606c64aea0fbe0a11226d262907162e0611863e03d2522901290e83cad80402ba565201b902df0609964101a31a170e10b6050a01ca2225263e07161b6107d601ce2e092601254e88e83e56260b01fe2e1607290f06224a0a029205de01a9170186373a03c60d0e049a7a050ad604251d015ec0c8062202b10a02860f3e17151304811b0e330907522e047601c226090b1a01a601e103e76a16018e27130d048df8090e7504b63e2e1602ea0a2601920dee11561a6306171576524a553309069a051b0402da053a01b22205f63f01e101d602867a02b9351f0d69cfd806160a01a3215e0d01ca1a0e22018604100d0104cbe80401010105c7c80d1a09070e22044a05072e470d7626130a160613070d1ef80902ea1a05de162e019e070a266d2203a606050e19048201da05ba2101e2553301d602922d3db2040f4086074a0b05ce52049a29e301923e0cea0186018e0bbf01a605ea2527119921ba079a7603ca10fe3a5609542b3b10ca86e8060b090e167a0476049e07390a0d0e07075ca1d856131a0e01862e0501a60a3e0622111f161b01da0192261310810ac20d7639018e050dee04251f016fd7f80401010104edc8760a02aa1b02860cf61506019201da560b6a3e5202c60405ea5e0709018e0d17019e226501ca01c21a051f02ae0cfa162604ca06c63a2e02920b0e03be01f93f111f7ce9e8110a6a1a0601e215520e220d33160702da0f0413110105b6d8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows86_checked : rows86.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows86_ready : ∀ entry ∈ rows86, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows86_checked

private def rows87 : List Entry := decodeRows 32 0x401010120ecd811062e1a195215220e01b2043e093a050f0a12110101b6e8040fa20e070a8e0a0609010706b096a8040a02fe560506ca060e02aa07090b1610070723be987a22110a4a01da01b2761501a30e1a520b03f605f62d3a0401ce2607090b063e21161523130b2afab80452050a0601e27a762901860e23561a052e190f15262101fe0d0b3901ca16018e224a053e093a0d281f0701ef881901ce16018e03a6220d0b0e019e050296045605063a7a3e01e25e1a0a1d0d0b3081a80a0e41019e0d0b224f01c52e2616050701a647523e213a1a02e604230506111f0b11028b98045601815e060e164a01fe260a0d0b0102c3b8060f3a07090b04160e130a0b010b0e88043a12a6070904ee5201d09e0181133e6a06018e1d0a02962237e62612ba0e162e4b8259da1a13119229011f09fcc68cc8392e1a0b01da02da16060a266d227a01a60e03c605b606de08da3e048104e601863a01b901ce41a2119e042b1f0137c0a1f804049e0501ca038e0b0d0f212605ea16191a0e0a1122061701134397f3985222110a0e1b2601ce1513213e02ea01fb5616aa16d65e042f050711aa0b0d028b416a15038a7a069a07a63a1102da2504b601c90616532e0b1a018e02923e131d02f5f4a839131a0b062e160e0a2604ee3a01861f3e01fe1904b619b6134a028602ce33220705078204251d014b8bd3c80401010103a1f2f83901ce1a0b612e1602a701c96a6d01a64a1f0e56029603a61513413a0d019e3e072203de040aaa0e9e0703d22606522103f60a8606a21902d31d0a049e3d1f1103f9f0987a2e1a0b03813a2d0e4a08da2504aa01d63e1d267602ea1503e701ca0f220b01b9070501b20402da0501e20901c2060f41136516196a01c50a03f14b6d2f562b03e5421f1715ffa80e019e0aaa019206812e162b3a2609ee22110a2eb6048e190aca0cfa5208e60f0b8a0b01f90cee3501a604018e01e2098202ba02ce049a01c2416a01861a1912e2188e1f0ef25e4a27295611d202aa060fe2053e7a552b1d62998ae8028601da0501c201ce138e2d0e0a272e223a3e03a6269e048e1715049e06c10f0d0b09070503c60402aa0507e64a1a04b602ba2137059601ca195e5606019e2301a62629521646471704a2bdd819160a1a08810e06029601da018602c64a04120d010595c3f804069a261a09019e0d764a3e151701d6018e0e0a2e225e3a2906161b01171ce1c8220a1d3e06f901c26502ba07a10e02e60382760703ca01fe045e07ce01ca08da0b1a02da4101a30bde04b203c66a1d05ef7a019e062601923a162e564a521301b241112905e3ade8040101012092d8061601ce13220f0d3a26079a0556041a02fe03be095e760f21079e5207be194a0e0a11230d1126f4f819160a1a210e0d333a0701a627046a0507522e3e4a0181132201f31901ce1d06111b26230d1301d8c80a4a02ea0e0d0b01ca060523f2046a055e019e07ee0d631637151a0b0b7486afd839131a6f01a66a01da02a707e92606f62201920a0e1b09a23a1537217a065209164a06de042525010585ebe803891305a513fe062e050e0a524a221103d21d1a0cee1bb2163e210dee0d0b01920705368a0402ba05b604ee03c63a260f048e3703e2361f0b068de7c80a37260f0d334a072e01ce04038a0501923a3e01ca0f21131527161b1d060186226d7601c90e04e61701c101fe1a5639300b1d21fef8153709ee0e16220bce03e20504b6045605049e0aa60a0605ea08f63a3e1d0b0b06e9e4d80e131a0b068101ca522b29266d018e03d10a02da1b194a763e2163060b7a070296019e0405a22207091603c60f6a37018601ce193a2e560a8639251125fee8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows87_checked : rows87.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows87_ready : ∀ entry ∈ rows87, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows87_checked

private def rows88 : List Entry := decodeRows 32 0x18613520e0d03a622075616043e05072606a2060f4101a30a190b0b01e5f8e80a37410e0602ea3e070517042605018e09220d0f3a1316170b0b09ffd8563701a60f018e0aca0947a204ee24d6043e0523d2090a01b20fa2210bde11d239ba06029201ca01da1a86221a26160e522e02aa4a05130a8e390b2b2cd19c980413fa7a070901ca060e01b2160a0e010b01f8b3a803f607e6050a062e050e04f2018e7622116a163e1907fa1a3705de3a0d267a05a206c652041f9a019e4f5601b20d01ce16811315341d0b02acd9880a1301810e060b0916051a042e0507090b3a4a02e13715170b0b0d89b80413160482612e050e3e265201ca11061d08f201fe19f2151341029604aa01c259071a3a0a251f0102d08998110a0e3e018e2201b23703a12e0d0b5907056a045205038e01c21a06164101864a21110b0ecea80e133a3301c12e018e4a563e02c517220a01fe05c2197a01921a76261602aa6a075e02e6042305066907be0d0f04b6371531250b11d8880456051a5e16060e21130a0b010b62b802921304aa523fd22f0e073a266d2221be0a55fa1b799a018e5e05a2048e059f9201d601da09074a02e604049fba0501ffd206de01d09e4ae602b9be2130de1502ae191a051f3e231ef605d3119207162e0bc63376060957491d078fe8f6d8045602861bfa090b7a2e068a13018d01f3193a01da064a220792260a071601d60e1bf61a0eda0927015327d2bce801da0b4a5e0503c604263a526a0b0d019e563e15161902d3050606ee2201fd06a20a04fa03de2e610e1a1302c62d071d2ffee4c809131a01ca61049a160705962e2522110a26079e06038e3a560481520d0e090705018e04241f01028b89f852130e02aa612e1601862926257a01e20a09ae1a064a3e018e3a01b20d0286029605c2019201ca0428350135d1bbd805f60a7a1a06161501a62118be0e2e0952051cce0409be01860706a202ce221f110702aabfe86a02a303be01d60501c204230eae5604ee5206018e018126151704e61a0fca0a1101e222019e0e07fa162e3a33357f7a30071d02e9abc8040101010fdaf8040f760192078201c206049e01da37188e1619038a6a0a01d6221da21a7a018e0e2e01c102ea079e13092a011f4691f5b8060b6a0e1a03de043a0fae07018e02ba0d3e0881130a161918070d0386ac88060ad60389760f8e03a6041b050e01920b0d5e41370a161913fe1a3e52223a1f071303d8c2e819160a0e018606b2062e263a1d079e04100d0114c5d804524a09b23e0a0608010704908eb80902b304f201ca01c106ee0e070a266d3a3e060503a601d616221301e11a0d018602c601b2029203be042a1f0116fb88040e0507220a060701071be5e8041a26070e0a06070107019ad80a062109ee523db208f2760e018e0402ae02aa070947567a0ac2134086578a160fa23a1f03f6226d264a1be2052e3e331a130286340b3552f2a288060a093e050192041602ea02da56760e10070703cda8b8040f03de4a520b0d260e130a16e601ca01ce0186063a221616ce2907be01b22e038109e31a130927012504aeb7d8060a160e05038e0408070118a3e8060a090e054a0405f616077a05ea0d0f070704f091880d0a52073e22043a0e07090b0d04b64a062e12070b1b91b8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows88_checked : rows88.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows88_ready : ∀ entry ∈ rows88, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows88_checked

private def rows89 : List Entry := decodeRows 32 0x40f018607560b06220e160a0c070503f8c80513160b043a2607156a060e2e0a090f0b0515f8090df74a04e601ca2e3a1f01f926761a0401d60502ae1933567f0181018e061769077a07ce2203c60504aa290f163b210a04fa3e0e352f0d61f8b80296130e330416091a0a0f060c0b0104a188040a050756019e060801070593e8040101011cd8090601da1a04161501920e4a0d5622135201c20a14050d05e1b8040f1a4a050b06160e070a0b070520880401010126e8041a0a07050e060b0507090b070501d804038a6a0706b6a63a0d049fba05b63712a61727b206c61d0a112201a626290e162e0604ee1a1306de29012931eedebee87602ea1a3a16b2029ae216060a260e9e5bb602ba01ce0e01b2059601da41a205f6410f0183fe119e0192070cf65e044a052e09ee0b02c65601a6018e52e21fb652019e02861f11226d27291bfa3baa4f67170295c1a9d84a131a6a612e165e0a018e02c52211061d1b2601e2428e1301808103c60d0b090ac20aca0192043e01fe01b201b28e049e01860e37fe0fcf150daa02ae563a01ca16ce23218246291302cff7bff8062207e60a0e1a3a1616d63752018e0d5e3e2607fa7a041713010ecdc5c802963a1a01fb765bb62d05c20a260cea06ca66d21f0192018619198e15373e01ca0183da078209225bd6019e0401e2757a1dda0b31e60f018e5201ce17061b0e1f1116fe5e271ca615ee162e61333506de3952292502f7baa1e83904b61a3303d210b6160e079e266d45d2138e1f1d4a0609ca0a22411cce01b20b0907055bb6043e26b61ebe090b0d09be5637152e191b018612a66a1982253a522b0a9a441d1710a9bed80401010113e1b0f8111f02e61a1901f31513260f0d01b2090702c676043a09b22e2202da0d0f5e371516061b0e0a1104e63e2a11136dfcc80406c6051a09018e066304812aea01e23e05ce03d2760a3a227a2602ba0e162e6102ce2ff602e6078229011f03eafdb6880e01eb01da336161aa162e2926522202ea1f1a05c2191715028606f603de198e03c609070501b204019e5d0704b202aa0d3a0186131513fa02b902c60fae0676233e274a2b7a0dee01c10a0556018e4f291d15acb4b804562607018e0b0d0e0db6370a16060f010d19ebd3d806160a26210e018e0b5e02ce0507be04100d01018fe7e806160a1a11ba0e01d601fe093e02aa018604120d011cf0e58811060e07a619160a132e03be560b093a224a0413110101a0ddb80602e6154a1a0f2256090701b226047a05073a0a0d0e3e5202fe1603a61d0d0d01c2c8d811060e01c219160a13210f1a26095e4a220412110108bae808f203d21633612e01ce0e01ca26062202ce0a01861a7a01b2151b9a4a018e29de23f216be0728a652042a1f0104c49feeb84a6a2101920606de06e20706ee01da041fb63baa3a069a0b20e60e01ce01e23e01c202e61a02ea0a5222162602ae02da0cee320b17199d9b880e2606c63301b22e050601925e251604d11f3e1a01ce02da15078207920f0185368a03ca0701c201e2040daa7602c6090a0d630bae5605b62701a61f9a03de04ee01da226d07a603c64a199a2f613a019e01c752541d1d1ec585e802c516110a0e1a190cfa2e3a02da038e0601ce038209ee2603be041b130101a9fad8110a0e1a0601a61522da164a0fea04b60917ce05198e041711012290f7b852133533220cd22e2b7a260ab50186110a0e6a02ce560296019202e101ef038a019e090701d609ca045e0a9a430905a20d3a04817602d5119203be1a161f113e02c54a292b0fae04ee0604a73502b33950253501bdfa88

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows89_checked : rows89.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows89_ready : ∀ entry ∈ rows89, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows89_checked

private def rows90 : List Entry := decodeRows 32 0x1860a1a01e261163a0e095225263e4a5601a60404ca2202fe08814702ae5e09076a019206252b011bcbf8290705170e0b3e072256046301814a160b191a2e0751522501920906053a6101860a373924052f0199c8045201d60a090de601fe03c60a8116051b190b1d3e562206263a0e018e2e1a1f011905adcb882902da019e5e0401fb3e0701a61b060f0286167a0b194a0e073a221a2607c90a052105171de7b80408f20a071a04b6060e1613050d010b248ad8190a0413210f065e0916056a0e0d0d0101c8e8040b0186137a0e0a03be5904824a01ce0604f201ca7629221a163a5b3e1d0d0b28aa88042e6a065605010501e0b80a070501a6061a0501860916040e521305221913050d028fd8051a0a3e044a090605220e0b0b010be829038a3508e60de601ced31634a65e274a2311079e751a0382560502ba3e018e0e01d609060501e2046301ca070eae14d201a66a05c2130501f31ac61b053a028622252610b603a60a2e614b1d196db5c6c8161f0b9e2625225105c201c21a01860a1d1310815e3d02864a066a2e043e051bf60e22170504e0f7f8044a5206019e06010505e191987601ca1d03ca040b01ce05fe03f60f0601927a5205160e1a0502ea51223e0f02aa01973a56616a0a37092a05352086a8040a0507090e0607010706b7edc86101d60401a63e260a5e112b018e1a1916057a0e04ca0d07fa0904f2223a061f190123e8f8510701fe1a01921601ca038202aa01e2042601c23e018e02ba060f0507297602ce03d201e15b09a2226a1b0a0e11527a5e09560aa62e4a3711192bae9809061522040186050a0e01b20d0d050701f1a8061a1daa3e050a0408070108b5ace80a01da69260e222e5e07e601fe061605049a3a1a4a01ce3905ba6501920401b20501d3092417052eebd80402ce0a0603be08f6163a76070e0e070538d9f80a01a31d1a01c17602ce26092e01b522110701b20b041705018601ca018e0d3a09064d3e1602d30e0701b92b1f0502bbc8060e3a0a3e05fe040807013fafe8510701860e060a01d63a2202c6041a0901ca050b160f05524a19110502e0d8251a110602ae5e0a1605130e220d3e6907654a0414130103aaf8040a05060905010512c8166a02c101a6064a520a048e5604170e073a120b0509f99dd80902fb1a7a0c81765e060e2652220e96563e01b7190b2d02e62102ea0a6a038a0708f20b04162e4a01ca01860d02ce03c13a06ee34230b37ade816760a0e043e050601a60a05054381c8060b3a0e09760417261301c52e521a01d6070a221615011302f4f80e07050bea040b22018e0296560a52049e131d0b04ca1676075104e625265e019701fe2e0608da1a01a34a2b052b4af2d8063e0a07090f225e411302aa52041a052e760b250e01863a1523161b011903a0e8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows90_checked : rows90.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows90_ready : ∀ entry ∈ rows90, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows90_checked

private def rows91 : List Entry := decodeRows 32 0x401010113dae8650e41170d6a093e04260601ca0507160a0d120b076dd802ce37056f05a12e05048e1a262522111f05b604b619520a1302ba3e09be07ce09060e960b9e04019e0daa01863903c63a08e602e10dbe1563190ef20504aa11234a1601c96a052f05a20e0501a3764f2b1f03e9da980a01a621038e060e09161a2e040d0b0115a5a80d0b0382070e4a0416038e0703ca0a0d02ea028113153a0618070d19e3880d0a0907050e061601863a1a0b040e0707018fb81601a306b20b612e0e07292603d501d611065e01ca4a2201da03ca5601b2041a090705de02fe0a2725011ce7980422050e2e1606019241560a0c010b01a0a804761622390b0d2601c23e0a0f194a05063a01ce0e15011301c288040e0926052e061a160709330d3a21220a11070b08b86a02c60506ca045e10b204ee09b201b1ae3e05af038a0a057a12ba1a0e59da01c0ee223a26522b162e062a051905fdf6edf83e4fda0a03d20926019222049e076a1b049a1709be01a6212e08da04b2098201af5e76041bb201b20602ea01ca560e524a0517191a1d49e205fe0de223952707ce1bf61602e6610bde3a7a0fa94d191d21a6c7c8038911a7353a062e2d01b20903c60aa6233e01fe0e1b191701865b09ae0f2621a2296a050286040b050709a2560a4a4101c20516191a5201bb5122253c251328a7f8a8060b160e3a4a0a22048e018601c51a02ba265e02aa02c103ca0d7a2e0197050db20422190101e0ac98612e1602aa092701b501ca220706de1a0cf65e051332810f19b6069a091f5603d2042315073e12c6524721134a14de793a1d7a7605a2062602da0e0a0de202ba3cca0cd605b63947191f2d86fef83e070e1a19160513213a4a13fa09077a0186040de20cd22201c92e0d0f018106051719560a02c61128111101fadec80402c6050a7a0292066302c1223e16191a0e071114011102afc3a8040a050602fe0601050d9998043af2050a1a19ca060f01a1133e521944aa1d0fe26a2201b526090e162e069a2001193af5b9d8040b3a1a0903e20a0e41760516060e010d02c7f1e804260a075e1a0d0e0181018e0286160610010d038cf5c82d01d303be1b06bd2251072602ba1916019501b25e3e0406e20904e601da03820605a205019e018606eb0d1a527a05ea171902ce0e0192762301e256692b018e3a0a049a054a2e47171f11a0f80391018e3e231a1605524105fe0601d6109203820dbe01b2043a0cd6072228c20bde0f04fa03c35e04f2019202960a4a113f2526090e01ca2e01863b111903bbced80401ca522601c23311071d018e0616051a210a3e22038e071503f60e56051f7620170513a4e80a3a1a04aa040b225e097a060f562603821601fe02e60e0701921a051117acc8040101010181f804aa073c8e3a047a4a07ee2901a0fe0d16410603be0191be15a2520a038e1122038d26092b29ae2e12e102ae1a370e2f052545d0cfe8040101010383c0d8040b01ca3a4a52060e215e08da08961908f21d261622256a560a052e03be0cba1a01e201a625011d03d58af8029606055604068a0a3e094a0d0e2e02920501e2791a3a01fe1622261c051314b2c80906055e0414de0a05d7018623c23e0e5206ca054a03de04f2166a05f63a7a2602fe018e652e61171a01fe02962d0529048ca2e8050a092625028651070e1a19332e22160f04520192070501e2061a170116e5d8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows91_checked : rows91.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows91_ready : ∀ entry ∈ rows91, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows91_checked

private def rows92 : List Entry := decodeRows 32 0x6a26410e0186160903a601da4a042201ce06a2090b060f21130a1a0b0b0189fbd801b1060e1a1903c615018621260d6f0902ea02ba3a042e0522019e331601ca4a7a0a22110b05ffe80a7a210b9e560b090aca02ae2fba0402da04821a095211d2019e4101da01d607be163a0daa060a9a2201ce26290e052e610de65e01a30389380b2b1ae3f7a8390c8a050b61018e05a20e01c926252211061a01b2767a0a4a02922e0d5e5607018602d304175201ca0909e302ce0f2102ea3e6a16351d0d0195859804760501b20908f2060e03de130a561910010d01b4b5b80401010107ec880a16210e0601ce5e01c20518de040e0b0101c9d2a80a1601860f060b09070505f60403de2d1a02aa2e4a0e5e136a190b0b08e2980a0296160f019201a63a02aa03c652043e0506221a0d0e21131526191c0b0d0aceb8040101013b88060a01fe01da0e01ab8a040b070104a38be0e801b93a1a02860602ea0e1dda4a26252201ce0a28c21b19166a04ca5604b6522e0904e60509ae04271f0117e4d7d8018e08ef1a08c6118a2f3a560e0a862522110a0501b707ce19f2651302963e060b09070508da040f019207379a4a0d03820ca102ce5217266a068a089b0ffa5e028616fe019e05a2162e01ce0b14b637095125251ce5d5f80409ca0573523307a62e018101fe01ce1602925e050a04e622066a03f601d6263a01a60e1a01a33e28011f01a09fc83a371a52628a2f01b20701c926256311064a01da1908ba0a02b301a6409e3e0b090e0503be043b7a76393318a2668201c2048e15161901e204e61f05915601fd5e29072d2e04822203de6a01924d1d2b2097a3e8044a1d02ce08e60b0622210e6516191a050a7a13011101b38cd80e0605221916018e7f028111aa2602ba02ae3a05ba04b2045e0bba5201890a0d6a214a15170dbe1a051f3e2b111101d8e6f8060482560a3a1a7a166502860e520d2209073e0f0415130109b6c8060b9e151307fa01ca2eb60a0907050296041b5201c202fe0b188e02c63a0e15019e7a4a5e02ea3e220c8a26038e34c2162e02920b01b21a09390d432a8ae088046306b202ba1a01b2064a01e15215162e0fe203820a0186223a262909960e1f011701ea9ab8252204ee0601ce15a2041603be7a01b220e60d08f601d60ad61a0f0a6a14b607093a0e231307029bc1d8045e03e20e3a0a060801070ca9e87a76054714ce2f05de4a3a2601fd08c61a0197055e19160a069a2101a60d05fe019e4f2201da0401e203de02da08f20b0d09d60281048b0e1701b2049e050604d15205f60192293e2d2e05a10b04aa01d608f653252f02bcef880401c2050701920e0d0286213e1522063a1a0a01b2019e25264a2e161c01170de3b80e1603f501c2411a0d0a0907052204263a0701a60b06160d0710d6d8040b09221a01da060f054a09260d3e0e130a162e14070d5ce80401010131de94b8060a097a0e0382040807010294e58809370e0b1bf62e02ba0ac2160cd6252206f676521a01a926650604ca5e0d0a090dee3a19f204262b0102cf87e8040e1607090a060701070ec8d80a3e4a22060bea0902c601b216040e0505ea0ed2335e160b0702f6bdb8060a220e01a6160408070110a488

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows92_checked : rows92.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows92_ready : ∀ entry ∈ rows92, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows92_checked

private def rows93 : List Entry := decodeRows 32 0x49e01da110a01920e038a018e15222156040b3a0716260601a60507090b761f130762c6880401010104a4b807e60b9e1607056a043a3da60fa21a019e061756130daa7a0a8e0bae03a60a4a2201e2260e07762e01c103c6053e01b23007251390c2f80601861a562101d60d2e1606ca01ce02ae0403f6050e049a0b02aa170181130a019219230d0d6abac8064a090e0b8a03e20401c2018e01ce3916267a41130a0f1918070d0180efa804520e4a6a0a0d1a210601862619048e053a16222515011305cd98041a0e16520a06070107019083f8040b01e22e3a4a060e56161a0a0d0e070706a1c80403be154a0e3a060b09261a160a0e0d0107caa8040a0e074a16060707012a980e01a31a0b58b62e16066a2601c2226cc60a3ec203de018608961513029201ab8a7a06ca23ba07053e042a35011df5d2a5d8390d8b1a04b20c81018e36fa0e09822601862211061d562e170a01ce019e09ae41a27625be119e05520446b60dee073e1bb252e20f4a1301b216197a3a019725e223250b9e02ea2b03ca02ce6101ca04fa09b217aa552b2f01a6c0e5e804048e01bcce049e09330d632601ca0a16061a0e1f01e2222519011301c9c7d9c802ea22110603c61a56171516aa01860f16d60db201ca5e0502ae040b9e262e090b0d09ca21130a049a11aa0fa21d1f3a232503d205ba0e1638131708e1dcf80792060e1a22160a135e03be0d03d201d6078203820db60418110101e1a2fad80596060e1a079e160a1307a60f3a01860907226a0415110109e5d8e80401862f860aaa5602c6065e3a13151603d21a0e0a111601110bedd0c805a20a0e1a0616151352630d0b0901b205220413110141fdf806160a0cee01ce0e1a0b04f201a63a03de04120d0102a6cba0b80ee6049e03d24a0607ee01862b01c926252315a21f0e1da2191a04aa132e0f0d0b0903c60a8656047a04fa02aa0892330d05af02da07e63a01f306f933ee06b20a12ba2204b60fa22902ba160cea6103e206ee01a301da572b1d0ce7b9880617150186566302c60b01c24a7a1b043e15ee0701fe263a6a4105fe0a161a05f60e1f03f62252270d130fc0cbe80389370b8a06e26101e2160e2901a625227a04e61d4a19170a13410f0d03823e076a52040fa22e069a0905a201e55e02aa561517190bc603e2019e1102922505960186761a01ca038e2605063a4d1d1d56a4d8044a0522091a060e2101ca0a1608da0f010d11aa89b8043e07d6073a56060e1081220a1605c210010d60b8880401010174dee84a01970e3f3a1715132e01da01a60b2226561b040292056a090b0d63211365171a01861d0a02b15e3e018e2906162e11170589d815b94a02ae0b02ea2f63ea0e1626252204e61f1d2fba01ca0d8e3c8e0192210f0d3a0923f20508960403c62ad26a01a67a0d0f565e0a76019e1a3e07ee01c20296252701c902a716b22e0601a0fe048201a301ce541d2502dc938f88042e1607090b060f0ca601b20ef201a602ae1a13d60a11222526290e051d01170f91c3b8393e1a0b612e3aaa0e0a7a2522521f3a1b066a15131619f20d0b13fa368a5e2604211f0112a9b6d804049a05165e068a0d05af01da01920a05c2061a0e3e112201ca1a011365fce83901a31a0b09ee2e01920e2926038d1a8a110601b218de0bce44ce1503e221160d5e038a04b63a3e040296225602aa14de0d6301fe049e0a38350b14bdae880401010171fcb8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows93_checked : rows93.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows93_ready : ∀ entry ∈ rows93, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows93_checked

private def rows94 : List Entry := decodeRows 32 0xa1301810e064a09167a13c2043a053e01d6220d01a602e11301ce1b0b0b05b1eab82602ea0e1a3e7602ba13210f0d3a5643220afa0403e204aa4a092e0d0f05ba018e1505fe191b1d0a03de07ce2516019e0601863311171dff88044a1a3e0916060e018123d20a0d010b0185f3d4c803c60e562603d52205ba1f01ce0c820602e6018605ea4a02ae161a090705760401fe6a13fa01920a7a03f603a113522e1931170d05e999f83901a3053305de2e0db20e0a28fa252211260b8a02867a048e01a6063e03e206c60b69520505ba040192161f9a019976019e01c23a1a1537290b07868b98193b0a16210f0d0b09060502ba04262d2e090b0d5256131a04f219170e1f5e223a210d13279ca80e37119201ce01c12e56060a2604aa7a6a01c21d4a1622151309a20f1a18de093a050dee04251f0107f09bc80e01a306ca331a1705062926250b8a221f3a02961601ca15133e4a0d05f606b26a0501da0401a62e520903de0d6321038e0a019e01c236290d2beaf80601c20a1301ca0e5e520902e6261a04100d013588980413220e0d0a1a075201ce060c0b0102a7a84a01ab8a02c0ea02e63a01b2040186049e049fba0e0b0d521df201ffd201bfea1606de1ada01ce0a6a22062602ce02b9be11fe2e6113931a30de02da3c071d15afbae4880401010176f7b6b809373533612e16072902e601da2210d11f051b4a01f3155e01ca01860d08da3e03c604e60eda0476018e730947064c9a1b8a5201920ca60e1b01b21f09d201ce2501fe379a019e2608f2560a1a02aa09501f1f018ffcadd80d0b26018e01d60e0408f201c207090a0611070706a19de8019203be02ba01ca5256043e06ee074a3a0611c6028115ee7a02ce191a0b8a0a05ce138e27ee260e0716226101fb3502fb04aa33072501a0f4b38802910a051b19160f9652018101e20d0b0e1cce5e019e0423049a063a4a018602c62e13018d1706a21b079a02ce02da0f222608e6076a03d230de331a3e563e111d06ffbfb801862aa61a02ba0e2e019e0702ae10b26a02ce113a453e03be260a01d6019221b20d04b210ce01c216b21fa60401ce05de22395e0eae764a560bba1604ee02860296061144291108bc82d802e60a09072e06ee047a2607018e0b060382760e4a1603ca1a051f713a251e07132f90e801e23716a60dd7062e2d048229260e22111f01a63e04ca16154a018e0191ce04aa029639070f967a041ada562b091a7636820bf201920a3a07823a1d0d01d2b5e0a8045e053a520e0fae1b211306b203f60601862e0a112225261a3e16019e188101b2109e370925011f09938498040101010b89c8b80e0b4a079e0502da0402ea01ca07095e06262e130a161a17070d3dd1881a220505fe03812e2d0d8e0e265e7605ea0a0ef23a02ce17041301ca09d202ae01da0907350292066305520901e24a2303c109b203de163e382f0d0cb0aba80401010144f1980482161501eb018106a201da227607523e04028605a20e1a260d03f601ce130a1706220d0d53b1b8060a09070e02fe0408070103d0880a7605de5e060b09018e0507fa040e11fe1601920b02aa170b0701f8d6e6980a3e02e13a0d038201a60605c201ca044a05160e0b02ea170b070ae7f9a802fe01a31a0e02922e02c605c229019202e626760dee0503e202890f3a1321038a02f519f239070a9a17040ca64d2b090b03de32e602814a0a17b65201c2051f02aa22253b02da1603be2f063e018e37095129250d8ba78826371a33060d9f56072901fe252201ca0a051b1604b602860e3a3e0d0b7a038e1d2e04231d0148ebb806ca04d3350bea01862e29f6072905d3065e1602c601c21b19059601b27f416a0d08ba564a1d08c60402ce02da05f6018e47018504ca2113153a0e02d3050a223e25260ed20702e62f068101fb1a01a303e252351f0ed0b398040a0922050e0607070151b4a8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows94_checked : rows94.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows94_ready : ∀ entry ∈ rows94, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows94_checked

private def rows95 : List Entry := decodeRows 32 0x5060403030125b004161a13050b060e05070a0b030901d0043a0a07090e060b225e01ce0c090307a0d004062203030128b0045b6a1a060e0a071609010930f0040a0506210505010290040a1a062605050136d0040a2107050f061a0516110b0e0d030b02b0040e0a062105050102f004060503010310040101010195cc9bbcb80402da054a7a46b60d0f02812e0dee17061a07ee1f01fe2202c6260a0e161e011706c0c3fd880e373502860380812e160606c65225223a1f04e61b19019e4a0ac27a0eda0aca0b560192029601d6040ad6263e09048e01fe7602ba01b201bcce1701b28e1a018e0a01ce230186471f1307efe6bfe82601a31a0db2060fae160e0a02fe252201925e01d61b3e171502d72e3a07fa02ae097a1a8a64e204281d012be8d0d8040aa60501e2090b063e227a0a161dda1a0e1f1114011108e6aee5b83e079735018601c101a6161cce292601b216a614ce1f0e1a1904fa0a1321019e0d6a095bb64a3a0405fe7606090b26b62208811ebe2e7a191b049a1f111bee25522909be2d45251730fcbc880619fe19aa0a0e1a5e1676131d9e1fa601a60b29c6070526041913013ba492e839371a33065e162b2901ca256a0b8a0a0e1b190afa15133e06ee02c6224a760556045203a63a07920b09b27a212e1503e203991b2602da02ea0bf2253c2f1302c9f5d806160a13410e01ee8203de1a07068a01fe04120d010bc0f8a2980403a61af2019e09ca7a2e5e41130a01fe04b2018e1d061122252608920e161a018601fb05375227012940859da8043a055603823e060f1a1315ee0192018e0ec201c50a1eba222501ca01fe0e162e0db62602aa01a33929011d4dc2fb880401010103afb7b819160a3e410e060b3a0186221a040e0d0156d2af9819160a3a520e060b1a4a052e040d0d0103e298a8762eeb01a604aa062e162b295e223b018e565209ca191a15130aa63e01b20b09967304f205ce040bc6357a090b0d02860481134a173a01ca05a20a260eda2528be2901862d2f17a101fb18a26a0e4e1d1d04c7da880401010119b0b8391b9a353a4a2e05f6018e292629de22019ae623f21d1b0606eb92151306f607fa28a6089676525e2a820403ca050701e903c60d633e131609a216e61a11fe0a0290c676ce252701a60e019ee62f617a05a503be0192561f1d0dccdfcba80a131fd60e060b018e01da5616040e0b014bd7d1981622560a0a9a1a063e5e1301810e01c22611ba01e26a019e041913015bcf91b804118a3a0759049a08e60f20815215018e191a0e0a2e2256079a5e06059604e6019e068a1602ae3928012f03fdf0880e22da355e162e0506038a260fea3ae201ce04b601c51a190eae0a17ce21220d3e09198e2d01c20476ce05076a029605ba02ce05a201c702d510da04f21b02da564a422f1166b2e6a811c60e0a26064a11019e1d1a193e0ad6133a6301d60b2209ca5204fa047a052e08960b0a9a0f21165629170b04b9ee98

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows95_checked : rows95.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows95_ready : ∀ entry ∈ rows95, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows95_checked

private def rows96 : List Entry := decodeRows 32 0x601d6047a0e0605010285d0063e040a050503030bb00401b2293708ba02ea4a475205a269170a018e0e6a050b1903d20a865e163a01ca0892091f01ce0aca01d6221526019e0f1a2e1103820505c2063a0f2d32e4b0040b112b019e01c2061a053e22330d7a0913150f167601d60a093a0e1c0b0f029ad004060a03010302d69005060e16040503030ef0050a0e232501da2916050f310b56131a02ce0401e202965e222602ae3a7a2e516a06173924032502feb0040705220616050e0a1a0d3a2e5b1d0f010f10d005070e33043e0907150f312205260916061a0a070515031314900e060403010370560a0e01fe0404aa06090503088db9b0060a0402ea03be0703032d8dd00a13040e0d0b02960707d60cee0602863e16261a0d633a221519031336cd906a0701c90e2501c2040a0526060d070502aff03a07290e0601da040a050a07033d83b05113050e194a0556163a0422090701ce0b31633e060a1a0d18090f02d3d00401fb163701a601ca060f050711224a170e1a0a14030f039b90043a0a061605050111f04a0a040192061a089676050b03074fe6f00401a60e137a02960a1a1606560b490f090503bc902606160a040503030499d0054a390b0d5216070463493a050a112606172913051a3e0e0507091b071517b016060a0e0405010504d8f00406160303011a901626220b061a5613510f0d17090a054a0e3a04676a1501151fd00506160a0405030301b0044a150f060c8a3e0a1102920e0186291a01b213010f5ea8900e0a042e06050303048cf00402ce1a070e3303f616019207260f0d03d23a0a01da3e06225e07091c031504fbb03a061a0a040503031bd004225e521a0e0d163e130a01c2060e050905c6900d1a09070e22044a05072e470d7626130a1606130f051ef0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows96_checked : rows96.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows96_ready : ∀ entry ∈ rows96, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows96_checked

private def rows97 : List Entry := decodeRows 32 0x31018e1d06095e04260a0e050c090301baf01107050a060e050704090901089071073a33067a050e04160d019e090a1d10090724a3900a16050f190b05019e111a042e59074a33060e05262916011501c9f02d1f0e2e4a01e201c907052202c6160526093a0401861107050b065205070a3e1a211b0301f4b004130e2f190b05161a0f0a260907050b06222d13291b0d0f111f2e3e491d01210ad004560e1a490a057a220f060b010b029190051a0a3e044a090605220e0b03090bf0040a09260d0f2e070516060b0e1a110f07090eb004060a0303015005de3e02ae0a040eda254a2907050e02920b01b21617e61a0656019e2201922605890f2d2e11ba27051938de91d04a13160f193e050a01812f01fd05fe2976050ed206ee0e04ee3703826a3d118a04077a3a4902960502ea2e02ce56019e01f91a03be048201c12202ba26090f1bed0192110fe23501a6064a194702bbdfb00402ba52070e0b02da15ba09019e0a03c60612050902fe9bf0061a091601da3a0a0e051356332e3e045e26120f0310cf900e0a02fe162202ae0601da0501ca0905963e76040705b6170f0303ab97d01a7a01da3e040a09267602c604fa05b61d06091601862e11561501e2019e02da018e1f0e241b0112c9b0040701860a0606010516bdf001c12e041a093e0d33110e054a0601a60526160b22018609370a0f3a1c11097d900a060403030104aed0900605fe040a0501d61903c61a02a71106e26d166a2e0e16030f18a4f0510e056a061a01d603a60401fe3d3e0926050a314a01c21601c91a090d1db3b00d0a041a4a560607030501a3d004b20603e2018e310f2202c6094a7a3a0e071a01ce0403ca053e02da766a1609520a1b0afa250d1120ee9011062e1a195215220e01b2043e093a050f0a12090901b6f02643050b310f4a5e04230d560e1f3e3a49521506111a0d160192372201fe0a1f0d1101ddb0040a05060e05050109d003b10f0a0192095e05c201fb043a0532f652170506048201b201863e02e61a0e22fe1622079e260aaa6309ee2e03911be2351703f9350935059498f0110a2d3a195602867604019e02c50b09165e0e061409091cda900a2e050f043e0522415e061b0901da04b209bb019102ce050701c93a03de01a60e028f01e201c21976152b1108f6255201f9164a01ce09a22326560902df019e6a01b1071a45191b22dfd00d160a0e0526190b054a046a060d0b0301c1b0220a051604560604aa01920286019e0e019112050926eaf03176152e09019204160e070502960a220506110b018516090b01d890

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows97_checked : rows97.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows97_ready : ∀ entry ∈ rows97, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows97_checked

private def rows98 : List Entry := decodeRows 32 0x406050301030a9c901613043a0d27220197050f01911715072e56060b4137056a0a0e2652110b1a1f031b38f0067601fe0a06e22e3e7a1a2605220c81161d3a5e06c65602c6110e038a018e02894a0501a30419b60d291d0301fdf5f00604aa04070502fe190a050e2e0d03090b85900513041a0605b6260a01a60e019105ea3a7601fe14030d0daed00426053e060a01860e3a0a01094ab004134a16060a3e0e1a0901090ef7f0042e160e050b063a22070a0b0b015390019163220a091b06170e6a5e019e3a01ce522b117a042309071d3e018626761329160d1a111f0527091b64d005060a1a0405030304b00601a606ee0a179601ca7a4fda0407018615ae0e04aa0bae03be521b090928c39ef03a02ae04560601864a0a01920c030701e1c4900901fe060b112e2d09ca0a5201c222260b018602ea01f91602920f313a02c65b09079e554a0407055e01a60e0501da5602e63d02fe01d61a7633038123053e0296413115029181d00506040303010befb05e0e521a4a160a10ce71070501da4901c2053a040382063e092202961c110702b190f0041302fe0e060a056a01ca0b01090da2903e0296220a060e0503ca040b09011087d00622043e0e05030359b004131a0e060a03d201ce5e0b0109038f82b00e07043e0605030311acd00d02ea041301c505a26a3301b207521a0a160907018e0b0e2205372901c2062e3a1f0523031b15809011130e52041a05070a0f060b090374f0038133222b019e17063a6a071a0b019205ea763704029201d62301fe0a5e1b0e03de65160925110d17bcb004560501974a0f252e0a073501920e0b7a37112206160907051a3a1b09110182d011226a0b043e3a1a0a4a0d0e09060186100907019e9004060503010306f01903a61a06112e0d6a042618c6220296038e01920e018611923d17761302ea0b195205ba3e0a0f1628210303d7c8d004262e063a0b6d1a09070e17317a01ca03c302924a0d04b60a07161b150314c0b016370502ce0402ae0501b20a02fe260e04aa060514090718e8f00a018e0516060e05565e52040c010b018a900602e604038a227604f26a03be13114a3d0a82391a050a048e0596050e3e3a0d2e115b1624031b1bded0520604030301019ab0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows98_checked : rows98.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows98_ready : ∀ entry ∈ rows98, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows98_checked

private def rows99 : List Entry := decodeRows 32 0xa631107019e261901a60e01c21a038e04523a06057616170b0907a6b00452260a0916060e1a072e0b090328d0063a0405de0e06030301b5afd03e1a040b065e05070a0e7a0b090307f1b0038a671a0e0286018e0901a315760603ca051f7a6a250f224a2d3a193e1d1301e25604260916050b02ea2305070a05c201862e01b102965201b201a63c131d09c5f026070a1a040e090656090307359029260e7604c10b0507041a063e1113050b01a90186018e160a1915010ad5d004160a223a018e060e05071a0c03093bb004060a03030147f0040605030103039017966a060b5e2e4a01ca0a26052203c63e0e1a091602ae01d610ce4fda2be6018e01838a3a0d01e4de04019e052d1f03029bd6d8903e07045e060503030caadcf00406260301030ef78bb00501d604038e06070303538bd00e2ab202ba0a112e1601c229265e018e2205961d1a0901860603d27a3a057604ee10ca0505ce04019201a62b1d0310d7f6901a01e201b23a160f0a01920502ce028102da0e1b0906018e03be310f0bde01976a7a029203a6042e052301ce0b4a7f563e52170907f702fe0b0996018609d62622630185441b175ceef0220e01ce0a0652052604109203f60e090370b5b0064a260703e50f01b202da3a074101a60e1a09161504b65e222e0a096a6d0192040705231b0304f1d002da0df76508ba04e60f019e0a09ee01b2062e92041a3a038e4a0b3e7f115e3d19b6097a0e05ba018e22052613fe63162e01d65b051b01a9380d2f15e990d0049e060404030179b8b0045605761901fe03e20e4a0bae0a1a0901ca0add3e04c1220506ca2905a2162e01d1260cba018e0628012f019380f0050186042e0606030306b290063e0502c601c22e1605ea292603a6521a4a762209170a56110e01863a196a02ba070402862526270301a4a6d0040602960401030792b001b20e050a06260501a6040b090108d2f0047a0a07055e060b220e110b03093090160e01c20a0616d64a56040b090119e4fcb0041302c603e23a019e052b52069a0a0de62e1a0e334a220526290f0d01e202da1635078206250153018fc2d0060192110e050a4a01ca3e16040d0b0101adde9006261116760f0a52038e220281330e1a3a07157a02fe0f4d4a092e0d17041305201b0307c6f0060e050a0ae6220d018604073a0d090301c296b02e060403030108b8d0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows99_checked : rows99.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows99_ready : ∀ entry ∈ rows99, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows99_checked

private def rows100 : List Entry := decodeRows 32 0x53a04162526090a050e060b0309338cd0390192043e3a26051606019e02867a01810b0e1b096a0a2e4a6301da5b0199760d01b21a43052201d902a37d2b1102ae3d31210b029cb00e520d018e03a62e01860f0a2632aa2201814a065e069a01a61516313a0506ab019201fe0d079e041b8a0bde0ca61a19b60505de03e2362b0909f5cdb004038a050a02861a04e65e162601b22201c10b1d0709760617112b2e04aa1907920504fa0e2529013799d004260516060a050e1109010942e990160e1a0a0602ea0552040a090102f3f0053e041a5e3a160a05ba0e060c03094ad7b004060186040103039fd01a060403030103f79004060503010315f00e3286050a19209e05a206040c090101cad09ab05e0a3902ba02962e0401b2053e0792560eda0711238606176a1a069a0186522203a6264a01fe1604ee0e02ea352d071b08e7d4d0038203c30e261608da29070522019e079e01ce1a038e170a0c8a01fe04b63a4a0656050704251b010ad58890067a043a1d4a490b2e07038a6a0a01da04b61a0506ee0e222602fe2976163e1105ef02aa24031b3bacf0018e04fa04071d7a190a01fe02ce2201e20616521a4a3e0e1803110bf5d4b01101860e0b3a019e01a64a0401d63e018e2e0a0896220617090942aad0060e04072605030350a6904a2e045e060e019e0a050a030703bef00a2605221a0b1ac20e09ca16063e115e04b20b01d906e20507040ee60d1d15030fcb8bf002ae160401a601914a050601863a0d01e20a1a0502c60e3e01ce2e761c0d0956df900a071d2201c10b06c63726160601ce111a02ba02ea0e0296038252041c15016980d0042e05220e1a4a019e7616150f019103de01e21f09260602860a1302aa1d150304c8b00412e20a070502fe490e05048e111a0616563a052201c117031175adf00e3a220a191a050604520d0b0903058d9004220a06050503030696d0041a050b190e3e370a6a060b090322b00616046a050192190a05018602ba0e030912b5eb9005060403030166c1f00a0e053e0602fe050792717a040d010b7c8cb00403a65616050b6a0e05019e0a01da06100b0305b2d01122050a060e16370401ca0d0c0903018ad9900a071d3e190b5e376a0e0403be091a052e0602da0526161701150683f0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows100_checked : rows100.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows100_ready : ∀ entry ∈ rows100, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows100_checked

private def rows101 : List Entry := decodeRows 32 0x4107161a046a56075101a606634a0a053e2e01e20e0722171105709004220916050a060e052e290b070504f00a075203c61a0e053a09260622038e134a0192191b052b0391561602fe761f1d3e04221d0115e1f0041a0913050a064a2e073e160e0d0707799026071502920463160a093a0601920e1a01a612050b0192d0040e0526060a16073909050506b0290e22170433050701d60186061a113a160a1913050d01a3f0040e090a05160607070107900937040a0605050108d004070a0e06050501300e02d6ae5e018e112e06209e01838a2645be2201c13a05a21a56160a7a01ce5210da01e4de01ca049a02ce07044a0d018601a6019e050f31382f090b8ab1b8d00413018e44f2195e1a860e1159d20601a601d61a1d0b2e2205260a3e161d01173dd5d0b00506040303014ad3b8f004060186040103039fba900601b204075206030353b7ced03505ef1101ca06019e6a265d3e03817a01a61a01e202ea0a02965e4a04b603a619564503e7043a0d09a20905b30501d602ba521516091b0e224113018606de01ce018e760bce11330afd0cf62e4d1b2b03d0aab0063e0405a205018e07d60a050e760e030904b28af0110e260192063a05220406de0d05de3e0a01d65e018616090918b8901a0e02c60a0601c25e3e040b09016d8dd39002a904fa049e06a2038e01e23507fa5276028603d20401ca052f060b560e3a019e0a1709071d03f604c1221486261a02c61609ca114a2e16fe25e23b0d2904df99f0260e050b03c67a01a6048b040dee0d4a090a050f01912f961506093e55761a2204b601867963162e02aa01fe0cd205963a31091f05df84b0061a0407050503031ffad0018e160a03e20a9112e21de6060482521a4a041305223a028601920e111d0d0906b5c19001fe0a1d072e16060bf21a0e03c60b1906f60501c20416110123dbf04a04b204375201e2060b049e0e019201860a1706b2071d0b5e1a563e290f16261105ef05a2220be928031d2b9eb005070426062e090a01b26a3152151656220e5e1a3e0516031301f0d0040603be0401030180f8edf00a820f06f62608c602ea01c13e1d1a05de04ca3d2e01ca16050b01d902926a520401a601e20cd202fe5b4a0f07a65e02c656091b0e0a2ea62205273a04e619a63701c2019e0646171b05cdcd9005221601ca0e1a52133e33f6060f260a09019e07820bc6045e5608f2190b2d7602ea01d63d25130b06e4d6d0060192290704aa22162e1d1a0186263d05c2110e050a4902e63a04f2041d170125e2b0019e0e01da0a191622da06f60407920610090307caeff02207a61a07ee1113053a79267a07410b041b56060a02c6310f055e4a17019202ea0e049a766a490b452b162b1f092a9b90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows101_checked : rows101.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows101_ready : ∀ entry ∈ rows101, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows101_checked

private def rows102 : List Entry := decodeRows 32 0x90602fe018e041605070a0b05050690f0093e042206164a0a0909050522900e02ea5e1b4a2e050a5926062202c105a201c50ac21a02e606ee1601863e5602ce09018e3a0b0402ba01a66a02922e1d050198ad900452160a1a5e060e517a3a0b010b06cff00a071a019e0401fb0506090b05050882b00906053a040505012cd00405ce0a22163a6d0e1101da1a52060f010d08fb9009063e0b041a05130a09050531f004018e6a07110e0d1609130a76060e0d013cb0040a05060905010502d0040a05060905010518a8ac900402920a060e0601050187a8f00e06260a0405050101a3e7b004010101078fd00401b201ce06090f0d0ac20a07053a0e1a10b64a04815602ad262213162e311f011901b78a9006520a567a0e040b038a3a090c070507faf03a0603825e040e0a01a37a0b050509d1b02206050a0405050135d00610ca1a0a050e043a150192019e0e070501efb4d0063a391a049a2e04038e018e0e0a0e07050ab4b004161d07028602ba261a090e0a06de06100d010cccf02d071a0e0d22414a0401b20626050a111b250f295201865e16331d13091d170546906d220a07561a040b0e3e4a02e6060e07070e8ad0690a3a019e060f22072e4a2533711a05167956050e410b0d26095e041c05174eb00906050a040505015ef0040e0507110b061a2613152e1622050a09110d05049025560a076a0286047a01c54a0909d63d7602aa2b160b01d91b050c8a0e223e260cd60611d22e311f861a029201d62e072f029af8b0520602e616040e0a2e090a05050ca6d002ea02ce050e04049a56131626063a110a038e13050b0ef2900e060a01ce0406050152f00e5204068a063a050a090a050510d2b0253a0a7616018e040b0537090f06221143052e0e1a3e074a1807115cd0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows102_checked : rows102.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows102_ready : ∀ entry ∈ rows102, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows102_checked

private def rows103 : List Entry := decodeRows 32 0x40192050e0901e20d1611070a02ba491a3a1f264a0616011304b0d00401010118b0040101016ce9b0041a0e16090a0607010704ddd0650e111b0d02923a131d260401d6053e090a1a01ce4a071601ca061b0b0d05dd900a3a0e7a062609071a16040b0b011ff00a070e6a06161a0703ca0f040c0b0106b3b0045e560e220b063a114a0a0b010b23d0040101012b900401010101f00a1fd605a53b2a822e06c606079a263d2302810702ba1a05de0de2053e03910f02ae5e4e8e018e478604e6041492560eda3a6a6d0e764a0501e27906f61d137a220d2702aa04aa1608a302920ff6351f3951251f01aa9ab4f00192118a01a606b2042e4a1307e93e7a0292110a5e0f9601d909ae0e02960481220d265202ea1617ce0602e61a02ce038931051f07b39e900aa6060a01920407050108fad3d0040a3a064a05010531edb0043305132237ca0601b25e0704ca16491a0e520a1401110a81c6f05e01e20e1a06160502da3a3e018e222e0a050c8a0415110137dc900907050b043a45130a089601862601d6060ad601f34907ee0e073e01ce0d2206de08ef162e01f14a1a077a2b052543b9d0042e051f0901d6060f5101860516191a0e01a326560a16011302f7b0062e3a0a6a2709d62202863e1d7601c26f0507108e01d63d4a5e02fe3519920406f60507292286250e0ae605ba189a1613fe02aa018d3701b2230d2656019201a609ae1a16be03ca01ca019e4c19290d8bf0b006170292071a0e3a098202c605fe3e560409ae764a0902860d038e5e01d60552490b018e03c62e220a2602aa06f31602a331320d1948eed004068a018e01fe1a06c6060f3a3e05161901860e260a220d180113589a9006220281130e0b19163507515e253e2e0a01b2260401a67a1a01e21b130503eaf003d20652220406050162cab001c2061a0a0406050104a4d0041a260a019e02ce060f223a051601d901b20e5201a6160111059890040a05061a0501051cf0765e0a0e0602c60905ef06c60de20401e23e3a16140b050fbccad001860a4a2601852205813a02e61a4901fb05563e0e067a0892762e01c2040f960cf6019e16251705568eb004010101689ef0040b02926a2652060f1107053e2e1a0e01923a160d7a01860a052701911d011904c4900407be06ca567a5e063a1604aa02ba0b019205ce0e028612d201ca019e26520a222e03b102ae1a073929011d74c0d0090a2202aa044a5613093e060e1602960511050b0588b0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows103_checked : rows103.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows103_ready : ∀ entry ∈ rows103, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows103_checked

private def rows104 : List Entry := decodeRows 32 0x405c2051322160601924a070a3a01d91a0e1f05c1260d1701131ed4b00401010101aad01603823a03ca520f0d333e03e77a17041fee01da19b601ce1a250f0ff6070a5e19560dbe6a02fe22019d2602920e052e03b10b01d6064a370d2905f9e1d0396a050b0191172e2b562602aa227a3e01a6018e16019e650703d10f0afd0b0904aa4a17042f02ea1304ca520d0e1102fe0a06de4902c601e205ef08c6760d271a3a01c257065e01d507394b2b25218fb00a0702ba160d019e01c2376a02da043a051a5909e32501d65e05b61501e22603f61d0606c12201a64a290e052e03b10b019205ea39350b29288bf00a01b2110e063a4a07051a040c0b0101df900a01ca110e060b3a07160192040d0b012ce7d002c62e050b1622050e29260d01da01811f1d17494a0a3a01d10f063301b9132d029204760507019e1a02c55e114315231931250d01f9b00a1a110e06760916029622040c0b0102adf006270a07110e0d0b09163a52042e051a09333e0f260715170d0b0d900403d20513090e01863a018e15ae151752d91b13fa0a08c6220bae262903be162e060b1a07029627012579c9dcd03a0b0902ae04ca0e04019e05562e0a0610070705a4ccb0060a094a0503e2040e02ce1302860b0d10070706b384f00d0b090e052e04038201fe0701860b252603d206ee5216191a07ce0a5622061f071323ce900d0b090e2252044a048e0382390a060f07070793b2d00401010127e6b0065e0903ca1d760406e24a07090e253e113a651601a91a050a221a07113096f0060a092202860e04080701028c900401010109ad87901a02a70a8e3a3101ca01a6370e260d220481038709a2564917049a071176060a0913355e047a523e01e9038e6d01927107018e161901da0504f741232e2701c90701e202ae0e9e0b09d207094c1d1f3485f0562201fe0a050982061603f507710fea2506de0902ea7a03de041a3e3702ae0b0e2113073f80b0060a0e13054a0407070102ded004018e3a0e05f63301d6018601d1220a1701fe03e209ca0602810f5e264a1a162e01da02e64503de0929012546b5900e0a05028606163a2b111a6d019e092e1d01ce041411010387f0060a221a01c2520408070103dab0062e09070526040e0513090a0d0d070714d0040101010b86d9f0060a0904b60e05f6040907013dc1900a02ae01da4a060e0901b2160fbe040f0b014abad00601ce01b2072d3a040f2e018e090b0d02ea0e16152601d91a050a41220d4a03b95601c5240717039eb0060a5602e63e01a6040e05038a093a22100707539bf0041601d6070e0a0608010703cf90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows104_checked : rows104.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows104_ready : ∀ entry ∈ rows104, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows104_checked

private def rows105 : List Entry := decodeRows 32 0xa161103be0e0b049e01c22209ae040f5e038e26019206170b0715f390042616130e0b063e11071522491a050a4111011179f00a070e16060b06de3a1a0f040c0b0104a08ef0060f01a65e01d102ce0d0b01da135605960405b6050e161a7a3e11070a6a191f0d0d17d4906d0a520605f65e0401a6054a0e01d6161007071cd1d0040a091301ca2e06080701019fb003ca0186113a060a0916019e4a042201c5073e0b1a0286760e521a0b0b2080f0040b09161a02ae060f0522525e3a2e0e018e0a1b01d916070d01b29004070e26560b0186134a0f0a1a0507090b065211223e5e1663355b01811d0b1101d7d00416050e1a0a0607010709b00e01d61a5e10ce2e16060a262be6220996018e3e038a01838a1747863a04fa0f2504e601c201e4de0502caba042d1f0106d38488b0394a350b3106c6160601922602952201da118a04ca3a4923ba01a60705b607823e06b201861301ce07be0405c2055e092e09b2019e6a070a17760fca1d5b1d8123522727895601b206e2019102b71a070e511d4f258096d03922fa01860b06de2e2d0e0aa60bea0d22415b1d1a018e176501e2329203e22501923e077576047a01ca01ce090b066311070a5205961b02ce01974a230d079a297f162f07be2605fe3a02864c2b1f2ce5a2900401010101f9a2f005fe0a0e1a066a1510ca11520d0b02ce05ce050292043e052201da01fb01a64a3a07151619139a048e5b02ae2c11113287e2b03903be1a22019106a2160e2e2606048201860a08f61b6a3a157a02910f02920c8a3e03a6050a8204281d010296ccd039071a0b062e160e2906f601ce01da410a01c53e491715520296220d3309260509be04231d0102d1a09002810a02861b06173e6a766302c50b220192054a04019e01e213262e0d0f11071517491a1d01974103d20d03ca2952165e3101d635070e37111f0ed4f01bb208ba2cda4a04e61a160e5e26019e22048102fe1d3e09ee01f30a01b2110f0619920b8a2e920cee038a042c1f0141bbb1f02e01f33e07048e0e049e560907fa051a040fca07e60704b609ae257a1103f60a1606220d0d02eca99039070509a201912e160e0a1b062205ba03a67a4a1902da038e071103de1a0b090701862604251d0103b982d0040101011396b049160a1a4a0f02ba2202e61305029604139a01ca0286690b6d0e03c60703f51706210d0d03ecf3f00404ee221a7a0b060f1107157601d907be3e0a03a63a02c62601c90e161d011715b7904a0a0e3a061665261a520d0b0901a6079a3e0413110119f8d0042205133e330d1a115e0a1626760e1f414a061301130190b00402e65e070901e2250f11160a02ae191fee1d06018622018e2603b90e052e04ca0b1a09ae05ce27016b4daef59039018e1a7a06038201fe0e0a260d2201a67601c51606f610da2e3e09a205f62501c25e075623ba0428290103aec7f0045204ee07260b060e1607ee0a0d010b04899ab0042701923701ca330d6316070a0296491a2e060181225617260e3a1b011716d4d001ca0a0e01920ae615ca15671101a6250b59018603e26a0401d6049e134a07be3a1602910706ca019e11861b1d5602da3e06267a038a07d62e08c6221a07393f112b04c6c3900a07110e0602aa165e053a040c0b0119a9f0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows105_checked : rows105.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows105_ready : ∀ entry ∈ rows105, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows105_checked

private def rows106 : List Entry := decodeRows 32 0x40cf6051604ca05c2066311260a3e191a0e5b4102ae0d1701130199a5f00401010106d5900a01fe4a0e2516018e079e47a2019e045223d21b8a01b21fee060f3a0ca601da3e1a220b0d1de0e890057f29262e225204aa0e3e493a4a07921105960d166904fa05ea0fe20401d60507090a0605b603ca1a02ea2b170b01a5ccf0520756019e062e0502a70a01ca07e6234a028f05f6177607a66a07115e2502da090705a202ae040c823526093a0d01a608f64315018e3e531d1a038a220d069a160e0ba52f3110b6050714924c291d01c8bbb00a02ea110e061a2652167a040c0b0108dbd05213c2040701fe4a0d019204aa3e0503de0616051a01860b5e0e113a0a1d0d0b01e086903a0a0e520603821601a6018e02ae2502920907051a0401f3038e2e227601866311071523110b09def004563a07090b060e26018e0a0c010b0be5b00426410a1d5e061b3a07110f25525907053e0e4a1a37092e0d161107151d130b41d020d2074a33062e7632866a260d223fd20a0502864958fa0e209e799a068a05a20b01d6520509d2045601ffd2074ae603d23a01e2115e15161ef61b055b0bc6235505ba293e2d02ce29ae04821a02920950311d04dff0cf9002960e0bde2e47ce3b0402ce1bfa01b27a019e0d52113e15018e079208e6050605ba220eda260a13164a3102921a23863a31071f1ab6fdf00d03e201da135e20aa0405ba520709470626110702ce3a0e01b204fa0a41220d0f028601c2162e0191331a05b6092e07291fff98b00d22410a051a191615070e0482062e09260501a60415130101b286d00982671a3301912e0e07e629260d3e410a01861b19162207069114d206520904fa05c20f0425250123e0fd9001a60b394a526a0476050e01890b3e05ea02ae018e0a562e1b050602963a08962629221609ee07f101fb1a0703a62e071d01c6fff00401010101f0f2b002da0a6a1a03c61702860726018e060e092e03de02ba0401ca225e090b253a01b22b1516019e0186053e05fe2c11110abcd002ba3e6a0a312e165e1bb22604b22252060eae10ce05890e151a01867a0d0b3a134a0286042525012ee1a3d0065e0901e20e02e60408e6051a090a0d10070702849db0019e01ce0e06de312e161a296302ba22048102ea0505c20be95e7a029601d116d603820a4a527601ca0401b2260709049e256a11063e01a63a391d0d02bb81f0040f0537090b0652710726162e079202ae0a0281220d02da1a01d60e763105ce563a092301250dd990040e09b21301c20a0609010702e089d0060a090e01b222040807010fa7b019160a0711019206520389221a260403d2050e018e0b0d170d0712c3f0760a050192491715061a5e3e260901a30456160186056a090e25019e22071501da01a923110d679010da2b038e1608e62e1fda0702992601b22201813e2d1a5e01a3aa0a071101ce0e0b52067658fa044a056a560b0d2e1d0737a1c1b004018e02da070e0a0609010702b3c5d0043a4a0e090b0d5601ca3e0a261601a607be060281220d1dc2290792052e02d1049a1a7a038226011d02f4a590063a09019e0e02c6041601c201da02ce0a02c51307071097f00a5e11018e1601a63a01a31d1ada0403a60501ca090e255211071508f201a922050601d60186048226293e6a2e4a0bab1a05a202fe350b1d03a08bb0590705a5018e2e079a3e07292601fe1776060502ae039904f2153a01864a07e60b0907050e0456051309165501a61101bb01d652491a051f06ca04ee5e05d30a01a322432517128bd0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows106_checked : rows106.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows106_ready : ∀ entry ∈ rows106, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows106_checked

private def rows107 : List Entry := decodeRows 32 0x6220a3e050e04019e1601e25e0d070502d0b0040101010ed0040a04aa071601e20602c606915e050b03de0cea03f60e05812201ce1a091f562e3a22011941a5d00e370a160402ea3a061a0382220d0b0102ebb004163902925e0b061a050e0a0c070503b7f00506110b0d1609260a3e040b0b0113900401010103ebd004164a0e060a05070909050515b0040e0a060905010519f0090e050a061605070409050501900402ae054a090b255627b201861514e7063a01ffd20a5e220d26520e162e019114921a074ae626011d219f94a9f00bde01921a06b20604b62d0e0a02da02ea2216b25b47ce6a0e9e1701ce78ca05963a05f607be0183fe070503ca043e5d3702c605c2018e02ce5244f21501f3494a1bfa5e01c2231a86262901b216049a312e3559d27a561f4301b980f190046a01b20701867a0605ba02ae02860a2621822ad65201ce2a96220d3a290e162e0191331a16da3928012501dffaaad03901b202ce330a916a09ee0e02ea5e0d2301810a1d1a2e4a16aa0703d101a6250b09072602da0456029207ce13aa0b060f049e07151603ca01da1d038e06c6223e018e293a52462b1709deaeb076060e1b0cea17150711632502920183da01b24a01fe04019dbe7a1331e63e520f5607153a5e1b15ee224103be06de260a7f162e3109e31a119227ee3c112501faa6ebf0040101010af0ff90410a0e1a19161507110f0609be3a3e0522041211010d96a0d004262e06de09019e2501ca6a05de0a163e1a0e064115011149a8b00e0703821992062e167f0b8a2602c622560a4a0390823ce21a0cee01c21102865e038a02ea3e0503c6043a350702920b2aea0f05ce7da20982527a3b2f0d02c7a8f9b0520fe215761102e602861a198e03d2056a044a0501ca090fca0d08e601d12e07e601d63e0dda1d0a018122562604b60e1601ce0609ae0192019e393b0d1f0e9dcdd00602ae01867a1101ca01a60a6a3a0527de042ad6050dee090b2501b23e1a05fe0c82194d9e26560281220d09ca520e162e03b1068a04e62f96393a0d1d119d8d90390382052601910de21606290bba01c2227601860e01e203be7a15072e0f10850b018e4f02ce3e0401da4a13090b0d6352071a17495e1d0a02fe23068a3d25135feff00401010113a0c3b0390bf204aa6a063e160e522603c6018e01a60a01b22e491a06c606f611220d0b5601c23a018604271d016b93d001fe03f6410a0e02861917079a0706ca264a3e2204b2051b045e0501a3090b0603d203a601e203be161a02aa1d1f028110ca049e3413130181db900401010105d1f00a03f67a58fa1b9a0b29de070502e7b60401f30536960902e603be4a06ca075e02ba16521d0633d62203de26290e0195962e3101e21a0a8e56390b1d0382eac9d004173a01a620e60b01e2018e02e60cd201b20bf20601d602da0a41224a26290e02aa1607a60f961a5e03892b012510e8e7b015019e01ce0f07820b590bc6054982042602c65e0952060e01a608f20a0192491a4a1f412216260b1314ae83f01502e61102c6060b3e04f209ee4a042e5207560a02ae019b1102aa019205ce191b01c2028f0281221609d601ca0e6a3a2601fb1a01bb02ce380b2571a790043a2d07920901d60603a65207049e4cda02921a1d0a01816be60c8a264a0e018e221607be35073928012516e0cfd0043e2d049a090b765603be6a15018601d9161d1f2e0cee22260a0e0286019e064a1a073924012f7ed1b0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows107_checked : rows107.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows107_ready : ∀ entry ∈ rows107, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows107_checked

private def rows108 : List Entry := decodeRows 32 0x4a7a0a6302fe2602ae0605220452151609560d0e01ca133e180b0b12b2d03a06050a0405050166b00401010103c987b0060b048e3e110e0a172e0702da1a043a055201926a160f1103c30503a602b91f0d0d13efd004019205064a060105188790040a1a07094a060e11160501fb190e010d0185f004167605ce1a02960a0f1122054a066a01923a02c13e02c526090e01e22e311f01191af1b0090a7a01d60416651a0952060e11372210050b0195d00476050b0601c2018607261a0d0e110a0511050b01b5900426051f0922060e0a37050b010b07f07a069a1a0f07a62e1609a2092606220de60734a66a0a0e079e01fe03823302ba7639075201ce04271f0148f984b00402c61bf602920902aa062e3a02ea06c61601a91a06f60719812203be267a0a4a01c206de10ce0e13762a011d0395fad007e9130e274a2e1604b2560f0a234107051a0604fa048e01a35104ee01e50f5e3e01b23a04018e018d0707820daa0d0b1103c6019201f379260982521c81226d401d1303ebb6902d1f393e02c52308c67a051a191601e201c21104b604038a090701ca6a065605fe072e3a524a26028f02ea048e05e91b65019e4122250b09070e038e0a3d171915aef002920702aa0b0401860501b23a03e201ce08c60e0a01a616191a01c20602e61f051104a59eb00401010117f0d0040a050602ce0601051cf49004760a0709225e2e3e135217061a0526413301fe0f4a071601863102860e5b6a20011d01a0f00913751b062e160709264a225610ca760f961a1701c5018601ce0a860d32f2018e0e3e6a040a02ea3a395e3d2c290705ce9df0040101011f9d9026220a4f6a0aaa1916053a1101b202ad3e018606de0401c2064a050702da01ce01da0382115b051a0e29130d25e6d06d22018106263a043e05520e0b01862e095e0a0f1615130101d2b0041604b6135e02ce5602ba091a150f0609ee221f0286520e3a03913e019e174a0a0502e601c2260d112a9ff0040a52060905010501eb9004231507390192063e3a26050e0a019e02867a01810b221a096a162e4a6301da5b019923012b029cd0040a0537114a060e092e1a0b160d0d010cb04a0a1a05fe5e2e0e071b9a266d2241562d1b0606f605de133e3a6a089601da1615029604241f0106d0e9900a060501d6043e4a0e090a050524f3f001990a7604fa041665049a3901ca560b113707fa3e061a052601b2220e1d05132cd6b0050601990f3a2202c107053e040b1602862e02960a0f019201ce05261a01f30e074a5e0d24170701f8d0592204038e01b22f051f090e5e01f302c10707821b01a9564552117a060f09068a050b1a03d2018e3a293e0d2304ca6a0502fe191b650701a603a66d260905de052e0a08e601921609491d2b31f790040f0506226a0d560a01a32e3e191a3a0e160192019e2609521d0b311c01190295f0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows108_checked : rows108.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows108_ready : ∀ entry ∈ rows108, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows108_checked

private def rows109 : List Entry := decodeRows 32 0x3a0a051a0452152622079a6a0e01d6070516061311010d91f015371122040b09073e1606630507090b0d5e0e130a150b0b4990060a09be070e760408070102c6bc900603826a073e0f0404f2051a5e0b0e2e52160a13070b0e98f00633091605560402860501d6091a0d038a0e3e0a14070b1197b0040101015fd0041a7a070e0b06160186560a6302ba0f010d139a90040101016af0043a2207090a060701070181b0040a0907260e0607070105d00a0602c603be0401b204ee14923e0e050503fecf9ed0040101011699dab004ca01926a0fae0401da050705ea04b606018e115b3e0292191b0e2604e62202da5e29c22b162e0a7a1a15ba07822e052f1aeffaf0090765260452050a092e3a56515e0501b24a1a05fe071081220601da02ae2b163331018e019e130e28051f0195c890315e0a2b09263e0b411ac202aa01a60625b205760cf6470d0fbe19b607153a0401c205019752049a0d018651377a17221a1d37ca02ba03c605b64a02960e162e11d14219191e84d4d00181220a1a0604e605028f110f0d01924a0c8a055e040b01da07093a3d0f11133e1603e21b0e7602c129111101a794b0091f019e038a044a263a0a8601e2220a11370552061a1d089604f23e018604e6090e162e01d626051901caacf00a3a0e1a521605264a0f065e09070501fe042201c22e2917110508e6900a135627d6108e2e160e52260622414a3e02ae5e17019202fe3a6a1a02920cfa1992057a04251d0127a3d190090605330407a61a09ae0a0b050501dacbf001d622018109a20e5e061605b603a6110a038e3a3e0702961a041a13010288ceb0160e094a6d22563e0a028606170576116301b203f61a2604e603d2040b019e01a6092217050bc0d00a22038201a6043e05070bde1a060e0192374a161915050d02a7df900e524501da310b16019e091a0a7604810701ca3a01c201d605222e0f0407923e6a0502fe062525010cedf06d4a058102ae0e2606161a56018e0f0a02ea01ce073a01ca041913010fc8b05e060a1a0405050156d00e5e3508f20a2f050601e92605c222408102c6018d1b194a01ce11cb01b2029606c652290de20528e2041607ee01e2090db63e0f15a23a038e6a02891b1d070cc12325029202f97a052e56018e1a32f6019252252f2eb5dff004160a0f960911c6060e04fa019e050f010b0282ab9003de04c33e0296761b193313fe26028604fa066a590705560402923a0703e220e65e0e1112ff01da038e191a0a4a03be22160b018e049a052e01f13b131902b8dcd07a071505de0401b23e1f090596029216516a01fe05a2261a01c5524122063a03d20e050b3105c205a5130a2b05250dccb005163a0e064a09070a25b2040c0b0102ddc1f00a060504e6042e164a01860b05050f9990

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows109_checked : rows109.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows109_ready : ∀ entry ∈ rows109, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows109_checked

private def rows110 : List Entry := decodeRows 32 0x410a0e1a3e1282151301e216062201860703a65e041511015bfd900401010103fff009be4a08920a062e050e292625220281019716049e3e1a150bb36a767a0b56430aca3a04241f0111eda4f0050e0a261a2241061602ba1902ae02da04aa76634a058b09430508f6041d170163ae90041601b23a090192060e111a0a0d010b78a3d00413110e0d0b3e1a055e06160507092e01da0f11260a160b0b059db03a01860482133e0f040b09019201c204ca065204b2070a821605960e1101a37604c36a5e7a0a05c102da4a261a2b052e02c6029601da01c722390d1d0186b6f0066a7a37110e1601d601b202920522043e1a764a0a0d0f111303f52e019e1e0d0d05ec901516560f02963301922202aa4a042603e5070901c20d3a116a0a3e1a520e060181210b110789d00a16110e060b1a5205018e040c0b0127b0060a5e0701da05f6040e01d09e03d2090b0d12070702ecdd95f001a6131a0b0e0fa2160701c9263a2201b2061dda01fe192e0a02ae113e04ca0b52078204e64a04079a05019e3902c60d3029070fede5900401d6050e090a0608010713998ed009131a038a310f16072911ba252207811f7a02d319520a0605965e0d6a3a2e0e019204231f016aeab0041282764a18a20a0609010715ba97f001e20a01921a061604f2130e06b208f60b09072e220416110177b3905606051a1901f30a03ca110286550b2622757a040f5206e209334a01a60dbe131517191b03e20e02c6018e6d01c202ce3e162e310b353a048e3911250190c4d0060b090e05260402aa0507390a0d0e070706a4b006160a130e05c20d6a2eb6070504b604100d011c8795b019160a37028605a21a0b03a65e0501fe0403ca02ba06560b5202d32e3e0e04f23a0daa0996038e01812202c526048901922d320d17019c91d0060a090e0ad6019e0409070101bd819002861a1d2e0604ee1607290f2522048e0a352603ca176537113a0d0e524a5d1b04211d01089bf006176503e71123069a0a09073506ca0403f602da018e0909ee3a5e01b20e221605f6563e019703c115a201d626028601867a2e1a520502b309390d1d01d39fb0410a5e0f191601ca2e01d17a060b2201ce01863a040e0507091a3e1b11070997d0060a0952050e040707010b8f90060a0e262201b2040807013df00a3e01d602da060e16073db221d2040f0b0121948dd005070a266d2201c216051a19049a1504b611565501d65905f67a2e043a7607049e3e0d1771374a08c61904f205064123038d2729070e36171701b8c3b025221bf60a0ac256193a7601b2713f018e04fa090fbe0dee0e0401fe05076a160606ca1102fe03f55e191a05049a4a2326018602990702aa2e3e01ca350aeb06b241132b01dfaff016131a4706565e07019203d20e22410a03f61b01b201fe15131103c6018526393a05520424250109db9002aa131a0e02862e0cf607292606138222068a3a1b5602ce1502e66a16823e335201a602c602ba042305ea165e03d20d4a11038a0a351d0b01f9d3d0040101010aedb0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows110_checked : rows110.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows110_ready : ∀ entry ∈ rows110, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows110_checked

private def rows111 : List Entry := decodeRows 32 0x401010141d9b0041609071d230a6a0526090e01850192113715018e067602aa1f22172e52293e4d3a31331a135927071d02edd0040db20fa20701ca0b0d02fe0a8e05de01860f1607fa050a01812206261a02ea052e310e05130927011d0ce0acd0060a09059606ca5204160e05b602aa04f20d12070746fcb0060a165e0e1a0407070155f4f015377101c201ca0b1a2e018e6306264a07090b04171101eb3a56190f051f03de221603820a0702ea0286313301920e52300b1f03de90060b094a02960f046a1622090a0e0e07076082d00913050a316a050716260e3e01811f019e4a193a15062201861a0b038902ae2e0192042325010496b004371622060b01fe0e263e0a0c0b010586f0040a2207051a06760e163a0b0d0d07071c900e3a1a0b04fa2e160602da266d2258b60a01da4a01c23e02c601e4de018605f60d03be7a02caba056886042b290113f98c9990040101016f80c3f06d2301810a1d1b0601866a13520f3a0fae428e760519a6045e049e7a0901da01ca01d6038e01ce154a1917b61d1f4122263e05ea0e162e3104b61a13393d13290186afe6b025018e41060e08c602ea01e203f501d656019216aa0a16d6075e1aba043a5d0709520d0f11aa038e150b8a191b2601970181226a02c6290382164a7a2e1a1307a641132b05ebe8d004010101019697a790162b4a018e029202ba02aa0c8a2e1b0601f31503a6079e0e0d5e01c20a820501ca0401e20507093312a60f5209db221719038a02ce0a766a2526292b05a20ef2313a1a02b307be47172906c3e5f0040de60aaa070e9e4a0d6303d210922616061a0e0a415603f619011307f3e0b0160e295207cd3a01ca1f1d1a221715019202f1260d01fe094a01b2018e043e02da019e090a01e202aa113701c217061b1d2e01813417112bfed02eb601b2048e0292312f0aca2b0cfa27062208e60a1d5e0b8a16152e923e04b60cee7a69038a01a64a0401ca018e0701e20b09820f02ba05bf02ce17049a11aa01c206f60181233a2601860e1a2e31019e12e2038e188e57291f01c4b295d0043e02aa0fca0907a607e603ca4a130a1704b609be02ba0641226d2605960e161a310b3a03f65627012508c4fbb00417b605073a0b05fe0f1a56153e0601a61d0a2622257a290e162e01e20b057603892201250aab87f00e130503f602da019216060a6a252241262e3e195e04e60186111a0d03d209070508c604241d0139c39006160a37760e0d01a603ca029601fe1a04110d010bc6dbd004038a0504ee018e0b060e05c21a0a167a11010d40a5b004221a0702fe0b060e11130a16760e010d4de9f00401010103b1900a5601ca0e0628e2090723f23e040e0b0101e88cdfb00e3e1a0b09a203c63a05f629266d22410a7a08f60642c65213112e160b4a23ba06de21a604251d010a8bd7d03901ca1a6a062e1bb20e0a3b3e22411f0dee1b197615160192260d560907368a0186044a02ba5205b6029204ee01fe03c6133a331d0b0c9bcf906d2203ca1f0e5e1901c26501c74a520d05de2e0701ce01e2040b8a16260901b201920f3a01a33e5601ca1a1d0a412325019e2902a74d04aa0605963513393e131f43fdf009ee0a02c61a163a2201860bce02ba03e225b2096a04b67a0405de5601d6090b049e0e0aa63712f501da065205ea07be08f63211110dd3c9b002da131a0b31174a0e76260606ca410a01c522160596155e7a0f0d04e602963a019e1704241d014bfdd0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows111_checked : rows111.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows111_ready : ∀ entry ∈ rows111, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows111_checked

private def rows112 : List Entry := decodeRows 32 0x401010103cbf1d06d2601810a0e1a06038a02ea01b23e220d0b09071601a60418130113ffb00aca079e110f063a161a24d60fbe0414d23e52090b23d20e111b8a0a1c0b0b59a2b8b01504fa2e520608f6160fe2055e041a13fa01d67a0b0d0e11130a1a0b0b03f0e6d016137d33312f07fa0e1a06b26d2205de02da3a26b61904b60a137a12bf05a20b06c602ae52049a0412fa1f9a0c82019e3e019d0f56088301b2189a1902c601ce062c8103ca251b2901a6052e08f601924a01c72654251d04d9b290046a2e0709160d261113153e0602ae4a1f05c1226d06f6290e0501ce1a0a4d01c73922011f1a92f00405fe05162252060e05b61a0a0d010b05a092b00408925216093e060e01c22e0a5e220f010d1d9cd00a376a0e0d1a5e0702e6170403ca22560926060f01d1131601a6191b0b0d23b0906d02ae0281520e26062215132e1a0d018e093e053a0a01e2564a090b04765e01a31622130b01c4f0043e049fba56090e01ffd202ba06de130a45d2061b02b9be03d241223a262901e2162e31331a5e0928011f0e9fd1edb00e07522602962305ea0a0cea31da0bde038a04e62e765e47ce4a3e01af0511860401865602ce0286079a1bfa0ef21101b215177a1a5d019e068a22252702990de61647a23102c63a0601da4b171d4fa4f9d04af20e03a63a7a2e16070a827625224103e2051a01da28c215374a07a6060b0920aa03c674c20405fe2605ba06f601d65201a3b26a1315171901e2019e0a560bf23e421d135ffdc990562208810a521a191604261101860d0192090e018e01ce06181301049693f009ae133501fb12b12e1614d209d926018e359e3a0a01b2221917028604fa029601d605c20b01920601ca10b60401a605070e128215ee03de1137763e27ee1a054a414229116ba2f7b00429ce0e7601860a0609010704d4ffd05e131a33312e1619ca263e2aa635d203c10a05079206173a0e03be4a01d67a090701c207be040bf222070eae47562e1d0705d2d7904a3e04810a051a1916152e0e01da03de2602e602ba0503f60409960501ca5202aa062213071fb5f005fe1a1d6a01862e167a0a2625225e1f0482560617153704ca524a0e04aa0286051b04234701018ca3eaf0060a1a02e603de31da040e3a08e60fae03ca0d130707068cd890038222410a05264a160ad6520691079a06019e0f8e01ca03a63e0401e23501b2090b0e3a0192131517190f5e1a0181236d31131307b185d004010101298bb00d06ca02ae070522043a520e4a03f609b212ba3e370a6a01c2019e05061a02e625262907162e02d109ee0502fe762e073d08a09cf01916018608ef02c6029601b23a02922203be1a042e0507019e0e0d049a1152151706018e450a0481280d112df690060a01da260507920409070137cbd00401b2095605038e160f1a0186260b06220e6a4a76193e050a412e6d1c071302b5b00913350a312e0501ce03b92605f523411f3e1b520f3db201c708f202c60621d2018658fa018e3b0445d202ae0e02aa0b0d04e6116a018d5e561a7a1f0ac2222527408607578a2f16330fa201923a4e1d5901a5e4c49001b9131a01d60608da5e07162625220e810a055219109e7a0e112e923e2e09070192038a04252901079ad0f0060a3e070528c20408070108dcefb0040f0516090b062e0e01da0a0c010b30c7d0040e05f603a6160a0609010709e0a2900e135203ca0d0b3e2e2207d60401b23a56160b0d5e11371576191a04b60a4a02960626079901a605280b1736a2f0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows112_checked : rows112.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows112_ready : ∀ entry ∈ rows112, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows112_checked

private def rows113 : List Entry := decodeRows 32 0x1a4a22019e0e03c6046a5101e2050f5e0a050702817606018e01a6073e2e312635371623012907f190061629076a521a0b1d072e3e04018e110e0526191b05070a17253a091f0522312007192bf0041603c60a091a0608010701c3f0f006160507090e3d1b01d64a05330452050701da222e261a0a019e01f3311d011908c290066a041a0901860d0a560e019e0d010b0aa7d0043e051a060f05070a520d160e5b260f050b39b004018e01da071a22060e16070a0d07050bc2f0063a2d0a0e1a0d765213050f1916220704110111409004070526060a050e1a0905054dd00401010103b0045e038a02ae6a0b0d3e06b6a64a0a0482191b049fba0605b6226d2612a60e162e27b201b21a01863929011d63ddbcfdd00401d64a3e090b2e01863a01a3151702c602960e0a01a622018e2652e206167a52331a44f2028627012b04ab82d3b03913350fae062e160e428e03d225220280817603c60183861901f3151dae1174c20ac2260aca070192268a04523e6a01fe5e01b205fe01b28e13049e0cea018602d304950a37fe234a019e2905ba0daa2f02ae01da1a02863a59251f059feefff06d2252060e1a19160a133e01ce261aba07fa02da7a02aa041813011d9b8b900401010105eef4c3d0160e0a26060dee01810a821cce1a01b217152297110f0d01ca09075bb622041f170120d2fdb039131a038a312e162b2201860fa259da08f20a0e0192061703de3e5e260d0b01a667055604251d0127c2e1f0252e09c10a0e1a191601b2221103f60d018e02c6077608ba0410da3a2609b23e060996029106de02da171902d31d019e5e31131101dbf9900401010107d5faec90198e5e0a03d21131da0d0b096a1a02ae040296019e4a2e3e0d6304b201ca02aa161937fe0e0fca0186222526290613fa300d172ad8e8f001a62202e62603a66bfe06049a4a3a028617df0d0b0927de05018386041b562ad65e17b60d01e2018e0dee1512fa1906ca0e1f0db6766d520a01b2162e3e33051a3942131f33d7a7b00389130503d20602aa160e29049e2652410a079e56018e17151a5e0f02ce08c6093e07be2e04270501da0ac90b4a0f1137069a6a1901d61d1f3a22253c2b13029fcfd002ae520501a6062e160e03ca261a0199a611ba02961d01c201d61701fe4a11223e0a02aa0701860596042a350139e1ca90160e0a262501e22e0603be0a8656171501c2111a3a0b2201864a7a041c170102c1baf0019e3e1d02ba2201f35604b21107920d0b01b24f26019204767a5e0901d60d0f3a03e71a03ca19018e01860a0fc127064a02fe0e162e03a6330501e2393d111d038591b00616263711038e5e0b4a072252041a05072e0b0d631102d76a01e21901da0e0a7a210d1110f5d023f213160e0d3e28a602e7b65202860404820506090b0d45d216e636960a1e0b0b0988bfdcf03902921a33313a050e4a266a22410a01925e063e06de5216038a0d21a606ee0701da4d9e04251d0132bab6903e019e1a5601ce2e02da0e296a07822207921f1d049a1618de368a0bc63a28c20d018601c2498201e217040cea0daa26764a02c60f115e0a07d61912fa01c5520bae2306441d133d8a8bd00a04f203820e0601e2264a03be16040f0b0102d3f5b00a06f6110f17ce160907198e5e0476053a05ba05de063e04f207925601baee1905fe05f601d616da22ca2226290e01862e52331a1304e9370b2944a1eef0044a2e220a9a0b1601b211049a0a068a191a3a0608810b9e762605a90e11921f011702fbf490

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows113_checked : rows113.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows113_ready : ∀ entry ∈ rows113, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows113_checked

private def rows114 : List Entry := decodeRows 32 0xa2201923e047605522605a2064a1116050186191a0e5602c10982251c05133797f004260a073e2e060e2216560b010b02b3907a018e6a028601f12e052b092608952276430a019e1956055b01e20f0d01861607053e045e520701d601b24a038a111a0de63a01fe03de03c6071481230627090e3505c2314535190adb96903101b202fe038201e226062309964301c50b2e4a0513510f02da01fe019e1a5e02960405c203f53a3e018e0d0e01a652352f0a049a1d6a02862216277a2b151b314119193bcef0190a038a019e110e041a3a07050b060f0d014895b009070401ca060605010391d0042e152b018616250b7a070e3a063e03be1301b10a048203a64a0701ce1a261f190150d490040b2e436a0192063a561a050b19220e5202c1018e252601a60a5e019e31161501a3038924011d03c0f0090a01a6170602ba1a01c2092201860e111316038a0416050d049fb0040a4a13110f061a090722160e0d0d0117d0060f0901ce01e23fa2043a0e070a0e070501daeb8d9016070e2625222081075e1a79170286134a0b063a6a072e7a0402da3e0a091e170509c1eff001f12e0e04ee03a6028605ad226a06151a5e1608c63e717601b2038e293a050f04264a018e5201a60a2919070bc2a2b00e0603ca02e604070501408cd0040101010cefdb9022060e0a0405050147d1f001fe06ca0e7a01922e0a018601ca0f03820b02aa069a01e21a0416265e01c23a3e01d6018e0702ba56062a1f0156dcb029072202c6060a0186760903be0426711301b216191a050e038202ae5e1d051303e2d001ce1a160a863a26252205ce32f20503a60617119e0e1daa0b3e56096a018d32e60429de050a090d8e02ea2b190710ead9d00a0701920e0405ea01b20709019e060f05075dd7b00605af3a267609be0d1a711305160a079e050e3e2201da0296690382042e311f011971b3f026063e0a0405050104f7903e0605fe4a04760509ee0a0b05057edfd004220e0a0902920608010705c1b0040b052201b21a0604ca26136a160e01ce01ca01920a16011106d5f00401863a0a050e06080701259009370a5e0e2e050607c9266a220581089601a61a01da04b64a165237a63d1bfa048e0296560b04049e2d07762c250513f2bbb00403a60e0a2e52060801076edbd02904fa018601ce060b3e16093a0a2601a6049a050a860e1a02ae01ca5e22565202921f07a62e31170401a3092c051d018683900404e60906050e1a08070105e9f03e2b051a1902ae05068a0e5e0d01c2091f0bea03ca0414961503d2220192060b02963a5601ce0a02aa5216049e01b225263967152e04ca3711190195e5b00407051b190a03ca018e111606220e07050b1a13110106c1d0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows114_checked : rows114.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows114_ready : ∀ entry ∈ rows114, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows114_checked

private def rows115 : List Entry := decodeRows 32 0xa130e22060b0916050482040c0b0127b5d0045601ca0e093306018616130a0d010b01dbb0040b0e96760b9e1a060e019e070daa0a018612070707d3b4b0040bde0504f20e0a060901072acad0019901a302da0e1a2e05070a01c206224101970504aa1901b7152603823a0d0b3e564a0eae0452160286038e6a0d2e290733c690040192160701860a06090107029ef0040e110de60d2205de0702fe16063e051a090a7a140b0739ceb0060a3e07050e0407070102c0d0045e763a1633061a0e130a0b010b03849004221a070e0a0607010710f00903be06ca520401a65e0a10b201f3ba04ee3a09b2149201b1ae173e1a0add07038a220626092b162e12ba03823af20eda0e32051d0bfbeddbf00a077622fe040b1bb20701b2018e0602da02ea2e01ca165605f63e02ba52224a26090e2d3a316a1a01a3392b054342cd8f900a01a33505de312e160e0186038201b52209ae071d1a0614e721a2019251636a0f8e090fae02863e0429650150cff0d009060db20a0406050103c0d8b0560603d20a040605015a8dfdf00a2b09272510e74101923a2e4a1613fa0c8a11470d01b27a5e01863e0401ce0de21f0cd20382060f0391135d0bba191a1d01af0281018e01b526092b2d22314b56370e43171d03f5bd90042202c64a090dee060f7a3a0292160a861a0e01e20a16011104df86d00402860a22095201c20e02fe2e0516061a01860741038a251801131ab2b0040a3af207093a060e1a06f619ca16018611010d75eaf3b004aa0197050ad60405f61507a63a01a6060e1109ae03e205c20a3e01b207018122761a092b16260517058fe3d0312e2d0a019e0cba06221a3a0e7a3e1602ae1302920f02960cf6094f05520418d6260707922519050699eb90041a05a2060906010522c1f01a2e0a0e092652029201810705fe10b6791601d62210924a038232aa0dbe01a601b207e60406c63a060cd66a0d760ad11328c2170bde0b1d038e04fa3c191106f79db03e17226a038e0f0d7a2902fe03f62f04525607090186060e1a1305161909ca01c504ca019e09d62526090a2e2c0d1726c9d00a03ca4102ea4a2201ce01f305133e0f3a07ce6901ca04aa260401da15070189048e5e0e111a7a160629130d2ed990040a6a01a6562f1a071d01d65e1601fe131101c20622094f050b0e3a050729019e2e0f115b351702c6522607412d17110283f004010101018ba19fd004079e05160ef22e3d03a6110f963a139e191a0e11c67a220626090a051d0117068781b0061602ce0e01b21d9603d22201c26a01861a0289018e05132601ce0d10b2090a0501f30424190107aa95f00e4a043e311702ae0a09018e01d62202c1071d1a7a0192051302962e3d02fe0905de261606252b0128e5900a4a0bea1a190b05131103ca22170925b25e0b0421b214de07019e3a16149601860623c2233e1b0e04ee521706ca260903d201952e03de3711190898c5d05202aa01920e0d01f30904e601e26a040bba050a3a06de160f018e4a0501a601861a3e07221706260902a7050b312e0b192dcbb0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows115_checked : rows115.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows115_ready : ∀ entry ∈ rows115, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows115_checked

private def rows116 : List Entry := decodeRows 32 0x416220701ce76060e1105c20a0d010b0293f7b004162e070926060e019e130a0c010b0bffd00e962297050186062e050e16267a22410a0b9e179e5606ee1501c7111a0aca3e02ae3a2fba02aa0428290135c7eed01a04aa01b201fe7610ca7a0e0a264a220292062e0192193e5e16560f0d0296018608f605a515ba04281d0102aa8ab0041a7616090b01b252113a0a03d219260e0603de222516011302e8eaf00601a66a1a2e0f0d01ca02e65e0506a2044a0516690b0d019226131552193a02b50a03f62201da3e018e0e052c0d170fd89005de375603a63e2e050e4a26046a410a02fe09d2190fa201ce01925e1601c21a0904ca18de2206272f010393a4d00401010111c4b00a223a0e061603c61a527a040c0b01159cf0041a0507090b060e112e0a3a190d010d7690063fa23ec205f601ab8a03a604018e050e01bfea3a01d09e7a02ce03d20a52193e051f018122252601ca07162e11920b1a01a302ea35072908c697c1d0067a094a09ae01a60426d205079a3a02da0d7617aa019e3e170e1a01860a01922225262907162607172fc9afb0060a090708da01c204560e01d60192260d11070739cbabf0040e09ca07090a0608010702c0bf9002a90e01da018e312e1614860a2622019201a60197409e1a3e05b61552110bc602860b090703be02ae046a3a12827a0b7601fe714a651718a2089666820601c2401f1140aec7d00402964a070e0b02ce10fe08e613151607be1b220a412e062601c9522d05de31471a03e70925012b02e699b0043e5e2b0bba0b06262206e20e16191a6a0a410f4a15011303b1cdf00d02c63e261d07e6043a0502aa4a05c20d2211130a560e1a068a0601fe0192250f29071624071712ed900d32e6090e02960186043e35075229de0606de02fe131516188e04e602c61a3a225626295ce6019e2e7a0a4a03e75e2f071d5495c090042e01c503ca06b205ea02ba3a1a0e0a160612010d03d4b4f00ad60b26019e1d5e042bca6a0714b60e0d0186111a0a160618070d04b783b052173e4a71019e2e01d6094f050e04018e5e0703e20b066a3a131a1601c263050a01812226250d1318d3d0410601a621a2191605fe13019e521a4a2206ca01da01ce04089601e203f603de7602da1b08f2018e153e190e09d609ee048101ca3a260a5e2d2e01b20b049e02920942112504f9de90040101011bc6f004fa1a053a0e2e160707e93e01c22601810a3502921917045211560d0b096a2201fe06231d0121adb0042e0e07090a0607010701b9d030a23e0b9e1bfa01d62e06ca02da048e2706227a02960190b21a028904ca56130691038e3db2330921d20516045205070892049e550cd201ce1301dd3a40860e051f5e2325260a01b203d22f4a0b019e02fb0953312563bca8f005ea04b61a0e310982069a5608f22606223e0a051b16636505f6114a7a0b392e03821704241d0104a9ca900402ea0501fe0e330d019202da133e4a6a5224c6162622062d8e2906ca052e310a1a02fe0cf626011f059e8fd0040101011d91b00a01a61117aa060e01b202ba1605b604100b0105ecfaf03a3e04262576411f050e02da2e15132201fe553301a6072d018606038e0507090b0d3b0691160a27170b20c890

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows116_checked : rows116.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows116_ready : ∀ entry ∈ rows116, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows116_checked

private def rows117 : List Entry := decodeRows 32 0xd0e1607262204018601a607090b0d02c611060a14070b01c58c90043e056a09560d170e260a3a191a220652019e1614011308c8f0061de60a0e1616da0d1a09076a01d604100d0126a185f00901a3053302fe01e20186071a265622410a01d602ea1901c2040596166a06ca0b01ce5202ae0f063e03f64a090bde0e30250701d4f590045e1126060eae0b8a1a03e2160a0e01c207018e5201ce170b070281ded0042e7601b2060b038a0e05160a1a5226019e01924a150b070b9ab002960a090e051bee045e1a6a01923e0610070702a087f00402ba1d07560b0607821a0e0a3e190f010d0cc3900401b20507090e0602967a160a0d010b0f94d00937053304019e0e07293e253a1a0a051722262e137101ca0d0b4a4f160f061f1f0154b0041f9e05075601a606018e03e2135e1712a66a1d0a4122252610b20e162e3101f3ba1a019e01bfea28011f3beba4cbb03901a31a0b2e3e160e0a2601ce22019e0609ae1b41a248e27607be25be01a6119e22fe0907523a04281d0102cd81cbd00401010103938fb3900e01d61a0b5602962d062936c616aa220186261d01b216d6160db21301ca0f5e4a091aba02ae01fe046a0b9e3a01a60b2e631113157a191b09ca0a41109e25573e2b049a2711aa01c20fa2038e394e1d2b11c3b9f0040a8e050701a9e60b0d6a113e2216061a0e0a07be15011103c2c5f5b004560501e22e01ce0d029611130a189a191a0e019701813a12a6260cd206161f011713cbb1d0045201860de62f8622063e561302c6160e9e1a0e0a3a52b22519011317dba190520601c51a1917154a1107e601b20b09018e262e04109e053e09028602da3a11019e0a01d6191b1d22412701e25e290e163111170183fbf0046a0501ca0976063e5e133af21701e242c61a0a03be22098226290e162e02ba3a24ea10bb5226012904cd96c0f00401010119cef290040101011f8197d039018626563103ca16060a2e2522018103d21d01c21906a20382131a0e0d0b6a08c63a01b204261d0101acc9b006160a0296520e01fe07e6091a050bea04110d0122d492f0160e01c92606c601924a02fe1d18ae061703f61301ca0f0d2e09070502c604223e038a07d6520d0f3a04ee5617018e03c61a0a188e35171101c0f09019160a3e110e06260907053a040d0d0101e9bdd00e7a3e223a069a16062902ea25522e0a01da5e01a617151302910f263356071a7604221d010a93b039561a49f201ca2e0d8e0e0a2606224128e21d02aa190383ea3a13111623f20b093e08962a8a04273b0105b8a69e900389371a06ca310192050e0a26062202811f038215ba4a01ce1523ba3a1606de0b36fa21a60548e204292b011ea386f025230b815619f21b1901b2151313fa0f368a165e01862641e6043a054a090b0602ea3e5265028605b602d31d0a018e2204ee5eca01ca01fe05de2e03c60b1a370e41134324d2edb00a13110f01ce3a7601e2053e047a049a0b8a090b160f5e26068a2e191a0e0601da220192240b1301cbf9d04125b20e1a1939fa0a6a038a05b604b6333a163e4a041af6029605de2221b2060f02aa01d614de69f6191b01c51f01fe30111128fadc9002c6060e1a0296049e01e23a02f10186019e220ad616057604189a0507560bba05a2038e3e131503f603991b1d2e4102fe25260a2b01b237111701e3f8f0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows117_checked : rows117.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows117_ready : ∀ entry ∈ rows117, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows117_checked

private def rows118 : List Entry := decodeRows 32 0x251702810a0e1a0627ee4a131122160b7a0713c2068a041713010ae3d4f004019203e20704aa16060e11130a0e010b3bfe9039079e01ce3e312e1a2b02ae2647a256413a6a03be160e9e2fba061101d624d602aa090fbe0519820425aa4a14d2690b02f50f11520a6fde19760e1f02812223d22704820db2052f315e01e21b8a3da6501f1d028be7a9900a0fe2110e0615ba095e7616040d0b010bd2b3f00b8a37028601fb7a2e048e0e0a5606223e1f03e23a06c6261502ae1a16520b09049a05ba01da042729010e8c96b01909d20a7a110e0606a2090702ba03a604110d014eb8d018de03de111bee062209070dee56041b0505fe3e0b0d5e1116154a039906a21a52038e4fe625260a0e29ce2e05b63302aa7a0192340b250fe0b79005f61a06b20f060b090701da018e043a2208922e0b520e11160a0996191d0b0d57d5f006220a13110e02e67a26161a04ee040f0d016a90b0153e01d1630d0b520601ce260a220501e2091a040f164a15049a1902860e1f0181210b1104ced00e03a63a0701b201ca0405af01863e049e018e049fba04b3e6019e561529fe19038e520a1df22201ffd22601bfea02ba162e064a1a3701ce3807252adef5c8900d01a62e11860504ee0450e605018607ee26d20601920ae602ce1516028602d305079a02ae220e263a0ef24a39ae310a1a01b2018e35071d01edeeecf0060a04e674c20eda04ca0426da760e018e5626130707029ff8dbb0018e0b01d601ce3a52043e08f20701c2470d4a111309ca26061a050a01812225019e290716068a2e330e24db092d07250cc2bbd00904fa1a33062e1601d6292605c201c219a60a050aaa019206e203be0e02ba04f201ca225210b65602aa042b2f0102c1e8e69002810a01e21a1916156a0e2e060b5e07019e05a2041511010dfefef0060b16b2261fa63a040e01ce0bf205de0a2212070710f885b00d07e62e0e06ee029204227a0996263a0d0de2018e01ca1516061a03820a761f07115ea1d004aa01d602960286713a0d01860f964f7a5e04038e1ada07563e55168211131a177609ee36820a0bf22206260e07162e078229de050ee605f6390d1d03a4ebc0d0041b5e2b092e0614965208e60a3e0fae05fe1a03ca4122252606b2071601920e05ea01863fa209ee28012512a688b006220281019e0503f60f8e01f30a01ca3a1b03a65e093e0526044a0501e2392bca1a561101b26a161940ca521f01a603c60e1b14b6038e01c22e019254d2053701f942132b169390f006160a134a2e079e0e09071a05de040f0d017ba2900ef212e23a078202ce02aa2d0704262504aa01ca06ca09d206f602ae1bee01da1311038a0d0a1a2202920aaa061ba601c506b20908965204b2110e01e25e4a01a64503f6078109ca09b203c603de12ba162e3e760501a30958291d18e0d6d0040a091a0502aa060e052e090b0d0e07070189e2b00d1a5207923e0e0403c602860705a20b06225603d22616196303f60a01ce1e071101a6e2f00401010107a0904a04d30e01fb08f22e0502c62926762205de21d25e1a063e1558fa1156018e0a093a07fa07be0429fe1d45d211fe521630290703f1adccb0040f4a07090b0602aa0e018e0a0d010b15cff2d0093703e201ce0491561d073a018e25224106038a1a3e16be19f2137102ce0d0b0a9a28c22d7a041e960ca6072602ea556a111615019e03de0e32e601fe048101864a3f0a0717b62e5201fb01c276094f251d1a96ce9004b60bea028601ce04223a0a3e1a1905ba1502c67a018e038e0b0e0716560626052b4a0b0d2517070191d6f0018102ba6a1a1905af0a1ada563a4a05b639072206e2041602ce0602da0b05f62e9a018e03a60e27110b1da0e6b004170501b26a0e3a019e11560a4a0602ba2e1f0181522526295e02ea1631331a01a32223011d01a2e8d0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows118_checked : rows118.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows118_ready : ∀ entry ∈ rows118, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows118_checked

private def rows119 : List Entry := decodeRows 22 0x3a01a31a5205c22e2a820e2926252202810601b21b0682e601e20a1308a7ce01ca0d0b0907050596047a055e091f9e038a25c301da02ae1502fe6a02c601861f04aa2abe2527563e1607d606b6a601a6354a049e541f2902ab98b6f8f00e371a22fe019203eee6160629272522411f1d05b60cf66a0a03ca1104ee5e2e2eb20705560407d602da01d6090b4a50e67a3e46b601b21901ce1d1f04814c8e06bd260dee01862d4825170d8187fa900ac2227a0a0e1a061615135604ca01920b02963a01d63182041913010fdfccffd00402ea050702e66a0d2e01da560b9e17061a08f20a7622029215ae260e161e011757d1a1b05201b2760db2312e160e0a27063a02811f5602ce5bd601860db601fe1102aa019e0b09070510ce042abe0aa607090a8e01e20f11019dbe1509ae05b91a3e1f220181c67a2601a9e601a676ce4c8e1dda333501a306ee561f1f11ccddcaf0410a0e1a1921e26a131105a25bb60b4a063a018e044c8e05fe0776563e0f1113153ef626b632862201e2108101861ebe262e29ce1635111761f8f890044a05073e520d63019e130a1702ea6a01ce0602fe262503f62f860e162e03e2221a05a205de26011d76c8a5d00e28f21a333101e20afa03f6290fbe2503be3e018e06ee08da02c6170a134a02927601e70908ba560dbe045e5210da03a6109e3a22079202fe15019209b21b7a06411de62e6a2909961601ce06b102863506de265435250593ebb00402c605073e1a060e113a0a16190e010d1781f0c4b01916566a01d60f01b20b0902ae0505b60401ce03a602961af20b060e09ca4a7a172e3a5e0a01812225261a02a701fe079204b205f6018e01ca393a0d1f01808abad006160a27de760e0d0b090183860501e3aa04120d01019b85f69016066a4a02ce22260a0e08961903a63a3e019e05de07be01b201e22e051a041f170106deeef002aa5615133a0aaa060bea2205961a02ce0452050702860b0d1ba601a6134a16193e0e0a0192260d1101ada4deb014c11f1d5e06018e150186029602aa4a02c6097a2e038e0432860507090a0d5611133e3a190a8e1d038a049e25ee1a2607d60e167631520537393a112507c4b0d0046a0bc6761a0b7a03c6115e151606260e0a08813e25160113098fb49001920a0e7a4a161a13110f04763a520508da0613110132e0f039373533162e06eb920e2926252206f63e07fa1a28a67a089602e7b67607be062a8a5e02862a8201e20402fe03ca0482090b0d29fe3a118303c606c6821925aa01c51f01d609ae25270a45d209a201b216e6334a369611fe583d3b1b99bf96d005c25276330602ba050e36fa2625221fd621a601ca1a06ee3b1513018e0f01da48e2564d9e166a0401b20507090b1fb6635e01c72e66a63baa1b4a1f413ef63a270a2b6fee17a2069a079e01fe01a639501d290197afa2b00a9a0bc61a0a062e3e0e5e01d3c22522028101861601da01c201a626498211ba7a01e241e66a43019e01ca042c1f0101b79ea2f00e04f21a0a03825201ca2b7637a609ee224101e20403a62603ca154a115603be3e188e1605048e0628290107fbe0900a131106e2198e4a595e01c201860409ae76ce06091af60d166a3a02961eba05ba02d302ce05de05a201a6038d26220e10da2e04f221b21a079202da3c0b2b01cce5ccd0151302910f09ca76520704fa21e2043ef67a4a09189a060e0896221504b60a9a1a1d0a4101ca16265601b2052c0b1708f3dcb0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rows119_checked : rows119.all
    (checkEntryWith (indexedLucasPrimeAvailable grimmLucasIndex) 29) = true := by decide

private theorem rows119_ready : ∀ entry ∈ rows119, EntryReady entry :=
  readyRows (indexedLucasPrimeAvailable_sound grimmLucasIndexCheck) rows119_checked

private def allRows : List Entry := ((((((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ++ (((rows7 ++ rows8) ++ (rows9 ++ rows10)) ++ ((rows11 ++ rows12) ++ (rows13 ++ rows14)))) ++ (((rows15 ++ (rows16 ++ rows17)) ++ ((rows18 ++ rows19) ++ (rows20 ++ rows21))) ++ (((rows22 ++ rows23) ++ (rows24 ++ rows25)) ++ ((rows26 ++ rows27) ++ (rows28 ++ rows29))))) ++ ((((rows30 ++ (rows31 ++ rows32)) ++ ((rows33 ++ rows34) ++ (rows35 ++ rows36))) ++ (((rows37 ++ rows38) ++ (rows39 ++ rows40)) ++ ((rows41 ++ rows42) ++ (rows43 ++ rows44)))) ++ (((rows45 ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ rows51))) ++ (((rows52 ++ rows53) ++ (rows54 ++ rows55)) ++ ((rows56 ++ rows57) ++ (rows58 ++ rows59)))))) ++ (((((rows60 ++ (rows61 ++ rows62)) ++ ((rows63 ++ rows64) ++ (rows65 ++ rows66))) ++ (((rows67 ++ rows68) ++ (rows69 ++ rows70)) ++ ((rows71 ++ rows72) ++ (rows73 ++ rows74)))) ++ (((rows75 ++ (rows76 ++ rows77)) ++ ((rows78 ++ rows79) ++ (rows80 ++ rows81))) ++ (((rows82 ++ rows83) ++ (rows84 ++ rows85)) ++ ((rows86 ++ rows87) ++ (rows88 ++ rows89))))) ++ ((((rows90 ++ (rows91 ++ rows92)) ++ ((rows93 ++ rows94) ++ (rows95 ++ rows96))) ++ (((rows97 ++ rows98) ++ (rows99 ++ rows100)) ++ ((rows101 ++ rows102) ++ (rows103 ++ rows104)))) ++ (((rows105 ++ (rows106 ++ rows107)) ++ ((rows108 ++ rows109) ++ (rows110 ++ rows111))) ++ (((rows112 ++ rows113) ++ (rows114 ++ rows115)) ++ ((rows116 ++ rows117) ++ (rows118 ++ rows119)))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem allKeys : allRows.map Prod.fst = compositeDivisorKeys factoredLCM29 := by decide

private theorem allReady : ∀ entry ∈ allRows, EntryReady entry := (readyAppend (readyAppend (readyAppend (readyAppend (readyAppend (readyAppend rows0_ready (readyAppend rows1_ready rows2_ready)) (readyAppend (readyAppend rows3_ready rows4_ready) (readyAppend rows5_ready rows6_ready))) (readyAppend (readyAppend (readyAppend rows7_ready rows8_ready) (readyAppend rows9_ready rows10_ready)) (readyAppend (readyAppend rows11_ready rows12_ready) (readyAppend rows13_ready rows14_ready)))) (readyAppend (readyAppend (readyAppend rows15_ready (readyAppend rows16_ready rows17_ready)) (readyAppend (readyAppend rows18_ready rows19_ready) (readyAppend rows20_ready rows21_ready))) (readyAppend (readyAppend (readyAppend rows22_ready rows23_ready) (readyAppend rows24_ready rows25_ready)) (readyAppend (readyAppend rows26_ready rows27_ready) (readyAppend rows28_ready rows29_ready))))) (readyAppend (readyAppend (readyAppend (readyAppend rows30_ready (readyAppend rows31_ready rows32_ready)) (readyAppend (readyAppend rows33_ready rows34_ready) (readyAppend rows35_ready rows36_ready))) (readyAppend (readyAppend (readyAppend rows37_ready rows38_ready) (readyAppend rows39_ready rows40_ready)) (readyAppend (readyAppend rows41_ready rows42_ready) (readyAppend rows43_ready rows44_ready)))) (readyAppend (readyAppend (readyAppend rows45_ready (readyAppend rows46_ready rows47_ready)) (readyAppend (readyAppend rows48_ready rows49_ready) (readyAppend rows50_ready rows51_ready))) (readyAppend (readyAppend (readyAppend rows52_ready rows53_ready) (readyAppend rows54_ready rows55_ready)) (readyAppend (readyAppend rows56_ready rows57_ready) (readyAppend rows58_ready rows59_ready)))))) (readyAppend (readyAppend (readyAppend (readyAppend (readyAppend rows60_ready (readyAppend rows61_ready rows62_ready)) (readyAppend (readyAppend rows63_ready rows64_ready) (readyAppend rows65_ready rows66_ready))) (readyAppend (readyAppend (readyAppend rows67_ready rows68_ready) (readyAppend rows69_ready rows70_ready)) (readyAppend (readyAppend rows71_ready rows72_ready) (readyAppend rows73_ready rows74_ready)))) (readyAppend (readyAppend (readyAppend rows75_ready (readyAppend rows76_ready rows77_ready)) (readyAppend (readyAppend rows78_ready rows79_ready) (readyAppend rows80_ready rows81_ready))) (readyAppend (readyAppend (readyAppend rows82_ready rows83_ready) (readyAppend rows84_ready rows85_ready)) (readyAppend (readyAppend rows86_ready rows87_ready) (readyAppend rows88_ready rows89_ready))))) (readyAppend (readyAppend (readyAppend (readyAppend rows90_ready (readyAppend rows91_ready rows92_ready)) (readyAppend (readyAppend rows93_ready rows94_ready) (readyAppend rows95_ready rows96_ready))) (readyAppend (readyAppend (readyAppend rows97_ready rows98_ready) (readyAppend rows99_ready rows100_ready)) (readyAppend (readyAppend rows101_ready rows102_ready) (readyAppend rows103_ready rows104_ready)))) (readyAppend (readyAppend (readyAppend rows105_ready (readyAppend rows106_ready rows107_ready)) (readyAppend (readyAppend rows108_ready rows109_ready) (readyAppend rows110_ready rows111_ready))) (readyAppend (readyAppend (readyAppend rows112_ready rows113_ready) (readyAppend rows114_ready rows115_ready)) (readyAppend (readyAppend rows116_ready rows117_ready) (readyAppend rows118_ready rows119_ready)))))))
end OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1

open OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1 in

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro n k _ _ hk _ hcomp T hsmooth _
  exact hall29FromRows allRows allKeys allReady hk hcomp T hsmooth
