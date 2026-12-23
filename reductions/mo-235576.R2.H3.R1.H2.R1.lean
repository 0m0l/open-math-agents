import OMAReductions.R_mo_235576_R2_H3_R1

-- Reduction mo-235576.R2.H3.R1.H2.R1 of step mo-235576.R2.H3.R1.H2
-- Credit: @Qwert-ly

namespace OMA.R_mo_235576_R2_H3_R1_H2_R1

open ArithmeticFunction

-- If every exponent is 1 modulo 3, the cubic cyclotomic factors
-- leave a problem about the Euler product of a sparse set of primes.
def H1 : Prop :=
  ∀ s : Finset ℕ, 1600000 < s.card →
    (∀ p ∈ s, p.Prime ∧ 47 ≤ p ∧ p % 12 = 11 ∧
      ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11) →
    2 * (∏ p ∈ s, p) ≤ 3 * (∏ p ∈ s, (p-1))

-- With one exceptional exponent, the first two divisions of the Euclidean
-- algorithm on the remaining part y recover the missing prime and power.
def H2 : Prop :=
  ∀ y : ℕ, 0 < y → 1080 < y.primeFactors.card →
    (∀ r ∈ y.primeFactors, 47 ≤ r ∧ r % 12 = 11 ∧ y.factorization r % 3 = 1) →
    (∀ t : ℕ, Odd t → t ∣ sigma 1 (y^2) → t % 12 = 1 ∨ t % 12 = 11) →
    let k := y.primeFactors.card + 1
    y^2 ≤ (6*k) ^ (2^(2*k)-1) →
    let A := 3 * y^2
    let K := A - 2 * sigma 1 (y^2)
    let p := A / K
    let d := A % K
    let X := (p-1)*(K/d)+1
    let a := Nat.log p X / 2
    p.Prime → 5 ≤ p → p.Coprime y → 1 < d → Even d → K % d = 1 →
    2 ≤ a → a % 3 ≠ 1 → X ≠ (p^a)^2

-- Remove the two smallest primes with exceptional exponents. For fixed y
-- only bounded p, q and divisors of N need testing. Both exponents are forced.
def H3 : Prop :=
  ∀ y : ℕ, 0 < y → 4 ≤ y.primeFactors.card →
    (∀ r ∈ y.primeFactors, 5 ≤ r) →
    (∀ t : ℕ, Odd t → t ∣ sigma 1 (y^2) → t % 12 = 1 ∨ t % 12 = 11) →
    let k := y.primeFactors.card + 2
    y^2 ≤ (6*k) ^ (2^(2*k)-1) →
    let A := 3 * y^2
    let B := 2 * sigma 1 (y^2)
    B < A →
    ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q → p.Coprime y → q.Coprime y →
    (∀ r ∈ y.primeFactors, r < q → y.factorization r % 3 = 1) →
    (A-B)*p < 2*A → 4*q^3 < A^2 →
    let Z := B*p*q - A*(p-1)*(q-1)
    let N := A*B-Z
    2 ≤ Z → Z < A*B →
    ∀ d ∈ N.divisors, Even d → Even (N/d) →
    let R := B*q + (p-1)*(N/d)
    let S := B*p + (q-1)*d
    let a := Nat.log p (R/Z) / 2
    let b := Nat.log q (S/Z) / 2
    2 ≤ a → a % 3 ≠ 1 → 2 ≤ b → b % 3 ≠ 1 →
    10^20 < p^a * (q^b*y) → Z*(p^a)^2 = R → Z*(q^b)^2 ≠ S

namespace QuotientTwo

-- The balance equation makes 3 a square modulo every odd divisor of the
-- divisor sum. Jacobi reciprocity tests a whole divisor at a time.
lemma split_dvd {b d : ℕ} (h : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2)
    (ho : Odd d) (hd : d ∣ sigma 1 (b ^ 2)) : d % 12 = 1 ∨ d % 12 = 11 := by
  have hmod : (1 : ℤ) ≡ 3 * (b : ℤ) ^ 2 [ZMOD (d : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hcast : 2 * (sigma 1 (b ^ 2) : ℤ) + 1 = 3 * (b : ℤ) ^ 2 := by exact_mod_cast h
    rw [← hcast, add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hs := jacobiSym.mod_left' hmod
  rw [jacobiSym.one_left, jacobiSym.mul_left, jacobiSym.pow_left] at hs
  have hj : jacobiSym 3 d = 1 := by
    rcases jacobiSym.trichotomy b d with h₀ | h₀ | h₀ <;> norm_num [h₀] at hs <;> omega
  rw [jacobiSym.mod_right 3 ho] at hj
  change jacobiSym 3 (d % 12) = 1 at hj
  have hh := Nat.odd_iff.mp ho
  have : d % 12 < 12 := Nat.mod_lt d (by decide)
  generalize he : d % 12 = t at hj ⊢
  have : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | norm_num at hj

lemma sigma_block_dvd {p b : ℕ} (hp : p ∈ b.primeFactors) :
    sigma 1 ((p ^ b.factorization p) ^ 2) ∣ sigma 1 (b ^ 2) := by
  obtain ⟨hp', _, hb⟩ := Nat.mem_primeFactors.mp hp
  have hc := (Nat.coprime_ordCompl hp' hb).pow_left (b.factorization p)
  have hdecomp : b = p ^ b.factorization p * (b / p ^ b.factorization p) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  conv_rhs => rw [hdecomp, mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left 2).pow_right 2)]
  exact dvd_mul_right _ _

lemma geom_dvd {p a d : ℕ} (hp : p.Prime) (hd : d ∣ a * 2 + 1) :
    (∑ i ∈ Finset.range d, p ^ i) ∣ sigma 1 ((p ^ a) ^ 2) := by
  rw [← pow_mul, sigma_one_apply_prime_pow hp]
  obtain ⟨k, hk⟩ := hd
  refine ⟨∑ i ∈ Finset.range k, (p ^ d) ^ i, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by have := hp.two_le; omega)
  rw [geom_sum_mul_of_one_le hp.one_lt.le, mul_right_comm _ _ (p - 1),
    geom_sum_mul_of_one_le hp.one_lt.le, mul_comm (p ^ d - 1),
    geom_sum_mul_of_one_le (one_le_pow₀ hp.one_lt.le), ← pow_mul, hk]

open OMA.R_mo_235576_R2_H3_R1

lemma unpeel {p a s e m : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p < s)
    (hsm : s < m.minFac)
    (heq : ((p : ℤ) ^ a) ^ 2 *
      (2 * p * ((sigma 1 ((s ^ e) ^ 2) : ℤ) * (sigma 1 (m ^ 2) : ℤ)) -
       3 * (p - 1 : ℤ) * (((s : ℤ) ^ e) ^ 2 * (m : ℤ) ^ 2)) =
      2 * ((sigma 1 ((s ^ e) ^ 2) : ℤ) * (sigma 1 (m ^ 2) : ℤ)) - (p - 1 : ℤ)) :
    2 * sigma 1 ((p ^ a * (s ^ e * m)) ^ 2) + 1 = 3 * (p ^ a * (s ^ e * m)) ^ 2 := by
  have hsc := hs.coprime_iff_not_dvd.mpr fun h =>
    hsm.not_ge (Nat.minFac_le_of_dvd hs.one_lt h)
  have hpc := hp.coprime_iff_not_dvd.mpr fun h =>
    (hps.trans hsm).not_ge (Nat.minFac_le_of_dvd hp.one_lt h)
  have hfull : (p ^ a).Coprime (s ^ e * m) :=
    Nat.coprime_mul_iff_right.mpr ⟨biprime_coprime hp hs hps, hpc.pow_left _⟩
  rw [sigma_mul_coprime_sq hfull, sigma_mul_coprime_sq (hsc.pow_left e), mul_pow, mul_pow]
  have hgeom := OMA.R_mo_235576_R2.geometric_int hp a
  have hp2 := hp.two_le
  zify
  apply mul_left_cancel₀ (show (p : ℤ) - 1 ≠ 0 by omega)
  linear_combination heq + 2 * (sigma 1 ((s ^ e) ^ 2) : ℤ) * (sigma 1 (m ^ 2) : ℤ) * hgeom

lemma prime_bound {p a s e m r : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p < s)
    (hsm : s < m.minFac) (hr : r ∈ (p ^ a * (s ^ e * m)).primeFactors) : p ≤ r := by
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  rcases hrp.dvd_mul.mp hrd with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h)).symm.le
  rcases hrp.dvd_mul.mp h with h | h
  · exact hps.le.trans ((Nat.prime_dvd_prime_iff_eq hrp hs).mp (hrp.dvd_of_dvd_pow h)).symm.le
  exact (hps.trans hsm).le.trans (Nat.minFac_le_of_dvd hrp.one_lt h)

-- For n = p^a y, let k be the deficit on y. The exact remainder d
-- satisfies k = 1 + (1 + p + ... + p^(2a-1)) d, so d is smaller than k.
lemma euclidean_steps {p a y : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 0 < a)
    (h : 2 * sigma 1 ((p ^ a) ^ 2) * sigma 1 (y ^ 2) + 1 = 3 * (p ^ a) ^ 2 * y ^ 2) :
    ∃ k d : ℕ, 0 < d ∧ Even d ∧ d < k ∧
      k + 2 * sigma 1 (y ^ 2) = 3 * y ^ 2 ∧
      3 * y ^ 2 = p * k + d ∧ k = OMA.S_mo_235576.properSigmaSq (p ^ a) * d + 1 := by
  let u := OMA.S_mo_235576.properSigmaSq (p ^ a)
  have hgm : (p ^ a) ^ 2 = (p - 1) * u + 1 := OMA.R_mo_235576_R2.prime_geom hp a
  have hsu : sigma 1 ((p ^ a) ^ 2) = (p ^ a) ^ 2 + u := OMA.R_mo_235576_R2.parts (p ^ a)
  have hpos : 0 < u := by
    have hl : 1 < (p ^ a) ^ 2 := one_lt_pow' (one_lt_pow' hp.one_lt ha.ne') (by decide)
    by_contra! hx
    rw [show u = 0 by omega, mul_zero] at hgm
    omega
  have hlt : 2 * sigma 1 (y ^ 2) < 3 * y ^ 2 := by
    suffices (p ^ a) ^ 2 * (2 * sigma 1 (y ^ 2)) < (p ^ a) ^ 2 * (3 * y ^ 2) from Nat.lt_of_mul_lt_mul_left this
    rw [hsu] at h
    nlinarith only [h, Nat.zero_le (u * sigma 1 (y ^ 2))]
  let k := 3 * y ^ 2 - 2 * sigma 1 (y ^ 2)
  have hk : k + 2 * sigma 1 (y ^ 2) = 3 * y ^ 2 := Nat.sub_add_cancel hlt.le
  have hkpos : 0 < k := by omega
  have hstep : k + u * (p * k) = 1 + u * (3 * y ^ 2) := by
    rw [hsu] at h
    zify [show 1 ≤ p by omega] at h hgm hk ⊢
    linear_combination ((p : ℤ) ^ a) ^ 2 * hk - h - (k : ℤ) * hgm + (u : ℤ) * hk
  have hd : p * k < 3 * y ^ 2 := by
    by_contra! hle
    have := Nat.mul_le_mul_left u hle
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hstep
    have he := Nat.eq_of_mul_eq_mul_left hpos (show u * p = u * (3 * y ^ 2) by omega)
    have hd3 : 3 ∣ p := ⟨y ^ 2, he⟩
    rw [Nat.dvd_prime hp] at hd3
    omega
  let d := 3 * y ^ 2 - p * k
  have deq : 3 * y ^ 2 = p * k + d := by unfold d; omega
  have hdk : k = u * d + 1 := by
    rw [deq, Nat.mul_add u (p*k) d] at hstep
    omega
  refine ⟨k, d, by omega, ?_, ?_, hk, deq, hdk⟩
  · obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
    rw [hz, add_mul, one_mul, mul_assoc 2 z k] at deq
    rw [even_iff_two_dvd]
    omega
  · nlinarith [Nat.mul_le_mul_right d (show 1 ≤ u by omega)]

lemma forced_quotients {p a y : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 0 < a)
    (h : 2 * sigma 1 ((p ^ a) ^ 2) * sigma 1 (y ^ 2) + 1 = 3 * (p ^ a) ^ 2 * y ^ 2) :
    let k := 3 * y ^ 2 - 2 * sigma 1 (y ^ 2)
    let d := 3 * y ^ 2 % k
    1 < d ∧ Even d ∧ 3 * y ^ 2 / k = p ∧ k % d = 1 ∧
      (p - 1) * (k / d) + 1 = (p ^ a) ^ 2 := by
  obtain ⟨k, d, hd, heven, hdk, hk, hkd, hu⟩ := euclidean_steps hp h5 ha h
  have hd1 : 1 < d := by have := heven.two_dvd; omega
  have hx : 3 * y ^ 2 - 2 * sigma 1 (y ^ 2) = k := by omega
  have hyr : 3 * y ^ 2 % k = d := by
    rw [hkd, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdk]
  have hyq : 3 * y ^ 2 / k = p := by
    rw [hkd, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k),
      Nat.div_eq_of_lt hdk, zero_add]
  dsimp only
  rw [hx, hyr]
  refine ⟨hd1, heven, hyq, ?_, ?_⟩
  · rw [hu, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd1]
  · rw [hu, add_comm (_ * d) 1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hd1, zero_add,
      ← OMA.R_mo_235576_R2.prime_geom hp a]

lemma raise_block {p a y : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 0 < a)
    (h : 2 * sigma 1 ((p ^ a) ^ 2) * sigma 1 (y ^ 2) + 1 = 3 * (p ^ a) ^ 2 * y ^ 2) :
    3 * (p - 1) * y ^ 2 < 2 * p * sigma 1 (y ^ 2) := by
  obtain ⟨k, d, hd, _, _, hk, hkd, _⟩ := euclidean_steps hp h5 ha h
  zify [show 1 ≤ p by omega] at hk hkd hd ⊢
  nlinarith only [congrArg (fun t : ℤ => (p : ℤ) * t) hk, hkd, hd]

lemma peel {n k : ℕ} (hn : 0 < n) (hk : n.primeFactors.card = k + 1) :
    ∃ p e m : ℕ, p.Prime ∧ 0 < e ∧ 0 < m ∧ p.Coprime m ∧ n = p ^ e * m ∧
      p ∈ n.primeFactors ∧ m.primeFactors.card = k ∧ ∀ r ∈ m.primeFactors, p < r := by
  have hn1 : n ≠ 1 := by rintro rfl; simp at hk
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdiv : p ∣ n := Nat.minFac_dvd n
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdiv, hn.ne'⟩
  obtain ⟨e, m, hm, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have he : 0 < e := by
    by_contra! no
    rw [show e = 0 by omega, pow_zero, one_mul] at heq
    exact hm (heq ▸ hpdiv)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h]; exact dvd_zero _))
  have hpm := hp.coprime_iff_not_dvd.mpr hm
  refine ⟨p, e, m, hp, he, hm0, hpm, heq, hmem, ?_, ?_⟩
  · have hnm : p ∉ m.primeFactors := fun h => hm (Nat.mem_primeFactors.mp h).2.1
    have hset : n.primeFactors = insert p m.primeFactors := by
      rw [heq, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0.ne',
        Nat.primeFactors_pow _ he.ne', hp.primeFactors, Finset.singleton_union]
    rw [hset, Finset.card_insert_of_notMem hnm] at hk
    omega
  · intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrn : r ∣ n := by rw [heq]; exact dvd_mul_of_dvd_right hrd _
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hrp.two_le hrn)
      (fun he => hm (he.symm ▸ hrd))

-- If all k prime factors are at least z, multiplying the local bounds
-- gives (z-k) times the divisor sum at most z times the square.
lemma index_bound (n k z : ℕ) (hn : 0 < n) (hk : n.primeFactors.card = k)
    (hl : ∀ p ∈ n.primeFactors, z ≤ p) :
    z * sigma 1 (n ^ 2) ≤ z * n ^ 2 + k * sigma 1 (n ^ 2) := by
  induction k generalizing n with
  | zero =>
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hk)
    rw [show n = 1 by omega]
    simp
  | succ k ih =>
    obtain ⟨p, e, m, hp, _, hm, hc, hx, hpm, hcard, hmin⟩ := peel hn hk
    have hzp := hl p hpm
    have htail := ih m hm hcard (fun r hr => hzp.trans (hmin r hr).le)
    have hgeom := sigma_sq_ident (m := e) hp
    have hp1 := hp.one_lt
    have hone := OMA.R_mo_235576_R2.parts (p ^ e)
    have hlocal : z * sigma 1 ((p ^ e) ^ 2) ≤ z * (p ^ e) ^ 2 + sigma 1 ((p ^ e) ^ 2) := by
      have h := Nat.mul_le_mul hzp (show (p ^ e) ^ 2 ≤ sigma 1 ((p ^ e) ^ 2) by omega)
      zify [hp1.le] at hgeom ⊢
      nlinarith [show (p ^ e) ^ 2 ≤ sigma 1 ((p ^ e) ^ 2) by omega]
    rw [hx, sigma_mul_coprime_sq (hc.pow_left e), mul_pow]
    have hu := Nat.mul_le_mul_right (sigma 1 (m ^ 2)) hlocal
    have hv := Nat.mul_le_mul_left ((p ^ e) ^ 2) htail
    have hw := Nat.mul_le_mul_right (k * sigma 1 (m ^ 2))
      (show (p ^ e) ^ 2 ≤ sigma 1 ((p ^ e) ^ 2) by omega)
    nlinarith only [hu, hv, hw]

lemma cyclotomic_filter {p b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (h : ∀ d : ℕ, Odd d → d ∣ sigma 1 (b ^ 2) → d % 12 = 1 ∨ d % 12 = 11) (hd : p ^ 2 + p + 1 ∣ sigma 1 (b ^ 2)) :
    p % 12 = 11 ∧ 47 ≤ p := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : ¬ 3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  have hdo : Odd (p ^ 2 + p + 1) := by
    rw [Nat.odd_iff, Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, ho]
  have hs := h _ hdo hd
  have ht : (p % 12) ^ 2 + p % 12 + 1 ≡ p ^ 2 + p + 1 [MOD 12] :=
    (((Nat.mod_modEq p 12).pow 2).add (Nat.mod_modEq p 12)).add_right 1
  have hcond : p % 12 = 11 := by
    have hv : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
    unfold Nat.ModEq at ht
    rcases hv with hv | hv | hv | hv <;> rw [hv] at ht <;> norm_num at ht <;> omega
  refine ⟨hcond, ?_⟩
  by_contra! hlt
  have h7 : 7 ∣ p ^ 2 + p + 1 := by
    have hneq : p ≠ 35 := by rintro rfl; norm_num at hp
    have hv : p = 11 ∨ p = 23 := by omega
    rcases hv with rfl | rfl <;> decide
  have hbad := h 7 (show Odd 7 by decide) (h7.trans hd)
  omega

lemma low_exponent {p b : ℕ} (hp : p ∈ b.primeFactors) (h5 : 5 ≤ p)
    (h : ∀ d : ℕ, Odd d → d ∣ sigma 1 (b ^ 2) → d % 12 = 1 ∨ d % 12 = 11) (ha : b.factorization p % 3 = 1) :
    p % 12 = 11 ∧ 47 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := geom_dvd (a := b.factorization p) hprime
    (show 3 ∣ b.factorization p * 2 + 1 by omega)
  rw [show (∑ i ∈ Finset.range 3, p ^ i) = p ^ 2 + p + 1 by
    norm_num [Finset.sum_range_succ]; ring] at hd
  exact cyclotomic_filter hprime h5 h (hd.trans (sigma_block_dvd hp))

lemma upper_prime {n k C D p : ℕ} (hn : 0 < n) (hk : n.primeFactors.card = k)
    (hupper : D * n ^ 2 ≤ C * sigma 1 (n ^ 2) + 1)
    (hsmall : ∀ r ∈ n.primeFactors, p ≤ r) (hpm : p ∈ n.primeFactors)
    (hcd : C < D) : p ≤ D * k / (D - C) := by
  have hf := index_bound n k p hn hk hsmall
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
  have hpn' := Nat.le_of_dvd hn hpn
  have hp1 := hp.one_lt
  have hpp : p < n ^ 2 := by nlinarith
  apply (Nat.le_div_iff_mul_le (by omega : 0 < D - C)).mpr
  by_cases hs : p ≤ k
  · exact (Nat.mul_le_mul hs (Nat.sub_le D C)).trans_eq (mul_comm _ _)
  by_contra! hgt
  have ht := Nat.mul_le_mul_right (n ^ 2) (show D * k + 1 ≤ p * (D - C) from hgt)
  have hu := Nat.mul_le_mul_left (p - k) hupper
  have hv := Nat.mul_le_mul_left C hf
  zify [show k ≤ p by omega, hcd.le] at hu hv ht hpp
  nlinarith only [hu, hv, ht, hpp, Nat.cast_nonneg (α := ℤ) k]

-- The search encloses the unprocessed cofactor n between two inequalities
-- A σ(n²) < B n² and D n² ≤ C σ(n²) + 1. They bound the next prime on
-- both sides. Below a cutoff use the exact geometric sum. Beyond it use
-- the cutoff as a lower estimate and p/(p-1) as an upper estimate.
-- The witnesses merely exhibit an odd divisor with a forbidden residue.
-- The recurrence and the individual numerical leaves are checked separately.
set_option maxHeartbeats 3200000 in
lemma check_support {n : ℕ} (hn : 1 < n) (hp : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) :
    let sqPart (p a : ℕ) := (p ^ a) ^ 2
    let sumPart (p a : ℕ) := (p * sqPart p a - 1) / (p - 1)
    let witness (p a : ℕ) : ℕ :=
      if p = 7 ∧ a = 3 then 29
      else if p = 7 ∧ a = 5 then 1123
      else if p = 11 ∧ a = 2 then 5
      else if p = 11 ∧ a = 3 then 43
      else if p = 37 ∧ a = 2 then 41
      else sumPart p a
    let pass (p a : ℕ) : Bool :=
      let d := witness p a
      decide (a % 3 ≠ 1 ∨ (47 ≤ p ∧ p % 12 = 11)) &&
        decide (47 ≤ p ∨ d % 2 ≠ 1 ∨ sumPart p a % d ≠ 0 ∨ d % 12 = 1 ∨ d % 12 = 11)
    let cutoff (p : ℕ) : ℕ :=
      if p = 5 then 9 else if p = 7 then 7 else if p ≤ 13 ∨ p = 37 then 4
      else if p ≤ 71 then 3 else 2
    let trialFactor (p d : ℕ) : Bool := decide (p ≤ d ∨ p % d ≠ 0)
    let smallPrime (p : ℕ) : Bool :=
      trialFactor p 2 &&
      trialFactor p 3 &&
      trialFactor p 5 &&
      trialFactor p 7 &&
      trialFactor p 11 &&
      trialFactor p 13 &&
      trialFactor p 17 &&
      trialFactor p 19 &&
      trialFactor p 23 &&
      trialFactor p 29 &&
      trialFactor p 31 &&
      trialFactor p 37 &&
      trialFactor p 41 &&
      trialFactor p 43 &&
      trialFactor p 47
    let rec below (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
      | 0 => true
      | j+1 => if j < lo then true else f j && below lo f j
    let rec scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
      | 0, _, _, _, _, _ => false
      | k+1, lo, A, B, C, D =>
        if B ≤ A then true else if D ≤ C then false else
        below (max lo (A / (B-A) + 1)) (fun p =>
          if B * sqPart p 1 ≤ A * sumPart p 1 then true
          else if smallPrime p = false then true
          else if k = 0 then decide (p < 47 ∧ B * sqPart p 2 ≤ A * sumPart p 2)
          else
            let t := cutoff p
            (below 1 (fun e =>
              if pass p e then
                scan k (p+1) (A * sumPart p e) (B * sqPart p e)
                  (C * sumPart p e) (D * sqPart p e)
              else true) t) &&
            scan k (p+1) (A * sumPart p t) (B * sqPart p t) (C * p) (D * (p-1)))
          (D * (k+1) / (D-C) + 1)
    ∀ {testBelow : ℕ → (ℕ → Bool) → ℕ → Bool} {go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool},
    testBelow = below → go = scan →
    (∀ lo f, testBelow lo f 0 = true) →
    (∀ lo f j, testBelow lo f (j+1) = if j < lo then true else f j && testBelow lo f j) →
    (∀ lo A B C D, go 0 lo A B C D = false) →
    (∀ (k lo A B C D : ℕ), go (k+1) lo A B C D =
      if B ≤ A then true else if D ≤ C then false else
      testBelow (max lo (A / (B-A) + 1)) (fun p =>
        if B * sqPart p 1 ≤ A * sumPart p 1 then true
        else if smallPrime p = false then true
        else if k = 0 then decide (p < 47 ∧ B * sqPart p 2 ≤ A * sumPart p 2)
        else
          let t := cutoff p
          (testBelow 1 (fun e =>
            if pass p e then
              go k (p+1) (A * sumPart p e) (B * sqPart p e)
                (C * sumPart p e) (D * sqPart p e)
            else true) t) &&
          go k (p+1) (A * sumPart p t) (B * sqPart p t) (C * p) (D * (p-1)))
        (D * (k+1) / (D-C) + 1)) →
    go 3 8 25223439042362 25952413501875 25223439042362 25952413501875 = true →
    go 3 8 1235948513088234 1271668261591875 10934 11250 = true →
    go 4 8 1562 1875 1562 1875 = true →
    go 3 8 9856059806989392362 10137661524169921875 9856059806989392362 10137661524169921875 = true →
    go 3 8 482946930547363038234 496745414684326171875 4272460934 4394531250 = true →
    go 4 8 610351562 732421875 610351562 732421875 = true →
    go 3 8 6160037384406598767362 6336038452606201171875 6160037384406598767362 6336038452606201171875 = true →
    go 3 8 301841831838975097413234 310465884177703857421875 2670288085934 2746582031250 = true →
    go 4 8 381469726562 457763671875 381469726562 457763671875 = true →
    go 3 8 154000934610358747204862 158400961315155029296875 161481684010 166095446412 = true →
    go 3 8 7546045795983872558350734 7761647104442596435546875 70 72 = true →
    go 4 8 9536743164062 11444091796875 10 12 = true →
    go 5 6 2 3 2 3 = true →
    go 1 5 2 3 2 3 = true →
    go 2 5 2 3 2 3 = true →
    go 3 5 2 3 2 3 = true →
    go 4 5 2 3 2 3 = true →
    6 ≤ n.primeFactors.card := by
  intro sqPart sumPart witness pass cutoff trialFactor smallPrime testBelow go _ _
    below_zero below_succ scan_zero scan_eq
    pair_2_6 pair_2_7 tail_2 pair_6_6 pair_6_7 tail_6 pair_8_6 pair_8_7 tail_8 pair_9_6 pair_9_7 tail_9 tail_0 full_1 full_2 full_3 full_4
  let Clear (x : ℕ) : Prop :=
    ∀ d : ℕ, Odd d → d ∣ sigma 1 (x ^ 2) → d % 12 = 1 ∨ d % 12 = 11

  let Box (n k lo A B C D : ℕ) : Prop :=
    0 < n ∧ n.primeFactors.card = k ∧ (∀ p ∈ n.primeFactors, lo ≤ p) ∧ Clear n ∧
    A * sigma 1 (n ^ 2) < B * n ^ 2 ∧ D * n ^ 2 ≤ C * sigma 1 (n ^ 2) + 1

  have box_cap {n k lo A B C D p : ℕ} (h : Box n k lo A B C D)
      (hsmall : ∀ r ∈ n.primeFactors, p ≤ r) (hpm : p ∈ n.primeFactors)
      (hcd : C < D) : p ≤ D * k / (D - C) := by
    obtain ⟨hn, hk, _, _, _, hupper⟩ := h
    exact upper_prime hn hk hupper hsmall hpm hcd

  have sumPart_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
      sumPart p a = sigma 1 ((p ^ a) ^ 2) := by
    unfold sumPart sqPart
    rw [← sigma_sq_ident hp, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by have := hp.two_le; omega)]

  have pass_true {n p e m : ℕ} (h : Clear n) (hp : p.Prime) (h5 : 5 ≤ p)
      (hc : p.Coprime m) (hx : n = p ^ e * m) : pass p e = true := by
    have hd : sigma 1 ((p ^ e) ^ 2) ∣ sigma 1 (n ^ 2) := by
      rw [hx, sigma_mul_coprime_sq (hc.pow_left e)]
      exact dvd_mul_right _ _
    unfold pass
    dsimp only
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · by_cases ha : e % 3 = 1
      · have ht := geom_dvd (a := e) hp (show 3 ∣ e * 2 + 1 by omega)
        rw [show (∑ i ∈ Finset.range 3, p ^ i) = p ^ 2 + p + 1 by
          norm_num [Finset.sum_range_succ]; ring] at ht
        exact .inr (cyclotomic_filter hp h5 h (ht.trans hd)).symm
      · exact .inl ha
    · refine .inr (or_iff_not_imp_left.mpr fun ho => or_iff_not_imp_left.mpr fun hdiv => ?_)
      have ht : witness p e ∣ sumPart p e := Nat.dvd_of_mod_eq_zero (by omega)
      rw [sumPart_eq hp] at ht
      exact h _ (Nat.odd_iff.mpr (by omega)) (ht.trans hd)

  have lower_shift {p e t A B m : ℕ} (hp : p.Prime) (ht : t ≤ e)
      (h : A * (sigma 1 ((p ^ e) ^ 2) * sigma 1 (m ^ 2)) < B * ((p ^ e) ^ 2 * m ^ 2)) :
      A * sumPart p t * sigma 1 (m ^ 2) < B * sqPart p t * m ^ 2 := by
    rw [sumPart_eq hp]
    unfold sqPart
    apply Nat.lt_of_mul_lt_mul_left (a := (p ^ e) ^ 2)
    have h₁ := Nat.mul_le_mul_left (A * sigma 1 (m ^ 2)) (sigma_sq_ge hp ht)
    have h₂ := Nat.mul_lt_mul_of_pos_left h (show 0 < (p ^ t) ^ 2 from Nat.pow_pos (Nat.pow_pos hp.pos))
    nlinarith only [h₁, h₂]

  have lower_only {p e t A B m : ℕ} (hp : p.Prime) (ht : t ≤ e)
      (h : A * (sigma 1 ((p ^ e) ^ 2) * sigma 1 (m ^ 2)) < B * ((p ^ e) ^ 2 * m ^ 2)) :
      A * sumPart p t < B * sqPart p t := by
    have hl := lower_shift hp ht h
    have hsm : m ^ 2 ≤ sigma 1 (m ^ 2) := by rw [OMA.R_mo_235576_R2.parts]; omega
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ hsm).trans_lt hl)

  have upper_shift {p e C D m : ℕ} (hp : p.Prime) (he : 0 < e)
      (h : D * ((p ^ e) ^ 2 * m ^ 2) ≤ C * (sigma 1 ((p ^ e) ^ 2) * sigma 1 (m ^ 2)) + 1) :
      D * (p - 1) * m ^ 2 ≤ C * p * sigma 1 (m ^ 2) + 1 := by
    have hgt : p - 1 < (p ^ e) ^ 2 := by
      have hl := Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)
      rw [pow_one] at hl
      exact lt_of_lt_of_le (Nat.sub_lt hp.pos (by decide : 0 < 1)) (by nlinarith)
    have h₁ := Nat.mul_le_mul_left (p - 1) h
    have h₂ := congrArg (fun x : ℕ => C * sigma 1 (m ^ 2) * x) (sigma_sq_ident (m := e) hp)
    have hu : D * (p - 1) * m ^ 2 ≤ C * p * sigma 1 (m ^ 2) := by
      by_contra! hx
      have h₃ := Nat.mul_le_mul_left ((p ^ e) ^ 2) (show C * p * sigma 1 (m ^ 2) + 1 ≤ D * (p - 1) * m ^ 2 from hx)
      nlinarith only [h₁, h₂, h₃, hgt, Nat.zero_le (C * sigma 1 (m ^ 2))]
    omega

  have below_true {f : ℕ → Bool} {lo x i : ℕ} (h : testBelow lo f x = true)
      (hl : lo ≤ i) (hi : i < x) : f i = true := by
    induction x with
    | zero => omega
    | succ x ih =>
      rw [below_succ, if_neg (by omega), Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le (show i ≤ x by omega) with rfl | hlt
      · exact h.1
      · exact ih h.2 hlt

  have smallPrime_true {p : ℕ} (hp : p.Prime) (_h5 : 5 ≤ p) :
      smallPrime p = true := by
    have ht (d : ℕ) (hd : 1 < d) : trialFactor p d = true := by
      simp only [trialFactor, decide_eq_true_eq]
      by_cases h : p % d = 0
      · have hdp := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      · exact Or.inr h
    simp only [smallPrime, Bool.and_eq_true]
    repeat' first | constructor | apply ht _ (by decide)

  have first_cap {A B p : ℕ} (hp : p.Prime) (hab : A < B)
      (h : A * sumPart p 1 < B * sqPart p 1) : A / (B - A) < p := by
    rw [sumPart_eq hp, sigma_sq_one hp] at h
    simp only [sqPart, pow_one] at h
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B - A)).mpr
    by_contra! hn
    have hmul := Nat.mul_le_mul_left p hn
    zify [hab.le] at hmul h
    nlinarith only [hmul, h, Nat.cast_nonneg (α := ℤ) A]

  have scan_empty {n k lo A B C D : ℕ} (h : Box n k lo A B C D)
      (h5 : 5 ≤ lo) (hs : go k lo A B C D = true) : False := by
    induction k generalizing n lo A B C D with
    | zero => rw [scan_zero] at hs; contradiction
    | succ k ih =>
      have hb := h
      obtain ⟨hn, hk, hl, hgood, hlow, hupp⟩ := h
      have hab : A < B := by
        have hge : n ^ 2 ≤ sigma 1 (n ^ 2) := by rw [OMA.R_mo_235576_R2.parts]; omega
        exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left A hge).trans_lt hlow)
      rw [scan_eq, if_neg hab.not_ge] at hs
      have hcd : C < D := by
        by_contra! ht
        rw [if_pos ht] at hs
        contradiction
      rw [if_neg hcd.not_ge] at hs
      obtain ⟨p, e, m, hp, he, hm, hc, hx, hpn, hcard, hsm⟩ := peel hn hk
      have hpl := hl p hpn
      have hp5 := h5.trans hpl
      have hmin : ∀ r ∈ n.primeFactors, p ≤ r := by
        intro r hr
        obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
        rw [hx] at hrd
        rcases hrp.dvd_mul.mp hrd with hd | hd
        · exact ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow hd)).symm.le
        · exact (hsm r (Nat.mem_primeFactors.mpr ⟨hrp, hd, hm.ne'⟩)).le
      have hcap := box_cap hb hmin hpn hcd
      rw [hx, sigma_mul_coprime_sq (hc.pow_left e), mul_pow] at hlow hupp
      have hfirst := lower_only hp (show 1 ≤ e from he) hlow
      have hs' := below_true hs (max_le hpl (first_cap hp hab hfirst)) (Nat.lt_succ_of_le hcap)
      rw [if_neg hfirst.not_ge, if_neg (by simp [smallPrime_true hp hp5])] at hs'
      by_cases hzero : k = 0
      · rw [if_pos hzero, decide_eq_true_eq] at hs'
        have he2 : 2 ≤ e := by
          by_contra! no
          have hpass := pass_true hgood hp hp5 hc hx
          rw [show e = 1 by omega] at hpass
          have hlt := hs'.1
          simp [pass, hlt.not_ge] at hpass
        exact hs'.2.not_gt (lower_only hp he2 hlow)
      rw [if_neg hzero] at hs'
      have hg : Clear m := by
        intro d hod dvd
        apply hgood d hod
        rw [hx, sigma_mul_coprime_sq (hc.pow_left e)]
        exact dvd_mul_of_dvd_right dvd _
      have hh : ∀ r ∈ m.primeFactors, p + 1 ≤ r := fun r hr => hsm r hr
      have hbth := hs'
      rw [Bool.and_eq_true] at hbth
      by_cases hcut : e < cutoff p
      · have he' := below_true hbth.1 he hcut
        rw [if_pos (pass_true hgood hp hp5 hc hx)] at he'
        refine ih (n := m) ?_ (by omega : 5 ≤ p + 1) he'
        refine ⟨hm, hcard, hh, hg, lower_shift hp le_rfl hlow, ?_⟩
        rw [sumPart_eq hp, mul_assoc D, mul_assoc C]
        unfold sqPart
        exact hupp
      · exact ih (n := m) ⟨hm, hcard, hh, hg, lower_shift hp (le_of_not_gt hcut) hlow,
          upper_shift hp he hupp⟩ (by omega) hbth.2

  have below_all {f : ℕ → Bool} {lo x : ℕ} (h : ∀ i, lo ≤ i → i < x → f i = true) :
      testBelow lo f x = true := by
    induction x with
    | zero => exact below_zero lo f
    | succ x ih =>
      rw [below_succ]
      split
      · rfl
      · rw [Bool.and_eq_true]
        exact ⟨h x (by omega) (by omega), ih fun i hl hi => h i hl (by omega)⟩

  have scan_split {p k A B C D : ℕ}
      (htail : go (k+2) (p+1) A B C D = true)
      (hpoint : smallPrime p = true →
        (∀ e, 1 ≤ e → e < cutoff p → pass p e = true →
          go (k+1) (p+1) (A * sumPart p e) (B * sqPart p e)
            (C * sumPart p e) (D * sqPart p e) = true) ∧
        go (k+1) (p+1) (A * sumPart p (cutoff p)) (B * sqPart p (cutoff p))
          (C * p) (D * (p-1)) = true) :
      go (k+2) p A B C D = true := by
    rw [scan_eq] at htail ⊢
    by_cases hba : B ≤ A
    · rw [if_pos hba]
    rw [if_neg hba] at htail ⊢
    by_cases hdc : D ≤ C
    · rw [if_pos hdc] at htail; contradiction
    rw [if_neg hdc] at htail ⊢
    refine below_all ?_
    intro r hrl hru
    rcases Nat.eq_or_lt_of_le (show p ≤ r by omega) with rfl | hlt
    · split
      · rfl
      split
      · rfl
      rename_i hne
      have hsm := Bool.eq_true_of_not_eq_false hne
      rw [if_neg (Nat.succ_ne_zero _), Bool.and_eq_true]
      refine ⟨below_all ?_, (hpoint hsm).2⟩
      intro e he ht
      split
      · exact (hpoint hsm).1 e he ht (by assumption)
      · rfl
    · exact below_true htail (by omega : max (p+1) (A / (B-A)+1) ≤ r) hru

  have scan_skip_six {k A B C D : ℕ} (h : go (k+2) 7 A B C D = true) :
      go (k+2) 6 A B C D = true := by
    apply scan_split h
    intro h6
    exact absurd h6 (by decide)

  have after_five_2 : go 4 6 1562 1875 1562 1875 = true := by
    refine scan_skip_six (k := 2) ?_
    refine scan_split (p := 7) (k := 2) ?_ ?_
    · exact tail_2
    intro _
    constructor
    · intro e he ht hpass
      change e < 7 at ht
      interval_cases e
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact pair_2_6
    · norm_num [sumPart, sqPart, cutoff]
      exact pair_2_7

  have after_five_6 : go 4 6 610351562 732421875 610351562 732421875 = true := by
    refine scan_skip_six (k := 2) ?_
    refine scan_split (p := 7) (k := 2) ?_ ?_
    · exact tail_6
    intro _
    constructor
    · intro e he ht hpass
      change e < 7 at ht
      interval_cases e
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact pair_6_6
    · norm_num [sumPart, sqPart, cutoff]
      exact pair_6_7

  have after_five_8 : go 4 6 381469726562 457763671875 381469726562 457763671875 = true := by
    refine scan_skip_six (k := 2) ?_
    refine scan_split (p := 7) (k := 2) ?_ ?_
    · exact tail_8
    intro _
    constructor
    · intro e he ht hpass
      change e < 7 at ht
      interval_cases e
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact pair_8_6
    · norm_num [sumPart, sqPart, cutoff]
      exact pair_8_7

  have after_five_9 : go 4 6 9536743164062 11444091796875 10 12 = true := by
    refine scan_skip_six (k := 2) ?_
    refine scan_split (p := 7) (k := 2) ?_ ?_
    · exact tail_9
    intro _
    constructor
    · intro e he ht hpass
      change e < 7 at ht
      interval_cases e
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact pair_9_6
    · norm_num [sumPart, sqPart, cutoff]
      exact pair_9_7

  have scan_five : go 5 5 2 3 2 3 = true := by
    refine scan_split (p := 5) (k := 3) ?_ ?_
    · exact tail_0
    intro _
    constructor
    · intro e he ht hpass
      change e < 9 at ht
      interval_cases e
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact after_five_2
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact after_five_6
      · exact absurd hpass (by decide)
      · norm_num [sumPart, sqPart, cutoff]
        exact after_five_8
    · norm_num [sumPart, sqPart, cutoff]
      exact after_five_9
  by_contra! hk
  have hn0 : 0 < n := by omega
  have hk0 : 0 < n.primeFactors.card := by
    by_contra! h0
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (show n.primeFactors.card = 0 by omega))
    omega
  have hb : Box n n.primeFactors.card 5 2 3 2 3 :=
    ⟨hn0, rfl, hp, fun _ ho hd => split_dvd h ho hd, by omega, h.ge⟩
  apply scan_empty hb le_rfl
  generalize n.primeFactors.card = k at hk hk0 ⊢
  interval_cases k
  · exact full_1
  · exact full_2
  · exact full_3
  · exact full_4
  · exact scan_five

-- Instantiate the recurrences and check each branch in the kernel.
-- The first twelve leaves separate the four possible blocks at 5 and
-- the two blocks at 7 from the case in which 7 is absent.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
lemma many_primes {n : ℕ} (hn : 1 < n) (hp : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) : 6 ≤ n.primeFactors.card := by
  refine check_support hn hp h rfl rfl ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma lower_prime {p e m G H : ℕ} (hp : p.Prime) (he : 0 < e) (hgh : G < H)
    (h : G * (sigma 1 ((p ^ e) ^ 2) * sigma 1 (m ^ 2)) < H * ((p ^ e) ^ 2 * m ^ 2)) :
    G / (H-G) < p := by
  have hge : (p + 1) * (p ^ e)^2 ≤ p * sigma 1 ((p ^ e)^2) := by
    have hs := sigma_sq_ident (m := e) hp
    have ht : 1 < (p ^ e)^2 := one_lt_pow' (one_lt_pow' hp.one_lt he.ne') (by decide)
    have hmass : (p ^ e)^2 ≤ sigma 1 ((p ^ e)^2) := by rw [OMA.R_mo_235576_R2.parts]; omega
    zify [hp.one_lt.le] at hs ht hmass ⊢
    nlinarith only [hs, ht, hmass,
      mul_nonneg (show (0 : ℤ) ≤ p-1 by have := hp.one_lt; omega)
        (sub_nonneg.mpr hmass)]
  have hm : m^2 ≤ sigma 1 (m^2) := by rw [OMA.R_mo_235576_R2.parts]; omega
  have hstep : (p+1) * G < p * H := by
    apply Nat.lt_of_mul_lt_mul_right (a := (p^e)^2 * m^2)
    nlinarith only [Nat.mul_le_mul_left G (Nat.mul_le_mul hge hm),
      Nat.mul_lt_mul_of_pos_left h hp.pos]
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < H-G)).mpr
  zify [hgh.le] at hstep ⊢
  nlinarith only [hstep]

lemma power_floor (n k z : ℕ) (hn : 0 < n) (hk : n.primeFactors.card = k)
    (hl : ∀ p ∈ n.primeFactors, z ≤ p) : z ^ k ≤ n := by
  induction k generalizing n with
  | zero => rw [pow_zero]; exact hn
  | succ k ih =>
    obtain ⟨p, e, m, hp, he, hm, _, hx, hpn, hcard, hmin⟩ := peel hn hk
    have hpz := hl p hpn
    have hpw := Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)
    rw [pow_one] at hpw
    rw [hx, pow_succ']
    exact Nat.mul_le_mul (hpz.trans hpw)
      (ih m hm hcard (fun r hr => hpz.trans (hmin r hr).le))

-- For a bound on the whole number, keep the exact prefix y with G = 2σ(y²).
-- At exponent one only the progression 11 modulo 12 can occur. At larger
-- exponents test odd primes and stop when the remaining factors cannot fit.
-- At the last prime the Euclidean remainder test replaces enumeration.
set_option maxHeartbeats 4000000 in
lemma check_budget (M : ℕ) (lim : M < 5^40) :
    let trial (p d : ℕ) : Bool := decide (p ≤ d ∨ p % d ≠ 0)
    let primeTest (p : ℕ) : Bool :=
      trial p 3 && trial p 5 && trial p 7 && trial p 11 && trial p 13 &&
      trial p 17 && trial p 19 && trial p 23 && trial p 29 && trial p 31 &&
      trial p 37 && trial p 41 && trial p 43
    let sumAt (p a : ℕ) := (p * (p^a)^2 - 1) / (p-1)
    let first (p : ℕ) : Bool :=
      let s := p^2+p+1
      decide (47 ≤ p ∧ s % 7 ≠ 0 ∧ s % 19 ≠ 0 ∧ s % 31 ≠ 0 ∧ s % 43 ≠ 0 ∧
        s % 67 ≠ 0 ∧ s % 79 ≠ 0 ∧ s % 103 ≠ 0 ∧ s % 127 ≠ 0 ∧ s % 139 ≠ 0)
    let witness (p a : ℕ) : ℕ :=
      if p = 7 ∧ a = 3 then 29
      else if p = 7 ∧ a = 5 then 1123
      else if p = 11 ∧ a = 2 then 5
      else if p = 11 ∧ a = 3 then 43
      else if p = 37 ∧ a = 2 then 41
      else if p = 13 ∧ a = 5 then 859
      else if p = 13 ∧ a = 6 then 53
      else if p = 19 ∧ a = 3 then 701
      else if p = 23 ∧ a = 3 then 29
      else if p = 23 ∧ a = 8 then 103
      else if p = 29 ∧ a = 6 then 521
      else if p = 31 ∧ a = 9 then 571
      else if p = 41 ∧ a = 2 then 5
      else if p = 43 ∧ a = 3 then 7
      else sumAt p a
    let later (p a : ℕ) : Bool :=
      let d := witness p a
      decide (a % 3 ≠ 1 ∨ (47 ≤ p ∧ p % 12 = 11)) &&
        decide (d % 2 ≠ 1 ∨ sumAt p a % d ≠ 0 ∨ d % 12 = 1 ∨ d % 12 = 11)
    let rec visit (active f : ℕ → Bool) (step start : ℕ) : ℕ → Bool
      | 0 => true
      | t+1 => if active start then f start && visit active f step (start+step) t else true
    let rec go : ℕ → ℕ → ℕ → ℕ → Bool
      | 0, _, _, _ => false
      | k+1, lo, y, G =>
        let H := 3*y^2
        let C := H-G
        if H ≤ G then true else if k = 0 then
          let p := H / C
          let d := H % C
          decide (p < lo ∨ M < y*p ∨ d ≤ 1 ∨ C % d ≠ 1)
        else
          let L := max lo (G / C + 1)
          let U := H*(k+1) / C
          visit (fun p => decide (y * p^(k+1) ≤ M))
            (fun p => if decide (G % p ≠ 0) && primeTest p && first p then
              go k (p+1) (y*p) (G*(p^2+p+1)) else true)
            12 (12*(L/12)+11) (U/12-L/12+1) &&
          visit (fun p => decide (y * p^(k+2) ≤ M))
            (fun p => if decide (G % p ≠ 0) && primeTest p then
              visit (fun e => decide (y * p^e * (p+1)^k ≤ M))
                (fun e => if later p e then go k (p+1) (y*p^e) (G*sumAt p e) else true)
                1 2 40
              else true)
            2 (2*(L/2)+1) (U/2-L/2+1)
    ∀ {walk : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ → ℕ → Bool} {solve : ℕ → ℕ → ℕ → ℕ → Bool},
    walk = visit → solve = go →
    (∀ active f step start t, walk active f step start (t+1) =
      if active start then f start && walk active f step (start+step) t else true) →
    (∀ k lo y G, solve (k+1) lo y G =
        let H := 3*y^2
        let C := H-G
        if H ≤ G then true else if k = 0 then
          let p := H / C
          let d := H % C
          decide (p < lo ∨ M < y*p ∨ d ≤ 1 ∨ C % d ≠ 1)
        else
          let L := max lo (G / C + 1)
          let U := H*(k+1) / C
          walk (fun p => decide (y * p^(k+1) ≤ M))
            (fun p => if decide (G % p ≠ 0) && primeTest p && first p then
              solve k (p+1) (y*p) (G*(p^2+p+1)) else true)
            12 (12*(L/12)+11) (U/12-L/12+1) &&
          walk (fun p => decide (y * p^(k+2) ≤ M))
            (fun p => if decide (G % p ≠ 0) && primeTest p then
              walk (fun e => decide (y * p^e * (p+1)^k ≤ M))
                (fun e => if later p e then solve k (p+1) (y*p^e) (G*sumAt p e) else true)
                1 2 40
              else true)
            2 (2*(L/2)+1) (U/2-L/2+1)) →
    (∀ k, 6 ≤ k → k < 40 → solve k 5 1 2 = true) →
    ∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, 5 ≤ p) → 6 ≤ n.primeFactors.card →
      2 * sigma 1 (n^2) + 1 = 3*n^2 → M < n := by
  intro trial primeTest sumAt first witness later walk solve _ _ walk_eq solve_eq hnum
  have walk_true {active f : ℕ → Bool} {step start fuel i j : ℕ}
      (hv : walk active f step start fuel = true)
      (hact : ∀ l, l ≤ i → active l = true)
      (hi : i = start + step*j) (hj : j < fuel) : f i = true := by
    induction j generalizing start fuel with
    | zero =>
      rw [mul_zero, add_zero] at hi
      subst i
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [walk_eq, if_pos (hact start le_rfl), Bool.and_eq_true] at hv
        exact hv.1
    | succ j ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [Nat.mul_succ] at hi
        have hs : start ≤ i := by omega
        rw [walk_eq, if_pos (hact start hs), Bool.and_eq_true] at hv
        exact ih hv.2 (by omega) (by omega)
  have pass_prime {p : ℕ} (hp : p.Prime) : primeTest p = true := by
    have ht (d : ℕ) (hd : 1 < d) : trial p d = true := by
      simp only [trial, decide_eq_true_eq]
      by_cases he : p % d = 0
      · have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
        omega
      · exact Or.inr he
    simp only [primeTest, Bool.and_eq_true]
    repeat' first | constructor | apply ht _ (by decide)
  have sum_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
      sumAt p a = sigma 1 ((p^a)^2) := by
    unfold sumAt
    rw [← sigma_sq_ident hp, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by have := hp.two_le; omega)]
  have pass_first {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
      (hgood : ∀ d : ℕ, Odd d → d ∣ sigma 1 (n^2) → d % 12 = 1 ∨ d % 12 = 11)
      (hd : p^2+p+1 ∣ sigma 1 (n^2)) : p % 12 = 11 ∧ first p = true := by
    obtain ⟨hr, h47⟩ := cyclotomic_filter hp hp5 hgood hd
    have forbid (d : ℕ) (ho : Odd d) (h7 : d % 12 = 7) : (p^2+p+1) % d ≠ 0 := by
      intro hzero
      have := hgood d ho ((Nat.dvd_of_mod_eq_zero hzero).trans hd)
      omega
    refine ⟨hr, ?_⟩
    simp only [first, decide_eq_true_eq]
    exact ⟨h47, forbid 7 (by decide) (by decide), forbid 19 (by decide) (by decide),
      forbid 31 (by decide) (by decide), forbid 43 (by decide) (by decide),
      forbid 67 (by decide) (by decide), forbid 79 (by decide) (by decide),
      forbid 103 (by decide) (by decide), forbid 127 (by decide) (by decide),
      forbid 139 (by decide) (by decide)⟩
  have pass_later {p a n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
      (hgood : ∀ d : ℕ, Odd d → d ∣ sigma 1 (n^2) → d % 12 = 1 ∨ d % 12 = 11)
      (hd : sigma 1 ((p^a)^2) ∣ sigma 1 (n^2)) : later p a = true := by
    simp only [later, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · by_cases ha : a % 3 = 1
      · have ht := geom_dvd (a := a) hp (show 3 ∣ a*2+1 by omega)
        rw [show (∑ i ∈ Finset.range 3, p ^ i) = p ^ 2 + p + 1 by
          norm_num [Finset.sum_range_succ]; ring] at ht
        exact .inr (cyclotomic_filter hp hp5 hgood (ht.trans hd)).symm
      · exact .inl ha
    · refine or_iff_not_imp_left.mpr fun ho => or_iff_not_imp_left.mpr fun hdiv => ?_
      have ht : witness p a ∣ sumAt p a := Nat.dvd_of_mod_eq_zero (by omega)
      rw [sum_eq hp] at ht
      exact hgood _ (Nat.odd_iff.mpr (by omega)) (ht.trans hd)
  have sound (k lo n y : ℕ) (hn : 0 < n) (hy : 0 < y)
      (hc : y.Coprime n) (hk : n.primeFactors.card = k)
      (hl : ∀ r ∈ n.primeFactors, lo ≤ r) (hlo : 5 ≤ lo)
      (hgood : ∀ d : ℕ, Odd d → d ∣ sigma 1 (n^2) → d % 12 = 1 ∨ d % 12 = 11)
      (hcost : y*n ≤ M)
      (h : 2 * sigma 1 (y^2) * sigma 1 (n^2) + 1 = 3*y^2*n^2)
      (hsol : solve k lo y (2 * sigma 1 (y^2)) = true) (hk0 : 0 < k) : False := by
    induction k generalizing lo n y with
    | zero => omega
    | succ k ih =>
      let G := 2 * sigma 1 (y^2)
      let H := 3*y^2
      let C := H-G
      let L := max lo (G/C+1)
      let U := H*(k+1)/C
      have hGH : G < H := by
        have hge : n ^ 2 ≤ sigma 1 (n ^ 2) := by rw [OMA.R_mo_235576_R2.parts]; omega
        exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left G hge).trans_lt
          (show G * sigma 1 (n^2) < H * n^2 from h.le))
      obtain ⟨p, e, m, hp, he, hm, hpm, hx, hpn, hcard, hmin⟩ := peel hn hk
      have hpl := hl p hpn
      have hp5 := hlo.trans hpl
      rw [solve_eq] at hsol
      dsimp only at hsol
      rw [if_neg hGH.not_ge] at hsol
      have hpsq := Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)
      rw [pow_one] at hpsq
      by_cases hkz : k = 0
      · have hm1 : m = 1 := by
          have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (hcard.trans hkz))
          omega
        rw [hm1, mul_one] at hx
        rw [hx] at h hcost
        have hr : 2 * sigma 1 ((p ^ e) ^ 2) * sigma 1 (y ^ 2) + 1 = 3 * (p ^ e) ^ 2 * y ^ 2 := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using h
        obtain ⟨hd, _, hq, hmod, _⟩ := forced_quotients hp hp5 he hr
        rw [if_pos hkz, decide_eq_true_eq, hq] at hsol
        have hle := (Nat.mul_le_mul_left y hpsq).trans hcost
        exact hsol.elim hpl.not_gt fun hx => hx.elim hle.not_gt fun hx => hx.elim hd.not_ge
          (fun hn => hn hmod)
      rw [if_neg hkz, Bool.and_eq_true] at hsol
      have hmin' : ∀ r ∈ n.primeFactors, p ≤ r := by
        intro r hr
        obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
        rw [hx] at hrd
        rcases hrp.dvd_mul.mp hrd with hh | hh
        · exact ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow hh)).symm.le
        · exact (hmin r (Nat.mem_primeFactors.mpr ⟨hrp, hh, hm.ne'⟩)).le
      have hU : p ≤ U := upper_prime hn hk h.ge hmin' hpn hGH
      have h₁ := h
      rw [hx, sigma_mul_coprime_sq (hpm.pow_left e), mul_pow] at h₁
      have hL : L ≤ p := max_le hpl (lower_prime hp he hGH h₁.le)
      have hdm : sigma 1 (m^2) ∣ sigma 1 (n^2) := by
        rw [hx, sigma_mul_coprime_sq (hpm.pow_left e)]
        exact dvd_mul_left _ _
      have hdp : sigma 1 ((p ^ e)^2) ∣ sigma 1 (n^2) := by
        rw [hx, sigma_mul_coprime_sq (hpm.pow_left e)]
        exact dvd_mul_right _ _
      rw [hx, Nat.coprime_mul_iff_right] at hc
      rw [hx, ← mul_assoc] at hcost
      have hnext : solve k (p+1) (y*p^e) (G * sumAt p e) = true → False := by
        intro hs
        rw [sum_eq hp] at hs
        have hcc := Nat.coprime_mul_iff_left.mpr ⟨hc.2, hpm.pow_left e⟩
        have heq : 2 * sigma 1 ((y*p^e)^2) = G * sigma 1 ((p^e)^2) := by
          rw [sigma_mul_coprime_sq hc.1, ← mul_assoc]
        rw [← heq] at hs
        apply ih (p+1) m (y*p^e) hm (Nat.mul_pos hy (Nat.pow_pos hp.pos)) hcc hcard
          (fun r hr => hmin r hr) (by omega) (fun d ho ht => hgood d ho (ht.trans hdm))
          hcost _ hs (by omega)
        rw [heq, mul_pow]
        simpa only [G, mul_assoc] using h₁
      have hbudget (t : ℕ) (ht : t ≤ e) : y * p^t * (p+1)^k ≤ M :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left y (Nat.pow_le_pow_right hp.pos ht))
          (power_floor m k (p+1) hm hcard (fun r hr => hmin r hr))).trans hcost
      have hstart (t : ℕ) (ht : t ≤ e) : y * p^(k+t) ≤ M := by
        rw [add_comm, pow_add, ← mul_assoc]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ p) k)).trans (hbudget t ht)
      have hfree : G % p ≠ 0 := by
        intro hg
        have hdn := (Nat.mem_primeFactors.mp hpn).2.1
        have hdH : p ∣ H*n^2 := dvd_mul_of_dvd_right (dvd_pow hdn (by decide : 2 ≠ 0)) _
        have hdG : p ∣ G*sigma 1 (n^2) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hg) _
        have hd1 : p ∣ 1 := (Nat.dvd_add_right hdG).mp ((show G*sigma 1 (n^2)+1 = H*n^2 from h).symm ▸ hdH)
        exact hp.not_dvd_one hd1
      have htest : (decide (G % p ≠ 0) && primeTest p) = true := by
        rw [decide_eq_true hfree, pass_prime hp]
        rfl
      by_cases he1 : e = 1
      · subst e
        rw [sigma_sq_one hp] at hdp
        obtain ⟨hr, hfirst⟩ := pass_first hp hp5 hgood hdp
        have hw := walk_true (i := p) (j := p/12-L/12) hsol.1
          (fun r hle => decide_eq_true ((Nat.mul_le_mul_left y
            (Nat.pow_le_pow_left hle (k+1))).trans (hstart 1 le_rfl)))
          (show p = 12*(L/12)+11+12*(p/12-L/12) by omega)
          (show p/12-L/12 < U/12-L/12+1 by omega)
        rw [if_pos (by rw [htest, hfirst]; rfl)] at hw
        apply hnext
        rw [sum_eq hp, sigma_sq_one hp, pow_one]
        exact hw
      · have he2 : 2 ≤ e := by omega
        have ho := hp.eq_two_or_odd.resolve_left (by omega)
        have hw := walk_true (i := p) (j := p/2-L/2) hsol.2
          (fun r hle => decide_eq_true ((Nat.mul_le_mul_left y
            (Nat.pow_le_pow_left hle (k+2))).trans (hstart 2 he2)))
          (show p = 2*(L/2)+1+2*(p/2-L/2) by omega)
          (show p/2-L/2 < U/2-L/2+1 by omega)
        rw [if_pos htest] at hw
        have hel : e < 40 := by
          by_contra! hbad
          have hp40 := (Nat.pow_le_pow_left hp5 40).trans (Nat.pow_le_pow_right hp.pos hbad)
          have hpe : p^e ≤ M := (Nat.le_mul_of_pos_left _ hy).trans
            ((Nat.le_mul_of_pos_right _ hm).trans hcost)
          omega
        have hwe := walk_true (i := e) (j := e-2) hw
          (fun t ht => decide_eq_true (hbudget t ht)) (by omega) (by omega)
        rw [if_pos (pass_later hp hp5 hgood hdp)] at hwe
        exact hnext hwe
  intro n hn h5 hk h
  by_contra! hle
  have hk40 : n.primeFactors.card < 40 := by
    by_contra! hbad
    have hx := (Nat.pow_le_pow_right (show 0 < 5 by decide) hbad).trans (power_floor n _ 5 hn rfl h5)
    omega
  apply sound _ 5 n 1 hn (by decide) (Nat.coprime_one_left _) rfl h5 (by decide)
    (fun _ ho hd => split_dvd h ho hd) (by simpa) _ _ (by omega)
  · simpa using h
  · simpa using hnum n.primeFactors.card hk hk40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
lemma magnitude :
    ∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, 5 ≤ p) → 6 ≤ n.primeFactors.card →
      2 * sigma 1 (n^2) + 1 = 3*n^2 → 10^20 < n := by
  refine check_budget _ (by decide) rfl rfl ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro k h6 h40
    interval_cases k <;> decide +kernel

lemma bernoulli_nat (z k : ℕ) :
    (z + 1) ^ k * (z + 1) ≤ (z + 1) * z ^ k + k * (z + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ z]
    have h₁ := Nat.mul_le_mul_right (z+1) ih
    have h₂ := Nat.mul_le_mul_left (z+1) (Nat.pow_le_pow_left (Nat.le_succ z) k)
    nlinarith only [h₁,h₂]

lemma relative_prod (s : Finset ℕ) (f g : ℕ → ℕ) (z : ℕ)
    (hf : ∀ p ∈ s, z * f p ≤ (z + 1) * g p) :
    (z+1) * (∏ p ∈ s, f p) ≤ (z+1) * (∏ p ∈ s, g p) + s.card * (∏ p ∈ s, f p) := by
  have h₁ := Finset.prod_le_prod' hf
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const] at h₁
  have h₂ := Nat.mul_le_mul_right (∏ p ∈ s, f p) (bernoulli_nat z s.card)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (z+1)^s.card by positivity)
  nlinarith only [Nat.mul_le_mul_left (z+1) h₁, h₂]

lemma integer_separation {B S X Y k z : ℕ}
    (hB : 0 < B) (hY : 0 < Y) (hS : 2 * S + 1 = 3 * B)
    (hne : 2 * X ≠ 3 * Y) (hsmall : 2 * Y ≤ B)
    (h₁ : (z+1) * (S * Y) ≤ (z+1) * (X * B) + k * (S * Y))
    (h₂ : (z+1) * (X * B) ≤ (z+1) * (S * Y) + k * (X * B)) :
    z + 1 ≤ 6 * k * Y := by
  by_contra! ht
  have hbound : 2 * S * Y + Y = 3 * B * Y := by nlinarith only [congrArg (fun t : ℕ => t * Y) hS]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap : 2 * X * B + B ≤ 3 * Y * B := by
      simpa [add_mul] using Nat.mul_le_mul_right B (show 2 * X + 1 ≤ 3 * Y from hlt)
    have hsep : 4 * (X * B) + B ≤ 4 * (S * Y) := by nlinarith only [hbound, hgap, hsmall]
    have hs : 4 * (S * Y) ≤ 6 * Y * B := by nlinarith only [hbound, Nat.zero_le Y]
    have hx := Nat.mul_le_mul_left (z+1) hsep
    have hy := Nat.mul_le_mul_left k hs
    have hz := Nat.mul_lt_mul_of_pos_right ht hB
    nlinarith only [h₁, hx, hy, hz]
  · have hgap : 3 * Y * B + B ≤ 2 * X * B := by
      simpa [add_mul] using Nat.mul_le_mul_right B (show 3 * Y + 1 ≤ 2 * X from hgt)
    have hk : k ≤ z+1 := by nlinarith
    have hu : (z+1-k) * (2 * X * B) ≤ (z+1) * (2 * S * Y) := by
      zify [hk] at h₂ ⊢
      nlinarith only [h₂]
    have ht₁ := Nat.mul_le_mul_left (z+1-k) hgap
    have ht₂ := congrArg (fun t : ℕ => (z+1) * t) hbound
    have hy : 3*k*Y + k ≤ 6*k*Y := by nlinarith
    have hz := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hy ht) hB
    zify [hk] at hu ht₁ hz ht₂
    nlinarith only [hu, ht₁, ht₂, hz, mul_nonneg (show (0 : ℤ) ≤ z+1 by positivity) (Nat.cast_nonneg Y)]

lemma change_one {s : Finset ℕ} (f g : ℕ → ℕ) {r R : ℕ} (hr : r ∈ s)
    (heq : ∀ p ∈ s, p ≠ r → g p = f p) (hf : 0 < f r) (hg : g r ≤ R) :
    (∏ p ∈ s, g p) ≤ R * (∏ p ∈ s, f p) := by
  have ht : (∏ p ∈ s.erase r, g p) = ∏ p ∈ s.erase r, f p :=
    Finset.prod_congr rfl fun p hp => heq p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
  rw [← Finset.mul_prod_erase s g hr, ht, ← Finset.mul_prod_erase s f hr, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (hg.trans (by nlinarith))

-- Approximate each Euler factor first by 1, then by p/(p-1), then
-- by its exact value. The sets u and v record the last two transitions.
-- An incomplete approximation cannot equal 3/2. Integer separation forces
-- a possible next transition of size at most 6k times the denominator.
-- At most 2k transitions are needed. The final denominator is n².
set_option maxHeartbeats 2200000 in
lemma finite_size_bound {n : ℕ} (hn : n ≠ 0)
    (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) :
    n ^ 2 ≤ (6 * n.primeFactors.card) ^ (2 ^ (2 * n.primeFactors.card) - 1) := by
  let size (n p : ℕ) := (p ^ n.factorization p) ^ 2
  let mass (n p : ℕ) := sigma 1 (size n p)
  let numer (n : ℕ) (u v : Finset ℕ) (p : ℕ) :=
    if p ∈ v then mass n p else if p ∈ u then p else 1
  let denom (n : ℕ) (u v : Finset ℕ) (p : ℕ) :=
    if p ∈ v then size n p else if p ∈ u then p - 1 else 1

  have size_prod {n : ℕ} (hn : n ≠ 0) :
      ∏ p ∈ n.primeFactors, size n p = n ^ 2 := by
    unfold size
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hn]

  have mass_prod {n : ℕ} (hn : n ≠ 0) :
      ∏ p ∈ n.primeFactors, mass n p = sigma 1 (n ^ 2) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hn),
      Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold mass size
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.mul_comm 2, pow_mul]

  have size_ge {n p : ℕ} (hp : p ∈ n.primeFactors) : p ^ 2 ≤ size n p := by
    obtain ⟨hpr, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have h := Nat.pow_le_pow_right hpr.pos (show 1 ≤ n.factorization p from hpr.factorization_pos_of_dvd hn hd)
    rw [pow_one] at h
    exact Nat.pow_le_pow_left h 2

  have size_mass {n p : ℕ} (hp : p ∈ n.primeFactors) :
      (p-1) * mass n p + 1 = p * size n p ∧ size n p ≤ mass n p := by
    exact ⟨sigma_sq_ident (Nat.prime_of_mem_primeFactors hp),
      by unfold mass size; rw [OMA.R_mo_235576_R2.parts]; omega⟩

  have denom_pos {n p : ℕ} (hp : p ∈ n.primeFactors) (u v : Finset ℕ) : 0 < denom n u v p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp' := size_ge hp
    unfold denom
    split_ifs <;> first | omega | nlinarith

  have approx_local {n p z : ℕ} {u v : Finset ℕ} (hp : p ∈ n.primeFactors)
      (hu : p ∉ u → z < p) (hv : p ∈ u → p ∉ v → z < size n p) :
      z * (mass n p * denom n u v p) ≤ (z+1) * (numer n u v p * size n p) ∧
      z * (numer n u v p * size n p) ≤ (z+1) * (mass n p * denom n u v p) := by
    obtain ⟨hg, hm⟩ := size_mass hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    unfold numer denom
    by_cases h : p ∈ v
    · simp only [if_pos h]
      constructor <;> nlinarith
    rw [if_neg h, if_neg h]
    by_cases j : p ∈ u
    · rw [if_pos j, if_pos j]
      have ht : z ≤ (p-1) * mass n p := by nlinarith [hv j h]
      have he := congrArg (fun t => z * t) hg
      constructor <;> nlinarith only [he, ht, hg, Nat.zero_le z]
    · rw [if_neg j, if_neg j]
      have hz : z < p := hu j
      zify [show 1 ≤ p by omega] at hg hm hz ⊢
      constructor <;> nlinarith

  have gap_ne {n : ℕ} {u v : Finset ℕ} (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
      (hu : u ⊆ n.primeFactors) :
      2 * (∏ p ∈ n.primeFactors, numer n u v p) ≠
        3 * (∏ p ∈ n.primeFactors, denom n u v p) := by
    let rset := insert 2 (u \ v)
    have hmem : 2 ∈ rset := Finset.mem_insert_self _ _
    let r := rset.max' ⟨2, hmem⟩
    have hrmem : r = 2 ∨ r ∈ u \ v := Finset.mem_insert.mp (Finset.max'_mem rset ⟨2, hmem⟩)
    have hr : r.Prime := by
      rcases hrmem with he | hi
      · rw [he]; decide
      · exact Nat.prime_of_mem_primeFactors (hu (Finset.mem_sdiff.mp hi).1)
    have hn : r ∣ 2 * ∏ p ∈ n.primeFactors, numer n u v p := by
      rcases hrmem with he | hi
      · exact dvd_mul_of_dvd_left (by rw [he]) _
      obtain ⟨hru, hrv⟩ := Finset.mem_sdiff.mp hi
      have ht := Finset.dvd_prod_of_mem (numer n u v) (hu hru)
      unfold numer at ht
      rw [if_neg hrv, if_pos hru] at ht
      exact dvd_mul_of_dvd_right ht _
    have hnr : r ≠ 3 := by
      rcases hrmem with he | hi
      · omega
      · have := h5 r (hu (Finset.mem_sdiff.mp hi).1)
        omega
    have hc : r.Coprime (∏ p ∈ n.primeFactors, denom n u v p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      unfold denom
      split
      next hv =>
        have hne : r ≠ p := by
          rcases hrmem with he | hi
          · have := h5 p hp
            omega
          · exact fun h => (Finset.mem_sdiff.mp hi).2 (h.symm ▸ hv)
        exact ((Nat.coprime_primes hr (Nat.prime_of_mem_primeFactors hp)).mpr hne).pow_right _ |>.pow_right _
      next hv =>
        split
        next hpu =>
          have hpr : p ≤ r := Finset.le_max' rset p (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hpu, hv⟩))
          have hp5 := h5 p hp
          exact hr.coprime_iff_not_dvd.mpr (fun h => by
            have := Nat.le_of_dvd (by omega : 0 < p - 1) h
            omega)
        next => exact Nat.coprime_one_right _
    intro he
    rw [he] at hn
    have h3 := (hr.dvd_mul.mp hn).resolve_right (hr.coprime_iff_not_dvd.mp hc)
    exact hnr ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h3)

  have denom_small {n : ℕ} {u v : Finset ℕ} (hm : ∃ p ∈ n.primeFactors, p ∉ v)
      (hn : n ≠ 0) :
      2 * (∏ p ∈ n.primeFactors, denom n u v p) ≤ n ^ 2 := by
    have hh (p : ℕ) (hp : p ∈ n.primeFactors) (hv : p ∉ v) :
        2 * denom n u v p ≤ size n p := by
      have hg := size_ge hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      unfold denom
      rw [if_neg hv]
      split
      · have hp' : p - 1 ≤ p := Nat.sub_le _ _
        nlinarith
      · nlinarith
    obtain ⟨r, hr, hv⟩ := hm
    rw [← size_prod hn, ← Finset.mul_prod_erase _ _ hr, ← Finset.mul_prod_erase _ (size n) hr, ← mul_assoc]
    refine Nat.mul_le_mul (hh r hr hv) (Finset.prod_le_prod' ?_)
    intro p hp
    have hmem := (Finset.mem_erase.mp hp).2
    by_cases h : p ∈ v
    · simp [denom, h]
    · have := hh p hmem h
      omega

  have next_size {n : ℕ} {u v : Finset ℕ} (hn : n ≠ 0)
      (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
      (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2)
      (hu : u ⊆ n.primeFactors) (hm : ∃ p ∈ n.primeFactors, p ∉ v) :
      let z := 6 * n.primeFactors.card * (∏ p ∈ n.primeFactors, denom n u v p)
      (∃ p ∈ n.primeFactors, p ∉ u ∧ p ≤ z) ∨ ∃ p ∈ u, p ∉ v ∧ size n p ≤ z := by
    intro z
    by_contra! hnone
    have hrel (p : ℕ) (hp : p ∈ n.primeFactors) :=
      approx_local hp (hnone.1 p hp) (hnone.2 p)
    have h₁ := relative_prod n.primeFactors
      (fun p => mass n p * denom n u v p) (fun p => numer n u v p * size n p)
      z (fun p hp => (hrel p hp).1)
    have h₂ := relative_prod n.primeFactors
      (fun p => numer n u v p * size n p) (fun p => mass n p * denom n u v p)
      z (fun p hp => (hrel p hp).2)
    simp only [Finset.prod_mul_distrib, size_prod hn, mass_prod hn] at h₁ h₂
    have hd := Finset.prod_pos fun p hp => denom_pos (n := n) (p := p) hp u v
    have hz : z + 1 ≤ z := integer_separation (by positivity) hd h
      (gap_ne h5 hu) (denom_small hm hn) h₁ h₂
    omega
  let s := n.primeFactors
  let K := 6 * s.card
  let volume (u v : Finset ℕ) := ∏ p ∈ s, denom n u v p
  have grow (i : ℕ) (hi : i ≤ 2 * s.card) : ∃ u v : Finset ℕ,
      v ⊆ u ∧ u ⊆ s ∧ u.card + v.card = i ∧ volume u v ≤ K ^ (2 ^ i - 1) := by
    induction i with
    | zero =>
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp [volume, denom]⟩
    | succ i ih =>
      obtain ⟨u, v, hv, hu, hi', hvol⟩ := ih (by omega)
      have hm : ∃ p ∈ s, p ∉ v := by
        by_contra! hbad
        have := Finset.card_le_card (show s ⊆ v from fun p hp => hbad p hp)
        have := Finset.card_le_card hv
        omega
      have hpow : K * volume u v * volume u v ≤ K ^ (2 ^ (i+1) - 1) := by
        have hi2 : 0 < 2 ^ i := by positivity
        rw [mul_assoc, ← sq]
        refine (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hvol 2)).trans_eq ?_
        rw [← pow_mul, ← pow_succ', pow_succ (2 : ℕ) i]
        congr 1
        omega
      rcases next_size hn h5 h hu hm with ⟨p, hp, hpu, hsmall⟩ | ⟨p, hp, hpv, hsmall⟩
      · refine ⟨insert p u, v, hv.trans (Finset.subset_insert _ _),
          Finset.insert_subset hp hu, ?_, le_trans ?_ hpow⟩
        · rw [Finset.card_insert_of_notMem hpu]; omega
        · apply change_one _ _ hp _ (denom_pos hp u v)
          · have hpv : p ∉ v := fun h => hpu (hv h)
            simp only [denom, if_neg hpv, Finset.mem_insert_self, if_true]
            exact (Nat.sub_le p 1).trans hsmall
          · intro q _ hne; simp [denom, hne]
      · refine ⟨u, insert p v, Finset.insert_subset hp hv, hu, ?_, le_trans ?_ hpow⟩
        · rw [Finset.card_insert_of_notMem hpv]; omega
        · apply change_one _ _ (hu hp) _ (denom_pos (hu hp) u v)
          · simp only [denom, if_pos (Finset.mem_insert_self _ _)]
            exact hsmall
          · intro q _ hne; simp [denom, hne]
  obtain ⟨u, v, hv, hu, hi, hvol⟩ := grow (2 * s.card) le_rfl
  have hv' : v = s := Finset.eq_of_subset_of_card_le (hv.trans hu) (by
    have := Finset.card_le_card hu; omega)
  have he : volume u v = n ^ 2 := by
    rw [hv', ← size_prod hn]
    exact Finset.prod_congr rfl fun p hp => by simp only [denom, if_pos (show p ∈ s from hp)]
  rw [he] at hvol
  exact hvol

lemma single_ratio {a p d : ℕ} (hp : 1 ≤ p) (h : a + d ≤ p) :
    a * p ^ d ≤ (a + d) * (p - 1) ^ d := by
  have hb := bernoulli_nat (p-1) d
  rw [Nat.sub_add_cancel hp] at hb
  have hd := Nat.pow_le_pow_left (Nat.sub_le p 1) d
  have ht := Nat.mul_le_mul_right (p ^ d - (p-1) ^ d) h
  zify [hp, hd] at ht hb ⊢
  nlinarith only [ht, hb]

-- A rank bound c + d i ≤ pᵢ lets the d-th powers of pᵢ/(pᵢ-1)
-- telescope, with all inequalities cross-multiplied in the naturals.
lemma telescope (s : Finset ℕ) (c d : ℕ) (hc : 0 < c)
    (h : ∀ t : Finset ℕ, t ⊆ s → ∀ p ∈ t, (∀ q ∈ t, q ≤ p) → c + d * t.card ≤ p) :
    c * (∏ p ∈ s, p) ^ d ≤ (c + d * s.card) * (∏ p ∈ s, (p-1)) ^ d := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : p ∉ s := fun h => (hmax p h).false
    have hh := h _ (Finset.Subset.refl _) p (Finset.mem_insert_self p s) (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · exact (hmax q hq).le)
    rw [Finset.card_insert_of_notMem hp, Nat.mul_succ, ← add_assoc] at hh
    have hc' := single_ratio (show 1 ≤ p by omega) hh
    have hi := ih fun t ht => h t (ht.trans (Finset.subset_insert _ _))
    rw [Finset.card_insert_of_notMem hp, Nat.mul_succ, ← add_assoc,
      Finset.prod_insert hp, Finset.prod_insert hp, mul_pow, mul_pow]
    nlinarith only [Nat.mul_le_mul_left (p^d) hi,
      Nat.mul_le_mul_right ((∏ r ∈ s, (r-1)) ^ d) hc']

-- For p = 12i + 11, remove multiples of 5, 7 and 19, and roots of
-- X² + X + 1 modulo 7 and 19. This leaves 256 classes per period of 7980.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
lemma wheel_bound (t : Finset ℕ) (p : ℕ) (hp : p ∈ t) (ht : ∀ q ∈ t, q ≤ p)
    (h : ∀ q ∈ t, 23940 ≤ q ∧ q % 12 = 11 ∧
      q % 5 ≠ 0 ∧ q % 7 ≠ 0 ∧ q % 7 ≠ 2 ∧ q % 7 ≠ 4 ∧
      q % 19 ≠ 0 ∧ q % 19 ≠ 7 ∧ q % 19 ≠ 11) :
    15960 + 31 * t.card ≤ p := by
  let R := (Finset.range 665).filter fun i =>
    (12*i+11) % 5 ≠ 0 ∧ (12*i+11) % 7 ≠ 0 ∧ (12*i+11) % 7 ≠ 2 ∧
    (12*i+11) % 7 ≠ 4 ∧ (12*i+11) % 19 ≠ 0 ∧ (12*i+11) % 19 ≠ 7 ∧ (12*i+11) % 19 ≠ 11
  have hR : R.card = 256 := by decide +kernel
  have hh : t.card ≤ ((Finset.Icc 3 (p/7980)) ×ˢ R).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q/7980, (q%7980)/12)) ?_ ?_
    · intro q hq
      obtain ⟨hl, h12, h5, h7, h72, h74, h19, h197, h191⟩ := h q hq
      have hu := ht q hq
      change (q/7980, q%7980/12) ∈ _
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 3 ≤ q/7980 by omega, Nat.div_le_div_right hu⟩, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (show q%7980/12 < 665 by omega), ?_⟩
      rw [show 12 * (q % 7980 / 12) + 11 = q % 7980 by omega,
        Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 7980), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 7980),
        Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 7980)]
      exact ⟨h5, h7, h72, h74, h19, h197, h191⟩
    · intro a ha b hb he
      have h1 := (h a ha).2.1
      have h2 := (h b hb).2.1
      rw [Prod.mk.injEq] at he
      omega
  rw [Finset.card_product, Nat.card_Icc, hR] at hh
  have := (h p hp).1
  omega

lemma ratio_subset {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℕ)
    (hf : ∀ i, 0 < f i) {a b : ℕ}
    (h : a * (∏ i ∈ t, f i) ≤ b * (∏ i ∈ t, (f i - 1))) :
    a * (∏ i ∈ s, f i) ≤ b * (∏ i ∈ s, (f i - 1)) := by
  have hp : 0 < ∏ i ∈ t \ s, f i := Finset.prod_pos fun i _ => hf i
  have hle : (∏ i ∈ t \ s, (f i - 1)) ≤ ∏ i ∈ t \ s, f i :=
    Finset.prod_le_prod' fun i _ => Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Finset.prod_sdiff hst, ← Finset.prod_sdiff hst (f := fun i => f i - 1)] at h
  rw [mul_left_comm, mul_left_comm _ b]
  exact h.trans (Nat.mul_le_mul_left b (Nat.mul_le_mul_right _ hle))

-- Bound the contribution below 23940 using a finite superset of the
-- admissible primes. All products and inequalities are exact.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma small_factors (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ 47 ≤ p ∧ p % 12 = 11 ∧ p < 23940 ∧
      ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11) :
    1000 * (∏ p ∈ s, p) ≤ 1157 * (∏ p ∈ s, (p - 1)) := by
  let sieve (p : ℕ) : Bool := decide (47 ≤ p ∧
    p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧
    p % 17 ≠ 0 ∧ p % 19 ≠ 0 ∧ p % 23 ≠ 0 ∧ p % 29 ≠ 0 ∧
    p % 31 ≠ 0 ∧ p % 37 ≠ 0 ∧ p % 41 ≠ 0 ∧ p % 43 ≠ 0 ∧
    (p ^ 2 + p + 1) % 7 ≠ 0 ∧ (p ^ 2 + p + 1) % 19 ≠ 0 ∧ (p ^ 2 + p + 1) % 31 ≠ 0 ∧ (p ^ 2 + p + 1) % 43 ≠ 0 ∧ (p ^ 2 + p + 1) % 67 ≠ 0)
  let R := (Finset.range 1995).filter fun i => sieve (12*i+11) = true
  have hR : 1000 * (∏ i ∈ R, (12*i+11)) ≤ 1157 * (∏ i ∈ R, (12*i+11-1)) := by
    decide +kernel
  have hsub : s.image (fun p => p / 12) ⊆ R := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hp', hl, hm, hu, hq⟩ := h p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [show 12 * (p/12) + 11 = p by omega]
    have hd (d : ℕ) (h1 : 1 < d) (h2 : d < 47) : p % d ≠ 0 := by
      intro hzero
      have := (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero hzero)
      omega
    have he (d : ℕ) (ho : Odd d) (h7 : d % 12 = 7) : (p ^ 2 + p + 1) % d ≠ 0 := by
      intro hzero
      have := hq d ho (Nat.dvd_of_mod_eq_zero hzero)
      omega
    simp only [sieve, decide_eq_true_eq]
    exact ⟨hl, hd 5 (by decide) (by decide), hd 7 (by decide) (by decide),
        hd 11 (by decide) (by decide), hd 13 (by decide) (by decide),
        hd 17 (by decide) (by decide), hd 19 (by decide) (by decide),
        hd 23 (by decide) (by decide), hd 29 (by decide) (by decide),
        hd 31 (by decide) (by decide), hd 37 (by decide) (by decide),
        hd 41 (by decide) (by decide), hd 43 (by decide) (by decide),
        he 7 (by decide) (by decide), he 19 (by decide) (by decide),
        he 31 (by decide) (by decide), he 43 (by decide) (by decide), he 67 (by decide) (by decide)⟩
  have inj : Set.InjOn (fun p : ℕ => p / 12) (↑s : Set ℕ) := by
    intro p hp q hq he
    have hp' := (h p hp).2.2.1
    have hq' := (h q hq).2.2.1
    dsimp only at he
    omega
  have hr := ratio_subset hsub (fun i => 12*i+11) (fun _ => by omega) hR
  rw [Finset.prod_image inj, Finset.prod_image inj] at hr
  have heq (f : ℕ → ℕ) : (∏ i ∈ s, f (12 * (i / 12) + 11)) = ∏ i ∈ s, f i := by
    refine Finset.prod_congr rfl fun i hi => congrArg f ?_
    have := (h i hi).2.2.1
    omega
  rw [show (∏ i ∈ s, (12 * (i / 12) + 11)) = ∏ i ∈ s, i from heq id, heq (fun x => x-1)] at hr
  exact hr

lemma forbid_root {p q x : ℕ} (hq : Odd q) (h7 : q % 12 = 7)
    (hx : (x^2 + x + 1) % q = 0)
    (h : ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11) :
    p % q ≠ x := by
  intro he
  have hd : q ∣ p ^ 2 + p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have heq : p ^ 2 + p + 1 ≡ x ^ 2 + x + 1 [MOD q] := by
      have hm : p ≡ x [MOD q] := he ▸ (Nat.mod_modEq p q).symm
      exact ((hm.pow 2).add hm).add_right 1
    exact Eq.trans heq hx
  have := h q hq hd
  omega

lemma tail_bound (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ 23940 ≤ p ∧ p % 12 = 11 ∧
      ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11) :
    15960 * (∏ p ∈ s, p) ^ 31 ≤ (15960 + 31 * s.card) * (∏ p ∈ s, (p-1)) ^ 31 := by
  apply telescope s _ _ (by decide)
  intro t ht p hp hu
  apply wheel_bound t p hp hu
  intro q hq
  obtain ⟨hq', hl, hm, hdiv⟩ := h q (ht hq)
  have hd (d : ℕ) (h1 : 1 < d) (h2 : d < 47) : q % d ≠ 0 := by
    intro hzero
    have := (Nat.dvd_prime hq').mp (Nat.dvd_of_mod_eq_zero hzero)
    omega
  exact ⟨hl, hm, hd 5 (by decide) (by decide), hd 7 (by decide) (by decide),
    forbid_root (by decide) (by decide) (by decide) hdiv,
    forbid_root (by decide) (by decide) (by decide) hdiv,
    hd 19 (by decide) (by decide),
    forbid_root (by decide) (by decide) (by decide) hdiv,
    forbid_root (by decide) (by decide) (by decide) hdiv⟩

lemma combine_bounds {a b K k X Y U V : ℕ}
    (hn : (a*1157)^31 * (15960+31*K) ≤ (b*1000)^31 * 15960)
    (hl : 1000 * X ≤ 1157 * Y)
    (ht : 15960 * U ^ 31 ≤ (15960 + 31 * k) * V ^ 31)
    (h : b * (Y * V) < a * (X * U)) : K < k := by
  have hg : (b * 1000) * V < (a * 1157) * U := by
    apply Nat.lt_of_mul_lt_mul_right (a := Y)
    nlinarith only [Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 1000),
      Nat.mul_le_mul_left (a * U) hl]
  have hg' := Nat.pow_lt_pow_left hg (show 31 ≠ 0 by decide)
  rw [mul_pow, mul_pow] at hg'
  by_contra! hsmall
  have hn' := (Nat.mul_le_mul_left ((a*1157)^31) (show 15960 + 31*k ≤ 15960 + 31*K by omega)).trans hn
  nlinarith only [Nat.mul_lt_mul_of_pos_left hg' (by decide : 0 < 15960),
    Nat.mul_le_mul_left ((a*1157)^31) ht, Nat.mul_le_mul_right (V^31) hn']

lemma sieve_card {a b K : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ 47 ≤ p ∧ p % 12 = 11 ∧
      ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11)
    (hn : (a*1157)^31 * (15960+31*K) ≤ (b*1000)^31 * 15960)
    (hg : b * (∏ p ∈ s, (p-1)) < a * (∏ p ∈ s, p)) : K < s.card := by
  have hs := small_factors (s.filter fun p => p < 23940) (by
    intro p hp
    obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, h47, hm, hd⟩ := h p hp
    exact ⟨hpr, h47, hm, hl, hd⟩)
  have ht := tail_bound (s.filter fun p => ¬ p < 23940) (by
    intro p hp
    obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, _, hm, hd⟩ := h p hp
    exact ⟨hpr, le_of_not_gt hl, hm, hd⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun p => p < 23940) (fun p => p-1),
    ← Finset.prod_filter_mul_prod_filter_not s (fun p => p < 23940) (fun p => p)] at hg
  exact (combine_bounds hn hs ht hg).trans_le (Finset.card_filter_le _ _)

lemma abundancy_bound {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p - 1)) * sigma 1 (n^2) ≤
    (∏ p ∈ n.primeFactors, p) * n^2 := by
  have hσ : (∏ p ∈ n.primeFactors, sigma 1 ((p ^ n.factorization p) ^ 2)) = sigma 1 (n ^ 2) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hn),
      Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_comm 2, pow_mul]
  have hs : (∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ 2) = n ^ 2 := by
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hn]
  rw [← hσ, ← hs, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun p hp =>
    (Nat.le_succ _).trans_eq (sigma_sq_ident (Nat.prime_of_mem_primeFactors hp))

lemma support_ratio {n : ℕ} (hn : 1 < n) (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) :
    3 * (∏ p ∈ n.primeFactors, (p - 1)) < 2 * (∏ p ∈ n.primeFactors, p) := by
  have hc : n.primeFactors.card ≠ 0 := by
    intro he
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp he)
    omega
  obtain ⟨p, a, y, hp, ha, hy, hcop, heq, hpn, _, hmin⟩ :=
    peel (by omega : 0 < n) (show n.primeFactors.card = (n.primeFactors.card - 1) + 1 by omega)
  have hp5 := h5 p hpn
  rw [heq, sigma_mul_coprime_sq (hcop.pow_left a), mul_pow, ← mul_assoc, ← mul_assoc] at h
  have hr := raise_block hp hp5 ha h
  have hs := abundancy_bound hy.ne'
  have hf : p ∉ y.primeFactors := fun hh => (hmin p hh).false
  have hd : 0 < ∏ q ∈ y.primeFactors, (q - 1) := Finset.prod_pos fun q hq =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
  rw [heq, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hy.ne',
    Nat.primeFactors_pow _ ha.ne', hp.primeFactors, Finset.singleton_union,
    Finset.prod_insert hf, Finset.prod_insert hf]
  apply Nat.lt_of_mul_lt_mul_right (a := y ^ 2)
  nlinarith only [Nat.mul_lt_mul_of_pos_left hr hd, Nat.mul_le_mul_left (2*p) hs]

lemma allowed_primes {n : ℕ} (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2)
    {p : ℕ} (hp : p ∈ n.primeFactors) (he : n.factorization p % 3 = 1) :
    p.Prime ∧ 47 ≤ p ∧ p % 12 = 11 ∧
      ∀ d : ℕ, Odd d → d ∣ p ^ 2 + p + 1 → d % 12 = 1 ∨ d % 12 = 11 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hres := low_exponent hp (h5 p hp) (fun _ ho hd => split_dvd h ho hd) he
  refine ⟨hprime, hres.2, hres.1, ?_⟩
  intro d ho hd
  apply split_dvd h ho
  have hm := geom_dvd (a := n.factorization p) hprime (show 3 ∣ n.factorization p * 2 + 1 by omega)
  rw [show (∑ i ∈ Finset.range 3, p ^ i) = p ^ 2 + p + 1 by
    norm_num [Finset.sum_range_succ]; ring] at hm
  exact hd.trans (hm.trans (sigma_block_dvd hp))

lemma no_exception {n : ℕ} (hn : 1 < n) (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2)
    (he : ∀ p ∈ n.primeFactors, n.factorization p % 3 = 1) :
    1600000 < n.primeFactors.card :=
  sieve_card (a := 2) (b := 3) n.primeFactors
    (fun p hp => allowed_primes h5 h hp (he p hp)) (by decide +kernel) (support_ratio hn h5 h)

lemma one_exception {n r : ℕ} (hn : 1 < n) (h5 : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) (hr : r ∈ n.primeFactors)
    (he : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p % 3 = 1) :
    1080 < (n.primeFactors.erase r).card := by
  apply sieve_card (a := 5) (b := 6) _ _ (by decide +kernel)
  · have hrt := support_ratio hn h5 h
    rw [← Finset.mul_prod_erase _ (fun p => p-1) hr, ← Finset.mul_prod_erase _ (fun p => p) hr] at hrt
    have hr5 := h5 r hr
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    have hle := Nat.mul_le_mul_right (3 * ∏ p ∈ n.primeFactors.erase r, (p-1))
      (show 4 * r ≤ 5 * (r-1) by omega)
    nlinarith only [hrt, hle]
  · intro p hp
    obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp hp
    exact allowed_primes h5 h hmem (he p hmem hneq)

lemma block_delta {p a v : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 0 < a)
    (h : 2 * sigma 1 ((p ^ a) ^ 2) * sigma 1 (v ^ 2) + 1 = 3 * (p ^ a) ^ 2 * v ^ 2) :
    ∃ d : ℕ, 2 ≤ d ∧ Even d ∧ 2 * p * sigma 1 (v ^ 2) = 3 * (p-1) * v ^ 2 + d := by
  obtain ⟨k, d, hd, he, _, hk, hkd, _⟩ := euclidean_steps hp h5 ha h
  refine ⟨d, by obtain ⟨w, hw⟩ := he; omega, he, ?_⟩
  zify [show 1 ≤ p by omega] at hk hkd ⊢
  linear_combination (p : ℤ) * hk + hkd

-- With P = p^(2a) and Q = q^(2b), eliminate the two geometric sums S, T.
-- The two positive remainders are complementary divisors of AB - Z.
set_option maxHeartbeats 900000 in
lemma factor_pair {A B p q P Q S T d e : ℕ}
    (hS : (p-1)*S+1 = p*P) (hT : (q-1)*T+1 = q*Q)
    (h : B*S*T+1 = A*P*Q) (hBp : 0 < B*p)
    (hd : B*p*T = A*(p-1)*Q+d) (he : B*q*S = A*(q-1)*P+e) :
    ∃ Z : ℕ, 0 < Z ∧ Z + A*(p-1)*(q-1) = B*p*q ∧ d*e + Z = A*B ∧
      Z*P = B*q + (p-1)*e ∧ Z*Q = B*p + (q-1)*d := by
  have ht : B*p*q*Q = A*(p-1)*(q-1)*Q + (B*p+(q-1)*d) := by
    linear_combination (q-1) * hd - (B*p) * hT
  have hpos : A*(p-1)*(q-1) < B*p*q := Nat.lt_of_mul_lt_mul_right
    (show A*(p-1)*(q-1)*Q < B*p*q*Q by omega)
  obtain ⟨Z, hZ⟩ := Nat.exists_eq_add_of_le hpos.le
  have hz : Z + A*(p-1)*(q-1) = B*p*q := by omega
  refine ⟨Z, by omega, hz, ?_, ?_, ?_⟩
  · have heQ : e*Q + (q-1) = B*S := by
      linear_combination (q-1)*h - Q*he - (B*S)*hT
    linear_combination hz - e*hd - (A*(p-1))*heQ - (B*p*T)*he +
      (B*p*q)*h - (A*B*p*P)*hT - (A*B)*hS
  · linear_combination P*hz + (p-1)*he - (B*q)*hS
  · linear_combination Q*hz + ht

-- Use Q ≥ q^4 and Z, e ≥ 2. A first estimate gives q ≤ A, which
-- improves the bound to 4q³ ≤ B(A+1) < A².
lemma pair_bound {A B p q Q d e Z : ℕ} (hB : B < A) (hpq : p < q) (hq : 5 ≤ q)
    (hQ : q ^ 4 ≤ Q) (hZ : 2 ≤ Z) (he : 2 ≤ e)
    (hprod : d*e + Z = A*B) (heq : Z*Q = B*p+(q-1)*d) :
    4 * q ^ 3 < A ^ 2 := by
  have hd : 2*d ≤ A*B := by nlinarith only [Nat.mul_le_mul_left d he, hprod, hZ]
  have hmain : 4 * q ^ 4 ≤ 2 * B * q + (q-1) * (A*B) := by
    nlinarith only [hQ, Nat.mul_le_mul_right Q hZ, heq, Nat.mul_le_mul_left B hpq.le,
      Nat.mul_le_mul_left (q-1) hd]
  have hb : 4 * q ^ 3 ≤ B * (A+2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    nlinarith only [hmain, Nat.mul_le_mul_right (A*B) (Nat.sub_le q 1)]
  have hqa : q ≤ A := by
    by_contra! hlt
    have hh := Nat.mul_le_mul (hB.trans hlt).le (show A+2 ≤ 2*q by omega)
    have ht := Nat.pow_le_pow_right (show 0 < q by omega) (show 2 ≤ 3 by decide)
    nlinarith only [hh, ht, hb, show 0 < q ^ 2 by positivity]
  have hg : 4 * q ^ 3 ≤ B * (A+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    have hw := Nat.mul_le_mul_right (A*B) (show q-1+1 = q by omega).le
    have hv := Nat.mul_le_mul_right B hqa
    nlinarith only [hmain, hw, hv]
  nlinarith only [hg, Nat.mul_le_mul_right (A+1) (show B+1 ≤ A from hB)]

lemma proper_deficit {A B P Q S T : ℕ} (hS : P ≤ S) (hT : Q ≤ T)
    (h : B*S*T+1 = A*P*Q) : B < A := by
  by_contra! hle
  have := Nat.mul_le_mul (Nat.mul_le_mul hle hS) hT
  omega

lemma bound_first {p q A B : ℕ} (hp : 1 ≤ p) (hpq : p < q) (h : B < A)
    (hl : A*(p-1)*(q-1) < B*p*q) : (A-B)*p < 2*A := by
  have hq : 1 ≤ q := hp.trans hpq.le
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  have hh := Nat.mul_le_mul_left A hpq.le
  zify [hq, hp, h.le] at hh hl ⊢
  nlinarith only [hh, hl, Nat.cast_nonneg (α := ℤ) A]

set_option maxHeartbeats 1400000 in
lemma double_completion {p q a b y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (ha : 0 < a) (hb : 2 ≤ b)
    (hy : 0 < y) (hpy : p.Coprime y) (hqy : q.Coprime y)
    (h : 2 * sigma 1 ((p ^ a * (q ^ b * y)) ^ 2) + 1 = 3 * (p ^ a * (q ^ b * y)) ^ 2) :
    let A := 3 * y ^ 2
    let B := 2 * sigma 1 (y ^ 2)
    let Z := B*p*q - A*(p-1)*(q-1)
    let N := A*B-Z
    B < A ∧ (A-B)*p < 2*A ∧ 4*q^3 < A^2 ∧ 2 ≤ Z ∧ Z < A*B ∧
    ∃ d ∈ N.divisors, Even d ∧ Even (N/d) ∧
      Z*(p^a)^2 = B*q+(p-1)*(N/d) ∧ Z*(q^b)^2 = B*p+(q-1)*d := by
  let A := 3 * y ^ 2
  let B := 2 * sigma 1 (y ^ 2)
  let S := sigma 1 ((p ^ a) ^ 2)
  let T := sigma 1 ((q ^ b) ^ 2)
  let P := (p ^ a) ^ 2
  let Q := (q ^ b) ^ 2
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hx := Nat.coprime_mul_iff_right.mpr ⟨hpq'.pow_right b, hpy⟩
  rw [sigma_mul_coprime_sq (hx.pow_left a), sigma_mul_coprime_sq (hqy.pow_left b),
    mul_pow, mul_pow] at h
  have hfull : B*S*T+1 = A*P*Q := by
    unfold A B S T P Q
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hBA := proper_deficit (by unfold P S; rw [OMA.R_mo_235576_R2.parts]; omega)
    (by unfold Q T; rw [OMA.R_mo_235576_R2.parts]; omega) hfull
  have hB : 0 < B := by unfold B; rw [OMA.R_mo_235576_R2.parts]; positivity
  obtain ⟨d, hd2, hdE, hd⟩ := block_delta hp hp5 ha (v := q^b*y) (by
    rw [sigma_mul_coprime_sq (hqy.pow_left b), mul_pow]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  obtain ⟨e, he2, heE, he⟩ := block_delta hq (by omega) (show 0 < b by omega) (v := p^a*y) (by
    rw [sigma_mul_coprime_sq (hpy.pow_left a), mul_pow]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  rw [sigma_mul_coprime_sq (hqy.pow_left b), mul_pow] at hd
  rw [sigma_mul_coprime_sq (hpy.pow_left a), mul_pow] at he
  have hd' : B*p*T = A*(p-1)*Q+d := by
    unfold A B T Q
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hd
  have he' : B*q*S = A*(q-1)*P+e := by
    unfold A B S P
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  obtain ⟨Z, hz, hZ, hprod, hP, hQ⟩ := factor_pair (sigma_sq_ident hp) (sigma_sq_ident hq)
    hfull (Nat.mul_pos hB hp.pos) hd' he'
  have hZ2 : 2 ≤ Z := by
    have h1 : 2 ∣ A*B := dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    have h2 : 2 ∣ d*e := dvd_mul_of_dvd_left hdE.two_dvd _
    omega
  have hZlt : Z < A*B := by have := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < e); omega
  have hQge : q ^ 4 ≤ Q := by
    unfold Q
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  have hpbound := bound_first hp.one_lt.le hpq hBA (by omega)
  have hqbound := pair_bound hBA hpq (by omega) hQge hZ2 he2 hprod hQ
  have hZ' : B*p*q - A*(p-1)*(q-1) = Z := by omega
  have hN : A*B - Z = d*e := by omega
  dsimp only
  unfold A B at hZ' hN
  rw [hZ', hN]
  refine ⟨hBA, hpbound, hqbound, hZ2, hZlt, d, Nat.mem_divisors.mpr
    ⟨dvd_mul_right _ _, (Nat.mul_pos (by omega) (by omega)).ne'⟩, hdE, ?_⟩
  rw [Nat.mul_div_cancel_left _ (show 0 < d by omega)]
  exact ⟨heE, hP, hQ⟩

lemma remove_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ∃ y : ℕ, 0 < y ∧ p.Coprime y ∧ n = p ^ n.factorization p * y ∧
      y.primeFactors = n.primeFactors.erase p ∧
      ∀ q ∈ y.primeFactors, y.factorization q = n.factorization q := by
  obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
  let y := n / p ^ n.factorization p
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))
    (Nat.pow_pos hp'.pos)
  have hc : p.Coprime y := Nat.coprime_ordCompl hp' hn
  have hx : p ^ n.factorization p * y = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ha := hp'.factorization_pos_of_dvd hn hd
  have hnot : p ∉ y.primeFactors := fun he =>
    hp'.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp he).2.1
  refine ⟨y, hy, hc, hx.symm, ?_, ?_⟩
  · have ht := Nat.primeFactors_mul (pow_ne_zero (n.factorization p) hp'.ne_zero) hy.ne'
    rw [hx, Nat.primeFactors_pow _ ha.ne', hp'.primeFactors, Finset.singleton_union] at ht
    rw [ht, Finset.erase_insert hnot]
  · intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hqnd : ¬ q ∣ p ^ n.factorization p := fun hh =>
      hnot (((Nat.prime_dvd_prime_iff_eq hq' hp').mp (hq'.dvd_of_dvd_pow hh)) ▸ hq)
    have hdec := Nat.factorization_mul_of_coprime (hc.pow_left (n.factorization p))
    rw [hx] at hdec
    rw [hdec, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqnd, zero_add]

lemma remove_two {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hpq : p < q) :
    ∃ y : ℕ, 0 < y ∧ p.Coprime y ∧ q.Coprime y ∧
      n = p ^ n.factorization p * (q ^ n.factorization q * y) ∧
      y.primeFactors = (n.primeFactors.erase p).erase q ∧
      ∀ r ∈ y.primeFactors, y.factorization r = n.factorization r := by
  obtain ⟨v, _, hpv, hx, hs, hf⟩ := remove_factor hp
  have hqv : q ∈ v.primeFactors := hs.symm ▸ Finset.mem_erase.mpr ⟨hpq.ne', hq⟩
  obtain ⟨y, hy, hqy, hv, ht, hg⟩ := remove_factor hqv
  rw [hv, Nat.coprime_mul_iff_right] at hpv
  refine ⟨y, hy, hpv.2, hqy, ?_, ?_, ?_⟩
  · rw [hf q hqv] at hv
    exact hx.trans (congrArg (fun z => p ^ n.factorization p * z) hv)
  · rw [ht, hs]
  · intro r hr
    exact (hg r hr).trans (hf r (Finset.mem_erase.mp (ht ▸ hr)).2)

lemma recover_power {p a Z R : ℕ} (hp : p.Prime) (hz : 0 < Z) (h : Z * (p^a)^2 = R) :
    Nat.log p (R / Z) / 2 = a := by
  rw [← h, Nat.mul_div_cancel_left _ hz, ← pow_mul, Nat.log_pow hp.one_lt]
  omega

end QuotientTwo

open QuotientTwo

lemma one_missing (exclude : H2) {n p : ℕ} (hn : 1 < n)
    (h5 : ∀ r ∈ n.primeFactors, 5 ≤ r) (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2)
    (hp : p ∈ n.primeFactors) (hex : n.factorization p % 3 ≠ 1)
    (hrest : ∀ r ∈ n.primeFactors, r ≠ p → n.factorization r % 3 = 1) : False := by
  obtain ⟨y, hy, hc, hxy, hs, hf⟩ := remove_factor hp
  obtain ⟨hpr, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have ha := hpr.factorization_pos_of_dvd hn0 hpd
  have h2 : 2 ≤ n.factorization p := by omega
  have hcard : 1080 < y.primeFactors.card := hs.symm ▸ one_exception hn h5 h hp hrest
  have hgood : ∀ r ∈ y.primeFactors, 47 ≤ r ∧ r % 12 = 11 ∧ y.factorization r % 3 = 1 := by
    intro r hr
    obtain ⟨hne, hrn⟩ := Finset.mem_erase.mp (hs ▸ hr)
    have hx := hrest r hrn hne
    have ht := allowed_primes h5 h hrn hx
    exact ⟨ht.2.1, ht.2.2.1, (hf r hr).symm ▸ hx⟩
  have hclear : ∀ t : ℕ, Odd t → t ∣ sigma 1 (y^2) → t % 12 = 1 ∨ t % 12 = 11 := by
    intro t ho hd
    apply split_dvd h ho
    rw [hxy, OMA.R_mo_235576_R2_H3_R1.sigma_mul_coprime_sq (hc.pow_left _)]
    exact dvd_mul_of_dvd_right hd _
  have hky : n.primeFactors.card = y.primeFactors.card + 1 := by
    rw [hs, Finset.card_erase_of_mem hp]
    have := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨p, hp⟩)
    omega
  have hle : y ≤ n := Nat.le_of_dvd (by omega) (hxy.symm ▸ dvd_mul_left _ _)
  have hsize := (Nat.pow_le_pow_left hle 2).trans (finite_size_bound hn0 h5 h)
  rw [hky] at hsize
  have hx := exclude y hy hcard hgood hclear hsize
  have hσ := h
  rw [hxy, OMA.R_mo_235576_R2_H3_R1.sigma_mul_coprime_sq (hc.pow_left _), mul_pow,
    ← mul_assoc, ← mul_assoc] at hσ
  obtain ⟨hd, he, hq, hk, hX⟩ := forced_quotients hpr (h5 p hp) ha hσ
  dsimp only at hx
  rw [hq] at hx
  have hlog : Nat.log p ((p - 1) * ((3 * y ^ 2 - 2 * sigma 1 (y^2)) /
      (3 * y ^ 2 % (3 * y ^ 2 - 2 * sigma 1 (y^2)))) + 1) / 2 = n.factorization p := by
    rw [hX, ← pow_mul, Nat.log_pow hpr.one_lt]
    omega
  rw [hlog] at hx
  exact hx hpr (h5 p hp) hc hd he hk h2 hex hX

set_option maxHeartbeats 800000 in
lemma two_missing (exclude : H3) {n p q : ℕ} (hn : 1 < n)
    (h5 : ∀ r ∈ n.primeFactors, 5 ≤ r) (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hex : n.factorization p % 3 ≠ 1) (hex' : n.factorization q % 3 ≠ 1)
    (hrest : ∀ r ∈ n.primeFactors, r ≠ p → r < q → n.factorization r % 3 = 1) : False := by
  obtain ⟨y, hy, hpy, hqy, hxy, hs, hf⟩ := remove_two hp hq hpq
  obtain ⟨hpr, hpd, hn0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have ha := hpr.factorization_pos_of_dvd hn0 hpd
  have hb := hqr.factorization_pos_of_dvd hn0 hqd
  have ha2 : 2 ≤ n.factorization p := by omega
  have hb2 : 2 ≤ n.factorization q := by omega
  have h6 := many_primes hn h5 h
  have hky : n.primeFactors.card = y.primeFactors.card + 2 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.ne', hq⟩), Finset.card_erase_of_mem hp]
    omega
  have hcard : 4 ≤ y.primeFactors.card := by omega
  have hmem (r : ℕ) (hr : r ∈ y.primeFactors) : r ≠ p ∧ r ∈ n.primeFactors :=
    Finset.mem_erase.mp (Finset.mem_erase.mp (hs ▸ hr)).2
  have hgood : ∀ r ∈ y.primeFactors, r < q → y.factorization r % 3 = 1 := by
    intro r hr hlt
    rw [hf r hr]
    exact hrest r (hmem r hr).2 (hmem r hr).1 hlt
  have hclear : ∀ t : ℕ, Odd t → t ∣ sigma 1 (y^2) → t % 12 = 1 ∨ t % 12 = 11 := by
    intro t ho hd
    apply split_dvd h ho
    have hx := Nat.coprime_mul_iff_right.mpr
      ⟨((Nat.coprime_primes hpr hqr).mpr hpq.ne).pow_right (n.factorization q), hpy⟩
    rw [hxy, OMA.R_mo_235576_R2_H3_R1.sigma_mul_coprime_sq (hx.pow_left _),
      OMA.R_mo_235576_R2_H3_R1.sigma_mul_coprime_sq (hqy.pow_left _)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have hle : y ≤ n := by
    apply Nat.le_of_dvd (by omega)
    rw [hxy]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hsize := (Nat.pow_le_pow_left hle 2).trans (finite_size_bound hn0 h5 h)
  rw [hky] at hsize
  have hp5 := h5 p hp
  have hsub := double_completion hpr hqr hp5 hpq ha hb2 hy hpy hqy (by rw [← hxy]; exact h)
  dsimp only at hsub
  obtain ⟨hB, hpbd, hqbd, hZ, hZN, d, hd, hdE, heE, hP, hQ⟩ := hsub
  have hx := exclude y hy hcard (fun r hr => h5 r (hmem r hr).2) hclear hsize hB p q
    hpr hqr hp5 hpq hpy hqy hgood hpbd hqbd hZ hZN d hd hdE heE
  dsimp only at hx
  rw [recover_power hpr (by omega) hP, recover_power hqr (by omega) hQ] at hx
  have hlarge := magnitude n (by omega) h5 h6 h
  have hlarge' := hlarge.trans_eq hxy
  exact hx ha2 hex hb2 hex' hlarge' hP hQ

-- Classify by the number of prime exponents outside 1 modulo 3.
lemma exclude_balance (hsieve : H1) (hone : H2) (htwo : H3)
    {n : ℕ} (hn : 1 < n) (h5 : ∀ r ∈ n.primeFactors, 5 ≤ r)
    (h : 2 * sigma 1 (n ^ 2) + 1 = 3 * n ^ 2) : False := by
  let s := n.primeFactors.filter fun r => n.factorization r % 3 ≠ 1
  by_cases hne : s.Nonempty
  · let p := s.min' hne
    have hps : p ∈ s := Finset.min'_mem s hne
    obtain ⟨hp, hex⟩ := Finset.mem_filter.mp hps
    by_cases hmore : (s.erase p).Nonempty
    · let q := (s.erase p).min' hmore
      have hqs : q ∈ s.erase p := Finset.min'_mem _ hmore
      obtain ⟨hqp, hqs'⟩ := Finset.mem_erase.mp hqs
      obtain ⟨hq, hex'⟩ := Finset.mem_filter.mp hqs'
      have hpq : p < q := lt_of_le_of_ne (Finset.min'_le _ _ hqs') hqp.symm
      apply two_missing htwo hn h5 h hp hq hpq hex hex'
      intro r hr hne' hlt
      by_contra hbad
      have hrs : r ∈ s.erase p := Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨hr, hbad⟩⟩
      exact hlt.not_ge (Finset.min'_le _ _ hrs)
    · apply one_missing hone hn h5 h hp hex
      intro r hr hne'
      by_contra hbad
      exact hmore ⟨r, Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨hr, hbad⟩⟩⟩
  · have hall : ∀ r ∈ n.primeFactors, n.factorization r % 3 = 1 := by
      intro r hr
      by_contra hbad
      exact hne ⟨r, Finset.mem_filter.mpr ⟨hr, hbad⟩⟩
    exact (support_ratio hn h5 h).not_ge (hsieve _ (no_exception hn h5 h hall)
      (fun r hr => allowed_primes h5 h hr (hall r hr)))

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R2_H3_R1.H2 := by
  intro hsieve hone htwo p a s e m hp hs h5 hps ha _ hm _ _ hsm
  dsimp only
  intro _ _ heq
  have hn : 1 < p ^ a * (s ^ e * m) := by
    have hx := one_lt_pow' hp.one_lt ha.ne'
    have hy : 0 < s ^ e * m := Nat.mul_pos (Nat.pow_pos hs.pos) (by omega)
    exact hx.trans_le (Nat.le_mul_of_pos_right _ hy)
  exact exclude_balance hsieve hone htwo hn
    (fun _ hr => h5.trans (prime_bound hp hs hps hsm hr)) (unpeel hp hs hps hsm heq)

end OMA.R_mo_235576_R2_H3_R1_H2_R1
