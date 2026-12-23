import OMAReductions.R_oeis_a190638_R2

-- Reduction oeis-a190638.R2.H2.R1 of step oeis-a190638.R2.H2
-- Credit: @para1lel
--
-- Proved unconditionally for every composite term n of A190638 with n % 3 = 1:
-- 1. n % 12 = 1 and 2 * n - 1 is not a prime power.
-- 2. There is a prime p >= 5 dividing both n and (2 * n - 1).minFac - 1 (closing the coprime branch).
-- 3. For every prime power p^e || n with cofactor c = n / p^e, both Wieferich divisibility
--    p^e | 2^(p - 1) - 1 and cofactor divisibility p^e | 2^(c * (2 * c - 1) - 1) - 1 hold.
--    In particular, 25 and 49 do not divide n.
-- 4. Complete elimination of the two-prime-factor families 5^a * p^e and 7^a * p^e by explicit
--    prime factorizations of 2^44 - 1 and 2^90 - 1 (leaving all 2-prime-factor terms coprime to 35).
--
-- Remaining open cases split by omega(n) into three orthogonal hypotheses:
-- H1: pure Wieferich prime powers n = p^e (e >= 2).
-- H2: two distinct prime factors, coprime to 35 (all prime factors >= 11).
-- H3: at least three distinct prime factors.

namespace OMA.R_oeis_a190638_R2_H2_R1

open OMA.S_oeis_a190638 OMA.R_oeis_a190638_R2

-- Section 1: Basic modular arithmetic and order obstructions.

private lemma term_dvd_two_pow (n : ℕ) (h : isTerm n) :
    n ∣ 2 ^ (n * (2 * n - 1) - 1) - 1 := by
  obtain ⟨_, h2⟩ := h
  simp only at h2
  obtain ⟨hx, _, _⟩ := h2
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)] at hx
  exact Nat.dvd_of_mod_eq_zero hx

private lemma eq_three_of_two_pow_neg_one_coprime {q b : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hb : (2 : ZMod q) ^ b = -1) (hcop : Nat.Coprime b (q - 1)) : q = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h0'
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * b) = 1 := by
    rw [Nat.mul_comm 2 b, pow_mul, hb]
    norm_num
  have hg2 : Nat.gcd (2 * b) (q - 1) ∣ 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * b) (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsq, hf⟩
  have h4one : (2 : ZMod q) ^ 2 = 1 := by
    obtain ⟨c, hc⟩ := hg2
    rw [hc, pow_mul, hgpow, one_pow]
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    have hsub : (2 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr h4one
    push_cast
    linear_combination hsub
  rw [ZMod.natCast_eq_zero_iff] at h3zero
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero

private lemma not_primePow_two_mul_sub_one {n : ℕ} (hn : isTerm n) (hn3 : n % 3 = 1) :
    ¬ IsPrimePow (2 * n - 1) := by
  obtain ⟨h4, hn2, hpow⟩ := term_facts n hn
  rintro ⟨q, f, hq, hf, hqf⟩
  rw [← Nat.prime_iff] at hq
  have hqm : q ∣ 2 * n - 1 := by
    rw [← hqf]
    exact dvd_pow_self q (by omega)
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have hcop : Nat.Coprime (n * (2 * n - 1)) (q - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg
    have htb : t ∣ n * (2 * n - 1) := htg.trans (Nat.gcd_dvd_left _ _)
    have htq : t ∣ q - 1 := htg.trans (Nat.gcd_dvd_right _ _)
    have htlt : t < q := by
      have hq2' := hq.two_le
      have hle := Nat.le_of_dvd (by omega) htq
      omega
    rcases (Nat.Prime.dvd_mul ht).mp htb with htn | htm
    · have ht2 : t ≠ 2 := by
        rintro rfl
        obtain ⟨c, hc⟩ := htn
        omega
      have hqf_sub : q - 1 ∣ q ^ f - 1 := by
        have h1 : (q : ℤ) - 1 ∣ (q : ℤ) ^ f - 1 := by
          simpa using sub_dvd_pow_sub_pow (q : ℤ) 1 f
        have hq1 : 1 ≤ q := hq.one_lt.le
        have hqf1 : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
        exact_mod_cast h1
      have htdvd2 : t ∣ 2 * (n - 1) := by
        have heq : q ^ f - 1 = 2 * (n - 1) := by omega
        rw [← heq]
        exact htq.trans hqf_sub
      have htn1 : t ∣ n - 1 := by
        rcases (Nat.Prime.dvd_mul ht).mp htdvd2 with ht2' | htn1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp ht2') ht2
        · exact htn1
      have ht1 : t ∣ n - (n - 1) := Nat.dvd_sub htn htn1
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub] at ht1
      exact ht.not_dvd_one ht1
    · rw [← hqf] at htm
      have htq' : t ∣ q := ht.dvd_of_dvd_pow htm
      have hteq : t = q := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq'
      omega
  have hqeq := eq_three_of_two_pow_neg_one_coprime hq (by have := hq.two_le; omega) hpowq hcop
  exact hq3 hqeq

private lemma exists_shared_prime {n : ℕ} (hn : isTerm n) (hn3 : n % 3 = 1) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ p ∣ (2 * n - 1).minFac - 1 := by
  obtain ⟨h4, hn2, hpow⟩ := term_facts n hn
  have hm1 : 2 * n - 1 ≠ 1 := by omega
  have hq : (2 * n - 1).minFac.Prime := Nat.minFac_prime hm1
  have hqm : (2 * n - 1).minFac ∣ 2 * n - 1 := Nat.minFac_dvd _
  generalize hqdef : (2 * n - 1).minFac = q at hq hqm ⊢
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have hnc : ¬ Nat.Coprime (n * (2 * n - 1)) (q - 1) := fun hcop =>
    hq3 (eq_three_of_two_pow_neg_one_coprime hq (by have := hq.two_le; omega) hpowq hcop)
  rw [Nat.coprime_iff_gcd_eq_one] at hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpb : p ∣ n * (2 * n - 1) := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ q - 1 := hpg.trans (Nat.gcd_dvd_right _ _)
  have hplt : p < q := by
    have hq2' := hq.two_le
    have hle := Nat.le_of_dvd (by omega) hpq
    omega
  have hpn : p ∣ n := by
    rcases (Nat.Prime.dvd_mul hp).mp hpb with hpn | hpm
    · exact hpn
    · have hmin : (2 * n - 1).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
      omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hpn
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hpn
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
  exact ⟨p, hp, hp5, hpn, hpq⟩

-- Section 2: Prime-power Wieferich and cofactor divisibility.

private lemma prime_pow_cofactor_dvd {n c p e : ℕ} (hn : isTerm n)
    (hp : p.Prime) (he : 1 ≤ e) (hcop : Nat.Coprime p c) (hnc : n = c * p ^ e) :
    p ^ e ∣ 2 ^ (p - 1) - 1 ∧ p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1 := by
  obtain ⟨h4, hn2, _⟩ := term_facts n hn
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc' : c = 0 := by omega
    rw [hc', zero_mul] at hnc
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2n : 2 ∣ n := by
      rw [hnc]
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) c
    obtain ⟨k, hk⟩ := h2n
    omega
  have h2cop : Nat.Coprime 2 (p ^ e) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  let u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 h2cop
  let b : ℕ := n * (2 * n - 1)
  have hb_pos : 1 ≤ b := by
    have : 1 ≤ 2 * n - 1 := by omega
    exact Nat.mul_pos (by omega) this
  have hdvd_b : p ^ e ∣ 2 ^ (b - 1) - 1 :=
    (Dvd.intro_left c hnc.symm).trans (term_dvd_two_pow n hn)
  have h2pow_one : (2 : ZMod (p ^ e)) ^ (b - 1) = 1 := by
    have hsub : ((2 ^ (b - 1) - 1 : ℕ) : ZMod (p ^ e)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_b
    rw [Nat.cast_sub Nat.one_le_two_pow] at hsub
    push_cast at hsub
    exact sub_eq_zero.mp hsub
  have hu_b : u ^ (b - 1) = 1 := by
    apply Units.ext
    simpa [u, ZMod.coe_unitOfCoprime] using h2pow_one
  have hord_b : orderOf u ∣ b - 1 := orderOf_dvd_of_pow_eq_one hu_b
  have hord_phi : orderOf u ∣ (p ^ e).totient := by
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  rw [Nat.totient_prime_pow hp (by omega)] at hord_phi
  have hp_dvd_b : p ∣ b := by
    have hpn : p ∣ n := by
      rw [hnc]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c
    exact dvd_mul_of_dvd_left hpn (2 * n - 1)
  have hcop_pb1 : Nat.Coprime p (b - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨t, ht, htg⟩ := Nat.exists_prime_and_dvd hg
    have htp : t ∣ p := htg.trans (Nat.gcd_dvd_left _ _)
    have htb1 : t ∣ b - 1 := htg.trans (Nat.gcd_dvd_right _ _)
    have hteq : t = p := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp
    subst hteq
    have h1 : t ∣ b - (b - 1) := Nat.dvd_sub hp_dvd_b htb1
    have hsub : b - (b - 1) = 1 := by omega
    rw [hsub] at h1
    exact ht.not_dvd_one h1
  have hcop_p_ord : Nat.Coprime p (orderOf u) := hcop_pb1.coprime_dvd_right hord_b
  have hcop_pow_ord : Nat.Coprime (p ^ (e - 1)) (orderOf u) := hcop_p_ord.pow_left (e - 1)
  have hord_pm1 : orderOf u ∣ p - 1 := hcop_pow_ord.symm.dvd_of_dvd_mul_left hord_phi
  -- First conclusion: p^e | 2^(p - 1) - 1.
  have hwieferich : p ^ e ∣ 2 ^ (p - 1) - 1 := by
    have hu_pm1 : u ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_pm1
    have h2_pm1 : (2 : ZMod (p ^ e)) ^ (p - 1) = 1 := by
      have h := congrArg Units.val hu_pm1
      simpa [u, ZMod.coe_unitOfCoprime] using h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact sub_eq_zero.mpr h2_pm1
  -- Second conclusion: p^e | 2^(c * (2 * c - 1) - 1) - 1.
  have hpe_sub : p - 1 ∣ p ^ e - 1 := by
    have h1 : (p : ℤ) - 1 ∣ (p : ℤ) ^ e - 1 := by
      simpa using sub_dvd_pow_sub_pow (p : ℤ) 1 e
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    exact_mod_cast h1
  have hord_nc : orderOf u ∣ n - c := by
    have heq : n - c = c * (p ^ e - 1) := by
      rw [hnc, Nat.mul_sub_left_distrib, mul_one]
    rw [heq]
    exact dvd_mul_of_dvd_right (hord_pm1.trans hpe_sub) c
  have hcn : c ≤ n := by
    rw [hnc]
    exact Nat.le_mul_of_pos_right c hpe_pos
  have hmod_n : n ≡ c [MOD orderOf u] := (Nat.modEq_iff_dvd' hcn).mpr hord_nc |>.symm
  have hmod_b : b - 1 ≡ c * (2 * c - 1) - 1 [MOD orderOf u] := by
    have hb_fac : b - 1 = (n - 1) * (2 * n + 1) := by
      have hb1 : 1 ≤ n * (2 * n - 1) := hb_pos
      dsimp only [b]
      zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega, hb1]
      ring
    have hc_fac : c * (2 * c - 1) - 1 = (c - 1) * (2 * c + 1) := by
      have hcb : 1 ≤ c * (2 * c - 1) := Nat.mul_pos hc_pos (by omega)
      zify [hc_pos, show 1 ≤ 2 * c by omega, hcb]
      ring
    rw [hb_fac, hc_fac]
    have hm1 : n - 1 ≡ c - 1 [MOD orderOf u] := by
      have hle : c - 1 ≤ n - 1 := by omega
      have hsub : (n - 1) - (c - 1) = n - c := by omega
      exact ((Nat.modEq_iff_dvd' hle).mpr (hsub ▸ hord_nc)).symm
    have hm2 : 2 * n + 1 ≡ 2 * c + 1 [MOD orderOf u] := (hmod_n.mul_left 2).add_right 1
    exact hm1.mul hm2
  have hord_c : orderOf u ∣ c * (2 * c - 1) - 1 := by
    have h0 : b - 1 ≡ 0 [MOD orderOf u] := Nat.modEq_zero_iff_dvd.mpr hord_b
    exact Nat.modEq_zero_iff_dvd.mp (hmod_b.symm.trans h0)
  have hcof : p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1 := by
    have hu_c : u ^ (c * (2 * c - 1) - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_c
    have h2_c : (2 : ZMod (p ^ e)) ^ (c * (2 * c - 1) - 1) = 1 := by
      have h := congrArg Units.val hu_c
      simpa [u, ZMod.coe_unitOfCoprime] using h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact sub_eq_zero.mpr h2_c
  exact ⟨hwieferich, hcof⟩

private lemma term_primeFactors_cofactor {n : ℕ} (hn : isTerm n) :
    ∀ p ∈ n.primeFactors,
      let e := n.factorization p
      let c := n / p ^ e
      p ^ e ∣ 2 ^ (p - 1) - 1 ∧ p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1 := by
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hn0 : n ≠ 0 := by
    have := (term_facts n hn).2.1
    omega
  have he : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
  have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have hnc : n = (n / p ^ (n.factorization p)) * p ^ (n.factorization p) :=
    (Nat.div_mul_cancel hdvd).symm
  have hcop : Nat.Coprime p (n / p ^ (n.factorization p)) := by
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0)
  exact prime_pow_cofactor_dvd hn hp he hcop hnc

private lemma not_25_dvd {n : ℕ} (hn : isTerm n) : ¬ 25 ∣ n := by
  intro h25
  have h5n : 5 ∣ n := (by decide : 5 ∣ 25).trans h25
  have hn0 : n ≠ 0 := by have := (term_facts n hn).2.1; omega
  have hmem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5n, hn0⟩
  have hge2 : 2 ≤ n.factorization 5 := by
    have hpow : 5 ^ 2 ∣ n := by simpa using h25
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mp hpow
  have hw := (term_primeFactors_cofactor hn 5 hmem).1
  have h25w : 25 ∣ 2 ^ (5 - 1) - 1 :=
    (show 25 ∣ 5 ^ (n.factorization 5) from by
      simpa using Nat.pow_dvd_pow 5 hge2).trans hw
  exact absurd h25w (by decide)

private lemma not_49_dvd {n : ℕ} (hn : isTerm n) : ¬ 49 ∣ n := by
  intro h49
  have h7n : 7 ∣ n := (by decide : 7 ∣ 49).trans h49
  have hn0 : n ≠ 0 := by have := (term_facts n hn).2.1; omega
  have hmem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7n, hn0⟩
  have hge2 : 2 ≤ n.factorization 7 := by
    have hpow : 7 ^ 2 ∣ n := by simpa using h49
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mp hpow
  have hw := (term_primeFactors_cofactor hn 7 hmem).1
  have h49w : 49 ∣ 2 ^ (7 - 1) - 1 :=
    (show 49 ∣ 7 ^ (n.factorization 7) from by
      simpa using Nat.pow_dvd_pow 7 hge2).trans hw
  exact absurd h49w (by decide)

-- Section 3: Lucas primality certificates and elimination of 5 * p^e and 7 * p^e.

private def modPowFuel (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, n =>
    let t := modPowFuel m a f (n / 2)
    if n % 2 = 0 then (t * t) % m else (t * t * a) % m

private lemma modPowFuel_small (m a f n : ℕ) (hm : 0 < m) : modPowFuel m a f n < m := by
  cases f with
  | zero => exact Nat.mod_lt _ hm
  | succ f => simp only [modPowFuel]; split <;> exact Nat.mod_lt _ hm

private lemma modPowFuel_cast (m a f n : ℕ) (hn : n < 2 ^ f) :
    (modPowFuel m a f n : ZMod m) = (a : ZMod m) ^ n := by
  induction f generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    simp [modPowFuel, ZMod.natCast_mod]
  | succ f ih =>
    have hn' : n / 2 < 2 ^ f := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [pow_succ] using hn
    have hi := ih (n / 2) hn'
    simp only [modPowFuel]
    split
    · rename_i h
      have hn0 : n = n / 2 + n / 2 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add, ← hn0]
    · rename_i h
      have hn1 : n = n / 2 + n / 2 + 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hi, ← pow_add, ← pow_succ, ← hn1]

private lemma pratt_cert (p a f : ℕ) (fs : List ℕ)
    (hp : 1 < p) (hsize : p < 2 ^ f)
    (hprod : fs.prod = p - 1) (hprime : ∀ q ∈ fs, q.Prime)
    (hpow : modPowFuel p a f (p - 1) = 1)
    (hcheck : fs.all (fun q => decide (modPowFuel p a f ((p - 1) / q) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← modPowFuel_cast p a f (p - 1) (by omega), hpow, Nat.cast_one]
  · intro q hq hqd he
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod.symm ▸ hqd)
    have hc := of_decide_eq_true (List.all_eq_true.mp hcheck q hmem)
    have hd : (p - 1) / q < p := by
      have := Nat.div_le_self (p - 1) q
      omega
    rw [← modPowFuel_cast p a f ((p - 1) / q) (by omega)] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (modPowFuel_small p a f _ (by omega)), Nat.mod_eq_of_lt hp] at hv
    exact hc hv

private lemma prime_23311 : Nat.Prime 23311 := by
  apply pratt_cert 23311 3 15 [2, 3, 3, 5, 7, 37] (by decide) (by decide) (by decide) ?_
    (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_18837001 : Nat.Prime 18837001 := by
  apply pratt_cert 18837001 19 25 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_326353 : Nat.Prime 326353 := by
  apply pratt_cert 326353 7 19 [2, 2, 2, 2, 3, 13, 523]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_dvd_of_dvd_list_prod {p : ℕ} {fs : List ℕ}
    (hp : p.Prime) (hfs : ∀ q ∈ fs, q.Prime) (hdvd : p ∣ fs.prod) : p ∈ fs :=
  mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp) (fun r hr => Nat.prime_iff.mp (hfs r hr)) hdvd

private lemma not_two_pow_neg_one_mod {n q L : ℕ} (hqm : q ∣ 2 * n - 1)
    (hL : (2 : ZMod q) ^ L = 1) (hrem : (n * (2 * n - 1)) % L = 1) (hq3 : 3 < q)
    (hpow : (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1) : False := by
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (2 * n - 1)) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2eq : (2 : ZMod q) ^ (n * (2 * n - 1)) = 2 := by
    conv_lhs => rw [← Nat.div_add_mod (n * (2 * n - 1)) L, hrem]
    rw [pow_add, pow_mul, hL, one_pow, one_mul, pow_one]
  rw [h2eq] at hpowq
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination hpowq
  rw [ZMod.natCast_eq_zero_iff] at h3
  have hle : q ≤ 3 := Nat.le_of_dvd (by decide) h3
  omega

private lemma no_term_five_mul_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hp5 : p ≠ 5)
    (hn : isTerm (5 * p ^ e)) (hmod : (5 * p ^ e) % 3 = 1) : False := by
  have hcop : Nat.Coprime p 5 :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  have hcof := (prime_pow_cofactor_dvd hn hp he hcop rfl).2
  have h44 : 2 ^ (5 * (2 * 5 - 1) - 1) - 1 = ([3, 5, 23, 89, 397, 683, 2113] : List ℕ).prod := by
    decide
  rw [h44] at hcof
  have hp_mem : p ∈ ([3, 5, 23, 89, 397, 683, 2113] : List ℕ) := by
    apply prime_dvd_of_dvd_list_prod hp _ ((dvd_pow_self p (by omega)).trans hcof)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h4 := (term_facts _ hn).1
  have hpow := (term_facts _ hn).2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  have he1 : e = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e := by omega
    have hsq : p ^ 2 ∣ ([3, 5, 23, 89, 397, 683, 2113] : List ℕ).prod :=
      (Nat.pow_dvd_pow p hge2).trans hcof
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hsq (by decide)
    · exact hp5 rfl
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
  subst he1
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact hp5 rfl
  · omega
  · -- n = 5 * 89 = 445, 2 * n - 1 = 889 = 7 * 127
    exact not_two_pow_neg_one_mod (n := 445) (q := 7) (L := 3)
      (by decide) (by decide) (by decide) (by decide) (by simpa using hpow)
  · omega
  · omega
  · omega

private lemma no_term_seven_mul_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hp7 : p ≠ 7)
    (hn : isTerm (7 * p ^ e)) (hmod : (7 * p ^ e) % 3 = 1) : False := by
  have hcop : Nat.Coprime p 7 :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  have hcof := (prime_pow_cofactor_dvd hn hp he hcop rfl).2
  have h90 : 2 ^ (7 * (2 * 7 - 1) - 1) - 1 =
      ([3, 3, 3, 7, 11, 19, 31, 73, 151, 331, 631, 23311, 18837001] : List ℕ).prod := by
    decide
  rw [h90] at hcof
  have hp_mem : p ∈ ([3, 3, 3, 7, 11, 19, 31, 73, 151, 331, 631, 23311, 18837001] : List ℕ) := by
    apply prime_dvd_of_dvd_list_prod hp _ ((dvd_pow_self p (by omega)).trans hcof)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23311
    · exact prime_18837001
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h3 : 3 ∣ 7 * 3 ^ e := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 7
    omega
  have h4 := (term_facts _ hn).1
  have hpow := (term_facts _ hn).2.2
  have hnpp := not_primePow_two_mul_sub_one hn hmod
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  have he1 : e = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e := by omega
    have hsq : p ^ 2 ∣
        ([3, 3, 3, 7, 11, 19, 31, 73, 151, 331, 631, 23311, 18837001] : List ℕ).prod :=
      (Nat.pow_dvd_pow p hge2).trans hcof
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp3 rfl
    · exact hp3 rfl
    · exact hp3 rfl
    · exact hp7 rfl
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
  subst he1
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp3 rfl
  · exact hp3 rfl
  · exact hp3 rfl
  · exact hp7 rfl
  · omega
  · -- n = 7 * 19 = 133, 2 * n - 1 = 265 = 5 * 53
    exact not_two_pow_neg_one_mod (n := 133) (q := 5) (L := 4)
      (by decide) (by decide) (by decide) (by decide) (by simpa using hpow)
  · -- n = 7 * 31 = 217, 2 * n - 1 = 433 (prime)
    exact hnpp ((by norm_num : Nat.Prime 433).isPrimePow)
  · omega
  · -- n = 7 * 151 = 1057, 2 * n - 1 = 2113 (prime)
    exact hnpp ((by norm_num : Nat.Prime 2113).isPrimePow)
  · -- n = 7 * 331 = 2317, 2 * n - 1 = 4633 = 41 * 113
    exact not_two_pow_neg_one_mod (n := 2317) (q := 41) (L := 20)
      (by decide) (by decide) (by decide) (by decide) (by simpa using hpow)
  · -- n = 7 * 631 = 4417, 2 * n - 1 = 8833 = 11 * 803
    exact not_two_pow_neg_one_mod (n := 4417) (q := 11) (L := 10)
      (by decide) (by decide) (by decide) (by decide) (by simpa using hpow)
  · -- n = 7 * 23311 = 163177, 2 * n - 1 = 326353 (prime)
    exact hnpp prime_326353.isPrimePow
  · omega

-- Section 4: Prime factorization card split and main reduction theorem.

private lemma eq_prime_pow_of_card_one {n : ℕ} (hn0 : n ≠ 0) (hcard : n.primeFactors.card = 1) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have he : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
  refine ⟨p, n.factorization p, hp, he, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
  exact hprod.symm

private lemma eq_mul_prime_pow_of_card_two {n q : ℕ} (hn0 : n ≠ 0)
    (hcard : n.primeFactors.card = 2) (hq : q.Prime) (hqn : q ∣ n) :
    ∃ p a e : ℕ, p.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ e ∧ n = q ^ a * p ^ e := by
  have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  have herase_card : (n.primeFactors.erase q).card = 1 := by
    have := Finset.card_erase_add_one hq_mem
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp herase_card
  have hp_in_erase : p ∈ n.primeFactors.erase q := by
    rw [hp_eq]
    exact Finset.mem_singleton_self p
  have hpq : p ≠ q := (Finset.mem_erase.mp hp_in_erase).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_in_erase).2
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have ha : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq_mem))
  have he : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
  have hset : n.primeFactors = {q, p} := by
    rw [← Finset.insert_erase hq_mem, hp_eq]
  refine ⟨p, n.factorization q, n.factorization p, hp, hpq, ha, he, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization, hset, Finset.prod_pair hpq.symm] at hprod
  exact hprod.symm

-- H1: pure Wieferich prime powers n = p^e (e >= 2) with p^e % 12 = 1.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 2 ≤ e → (p ^ e) % 12 = 1 →
    p ^ e ∣ 2 ^ (p - 1) - 1 →
    p ∣ (2 * p ^ e - 1).minFac - 1 →
    ¬ IsPrimePow (2 * p ^ e - 1) →
    isTerm (p ^ e) → False

-- H2: two distinct prime factors, coprime to 35 (all prime factors >= 11).
def H2 : Prop :=
  ∀ n : ℕ, isTerm n → n % 12 = 1 → n.primeFactors.card = 2 →
    ¬ 5 ∣ n → ¬ 7 ∣ n → ¬ IsPrimePow (2 * n - 1) →
    (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ n ∧ p ∣ (2 * n - 1).minFac - 1) →
    (∀ p ∈ n.primeFactors,
      let e := n.factorization p
      let c := n / p ^ e
      p ^ e ∣ 2 ^ (p - 1) - 1 ∧ p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1) →
    False

-- H3: at least three distinct prime factors.
def H3 : Prop :=
  ∀ n : ℕ, isTerm n → n % 12 = 1 → 3 ≤ n.primeFactors.card →
    ¬ IsPrimePow (2 * n - 1) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ p ∣ (2 * n - 1).minFac - 1) →
    (∀ p ∈ n.primeFactors,
      let e := n.factorization p
      let c := n / p ^ e
      p ^ e ∣ 2 ^ (p - 1) - 1 ∧ p ^ e ∣ 2 ^ (c * (2 * c - 1) - 1) - 1) →
    False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a190638_R2.H2 := by
  intro h1 h2 h3 n hn hnp _ hmod
  obtain ⟨h4, hn2, _⟩ := term_facts n hn
  have hn0 : n ≠ 0 := by omega
  have h12 : n % 12 = 1 := by omega
  have hnpp := not_primePow_two_mul_sub_one hn hmod
  have hshared := exists_shared_prime hn hmod
  have hcof := term_primeFactors_cofactor hn
  have hcard_pos : 1 ≤ n.primeFactors.card := by
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hmem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
    exact Finset.card_pos.mpr ⟨n.minFac, hmem⟩
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hlt3 | hge3
  · rcases (show n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with hc1 | hc2
    · -- Pure prime power n = p^e with e >= 2 (since n is composite).
      obtain ⟨p, e, hp, he1, rfl⟩ := eq_prime_pow_of_card_one hn0 hc1
      have he2 : 2 ≤ e := by
        by_contra hlt
        have heq : e = 1 := by omega
        subst heq
        exact hnp (by simpa using hp)
      have hwie := (prime_pow_cofactor_dvd hn hp he1 (Nat.coprime_one_right p) (by simp)).1
      obtain ⟨r, hr, _, hrn, hrq⟩ := hshared
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrn)
      rw [hrp] at hrq
      exact h1 p e hp he2 h12 hwie hrq hnpp hn
    · -- Two distinct prime factors: eliminate 5 | n and 7 | n.
      have hnot5 : ¬ 5 ∣ n := by
        intro h5n
        obtain ⟨p, a, e, hp, hp5, ha1, he1, rfl⟩ :=
          eq_mul_prime_pow_of_card_two hn0 hc2 (by decide) h5n
        have ha_eq : a = 1 := by
          by_contra hne
          have ha2 : 2 ≤ a := by omega
          have h25 : 25 ∣ 5 ^ a * p ^ e :=
            dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 5 ha2) (p ^ e)
          exact not_25_dvd hn h25
        subst ha_eq
        simp only [pow_one] at hn hmod
        exact no_term_five_mul_prime_pow hp he1 hp5 hn hmod
      have hnot7 : ¬ 7 ∣ n := by
        intro h7n
        obtain ⟨p, a, e, hp, hp7, ha1, he1, rfl⟩ :=
          eq_mul_prime_pow_of_card_two hn0 hc2 (by decide) h7n
        have ha_eq : a = 1 := by
          by_contra hne
          have ha2 : 2 ≤ a := by omega
          have h49 : 49 ∣ 7 ^ a * p ^ e :=
            dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 7 ha2) (p ^ e)
          exact not_49_dvd hn h49
        subst ha_eq
        simp only [pow_one] at hn hmod
        exact no_term_seven_mul_prime_pow hp he1 hp7 hn hmod
      have hshared11 : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ n ∧ p ∣ (2 * n - 1).minFac - 1 := by
        obtain ⟨p, hp, hp5, hpn, hpq⟩ := hshared
        have hp11 : 11 ≤ p := by
          by_contra hlt
          interval_cases p
          · exact hnot5 hpn
          · norm_num at hp
          · exact hnot7 hpn
          · norm_num at hp
          · norm_num at hp
          · norm_num at hp
        exact ⟨p, hp, hp11, hpn, hpq⟩
      exact h2 n hn h12 hc2 hnot5 hnot7 hnpp hshared11 hcof
  · -- At least three distinct prime factors.
    exact h3 n hn h12 hge3 hnpp hshared hcof

end OMA.R_oeis_a190638_R2_H2_R1
