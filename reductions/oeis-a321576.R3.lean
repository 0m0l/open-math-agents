import OMAStatements.S_oeis_a321576

/-!
# Reduction of A321576 to a nonresidue problem and a two-prime test

The first hypothesis is the exact mathematical statement of MathOverflow 111422.
The second concerns prime factors of the smaller Mersenne numbers at distinct
prime exponents. A factor with order pq is automatically 1 modulo pq.

The semiprime lifting method is due to @gblacher2 (PR 112137), building on
@Value-DD (R1). For the square case see also @timehub-uk's mo-111422.R1
and the original MathOverflow 111422 discussion of the necessary local
divisibility condition. Here the cyclic-unit and CRT argument proves
that the local divisibility condition suffices to give a global root.
-/

namespace OMA.R_oeis_a321576_R3


private lemma dvd_mersenne_iff {r k : ℕ} :
    r ∣ 2 ^ k - 1 ↔ (2 : ZMod r) ^ k = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ k),
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

private lemma all_divisors_modEq {N n : ℕ} (hN : N ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ N → r ≡ 1 [MOD n]) :
    ∀ d : ℕ, d ∣ N → d ≡ 1 [MOD n] := by
  apply Nat.recOnMul
  · simp [hN]
  · intro _
    rfl
  · exact h
  · intro a b ha hb hd
    simpa only [one_mul] using
      (ha (dvd_trans (dvd_mul_right a b) hd)).mul (hb (dvd_trans (dvd_mul_left b a) hd))

/-- At a semiprime exponent, checking only the prime divisors of the two
smaller Mersenne numbers characterizes all divisors of the large one.
The two primes need not be distinct. -/
theorem semiprime_criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∀ d : ℕ, d ∣ 2 ^ (p * q) - 1 → d ≡ 1 [MOD p * q]) ↔
    (∀ r : ℕ, r.Prime → (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) → r ≡ 1 [MOD p * q]) := by
  constructor
  · intro h r _ hr
    apply h
    rcases hr with h | h
    · exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))
    · exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))
  · intro h
    have hpq : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have hpos : 1 < 2 ^ (p * q) := one_lt_pow₀ (by decide) (by omega)
    apply all_divisors_modEq (by omega)
    intro r hr hd
    let : Fact r.Prime := ⟨hr⟩
    let t := orderOf (2 : ZMod r)
    have hpow := dvd_mersenne_iff.mp hd
    have ht : t ∣ p * q := orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨a, b, ha, hb, ht'⟩ := dvd_mul.mp ht
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
    · apply h r hr
      right
      apply dvd_mersenne_iff.mpr
      apply orderOf_dvd_iff_pow_eq_one.mp
      change t ∣ q
      simpa only [ht', one_mul] using hb
    · rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · apply h r hr
        left
        apply dvd_mersenne_iff.mpr
        apply orderOf_dvd_iff_pow_eq_one.mp
        change t ∣ _
        simp [ht']
      · have hx : (2 : ZMod r) ≠ 0 := by
          intro hz
          simp [hz, Nat.ne_of_gt hpq] at hpow
        have hdvd := ZMod.orderOf_dvd_card_sub_one hx
        change t ∣ r - 1 at hdvd
        rw [ht'] at hdvd
        exact ((Nat.modEq_iff_dvd' hr.one_le).mpr hdvd).symm

/-- The full A321576 conjecture is equivalent to a test on two smaller
Mersenne numbers, allowing repeated prime exponents. -/
theorem full_criterion :
    (∀ n : ℕ, 1 < n → ¬ n.Prime →
      ∃ d : ℕ, d ∣ 2 ^ n - 1 ∧ ¬ (d ≡ 1 [MOD n])) ↔
    ∀ p q : ℕ, p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧
      (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q]) := by
  constructor
  · intro h p q hp hq
    obtain ⟨d, hd, hn⟩ := h (p * q) (one_lt_mul_of_lt_of_le hp.one_lt hq.one_le)
      (Nat.not_prime_mul hp.ne_one hq.ne_one)
    by_contra! he
    apply hn
    apply (semiprime_criterion hp hq).2 ?_ d hd
    intro r hr hrm
    exact he r hr hrm
  · intro h n hn hnp
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa [hk] using hp)
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hpq : p * q ∣ n := by
      rw [hk]
      exact mul_dvd_mul_left p hqk
    obtain ⟨r, hr, hsmall, hbad⟩ := h p q hp hq
    have hd : r ∣ 2 ^ (p * q) - 1 := by
      rcases hsmall with hs | hs
      · exact hs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))
      · exact hs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))
    exact ⟨r, hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hpq), fun hm => hbad (hm.of_dvd hpq)⟩


/-- In a cyclic group containing p² elements as a divisor of its cardinality,
every element killed by p is a p-th power. -/
private theorem root_in_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p : ℕ} (hp : 0 < p) (hcard : p * p ∣ Nat.card G) (u : G) (hu : u ^ p = 1) :
    ∃ v : G, v ^ p = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨k, hk⟩ := show u ∈ Submonoid.powers g from mem_powers_iff_mem_zpowers.2 (hg u)
  change g ^ k = u at hk
  have hd : orderOf g ∣ k * p := orderOf_dvd_of_pow_eq_one (by rwa [pow_mul, hk])
  rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
  obtain ⟨e, he⟩ := Nat.dvd_of_mul_dvd_mul_right hp (hcard.trans hd)
  exact ⟨g ^ e, by rw [← pow_mul, mul_comm e p, ← he, hk]⟩

/-- If every prime factor of 2^p−1 is 1 modulo p², there is a p-th root of
2 modulo 2^p−1. The local roots, including at prime-power moduli, are combined
by the Chinese remainder theorem. -/
theorem root_mod_mersenne {p : ℕ} (hp : p.Prime)
    (h : ∀ r : ℕ, r.Prime → r ∣ 2 ^ p - 1 → p * p ∣ r - 1) :
    ∃ x : ZMod (2 ^ p - 1), x ^ p = 2 := by
  classical
  let m := 2 ^ p - 1
  have hbig : 1 < 2 ^ p := one_lt_pow₀ (by decide) hp.ne_zero
  have hm : m ≠ 0 := by dsimp [m]; omega
  let E := ZMod.equivPi m hm
  have hE (i : m.primeFactors) : E 2 i = 2 := by
    rw [show (2 : ZMod m) = 1 + 1 by norm_num, map_add, map_one]
    change (1 : ZMod ((i : ℕ) ^ m.factorization i)) + 1 = 2
    norm_num
  have h0 : (2 : ZMod m) ^ p = 1 := by
    have hmod : 1 ≡ 2 ^ p [MOD m] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  have localRoot (i : m.primeFactors) :
      ∃ y : ZMod ((i : ℕ) ^ m.factorization i), y ^ p = 2 := by
    let r : ℕ := i
    let e := m.factorization r
    obtain ⟨hr, hrm⟩ := (Nat.mem_primeFactors_of_ne_zero hm).mp i.property
    have he : 0 < e := hr.factorization_pos_of_dvd hm hrm
    have hr2 : r ≠ 2 := by
      intro hz
      have hd := h i hr hrm
      have hx : (i : ℕ) = 2 := hz
      rw [hx] at hd
      norm_num at hd
      have h2 := hp.one_lt
      nlinarith
    let : NeZero (r ^ e) := ⟨pow_ne_zero _ hr.ne_zero⟩
    let : IsCyclic (ZMod (r ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow r hr hr2 e
    have hN : p * p ∣ Nat.card (ZMod (r ^ e))ˣ := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hr he]
      exact dvd_mul_of_dvd_right (h r hr hrm) _
    have hlu : (2 : ZMod (r ^ e)) ^ p = 1 := by
      have hh := congrFun (congrArg E h0) i
      simpa [map_pow, hE] using hh
    let u := Units.ofPowEqOne (2 : ZMod (r ^ e)) p hlu hp.ne_zero
    obtain ⟨v, hv⟩ := root_in_cyclic hp.pos hN u (Units.pow_ofPowEqOne hlu hp.ne_zero)
    exact ⟨v, by simpa [u] using congrArg Units.val hv⟩
  choose y hy using localRoot
  refine ⟨E.symm y, E.injective ?_⟩
  funext i
  simpa [hE] using hy i


def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    (2 ^ p - 1 ≡ 1 [MOD p * q]) → (2 ^ q - 1 ≡ 1 [MOD p * q]) →
    ∃ r : ℕ, r.Prime ∧ (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q])


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321576.main := by
  intro h1 h2
  apply full_criterion.mpr
  intro p q hp hq
  by_contra! hall
  by_cases he : p = q
  · subst q
    obtain ⟨x, hx⟩ := root_mod_mersenne hp (fun r hr hd =>
      (Nat.modEq_iff_dvd' hr.one_le).mp (hall r hr (Or.inl hd)).symm)
    exact h1 p hp x hx
  · have hevery := (semiprime_criterion hp hq).mpr hall
    have hep := hevery _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))
    have heq := hevery _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))
    obtain ⟨r, hr, hrm, hrn⟩ := h2 p q hp hq he hep heq
    exact hrn (hall r hr hrm)

end OMA.R_oeis_a321576_R3
