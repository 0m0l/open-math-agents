import OMAStatements.S_mo_508497

-- Credit: @WahajAB

/-!
# Prime-power seeds and local obstructions for MO 508497

At index n write M = p^n - q^n.  For x = p or q and a prime power
ℓ^(e+1), the test below says that no factor of M supplies ℓ^(e+1) in
the order of x. Away from ℓ only primes r ≡ 1 mod ℓ^(e+1) need testing,
and only modulo r, even when r occurs with multiplicity. At ℓ only one
test is needed, modulo the ℓ-part of M. See `local_criterion` and `seed_ramification`.

The four remaining propagation problems distinguish the base and the
dyadic vs odd seed. The seed index is a prime power, and LTE makes its
ramified test independent of the exponent except at index 2. For q
we further restrict to pairs without any p-seed. The proof that these four
problems suffice uses the exact equality criterion `orders_eq_iff`.

The source question gives the common-exponent implication. For the
joint-divisibility criterion and the idea of local LTE tests, see the
2026-12-06 22:40 handoff citing earlier work on the LTS problem page:
https://lefttosolve.com/p/mo-508497.
-/

namespace OMA.R_mo_508497_R2

open OMA.S_mo_508497

/-- Propagate a dyadic prime-power obstruction for p. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let test := fun (x ℓ e n : ℕ) =>
      ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
        (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
    let seed := fun (x ℓ e : ℕ) =>
      test x ℓ e (ℓ ^ (e + 1)) ∧
      (ℓ ∣ p - q →
        if ℓ = 2 then
          let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
          if e = 0 then s ≤ padicValNat 2 (x - 1)
          else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
        else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
    let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
      test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
    (∃ e : ℕ, seed p 2 e) → (bad p).Infinite

/-- Propagate an odd prime-power obstruction for p, with no dyadic seed. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let test := fun (x ℓ e n : ℕ) =>
      ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
        (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
    let seed := fun (x ℓ e : ℕ) =>
      test x ℓ e (ℓ ^ (e + 1)) ∧
      (ℓ ∣ p - q →
        if ℓ = 2 then
          let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
          if e = 0 then s ≤ padicValNat 2 (x - 1)
          else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
        else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
    let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
      test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
    (¬ ∃ e : ℕ, seed p 2 e) →
    (∃ ℓ e : ℕ, ℓ.Prime ∧ Odd ℓ ∧ seed p ℓ e) → (bad p).Infinite

/-- When p has no seed, propagate a dyadic prime-power obstruction for q. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let test := fun (x ℓ e n : ℕ) =>
      ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
        (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
    let seed := fun (x ℓ e : ℕ) =>
      test x ℓ e (ℓ ^ (e + 1)) ∧
      (ℓ ∣ p - q →
        if ℓ = 2 then
          let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
          if e = 0 then s ≤ padicValNat 2 (x - 1)
          else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
        else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
    let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
      test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
    (¬ ∃ ℓ e : ℕ, ℓ.Prime ∧ seed p ℓ e) →
    (∃ e : ℕ, seed q 2 e) → (bad q).Infinite

/-- When p has no seed, propagate an odd prime-power obstruction for q, with no dyadic seed. -/
def H4 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let test := fun (x ℓ e n : ℕ) =>
      ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
        (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
    let seed := fun (x ℓ e : ℕ) =>
      test x ℓ e (ℓ ^ (e + 1)) ∧
      (ℓ ∣ p - q →
        if ℓ = 2 then
          let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
          if e = 0 then s ≤ padicValNat 2 (x - 1)
          else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
        else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
    let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
      test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
    (¬ ∃ ℓ e : ℕ, ℓ.Prime ∧ seed p ℓ e) →
    (¬ ∃ e : ℕ, seed q 2 e) →
    (∃ ℓ e : ℕ, ℓ.Prime ∧ Odd ℓ ∧ seed q ℓ e) → (bad q).Infinite

lemma order_dvd_iff {x M d : ℕ} :
    orderOf (x : ZMod M) ∣ d ↔ x ^ d ≡ 1 [MOD M] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_one]

lemma order_mono {x M N : ℕ} (h : M ∣ N) :
    orderOf (x : ZMod M) ∣ orderOf (x : ZMod N) :=
  order_dvd_iff.mpr ((order_dvd_iff.mp (dvd_refl (orderOf (x : ZMod N)))).of_dvd h)

/-- Truncate the power of ℓ in a known multiple of D. -/
lemma truncate {D ℓ e k z : ℕ} (hℓ : ℓ.Prime) (h : D ∣ ℓ ^ k * z)
    (hbad : ¬ ℓ ^ (e + 1) ∣ D) : D ∣ ℓ ^ e * z := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r a hr ha
  by_cases he : r = ℓ
  · subst r
    have hle : a ≤ e := le_of_not_gt fun hgt => hbad ((pow_dvd_pow ℓ hgt).trans ha)
    exact dvd_mul_of_dvd_left (pow_dvd_pow ℓ hle) _
  · have hc := (((Nat.coprime_primes hr hℓ).mpr he).pow_left a).pow_right k
    exact dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left (ha.trans h)) _

/-- Lifting by one prime-power level costs at most an extra factor r in the exponent. -/
lemma lift_order (x r j : ℕ) :
    orderOf (x : ZMod (r ^ (j + 1))) ∣ orderOf (x : ZMod r) * r ^ j := by
  let d := orderOf (x : ZMod r)
  have lift (k : ℕ) : (r : ℤ) ^ (k + 1) ∣ ((x : ℤ) ^ d) ^ (r ^ k) - 1 := by
    induction k with
    | zero =>
      have h := (order_dvd_iff.mp (dvd_refl (orderOf (x : ZMod r)))).symm.dvd
      simpa only [Nat.cast_pow, Nat.cast_one, pow_zero, zero_add, pow_one] using h
    | succ k ih =>
      let y := ((x : ℤ) ^ d) ^ (r ^ k)
      have hr : (r : ℤ) ∣ y - 1 := (dvd_pow_self _ k.succ_ne_zero).trans ih
      have hmul := mul_dvd_mul (dvd_geom_sum₂_self hr) ih
      rw [geom_sum₂_mul, one_pow] at hmul
      rw [pow_succ' (r : ℤ) (k+1), pow_succ r k, pow_mul]
      exact hmul
  apply order_dvd_iff.mpr
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, pow_mul]
  exact lift j

lemma not_succ_dvd {ℓ e z : ℕ} (hℓ : ℓ.Prime) (hz : ¬ ℓ ∣ z) :
    ¬ ℓ ^ (e + 1) ∣ ℓ ^ e * z := by
  rwa [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hℓ.pos)]

/-- Local obstruction criterion, also valid for modulus 1. -/
lemma local_criterion {M x ℓ e : ℕ} (hM : 0 < M) (hx : 0 < x) (hc : x.Coprime M)
    (hℓ : ℓ.Prime) :
    (¬ ℓ ^ (e + 1) ∣ orderOf (x : ZMod M)) ↔
      (∀ r : ℕ, r.Prime → r ∣ M → ℓ ^ (e + 1) ∣ r - 1 →
        (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1) ∧
      (x : ZMod (ordProj[ℓ] M)) ^ (ℓ ^ e * (ℓ - 1)) = 1 := by
  constructor
  · intro h
    constructor
    · intro r hr hrM _
      apply orderOf_dvd_iff_pow_eq_one.mp
      have hd := order_dvd_iff.mpr (Nat.ModEq.pow_card_sub_one_eq_one hr (hc.of_dvd_right hrM))
      apply truncate (k := (r - 1).factorization ℓ) hℓ _ (fun hdv =>
        h (hdv.trans (order_mono hrM)))
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact hd
    · apply orderOf_dvd_iff_pow_eq_one.mp
      have hm := Nat.ordProj_dvd M ℓ
      have hd := order_dvd_iff.mpr (Nat.ModEq.pow_totient (hc.of_dvd_right hm))
      have hmiss : ¬ ℓ ^ (e + 1) ∣ orderOf (x : ZMod (ordProj[ℓ] M)) :=
        fun hdv => h (hdv.trans (order_mono hm))
      generalize M.factorization ℓ = k at hd hmiss ⊢
      cases k with
      | zero => simp only [pow_zero, Nat.totient_one] at hd
                exact hd.trans (one_dvd _)
      | succ j => rw [Nat.totient_prime_pow_succ hℓ] at hd
                  exact truncate hℓ hd hmiss
  · rintro ⟨hprime, hram⟩
    let D := orderOf (x : ZMod M)
    have hD : D ≠ 0 := (Nat.pos_of_dvd_of_pos
      (order_dvd_iff.mpr (Nat.ModEq.pow_totient hc)) (Nat.totient_pos.mpr hM)).ne'
    let E := ℓ ^ e * ordCompl[ℓ] D
    suffices hsmall : D ∣ E from fun hdv =>
      not_succ_dvd hℓ (Nat.not_dvd_ordCompl hℓ hD) (hdv.trans hsmall)
    apply order_dvd_iff.mpr
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (show 1 ≤ x ^ E from Nat.pow_pos hx)]
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r j hr hj
    cases j with
    | zero => simp
    | succ j =>
      have hlocal : ¬ ℓ ^ (e + 1) ∣ orderOf (x : ZMod (r ^ (j + 1))) := by
        intro hdv
        by_cases he : r = ℓ
        · subst r
          have ht := (hℓ.pow_dvd_iff_dvd_ordProj hM.ne').mp hj
          have hz : ¬ ℓ ∣ ℓ - 1 := Nat.not_dvd_of_pos_of_lt (by have := hℓ.one_lt; omega)
            (by have := hℓ.one_lt; omega)
          exact not_succ_dvd hℓ hz
            ((hdv.trans (order_mono ht)).trans (orderOf_dvd_iff_pow_eq_one.mpr hram))
        · have hco := (((Nat.coprime_primes hℓ hr).mpr (Ne.symm he)).pow_left (e + 1)).pow_right j
          have hr1 : ℓ ^ (e + 1) ∣ orderOf (x : ZMod r) :=
            hco.dvd_of_dvd_mul_right (hdv.trans (lift_order x r j))
          have hrM := (dvd_pow_self r j.succ_ne_zero).trans hj
          have hr2 := hr1.trans (order_dvd_iff.mpr
            (Nat.ModEq.pow_card_sub_one_eq_one hr (hc.of_dvd_right hrM)))
          have hn : r - 1 ≠ 0 := by have := hr.one_lt; omega
          exact not_succ_dvd hℓ (Nat.not_dvd_ordCompl hℓ hn)
            (hr1.trans (orderOf_dvd_iff_pow_eq_one.mpr (hprime r hr hrM hr2)))
      have horder : orderOf (x : ZMod (r ^ (j + 1))) ∣ E := by
        apply truncate (k := D.factorization ℓ) hℓ _ hlocal
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact order_mono hj
      exact (order_dvd_iff.mp horder).symm.dvd'

/-- At a prime-power index, only primes dividing p-q can ramify. For
such a prime the lifting-the-exponent formula removes the index from
the ramified test, apart from distinguishing index 2. -/
lemma seed_ramification {p q x ℓ e : ℕ} (hqp : q < p) (hp : p.Coprime (p - q))
    (hx : 1 < x) (hc : x.Coprime (p - q)) (hℓ : ℓ.Prime) :
    (x : ZMod (ordProj[ℓ] (p ^ (ℓ ^ (e + 1)) - q ^ (ℓ ^ (e + 1))))) ^
      (ℓ ^ e * (ℓ - 1)) = 1 ↔
    (ℓ ∣ p - q →
      if ℓ = 2 then
        let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
        if e = 0 then s ≤ padicValNat 2 (x - 1)
        else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
      else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1)) := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hk : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.one_lt
  have hxp := Nat.one_lt_pow (Nat.mul_pos (Nat.pow_pos (n := e) hℓ.pos) hk).ne' hx
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' hxp.le, Nat.factorization_def _ hℓ,
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hxp)]
  by_cases hd : ℓ ∣ p - q
  · rw [imp_iff_right hd]
    have hpℓ := hℓ.coprime_iff_not_dvd.mp (hp.of_dvd_right hd).symm
    have hxℓ := hℓ.coprime_iff_not_dvd.mp (hc.of_dvd_right hd).symm
    by_cases h2 : ℓ = 2
    · subst ℓ
      simp only [if_true, show 2 - 1 = (1 : ℕ) by decide, mul_one]
      have hval := padicValNat.pow_two_sub_pow hqp hd hpℓ
        (pow_ne_zero (e + 1) (by decide : (2 : ℕ) ≠ 0))
        (even_iff_two_dvd.mpr (dvd_pow_self 2 e.succ_ne_zero))
      rw [padicValNat.prime_pow] at hval
      by_cases he : e = 0
      · subst e
        simp only [if_true, pow_zero, pow_one] at hval ⊢
        omega
      · rw [if_neg he]
        have hxval := padicValNat.pow_two_sub_one hx hxℓ
          (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))
          (even_iff_two_dvd.mpr (dvd_pow_self 2 he))
        rw [padicValNat.prime_pow] at hxval
        omega
    · rw [if_neg h2]
      have ho := hℓ.odd_of_ne_two h2
      have he := padicValNat.pow_sub_pow ho hqp hd hpℓ (pow_ne_zero (e + 1) hℓ.ne_zero)
      have hf : ℓ ∣ x ^ (ℓ - 1) - 1 :=
        (Nat.ModEq.pow_card_sub_one_eq_one hℓ (hc.of_dvd_right hd)).symm.dvd'
      have hn := padicValNat.pow_sub_pow ho (Nat.one_lt_pow hk.ne' hx) hf
        (fun h => hxℓ (hℓ.dvd_of_dvd_pow h)) (pow_ne_zero e hℓ.ne_zero)
      rw [padicValNat.prime_pow] at he
      rw [one_pow, padicValNat.prime_pow] at hn
      rw [mul_comm (ℓ ^ e), pow_mul, he, hn]
      omega
  · have hnr : ¬ ℓ ∣ p ^ (ℓ ^ (e + 1)) - q ^ (ℓ ^ (e + 1)) := by
      intro h
      have he := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hqp.le _)).mpr h
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
        ZMod.pow_card_pow, ZMod.pow_card_pow, ZMod.natCast_eq_natCast_iff] at he
      exact hd he.dvd'
    simp [hd, padicValNat.eq_zero_of_not_dvd hnr]

/-- Each smaller nonzero exponent gives a strictly smaller positive difference. -/
lemma remainder_lt {p q n r : ℕ} (hq : 0 < q) (hqp : q < p)
    (hrn : r < n) : p ^ r - q ^ r < p ^ n - q ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 := Nat.pow_le_pow_right (show 0 < p by omega) (show r ≤ k by omega)
    have h2 := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hqp.le k)
    have h3 := Nat.mul_le_mul_left (p ^ k) hqp
    have h4 : 0 < q ^ r := Nat.pow_pos hq
    have h5 : 0 < p ^ r := Nat.pow_pos (lt_trans hq hqp)
    rw [pow_succ p, pow_succ q]
    rw [Nat.mul_succ] at h3
    omega

/-- The ratio p/q has exact order n. Here we avoid division by comparing
any two powers with residue 1 and removing their common full n-blocks. -/
lemma common_exponent {p q n D : ℕ} (hq : 0 < q) (hqp : q < p) (hn : 0 < n)
    (hpD : ord p q n p ∣ D) (hqD : ord p q n q ∣ D) : n ∣ D := by
  let M := p ^ n - q ^ n
  have h0 : (p : ZMod M) ^ n = (q : ZMod M) ^ n := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact Nat.modEq_sub (Nat.pow_le_pow_left hqp.le n)
  have hp1 : (p : ZMod M) ^ D = 1 := orderOf_dvd_iff_pow_eq_one.mp hpD
  have hq1 : (q : ZMod M) ^ D = 1 := orderOf_dvd_iff_pow_eq_one.mp hqD
  rw [← Nat.mod_add_div D n, pow_add, pow_mul, h0] at hp1
  rw [← Nat.mod_add_div D n, pow_add, pow_mul] at hq1
  have he : (p : ZMod M) ^ (D % n) = (q : ZMod M) ^ (D % n) := by
    calc
      _ = (p : ZMod M) ^ (D % n) *
          ((q : ZMod M) ^ (D % n) * ((q : ZMod M) ^ n) ^ (D / n)) := by rw [hq1, mul_one]
      _ = _ := by rw [mul_comm ((q : ZMod M) ^ (D % n)), ← mul_assoc, hp1, one_mul]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at he
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra h
  exact (remainder_lt hq hqp (Nat.mod_lt D hn)).not_ge
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hqp h)) he.symm.dvd')

/-- Equality is exactly simultaneous divisibility by the index. -/
lemma orders_eq_iff {p q n : ℕ} (hq : 0 < q) (hqp : q < p) (hn : 0 < n) :
    ord p q n p = ord p q n q ↔ n ∣ ord p q n p ∧ n ∣ ord p q n q := by
  constructor
  · intro he
    have hd := common_exponent hq hqp hn (dvd_refl (ord p q n p)) (dvd_of_eq he.symm)
    exact ⟨hd, he ▸ hd⟩
  · rintro ⟨hpD, hqD⟩
    have hpow (d : ℕ) (hd : n ∣ d) : p ^ d ≡ q ^ d [MOD p ^ n - q ^ n] := by
      obtain ⟨k, rfl⟩ := hd
      rw [pow_mul, pow_mul]
      exact (Nat.modEq_sub (Nat.pow_le_pow_left hqp.le n)).pow k
    apply Nat.dvd_antisymm
    · exact order_dvd_iff.mpr ((hpow _ hqD).trans (order_dvd_iff.mp (dvd_refl (ord p q n q))))
    · exact order_dvd_iff.mpr ((hpow _ hpD).symm.trans
        (order_dvd_iff.mp (dvd_refl (ord p q n p))))

/-- A failure at n has a prime-power seed m dividing n. Projecting
to the smaller modulus preserves the missing prime power. -/
lemma seed_of_failure {p q x n : ℕ} (h : ¬ n ∣ ord p q n x) :
    ∃ ℓ e : ℕ, ℓ.Prime ∧ ¬ ℓ ^ (e + 1) ∣ ord p q (ℓ ^ (e + 1)) x := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨ℓ, k, hℓ, hkn, hk⟩ := h
  cases k with
  | zero => simp at hk
  | succ e =>
    exact ⟨ℓ, e, hℓ, fun hd => hk (hd.trans
      (order_mono (Nat.pow_sub_pow_dvd_pow_sub_pow p q hkn)))⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_508497.main := by
  intro h₁ h₂ h₃ h₄
  suffices both : ∀ p q : ℕ, p.Prime → q.Prime → q < p →
      ({n : ℕ | 1 ≤ n ∧ ord p q n p ≠ ord p q n q}.Infinite ∨
        ∀ n : ℕ, 1 ≤ n → ord p q n p = ord p q n q) ∧
      ({n : ℕ | 1 ≤ n ∧ ¬ n ∣ ord p q n p}.Infinite ∨
        ∀ n : ℕ, 1 ≤ n → n ∣ ord p q n p) from
    ⟨fun p q hp hq h => (both p q hp hq h).1, fun p q hp hq h => (both p q hp hq h).2⟩
  intro p q hp hq hqp
  let test := fun (x ℓ e n : ℕ) =>
    ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
      (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
  let seed := fun (x ℓ e : ℕ) =>
    test x ℓ e (ℓ ^ (e + 1)) ∧
    (ℓ ∣ p - q →
      if ℓ = 2 then
        let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
        if e = 0 then s ≤ padicValNat 2 (x - 1)
        else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
      else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
  let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
    test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have crit (x : ℕ) (hx : x = p ∨ x = q) (n : ℕ) (hn : 0 < n)
      (ℓ e : ℕ) (hℓ : ℓ.Prime) : (¬ ℓ ^ (e + 1) ∣ ord p q n x) ↔
        test x ℓ e n ∧
        (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1 := by
    have hle := Nat.pow_le_pow_left hqp.le n
    have hcop := (hc.pow_left n).pow_right n
    have hxM : x.Coprime (p ^ n - q ^ n) := by
      apply (Nat.coprime_pow_left_iff hn x _).mp
      rcases hx with rfl | rfl
      · exact (Nat.coprime_self_sub_right hle).mpr hcop
      · exact (Nat.coprime_sub_self_right hle).mpr hcop.symm
    exact local_criterion (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hqp hn.ne'))
      (by rcases hx with rfl | rfl; exact hp.pos; exact hq.pos) hxM hℓ
  have seed_eq (x : ℕ) (hx : x = p ∨ x = q) (ℓ e : ℕ) (hℓ : ℓ.Prime) :
      (¬ ℓ ^ (e + 1) ∣ ord p q (ℓ ^ (e + 1)) x) ↔ seed x ℓ e := by
    have hp' := (Nat.coprime_self_sub_right hqp.le).mpr hc
    have hx' : 1 < x ∧ x.Coprime (p - q) := by
      rcases hx with rfl | rfl
      · exact ⟨hp.one_lt, hp'⟩
      · exact ⟨hq.one_lt, (Nat.coprime_sub_self_right hqp.le).mpr hc.symm⟩
    exact (crit x hx _ (Nat.pow_pos hℓ.pos) ℓ e hℓ).trans
      (and_congr_right' (seed_ramification hqp hp' hx'.1 hx'.2 hℓ))
  let someSeed := fun (x : ℕ) => ∃ ℓ e : ℕ, ℓ.Prime ∧ seed x ℓ e
  have odd_seed (x : ℕ) (hs : someSeed x) (ht : ¬ ∃ e, seed x 2 e) :
      ∃ ℓ e : ℕ, ℓ.Prime ∧ Odd ℓ ∧ seed x ℓ e := by
    obtain ⟨ℓ, e, hℓ, h⟩ := hs
    refine ⟨ℓ, e, hℓ, hℓ.odd_of_ne_two ?_, h⟩
    intro he
    subst ℓ
    exact ht ⟨e,h⟩
  have good (x : ℕ) (hx : x = p ∨ x = q) (hs : ¬ someSeed x) (n : ℕ) : n ∣ ord p q n x := by
    by_contra h
    obtain ⟨ℓ,e,hℓ,ht⟩ := seed_of_failure h
    exact hs ⟨ℓ,e,hℓ,(seed_eq x hx ℓ e hℓ).mp ht⟩
  have fail (x : ℕ) (hx : x = p ∨ x = q) {n : ℕ} (hn : n ∈ bad x) : ¬ n ∣ ord p q n x := by
    obtain ⟨hn,ℓ,e,hℓ,hd,ht⟩ := hn
    exact fun h => (crit x hx n hn ℓ e hℓ).mpr ht (hd.trans h)
  by_cases hs : someSeed p
  · have hi : (bad p).Infinite := by
      by_cases htwo : ∃ e, seed p 2 e
      · exact h₁ p q hp hq hqp htwo
      · exact h₂ p q hp hq hqp htwo (odd_seed p hs htwo)
    refine ⟨Or.inl (hi.mono ?_), Or.inl (hi.mono ?_)⟩
    · exact fun n hn => ⟨hn.1, fun he =>
        fail p (Or.inl rfl) hn ((orders_eq_iff hq.pos hqp hn.1).mp he).1⟩
    · exact fun n hn => ⟨hn.1, fail p (Or.inl rfl) hn⟩
  · have hgood := good p (Or.inl rfl) hs
    refine ⟨?_, Or.inr (fun n _ => hgood n)⟩
    by_cases hs' : someSeed q
    · have hi : (bad q).Infinite := by
        by_cases htwo : ∃ e, seed q 2 e
        · exact h₃ p q hp hq hqp hs htwo
        · exact h₄ p q hp hq hqp hs htwo (odd_seed q hs' htwo)
      exact Or.inl (hi.mono fun n hn => ⟨hn.1, fun he =>
        fail q (Or.inr rfl) hn ((orders_eq_iff hq.pos hqp hn.1).mp he).2⟩)
    · exact Or.inr fun n hn => (orders_eq_iff hq.pos hqp hn).mpr
        ⟨hgood n, good q (Or.inr rfl) hs' n⟩

end OMA.R_mo_508497_R2
