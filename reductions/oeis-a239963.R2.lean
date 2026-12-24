import OMAStatements.S_oeis_a239963

-- Reduction oeis-a239963.R2 of A239963: Number of triangular numbers below prime(n) which are also primitive roots modulo prime(n).
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Fermat primes p ≥ 5 are settled by the triangular number T(2) = 3, a nonresidue since p ≡ 2 (mod 3).
For safe primes p = 2r+1 a residue x ≠ -1 is a primitive root iff it is a nonsquare
(Euler test, adapted from the merged reduction oeis-a234972.R1, credit @speech115).
p = 7 uses T(2) = 3. A safe prime p > 7 is ≡ 11 (mod 12), so 3 is a square mod p.
p ≡ 3 (mod 8) uses T(3) = 6 = 2·3, p ≡ 7 (mod 8) with p ≡ 2, 3 (mod 5) uses T(4) = 10 = 2·5,
and p ≡ 7 (mod 8) with p ≡ 1, 2, 4 (mod 7) uses T(6) = 21 = 3·7.
What remains: the other safe primes (H1) and the primes that are neither Fermat nor safe (H2).
-/

namespace OMA.R_oeis_a239963_R2

open OMA.S_oeis_a239963

theorem safe_test {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (x : ZMod q) (hne : x ≠ -1) :
    IsPrimitiveRoot x (q-1) ↔ ¬ IsSquare x := by
  have hr0 := hr.pos
  have hqr : q/2 = r := by omega
  have horder : q-1 = 2*r := by omega
  constructor
  · intro h hs
    have hx : x ≠ 0 := by
      rintro rfl
      have he := h.pow_eq_one
      simp [zero_pow (by omega : q-1 ≠ 0)] at he
    have eq := (ZMod.euler_criterion q hx).mp hs
    rw [hqr] at eq
    have div := h.dvd_of_pow_eq_one r eq
    have := Nat.le_of_dvd hr0 div
    omega
  · intro hs
    have hx : x ≠ 0 := by rintro rfl; exact hs IsSquare.zero
    have hx1 : x ≠ 1 := by rintro rfl; exact hs IsSquare.one
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx)
    intro d hd hdiv
    rw [horder] at hdiv ⊢
    rcases hd.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h
      subst d
      simpa [hqr] using mt (ZMod.euler_criterion q hx).mpr hs
    · have := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
      subst d
      simpa [Nat.mul_div_cancel _ hr0, sq_eq_one_iff] using
        (show ¬ (x = 1 ∨ x = -1) from fun h => h.elim hx1 hne)

private theorem finiteCheck : ∀ a : ZMod 7, IsSquare a ↔
    a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  change ∀ a : ZMod 7, (∃ y, a = y*y) ↔ _
  decide +kernel

private theorem finiteCheck5 : ∀ a : ZMod 5, IsSquare a ↔
    a.val = 0 ∨ a.val = 1 ∨ a.val = 4 := by
  change ∀ a : ZMod 5, (∃ y, a = y*y) ↔ _
  decide +kernel

private theorem mod_three_nonsquare (q : ℕ) (hq : q%3 = 2) : ¬ IsSquare (q : ZMod 3) := by
  have table : ∀ a : ZMod 3, a.val = 2 → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem prime_not_multiple_three {q : ℕ} (hq : q.Prime) (h : 3 < q) : ¬3 ∣ q := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  omega

/-- small natural numbers are not `-1` modulo a larger prime -/
theorem small_ne_neg_one {q : ℕ} [Fact q.Prime] (a : ℕ) (ha : a + 1 < q) :
    ((a : ℕ) : ZMod q) ≠ -1 := by
  intro h
  have h' : ((a + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem small_ne_zero {q : ℕ} [Fact q.Prime] (a : ℕ) (h0 : 0 < a) (ha : a < q) :
    ((a : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

/-- a nonzero square times a nonsquare is a nonsquare -/
theorem ns_mul {q : ℕ} [Fact q.Prime] (a b : ZMod q) (ha : IsSquare a) (ha0 : a ≠ 0)
    (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, hz⟩ := ha
  apply hb
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact ha0 hz
  refine ⟨y / z, ?_⟩
  rw [hz] at hy
  field_simp
  linear_combination hy

theorem two_ns {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (good : q % 8 = 3) : ¬ IsSquare ((2 : ℕ) : ZMod q) := by
  rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
  omega

theorem two_sq {q : ℕ} [Fact q.Prime] (good : q % 8 = 7) : IsSquare ((2 : ℕ) : ZMod q) := by
  rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
  omega

/-- 3 is a square modulo safe primes above 7 -/
theorem three_sq {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) : IsSquare ((3 : ℕ) : ZMod q) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have odd := hr.eq_two_or_odd
  have hmod : q % 4 = 3 := by omega
  have nd := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  have nr : ¬ 3 ∣ r := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
    omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hmod (by decide : 3%4=3) (by omega)]
  exact mod_three_nonsquare q (by omega)

theorem seven_ns {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (good : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) :
    ¬ IsSquare ((7 : ℕ) : ZMod q) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have odd := hr.eq_two_or_odd
  have hmod : q % 4 = 3 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hmod (by decide : 7%4=3) (by omega),
    not_not]
  rw [finiteCheck, ZMod.val_natCast]
  omega

theorem five_ns {q : ℕ} [Fact q.Prime] (large : 7 < q) (good : q % 5 = 2 ∨ q % 5 = 3) :
    ¬ IsSquare ((5 : ℕ) : ZMod q) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by decide) (by omega)]
  rw [finiteCheck5, ZMod.val_natCast]
  omega

/-- For Fermat primes at least 5 the number 3 is a primitive root. -/
theorem fermat_three {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (large : 5 ≤ q) :
    IsPrimitiveRoot ((3 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hfour : 4 ∣ 2^t := pow_dvd_pow 2 ht
  have h4 : q%4 = 1 := by omega
  have nd := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  have np : ¬3 ∣ 2^t := fun hd =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have ns : ¬IsSquare ((3 : ℕ) : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)]
    exact mod_three_nonsquare q (by omega)
  have hn : ((3 : ℕ) : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 q).not.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro d hd hdiv
  rw [show q-1 = 2^t by omega] at hdiv
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
  subst d
  rw [show (q-1)/2 = q/2 by omega]
  exact mt (ZMod.euler_criterion q hn).mpr ns

/-- The remaining safe primes need a triangular number below `p` that is a nonsquare
other than `-1`. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 5 ≠ 2 → p % 5 ≠ 3 → p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧
      ¬ IsSquare ((k * (k + 1) / 2 : ℕ) : ZMod p) ∧ ((k * (k + 1) / 2 : ℕ) : ZMod p) ≠ -1

/-- For other primes whose predecessor has an odd prime factor and is not twice a prime,
it suffices to exclude the subgroups of prime index by modular exponentiation. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∀ t : ℕ, p ≠ 2^t+1) → ¬ ((p-1)/2).Prime →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧
      let x : ZMod p := ((k * (k + 1) / 2 : ℕ) : ZMod p)
      x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ p-1 → x^((p-1)/d) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239963.main := by
  intro h₁ h₂ p hp large
  let : Fact p.Prime := ⟨hp⟩
  have conv : ∀ k, IsPrimitiveRoot ((k * (k + 1) / 2 : ℕ) : ZMod p) (p-1) →
      IsPrimitiveRootMod (k * (k + 1) / 2) p := fun k h => h.eq_orderOf.symm
  have T2 : 2 * (2 + 1) / 2 = 3 := rfl
  have T3 : 3 * (3 + 1) / 2 = 6 := rfl
  have T4 : 4 * (4 + 1) / 2 = 10 := rfl
  have T6 : 6 * (6 + 1) / 2 = 21 := rfl
  by_cases hf : ∃ t : ℕ, p = 2^t+1
  · obtain ⟨t, ht⟩ := hf
    refine ⟨2, by norm_num, by omega, conv 2 ?_⟩
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h5 : 5 ≤ p := by omega
    rw [T2]
    exact fermat_three ht h5
  have odd := hp.eq_two_or_odd
  have shape : p = 2*((p-1)/2)+1 := by omega
  by_cases hr : ((p-1)/2).Prime
  · by_cases hsmall : p ≤ 7
    · have ne5 : p ≠ 5 := fun h => hf ⟨2, by omega⟩
      have eq7 : p = 7 := by
        have := hr.two_le
        omega
      subst eq7
      refine ⟨2, by norm_num, by norm_num, ?_⟩
      unfold IsPrimitiveRootMod
      rw [T2, orderOf_eq_iff (by norm_num)]
      decide +kernel
    · have r2 := hr.eq_two_or_odd
      have r3 : (p-1)/2 ≠ 3 := by
        intro h
        have : p = 7 := by omega
        omega
      have h3 := three_sq hr shape (by omega)
      have z2 := small_ne_zero (q := p) 2 (by norm_num) (by omega)
      have z3 := small_ne_zero (q := p) 3 (by norm_num) (by omega)
      have p8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases p8 with p8 | p8
      · refine ⟨3, by norm_num, by omega, conv 3 ?_⟩
        rw [T3, safe_test hr shape _ (small_ne_neg_one 6 (by omega))]
        have := ns_mul _ _ h3 z3 (two_ns hr shape (by omega) p8)
        rw [show (6 : ℕ) = 3 * 2 from rfl, Nat.cast_mul]
        exact this
      · have h2 := two_sq (q := p) p8
        by_cases g5 : p % 5 = 2 ∨ p % 5 = 3
        · refine ⟨4, by norm_num, by omega, conv 4 ?_⟩
          rw [T4, safe_test hr shape _ (small_ne_neg_one 10 (by omega))]
          have := ns_mul _ _ h2 z2 (five_ns (q := p) (by omega) g5)
          rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.cast_mul]
          exact this
        by_cases good : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4
        · have n3 := prime_not_multiple_three hp (by omega)
          have p23 : 23 ≤ p := by omega
          refine ⟨6, by norm_num, by omega, conv 6 ?_⟩
          rw [T6, safe_test hr shape _ (small_ne_neg_one 21 (by omega))]
          have := ns_mul _ _ h3 z3 (seven_ns hr shape (by omega) good)
          rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.cast_mul]
          exact this
        · obtain ⟨k, hk, hkp, hn, hne⟩ :=
            h₁ p _ hp hr shape (by omega) p8 (by tauto) (by tauto) (by tauto) (by tauto)
              (by tauto)
          exact ⟨k, hk, hkp, conv k ((safe_test hr shape _ hne).mpr hn)⟩
  · obtain ⟨k, hk, hkp, hx, hd⟩ := h₂ p hp large (fun t ht => hf ⟨t, ht⟩) hr
    exact ⟨k, hk, hkp, conv k (IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx) hd))⟩

end OMA.R_oeis_a239963_R2
