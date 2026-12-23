import OMAStatements.S_mo_495190
import Mathlib

/-!
Credit: @bigdegenenergy

The prime witnesses 2 and 5 work uniformly for 3^k and 2·3^k, respectively.
For the remaining odd primes it suffices to check exponents 1 and 2: a witness
at exponent 2 keeps its full order under lifting and its size bound only improves.
For doubled moduli the prime witness is odd, so the factor 2 contributes no
additional order.
-/

namespace OMA.R_mo_495190_R3

/-- Explicit bounded witnesses for all positive powers of 3 and their doubles. -/
def H1 : Prop := ∀ k : ℕ, 0 < k →
    2 < 3 ^ k ∧ orderOf (2 : ZMod (3 ^ k)) = Nat.totient (3 ^ k) ∧
    5 < 2 * 3 ^ k ∧ orderOf (5 : ZMod (2 * 3 ^ k)) = Nat.totient (2 * 3 ^ k)

/-- The odd-modulus remainder, at the prime and its square only. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → Odd p → p ≠ 3 → (k = 1 ∨ k = 2) →
    ∃ q : ℕ, q.Prime ∧ q < p ^ k ∧ orderOf (q : ZMod (p ^ k)) = Nat.totient (p ^ k)

/-- The even-modulus remainder, at twice the prime and twice its square only. -/
def H3 : Prop := ∀ p k : ℕ, p.Prime → Odd p → p ≠ 3 → (k = 1 ∨ k = 2) →
    ∃ q : ℕ, q.Prime ∧ q < 2 * p ^ k ∧
      orderOf (q : ZMod (2 * p ^ k)) = Nat.totient (2 * p ^ k)

lemma order_dvd_on_reduction {m n : ℕ} (h : m ∣ n) (q : ℕ) :
    orderOf (q : ZMod m) ∣ orderOf (q : ZMod n) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod m)).toMonoidHom (q : ZMod n)

private lemma coprime_of_full_order {q n : ℕ} (hn : 0 < n)
    (h : orderOf (q : ZMod n) = n.totient) : q.Coprime n := by
  exact (ZMod.isUnit_iff_coprime q n).mp
    (IsUnit.of_pow_eq_one (pow_orderOf_eq_one _) (by rw [h]; exact (Nat.totient_pos.mpr hn).ne'))

/-- For odd `q` and odd `n`, the congruence modulo 2 is automatic in every power test. -/
private lemma order_two_mul {q n : ℕ} (hq : Odd q) (hn : Odd n) :
    orderOf (q : ZMod (2 * n)) = orderOf (q : ZMod n) := by
  apply Nat.dvd_antisymm _ (order_dvd_on_reduction (dvd_mul_left n 2) q)
  apply orderOf_dvd_of_pow_eq_one
  let e := orderOf (q : ZMod n)
  have hm : q ^ e ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa only [Nat.cast_pow, Nat.cast_one] using pow_orderOf_eq_one (q : ZMod n))
  have h2 : q ^ e ≡ 1 [MOD 2] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa using (hq.pow (n := e)).natCast_zmod_two)
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hn.coprime_two_left).mp ⟨h2, hm⟩
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- Full order at the square forces exact order at every higher power. -/
private lemma lift_from_square {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : orderOf (q : ZMod (p ^ 2)) = Nat.totient (p ^ 2))
    {k : ℕ} (hk : 2 ≤ k) : orderOf (q : ZMod (p ^ k)) = Nat.totient (p ^ k) := by
  let e := p - 1
  have he : 0 < e := Nat.sub_pos_of_lt hp.one_lt
  have hcop : q.Coprime p := (coprime_of_full_order (pow_pos hp.pos _) hs).coprime_dvd_right
    (dvd_pow_self p (by decide : 2 ≠ 0))
  have hfermat : (q : ZMod p) ^ e = 1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hcoeff : (p : ℤ) ∣ (q : ℤ) ^ e - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp [hfermat]
  obtain ⟨a, ha⟩ := hcoeff
  have hrepr : (q : ℤ) ^ e = 1 + p * a := by linarith only [ha]
  have ha' : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, rfl⟩
    have hz : (((q : ℤ) ^ e - 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨b, by push_cast; rw [ha]; ring⟩
    have hone : (q : ZMod (p ^ 2)) ^ e = 1 := by simpa [sub_eq_zero] using hz
    have ht : Nat.totient (p ^ 2) = p * e := by
      simpa [e] using Nat.totient_prime_pow_succ hp 1
    have hle := Nat.le_of_dvd he (hs ▸ orderOf_dvd_of_pow_eq_one hone)
    rw [ht] at hle
    nlinarith [hp.one_lt]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : e ∣ orderOf (q : ZMod (p ^ (j + 1))) := by
    have h := order_dvd_on_reduction (pow_dvd_pow p hk) q
    rw [hs, show Nat.totient (p ^ 2) = p * e by
      simpa [e] using Nat.totient_prime_pow_succ hp 1] at h
    exact dvd_trans (dvd_mul_left e p) h
  have hrepr' : (q : ZMod (p ^ (j + 1))) ^ e = (1 + p * a : ZMod (p ^ (j + 1))) := by
    simpa using congrArg (fun x : ℤ => (x : ZMod (p ^ (j + 1)))) hrepr
  have hpow := ZMod.orderOf_one_add_mul_prime hp hp2 a ha' j
  rw [← hrepr', orderOf_pow_of_dvd he.ne' hm] at hpow
  rw [Nat.totient_prime_pow_succ, ← hpow, Nat.div_mul_cancel hm]
  exact hp

/-- The special case is unconditional: modulo 9, both 2 and 5 have order 6. -/
lemma three_power_case : H1 := by
  have hp : Nat.Prime 3 := by decide
  have hodd : Odd (3 : ℕ) := by decide
  have hs (q : ℕ) (hq : q = 2 ∨ q = 5) :
      orderOf (q : ZMod (3 ^ 2)) = Nat.totient (3 ^ 2) := by
    rcases hq with rfl | rfl <;>
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) <;>
      intro p hp' hd <;>
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd <;>
      interval_cases p <;> first | contradiction | decide
  intro k hk
  have hb : 3 ≤ (3 : ℕ) ^ k := Nat.le_of_dvd (by positivity) (dvd_pow_self 3 hk.ne')
  refine ⟨by omega, ?_, by omega, ?_⟩
  · by_cases h : k = 1
    · subst k
      exact (orderOf_eq_prime_iff (p := 2)).mpr ⟨by decide, by decide⟩
    · exact lift_from_square hp (by decide) (hs 2 (Or.inl rfl)) (by omega)
  · change orderOf ((5 : ℕ) : ZMod (2 * 3 ^ k)) = _
    rw [order_two_mul (q := 5) (by decide) hodd.pow, Nat.totient_two_mul_of_odd hodd.pow]
    by_cases h : k = 1
    · subst k
      exact (orderOf_eq_prime_iff (p := 2)).mpr ⟨by decide, by decide⟩
    · exact lift_from_square hp (by decide) (hs 5 (Or.inr rfl)) (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_495190.main := by
  intro h1 h2 h3 n hn
  rcases hn with rfl | ⟨p, k, hp, hpodd, hk, rfl | rfl⟩
  · refine ⟨3, by decide, by decide, ?_⟩
    exact (orderOf_eq_prime_iff (p := 2)).mpr ⟨by decide, by decide⟩
  · by_cases h3p : p = 3
    · subst p
      exact ⟨2, by decide, (h1 k hk).1, (h1 k hk).2.1⟩
    by_cases h : k = 1
    · exact h2 p k hp hpodd h3p (Or.inl h)
    have hk2 : 2 ≤ k := by omega
    have hle : p ^ 2 ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos _) (pow_dvd_pow p hk2)
    obtain ⟨q, hq, hb, ho⟩ := h2 p 2 hp hpodd h3p (Or.inr rfl)
    have hp2 : p ≠ 2 := fun h => (by decide : ¬ Odd (2 : ℕ)) (h ▸ hpodd)
    exact ⟨q, hq, hb.trans_le hle, lift_from_square hp hp2 ho hk2⟩
  · by_cases h3p : p = 3
    · subst p
      exact ⟨5, by decide, (h1 k hk).2.2.1, (h1 k hk).2.2.2⟩
    by_cases h : k = 1
    · exact h3 p k hp hpodd h3p (Or.inl h)
    have hk2 : 2 ≤ k := by omega
    have hle : p ^ 2 ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos _) (pow_dvd_pow p hk2)
    obtain ⟨q, hq, hb, ho⟩ := h3 p 2 hp hpodd h3p (Or.inr rfl)
    have hqodd : Odd q := ((coprime_of_full_order (Nat.mul_pos (by decide) (pow_pos hp.pos _))
      ho).coprime_dvd_right (dvd_mul_right 2 (p ^ 2))).odd_of_right
    rw [order_two_mul hqodd hpodd.pow, Nat.totient_two_mul_of_odd hpodd.pow] at ho
    refine ⟨q, hq, hb.trans_le (Nat.mul_le_mul_left 2 hle), ?_⟩
    rw [order_two_mul hqodd hpodd.pow, Nat.totient_two_mul_of_odd hpodd.pow]
    have hp2 : p ≠ 2 := fun h => (by decide : ¬ Odd (2 : ℕ)) (h ▸ hpodd)
    exact lift_from_square hp hp2 ho hk2

end OMA.R_mo_495190_R3
