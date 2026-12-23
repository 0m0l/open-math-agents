import OMAReductions.R_mo_296166_R1_H1_R2

/-!
# Composite exponents: the order filter

Here `d` is odd and composite, the outer number `n = 2du + 1` divides `2^d - 1`, and
`m = du` is a strong probable prime to base 2. Then `m` passes the Fermat test,
`2^(m-1) ≡ 1 (mod m)`. Two consequences remove most composite `d`:

* For every prime `q ∣ d`, the order of `2` modulo `q` divides `m - 1` and so is coprime
  to `d`. This rules out `d = 21, 39, 55, 57, 63, 105, …`.
* A repeated prime factor `q` of `d` must be a base-2 Wieferich prime, `q^2 ∣ 2^(q-1) - 1`
  (the argument of desk note #901839 by @01-1). This rules out `d = 9, 25, 27, 45, 49, …`.
  The only known Wieferich primes are 1093 and 3511, so the non-squarefree case needs
  `d ≥ 1093^2`.

Together the two filters exclude 514 of the 1070 odd composite `d` up to 3000.

What remains is the squarefree case with coprime orders (`H1`) and the Wieferich
case (`H2`). An exhaustive search over all odd composite `d ≤ 120` and every divisor
`n ≡ 1 (mod 2d)` of `2^d - 1` with odd `u ≥ 3` and `c ≥ 3` (157 candidates) finds
no `m = du` that passes even the Fermat test modulo `d`.
-/

-- Reduction mo-296166.R1.H1.R2.H1.R1 of step mo-296166.R1.H1.R2.H1
-- Credit: @guiwi

namespace OMA.R_mo_296166_R1_H1_R2_H1_R1

/-- A strong probable prime to base 2 passes the Fermat test to base 2. -/
theorem fermat_of_strong {m : ℕ} (hodd : Odd m) (hs : OMA.S_mo_296166.StrongProbablePrime m) :
    2 ^ (m - 1) ≡ 1 [MOD m] := by
  rcases hs with h2 | ⟨_, d, s, _, hm, h | ⟨r, hr, h⟩⟩
  · subst h2; exact absurd hodd (by decide)
  · rw [hm, pow_mul]
    simpa using h.pow (2 ^ s)
  · obtain ⟨k, hk⟩ : ∃ k, s = r + 1 + k := ⟨s - r - 1, by omega⟩
    have hsq : ((2 : ℤ) ^ (d * 2 ^ r)) ^ 2 ≡ 1 [ZMOD m] := by
      simpa using h.pow 2
    have key : (2 : ℤ) ^ (m - 1) ≡ 1 [ZMOD m] := by
      have e : m - 1 = d * 2 ^ r * 2 * 2 ^ k := by rw [hm, hk]; ring
      rw [e, pow_mul, pow_mul]
      simpa using hsq.pow (2 ^ k)
    exact Int.natCast_modEq_iff.mp (by exact_mod_cast key)

/-- If `2^(m-1) ≡ 1 (mod m)` and `q ∣ d ∣ m` with `q` prime, the order of `2` modulo `q`
is coprime to `d`. -/
theorem order_coprime {q d m : ℕ} (hqd : q ∣ d) (hdm : d ∣ m) (hm : 0 < m)
    (hf : 2 ^ (m - 1) ≡ 1 [MOD m]) : Nat.Coprime (orderOf (2 : ZMod q)) d := by
  have hfq : 2 ^ (m - 1) ≡ 1 [MOD q] := hf.of_dvd (hqd.trans hdm)
  have hz : (2 : ZMod q) ^ (m - 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hfq
    simpa using this
  have ho : orderOf (2 : ZMod q) ∣ m - 1 := orderOf_dvd_of_pow_eq_one hz
  have h1 : Nat.gcd (orderOf (2 : ZMod q)) d ∣ m - 1 := (Nat.gcd_dvd_left _ _).trans ho
  have h2 : Nat.gcd (orderOf (2 : ZMod q)) d ∣ m := (Nat.gcd_dvd_right _ _).trans hdm
  have h3 := Nat.dvd_sub h2 h1
  rw [show m - (m - 1) = 1 by omega] at h3
  exact Nat.dvd_one.mp h3

/-- A repeated odd prime factor of a base-2 Fermat probable prime is a Wieferich prime
(the argument of desk note #901839). -/
theorem wieferich {q m : ℕ} (hq : q.Prime) (hodd : Odd q) (hm : 0 < m) (hqm : q ^ 2 ∣ m)
    (hf : 2 ^ (m - 1) ≡ 1 [MOD m]) : 2 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hpd : q ∣ m := (dvd_pow_self q (by norm_num)).trans hqm
  have hcop : q.Coprime (m - 1) := hq.coprime_iff_not_dvd.mpr fun h => hq.one_lt.ne' <| by
    have hh := Nat.dvd_sub hpd h
    rw [show m - (m - 1) = 1 by omega] at hh
    exact Nat.dvd_one.mp hh
  have h2q : Nat.Coprime 2 (q ^ 2) := (Nat.coprime_two_left.mpr hodd).pow_right _
  have hEuler : (2 : ZMod (q ^ 2)) ^ (q * (q - 1)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient h2q)
    rw [Nat.totient_prime_pow hq (by norm_num)] at this
    simpa using this
  have hFermat : (2 : ZMod (q ^ 2)) ^ (m - 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hf.of_dvd hqm)
  have hc : Nat.Coprime (orderOf (2 : ZMod (q ^ 2))) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hFermat) hcop.symm
  have hdv : orderOf (2 : ZMod (q ^ 2)) ∣ (q - 1) * q := by
    rw [mul_comm]; exact orderOf_dvd_of_pow_eq_one hEuler
  have hOrd : orderOf (2 : ZMod (q ^ 2)) ∣ q - 1 := hc.dvd_of_dvd_mul_right hdv
  have hz : (2 : ZMod (q ^ 2)) ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hOrd
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz)

/-- Squarefree composite exponents whose prime factors all have base-2 order coprime to `d`. -/
def H1 : Prop := ∀ d u c : ℕ, 1 < d → ¬ d.Prime → Odd d → Squarefree d →
    (∀ q : ℕ, q.Prime → q ∣ d → Nat.Coprime (orderOf (2 : ZMod q)) d) →
    3 ≤ u → Odd u → 3 ≤ c →
    2^d - 1 = (2*(d*u)+1)*c →
    OMA.S_mo_296166.StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

/-- Non-squarefree composite exponents: every repeated prime factor is a Wieferich prime. -/
def H2 : Prop := ∀ d u c : ℕ, 1 < d → ¬ d.Prime → Odd d → ¬ Squarefree d →
    (∀ q : ℕ, q.Prime → q ∣ d → Nat.Coprime (orderOf (2 : ZMod q)) d) →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ d → 2 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    3 ≤ u → Odd u → 3 ≤ c →
    2^d - 1 = (2*(d*u)+1)*c →
    OMA.S_mo_296166.StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

theorem main : H1 → H2 → OMA.R_mo_296166_R1_H1_R2.H1 := by
  intro squarefree_case wieferich_case d u c hd hnp od hu ou hc he hs
  have om : Odd (d*u) := od.mul ou
  have mpos : 0 < d*u := Nat.mul_pos (by omega) (by omega)
  have hf := fermat_of_strong om hs
  have hord : ∀ q : ℕ, q.Prime → q ∣ d → Nat.Coprime (orderOf (2 : ZMod q)) d :=
    fun q _ hqd => order_coprime hqd (dvd_mul_right d u) mpos hf
  by_cases hsq : Squarefree d
  · exact squarefree_case d u c hd hnp od hsq hord hu ou hc he hs
  · refine wieferich_case d u c hd hnp od hsq hord ?_ hu ou hc he hs
    intro q hq hq2
    exact wieferich hq (od.of_dvd_nat ((dvd_pow_self q (by norm_num)).trans hq2)) mpos
      (hq2.trans (dvd_mul_right d u)) hf

end OMA.R_mo_296166_R1_H1_R2_H1_R1
