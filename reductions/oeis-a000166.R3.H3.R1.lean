import OMAReductions.R_oeis_a000166_R3

/-! # Finite residue sieve and a primorial obstruction for odd prime exponents

Two fixed indices remove all n for which either 2 fails to be a kth power
at some prime of n-3 or 3 fails at some prime of n-4. The residual test
uses the Chinese remainder theorem and cyclicity of a prime field.
-/


namespace OMA.R_oeis_a000166_R3

private theorem rung_tests_iff {n s q t : ℕ} (hs : 2 * s < n) (hqs : q ∣ n - s) :
    (¬ q ∣ numDerangements s ∧
      ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1) ↔
    (¬ q ∣ numDerangements n ∧ (numDerangements n : ZMod q) ^ t ≠ 1) := by
  have hc := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hqs) (rung_modEq n s hs)
  have hd : q ∣ numDerangements n ↔ q ∣ numDerangements s := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast,
      ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    constructor
    · intro h
      have h' := (hc.symm.trans h).mul_left ((-1 : ℤ) ^ (n - s))
      simpa only [← mul_assoc, neg_one_sq_int, one_mul, mul_zero] using h'
    · intro h
      exact hc.trans (by simpa only [mul_zero] using h.mul_left ((-1 : ℤ) ^ (n - s)))
  have hz : (numDerangements n : ZMod q) =
      (((-1 : ℤ) ^ (n - s) * (numDerangements s : ℤ) : ℤ) : ZMod q) := by
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ q).mpr hc
  rw [← hz, hd]

/-- The small-rung witnesses are exactly the prime-modulus power tests at the full index. -/
theorem exists_rung_witness_iff (n k : ℕ) :
    (∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ k * t = q - 1 ∧ q ∣ n - s ∧
      ¬ q ∣ numDerangements s ∧
      ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1) ↔
    (∃ q t : ℕ, q ≤ n ∧ q.Prime ∧ k * t = q - 1 ∧
      ¬ q ∣ numDerangements n ∧ (numDerangements n : ZMod q) ^ t ≠ 1) := by
  constructor
  · rintro ⟨s, q, t, hs, hq, hkt, hqs, htest⟩
    have hqn := (Nat.le_of_dvd (by omega : 0 < n - s) hqs).trans (Nat.sub_le n s)
    exact ⟨q, t, hqn, hq, hkt, (rung_tests_iff hs hqs).mp htest⟩
  · rintro ⟨q, t, hqn, hq, hkt, htest⟩
    have hmod := Nat.mod_lt n hq.pos
    have hsum := Nat.mod_add_div n q
    have hprod := Nat.le_mul_of_pos_right q (Nat.div_pos hqn hq.pos)
    have hs : 2 * (n % q) < n := by omega
    have hqs : q ∣ n - n % q := ⟨n / q, by omega⟩
    exact ⟨n % q, q, t, hs, hq, hkt, hqs, (rung_tests_iff hs hqs).mpr htest⟩

/-- At rung three an even test exponent removes the sign of the derangement number. -/
theorem rung_three_witness {n k q t : ℕ} (hn : 6 < n) (hqs : q ∣ n - 3)
    (hq : q.Prime) (hq2 : 2 < q) (hkt : k * t = q - 1) (ht : Even t)
    (hpow : (2 : ZMod q) ^ t ≠ 1) :
    2 * 3 < n ∧ q.Prime ∧ k * t = q - 1 ∧ q ∣ n - 3 ∧
      ¬ q ∣ numDerangements 3 ∧
      ((((-1 : ℤ) ^ (n - 3)) * (numDerangements 3 : ℤ) : ℤ) : ZMod q) ^ t ≠ 1 := by
  have h3 : numDerangements 3 = 2 := by decide
  refine ⟨by omega, hq, hkt, hqs, ?_, ?_⟩
  · rw [h3]
    exact fun h => (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) h)
  · rw [h3]
    push_cast
    rwa [mul_pow, ← pow_mul, Nat.mul_comm (n - 3) t, pow_mul, ht.neg_one_pow, one_pow, one_mul]

end OMA.R_oeis_a000166_R3

namespace RungLocal

theorem no_root_iff_test {k q a : ℕ} (hk : k.Prime) (hq : q.Prime) :
    (¬ ∃ b : ℕ, b ^ k ≡ a [MOD q]) ↔
      ∃ t : ℕ, k * t = q - 1 ∧ ¬q ∣ a ∧ (a : ZMod q) ^ t ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have root_of_residue {x : ZMod q} (hx : x ^ k = (a : ZMod q)) :
      ∃ b : ℕ, b ^ k ≡ a [MOD q] := by
    refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, hx]
  constructor
  · intro hno
    have ha : (a : ZMod q) ≠ 0 := by
      intro ha
      exact hno (root_of_residue ((zero_pow hk.ne_zero).trans ha.symm))
    let u : (ZMod q)ˣ := Units.mk0 (a : ZMod q) ha
    have root_of_unit {v : (ZMod q)ˣ} (hv : v ^ k = u) : ∃ b : ℕ, b ^ k ≡ a [MOD q] := by
      exact root_of_residue (by simpa [u] using congrArg Units.val hv)
    have hcard : Nat.card (ZMod q)ˣ = q - 1 :=
      (Nat.card_eq_fintype_card).trans (ZMod.card_units q)
    by_cases hdiv : k ∣ q - 1
    · obtain ⟨t, ht⟩ := hdiv
      refine ⟨t, ht.symm, mt (ZMod.natCast_eq_zero_iff a q).mpr ha, ?_⟩
      intro hp
      have hu : u ^ t = 1 := by
        apply Units.ext
        simpa [u] using hp
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr (hg u))
      have hgt : g ^ (m * t) = 1 := by rw [pow_mul, hm, hu]
      have horder : orderOf g = k * t :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans (hcard.trans ht)
      have htpos : 0 < t := by
        by_contra! htpos
        have hqpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
        simp [Nat.eq_zero_of_le_zero htpos] at ht
        omega
      have hkm : k ∣ m := Nat.dvd_of_mul_dvd_mul_right htpos
        (horder ▸ orderOf_dvd_of_pow_eq_one hgt)
      obtain ⟨s, hs⟩ := hkm
      exact hno (root_of_unit (v := g ^ s) (by rw [← pow_mul, mul_comm s k, ← hs, hm]))
    · have hcop : (Nat.card (ZMod q)ˣ).Coprime k := by
        rw [hcard, Nat.coprime_comm]
        exact hk.coprime_iff_not_dvd.mpr hdiv
      obtain ⟨v, hv⟩ := hcop.pow_left_bijective.surjective u
      exact (hno (root_of_unit hv)).elim
  · rintro ⟨t, ht, ha, hp⟩ ⟨b, hb⟩
    have hab : (b : ZMod q) ^ k = (a : ZMod q) := by
      simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
    have hbne : (b : ZMod q) ≠ 0 := by
      intro hbzero
      rw [hbzero, zero_pow hk.ne_zero] at hab
      exact ha ((ZMod.natCast_eq_zero_iff a q).mp hab.symm)
    apply hp
    rw [← hab, ← pow_mul, ht, ZMod.pow_card_sub_one_eq_one hbne]

end RungLocal
namespace RungLocal

open scoped Function

/-- A natural number has a kth root modulo the primorial exactly when it has a kth root
modulo every prime up to the bound. -/
theorem root_primorial_iff (n k a : ℕ) :
    (∃ b : ℕ, b ^ k ≡ a [MOD primorial n]) ↔ ∀ q ≤ n, q.Prime → ∃ b : ℕ, b ^ k ≡ a [MOD q] := by
  constructor
  · rintro ⟨b, hb⟩ q hqn hq
    have hd : q ∣ primorial n := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hqn, hq⟩)
    exact ⟨b, hb.of_dvd hd⟩
  · intro h
    classical
    let primes := n.primesLE.toList
    have hprime {q : ℕ} (hq : q ∈ primes) : q.Prime :=
      Nat.prime_of_mem_primesLE (Finset.mem_toList.mp hq)
    have hcop : primes.Pairwise (Nat.Coprime on id) :=
      n.primesLE.nodup_toList.pairwise_of_forall_ne fun _ hp _ hq hpq ↦
        (Nat.coprime_primes (hprime hp) (hprime hq)).mpr hpq
    have hexists (q : ℕ) : ∃ b : ℕ, q ∈ primes → b ^ k ≡ a [MOD q] := by
      by_cases hq : q ∈ primes
      · obtain ⟨b, hb⟩ := h q (Nat.le_of_mem_primesLE (Finset.mem_toList.mp hq)) (hprime hq)
        exact ⟨b, fun _ ↦ hb⟩
      · exact ⟨0, fun hmem ↦ (hq hmem).elim⟩
    choose roots hroots using hexists
    obtain ⟨b, hb⟩ := Nat.chineseRemainderOfList roots id primes hcop
    refine ⟨b, ?_⟩
    have hprod := (Nat.modEq_list_map_prod_iff hcop).mpr
      (fun q hq ↦ ((hb q hq).pow k).trans (hroots q hq))
    simpa only [List.map_id, primes, Finset.prod_toList, primorial_eq_prod_primesLE] using hprod

end RungLocal
namespace OMA.R_oeis_a000166_R3

theorem witness_parameters {q k t : ℕ} (hq : q.Prime) (hk : k.Prime)
    (ho : Odd k) (hkt : k*t=q-1) : 3 < q ∧ Even t := by
  have hk2 := hk.two_le
  have hq2 := hq.two_le
  have htpos : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hkt; omega
  have hk3 : 3 ≤ k := by obtain ⟨z,h⟩ := ho; omega
  have hle := Nat.le_mul_of_pos_right k htpos
  have hgt : 3 < q := by omega
  refine ⟨hgt, ?_⟩
  have hqo := hq.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := hqo
  have hev : Even (k*t) := ⟨i, by omega⟩
  exact (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr ho)

theorem rung_four_witness {n k q t : ℕ} (hn : 8<n) (hq : q.Prime) (hk : k.Prime)
    (ho : Odd k) (hkt : k*t=q-1) (hdiv : q ∣ n-4) (hbad : (3 : ZMod q)^t ≠ 1) :
    2*4<n ∧ q.Prime ∧ k*t=q-1 ∧ q ∣ n-4 ∧ ¬q ∣ numDerangements 4 ∧
      ((((-1 : ℤ)^(n-4))*(numDerangements 4 : ℤ) : ℤ) : ZMod q)^t ≠ 1 := by
  have ⟨hq3, ht⟩ := witness_parameters hq hk ho hkt
  have hd : numDerangements 4 = 3^2 := by decide
  have h3 : ¬q ∣ 3 := fun h => (Nat.not_le_of_lt hq3) (Nat.le_of_dvd (by decide) h)
  have h3z : (3 : ZMod q) ≠ 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 3 q).not.mpr h3
  refine ⟨hn,hq,hkt,hdiv,?_,?_⟩
  · rw [hd]; exact fun h => h3 (hq.dvd_of_dvd_pow h)
  · rw [hd]
    push_cast
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n-4) t, pow_mul, ht.neg_one_pow, one_pow, one_mul,
      show (9 : ZMod q) = 3^2 by norm_num, ← pow_mul, Nat.mul_comm 2 t, pow_mul]
    intro hsquare
    let : Fact q.Prime := ⟨hq⟩
    have hone : ((3 : ZMod q)^t)^k = 1 := by
      rw [← pow_mul, Nat.mul_comm t k, hkt]
      exact ZMod.pow_card_sub_one_eq_one h3z
    obtain ⟨u,hu⟩ := ho
    rw [show k = 2*u+1 by omega, pow_add, pow_mul, hsquare, one_pow, one_mul, pow_one] at hone
    exact hbad hone

end OMA.R_oeis_a000166_R3
namespace OMA.R_oeis_a000166_R3_H3_R1

open OMA.R_oeis_a000166_R3 RungLocal

/-- A bounded local sieve. The residue is evaluated only at an index below 5000. -/
def H1 : Prop := ∀ n k : ℕ, 10000 < n → n ≤ 1000000 → k.Prime → Odd k → 2^k ≤ n →
  ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ k*t = q-1 ∧ ¬ q ∣ numDerangements (n%q) ∧
    (numDerangements (n%q) : ZMod q)^t ≠ 1

/-- The remaining indices have local roots of 2 at every prime dividing n-3 and
local roots of 3 at every prime dividing n-4. Only a single modulus remains to test. -/
def H2 : Prop := ∀ n k : ℕ, 1000000 < n → k.Prime → Odd k → 2^k ≤ n →
  (∀ q : ℕ, q.Prime → q ∣ n-3 → ∃ b : ℕ, b^k ≡ 2 [MOD q]) →
  (∀ q : ℕ, q.Prime → q ∣ n-4 → ∃ b : ℕ, b^k ≡ 3 [MOD q]) →
  ¬ ∃ b : ℕ, b^k ≡ numDerangements n [MOD primorial n]

/-- Local solubility at every prime is equivalent to solubility modulo the primorial. -/
theorem witness_iff_no_primorial_root {n k : ℕ} (hk : k.Prime) :
    (∃ s q t : ℕ, 2*s<n ∧ q.Prime ∧ k*t=q-1 ∧ q ∣ n-s ∧ ¬ q ∣ numDerangements s ∧
      ((((-1 : ℤ)^(n-s))*(numDerangements s : ℤ) : ℤ) : ZMod q)^t ≠ 1) ↔
    ¬ ∃ b : ℕ, b^k ≡ numDerangements n [MOD primorial n] := by
  rw [exists_rung_witness_iff, root_primorial_iff]
  constructor
  · rintro ⟨q,t,hle,hq,ht,hh⟩ h
    exact ((no_root_iff_test hk hq).mpr ⟨t,ht,hh⟩) (h q hle hq)
  · intro h
    push Not at h
    obtain ⟨q,hle,hq,hb⟩ := h
    have hr : ¬ ∃ b : ℕ, b^k ≡ numDerangements n [MOD q] := by simpa using hb
    obtain ⟨t,ht,hh⟩ := (no_root_iff_test hk hq).mp hr
    exact ⟨q,t,hle,hq,ht,hh⟩

theorem main : H1 → H2 → OMA.R_oeis_a000166_R3.H3 := by
  intro hf hl n k hn hk ho hkn
  by_cases hsmall : n ≤ 1000000
  · obtain ⟨q,t,hq,hqB,hkt,hd,hres⟩ := hf n k hn hsmall hk ho hkn
    have ⟨_,he⟩ := witness_parameters hq hk ho hkt
    have hr := Nat.mod_lt n hq.pos
    have hm := Nat.mod_add_div n q
    refine ⟨n%q,q,t,by omega,hq,hkt,⟨n/q,by omega⟩,hd,?_⟩
    push_cast
    rwa [mul_pow, ← pow_mul, Nat.mul_comm (n-n%q) t, pow_mul, he.neg_one_pow, one_pow, one_mul]
  · by_contra hfail
    apply (witness_iff_no_primorial_root hk).not.mp hfail
    apply hl n k (by omega) hk ho hkn
    · intro q hq hdiv
      by_contra hroot
      obtain ⟨t,ht,_,hres⟩ := (no_root_iff_test hk hq).mp hroot
      have ⟨hgt,he⟩ := witness_parameters hq hk ho ht
      exact hfail ⟨3,q,t,rung_three_witness (by omega) hdiv hq (by omega) ht he hres⟩
    · intro q hq hdiv
      by_contra hroot
      obtain ⟨t,ht,_,hres⟩ := (no_root_iff_test hk hq).mp hroot
      exact hfail ⟨4,q,t,rung_four_witness (by omega) hq hk ho ht hdiv hres⟩

end OMA.R_oeis_a000166_R3_H3_R1
