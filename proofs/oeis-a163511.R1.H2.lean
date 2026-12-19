import OMAReductions.R_oeis_a163511_R1

-- Step oeis-a163511.R1.H2: hypothesis H2 of reduction oeis-a163511.R1
-- Credit: @zianyan233

namespace OMA.R_oeis_a163511_R1
open Relation

private theorem binaryPower_eq {M : Type*} [Monoid M] (x : M) (e : ℕ) :
    npowBinRec e x = x ^ e := by
  induction e with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

-- The exponent k counts the affine moves modulo p. The same k works at every
-- modulus where 2 ^ p is 1.
private theorem reachable_residue {p m : ℕ} (hp : 0 < p)
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u)
      (2 ^ (p - 1)) m) :
    ∃ k < p, ∀ q : ℕ, (2 : ZMod q) ^ p = 1 →
      (m : ZMod q) + 1 = ((2 : ZMod q) ^ (p - 1) + 1) * 2 ^ k := by
  induction h with
  | refl => exact ⟨0, hp, fun q _ => by simp⟩
  | @tail u v _ step ih =>
    obtain ⟨k, hk, hres⟩ := ih
    rcases step with rfl | rfl
    · have next (q : ℕ) (hq : (2 : ZMod q) ^ p = 1) :
          ((2 * u + 1 : ℕ) : ZMod q) + 1 =
            ((2 : ZMod q) ^ (p - 1) + 1) * 2 ^ (k + 1) := by
        push_cast
        calc
          _ = 2 * ((u : ZMod q) + 1) := by ring
          _ = _ := by rw [hres q hq, pow_succ]; ring
      by_cases hlt : k + 1 < p
      · exact ⟨k + 1, hlt, next⟩
      · have heq : k + 1 = p := by omega
        exact ⟨0, hp, fun q hq => by simpa [heq, hq] using next q hq⟩
    · refine ⟨k, hk, fun q hq => ?_⟩
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hq, one_mul] using hres q hq

private def orbitResidue (p k q : ℕ) : ZMod q :=
  ((2 : ZMod q) ^ (p - 1) + 1) * 2 ^ k - 1

-- Fermat's theorem forces the tested power of any p-th power to be 0 or 1.
private def residueTest (p k q : ℕ) : Bool :=
  let x := npowBinRec ((q - 1) / p) (orbitResidue p k q)
  decide (x ≠ 0 ∧ x ≠ 1)

private theorem noPower (p n : ℕ) (hp : 0 < p) (moduli : List ℕ)
    (hmod : ∀ q ∈ moduli, q.Prime ∧ p ∣ q - 1 ∧ npowBinRec p (2 : ZMod q) = 1)
    (hcert : (List.range p).all (fun k => moduli.any (residueTest p k)) = true) :
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u)
      (2 ^ (p - 1)) (n ^ p) := by
  intro h
  obtain ⟨k, hk, hres⟩ := reachable_residue hp h
  obtain ⟨q, hq, htest⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hcert k (List.mem_range.mpr hk))
  obtain ⟨hqprime, hdiv, htwo⟩ := hmod q hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hcast : orbitResidue p k q = (n : ZMod q) ^ p := by
    rw [orbitResidue, ← hres q ((binaryPower_eq _ _).symm.trans htwo)]
    simp
  have hfactor : p * ((q - 1) / p) = q - 1 := Nat.mul_div_cancel' hdiv
  simp only [residueTest, decide_eq_true_eq, binaryPower_eq, hcast, ← pow_mul, hfactor] at htest
  by_cases hn : (n : ZMod q) = 0
  · exact htest.1 (by rw [hn, zero_pow (Nat.sub_pos_of_lt hqprime.one_lt).ne'])
  · exact htest.2 (ZMod.pow_card_sub_one_eq_one hn)

-- Lucas certificates for the two largest prime factors.
private theorem prime616318177 : Nat.Prime 616318177 := by
  apply lucas_primality _ 5
  · reduce_mod_char
  · intro r hr hd
    have hprod : r ∣ 2 ^ 5 * 3 * 37 * 167 * 1039 := hd
    have hc : r = 2 ∨ r = 3 ∨ r = 37 ∨ r = 167 ∨ r = 1039 := by
      simpa only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by decide : 5 ≠ 0),
        Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37),
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 167),
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1039), or_assoc] using hprod
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime164511353 : Nat.Prime 164511353 := by
  apply lucas_primality _ 3
  · reduce_mod_char
  · intro r hr hd
    have hprod : r ∣ 2 ^ 3 * 41 * 59 * 8501 := hd
    have hc : r = 2 ∨ r = 41 ∨ r = 59 ∨ r = 8501 := by
      simpa only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0),
        Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41),
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 59),
        Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 8501), or_assoc] using hprod
    rcases hc with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

end OMA.R_oeis_a163511_R1

open OMA.R_oeis_a163511_R1 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a163511_R1.H2 := by
  intro n p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | refine noPower 2 n (by decide) [3] ?_ (by decide)
    | refine noPower 3 n (by decide) [7] ?_ (by decide)
    | refine noPower 7 n (by decide) [127] ?_ (by decide)
    | refine noPower 11 n (by decide) [23, 89] ?_ (by decide)
    | refine noPower 19 n (by decide) [524287] ?_ (by decide)
    | refine noPower 23 n (by decide) [47, 178481] ?_ (by decide)
    | refine noPower 29 n (by decide) [233, 1103, 2089] ?_ (by decide)
    | refine noPower 37 n (by decide) [223, 616318177] ?_ (by decide)
    | refine noPower 41 n (by decide) [13367, 164511353] ?_ (by decide)
    | refine noPower 43 n (by decide) [431, 9719] ?_ (by decide)
  all_goals
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      first
      | exact prime616318177
      | exact prime164511353
      | norm_num <;> done
      | decide
