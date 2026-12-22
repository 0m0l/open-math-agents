import OMAReductions.R_oeis_a163511_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality

/-!
# Odd bases and modular obstructions for A163511

Removing a trailing block of zero bits divides the base of a perfect power by two.
For an odd base `m`, every reachable `m^p` satisfies `(m^p+1)^p = 3^p` modulo
`2^p-1`. Consequently the whole gcd of `m^p` and `2^p-1` must divide `3^p-1`.
This gcd is a proper divisor, so for a Mersenne prime only the coprime case remains.
Finite-field certificates also rule out eleven further exponents, independently of the base.
The shared binary orbit is the one used in project note #1208032 for the original ten exponents.
-/

namespace OMA.R_oeis_a163511_R1_H4_R1

open Relation

/-- The residual odd-base case with relatively prime base power and Mersenne modulus. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 7 ≤ p →
    p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] → Odd m →
    Nat.gcd (m^p) (2^p-1) = 1 →
    (((m : ZMod (2^p-1))^p+1)^p = 3^p) →
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)

/-- The residual odd-base case with a nontrivial common divisor, restricted by its full multiplicity. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 7 ≤ p →
    p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] → Odd m →
    1 < Nat.gcd (m^p) (2^p-1) → Nat.gcd (m^p) (2^p-1) < 2^p-1 →
    Nat.gcd (m^p) (2^p-1) ∣ 3^p-1 →
    (((m : ZMod (2^p-1))^p+1)^p = 3^p) →
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p)

/-- A shared orbit index works for every modulus satisfying the same root-of-unity relation. -/
private lemma binary_orbit {p u : ℕ}
    (h : ReflTransGen (fun a b : ℕ => b = 2 * a + 1 ∨ b = 2 ^ p * a) (2 ^ (p - 1)) u) :
    ∃ j : ℕ, ∀ q : ℕ, (2 : ZMod q) ^ p = 1 →
      (u : ZMod q) + 1 = ((2 : ZMod q) ^ (p - 1) + 1) * 2 ^ j := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨j, hj⟩ := ih
    rcases hab with rfl | rfl
    · refine ⟨j+1, fun q hq => ?_⟩
      push_cast
      rw [pow_succ]
      linear_combination 2 * hj q hq
    · refine ⟨j, fun q hq => ?_⟩
      simpa [hq] using hj q hq



/-- Removing a final block of `p` zeros removes a factor of two from the base of a perfect power. -/
lemma odd_base (p n : ℕ) (hp : 1 < p) (hn : 0 < n)
    (h : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (n^p)) :
    ∃ m : ℕ, Odd m ∧ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (m^p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨t, ht⟩ := he
      have hn2 : n = 2*t := by omega
      have hpow : n^p = 2^p*t^p := by rw [hn2, mul_pow]
      rcases h.cases_tail with hseed | ⟨u, hu, hadd | hmul⟩
      · have hlow : 2^p ≤ n^p := Nat.pow_le_pow_left (by omega) _
        have hstrict : 2^(p-1) < 2^p := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      · have hev : Even (n^p) := (show Even n from ⟨t, ht⟩).pow_of_ne_zero (by omega)
        obtain ⟨s, hs⟩ := hev
        omega
      · have heq : t^p = u := Nat.eq_of_mul_eq_mul_left (by positivity) (hpow.symm.trans hmul)
        exact ih t (by omega) (by omega) (heq.symm ▸ hu)
    · exact ⟨n, ho, h⟩

/-- Every reachable word satisfies a single polynomial identity modulo each divisor of the
Mersenne number. Raising to the `p`th power eliminates the number of appended one bits. -/
lemma cyclotomic_filter {p u : ℕ} (hp : 0 < p)
    (h : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) u)
    (q : ℕ) (hr : (2 : ZMod q)^p = 1) : ((u : ZMod q)+1)^p = 3^p := by
  obtain ⟨j, hj⟩ := binary_orbit h
  have hs : 2*((2 : ZMod q)^(p-1)+1) = 3 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel hp, hr]
    norm_num
  have he : 2*((u : ZMod q)+1) = 3*2^j := by
    rw [hj q hr, ← mul_assoc, hs]
  have hjp : ((2 : ZMod q)^j)^p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  simpa only [mul_pow, hr, one_mul, hjp, mul_one] using congrArg (fun x : ZMod q => x^p) he

lemma mersenne_root (p q : ℕ) (hd : q ∣ 2^p-1) : (2 : ZMod q)^p = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (2^p-1) q).mpr hd
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  exact sub_eq_zero.mp hz


/-- A reachable word cannot be zero modulo the entire Mersenne modulus. Otherwise 3
would be a power of 2 modulo `2^p-1`; the reduced powers are the integers 1,2,4,… . -/
lemma mersenne_not_dvd (p u : ℕ) (hp : 3 ≤ p)
    (h : ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) u) :
    ¬ (2^p-1) ∣ u := by
  intro hu
  let M := 2^p-1
  have root : (2 : ZMod M)^p = 1 := mersenne_root p M dvd_rfl
  obtain ⟨j, hj⟩ := binary_orbit h
  have periodic (t : ℕ) : (2 : ZMod M)^t = 2^(t%p) := calc
    _ = (2 : ZMod M)^(t%p + p*(t/p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]
  let r := j%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hz : (u : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hu
  have hseed : 2*((2 : ZMod M)^(p-1)+1) = 3 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega), root]; norm_num
  have eqn := hj M root
  rw [hz, zero_add, periodic j] at eqn
  have eq2 : (2 : ZMod M) = 3*2^r := by
    change (2 : ZMod M) = 3*2^(j%p)
    rw [← hseed, mul_assoc, ← eqn, mul_one]
  have inverse : (2 : ZMod M)^r * 2^(p-r) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hr.le, root]
  have e : (2 : ZMod M)^(p-r+1) = 3 := by
    calc
      _ = 2 * 2^(p-r) := pow_succ' _ _
      _ = (3*2^r) * 2^(p-r) := congrArg (fun a : ZMod M => a * 2^(p-r)) eq2
      _ = 3 := by rw [mul_assoc, inverse, mul_one]
  rw [periodic] at e
  let k := (p-r+1)%p
  have hk : k < p := Nat.mod_lt _ (by omega)
  have he : (2^k : ℕ) % M = 3 % M := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact e)
  have h3 : 3 < M := by
    have : 2^3 ≤ 2^p := Nat.pow_le_pow_right (by decide) hp
    dsimp [M]; omega
  have h2 : 2^k < M := by
    have hb : 2^k ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hb' : 2 ≤ 2^(p-1) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p-1 by omega))
    have hd : 2^p = 2^(p-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    dsimp [M]; omega
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at he
  have hne (a : ℕ) : (2:ℕ)^a ≠ 3 := by
    cases a with
    | zero => decide
    | succ t => rw [pow_succ]; omega
  exact hne k he

/-- Binary powering agrees with ordinary powering even for a composite modulus. -/
lemma binary_power_eq (q : ℕ) (a : ZMod q) (e : ℕ) : npowBinRec e a = a^e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A compact Lucas certificate using a prime factorization of `q-1`. -/
lemma lucas_from_list (q g : ℕ) (f : List ℕ) (hf : f.prod = q-1)
    (primes : ∀ r ∈ f, Nat.Prime r)
    (unitPower : npowBinRec (q-1) (g : ZMod q) = 1)
    (properPowers : f.all (fun r => decide (npowBinRec ((q-1)/r) (g : ZMod q) ≠ 1)) = true) :
    Nat.Prime q := by
  apply lucas_primality q (g : ZMod q) (by simpa only [binary_power_eq] using unitPower)
  intro t ht hd
  have hd' : t ∣ (f : Multiset ℕ).prod := by simpa [hf] using hd
  obtain ⟨r, hr, htr⟩ := ht.prime.exists_mem_multiset_dvd hd'
  have hmem : r ∈ f := hr
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ht (primes r hmem)).mp htr
  have h := of_decide_eq_true (List.all_eq_true.mp properPowers _ hmem)
  simpa only [binary_power_eq] using h

private def obstructs (p j q : ℕ) : Prop :=
  let z := (npowBinRec (p - 1) (2 : ZMod q) + 1) * npowBinRec j 2 - 1
  npowBinRec p (2 : ZMod q) = 1 ∧ p * ((q-1)/p) = q-1 ∧ z ≠ 0 ∧ npowBinRec ((q-1)/p) z ≠ 1

private instance (p j q : ℕ) : Decidable (obstructs p j q) := by unfold obstructs; infer_instance

private theorem binary_obstruction (p : ℕ) (hp : 0 < p) (qs : List ℕ)
    (prime : ∀ q ∈ qs, Nat.Prime q)
    (cert : ∀ j : Fin p, qs.any (fun q => decide (obstructs p j q)) = true)
    (n : ℕ) : ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (n^p) := by
  intro h
  obtain ⟨j, hj⟩ := binary_orbit h
  obtain ⟨q, hmem, hq⟩ := List.any_eq_true.mp (cert ⟨j % p, Nat.mod_lt _ hp⟩)
  have : Fact (Nat.Prime q) := ⟨prime q hmem⟩
  have obs := of_decide_eq_true hq
  simp only [obstructs, binary_power_eq] at obs
  obtain ⟨root, hexp, hnz, hnot⟩ := obs
  have periodic : (2 : ZMod q)^j = 2^(j%p) := calc
    _ = (2 : ZMod q) ^ (j % p + p * (j / p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]
  have hj' := hj q root
  rw [Nat.cast_pow, periodic] at hj'
  have hz : ((2 : ZMod q)^(p-1)+1) * 2^(j%p) - 1 = (n : ZMod q)^p := by linear_combination -hj'
  change ((2 : ZMod q)^(p-1)+1) * 2^(j%p) - 1 ≠ 0 at hnz
  rw [hz] at hnz hnot
  have hnon : (n : ZMod q) ≠ 0 := fun he => hnz (by rw [he, zero_pow hp.ne'])
  exact hnot (by rw [← pow_mul, hexp]; exact ZMod.pow_card_sub_one_eq_one hnon)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_3203431780337 : Nat.Prime 3203431780337 := by
  apply lucas_from_list 3203431780337 3 [2, 2, 2, 2, 59, 421, 8060489] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_2812085643403 : Nat.Prime 2812085643403 := by
  apply lucas_from_list 2812085643403 3 [2, 3, 3, 3, 7, 379, 19628971] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_11248342573613 : Nat.Prime 11248342573613 := by
  apply lucas_from_list 11248342573613 2 [2, 2, 2812085643403] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact witness_prime_2812085643403
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  apply lucas_from_list 57912614113275649087721 6 [2, 2, 2, 5, 83, 383, 4049, 11248342573613] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact witness_prime_11248342573613
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_6113571371 : Nat.Prime 6113571371 := by
  apply lucas_from_list 6113571371 2 [2, 5, 179, 3415403] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_13753593975618284111 : Nat.Prime 13753593975618284111 := by
  apply lucas_from_list 13753593975618284111 11 [2, 5, 224968241, 6113571371] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact witness_prime_6113571371
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma witness_prime_13842607235828485645766393 : Nat.Prime 13842607235828485645766393 := by
  apply lucas_from_list 13842607235828485645766393 3 [2, 2, 2, 97, 1297, 13753593975618284111] (by decide +kernel)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact witness_prime_13753593975618284111
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma extra_exponents (p : ℕ) (hp : p ∈ [47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151]) (n : ℕ) :
    ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (n^p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply binary_obstruction 47 (by decide) [2351]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 53 (by decide) [6361]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 59 (by decide) [179951, 3203431780337]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · norm_num
      · exact witness_prime_3203431780337
    · decide +kernel
  · apply binary_obstruction 67 (by decide) [193707721]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 71 (by decide) [48544121]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 73 (by decide) [439]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 79 (by decide) [2687, 202029703]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · norm_num
      · norm_num
    · decide +kernel
  · apply binary_obstruction 83 (by decide) [167, 57912614113275649087721]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · norm_num
      · exact witness_prime_57912614113275649087721
    · decide +kernel
  · apply binary_obstruction 97 (by decide) [11447, 13842607235828485645766393]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · norm_num
      · exact witness_prime_13842607235828485645766393
    · decide +kernel
  · apply binary_obstruction 113 (by decide) [23279]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 151 (by decide) [165799]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst q
      norm_num
    · decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a163511_R1.H4 := by
  intro coprimeCase sharedCase n p hn hp hseven old hreach
  obtain ⟨m, hm, hpath⟩ := odd_base p n (by omega) hn hreach
  have hpos : 0 < p := hp.pos
  let M := 2^p - 1
  let g := Nat.gcd (m^p) M
  have previously : p ∉ [47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] :=
    fun he => extra_exponents p he m hpath
  have excluded : p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] := by
    change p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43] ++ [47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151]
    simpa only [List.mem_append, not_or] using And.intro old previously
  have congruence := cyclotomic_filter hpos hpath M (mersenne_root p M dvd_rfl)
  rw [Nat.cast_pow] at congruence
  by_cases hc : g = 1
  · exact coprimeCase p m hp hseven excluded hm hc congruence hpath
  · have hM : 0 < M := by
      have : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hpos.ne'
      dsimp [M]; omega
    have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ hM
    have hp2 : (2 : ZMod g)^p = 1 := mersenne_root p g (Nat.gcd_dvd_right _ _)
    have hp3 := cyclotomic_filter hpos hpath g hp2
    have hzero : ((m^p : ℕ) : ZMod g) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    rw [hzero, zero_add, one_pow] at hp3
    have hd : g ∣ 3^p-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (3:ℕ))), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, ← hp3, sub_self]
    have hlt : g < M := by
      apply lt_of_le_of_ne (Nat.gcd_le_right _ hM)
      intro e
      change g = M at e
      have divisor : g ∣ m^p := Nat.gcd_dvd_left _ _
      rw [e] at divisor
      exact mersenne_not_dvd p (m^p) (by omega) hpath divisor
    exact sharedCase p m hp hseven excluded hm (show 1 < g by omega) hlt hd congruence hpath

end OMA.R_oeis_a163511_R1_H4_R1
