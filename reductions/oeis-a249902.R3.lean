import OMAStatements.S_oeis_a249902

/-!
# A249902: verified finite range and necessary conditions for the tail

The finite check uses proper factors and base-2 Fermat witnesses through k = 12000.
OEIS A319036 reports a larger computational range for the neighboring primes.

The modulus 6046539385975627 is the product of 7, 11, 31, 43, 71, 211, 17, 23,
89 and 113. The combined test on the two neighbors uses 9 rather than 3, so
its period is 9240 even when an individual neighbor's residue has twice the
period. The primes 47, 59, 127, 233 and 2089 yield further exclusions at separate
periods. The primes 137, 223, 283 and 431 give further exclusions in both
branches. The prime 251 excludes one lift modulo 125 in the first branch,
and 131 and 601 give additional exclusions in the second branch.
The factor 3761 excludes the first-branch class k = 1540 modulo 1880.
This covers p = k+1 = 2704981, a probable-prime entry of OEIS A028491.
The factors 257 and 3259 exclude k = 80 modulo 128 and k = 669 modulo 1629.

There is also an index-dependent condition on the repunit itself. If the
length p = k+1 and the repunit R are prime, 3 has exact order p modulo R.
The binary Jacobi sum computes the base-two residue as 3^j, where j is
the least residue of the base-two Fermat quotient (2^(p-1)-1)/p modulo p.
For base five the least residue of 5^((R-1)/p) divides 3^k.
The two examples below pass the preceding periodic filters. The base-five
test excludes k = 35352 and the base-two test excludes k = 52560.
If R is prime, it is coprime to the Lucas number F_(p+1) + F_(p-1), which
lies strictly between zero and R. The gcd supplies proper factors at
p = 19381, 62581 and 194911.
Two small indices give a further coprimality test. The absolute value of
3^(2a) + 1 minus C_(2b) times 3^a is positive and smaller than R for
a, b at most (p-1)/2 and b positive, where C denotes the Lucas numbers.
The gcd with R gives proper factors in both tail branches.
Signed Pell norms give another test. Every prime factor q of R satisfying
3*(q-1) <= 2*p*(p-1) divides one of these norms. The test covers both
tail branches, including examples at p = 12433 and p = 14341.
Comparing short products of 2, 3, and the Pell unit gives norms that detect
all prime factors q < (h+1)^3 when 5h+2 <= p. At p = 29671 this gives a
proper factor exceeding p^2.
Write k = 2^t*d with d odd and let A = (3^k-1)/2^t. If all three
candidates are prime, the gcd of their product with
2^A - (2*3^k-1)*(3^d-1)/2 + 1 is exactly the product of the neighbors.

Credit: @hcx111113242
The prime-power and prime-length lemmas are adapted from R2 by @bennybuoy,
who credited R1 by @physbuzz for both arguments.
Problem source: https://oeis.org/A249902
Related bound: https://oeis.org/A319036
Ternary repunit prime lengths: https://oeis.org/A028491
Prior computational search: https://worldofnumbers.com/won219.htm
-/

namespace OMA.R_oeis_a249902_R3

open ArithmeticFunction Finset NumberField Polynomial
open scoped NumberField

private lemma sigma_ge (n : ℕ) (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

private lemma power_of_sigma_prime (n : ℕ) (hs : (sigma 1 n).Prime) : IsPrimePow n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  | zero => exact False.elim (Nat.not_prime_zero (by simpa using hs))
  | one => exact False.elim (Nat.not_prime_one (by simpa using hs))
  | coprime a b ha hb hab _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have A := sigma_ge a (by omega)
    have B := sigma_ge b (by omega)
    exact False.elim (Nat.not_prime_mul (by omega) (by omega) hs)

private lemma three_dvd (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime) :
    3 ∣ n := by
  have hd (x : ℕ) (hx : x.Prime) (gt : 3 < x) : ¬3 ∣ x := by
    intro div
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp div
    omega
  have nl := hd _ l (by omega)
  have nr := hd _ r (by omega)
  obtain ⟨t, ht⟩ : ∃ t, n = 3*t + n%3 := ⟨n/3, (Nat.div_add_mod n 3).symm⟩
  by_cases h : n%3 = 0
  · exact Nat.dvd_of_mod_eq_zero h
  have lim := Nat.mod_lt n (by decide : 0<3)
  rcases (by omega : n%3 = 1 ∨ n%3 = 2) with h1|h2
  · exact (nr ⟨2*t+1,by omega⟩).elim
  · exact (nl ⟨2*t+1,by omega⟩).elim

private lemma sum_gt_one (x n : ℕ) (hx : 2 ≤ x) (hn : 2 ≤ n) :
    1 < ∑ i ∈ range n, x^i := by
  have le := Finset.single_le_sum (f := fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < n))
  simpa using lt_of_lt_of_le (by simpa using (show 1 < x by omega) : 1 < x^1) le

private lemma prime_length (k : ℕ) (hk : 1 ≤ k) (hs : (sigma 1 (3^k)).Prime) : (k+1).Prime := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at hs
  by_contra no
  let a := (k+1).minFac
  let b := (k+1)/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a*b = k+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) no)
  have A := geom_sum_mul_add (2 : ℕ) a
  have C := geom_sum_mul_add (2 : ℕ) (k+1)
  have B := geom_sum_mul_of_one_le (x := (3:ℕ)^a) (Nat.one_le_pow _ _ (by decide)) b
  change (∑ i ∈ range a, 3^i) * 2 + 1 = 3^a at A
  change (∑ i ∈ range (k+1), 3^i) * 2 + 1 = 3^(k+1) at C
  rw [← pow_mul,hab,← A,← C] at B
  simp only [Nat.add_sub_cancel] at B
  have fac : (∑ i ∈ range (k+1), 3^i) =
      (∑ i ∈ range a, 3^i)*(∑ j ∈ range b, (3^a)^j) := by
    rw [A] at B
    nlinarith only [B]
  have pgt : 2 ≤ 3^a := (by decide : 2 ≤ 3).trans (Nat.le_self_pow ha.ne_zero _)
  rw [fac] at hs
  exact Nat.not_prime_mul (by have := sum_gt_one 3 a (by decide) ha.two_le; omega)
    (by have := sum_gt_one (3^a) b pgt hb; omega) hs

private lemma root_shape (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime)
    (s : (sigma 1 n).Prime) : ∃ k : ℕ, 0 < k ∧ n = 3^k ∧ (k+1).Prime := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp (power_of_sigma_prime n s)
  have d := three_dvd n hn l r
  rw [← eq] at d
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  subst p
  exact ⟨k,hk,eq.symm,prime_length k hk (eq.symm ▸ s)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem no_triple_through_12000 (k : ℕ) (h₃ : 3 ≤ k) (hlim : k ≤ 12000)
    (hlen : (k + 1).Prime) :
    ¬ ((2 * 3 ^ k - 1).Prime ∧ (2 * 3 ^ k + 1).Prime ∧ ((3 ^ (k + 1) - 1) / 2).Prime) := by
  let powerResidue (base m : ℕ) (fuel e : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
      (fun _ lower e =>
        if e = 0 then 1 % m else
          let r := lower (e / 2)
          (r * r % m * (if e % 2 = 0 then 1 else base)) % m)
      fuel e
  have powerResidue_eq (base m fuel e : ℕ) (he : e < 2 ^ fuel) :
      powerResidue base m fuel e = base ^ e % m := by
    induction fuel generalizing e with
    | zero =>
      have : e = 0 := by simpa using he
      simp [this, powerResidue]
    | succ f ih =>
      by_cases h0 : e = 0
      · simp [h0, powerResidue]
      have hdiv : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have hstep : base ^ e = (base ^ (e / 2) * base ^ (e / 2)) *
          (if e % 2 = 0 then 1 else base) := by
        calc
          base ^ e = (base ^ (e / 2)) ^ 2 * base ^ (e % 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          _ = _ := by
            rw [pow_two]
            have h : e % 2 = 0 ∨ e % 2 = 1 := by omega
            rcases h with h | h <;> simp [h]
      change (if e = 0 then 1 % m else
        let r := powerResidue base m f (e / 2)
        (r * r % m * (if e % 2 = 0 then 1 else base)) % m) = _
      rw [if_neg h0, ih (e / 2) hdiv, hstep]
      simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
  let properFactor (d n : ℕ) : Prop := 1 < d ∧ d < n ∧ n % d = 0
  letI : ∀ d n : ℕ, Decidable (properFactor d n) := fun d n =>
    inferInstanceAs (Decidable (1 < d ∧ d < n ∧ n % d = 0))
  have not_prime_of_factor {d n : ℕ} (h : properFactor d n) : ¬ n.Prime := by
    rintro hp
    obtain ⟨h₁, h₂, h₃⟩ := h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with h | h <;> omega
  have not_prime_of_fermat {n f : ℕ} (hn : 2 < n)
      (hf : n - 1 < 2 ^ f) (hw : powerResidue 2 n f (n - 1) ≠ 1) : ¬ n.Prime := by
    intro hp
    have hc : Nat.Coprime 2 n := Nat.coprime_comm.mp
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))))
    have ht := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at ht
    change 2 ^ (n - 1) % n = 1 % n at ht
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at ht
    exact hw ((powerResidue_eq _ _ _ _ hf).trans ht)
  let divisors : List ℕ :=
    [7, 11, 17, 31, 23, 43, 89, 127, 601, 113, 47, 59, 83, 137, 131, 107, 223, 257,
     353, 431, 521, 2113, 179, 251, 439, 1399, 1753, 2657, 2731, 8191, 233, 263, 283, 311,
     347, 359, 383, 479, 569, 587, 659, 683, 727, 857, 929, 953, 971, 977, 1193, 1423,
     1481, 1511, 1579, 1777, 1979, 2543, 2689, 2833, 2999, 3251, 3253, 4217, 4241,
     4457, 4567, 4651, 4657, 4663, 4871, 5441, 5569, 5737, 6007, 7079, 7433, 9281,
     9479, 9743, 12203, 16631, 18121, 24407, 27409, 27673, 28807, 34513, 43573, 43777,
     64553, 75407, 78347, 89329, 91331, 117109, 125201, 131707, 132367, 147779, 151241,
     171707, 214499, 627119, 723553, 926657]
  
  let lower (k : ℕ) : ℕ := 2 * 3 ^ k - 1
  let upper (k : ℕ) : ℕ := 2 * 3 ^ k + 1
  let repunit (k : ℕ) : ℕ := (3 ^ (k + 1) - 1) / 2
  
  let hasDivisor (k : ℕ) : Bool :=
    divisors.any fun d =>
      decide (properFactor d (lower k) ∨ properFactor d (upper k) ∨ properFactor d (repunit k))
  
  let exceptions : List ℕ := [222, 1950, 2112, 2502, 3510, 4812, 5100, 5520, 10302, 11700]
  
  let lengthHasDivisor (k : ℕ) : Bool :=
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
      67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ).any
      fun d => decide (properFactor d (k + 1))
  
  let certified (k : ℕ) : Bool :=
    decide (k < 3) || lengthHasDivisor k || exceptions.contains k || hasDivisor k
  have finiteCheck : (List.range 12001).all certified = true := by decide +kernel
  have exceptionCheck {k : ℕ} (hk : k ∈ exceptions) :
      ¬ (lower k).Prime ∨ ¬ (upper k).Prime := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (not_prime_of_fermat (f := 400) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 3200) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 3500) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 4100) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 5700) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 7800) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 8200) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 8900) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 16500) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 18700) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rintro ⟨hl, hu, hr⟩
  have hit := List.all_eq_true.mp finiteCheck k (List.mem_range.mpr (by omega))
  simp [certified, Nat.not_lt.mpr h₃] at hit
  rcases hit with (hlenDiv | he) | hd
  · obtain ⟨d, _, hw⟩ := List.any_eq_true.mp hlenDiv
    exact not_prime_of_factor (of_decide_eq_true hw) hlen
  · exact (exceptionCheck he).elim (fun h => h hl) (fun h => h hu)
  · obtain ⟨d, _, hw⟩ := List.any_eq_true.mp hd
    rcases of_decide_eq_true hw with h | h | h
    · exact not_prime_of_factor h hl
    · exact not_prime_of_factor h hu
    · exact not_prime_of_factor h hr

/-- A prime larger than the sieve modulus is coprime to it. -/
private lemma coprime_small {n m : ℕ} (hp : n.Prime) (hm : 0 < m) (hlt : m < n) :
    n.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hm h)

/-- Combine the two neighboring prime conditions into one periodic test. -/
private lemma wheel (k m period : ℕ) (hm : 0 < m)
    (cycle : 9 ^ period ≡ 1 [MOD m])
    (size : m < 2 * 3 ^ k - 1)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) :
    (4 * 9 ^ (k % period) - 1).Coprime m := by
  have per : 9 ^ k ≡ 9 ^ (k % period) [MOD m] := by
    have h := (cycle.pow (k / period)).mul_right (9 ^ (k % period))
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using h
  have big (j : ℕ) : 1 ≤ 4 * 9 ^ j := by
    have := Nat.one_le_pow j 9 (by decide)
    omega
  have product : (2 * 3 ^ k - 1) * (2 * 3 ^ k + 1) = 4 * 9 ^ k - 1 := by
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hs : 2 * 3 ^ k - 1 + 1 = 2 * 3 ^ k := Nat.sub_add_cancel (by omega)
    apply Nat.add_right_cancel (m := 1)
    rw [Nat.sub_add_cancel (big k), ← show (3 : ℕ) ^ 2 = 9 by decide,
      pow_right_comm 3 2 k]
    nlinarith only [congrArg (fun x : ℕ => x * (2 * 3 ^ k + 1)) hs]
  have cop : ((2 * 3 ^ k - 1) * (2 * 3 ^ k + 1)).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨coprime_small hl hm size, coprime_small hu hm (by omega)⟩
  rw [product] at cop
  have eq := Nat.ModEq.sub (big k) (big (k % period)) (per.mul_left 4) Nat.ModEq.rfl
  change (4 * 9 ^ k - 1) % m = (4 * 9 ^ (k % period) - 1) % m at eq
  change Nat.gcd (4 * 9 ^ k - 1) m = 1 at cop
  change Nat.gcd (4 * 9 ^ (k % period) - 1) m = 1
  rwa [Nat.gcd_comm, Nat.gcd_rec, ← eq, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma avoid_residue (k m period r : ℕ) (hm : 1 < m)
    (cycle : 9 ^ period ≡ 1 [MOD m]) (factor : (4 * 9 ^ r - 1) % m = 0)
    (size : m < 2 * 3 ^ k - 1)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) :
    k % period ≠ r := by
  intro hk
  have hw := wheel k m period (by omega) cycle size hl hu
  rw [hk] at hw
  change Nat.gcd (4 * 9 ^ r - 1) m = 1 at hw
  rw [Nat.gcd_comm, Nat.gcd_rec, factor, Nat.gcd_zero_left] at hw
  omega

private lemma classes_mod_thirty (k : ℕ) (h : 12000 < k)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) (hp : (k + 1).Prime)
    (size : 2387 < 2 * 3 ^ k - 1) :
    k % 30 = 0 ∨ k % 30 = 12 := by
  have a := coprime_small hp (by decide : 0 < 30) (by omega)
  have b := wheel k 2387 30 (by decide) (by decide +kernel) size hl hu
  have c : (k % 30 + 1).Coprime 30 := by
    change Nat.gcd (k % 30 + 1) 30 = 1
    change Nat.gcd (k + 1) 30 = 1 at a
    rwa [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
  have table : ∀ r : Fin 30, (r.val + 1).Coprime 30 →
      (4 * 9 ^ r.val - 1).Coprime 2387 → r.val = 0 ∨ r.val = 12 := by decide +kernel
  exact table ⟨k % 30, Nat.mod_lt _ (by decide)⟩ c b

private theorem finiteField_sum_jacobi_monomials {F : Type*} [Field F] [Fintype F]
    (a b : ℕ) (h : a + b < Fintype.card F - 1) :
    (∑ x : F, x ^ a * (1 - x) ^ b) = 0 := by
  classical
  have expand (x : F) :
      x ^ a * (1 - x) ^ b = ∑ i ∈ range (b + 1),
        ((-1 : F) ^ i * (b.choose i : F)) * x ^ (a + i) := by
    rw [sub_eq_add_neg 1 x, add_comm (1 : F) (-x), add_pow, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [one_pow, mul_one, pow_add, neg_pow]
    ring
  simp_rw [expand]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one F _ ?_, mul_zero]
  exact lt_of_le_of_lt (Nat.add_le_add_left (by simpa using hi) a) h

private theorem sum_mul_sub_eq_middle_of_char_two {F R : Type*}
    [Field F] [Fintype F] [CommRing R] [CharP R 2]
    (f : F → R) (h2 : (2 : F) ≠ 0) :
    (∑ x : F, f x * f (1 - x)) = (f (2⁻¹)) ^ 2 := by
  classical
  have hi : 1 - (2 : F)⁻¹ = (2 : F)⁻¹ := by
    apply (mul_left_cancel₀ h2)
    field_simp
    ring
  have hfix (x : F) : 1 - x = x → x = (2 : F)⁻¹ := by
    intro h
    apply (mul_left_cancel₀ h2)
    rw [mul_inv_cancel₀ h2]
    linear_combination -h
  rw [← sum_erase_add _ _ (mem_univ ((2 : F)⁻¹)), hi, ← pow_two]
  suffices (∑ x ∈ (univ : Finset F).erase ((2 : F)⁻¹), f x * f (1 - x)) = 0 by
    rw [this, zero_add]
  apply sum_involution (fun x _ => 1 - x)
  · intro x hx
    rw [sub_sub_cancel, mul_comm (f (1 - x)), ← two_mul]
    simp [show (2 : R) = 0 from CharP.cast_eq_zero R 2]
  · intro x hx _ h
    exact (mem_erase.mp hx).1 (hfix x h)
  · intro x hx
    exact sub_sub_cancel 1 x
  · intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx ⊢
    intro h
    have he := congrArg (fun y : F => 1 - y) h
    exact hx (by simpa only [sub_sub_cancel, hi] using he)


/-- Lift the power map on a finite field to a character valued in the chosen roots. -/
private theorem lift_power_character {A F : Type*} [CommRing A] [IsDomain A]
    [Field F] [Fintype F] {p e : ℕ} [NeZero p]
    {z : A} {w : F} (hw : IsPrimitiveRoot w p) (hz : IsPrimitiveRoot z p)
    (ev : A →+* F) (hev : ev z = w)
    (he : 0 < e) (hcard : e * p = Fintype.card F - 1) :
    ∃ χ : MulChar F A,
      (∀ x, x ≠ 0 → ∃ i < p, χ x = z ^ i ∧ x ^ e = w ^ i) ∧
      (∀ x : F, ev (χ x) = x ^ e) := by
  classical
  have pw (x : F) (hx : x ≠ 0) : ∃ i < p, w ^ i = x ^ e := by
    apply hw.eq_pow_of_pow_eq_one
    rw [← pow_mul, hcard]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  let value (x : F) : A := if hx : x = 0 then 0 else z ^ (pw x hx).choose
  have ht (x : F) (hx : x ≠ 0) : ∃ i < p, value x = z ^ i ∧ x ^ e = w ^ i :=
    ⟨(pw x hx).choose, (pw x hx).choose_spec.1, by simp [value, hx],
      (pw x hx).choose_spec.2.symm⟩
  have hv (x : F) : ev (value x) = x ^ e := by
    by_cases hx : x = 0
    · simp [hx, value, he.ne']
    · obtain ⟨i, hi, hvalue, hpow⟩ := ht x hx
      rw [hvalue, map_pow, hev, hpow]
  have pow_inj {i j : ℕ} (hz : z ^ p = 1) (h : ev (z ^ i) = ev (z ^ j)) :
      z ^ i = z ^ j := by
    simp only [map_pow, hev] at h
    have he' : i % p = j % p := by
      rw [pow_eq_pow_mod i hw.pow_eq_one, pow_eq_pow_mod j hw.pow_eq_one] at h
      exact hw.pow_inj (Nat.mod_lt _ (NeZero.pos _)) (Nat.mod_lt _ (NeZero.pos _)) h
    rw [pow_eq_pow_mod i hz, pow_eq_pow_mod j hz, he']
  let χ : MulChar F A := {
    toFun := value
    map_one' := by
      obtain ⟨i, hi, hi', hi''⟩ := ht 1 one_ne_zero
      rw [hi', ← pow_zero z]
      exact pow_inj hz.pow_eq_one (by simp [hev, ← hi''])
    map_mul' := by
      intro x y
      by_cases hx : x = 0
      · simp [hx, value]
      by_cases hy : y = 0
      · simp [hy, value]
      obtain ⟨i, hi, hix, _⟩ := ht x hx
      obtain ⟨j, hj, hjy, _⟩ := ht y hy
      obtain ⟨l, hl, hlxy, _⟩ := ht (x * y) (mul_ne_zero hx hy)
      have h := hv (x * y)
      rw [mul_pow, ← hv x, ← hv y, hix, hjy, hlxy, ← map_mul, ← pow_add] at h
      rw [hlxy, hix, hjy, ← pow_add]
      exact pow_inj hz.pow_eq_one h
    map_nonunit' := by
      intro x hx
      have hh : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
      simp [hh, value]
    }
  exact ⟨χ, ht, hv⟩

private theorem jacobiSum_times_conjugate {F A K : Type*} [Field F] [Fintype F]
    [CommRing A] [Field K] (emb : A →+* K) (hinj : Function.Injective emb)
    (c : A →+* A) (hchar : ringChar K ≠ ringChar F)
    (χ ψ : MulChar F A) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1)
    (hcχ : χ.ringHomComp c = χ⁻¹) (hcψ : ψ.ringHomComp c = ψ⁻¹) :
    jacobiSum χ ψ * c (jacobiSum χ ψ) = (Fintype.card F : A) := by
  rw [← jacobiSum_ringHomComp, hcχ, hcψ]
  apply hinj
  simp only [map_mul, map_natCast, ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_inv]
  apply jacobiSum_mul_jacobiSum_inv hchar
  · exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ
  · exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hψ
  · rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχψ

/-- In characteristic two only the middle term of the binary Jacobi sum contributes. -/
private theorem jacobiSum_map_char_two {F A B : Type*} [Field F] [Fintype F]
    [CommRing A] [CommRing B] [CharP B 2]
    (ev : A →+* B) (χ : MulChar F A) (h2 : (2 : F) ≠ 0) :
    ev (jacobiSum χ χ) = (ev (χ (2⁻¹))) ^ 2 := by
  rw [← jacobiSum_ringHomComp]
  exact sum_mul_sub_eq_middle_of_char_two (χ.ringHomComp ev) h2

private theorem cyclotomic_evaluations_dvd {A : Type*} [CommRing A] [Nontrivial A]
    [Algebra ℤ A] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (pb : PowerBasis ℤ A) (hpb : minpoly ℤ pb.gen = cyclotomic p ℤ)
    {z : ZMod q} (hz : IsPrimitiveRoot z p) (y : A)
    (hy : ∀ g : A →ₐ[ℤ] ZMod q, IsPrimitiveRoot (g pb.gen) p → g y = 0) :
    (q : A) ∣ y := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨f, hdeg, hf⟩ := pb.exists_eq_aeval y
  have hdim : pb.dim = p - 1 := by
    rw [← pb.natDegree_minpoly, hpb, natDegree_cyclotomic, Nat.totient_prime hp]
  let mapped := f.map (Int.castRingHom (ZMod q))
  have hzero : mapped = 0 := by
    by_contra hnz
    have hs : (primitiveRoots p (ZMod q)).val ⊆ mapped.roots := by
      intro t ht
      have ht' : IsPrimitiveRoot t p := (mem_primitiveRoots hp.pos).mp ht
      have he : aeval t (minpoly ℤ pb.gen) = 0 := by
        rw [hpb, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        exact ht'.isRoot_cyclotomic hp.pos
      let g := pb.lift t he
      have hg : g pb.gen = t := pb.lift_gen t he
      have hgy : g y = 0 := hy g (hg.symm ▸ ht')
      rw [hf, pb.lift_aeval] at hgy
      exact (mem_roots hnz).mpr (by simpa [mapped, aeval_def, eval₂_eq_eval_map] using hgy)
    have hle := card_le_degree_of_subset_roots hs
    rw [hz.card_primitiveRoots, Nat.totient_prime hp] at hle
    exact (not_le_of_gt (hdim ▸ hdeg)) (hle.trans natDegree_map_le)
  have hdf : C (q : ℤ) ∣ f := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [mapped] using congrArg (fun P : (ZMod q)[X] => P.coeff i) hzero
  obtain ⟨g, hg⟩ := hdf
  refine ⟨aeval pb.gen g, ?_⟩
  rw [hf, hg, map_mul, aeval_C, map_natCast]

section Indices
variable {p : ℕ} [Fact p.Prime]

private theorem inverseIndex_pos {i : ℕ} (hi : 0 < i) (hip : i < p) : 0 < ((↑(i : ℕ) : ZMod p)⁻¹).val := by
  have hcast : (i : ZMod p) ≠ 0 := by
    have hval := ZMod.val_natCast_of_lt hip
    intro hz
    rw [hz, ZMod.val_zero] at hval
    omega
  exact Nat.pos_of_ne_zero fun hz => (inv_ne_zero hcast) ((ZMod.val_eq_zero _).mp hz)

private theorem inverseIndex_lt (i : ℕ) : ((↑(i : ℕ) : ZMod p)⁻¹).val < p := by
  exact ZMod.val_lt _

private theorem inverseIndex_invol {i : ℕ} (hip : i < p) :
    ((↑(((↑(i : ℕ) : ZMod p)⁻¹).val : ℕ) : ZMod p)⁻¹).val = i := by
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hip]

private theorem inverseIndex_compl {i : ℕ} (hi : 0 < i) (hip : i < p) :
    ((↑(p - i : ℕ) : ZMod p)⁻¹).val = p - ((↑(i : ℕ) : ZMod p)⁻¹).val := by
  have hx : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
    rw [Nat.cast_sub hip.le, ZMod.natCast_self, zero_sub]
  have hnz : NeZero ((i : ZMod p)⁻¹) := ⟨by
    intro hz
    have he := inverseIndex_pos (p := p) hi hip
    simp [hz] at he⟩
  rw [hx, inv_neg, ZMod.val_neg_of_ne_zero]

private theorem inverseIndex_mul_mod {i : ℕ} (hi : 0 < i) (hip : i < p) :
    i * ((↑(i : ℕ) : ZMod p)⁻¹).val ≡ 1 [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hz : (i : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hip
    intro hz
    rw [hz, ZMod.val_zero] at h
    omega
  rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]

private theorem prod_Ico_primitiveRoot_sub {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {z : A} (hz : IsPrimitiveRoot z p) :
    (∏ i ∈ Ico 1 p, (3 - z ^ i)) = ∑ i ∈ range p, (3 : A) ^ i := by
  have hp : p.Prime := Fact.out
  have he := X_pow_sub_C_eq_prod hz hp.pos (one_pow p)
  rw [C_1] at he
  have hev := congrArg (Polynomial.eval (3 : A)) he
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C, mul_one] at hev
  have hm := prod_range_mul_prod_Ico (f := fun i => 3 - z ^ i) hp.one_lt.le
  rw [prod_range_one, pow_zero] at hm
  rw [← hm, ← geom_sum_mul] at hev
  exact mul_left_cancel₀ (show (3 - 1 : A) ≠ 0 by norm_num) (hev.symm.trans (mul_comm _ _))

end Indices

private theorem conj_pow_of_mul_eq_one {A : Type*} [CommRing A] [IsDomain A]
    {z : A} {p : ℕ} [Fact p.Prime] (hz : IsPrimitiveRoot z p) (c : A →+* A)
    (hc : c z * z = 1) {i : ℕ} (hi : i ≤ p) :
    c (z ^ i) = z ^ (p - i) := by
  have hp : p.Prime := Fact.out
  apply mul_right_cancel₀ (pow_ne_zero i (hz.ne_zero hp.ne_zero))
  rw [← pow_add, Nat.sub_add_cancel hi, hz.pow_eq_one, map_pow, ← mul_pow, hc, one_pow]

private theorem prod_half_times_conj {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {z : A} {p : ℕ} [Fact p.Prime] (hz : IsPrimitiveRoot z p) (hodd : Odd p)
    (c : A →+* A) (hc : c z * z = 1) :
    let S := (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p)
    let P := ∏ i ∈ S, (3 - z ^ i)
    P * c P = ∑ i ∈ range p, (3 : A) ^ i := by
  intro S P
  have hs : S ⊆ Ico 1 p := filter_subset _ _
  have phase (i : ℕ) (hi : i ∈ Ico 1 p) :
      p - i ∈ Ico 1 p ∧ (p - i ∈ S ↔ i ∉ S) := by
    have hi' := mem_Ico.mp hi
    have hs' := inverseIndex_pos (p := p) (by omega : 0 < i) hi'.2
    have hl' := inverseIndex_lt (p := p) i
    refine ⟨mem_Ico.mpr (by omega), ?_⟩
    have ho := Nat.odd_iff.mp hodd
    simp only [S, mem_filter, hi, true_and, mem_Ico]
    rw [inverseIndex_compl (by omega : 0 < i) hi'.2]
    omega
  have he : c P = ∏ j ∈ (Ico 1 p) \ S, (3 - z ^ j) := by
    simp only [P, map_prod, map_sub, map_ofNat]
    refine prod_bij' (fun i _ => p - i) (fun i _ => p - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h := phase i (hs hi)
      exact mem_sdiff.mpr ⟨h.1, fun h' => h.2.mp h' hi⟩
    · intro j hj
      exact (phase j (mem_sdiff.mp hj).1).2.mpr (mem_sdiff.mp hj).2
    · intro i hi
      have h := mem_Ico.mp (hs hi)
      omega
    · intro j hj
      have h := mem_Ico.mp (mem_sdiff.mp hj).1
      omega
    · intro i hi
      rw [conj_pow_of_mul_eq_one hz c hc (mem_Ico.mp (hs hi)).2.le]
  rw [he]
  change (∏ i ∈ S, (3 - z ^ i)) * (∏ j ∈ (Ico 1 p) \ S, (3 - z ^ j)) = _
  rw [mul_comm, prod_sdiff hs, prod_Ico_primitiveRoot_sub hz]

/-- The binary Jacobi sum is divisible by the factors with lower-half inverse index. -/
private theorem jacobiSum_factor_of_prime_repunit {A : Type*}
    [CommRing A] [IsDomain A] [CharZero A] [Algebra ℤ A]
    {p q e : ℕ} [Fact p.Prime] [Fact q.Prime] (hodd : Odd p)
    (hq : (q : A) = ∑ i ∈ range p, (3 : A) ^ i)
    (pb : PowerBasis ℤ A) (hpb : minpoly ℤ pb.gen = cyclotomic p ℤ)
    (hz : IsPrimitiveRoot pb.gen p) (hw : IsPrimitiveRoot (3 : ZMod q) p)
    (c : A →+* A) (hc : c pb.gen * pb.gen = 1)
    (he : 0 < e) (heq : e * p = q - 1)
    (χ : MulChar (ZMod q) A)
    (hχ : ∀ x, x ≠ 0 → ∃ i < p, χ x = pb.gen ^ i ∧ x ^ e = (3 : ZMod q) ^ i) :
    (∏ i ∈ (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p), (3 - pb.gen ^ i))
      ∣ jacobiSum χ χ := by
  classical
  let z := pb.gen
  let w : ZMod q := 3
  let S := (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p)
  let P := ∏ i ∈ S, (3 - z ^ i)
  let J := jacobiSum χ χ
  have hnorm : P * c P = (q : A) := (prod_half_times_conj hz hodd c hc).trans hq.symm
  have hdiv : (q : A) ∣ J * c P := by
    apply cyclotomic_evaluations_dvd pb hpb hw
    intro g hg
    obtain ⟨t, ht, hgt⟩ := hw.eq_pow_of_pow_eq_one hg.pow_eq_one
    have ht0 : 0 < t := by
      by_contra! h0
      have h := hg.ne_one ((Fact.out : p.Prime).one_lt)
      exact h (by simpa [show t = 0 by omega] using hgt.symm)
    by_cases hsmall : 2 * t < p
    · have evPower (a : ZMod q) : g (χ a) = a ^ (e * t) := by
        rcases eq_or_ne a 0 with rfl | hne
        · rw [MulChar.map_zero, _root_.map_zero, zero_pow (mul_ne_zero he.ne' ht0.ne')]
        obtain ⟨i, hi, hzi, hwi⟩ := hχ a hne
        rw [hzi, map_pow, ← hgt, pow_right_comm, ← hwi, ← pow_mul]
      have hsJ : g J = 0 := by
        dsimp [J]
        simp only [jacobiSum, map_sum, map_mul, evPower]
        apply finiteField_sum_jacobi_monomials
        rw [ZMod.card, ← heq, ← Nat.mul_add]
        apply Nat.mul_lt_mul_of_pos_left (by omega) he
      rw [map_mul, hsJ, zero_mul]
    · have hodd' := Nat.odd_iff.mp hodd
      let u := p - t
      have hu0 : 0 < u := by dsimp [u]; omega
      have hu : u < p := by dsimp [u]; omega
      have husmall : 2 * u < p := by dsimp [u]; omega
      let i := ((↑(u : ℕ) : ZMod p)⁻¹).val
      have hi0 : 1 ≤ i := inverseIndex_pos hu0 hu
      have hi : i < p := inverseIndex_lt _
      have hmem : i ∈ S := by
        simp only [S, mem_filter, mem_Ico, hi0, hi, true_and]
        rw [inverseIndex_invol hu]
        exact husmall
      have hpfi : t * (p - i) ≡ 1 [MOD p] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (inverseIndex_mul_mod hu0 hu)
        change ((u * i : ℕ) : ZMod p) = (1 : ℕ) at hcast
        rw [Nat.cast_mul, Nat.cast_one, Nat.cast_sub ht.le, ZMod.natCast_self, zero_sub] at hcast
        rw [Nat.cast_mul, Nat.cast_one, Nat.cast_sub hi.le, ZMod.natCast_self, zero_sub]
        linear_combination hcast
      have hfact : g (c (3 - z ^ i)) = 0 := by
        rw [map_sub, map_ofNat, conj_pow_of_mul_eq_one hz c hc hi.le, map_sub,
          map_ofNat, map_pow, ← hgt, ← pow_mul]
        have hpow : w ^ (t * (p - i)) = w := by
          rw [pow_eq_pow_mod _ hw.pow_eq_one, show (t * (p - i)) % p = 1 % p from hpfi,
            Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, pow_one]
        exact sub_eq_zero.mpr hpow.symm
      have hzP : g (c P) = 0 := by
        simp only [P, map_prod]
        exact prod_eq_zero hmem hfact
      rw [map_mul, hzP, mul_zero]
  obtain ⟨u, hu⟩ := hdiv
  have hcP : c P ≠ 0 := by
    intro hcP
    have hqnz : (q : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    exact hqnz (by rw [← hnorm, hcP, mul_zero])
  refine ⟨u, ?_⟩
  change J = P * u
  apply mul_right_cancel₀ hcP
  rw [hu, ← hnorm]
  ring

private theorem repunit_power_character_properties {A : Type*}
    [CommRing A] [IsDomain A] {p q e : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : 2 < p) (he : 0 < e) (heq : e * p = q - 1)
    {z : A} {w : ZMod q} (hz : IsPrimitiveRoot z p)
    (c : A →+* A) (hc : c z * z = 1)
    (ev : A →+* ZMod q) (χ : MulChar (ZMod q) A)
    (hχ : ∀ x, x ≠ 0 → ∃ i < p, χ x = z ^ i ∧ x ^ e = w ^ i)
    (heval : ∀ x, ev (χ x) = x ^ e) :
    χ ^ p = 1 ∧ χ ≠ 1 ∧ χ * χ ≠ 1 ∧ χ.ringHomComp c = χ⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpow : χ ^ p = 1 := by
    ext x
    obtain ⟨i, _, hi, _⟩ := hχ x x.ne_zero
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hi, pow_right_comm, hz.pow_eq_one, one_pow]
  have hne : χ ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
    have hroot : ((u : ZMod q) ^ e) = 1 := by
      rw [← heval u, h, MulChar.one_apply_coe, map_one]
    have hpw : u ^ e = 1 := Units.ext (by simpa using hroot)
    have hd := orderOf_dvd_of_pow_eq_one hpw
    rw [hu, ← heq] at hd
    have hle := Nat.le_of_dvd he hd
    have ht : e < e * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt he
    omega
  have hord : orderOf χ = p := orderOf_eq_prime hpow hne
  have hne2 : χ * χ ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (by rw [pow_two, h] : χ ^ 2 = 1)
    rw [hord] at hd
    exact hp2.not_ge (Nat.le_of_dvd (by decide) hd)
  refine ⟨hpow, hne, hne2, ?_⟩
  ext x
  rw [MulChar.ringHomComp_apply, MulChar.inv_apply, Ring.inverse_unit]
  obtain ⟨i, _, hi, _⟩ := hχ x x.ne_zero
  have hx : c (χ x) * χ x = 1 := by rw [hi, map_pow, ← mul_pow, hc, one_pow]
  have hpow' : χ x * χ (↑x⁻¹) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  apply mul_right_cancel₀ (show χ x ≠ 0 from fun hn => by rw [hn, mul_zero] at hx; exact zero_ne_one hx)
  rw [hx, mul_comm, hpow']


private theorem cyclotomic_integer_structure {p : ℕ} [Fact p.Prime] :
    ∃ pb : PowerBasis ℤ (𝓞 (CyclotomicField p ℚ)),
      minpoly ℤ pb.gen = cyclotomic p ℤ ∧ IsPrimitiveRoot pb.gen p := by
  let K := CyclotomicField p ℚ
  have hp : p.Prime := Fact.out
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let : IsCyclotomicExtension {p ^ 1} ℚ K := by simpa using
    (inferInstance : IsCyclotomicExtension {p} ℚ K)
  let z := IsCyclotomicExtension.zeta p ℚ K
  have hz : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p ℚ K
  let hz' : IsPrimitiveRoot z (p ^ 1) := by simpa using hz
  let pb := hz'.integralPowerBasisOfPrimePow
  have hpb : pb.gen = hz.toInteger := by simp [pb]
  refine ⟨pb, ?_, ?_⟩
  · rw [hpb, ← minpoly.algebraMap_eq (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective),
      show algebraMap (𝓞 K) K hz.toInteger = z from rfl]
    exact (cyclotomic_eq_minpoly hz hp.pos).symm
  · rw [hpb]
    exact hz.toInteger_isPrimitiveRoot


private theorem complex_conj_mul_primitive_root {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {z : 𝓞 K} {p : ℕ} (hp : p ≠ 0) (hz : IsPrimitiveRoot z p) :
    IsCMField.ringOfIntegersComplexConj K z * z = 1 := by
  let f : K →+* ℂ := Classical.choice inferInstance
  let g : 𝓞 K →+* ℂ := f.comp (algebraMap (𝓞 K) K)
  have hg : Function.Injective g := f.injective.comp RingOfIntegers.coe_injective
  apply hg
  rw [map_mul, map_one]
  change f ((IsCMField.complexConj K) (algebraMap (𝓞 K) K z)) * g z = 1
  rw [IsCMField.complexEmbedding_complexConj]
  change (starRingEnd ℂ) (g z) * g z = 1
  rw [Complex.conj_mul']
  have he : g z ^ p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  rw [Complex.norm_eq_one_of_pow_eq_one he hp, Complex.ofReal_one, one_pow]

private theorem ternary_repunit_arithmetic {p : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hprime : ((3 ^ p - 1) / 2).Prime) :
    let q := (3 ^ p - 1) / 2
    let e := (q - 1) / p
    2 < q ∧ IsPrimitiveRoot (3 : ZMod q) p ∧ 0 < e ∧ e * p = q - 1 ∧
      q = ∑ i ∈ range p, (3 : ℕ) ^ i := by
  intro q e
  let : Fact q.Prime := ⟨hprime⟩
  have hx : (3 : ℕ) ^ 3 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hx
  have hq : 2 < q := by dsimp [q]; omega
  have hqpow : 2 * q + 1 = 3 ^ p := by
    obtain ⟨t, ht⟩ := (show Odd ((3 : ℕ) ^ p) from (by decide : Odd (3 : ℕ)).pow)
    dsimp [q]
    omega
  have hgeom := geom_sum_mul_add (2 : ℕ) p
  change (∑ i ∈ range p, 3 ^ i) * 2 + 1 = 3 ^ p at hgeom
  have hsum : q = ∑ i ∈ range p, (3 : ℕ) ^ i := by omega
  have h3pow : (3 : ZMod q) ^ p = 1 := by
    have ht := congrArg (fun n : ℕ => (n : ZMod q)) hqpow
    simpa using ht.symm
  have h3ne : (3 : ZMod q) ≠ 1 := by
    intro h
    have hdz : (2 : ZMod q) = 0 := by linear_combination h
    have hdn := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp hdz
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hdn)
  have hw : IsPrimitiveRoot (3 : ZMod q) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime h3pow h3ne)
  have h3nz := hw.ne_zero (Fact.out : p.Prime).ne_zero
  have hd : p ∣ q - 1 := hw.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one h3nz
  have he : e * p = q - 1 := Nat.div_mul_cancel hd
  exact ⟨hq, hw, Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at he; omega), he, hsum⟩



private theorem dual_unit_fst_pow {F : Type*} [CommRing F]
    (u : TrivSqZeroExt F F) (h : u.fst = 1) (n : ℕ) :
    (u ^ n).fst = 1 ∧ (u ^ n).snd = (n : F) * u.snd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine ⟨by simp [h, ih.1], ?_⟩
    simp only [TrivSqZeroExt.snd_mul, ih.1, ih.2, h, one_smul, MulOpposite.op_one, Nat.cast_succ,
      add_mul, one_mul]
    exact add_comm _ _

private theorem dual_cyclotomic_root {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    let F := ZMod p
    let u : TrivSqZeroExt F F := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1
    aeval u (cyclotomic p ℤ) = 0 := by
  intro F u
  have hu : u.fst = 1 := by simp [u]
  have hu' : u.snd = 1 := by simp [u]
  have hp : (p : F) = 0 := ZMod.natCast_self p
  simp only [cyclotomic_prime, map_sum, map_pow, aeval_X]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    simp only [(dual_unit_fst_pow u hu _).1, TrivSqZeroExt.fst_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one, hp]
  · rw [TrivSqZeroExt.snd_sum]
    simp only [(dual_unit_fst_pow u hu _).2, TrivSqZeroExt.snd_zero, hu', mul_one]
    have he := Finset.sum_range_id_mul_two p
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) he
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_sum] at hcast
    exact (mul_eq_zero.mp hcast).resolve_right (by
      intro ht
      have he := (ZMod.natCast_eq_zero_iff 2 p).mp ht
      have hp' : p.Prime := Fact.out
      have hp2 : p = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) he) hp'.two_le
      have ho := Nat.odd_iff.mp hodd
      omega)

private theorem primary_root_sign {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime]
    {z v : A} (hz : IsPrimitiveRoot z p) (hv : v ^ (2 * p) = 1)
    (ev : A →+* TrivSqZeroExt (ZMod p) (ZMod p))
    (he : (ev z).fst = 1) (he' : (ev z).snd = 1) (hvs : (ev v).snd = 0) :
    v = 1 ∨ v = -1 := by
  have hp : p.Prime := Fact.out
  have hvp : (v ^ 2) ^ p = 1 := by rwa [← pow_mul]
  obtain ⟨i, hi, h⟩ := hz.eq_pow_of_pow_eq_one hvp
  have h₂ := congrArg (fun x => (ev x).snd) h
  simp only [map_pow] at h₂
  rw [(dual_unit_fst_pow (ev z) he i).2, he', mul_one, pow_two, TrivSqZeroExt.snd_mul,
    hvs] at h₂
  simp only [smul_zero, zero_add] at h₂
  have hn : i = 0 := by
    have hx := congrArg ZMod.val h₂
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_zero] using hx
  rw [hn, pow_zero, pow_two, eq_comm, mul_self_eq_one_iff] at h
  exact h




private theorem unit_conjugate_eq_one_order {p : ℕ} [Fact p.Prime] (ho : Odd p)
    {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    {v : 𝓞 K} (hv : v * IsCMField.ringOfIntegersComplexConj K v = 1) :
    v ^ (2 * p) = 1 := by
  let u : (𝓞 K)ˣ := ⟨v, IsCMField.ringOfIntegersComplexConj K v, hv, by simpa [mul_comm] using hv⟩
  have hu : u ∈ NumberField.Units.torsion K := by
    apply (NumberField.Units.mem_torsion K).mpr
    intro w
    have he := congrArg (fun a : 𝓞 K => w (algebraMap (𝓞 K) K a)) hv
    simp only [map_mul, map_one] at he
    change w (algebraMap (𝓞 K) K v) * w (IsCMField.complexConj K (algebraMap (𝓞 K) K v)) = 1 at he
    rw [IsCMField.infinitePlace_complexConj] at he
    exact (mul_self_eq_one_iff.mp he).resolve_right (by
      have h : 0 ≤ w (algebraMap (𝓞 K) K v) := by
        rw [← InfinitePlace.norm_embedding_eq]
        exact norm_nonneg _
      intro hz
      rw [hz] at h
      norm_num at h)
  let uₜ : NumberField.Units.torsion K := ⟨u, hu⟩
  have hcard : Nat.card (NumberField.Units.torsion K) = 2 * p := by
    change NumberField.Units.torsionOrder K = 2 * p
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p), if_neg (Nat.not_even_iff_odd.mpr ho)]
  have he := orderOf_dvd_natCard uₜ
  rw [hcard, orderOf_dvd_iff_pow_eq_one] at he
  exact congrArg (fun a : NumberField.Units.torsion K => (a.1 : 𝓞 K)) he



private theorem normalized_factor_dual_value {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (ho : Odd p) (z : A) (g : A →+* TrivSqZeroExt (ZMod p) (ZMod p))
    (hg : (g z).fst = 1) (hg' : (g z).snd = 1) (i : ℕ) :
    g ((3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2)) = 2 := by
  let h := (p + 1) / 2
  let F := ZMod p
  have h2 : 2 * h = p + 1 := by dsimp [h]; have := Nat.odd_iff.mp ho; omega
  have hh : (2 : F) * (h : F) = 1 := by
    have hb := congrArg (fun n : ℕ => (n : ZMod p)) h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at hb
    exact hb
  have hpow := dual_unit_fst_pow (g z) hg i
  have hpow₂ := dual_unit_fst_pow (g z ^ i) hpow.1 h
  simp only [map_mul, map_sub, map_ofNat, map_pow]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, hpow.1, hpow₂.1]
    change (3 - 1 : F) * 1 = 2
    ring
  · rw [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, hpow.1,
      hpow.2, hg', hpow₂.1, hpow₂.2, hpow.2, hg']
    change (3 - 1 : F) * ((h : F) * ((i : F) * 1)) + (0 - (i : F) * 1) * 1 = 0
    linear_combination ((i : F)) * hh

private theorem jacobiSum_eq_signed_normalized_product {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {p q e : ℕ} [Fact p.Prime] [Fact q.Prime] [IsCyclotomicExtension {p} ℚ K]
    (hp2 : 2 < p) (hodd : Odd p)
    (hq : (q : 𝓞 K) = ∑ i ∈ range p, (3 : 𝓞 K) ^ i)
    (pb : PowerBasis ℤ (𝓞 K)) (hpb : minpoly ℤ pb.gen = cyclotomic p ℤ)
    (hz : IsPrimitiveRoot pb.gen p) (hw : IsPrimitiveRoot (3 : ZMod q) p)
    (he : 0 < e) (heq : e * p = q - 1)
    (ev : (𝓞 K) →+* ZMod q) (χ : MulChar (ZMod q) (𝓞 K))
    (hχ : ∀ x, x ≠ 0 → ∃ i < p, χ x = pb.gen ^ i ∧ x ^ e = (3 : ZMod q) ^ i)
    (heval : ∀ x, ev (χ x) = x ^ e) :
    let M := ∏ i ∈ (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p),
      (3 - pb.gen ^ i) * (pb.gen ^ i) ^ ((p + 1) / 2)
    jacobiSum χ χ = M ∨ jacobiSum χ χ = -M := by
  classical
  intro M
  let A := 𝓞 K
  let z := pb.gen
  let f := algebraMap A K
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  have hp : p.Prime := Fact.out
  have hc : c z * z = 1 := complex_conj_mul_primitive_root hp.ne_zero hz
  let S := (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p)
  let P : A := ∏ i ∈ S, (3 - z ^ i)
  let J := jacobiSum χ χ
  obtain ⟨hχpow, hχ1, hχ2, hχconj⟩ :=
    repunit_power_character_properties hp2 he heq hz c hc ev χ hχ heval
  have hJnorm : J * c J = (q : A) := by
    have hrc : ringChar K ≠ ringChar (ZMod q) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
      exact (Fact.out : q.Prime).ne_zero.symm
    simpa only [J, ZMod.card] using
      jacobiSum_times_conjugate f RingOfIntegers.coe_injective c hrc χ χ hχ1 hχ1 hχ2 hχconj hχconj
  have hPnorm : P * c P = (q : A) := (prod_half_times_conj hz hodd c hc).trans hq.symm
  obtain ⟨u, hu⟩ := jacobiSum_factor_of_prime_repunit hodd hq pb hpb hz hw c hc he heq χ hχ
  have hu' : J = P * u := hu
  let G : A := ∏ i ∈ S, (z ^ i) ^ ((p + 1) / 2)
  have hM : M = P * G := prod_mul_distrib
  have hG : G * c G = 1 := by
    simp only [G, map_prod, ← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    rw [map_pow, ← mul_pow, map_pow, ← mul_pow, mul_comm z _, hc, one_pow, one_pow]
  let v := c G * u
  have hv : J = M * v := by
    rw [hu', hM, show v = c G * u from rfl, mul_assoc, ← mul_assoc G, hG, one_mul]
  have hvnorm : v * c v = 1 := by
    have hMnorm : M * c M = (q : A) := by
      rw [hM, map_mul, mul_mul_mul_comm, hPnorm, hG, mul_one]
    have hcancel : (q : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    apply mul_left_cancel₀ hcancel
    calc
      _ = (M * c M) * (v * c v) := by rw [hMnorm]
      _ = (M * v) * (c M * c v) := mul_mul_mul_comm _ _ _ _
      _ = J * c J := by rw [← c.map_mul M v, ← hv]
      _ = (q : A) * 1 := hJnorm.trans (mul_one _).symm
  have hvpow : v ^ (2 * p) = 1 := unit_conjugate_eq_one_order hodd hvnorm
  let D := TrivSqZeroExt (ZMod p) (ZMod p)
  let d : D := 1 + DualNumber.eps
  have hd : aeval d (minpoly ℤ pb.gen) = 0 := by rw [hpb]; exact dual_cyclotomic_root hodd
  let g := (pb.lift d hd).toRingHom
  have hgd : g z = d := pb.lift_gen d hd
  have hgd₁ : (g z).fst = 1 := by
    rw [hgd]
    change (1 + DualNumber.eps : DualNumber (ZMod p)).fst = 1
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero]
  have hgd₂ : (g z).snd = 1 := by
    rw [hgd]
    change (1 + DualNumber.eps : DualNumber (ZMod p)).snd = 1
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add]
  have hgM : g M = (2 : D) ^ S.card := by
    change g (∏ i ∈ S, (3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2)) = _
    simp only [map_prod, normalized_factor_dual_value hodd z g hgd₁ hgd₂, prod_const]
  have hgJ : g J = -1 := by
    have hdiv : p ∣ Fintype.card (ZMod q) - 1 := by rw [ZMod.card, ← heq]; exact dvd_mul_left _ _
    obtain ⟨b, _, h⟩ := exists_jacobiSum_eq_neg_one_add hp2 hχpow hχpow hdiv hz
    have hd2 : (d - 1) ^ 2 = 0 := by
      rw [show d - 1 = DualNumber.eps from by dsimp [d]; ring, DualNumber.eps_pow_two]
    change g (jacobiSum χ χ) = -1
    rw [h, map_add, map_neg, map_one, map_mul, map_pow, map_sub, hgd, map_one, hd2,
      mul_zero, add_zero]
  have hv_snd : (g v).snd = 0 := by
    have h := congrArg (fun x => (g x).snd) hv
    rw [map_mul, hgJ, hgM] at h
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro ht
      exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp ht))
    have ht : ((2 : ZMod p) ^ S.card) * (g v).snd = 0 := by
      have htwoD : (2 : D) = TrivSqZeroExt.inl (2 : ZMod p) := rfl
      rw [htwoD, TrivSqZeroExt.inl_pow, DualNumber.snd_mul] at h
      have hnegD : (-1 : D).snd = 0 := by
        change (-(1 : DualNumber (ZMod p))).snd = 0
        rw [TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_one, neg_zero]
      simp only [hnegD, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, zero_mul, add_zero] at h
      exact h.symm
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ h2)
  change J = M ∨ J = -M
  rcases primary_root_sign hz hvpow g hgd₁ hgd₂ hv_snd with hv' | hv'
  · exact Or.inl (by rw [hv, hv', mul_one])
  · exact Or.inr (by rw [hv, hv', mul_neg_one])


private theorem conjugate_ratio_char_two {B : Type*} [Field B] [CharP B 2]
    {p : ℕ} (ho : Odd p) {a b : B} (hab : a * b = 1) (hap : a ^ p = 1) :
    let h := (p + 1) / 2
    (3 - a) * a ^ h = a ^ 2 * ((3 - b) * b ^ h) := by
  intro h
  have ht : (2 : B) = 0 := CharP.cast_eq_zero B 2
  have three : (3 : B) = 1 := by linear_combination ht
  have ha : a ≠ 0 := by intro hz; simp [hz] at hab
  apply mul_right_cancel₀ (pow_ne_zero h ha)
  rw [three]
  have hh : h + h = p + 1 := by dsimp [h]; have := Nat.odd_iff.mp ho; omega
  calc
    _ = (1 - a) * a := by rw [mul_assoc, ← pow_add, hh, pow_succ, hap, one_mul]
    _ = a ^ 2 * (1 - b) := by
      linear_combination (a - a ^ 2) * ht + a * hab
    _ = (a ^ 2 * ((1 - b) * b ^ h)) * a ^ h := by
      rw [mul_assoc, mul_assoc, ← mul_pow, mul_comm b a, hab, one_pow, mul_one]

private theorem normalized_product_ratio_char_two {A B : Type*}
    [CommRing A] [IsDomain A] [Field B] [CharP B 2] {p : ℕ} [Fact p.Prime]
    (ho : Odd p) {z : A} (hz : IsPrimitiveRoot z p)
    (c : A →+* A) (hc : c z * z = 1) (g : A →+* B) (S : Finset ℕ) :
    let M := ∏ i ∈ S, (3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2)
    g M = (g z) ^ (2 * ∑ i ∈ S, i) * g (c M) := by
  intro M
  simp only [M, map_prod]
  have hterm (i : ℕ) :
      g ((3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2)) =
        (g z) ^ (2 * i) * g (c ((3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2))) := by
    simp only [map_mul, map_sub, map_ofNat, map_pow]
    have hab : (g z) ^ i * (g (c z)) ^ i = 1 := by
      rw [← mul_pow, ← map_mul, mul_comm z _, hc, map_one, one_pow]
    have ha : ((g z) ^ i) ^ p = 1 := by
      rw [pow_right_comm, ← map_pow, hz.pow_eq_one, map_one, one_pow]
    rw [mul_comm 2 i, pow_mul]
    exact conjugate_ratio_char_two ho hab ha
  rw [Finset.prod_congr rfl (fun i _ => hterm i), prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum]

/-- The binary Jacobi sum determines the unique exponent for the base-two
character of a prime ternary repunit. The sum of inverse indices can be
computed with arithmetic modulo the length. -/
private theorem repunit_base_two_character_index {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hr : ((3 ^ p - 1) / 2).Prime) :
    let R := (3 ^ p - 1) / 2
    let B := ∑ i ∈ (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p), i
    ∃ j < p, (2 : ZMod R) ^ ((R - 1) / p) = 3 ^ j ∧ p ∣ 2 * j + B := by
  classical
  intro R B
  let : Fact R.Prime := ⟨hr⟩
  have hp : p.Prime := Fact.out
  have ho := hp.odd_of_ne_two hp2.ne'
  let E := (R - 1) / p
  obtain ⟨hr2, hw, hE, hreq, hsum⟩ := ternary_repunit_arithmetic hp2 hr
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let : NumberField K := CyclotomicField.instNumberField p ℚ
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, by simp, hp2⟩
  obtain ⟨pb, hpb, hz⟩ := cyclotomic_integer_structure (p := p)
  let A := 𝓞 K
  let z : A := pb.gen
  have hroot : aeval (3 : ZMod R) (minpoly ℤ pb.gen) = 0 := by
    rw [hpb, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hw.isRoot_cyclotomic hp.pos
  let ev := (pb.lift (3 : ZMod R) hroot).toRingHom
  have hev : ev z = 3 := pb.lift_gen _ _
  have hEcard : E * p = Fintype.card (ZMod R) - 1 := by rwa [ZMod.card]
  obtain ⟨χ, hχ, hevχ⟩ := lift_power_character hw hz ev hev hE hEcard
  have hq : (R : A) = ∑ i ∈ range p, (3 : A) ^ i := by
    exact_mod_cast hsum
  let S := (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p)
  let M : A := ∏ i ∈ S, (3 - z ^ i) * (z ^ i) ^ ((p + 1) / 2)
  let J := jacobiSum χ χ
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  have hc : c z * z = 1 := complex_conj_mul_primitive_root hp.ne_zero hz
  have hJ : J = M ∨ J = -M :=
    jacobiSum_eq_signed_normalized_product hp2 ho hq pb hpb hz hw hE hreq ev χ hχ hevχ
  have hR2 : (2 : ZMod R) ≠ 0 := by
    intro he
    exact hr2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 R).mp he))
  obtain ⟨j, hj, hjχ, hjpow⟩ := hχ (2 : ZMod R) hR2
  refine ⟨j, hj, hjpow, ?_⟩
  let F := AlgebraicClosure (ZMod 2)
  let : CharP F 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) F).injective 2
  let : NeZero (p : ZMod 2) := ⟨by
    intro he
    have hz := Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff p 2).mp he)
    have := Nat.odd_iff.mp ho
    omega⟩
  let : NeZero (p : F) := NeZero.nat_of_injective (algebraMap (ZMod 2) F).injective
  obtain ⟨w, hw'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F p
  have hroot₂ : aeval w (minpoly ℤ pb.gen) = 0 := by
    rw [hpb, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hw'.isRoot_cyclotomic hp.pos
  let g := (pb.lift w hroot₂).toRingHom
  have hg : g z = w := pb.lift_gen _ _
  have hneg (x : F) : -x = x := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -x * h2
  have hJg : g J = g M ∧ g (c J) = g (c M) := by
    rcases hJ with h | h
    · rw [h]
      exact ⟨rfl, rfl⟩
    · rw [h, map_neg, map_neg, map_neg, hneg, hneg]
      exact ⟨rfl, rfl⟩
  have hratio : g J = w ^ (2 * B) * g (c J) := by
    rw [hJg.1, hJg.2]
    have h := normalized_product_ratio_char_two ho hz c hc g S
    change g M = (g z) ^ (2 * B) * g (c M) at h
    rwa [hg] at h
  obtain ⟨_, _, _, hconjχ⟩ := repunit_power_character_properties hp2 hE hreq hz c hc ev χ hχ hevχ
  have hconjmid : c (χ ((2 : ZMod R)⁻¹)) = χ 2 := by
    have h := congrArg (fun η : MulChar (ZMod R) A => η ((2 : ZMod R)⁻¹)) hconjχ
    simpa only [MulChar.ringHomComp_apply, MulChar.inv_apply', inv_inv] using h
  have hval : g (χ 2) = w ^ j := by rw [hjχ, map_pow, hg]
  have hval₂ : (g (χ 2)) ^ 2 = w ^ (2 * j) := by rw [hval, ← pow_mul, mul_comm j 2]
  have hJconj : g (c J) = w ^ (2 * j) := by
    have h := jacobiSum_map_char_two (g.comp c) χ hR2
    change g (c J) = (g (c (χ ((2 : ZMod R)⁻¹)))) ^ 2 at h
    rwa [hconjmid, hval₂] at h
  have himul : g J * w ^ (2 * j) = 1 := by
    rw [jacobiSum_map_char_two g χ hR2, ← hval₂, ← mul_pow, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hR2, map_one, map_one, one_pow]
  rw [hratio, hJconj, ← pow_add, ← pow_add] at himul
  have hd := (hw'.pow_eq_one_iff_dvd _).mp himul
  have hd' : p ∣ 2 * (2 * j + B) := by
    convert hd using 1
    ring
  exact (hp.dvd_mul.mp hd').resolve_left (fun he => hp2.not_ge (Nat.le_of_dvd (by decide) he))

private theorem choose_pred_prime_mod {p : ℕ} [Fact p.Prime] :
    ∀ i < p, ((p - 1).choose i : ZMod p) = (-1) ^ i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hineq : i ≤ p - 1 := by omega
    have hp : p.Prime := Fact.out
    have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have he := ZMod.val_natCast_of_lt hi
      rw [hz, ZMod.val_zero] at he
      omega
    have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (p - 1) i)
    rw [Nat.cast_mul, Nat.cast_mul, ih (by omega)] at he
    have hsub : (((p - 1) - i : ℕ) : ZMod p) = -((i + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hineq, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [hsub] at he
    apply mul_right_cancel₀ hne
    rw [he, pow_succ]
    ring

private theorem fermatQuotient_two_eq_alternating {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (2 : ZMod p) * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) =
      ∑ i ∈ range (p - 1), ((-1 : ZMod p) ^ i) * ((i + 1 : ℕ) : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpc : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  let a (i : ℕ) := p.choose (i + 1) / p
  have hpa {i : ℕ} (hi : i < p - 1) : p * a i = p.choose (i + 1) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  have himt {i : ℕ} (hi : i < p - 1) :
      (a i : ZMod p) = (-1) ^ i * ((i + 1 : ℕ) : ZMod p)⁻¹ := by
    have hh := Nat.add_one_mul_choose_eq (p - 1) i
    rw [hpc, ← hpa hi] at hh
    have hcancel : a i * (i + 1) = (p - 1).choose i := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, ← hh]
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hcancel
    rw [Nat.cast_mul, choose_pred_prime_mod i (by omega)] at hcast
    have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hv := ZMod.val_natCast_of_lt (by omega : i + 1 < p)
      rw [hz, ZMod.val_zero] at hv
      omega
    exact (eq_mul_inv_iff_mul_eq₀ hne).mpr hcast
  have hmid : (∑ i ∈ range (p - 1), p.choose (i + 1)) = 2 * (2 ^ (p - 1) - 1) := by
    have hsum := Nat.sum_range_choose p
    rw [sum_range_succ, Nat.choose_self] at hsum
    have hprior := sum_range_succ' (fun i => p.choose i) (p - 1)
    rw [hpc, Nat.choose_zero_right] at hprior
    have hpow : (2 : ℕ) ^ p = 2 ^ (p - 1) * 2 := by
      conv_lhs => rw [← hpc, pow_succ]
    have hge := Nat.one_le_pow (p - 1) 2 (by decide)
    omega
  have hsum : p * (∑ i ∈ range (p - 1), a i) = 2 * (2 ^ (p - 1) - 1) := by
    rw [mul_sum, ← hmid]
    apply sum_congr rfl
    exact fun i hi => hpa (mem_range.mp hi)
  have h2D : p ∣ 2 ^ (p - 1) - 1 := by
    have hd : p ∣ 2 * (2 ^ (p - 1) - 1) := hsum ▸ dvd_mul_right _ _
    exact (hp.dvd_mul.mp hd).resolve_left (fun he => hp2.not_ge (Nat.le_of_dvd (by decide) he))
  have hcalc : (∑ i ∈ range (p - 1), a i) = 2 * ((2 ^ (p - 1) - 1) / p) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hsum, mul_left_comm, Nat.mul_div_cancel' h2D]
  rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul, ← hcalc, Nat.cast_sum]
  exact sum_congr rfl (fun i hi => himt (mem_range.mp hi))

private theorem sum_range_even_odd {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

private theorem alternating_eq_neg_half_harmonic {p : ℕ} [Fact p.Prime] (ho : Odd p) (hp2 : 2 < p) :
    (∑ i ∈ range (p - 1), ((-1 : ZMod p) ^ i) * ((i + 1 : ℕ) : ZMod p)⁻¹) =
      - ∑ j ∈ range (p / 2), ((j + 1 : ℕ) : ZMod p)⁻¹ := by
  let H := p / 2
  let od (j : ℕ) := (((2 * j + 1 : ℕ) : ZMod p))⁻¹
  let ev (j : ℕ) := (((2 * j + 2 : ℕ) : ZMod p))⁻¹
  have hp := Nat.odd_iff.mp ho
  have hH : 2 * H + 1 = p := by dsimp [H]; omega
  have href : (∑ j ∈ range H, od j) = -∑ j ∈ range H, ev j := by
    rw [← sum_range_reflect od H, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have ha : (2 * (H - 1 - j) + 1) + (2 * j + 2) = p := by omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) ha
    rw [Nat.cast_add, ZMod.natCast_self, ← eq_neg_iff_add_eq_zero] at hcast
    dsimp [od, ev]
    rw [hcast, inv_neg]
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have ht (j : ℕ) : ((2 : ZMod p) * ev j) = ((j + 1 : ℕ) : ZMod p)⁻¹ := by
    have hh : (2 * j + 2) = 2 * (j + 1) := by omega
    dsimp [ev]
    rw [hh, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ h2, mul_one]
  have hsplit : (∑ i ∈ range (p - 1), ((-1 : ZMod p) ^ i) * ((i + 1 : ℕ) : ZMod p)⁻¹) =
      ∑ j ∈ range H, (od j - ev j) := by
    rw [show p - 1 = 2 * H by omega, sum_range_even_odd]
    apply sum_congr rfl
    intro j _
    have hsgn : (-1 : ZMod p) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [hsgn, pow_succ, hsgn, one_mul, one_mul, neg_one_mul, sub_eq_add_neg]
  rw [hsplit, sum_sub_distrib, href]
  change - (∑ j ∈ range H, ev j) - ∑ j ∈ range H, ev j =
    - ∑ j ∈ range H, ((j + 1 : ℕ) : ZMod p)⁻¹
  simp_rw [← ht, ← mul_sum]
  ring

private theorem cast_inverse_indices_sum {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ((∑ i ∈ (Ico 1 p).filter (fun k => 2 * ((↑(k : ℕ) : ZMod p)⁻¹).val < p), i : ℕ) : ZMod p) =
      ∑ j ∈ range (p / 2), ((j + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [Nat.cast_sum]
  have ho := Nat.odd_iff.mp hodd
  refine sum_bij' (fun i _ => ((↑(i : ℕ) : ZMod p)⁻¹).val - 1) (fun j _ => ((↑(j + 1 : ℕ) : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hb⟩ := mem_filter.mp hi
    have hi' := mem_Ico.mp hi
    have h0 := inverseIndex_pos (by omega : 0 < i) hi'.2
    exact mem_range.mpr (by omega)
  · intro j hj
    have hj' := mem_range.mp hj
    have hjp : j + 1 < p := by omega
    have hi := inverseIndex_pos (by omega : 0 < j + 1) hjp
    have hip := inverseIndex_lt (p := p) (j + 1)
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), by rw [inverseIndex_invol hjp]; omega⟩
  · intro i hi
    have hi' := mem_Ico.mp (mem_filter.mp hi).1
    have h0 := inverseIndex_pos (by omega : 0 < i) hi'.2
    rw [Nat.sub_add_cancel h0, inverseIndex_invol hi'.2]
  · intro j hj
    have hj' := mem_range.mp hj
    rw [inverseIndex_invol (by omega : j + 1 < p), Nat.add_sub_cancel]
  · intro i hi
    have hi' := mem_Ico.mp (mem_filter.mp hi).1
    have h0 := inverseIndex_pos (by omega : 0 < i) hi'.2
    rw [Nat.sub_add_cancel h0]
    rw [ZMod.natCast_zmod_val, inv_inv]

/-- The ordinary base-two Fermat quotient of the length selects the
base-two character value of a prime ternary repunit. -/
theorem repunit_base_two_fermat_quotient {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hr : ((3 ^ p - 1) / 2).Prime) :
    let R := (3 ^ p - 1) / 2
    (2 : ZMod R) ^ ((R - 1) / p) = 3 ^ ((((2 : ℕ) ^ (p - 1) - 1) / p) % p) := by
  intro R
  let B := ∑ i ∈ (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p), i
  let Q := ((2 : ℕ) ^ (p - 1) - 1) / p
  have hp : p.Prime := Fact.out
  have ho := hp.odd_of_ne_two hp2.ne'
  obtain ⟨j, hj, hv, hd⟩ := repunit_base_two_character_index hp2 hr
  have hsum : (2 : ZMod p) * (Q : ZMod p) = -(B : ZMod p) := by
    change (2 : ZMod p) * (Q : ZMod p) = -(
      (∑ i ∈ (Ico 1 p).filter (fun i => 2 * ((↑(i : ℕ) : ZMod p)⁻¹).val < p), i : ℕ) : ZMod p)
    rw [cast_inverse_indices_sum ho, ← alternating_eq_neg_half_harmonic ho hp2]
    exact fermatQuotient_two_eq_alternating hp2
  have hc : (2 : ZMod p) * (j : ZMod p) + (B : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2 * j + B) p).mpr hd
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
  have htwo : (2 : ZMod p) ≠ 0 := fun he =>
    hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  have hjq : (j : ZMod p) = (Q : ZMod p) := by
    apply mul_left_cancel₀ htwo
    linear_combination hc - hsum
  have hjmod : j = Q % p := by
    have he := congrArg ZMod.val hjq
    simpa only [ZMod.val_natCast_of_lt hj, ZMod.val_natCast] using he
  change (2 : ZMod R) ^ ((R - 1) / p) = 3 ^ (Q % p)
  rwa [← hjmod]

private lemma twice_repunit (p : ℕ) : 2 * ((3 ^ p - 1) / 2) + 1 = 3 ^ p := by
  obtain ⟨t, ht⟩ := (show Odd ((3 : ℕ) ^ p) from (by decide : Odd (3 : ℕ)).pow)
  omega

private lemma repunit_factor_primitive {p m : ℕ} (hp : p.Prime) (hm : 2 < m)
    (hd : m ∣ (3 ^ p - 1) / 2) : IsPrimitiveRoot (3 : ZMod m) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow := congrArg (fun n : ℕ => (n : ZMod m)) (twice_repunit p)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime
  · simpa [hr] using hpow.symm
  · intro he
    have hzero : (2 : ZMod m) = 0 := by linear_combination he
    exact hm.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod m) m 2).mp hzero))

private lemma repunit_character_value_dvd (k a : ℕ) (hk : 1 ≤ k)
    (hp : (k + 1).Prime) (hr : ((3 ^ (k + 1) - 1) / 2).Prime)
    (ha : 0 < a) (hsmall : a < (3 ^ (k + 1) - 1) / 2) :
    let R := (3 ^ (k + 1) - 1) / 2
    ((a : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k := by
  intro R
  let : Fact R.Prime := ⟨hr⟩
  have hx : 3 ≤ (3 : ℕ) ^ k := Nat.le_self_pow (by omega : k ≠ 0) 3
  have hrep : 2 * R + 1 = (3 : ℕ) ^ (k + 1) := twice_repunit _
  have hbound : 3 ^ k < R := by rw [pow_succ] at hrep; omega
  have hord := repunit_factor_primitive hp (by omega : 2 < R) (dvd_refl R)
  have h3nz : (3 : ZMod R) ≠ 0 := by
    intro h
    have hz := hord.pow_eq_one
    simp [h] at hz
  have hdiv : k + 1 ∣ R - 1 := hord.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one h3nz
  have hanz : (a : ZMod R) ≠ 0 := fun he =>
    hsmall.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have hroot : ((a : ZMod R) ^ ((R - 1) / (k + 1))) ^ (k + 1) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdiv, ZMod.pow_card_sub_one_eq_one hanz]
  obtain ⟨i, hi, he⟩ := hord.eq_pow_of_pow_eq_one hroot
  have hik : i ≤ k := by omega
  have hiR := (Nat.pow_le_pow_right (by decide : 0 < 3) hik).trans_lt hbound
  rw [← he, ← Nat.cast_ofNat (R := ZMod R) (n := 3), ← Nat.cast_pow,
    ZMod.val_natCast_of_lt hiR]
  exact pow_dvd_pow 3 hik

/-- A global power of three must have the same index at every factor of R. -/
private lemma incompatible_factor_indices {p q r a E i j : ℕ}
    (hp : p.Prime) (hq : 2 < q) (hr : 2 < r)
    (hqR : q ∣ (3 ^ p - 1) / 2) (hrR : r ∣ (3 ^ p - 1) / 2)
    (hi : i < p) (hj : j < p) (hne : i ≠ j)
    (hqi : a ^ E ≡ 3 ^ i [MOD q]) (hrj : a ^ E ≡ 3 ^ j [MOD r]) :
    ¬ (a ^ E % ((3 ^ p - 1) / 2)) ∣ 3 ^ (p - 1) := by
  intro hd
  obtain ⟨t, ht, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have htp : t < p := by have := hp.pos; omega
  have hglobal : a ^ E ≡ 3 ^ t [MOD (3 ^ p - 1) / 2] := by
    change a ^ E % _ = 3 ^ t % _
    rw [← he, Nat.mod_mod]
  have index {m n : ℕ} (hm : 2 < m) (hd : m ∣ (3 ^ p - 1) / 2) (hn : n < p)
      (hlocal : a ^ E ≡ 3 ^ n [MOD m]) : n = t := by
    apply (repunit_factor_primitive hp hm hd).pow_inj hn htp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hlocal.symm.trans (hglobal.of_dvd hd))
  exact hne ((index hq hqR hi hqi).trans (index hr hrR hj hrj).symm)

private lemma character_at_factor {a m E e i : ℕ} (hcycle : (a : ZMod m) ^ (m - 1) = 1)
    (he : E % (m - 1) = e) (hvalue : (a : ZMod m) ^ e = 3 ^ i) :
    a ^ E ≡ 3 ^ i [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_eq_pow_mod E hcycle, he] using hvalue

/-- Each of the two local residues is a p-th root of unity. Their distinct
indices disprove the base-five divisibility in H2. -/
theorem repunit_base_five_obstruction_35352 :
    let p := 35353
    let R := (3 ^ p - 1) / 2
    ¬ (5 ^ ((R - 1) / p) % R) ∣ 3 ^ (p - 1) := by
  intro p R
  apply incompatible_factor_indices (p := p) (a := 5) (E := (R - 1) / p)
    (q := 353531) (r := 15272497) (i := 34225) (j := 18925)
  case hp => norm_num [p]
  case hqi =>
    exact character_at_factor (e := 34870) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  case hrj =>
    exact character_at_factor (e := 6044880) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  all_goals decide +kernel

/-- The two local indices disprove the base-two divisibility in H1. -/
theorem repunit_base_two_obstruction_52560 :
    let p := 52561
    let R := (3 ^ p - 1) / 2
    ¬ (2 ^ ((R - 1) / p) % R) ∣ 3 ^ (p - 1) := by
  intro p R
  apply incompatible_factor_indices (p := p) (a := 2) (E := (R - 1) / p)
    (q := 630733) (r := 1156343) (i := 47273) (j := 2222)
  case hp => norm_num [p]
  case hqi =>
    exact character_at_factor (e := 153504) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  case hrj =>
    exact character_at_factor (e := 363748) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  all_goals decide +kernel

/-- Every length above 12001 listed in OEIS A028491 on 2026-12-02 has a
proper factor in one of its two neighbors. The proof works independently
of the primality status of the listed ternary repunits. -/
theorem listed_tail_neighbor_factors :
    let certificates : List (ℕ × ℕ) :=
      [(36913, 43), (43063, 47), (49681, 23), (57917, 7), (483611, 7),
       (877843, 17), (2215303, 131), (2704981, 3761), (3598867, 17),
       (7973131, 17), (8530117, 31)]
    ∀ v ∈ certificates, 1 < v.2 ∧ v.2 < 2 * 3 ^ (v.1 - 1) - 1 ∧
      (v.2 ∣ 2 * 3 ^ (v.1 - 1) - 1 ∨ v.2 ∣ 2 * 3 ^ (v.1 - 1) + 1) := by
  intro certificates
  have table : ∀ v ∈ certificates, 12001 < v.1 ∧ 1 < v.2 ∧ v.2 ≤ 3761 ∧
      3 ^ (v.2 - 1) ≡ 1 [MOD v.2] ∧
      (2 * 3 ^ ((v.1 - 1) % (v.2 - 1)) ≡ 1 [MOD v.2] ∨
       2 * 3 ^ ((v.1 - 1) % (v.2 - 1)) + 1 ≡ 0 [MOD v.2]) := by decide +kernel
  intro ⟨p, q⟩ hv
  obtain ⟨hp, hq, hqsize, cycle, side⟩ := table _ hv
  dsimp only at hp hq hqsize cycle side ⊢
  have low : (3 : ℕ) ^ 8 ≤ 3 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at low
  have h := (cycle.pow ((p - 1) / (q - 1))).mul_right (3 ^ ((p - 1) % (q - 1)))
  have hpow : 3 ^ (p - 1) ≡ 3 ^ ((p - 1) % (q - 1)) [MOD q] := by
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using h
  refine ⟨hq, by omega, ?_⟩
  rcases side with hl | hu
  · exact Or.inl ((Nat.modEq_iff_dvd' (by omega)).mp ((hpow.mul_left 2).trans hl).symm)
  · exact Or.inr (Nat.modEq_zero_iff_dvd.mp (((hpow.mul_left 2).add_right 1).trans hu))

private theorem fibonacci_le_binary_bound (n : ℕ) : Nat.fib (n + 2) ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.fib_add_two]
    have hmono := Nat.fib_le_fib_succ (n := n + 1)
    change Nat.fib (n + 1) ≤ Nat.fib (n + 2) at hmono
    change Nat.fib (n + 1) + Nat.fib (n + 2) ≤ 2 ^ n * 2
    omega

theorem short_lucas_lt_repunit {p : ℕ} (hp : 5 ≤ p) :
    0 < Nat.fib (p + 1) + Nat.fib (p - 1) ∧
    Nat.fib (p + 1) + Nat.fib (p - 1) < (3 ^ p - 1) / 2 := by
  have hpos : 0 < Nat.fib (p + 1) := Nat.fib_pos.mpr (by omega)
  have hmain := fibonacci_le_binary_bound (p - 1)
  rw [show p - 1 + 2 = p + 1 by omega] at hmain
  have hmono : Nat.fib (p - 1) ≤ Nat.fib (p + 1) := Nat.fib_mono (by omega)
  have hsum : Nat.fib (p + 1) + Nat.fib (p - 1) ≤ 2 ^ p := by
    have he : 2 ^ p = 2 ^ (p - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have hpow (n : ℕ) (hn : 3 ≤ n) : 2 * 2 ^ n + 3 ≤ 3 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      simp only [pow_succ]
      omega
  have hbound := hpow p (by omega)
  exact ⟨by omega, by omega⟩

/-- The Lucas number at the prime length gives a short proper-factor test. -/
theorem prime_repunit_coprime_short_lucas {p : ℕ} (hp : 5 ≤ p)
    (hprime : ((3 ^ p - 1) / 2).Prime) :
    ((3 ^ p - 1) / 2).Coprime (Nat.fib (p + 1) + Nat.fib (p - 1)) := by
  obtain ⟨hpos, hlt⟩ := short_lucas_lt_repunit hp
  exact hprime.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd))

private theorem repunit_dvd_of_odd_power_congruence {p q : ℕ} (hq : Odd q)
    (hpow : (3 : ZMod q) ^ p = 1) :
    q ∣ (3 ^ p - 1) / 2 := by
  have hpos : 1 ≤ (3 : ℕ) ^ p := Nat.one_le_pow p 3 (by decide)
  have hmod : (3 : ℕ) ^ p ≡ 1 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hpow)
  have hdiv : q ∣ (3 : ℕ) ^ p - 1 := (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  have hodd : (3 ^ p : ℕ) % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow)
  have he : 2 * ((3 ^ p - 1) / 2) = (3 : ℕ) ^ p - 1 := by omega
  exact (Nat.coprime_two_right.mpr hq).dvd_of_dvd_mul_left (he.symm ▸ hdiv)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- Proper common factors found by the short Lucas gcd in the first tail branch. -/
theorem short_lucas_tail_factors :
    let witnesses : List (ℕ × ℕ) := [(19381, 193811), (62581, 11139419), (194911, 46388819)]
    ∀ v ∈ witnesses, (v.1 - 1) % 30 = 0 ∧ 12001 < v.1 ∧
      1 < v.2 ∧ v.2 < (3 ^ v.1 - 1) / 2 ∧
      v.2 ∣ Nat.gcd ((3 ^ v.1 - 1) / 2) (Nat.fib (v.1 + 1) + Nat.fib (v.1 - 1)) := by
  intro witnesses
  have cert : ∀ v ∈ witnesses, (v.1 - 1) % 30 = 0 ∧ 12001 < v.1 ∧
      1 < v.2 ∧ v.2 ≤ 46388819 ∧ v.2 % 2 = 1 ∧
      v.2 ∣ Nat.fastFib (v.1 + 1) + Nat.fastFib (v.1 - 1) := by decide +kernel
  have powers : ∀ v ∈ witnesses, (3 : ZMod v.2) ^ v.1 = 1 := by
    intro v hv
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> reduce_mod_char
  intro ⟨p, q⟩ hv
  obtain ⟨hclass, hp, hq, hqmax, hqodd, hf⟩ := cert _ hv
  dsimp only at hclass hp hq hqmax hqodd hf ⊢
  have hbig : (3 : ℕ) ^ 18 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hbig
  have hpow : (3 : ZMod q) ^ p = 1 := powers _ hv
  have hfactor := repunit_dvd_of_odd_power_congruence (Nat.odd_iff.mpr hqodd) hpow
  exact ⟨hclass, hp, hq, by omega,
    Nat.dvd_gcd hfactor (by simpa only [Nat.fastFib_eq] using hf)⟩

private theorem even_lucas_le_three_pow (b : ℕ) (hb : 1 ≤ b) :
    Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) ≤ 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hnext : Nat.fib (2 * (n + 1) + 1) =
        Nat.fib (2 * n) + 2 * Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * n + 1 + 1 = 2 * n + 2 by omega, Nat.fib_add_two]
      omega
    have hprev : Nat.fib (2 * n) ≤ 2 * Nat.fib (2 * n - 1) := by
      have hmono : Nat.fib (2 * n - 2) ≤ Nat.fib (2 * n - 1) := Nat.fib_mono (by omega)
      have he : Nat.fib (2 * n) = Nat.fib (2 * n - 2) + Nat.fib (2 * n - 1) := by
        calc
          _ = Nat.fib ((2 * n - 2) + 2) := congrArg Nat.fib (by omega)
          _ = Nat.fib (2 * n - 2) + Nat.fib (2 * n - 2 + 1) := Nat.fib_add_two
          _ = _ := by rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega]
      omega
    rw [hnext, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ]
    omega

/-- A relation between a small power of three and a small power of the
quadratic unit with trace three supplies a nonzero proper-factor witness. -/
theorem repunit_small_lucas_norm_bounds {p a b s : ℕ} (hs : 2 * s + 1 ≤ p)
    (ha : a ≤ s) (hb : b ≤ s) (hbpos : 0 < b) :
    let E := ((3 : ℤ) ^ (2 * a) + 1 -
      ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs
    0 < E ∧ E < (3 ^ p - 1) / 2 := by
  let C := Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1)
  let X := (3 : ℕ) ^ (2 * a) + 1
  let Y := C * (3 : ℕ) ^ a
  change 0 < ((X : ℤ) - (Y : ℤ)).natAbs ∧
    ((X : ℤ) - (Y : ℤ)).natAbs < (3 ^ p - 1) / 2
  have hpos : ((X : ℤ) - (Y : ℤ)) ≠ 0 := by
    intro h
    by_cases ha0 : a = 0
    · have h₁ : Nat.fib 3 ≤ Nat.fib (2 * b + 1) := Nat.fib_mono (by omega)
      have h₂ : Nat.fib 1 ≤ Nat.fib (2 * b - 1) := Nat.fib_mono (by omega)
      norm_num at h₁ h₂
      have e : X = Y := by exact_mod_cast (sub_eq_zero.mp h)
      simp [X, Y, ha0, C] at e
      omega
    · have e : X = Y := by exact_mod_cast (sub_eq_zero.mp h)
      have ef := congrArg (fun n : ℕ => (n : ZMod 3)) e
      simp only [X, Y, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
        Nat.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_pow ha0,
        zero_pow (show 2 * a ≠ 0 by omega), zero_add, mul_zero] at ef
      exact one_ne_zero ef
  have hX : X ≤ (3 : ℕ) ^ (2 * s) + 1 := by
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
  have hY : Y ≤ (3 : ℕ) ^ (2 * s) := by
    calc
      Y ≤ 3 ^ b * 3 ^ a := Nat.mul_le_mul_right _ (even_lucas_le_three_pow b hbpos)
      _ = 3 ^ (b + a) := (pow_add _ _ _).symm
      _ ≤ 3 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiff : ((X : ℤ) - (Y : ℤ)).natAbs ≤ (3 : ℕ) ^ (2 * s) + 1 := by
    rcases le_total X Y with h | h
    · rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub h, Int.natAbs_natCast]
      exact (Nat.sub_le Y X).trans (hY.trans (Nat.le_succ _))
    · rw [← Int.ofNat_sub h, Int.natAbs_natCast]
      exact (Nat.sub_le X Y).trans hX
  have hlarge : 3 * (3 : ℕ) ^ (2 * s) ≤ 3 ^ p := by
    calc
      3 * (3 : ℕ) ^ (2 * s) = 3 ^ (2 * s + 1) := by rw [pow_succ]; ring
      _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hs
  have hpow : (3 : ℕ) ^ 2 ≤ 3 ^ (2 * s) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hpow
  exact ⟨Int.natAbs_pos.mpr hpos, by omega⟩

theorem prime_repunit_coprime_small_lucas_norm {p a b : ℕ} (hp : 3 ≤ p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2) (hbpos : 0 < b)
    (hprime : ((3 ^ p - 1) / 2).Prime) :
    ((3 ^ p - 1) / 2).Coprime
      ((3 : ℤ) ^ (2 * a) + 1 -
        ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs := by
  obtain ⟨hpos, hlt⟩ := repunit_small_lucas_norm_bounds (p := p) (s := (p - 1) / 2)
    (by omega) ha hb hbpos
  exact hprime.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- Examples of proper factors obtained from two short indices. -/
theorem small_lucas_norm_tail_factors :
    let witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
      [(18121, 181211, 6, 25), (30253, 5021999, 51, 166), (80473, 4828381, 191, 95)]
    ∀ w ∈ witnesses,
      let p := w.1
      let (q, a, b) := w.2
      12001 < p ∧ a ≤ p.sqrt ∧ b ≤ p.sqrt ∧ 0 < b ∧
        1 < q ∧ q < (3 ^ p - 1) / 2 ∧ q ∣ Nat.gcd ((3 ^ p - 1) / 2)
          ((3 : ℤ) ^ (2 * a) + 1 -
            ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs := by
  intro witnesses
  have cert : ∀ w ∈ witnesses,
      let p := w.1
      let (q, a, b) := w.2
      12001 < p ∧ a ≤ p.sqrt ∧ b ≤ p.sqrt ∧ 0 < b ∧ 1 < q ∧ q % 2 = 1 ∧
        q ∣ ((3 : ℤ) ^ (2 * a) + 1 -
          ((Nat.fastFib (2 * b + 1) + Nat.fastFib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs := by
    decide +kernel
  have powers : ∀ w ∈ witnesses, (3 : ZMod w.2.1) ^ w.1 = 1 := by
    intro w hw
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> reduce_mod_char
  intro ⟨p, q, a, b⟩ hw
  obtain ⟨hp, ha, hb, hbpos, hq, ho, hf⟩ := cert _ hw
  dsimp only at hp ha hb hbpos hq ho hf ⊢
  have hf' : q ∣ ((3 : ℤ) ^ (2 * a) + 1 -
      ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs := by
    simpa only [Nat.fastFib_eq] using hf
  have hs : 3 ≤ p.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hsq : p.sqrt * p.sqrt ≤ p := Nat.sqrt_le p
  have hmul : 3 * p.sqrt ≤ p.sqrt * p.sqrt := Nat.mul_le_mul_right _ hs
  obtain ⟨hpos, hlt⟩ := repunit_small_lucas_norm_bounds (p := p) (s := p.sqrt)
    (by omega) ha hb hbpos
  have hrep : q ∣ (3 ^ p - 1) / 2 := repunit_dvd_of_odd_power_congruence
    (Nat.odd_iff.mpr ho) (powers _ hw)
  exact ⟨hp, ha, hb, hbpos, hq, (Nat.le_of_dvd hpos hf').trans_lt hlt, Nat.dvd_gcd hrep hf'⟩

private theorem pell_trace_bounds {b : ℕ} (hb : 0 < b) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    2 ≤ (P ^ b).re ∧ 0 < (P ^ b).im ∧ 2 * (P ^ b).re ≤ 4 ^ b := by
  intro P
  have hre (n : ℕ) : (P ^ (n + 1)).re = 2 * (P ^ n).re + 3 * (P ^ n).im := by
    rw [pow_succ, QuadraticAlgebra.re_mul]
    change (P ^ n).re * 2 + 3 * (P ^ n).im * 1 = _
    ring
  have him (n : ℕ) : (P ^ (n + 1)).im = (P ^ n).re + 2 * (P ^ n).im := by
    rw [pow_succ, QuadraticAlgebra.im_mul]
    change (P ^ n).re * 1 + (P ^ n).im * 2 + 0 * (P ^ n).im * 1 = _
    ring
  have haux (n : ℕ) : 1 ≤ (P ^ n).re ∧ 0 ≤ (P ^ n).im ∧ 3 * (P ^ n).im ≤ 2 * (P ^ n).re := by
    induction n with
    | zero => norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ n ih => rw [hre, him]; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  refine ⟨by have := haux n; rw [hre]; omega, by have := haux n; rw [him]; omega, ?_⟩
  induction n with
  | zero => decide
  | succ n ih =>
      have hi := ih (Nat.succ_pos n)
      change 2 * (P ^ (n + 1)).re ≤ (4 : ℤ) ^ (n + 1) at hi
      have := haux (n + 1)
      rw [hre (n + 1), pow_succ (4 : ℤ) (n + 1)]
      omega

private theorem repunit_odd_of_odd_length {p : ℕ} (hp : Odd p) : Odd ((3 ^ p - 1) / 2) := by
  have hm : (3 ^ p : ℕ) % 4 = 3 := by
    obtain ⟨t, ht⟩ := hp
    rw [ht, pow_add, pow_mul]
    change (9 ^ t * 3) % 4 = 3
    rw [Nat.mul_mod, Nat.pow_mod]
    simp
  have := twice_repunit p
  exact Nat.odd_iff.mpr (by omega)

theorem repunit_pell_norm_bounds {p a b s : ℕ} {e : ℤ} (hs : 2 * s + 1 ≤ p)
    (ha : a ≤ s) (hb : 3 * b ≤ 2 * s) (hbpos : 0 < b) (he : e = 1 ∨ e = -1) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    let E := ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs
    0 < E ∧ E < 2 * ((3 ^ p - 1) / 2) ∧ 2 ∣ E := by
  intro P E
  obtain ⟨hD, _, hDb⟩ := pell_trace_bounds hbpos
  change 2 ≤ (P ^ b).re at hD
  change 2 * (P ^ b).re ≤ (4 : ℤ) ^ b at hDb
  have hC : 2 * (P ^ b).re ≤ (3 : ℤ) ^ s := hDb.trans (by
    by_contra! h
    have hsq : ((4 : ℤ) ^ b) ^ 2 ≤ ((3 : ℤ) ^ s) ^ 2 := calc
      _ = (16 : ℤ) ^ b := by rw [pow_right_comm]; norm_num
      _ ≤ (27 : ℤ) ^ b := pow_le_pow_left₀ (by decide) (by decide) _
      _ = (3 : ℤ) ^ (3 * b) := by rw [pow_mul]; norm_num
      _ ≤ (3 : ℤ) ^ (2 * s) := pow_le_pow_right₀ (by decide) hb
      _ = _ := by rw [mul_comm, pow_mul]
    exact hsq.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide)))
  let S := (3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a
  change 0 < S.natAbs ∧ S.natAbs < 2 * ((3 ^ p - 1) / 2) ∧ 2 ∣ S.natAbs
  have hne : S ≠ 0 := by
    intro h
    by_cases ha0 : a = 0
    · rcases he with rfl | rfl <;> simp [S, ha0] at h <;> omega
    · have hf := congrArg (fun n : ℤ => (n : ZMod 3)) h
      simp only [S, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one,
        Int.cast_zero, Int.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_pow ha0,
        zero_pow (show 2 * a ≠ 0 by omega), zero_add, mul_zero, sub_zero] at hf
      exact one_ne_zero hf
  have hX : (3 : ℤ) ^ (2 * a) + 1 ≤ 3 ^ (2 * s) + 1 := by
    gcongr
    norm_num
  have hY : |e * (2 * (P ^ b).re) * (3 : ℤ) ^ a| ≤ (3 : ℤ) ^ (2 * s) := by
    have heabs : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [abs_mul, abs_mul, heabs, one_mul, abs_of_nonneg (by omega : 0 ≤ 2 * (P ^ b).re),
      abs_of_nonneg (by positivity : 0 ≤ (3 : ℤ) ^ a), two_mul s, pow_add]
    exact mul_le_mul hC (pow_le_pow_right₀ (by decide) ha) (by positivity) (by positivity)
  have habs : |S| ≤ 2 * (3 : ℤ) ^ (2 * s) + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (3 : ℤ) ^ (2 * a) + 1)]
    omega
  have hNat : S.natAbs ≤ 2 * (3 : ℕ) ^ (2 * s) + 1 := by
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  have hlarge : 3 * (3 : ℕ) ^ (2 * s) ≤ 3 ^ p := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hs
  have hpow : (3 : ℕ) ^ 2 ≤ 3 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have htwice := twice_repunit p
  refine ⟨Int.natAbs_pos.mpr hne, by omega, ?_⟩
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  obtain ⟨t, ht⟩ := (show Odd ((3 : ℤ) ^ (2 * a)) from (by decide : Odd (3 : ℤ)).pow)
  refine ⟨t + 1 - e * (P ^ b).re * (3 : ℤ) ^ a, ?_⟩
  dsimp [S]
  rw [ht]
  ring

theorem prime_repunit_coprime_pell_norm {p a b : ℕ} {e : ℤ} (hp : Odd p)
    (ha : a ≤ (p - 1) / 2) (hb : 3 * b ≤ p - 1) (hbpos : 0 < b) (he : e = 1 ∨ e = -1)
    (hr : ((3 ^ p - 1) / 2).Prime) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    ((3 ^ p - 1) / 2).Coprime
      ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs := by
  intro P
  have hp' := Nat.odd_iff.mp hp
  let R := (3 ^ p - 1) / 2
  let E := ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs
  change R.Coprime E
  have hodd : R % 2 = 1 := Nat.odd_iff.mp (repunit_odd_of_odd_length hp)
  have hR : 0 < R := hr.pos
  have hbounds : 0 < E ∧ E < 2 * R ∧ 2 ∣ E :=
    repunit_pell_norm_bounds (s := (p - 1) / 2) (by omega) ha (by omega) hbpos he
  obtain ⟨hpos, hlt, heven⟩ := hbounds
  change 0 < E at hpos
  change E < 2 * R at hlt
  change 2 ∣ E at heven
  apply hr.coprime_iff_not_dvd.mpr
  rintro ⟨t, ht⟩
  change E = R * t at ht
  by_cases h : 2 ≤ t
  · have hle : 2 * R ≤ R * t := by rw [mul_comm 2 R]; exact Nat.mul_le_mul_left R h
    exact (hlt.not_ge (ht ▸ hle))
  · have ht0 : t ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ht
      exact hpos.ne' ht
    have ht' : t = 1 := by omega
    have hEvenR : 2 ∣ R := by rwa [ht, ht', mul_one] at heven
    omega

private theorem pell_power_at_sqrt {K : Type*} [CommRing K] {w : K} (hw : w ^ 2 = 3) (b : ℕ) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    (2 + w) ^ b = ((P ^ b).re : K) + ((P ^ b).im : K) * w := by
  intro P
  induction b with
  | zero => norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih =>
      rw [pow_succ (2 + w), ih, pow_succ P, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      change _ = (((P ^ n).re * 2 + 3 * (P ^ n).im * 1 : ℤ) : K) +
        (((P ^ n).re * 1 + (P ^ n).im * 2 + 0 * (P ^ n).im * 1 : ℤ) : K) * w
      push_cast
      linear_combination ((P ^ n).im : K) * hw

private theorem pell_trace_at_sqrt {K : Type*} [CommRing K] {w : K} (hw : w ^ 2 = 3) (j : ℕ) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    (2 + w) ^ j + (2 - w) ^ j = 2 * ((P ^ j).re : K) := by
  intro P
  have hw' : (-w) ^ 2 = 3 := by simpa using hw
  have h₁ : (2 + w) ^ j = ((P ^ j).re : K) + ((P ^ j).im : K) * w := pell_power_at_sqrt hw j
  have h₂ : (2 - w) ^ j = ((P ^ j).re : K) + ((P ^ j).im : K) * (-w) :=
    (congrArg (fun t : K => t ^ j) (sub_eq_add_neg (2 : K) w)).trans (pell_power_at_sqrt hw' j)
  calc
    _ = (((P ^ j).re : K) + ((P ^ j).im : K) * w) +
        (((P ^ j).re : K) + ((P ^ j).im : K) * (-w)) := congrArg₂ (· + ·) h₁ h₂
    _ = _ := by ring

/-- A short order relation for the Pell unit produces a signed norm witness. -/
theorem pell_norm_of_short_order {K : Type*} [Field K] {p b : ℕ} {z w : K}
    (hpo : Odd p) (hz : IsPrimitiveRoot z p) (hw : w ^ 2 = 3)
    (hord : ((2 + w) ^ b) ^ (2 * p) = 1) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    ∃ a ≤ (p - 1) / 2, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      z ^ (2 * a) + 1 - (e : K) * (2 * ((P ^ b).re : K)) * z ^ a = 0 := by
  intro P
  have hpmod := Nat.odd_iff.mp hpo
  let : NeZero p := ⟨by omega⟩
  let u : K := 2 + w
  let v : K := 2 - w
  have huv : u * v = 1 := by dsimp [u, v]; linear_combination -hw
  have hsq : ((u ^ b) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm p 2]
    exact hord
  rw [pow_two, mul_self_eq_one_iff] at hsq
  obtain ⟨e, he, hsign⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (u ^ b) ^ p = (e : K) := by
    rcases hsq with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  let c : K := e
  let A := c * u ^ b
  let B := c * v ^ b
  have hc : c * c = 1 := by rcases he with rfl | rfl <;> simp [c]
  have hcp : c ^ p = c := by
    rcases he with rfl | rfl
    · simp [c]
    · simpa [c] using hpo.neg_one_pow (α := K)
  have hAB : A * B = 1 := by
    calc
      _ = (c * c) * (u * v) ^ b := by dsimp [A, B]; rw [mul_pow]; ring
      _ = 1 := by rw [hc, huv, one_pow, one_mul]
  have hAp : A ^ p = 1 := by change (c * u ^ b) ^ p = 1; rw [mul_pow, hcp, hsign, hc]
  obtain ⟨j, hj, hjA⟩ := hz.eq_pow_of_pow_eq_one hAp
  obtain ⟨a, ha, hra⟩ : ∃ a ≤ (p - 1) / 2, z ^ a = A ∨ z ^ a = B := by
    by_cases h : j ≤ (p - 1) / 2
    · exact ⟨j, h, Or.inl hjA⟩
    · let a := p - j
      have hza : z ^ a * A = 1 := by
        rw [← hjA, ← pow_add, show a + j = p from Nat.sub_add_cancel hj.le, hz.pow_eq_one]
      have hA0 : A ≠ 0 := fun h0 => zero_ne_one (by simpa only [h0, zero_mul] using hAB)
      have hB : z ^ a = B := by
        apply mul_right_cancel₀ hA0
        rw [hza, mul_comm B, hAB]
      exact ⟨a, by dsimp [a]; omega, Or.inr hB⟩
  have htr : A + B = c * (2 * ((P ^ b).re : K)) := by
    change c * u ^ b + c * v ^ b = _
    rw [← mul_add]
    exact congrArg (fun t : K => c * t) (pell_trace_at_sqrt hw b)
  have hn : z ^ (2 * a) + 1 - c * (2 * ((P ^ b).re : K)) * z ^ a =
      (z ^ a - A) * (z ^ a - B) := by
    rw [← htr, mul_comm 2 a, pow_mul]
    linear_combination -hAB
  refine ⟨a, ha, e, he, ?_⟩
  change z ^ (2 * a) + 1 - c * (2 * ((P ^ b).re : K)) * z ^ a = 0
  rcases hra with h | h
  · rw [hn, h, sub_self, zero_mul]
  · rw [hn, h, sub_self, mul_zero]

/-- A factor in the quadratic size range has a signed Pell norm witness.
The square root needed for this witness is a power of 3 in the residue field. -/
theorem repunit_small_factor_has_pell_norm {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hqR : q ∣ (3 ^ p - 1) / 2) (hsize : 3 * (q - 1) ≤ 2 * p * (p - 1)) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    ∃ a ≤ (p - 1) / 2, ∃ b : ℕ, 0 < b ∧ 3 * b ≤ p - 1 ∧
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        q ∣ ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs := by
  intro P
  let : Fact q.Prime := ⟨hq⟩
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hpmod := Nat.odd_iff.mp hpo
  have hq2 : 2 < q := by
    have hqle := hq.two_le
    by_contra! h
    have he : q = 2 := by omega
    subst q
    have hm := Nat.odd_iff.mp (repunit_odd_of_odd_length hpo)
    omega
  have hz := repunit_factor_primitive hp hq2 hqR
  have hqmod := Nat.odd_iff.mp (hq.odd_of_ne_two hq2.ne')
  have hpdiv : p ∣ q - 1 := hz.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (hz.ne_zero hp.ne_zero)
  obtain ⟨b, hqshape⟩ := hpo.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (show 2 ∣ q - 1 by omega) hpdiv
  have hbpos : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hqshape
    omega
  have hbwin : 3 * b ≤ p - 1 := by
    apply Nat.le_of_mul_le_mul_left (c := 2 * p) (hc := by positivity)
    calc
      2 * p * (3 * b) = 3 * (q - 1) := by rw [hqshape]; ring
      _ ≤ 2 * p * (p - 1) := hsize
  let w : ZMod q := (3 : ZMod q) ^ ((p + 1) / 2)
  have hw : w ^ 2 = 3 := by
    dsimp [w]
    rw [← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, hz.pow_eq_one, one_mul]
  have huv : (2 + w) * (2 - w) = 1 := by linear_combination -hw
  have hu0 : 2 + w ≠ 0 := fun h => zero_ne_one (by simpa only [h, zero_mul] using huv)
  have hor : ((2 + w) ^ b) ^ (2 * p) = 1 := by
    rw [← pow_mul, show b * (2 * p) = q - 1 by rw [hqshape]; ring]
    exact ZMod.pow_card_sub_one_eq_one hu0
  obtain ⟨a, ha, e, he, hzero⟩ := pell_norm_of_short_order hpo hz hw hor
  refine ⟨a, ha, b, hbpos, hbwin, e, he, ?_⟩
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat] using hzero

set_option maxRecDepth 50000 in
/-- Signed Pell certificates for proper factors in the two tail branches. -/
theorem pell_norm_tail_factors :
    let witnesses : List (ℕ × ℕ × ℕ × ℕ) := [(12433, 149197, 911, 6), (14341, 172093, 212, 2)]
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    ∀ w ∈ witnesses,
      let (p, q, a, b) := w
      let R := (3 ^ p - 1) / 2
      12001 < p ∧ p.Prime ∧ a ≤ (p - 1) / 2 ∧ 0 < b ∧ 3 * b ≤ p - 1 ∧
        1 < q ∧ q < R ∧
          q ∣ Nat.gcd R ((3 : ℤ) ^ (2 * a) + 1 + (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs := by
  intro witnesses P
  have data : ∀ w ∈ witnesses,
      let (p, q, a, b) := w
      12001 < p ∧ p.Prime ∧ a ≤ (p - 1) / 2 ∧ 0 < b ∧ 3 * b ≤ p - 1 ∧
        1 < q ∧ q % 2 = 1 ∧ 2 * q + 1 < (3 : ℕ) ^ 13 := by
    intro w hw
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> norm_num
  have hpow : ∀ w ∈ witnesses, (3 : ZMod w.2.1) ^ w.1 = 1 := by
    intro w hw
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> reduce_mod_char
  have hnorm : ∀ w ∈ witnesses,
      let z : ZMod w.2.1 := 3
      z ^ (2 * w.2.2.1) + 1 + (2 * ((P ^ w.2.2.2).re : ZMod w.2.1)) * z ^ w.2.2.1 = 0 := by
    intro w hw
    simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · change (3 : ZMod 149197) ^ (2 * 911) + 1 + (2 * ((P ^ 6).re : ZMod 149197)) * 3 ^ 911 = 0
      rw [show (P ^ 6).re = 1351 by decide]
      reduce_mod_char
    · change (3 : ZMod 172093) ^ (2 * 212) + 1 + (2 * ((P ^ 2).re : ZMod 172093)) * 3 ^ 212 = 0
      rw [show (P ^ 2).re = 7 by decide]
      reduce_mod_char
  intro ⟨p, q, a, b⟩ hw
  obtain ⟨hp, hpp, ha, hb0, hb, hq, hodd, hsize⟩ := data _ hw
  dsimp only at hp hpp ha hb0 hb hq hodd hsize ⊢
  have hlarge : (3 : ℕ) ^ 13 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hsize hlarge
  have htwice := twice_repunit p
  have hqR := repunit_dvd_of_odd_power_congruence (Nat.odd_iff.mpr hodd) (hpow _ hw)
  refine ⟨hp, hpp, ha, hb0, hb, hq, by omega, Nat.dvd_gcd hqR ?_⟩
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat] using hnorm _ hw

private theorem two_three_powers_injective {a b a' b' : ℕ}
    (h : (2 : ℤ) ^ a * 3 ^ b = 2 ^ a' * 3 ^ b') : a = a' ∧ b = b' := by
  have he : (2 : ℕ) ^ a * 3 ^ b = 2 ^ a' * 3 ^ b' := by exact_mod_cast h
  have h₂ := congrArg (fun n : ℕ => n.factorization 2) he
  have h₃ := congrArg (fun n : ℕ => n.factorization 3) he
  simp only [Nat.factorization_mul (by positivity : (2 : ℕ) ^ _ ≠ 0)
    (by positivity : (3 : ℕ) ^ _ ≠ 0), Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply] at h₂ h₃
  exact ⟨by simpa using h₂, by simpa using h₃⟩

private theorem pell_scalar_norm_ne_zero {A B : ℤ} {c d : ℕ} (hB : 0 < B)
    (hne : A ≠ B ∨ c ≠ d) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    A ^ 2 + B ^ 2 - A * B * (2 * (P ^ c.dist d).re) ≠ 0 := by
  intro P hz
  let j := c.dist d
  let D := (P ^ j).re
  let I := (P ^ j).im
  change A ^ 2 + B ^ 2 - A * B * (2 * D) = 0 at hz
  by_cases hj : j = 0
  · have hcd : c = d := by dsimp [j, Nat.dist] at hj; omega
    have hD : D = 1 := by simp [D, hj, QuadraticAlgebra.re_one]
    have hs : (A - B) ^ 2 = 0 := by rw [hD] at hz; linear_combination hz
    have hzero := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hs
    exact (hne.resolve_right (not_not_intro hcd)) (sub_eq_zero.mp hzero)
  · have hP : (P ^ j).norm = 1 := by rw [map_pow, show P.norm = 1 by decide, one_pow]
    have hnorm : D * D - 3 * I * I = 1 := by
      simpa only [QuadraticAlgebra.norm_def, zero_mul, zero_add, add_zero] using hP
    have hn (t : ℤ) : (3 : ℤ) ≠ t * t := by
      intro h
      have hm : 3 = t.natAbs * t.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs h
      have hdvd : t.natAbs ∣ 3 := ⟨t.natAbs, hm⟩
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h₁ | h₃ <;> simp_all
    let z : Zsqrtd 3 := ⟨A - B * D, B * I⟩
    have hzNorm : z.norm = 0 := by
      change (A - B * D) * (A - B * D) - 3 * (B * I) * (B * I) = 0
      linear_combination hz + B ^ 2 * hnorm
    have hzi := congrArg Zsqrtd.im ((Zsqrtd.norm_eq_zero hn z).mp hzNorm)
    change B * I = 0 at hzi
    have hi : 0 < I := (pell_trace_bounds (Nat.pos_of_ne_zero hj)).2.1
    exact (mul_pos hB hi).ne' hzi

theorem repunit_pell_collision_bounds {p h : ℕ} (hsize : 5 * h + 2 ≤ p)
    {a b : Fin (h + 1) × Fin (h + 1) × Fin (h + 1)} (hab : a ≠ b) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    let A := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
    let B := (2 : ℤ) ^ b.1.val * 3 ^ b.2.1.val
    let E := (A ^ 2 + B ^ 2 - A * B * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs
    0 < E ∧ E < (3 ^ p - 1) / 2 := by
  intro P A B E
  let j := a.2.2.val.dist b.2.2.val
  let C := 2 * (P ^ j).re
  let S := A ^ 2 + B ^ 2 - A * B * C
  change 0 < S.natAbs ∧ S.natAbs < (3 ^ p - 1) / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hne : A ≠ B ∨ a.2.2.val ≠ b.2.2.val := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := two_three_powers_injective h.1
    exact hab (Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext h₂) (Fin.ext h.2)))
  have hsne : S ≠ 0 := pell_scalar_norm_ne_zero hB hne
  have hj : j ≤ h := by
    have ha := (a.2.2).isLt
    have hb := (b.2.2).isLt
    dsimp [j, Nat.dist]
    omega
  have hC : 0 ≤ C ∧ C ≤ 2 * (4 : ℤ) ^ h := by
    by_cases hj₀ : j = 0
    · have hz : C = 2 := by simp [C, hj₀, QuadraticAlgebra.re_one]
      have hpow : (1 : ℤ) ≤ 4 ^ h := one_le_pow₀ (by decide)
      omega
    · obtain ⟨hD, _, hDC⟩ := pell_trace_bounds (Nat.pos_of_ne_zero hj₀)
      change 2 ≤ (P ^ j).re at hD
      change C ≤ 4 ^ j at hDC
      have h4 : (4 : ℤ) ^ j ≤ 4 ^ h := pow_le_pow_right₀ (by decide) hj
      have h4pos : 0 ≤ (4 : ℤ) ^ h := by positivity
      exact ⟨by dsimp [C]; omega, by omega⟩
  have hAB (v : Fin (h + 1) × Fin (h + 1) × Fin (h + 1)) :
      (2 : ℤ) ^ v.1.val * 3 ^ v.2.1.val ≤ (6 : ℤ) ^ h := by
    rw [show (6 : ℤ) = 2 * 3 by decide, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by decide) (Nat.le_of_lt_succ v.1.isLt))
      (pow_le_pow_right₀ (by decide) (Nat.le_of_lt_succ v.2.1.isLt)) (by positivity) (by positivity)
  have ha : A ≤ (6 : ℤ) ^ h := hAB a
  have hb : B ≤ (6 : ℤ) ^ h := hAB b
  have hpos : 0 ≤ (6 : ℤ) ^ h := by positivity
  have h144 : (6 : ℤ) ^ h * 6 ^ h * (2 * 4 ^ h) = 2 * (144 : ℤ) ^ h := calc
    _ = 2 * ((6 : ℤ) ^ h * 6 ^ h * 4 ^ h) := by ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  have hsqs : A ^ 2 + B ^ 2 ≤ 2 * (144 : ℤ) ^ h := by
    have ha₂ := pow_le_pow_left₀ hA.le ha 2
    have hb₂ := pow_le_pow_left₀ hB.le hb 2
    have hv : (6 : ℤ) ^ h * 6 ^ h ≤ (144 : ℤ) ^ h := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by decide) (by decide) _
    rw [pow_two] at ha₂ hb₂
    linarith
  have hprod : A * B * C ≤ 2 * (144 : ℤ) ^ h := by
    rw [← h144]
    exact mul_le_mul (mul_le_mul ha hb hB.le hpos) hC.2 hC.1 (mul_nonneg hpos hpos)
  have hS : |S| ≤ 2 * (144 : ℤ) ^ h := by
    have h₁ : 0 ≤ A ^ 2 + B ^ 2 := by positivity
    have h₂ := mul_nonneg (mul_nonneg hA.le hB.le) hC.1
    exact abs_le.mpr ⟨by dsimp [S]; linarith, by dsimp [S]; linarith⟩
  have h144le : (144 : ℤ) ^ h ≤ (3 : ℤ) ^ (5 * h) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by decide) (by decide) _
  have hnat : S.natAbs ≤ 2 * (3 : ℕ) ^ (5 * h) := by
    have hl := hS.trans (mul_le_mul_of_nonneg_left h144le (by decide : (0 : ℤ) ≤ 2))
    rw [← Int.natCast_natAbs] at hl
    exact_mod_cast hl
  have hbig : 9 * (3 : ℕ) ^ (5 * h) ≤ 3 ^ p := calc
    _ = 3 ^ (5 * h + 2) := by rw [pow_add, mul_comm]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsize
  have hpow : 0 < (3 : ℕ) ^ (5 * h) := by positivity
  have htwice := twice_repunit p
  exact ⟨Int.natAbs_pos.mpr hsne, by omega⟩

private theorem pell_collision_zero {K : Type*} [CommRing K] {w A B : K} {c d : ℕ}
    (hw : w ^ 2 = 3) (h : A * (2 + w) ^ c = B * (2 + w) ^ d) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    A ^ 2 + B ^ 2 - A * B * (2 * ((P ^ c.dist d).re : K)) = 0 := by
  intro P
  let u := 2 + w
  let v := 2 - w
  have huv : u * v = 1 := by dsimp [u, v]; linear_combination -hw
  have hunit (n : ℕ) : u ^ n * v ^ n = 1 := by rw [← mul_pow, huv, one_pow]
  have descend (X Y : K) (m n : ℕ) (hnm : n ≤ m) (he : X * u ^ m = Y * u ^ n) :
      X ^ 2 + Y ^ 2 - X * Y * (2 * ((P ^ (m - n)).re : K)) = 0 := by
    let j := m - n
    have hj : j + n = m := Nat.sub_add_cancel hnm
    rw [← hj, pow_add, ← mul_assoc] at he
    have hX : X * u ^ j = Y := by
      have he' := congrArg (fun z : K => z * v ^ n) he
      simpa only [mul_assoc, hunit, mul_one] using he'
    have ht : u ^ j + v ^ j = 2 * ((P ^ j).re : K) := pell_trace_at_sqrt hw j
    calc
      _ = (X * u ^ j - Y) * (X * v ^ j - Y) := by
        change X ^ 2 + Y ^ 2 - X * Y * (2 * ((P ^ j).re : K)) = _
        rw [← ht]
        linear_combination -(X ^ 2) * hunit j
      _ = 0 := by rw [hX, sub_self, zero_mul]
  rcases le_total d c with hc | hc
  · rw [Nat.dist_eq_sub_of_le_right hc]
    exact descend A B c d hc h
  · rw [Nat.dist_eq_sub_of_le hc, add_comm (A ^ 2), mul_comm A B]
    exact descend B A d c hc h.symm

/-- A collision of short products forces divisibility of their Pell norm. -/
theorem repunit_pell_collision_dvd {q h : ℕ} {w : ZMod q} (hw : w ^ 2 = 3)
    {a b : Fin (h + 1) × Fin (h + 1) × Fin (h + 1)}
    (he : (2 : ZMod q) ^ a.1.val * 3 ^ a.2.1.val * (2 + w) ^ a.2.2.val =
      2 ^ b.1.val * 3 ^ b.2.1.val * (2 + w) ^ b.2.2.val) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    let A := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
    let B := (2 : ℤ) ^ b.1.val * 3 ^ b.2.1.val
    q ∣ (A ^ 2 + B ^ 2 - A * B * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs := by
  intro P A B
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [A, B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
    pell_collision_zero hw he

/-- Any prime factor below the cubic cardinality bound is detected by a
norm of two short products of 2, 3, and the Pell unit. -/
theorem repunit_factor_has_pell_collision {p q h : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hqR : q ∣ (3 ^ p - 1) / 2) (hsmall : q < (h + 1) ^ 3) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    ∃ a b : Fin (h + 1) × Fin (h + 1) × Fin (h + 1), a ≠ b ∧
      let A := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
      let B := (2 : ℤ) ^ b.1.val * 3 ^ b.2.1.val
      q ∣ (A ^ 2 + B ^ 2 - A * B * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs := by
  intro P
  let : Fact q.Prime := ⟨hq⟩
  have ho := hp.odd_of_ne_two hp2.ne'
  have hpmod := Nat.odd_iff.mp ho
  have hq2 : 2 < q := by
    have hqle := hq.two_le
    by_contra! h
    have he : q = 2 := by omega
    subst q
    have hm := Nat.odd_iff.mp (repunit_odd_of_odd_length ho)
    omega
  have hz := repunit_factor_primitive hp hq2 hqR
  let w : ZMod q := (3 : ZMod q) ^ ((p + 1) / 2)
  have hw : w ^ 2 = 3 := by
    dsimp [w]
    rw [← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, hz.pow_eq_one, one_mul]
  let T := Fin (h + 1) × Fin (h + 1) × Fin (h + 1)
  let f (t : T) : ZMod q :=
    (2 : ZMod q) ^ t.1.val * 3 ^ t.2.1.val * (2 + w) ^ t.2.2.val
  have hn : ¬ Function.Injective f := by
    intro hf
    have hc := Fintype.card_le_of_injective f hf
    have : NeZero q := ⟨hq.ne_zero⟩
    have he : Fintype.card T = (h + 1) ^ 3 := by
      simp only [T, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [he, ZMod.card q] at hc
    exact hsmall.not_ge hc
  have hc : ∃ a b : T, f a = f b ∧ a ≠ b := by
    classical
    by_contra h
    apply hn
    intro a b he
    by_contra hab
    exact h ⟨a, b, he, hab⟩
  obtain ⟨a, b, he, hab⟩ := hc
  exact ⟨a, b, hab, repunit_pell_collision_dvd hw he⟩

theorem prime_repunit_coprime_pell_collision {p h : ℕ} (hsize : 5 * h + 2 ≤ p)
    (hr : ((3 ^ p - 1) / 2).Prime)
    {a b : Fin (h + 1) × Fin (h + 1) × Fin (h + 1)} (hab : a ≠ b) :
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    let A := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
    let B := (2 : ℤ) ^ b.1.val * 3 ^ b.2.1.val
    ((3 ^ p - 1) / 2).Coprime
      (A ^ 2 + B ^ 2 - A * B * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs := by
  intro P A B
  obtain ⟨hpos, hlt⟩ := repunit_pell_collision_bounds hsize hab
  exact hr.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd))

/-- A Pell collision gives a proper factor above the square of the length. -/
theorem pell_collision_tail_factor :
    let q := 962705267
    let R := (3 ^ 29671 - 1) / 2
    let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
    let a : Fin 5934 × Fin 5934 × Fin 5934 := (0, 5263, 0)
    let b : Fin 5934 × Fin 5934 × Fin 5934 := (82, 0, 70)
    let A := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
    let B := (2 : ℤ) ^ b.1.val * 3 ^ b.2.1.val
    let E := (A ^ 2 + B ^ 2 - A * B * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs
    29671 ^ 2 < q ∧ q < R ∧ q ∣ Nat.gcd R E := by
  intro q R P a b A B E
  have hw : (950725842 : ZMod q) ^ 2 = 3 := by
    change (950725842 : ZMod 962705267) ^ 2 = 3
    reduce_mod_char
  have he : (2 : ZMod q) ^ a.1.val * 3 ^ a.2.1.val * (2 + 950725842) ^ a.2.2.val =
      2 ^ b.1.val * 3 ^ b.2.1.val * (2 + 950725842) ^ b.2.2.val := by
    change (2 : ZMod 962705267) ^ 0 * 3 ^ 5263 * (2 + 950725842) ^ 0 =
      2 ^ 82 * 3 ^ 0 * (2 + 950725842) ^ 70
    reduce_mod_char
  have hd : q ∣ E := repunit_pell_collision_dvd hw he
  have hsize : 5 * 5933 + 2 ≤ 29671 := by decide
  have hE : 0 < E ∧ E < R := repunit_pell_collision_bounds hsize (show a ≠ b by decide)
  have hpow : (3 : ZMod q) ^ 29671 = 1 := by
    change (3 : ZMod 962705267) ^ 29671 = 1
    reduce_mod_char
  have hqR : q ∣ R := repunit_dvd_of_odd_power_congruence (show Odd q by decide) hpow
  exact ⟨by decide, (Nat.le_of_dvd hE.1 hd).trans_lt hE.2, Nat.dvd_gcd hqR hd⟩

private theorem lower_neighbor_three_euler {k : ℕ} (hk : 0 < k)
    (hl : (2 * 3 ^ k - 1).Prime) :
    (3 : ZMod (2 * 3 ^ k - 1)) ^ (3 ^ k - 1) = -1 := by
  let L := 2 * 3 ^ k - 1
  let : Fact L.Prime := ⟨hl⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s, hs⟩ := (show Odd ((3 : ℕ) ^ k) from (show Odd (3 : ℕ) by decide).pow)
  have h4 : L % 4 = 1 := by dsimp [L]; omega
  have hL : L + 1 = 2 * 3 ^ k := by dsimp [L]; omega
  have hL3 : (L : ZMod 3) = -1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 3)) hL
    push_cast at he
    rw [show (3 : ZMod 3) = 0 by decide, zero_pow hk.ne'] at he
    linear_combination he
  have hs3 : legendreSym 3 (L : ℤ) = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [hL3]
    exact fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) (by decide)
  have hsym : legendreSym L 3 = -1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p := L) (q := 3) h4 (by decide)).symm.trans hs3
  have hpow := legendreSym.eq_pow L 3
  rw [hsym, show L / 2 = 3 ^ k - 1 by dsimp [L]; omega] at hpow
  simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hpow.symm

private theorem upper_neighbor_euler {k : ℕ} (hk : 0 < k) (hk4 : (3 ^ k : ℕ) % 4 = 1)
    (hu : (2 * 3 ^ k + 1).Prime) :
    (2 : ZMod (2 * 3 ^ k + 1)) ^ (3 ^ k) = -1 ∧
    (3 : ZMod (2 * 3 ^ k + 1)) ^ (3 ^ k) = -1 := by
  let U := 2 * 3 ^ k + 1
  let : Fact U.Prime := ⟨hu⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hU8 : U % 8 = 3 := by dsimp [U]; omega
  have hsym₂ : legendreSym U 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff U).mpr
    rw [show ((2 : ℤ) : ZMod U) = 2 by norm_num]
    intro h
    have h8 := (ZMod.exists_sq_eq_two_iff (p := U) (by dsimp [U]; omega)).mp h
    omega
  have hU3 : (U : ZMod 3) = 1 := by
    dsimp [U]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_pow hk.ne']
    simp
  have hs3 : legendreSym 3 (U : ℤ) = 1 :=
    (legendreSym.eq_one_iff' 3 (by rw [hU3]; exact one_ne_zero)).mpr
      (by rw [hU3]; exact ⟨1, by simp⟩)
  have hsym₃ : legendreSym U 3 = -1 := by
    have h := legendreSym.quadratic_reciprocity_three_mod_four
      (p := U) (q := 3) (by omega) (by decide)
    rw [hs3] at h
    change (1 : ℤ) = -legendreSym U 3 at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  have hhalf : U / 2 = 3 ^ k := by dsimp [U]; omega
  have h₂ := legendreSym.eq_pow U 2
  have h₃ := legendreSym.eq_pow U 3
  rw [hsym₂, hhalf] at h₂
  rw [hsym₃, hhalf] at h₃
  exact ⟨by simpa using h₂.symm, by simpa using h₃.symm⟩

private theorem two_pow_dvd_three_pow_pred (t : ℕ) :
    (2 : ℕ) ^ (t + 1) ∣ 3 ^ ((2 : ℕ) ^ t) - 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
      let z : ℕ := 3 ^ ((2 : ℕ) ^ t)
      have hodd : Odd z := (show Odd (3 : ℕ) by decide).pow
      have he : 2 ∣ z + 1 := by have := Nat.odd_iff.mp hodd; omega
      change 2 ^ (t + 1 + 1) ∣ 3 ^ ((2 : ℕ) ^ (t + 1)) - 1
      rw [pow_succ 2 (t + 1), pow_succ 2 t, pow_mul]
      change 2 ^ (t + 1) * 2 ∣ z ^ 2 - 1
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by simpa [mul_comm] using Nat.pow_two_sub_pow_two z 1]
      exact Nat.mul_dvd_mul ih he

private theorem dyadic_neighbor_data {k : ℕ} (hk : 0 < k) (heven : Even k) :
    let t := padicValNat 2 k
    let e := (2 : ℕ) ^ t
    let d := k / e
    let A := (3 ^ k - 1) / e
    0 < t ∧ Odd d ∧ k = e * d ∧ e * A + 1 = 3 ^ k ∧ Even A := by
  intro t e d A
  have he : e ∣ k := by
    simpa only [Nat.factorization_def k Nat.prime_two] using Nat.ordProj_dvd k 2
  have ht : 0 < t := by
    have h := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hk.ne').mp
      (show (2 : ℕ) ^ 1 ∣ k by simpa using heven.two_dvd)
    exact h
  have hd : Odd d := Nat.coprime_two_left.mp (by
    simpa only [Nat.factorization_def k Nat.prime_two] using Nat.coprime_ordCompl Nat.prime_two hk.ne')
  have hk' : k = e * d := (Nat.mul_div_cancel' he).symm
  have hz : (1 : ℕ) ≡ 3 ^ e [MOD 2 * e] := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr
    simpa only [pow_succ, mul_comm] using two_pow_dvd_three_pow_pred t
  have hX : (1 : ℕ) ≡ 3 ^ k [MOD 2 * e] := by
    simpa only [one_pow, ← pow_mul, ← hk'] using hz.pow d
  have hD : 2 * e ∣ 3 ^ k - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hX
  have heX : e ∣ 3 ^ k - 1 := (dvd_mul_left e 2).trans hD
  have hA : e * A = 3 ^ k - 1 := Nat.mul_div_cancel' heX
  refine ⟨ht, hd, hk', by have := Nat.one_le_pow k 3 (by decide); omega, ?_⟩
  exact (even_iff_two_dvd).mpr ((Nat.dvd_div_iff_mul_dvd heX).mpr (by simpa [mul_comm] using hD))

/-- Removing the full power of two from the common index gives exact residues
of a single power of two at both prime neighbors. -/
theorem prime_neighbors_dyadic_residues {k : ℕ} (hk : 0 < k) (heven : Even k)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) :
    let e := (2 : ℕ) ^ padicValNat 2 k
    let d := k / e
    let A := (3 ^ k - 1) / e
    (2 : ZMod (2 * 3 ^ k - 1)) ^ A = -1 ∧
      (2 : ZMod (2 * 3 ^ k + 1)) ^ A = -(3 ^ d) := by
  intro e d A
  let x : ℕ := 3 ^ k
  let L := 2 * x - 1
  let U := 2 * x + 1
  let : Fact L.Prime := ⟨hl⟩
  let : Fact U.Prime := ⟨hu⟩
  obtain ⟨ht, hd, hk', hA, hAeven⟩ := dyadic_neighbor_data hk heven
  change k = e * d at hk'
  change e * A + 1 = x at hA
  change Even A at hAeven
  have hxOdd : Odd x := (show Odd (3 : ℕ) by decide).pow
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have hx4 : x % 4 = 1 := by
    obtain ⟨n, hn⟩ := heven
    have hk2 : k = 2 * n := by omega
    dsimp [x]
    rw [hk2, pow_mul]
    change 9 ^ n % 4 = 1
    rw [Nat.pow_mod]
    simp
  refine ⟨?_, ?_⟩
  · have hL : L + 1 = 2 * x := by dsimp [L]; omega
    have hrel : (2 : ZMod L) * 3 ^ k = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod L)) hL
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h
      simpa [x] using h.symm
    have heq : k * A = (x - 1) * d := by
      conv_lhs => rw [hk']
      rw [show x - 1 = e * A by omega]
      ring
    have h := congrArg (fun v : ZMod L => v ^ A) hrel
    rw [mul_pow, one_pow, ← pow_mul, heq, pow_mul, lower_neighbor_three_euler hk hl,
      hd.neg_one_pow] at h
    linear_combination -h
  · obtain ⟨h₂, h₃⟩ := upper_neighbor_euler hk hx4 hu
    have hrel : (2 : ZMod U) * 3 ^ k = -1 := by
      have h := ZMod.natCast_self U
      dsimp [U, x] at h
      push_cast at h
      linear_combination h
    have htwo : (2 : ZMod U) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hrel
      exact (neg_ne_zero.mpr one_ne_zero) hrel.symm
    let B : ZMod U := 2 ^ A
    let V : ZMod U := -(3 ^ d)
    have eeven : Even e := by
      have he : 2 ∣ e := dvd_pow_self _ (by omega : padicValNat 2 k ≠ 0)
      exact (even_iff_two_dvd).mpr he
    have hpow : B ^ e = V ^ e := by
      apply mul_left_cancel₀ htwo
      have h₁ : (2 : ZMod U) * B ^ e = -1 := by
        dsimp [B]
        rw [← pow_mul, mul_comm A e, ← pow_succ', hA, h₂]
      have h₂ : (2 : ZMod U) * V ^ e = -1 := by
        dsimp [V]
        rw [eeven.neg_pow, ← pow_mul, mul_comm d e, ← hk', hrel]
      exact h₁.trans h₂.symm
    have hb : B ^ x = 1 := by
      dsimp [B]
      rw [pow_right_comm, h₂, hAeven.neg_pow, one_pow]
    have hv : V ^ x = 1 := by
      dsimp [V]
      rw [hxOdd.neg_pow, pow_right_comm, h₃, hd.neg_one_pow, neg_neg]
    have hv0 : V ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega : x ≠ 0)] at hv
      exact zero_ne_one hv
    have heX : e.Coprime x := hxOdd.coprime_two_left.pow_left _
    have h₁ : (B * V⁻¹) ^ e = 1 := by rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero _ hv0)]
    have h₂ : (B * V⁻¹) ^ x = 1 := by rw [mul_pow, inv_pow, hb, hv, inv_one, mul_one]
    have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
    rw [heX.gcd_eq_one] at h
    have hratio : B * V⁻¹ = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp h)
    change B = V
    calc
      B = (B * V⁻¹) * V := by rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      _ = V := by rw [hratio, one_mul]

private theorem prime_repunit_coprime_dyadic_difference {k : ℕ} (hk : 10 ≤ k) (heven : Even k)
    (hk3 : 3 ∣ k) (hr : ((3 ^ (k + 1) - 1) / 2).Prime) :
    let L : ℕ := 2 * 3 ^ k - 1
    let R : ℕ := (3 ^ (k + 1) - 1) / 2
    let e := (2 : ℕ) ^ padicValNat 2 k
    let d := k / e
    let A := (3 ^ k - 1) / e
    let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
    R.Coprime ((2 : ℤ) ^ A - C).natAbs := by
  intro L R e d A C
  let t := padicValNat 2 k
  let x : ℕ := 3 ^ k
  let s : ℕ := 3 ^ d
  let f := (s - 1) / 2
  let b : ZMod R := 2 ^ A
  let : Fact R.Prime := ⟨hr⟩
  obtain ⟨ht, _, hk', hA, _⟩ := dyadic_neighbor_data (by omega : 0 < k) heven
  change 0 < t at ht
  change k = e * d at hk'
  change e * A + 1 = x at hA
  have hxS : x = s ^ e := by
    dsimp [x, s]
    rw [← pow_mul, mul_comm d e, ← hk']
  have hR : 2 * R + 1 = 3 * x := by
    calc
      _ = 3 ^ (k + 1) := twice_repunit (k + 1)
      _ = _ := by dsimp [x]; rw [pow_succ, mul_comm]
  have hL : 3 * L + 1 = 4 * R := by
    have hpos : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
    change 3 * (2 * x - 1) + 1 = 4 * R
    omega
  have hxlarge : (3 : ℕ) ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ k)
  change 27 ≤ x at hxlarge
  have hRlarge : 2 < R := by omega
  have h2nz : (2 : ZMod R) ≠ 0 := fun h =>
    hRlarge.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod R) R 2).mp h))
  have hf : 2 * f + 1 = s := by
    obtain ⟨j, hj⟩ := (show Odd s from (show Odd (3 : ℕ) by decide).pow)
    change 2 * ((s - 1) / 2) + 1 = s
    rw [hj]
    omega
  apply hr.coprime_iff_not_dvd.mpr
  intro hdiv
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdiv))
  have hbC : b = (L : ZMod R) * (f : ZMod R) - 1 := by
    apply sub_eq_zero.mp
    simpa only [b, C, s, f, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one,
      Int.cast_ofNat, Int.cast_natCast] using hzero
  have hLcast : (3 : ZMod R) * (L : ZMod R) + 1 = 0 := by
    simpa using (congrArg (fun z : ℕ => (z : ZMod R)) hL)
  have hfcast : (2 : ZMod R) * (f : ZMod R) + 1 = (s : ZMod R) := by
    simpa using (congrArg (fun z : ℕ => (z : ZMod R)) hf)
  have hbase : (-6 : ZMod R) * b = (s : ZMod R) + 5 := by
    rw [hbC]
    linear_combination -(2 * (f : ZMod R)) * hLcast + hfcast
  have hpower (m : ℕ) (hm : b ^ m = 1) : ((s : ZMod R) + 5) ^ m = (-6) ^ m := by
    have h := congrArg (fun z : ZMod R => z ^ m) hbase
    rw [mul_pow, hm, mul_one] at h
    exact h.symm
  rcases eq_or_lt_of_le (show 1 ≤ t by omega) with ht1 | ht2
  · have he2 : e = 2 := by change 2 ^ t = 2; rw [← ht1, pow_one]
    have hd5 : 5 ≤ d := by rw [he2] at hk'; omega
    have hs243 : (3 : ℕ) ^ 5 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd5
    change 243 ≤ s at hs243
    have hx2 : x = s ^ 2 := by simpa only [he2] using hxS
    have hm : b ^ 3 = 1 := by
      have heq : A * 3 = R - 1 := by rw [he2] at hA; omega
      dsimp [b]
      rw [← pow_mul, heq]
      exact ZMod.pow_card_sub_one_eq_one h2nz
    have hR2 : 2 * R + 1 = 3 * (s * s) := by rwa [← pow_two, ← hx2]
    have hsZ : (3 : ZMod R) * (s : ZMod R) ^ 2 = 1 := by
      have hz := congrArg (fun z : ℕ => (z : ZMod R)) hR2
      simpa [pow_two, eq_comm] using hz
    have hpol := hpower 3 hm
    have hrem : (226 : ZMod R) * (s : ZMod R) + 1038 = 0 := by
      linear_combination 3 * hpol - ((s : ZMod R) + 15) * hsZ
    have hcast : ((226 * s + 1038 : ℕ) : ZMod R) = 0 := by push_cast; exact hrem
    have hle := Nat.le_of_dvd (by positivity : 0 < 226 * s + 1038)
      ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    have hsq := Nat.mul_le_mul_right s hs243
    omega
  · let n : ℕ := 2 ^ (t - 2)
    have hn : 0 < n := by dsimp [n]; positivity
    have he4 : e = 4 * n := by
      change 2 ^ t = 4 * 2 ^ (t - 2)
      rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, show 2 + (t - 2) = t by omega]
    have hk4 : k = 4 * (n * d) := by rw [hk', he4, mul_assoc]
    have hx16 : x % 16 = 1 := by
      dsimp [x]
      rw [hk4, pow_mul, Nat.pow_mod]
      simp only [show (3 : ℕ) ^ 4 % 16 = 1 by decide, one_pow]
      decide
    have hR8 : R % 8 = 1 := by omega
    have hsq : IsSquare (2 : ZMod R) :=
      (ZMod.exists_sq_eq_two_iff (p := R) (by omega)).mpr (Or.inl hR8)
    have hleg : legendreSym R 2 = 1 :=
      (legendreSym.eq_one_iff' R (by simpa using h2nz)).mpr (by simpa using hsq)
    have hE := legendreSym.eq_pow R 2
    rw [hleg, Int.cast_one] at hE
    have hRexp : R / 2 = A * (3 * n) := by
      have hA4 : 4 * (n * A) + 1 = x := by rwa [← mul_assoc, ← he4]
      calc
        _ = 3 * (n * A) := by omega
        _ = _ := by ring
    have hm : b ^ (3 * n) = 1 := by
      dsimp [b]
      rw [← pow_mul, ← hRexp]
      simpa using hE.symm
    have hpol := hpower (3 * n) hm
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => by
      rw [h, mul_zero] at hk'
      exact (by omega : k ≠ 0) hk')
    have hd3 : 3 ∣ d := by
      rw [hk'] at hk3
      refine (Nat.prime_three.dvd_mul.mp hk3).resolve_left ?_
      intro h
      have h' := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ (2 : ℕ) ^ t from h)
      exact (by decide : ¬ 3 ∣ (2 : ℕ)) h'
    have hs27 : (3 : ℕ) ^ 3 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd hdpos hd3)
    change 27 ≤ s at hs27
    have hs16 : 16 * s ^ 3 ≤ s ^ 4 := by
      rw [pow_succ s 3, mul_comm (s ^ 3) s]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpositive : 2 * (s + 5) ^ 3 ≤ s ^ 4 := calc
      _ ≤ 2 * (2 * s) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 16 * s ^ 3 := by rw [mul_pow]; ring
      _ ≤ _ := hs16
    have hsix : 2 * (6 : ℕ) ^ 3 ≤ s ^ 4 := calc
      _ ≤ 2 * s ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ 16 * s ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hs16
    have hbound (v : ℕ) (hv : 2 * v ^ 3 ≤ s ^ 4) : 2 * v ^ (3 * n) ≤ s ^ (4 * n) := calc
      _ = 2 * (v ^ 3) ^ n := by rw [pow_mul v 3 n]
      _ ≤ 2 ^ n * (v ^ 3) ^ n := Nat.mul_le_mul_right _ (Nat.le_self_pow hn.ne' 2)
      _ = (2 * v ^ 3) ^ n := (mul_pow _ _ _).symm
      _ ≤ (s ^ 4) ^ n := Nat.pow_le_pow_left hv _
      _ = _ := (pow_mul _ _ _).symm
    have hheight : (s + 5) ^ (3 * n) + 6 ^ (3 * n) ≤ x := by
      have h₁ := hbound _ hpositive
      have h₂ := hbound _ hsix
      rw [he4] at hxS
      omega
    let E : ℤ := ((s : ℤ) + 5) ^ (3 * n) - (-6) ^ (3 * n)
    have hsmall : (6 : ℤ) ^ (3 * n) < ((s : ℤ) + 5) ^ (3 * n) :=
      pow_lt_pow_left₀ (by exact_mod_cast (show 6 < s + 5 by omega)) (by decide) (by omega)
    have habs : |(-6 : ℤ) ^ (3 * n)| = (6 : ℤ) ^ (3 * n) := by rw [abs_pow]; norm_num
    have hEpos : 0 < E := by
      refine sub_pos.mpr ((le_abs_self _).trans_lt ?_)
      rwa [habs]
    have hEL : E.natAbs ≤ x := by
      have hcast : E ≤ ((s : ℤ) + 5) ^ (3 * n) + 6 ^ (3 * n) := by
        have h := neg_abs_le ((-6 : ℤ) ^ (3 * n))
        rw [habs] at h
        dsimp [E]
        linarith
      have hheight' : ((s : ℤ) + 5) ^ (3 * n) + 6 ^ (3 * n) ≤ (x : ℤ) := by exact_mod_cast hheight
      have hle : (E.natAbs : ℤ) ≤ (x : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_pos hEpos]
        exact hcast.trans hheight'
      exact_mod_cast hle
    have hzero : (E : ZMod R) = 0 := by
      dsimp [E]
      push_cast
      exact sub_eq_zero.mpr hpol
    have hD : R ∣ E.natAbs := Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero))
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hEpos.ne') hD
    omega

/-- A single signed difference has gcd exactly the product of the neighbors
with the product of all three prime candidates. -/
theorem triple_prime_dyadic_gcd {k : ℕ} (hk : 10 ≤ k) (heven : Even k) (hk3 : 3 ∣ k)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime)
    (hr : ((3 ^ (k + 1) - 1) / 2).Prime) :
    let L : ℕ := 2 * 3 ^ k - 1
    let U : ℕ := 2 * 3 ^ k + 1
    let R : ℕ := (3 ^ (k + 1) - 1) / 2
    let e := (2 : ℕ) ^ padicValNat 2 k
    let d := k / e
    let A := (3 ^ k - 1) / e
    let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
    Nat.gcd (L * U * R) ((2 : ℤ) ^ A - C).natAbs = L * U := by
  intro L U R e d A C
  let s : ℕ := 3 ^ d
  let f := (s - 1) / 2
  let E := ((2 : ℤ) ^ A - C).natAbs
  have hLU : L + 2 = U := by dsimp [L, U]; have := Nat.one_le_pow k 3 (by decide); omega
  have hcop : L.Coprime U := hl.coprime_iff_not_dvd.mpr (fun hd =>
    (show L ≠ U by omega) ((Nat.prime_dvd_prime_iff_eq hl hu).mp hd))
  have hf : 2 * f + 1 = s := by
    obtain ⟨j, hj⟩ := (show Odd s from (show Odd (3 : ℕ) by decide).pow)
    change 2 * ((s - 1) / 2) + 1 = s
    rw [hj]
    omega
  obtain ⟨hL, hU⟩ := prime_neighbors_dyadic_residues (by omega : 0 < k) heven hl hu
  have hdl : L ∣ E := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [C, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub, sub_eq_zero] using hL
  have hdu : U ∣ E := by
    have hlU : (L : ZMod U) + 2 = 0 := by
      simpa using (congrArg (fun n : ℕ => (n : ZMod U)) hLU)
    have hfU : (2 : ZMod U) * (f : ZMod U) + 1 = (s : ZMod U) := by
      simpa using (congrArg (fun n : ℕ => (n : ZMod U)) hf)
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [C, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
    change (2 : ZMod U) ^ A - ((L : ZMod U) * (f : ZMod U) - 1) = 0
    have hb : (2 : ZMod U) ^ A = -(s : ZMod U) := by simpa only [s, Nat.cast_pow, Nat.cast_ofNat] using hU
    rw [hb]
    linear_combination -(f : ZMod U) * hlU + hfU
  have hR : R.Coprime E := prime_repunit_coprime_dyadic_difference hk heven hk3 hr
  change Nat.gcd (L * U * R) E = L * U
  obtain ⟨j, hj⟩ := hcop.mul_dvd_of_dvd_of_dvd hdl hdu
  have hjc : R.Coprime j := hR.of_dvd_right (hj.symm ▸ dvd_mul_left j (L * U))
  rw [hj, Nat.gcd_mul_left, hjc.gcd_eq_one, mul_one]

/-- The old exponent gives the required lower residue at the displayed factors,
but the divided exponent detects failure of the joint gcd condition. -/
theorem dyadic_neighbor_tail_examples :
    let examples : List (ℕ × ℕ × ℕ) := [(12432, 439, 146), (13680, 18041, 9020)]
    ∀ w ∈ examples,
      let (k, q, _) := w
      let L : ℕ := 2 * 3 ^ k - 1
      let U : ℕ := 2 * 3 ^ k + 1
      let R : ℕ := (3 ^ (k + 1) - 1) / 2
      let e := (2 : ℕ) ^ padicValNat 2 k
      let d := k / e
      let A := (3 ^ k - 1) / e
      let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
      12000 < k ∧ q.Prime ∧ q ∣ L ∧ q < L ∧ (2 : ZMod q) ^ ((3 ^ k - 1) / 2) = 1 ∧
        Nat.gcd (L * U * R) ((2 : ℤ) ^ A - C).natAbs ≠ L * U := by
  intro examples
  have data : ∀ w ∈ examples,
      let (k, q, r) := w
      12000 < k ∧ q.Prime ∧ 2 < q ∧ q ≤ 18041 ∧ r < q - 1 ∧
        k % 2 = 0 ∧ padicValNat 2 k = 4 := by
    have valFour {k : ℕ} (hk : k ≠ 0) (h₁ : 16 ∣ k) (h₂ : ¬32 ∣ k) : padicValNat 2 k = 4 := by
      have hle := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hk).mp
        (show (2 : ℕ) ^ 4 ∣ k from h₁)
      have hlt : ¬5 ≤ padicValNat 2 k := fun h => h₂
        ((Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hk).mpr h)
      omega
    intro w hw
    simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by norm_num, by decide, by decide, by decide, by decide,
        valFour (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, by norm_num, by decide, by decide, by decide, by decide,
        valFour (by decide) (by decide) (by decide)⟩
  have powers : ∀ w ∈ examples,
      (3 : ZMod (16 * (w.2.1 - 1))) ^ w.1 = ((16 * w.2.2 + 1 : ℕ) : ZMod (16 * (w.2.1 - 1))) ∧
        (2 : ZMod w.2.1) * 3 ^ w.1 = 1 ∧ (2 : ZMod w.2.1) ^ w.2.2 = 1 := by
    intro w hw
    simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> reduce_mod_char
  intro ⟨k, q, r⟩ hw
  let L : ℕ := 2 * 3 ^ k - 1
  let U : ℕ := 2 * 3 ^ k + 1
  let R : ℕ := (3 ^ (k + 1) - 1) / 2
  let e := (2 : ℕ) ^ padicValNat 2 k
  let d := k / e
  let A := (3 ^ k - 1) / e
  let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
  change 12000 < k ∧ q.Prime ∧ q ∣ L ∧ q < L ∧ (2 : ZMod q) ^ ((3 ^ k - 1) / 2) = 1 ∧
    Nat.gcd (L * U * R) ((2 : ℤ) ^ A - C).natAbs ≠ L * U
  obtain ⟨hk, hq, hq₂, hql, hrl, hEven, hdyadic⟩ := data _ hw
  obtain ⟨hpow, hlpow, hsmallPow⟩ := powers _ hw
  dsimp only at hk hq hq₂ hql hrl hEven hdyadic hpow hlpow hsmallPow
  let : Fact q.Prime := ⟨hq⟩
  have hx : 1 ≤ (3 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have hqL : q ∣ L := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((2 * 3 ^ k - 1 : ℕ)) : ZMod q) = 0
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * 3 ^ k)]
    push_cast
    exact sub_eq_zero.mpr hlpow
  have hmod : (3 ^ k : ℕ) ≡ 16 * r + 1 [MOD 16 * (q - 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow)
  have hpred : ((3 ^ k - 1 : ℕ) % (16 * (q - 1))) = 16 * r := by
    have h := hmod.sub_right hx (show 1 ≤ 16 * r + 1 by omega)
    change (3 ^ k - 1) % (16 * (q - 1)) = (16 * r + 1 - 1) % (16 * (q - 1)) at h
    rwa [Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hrl (by decide))] at h
  have hmodA : A % (q - 1) = r := by
    change ((3 ^ k - 1) / 2 ^ padicValNat 2 k) % (q - 1) = r
    rw [hdyadic, show (2 : ℕ) ^ 4 = 16 by decide, ← Nat.mod_mul_right_div_self, hpred]
    omega
  have hnonzero : (2 : ZMod q) ≠ 0 := fun h =>
    hq₂.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod q) q 2).mp h))
  have hb : (2 : ZMod q) ^ A = 1 := by
    rw [pow_eq_pow_mod A (ZMod.pow_card_sub_one_eq_one hnonzero), hmodA]
    exact hsmallPow
  have hM : (3 ^ k - 1) / 2 = 8 * A := by
    have h := (dyadic_neighbor_data (by omega : 0 < k) (Nat.even_iff.mpr hEven)).2.2.2.1
    change 2 ^ padicValNat 2 k * A + 1 = 3 ^ k at h
    rw [hdyadic, show (2 : ℕ) ^ 4 = 16 by decide] at h
    omega
  have hold : (2 : ZMod q) ^ ((3 ^ k - 1) / 2) = 1 := by
    rw [hM, mul_comm 8 A, pow_mul, hb, one_pow]
  have hlarge : (3 : ℕ) ^ 12 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hqLt : q < L := by change q < 2 * 3 ^ k - 1; norm_num at hlarge; omega
  refine ⟨hk, hq, hqL, hqLt, hold, ?_⟩
  intro h
  have hg := Nat.gcd_dvd_right (L * U * R) ((2 : ℤ) ^ A - C).natAbs
  rw [h] at hg
  have hqE := (dvd_mul_of_dvd_left hqL U).trans hg
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqE))
  have hLzero := (ZMod.natCast_eq_zero_iff _ _).mpr hqL
  apply hnonzero
  simpa only [C, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast, hb, hLzero, zero_mul, zero_sub, sub_neg_eq_add, one_add_one_eq_two] using hz

/-- The tail with k congruent to 0 modulo 30 after the neighbor and repunit tests. -/
def H1 : Prop := ∀ k : ℕ, 12000 < k → k % 30 = 0 → (k + 1).Prime →
  (k + 1).Coprime 9240 → (4 * 9 ^ (k % 9240) - 1).Coprime 6046539385975627 →
  k % 23 ≠ 6 → k % 29 ≠ 11 → k % 126 ≠ 54 →
  k % 116 ≠ 44 → k % 522 ≠ 90 →
  k % 68 ≠ 58 → k % 111 ≠ 42 → k % 141 ≠ 123 → k % 43 ≠ 33 → k % 125 ≠ 40 →
  k % 1880 ≠ 1540 →
  k % 128 ≠ 80 → k % 1629 ≠ 669 →
  let L : ℕ := 2 * 3 ^ k - 1
  let U : ℕ := 2 * 3 ^ k + 1
  let R := (3 ^ (k + 1) - 1) / 2
  let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
  let h := (k - 1) / 5
  let T := Fin (h + 1) × Fin (h + 1) × Fin (h + 1)
  let M (a : T) := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
  let e := (2 : ℕ) ^ padicValNat 2 k
  let d := k / e
  let A := (3 ^ k - 1) / e
  let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
  Nat.gcd (L * U * R) ((2 : ℤ) ^ A - C).natAbs = L * U →
  R.Coprime (Nat.fib (k + 2) + Nat.fib k) →
  (∀ a b : ℕ, a ≤ k / 2 → b ≤ k / 2 → 0 < b →
    R.Coprime ((3 : ℤ) ^ (2 * a) + 1 -
      ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs) →
  (∀ (a b : ℕ) (e : ℤ), a ≤ k / 2 → 0 < b → 3 * b ≤ k → e = 1 ∨ e = -1 →
    R.Coprime ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs) →
  (∀ a b : T, a ≠ b → R.Coprime
    ((M a) ^ 2 + (M b) ^ 2 - M a * M b * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs) →
  (2 : ZMod R) ^ ((R - 1) / (k + 1)) = 3 ^ ((((2 : ℕ) ^ k - 1) / (k + 1)) % (k + 1)) →
  ((5 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime → ¬ ((3 ^ (k + 1) - 1) / 2).Prime

/-- The tail with k congruent to 12 modulo 30 after the neighbor and repunit tests. -/
def H2 : Prop := ∀ k : ℕ, 12000 < k → k % 30 = 12 → (k + 1).Prime →
  (k + 1).Coprime 9240 → (4 * 9 ^ (k % 9240) - 1).Coprime 6046539385975627 →
  k % 23 ≠ 6 → k % 29 ≠ 11 → k % 126 ≠ 54 →
  k % 116 ≠ 44 → k % 522 ≠ 90 → k % 65 ≠ 37 →
  k % 68 ≠ 58 → k % 111 ≠ 42 → k % 141 ≠ 123 → k % 43 ≠ 33 → k % 75 ≠ 42 →
  k % 128 ≠ 80 → k % 1629 ≠ 669 →
  let L : ℕ := 2 * 3 ^ k - 1
  let U : ℕ := 2 * 3 ^ k + 1
  let R := (3 ^ (k + 1) - 1) / 2
  let P : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
  let h := (k - 1) / 5
  let T := Fin (h + 1) × Fin (h + 1) × Fin (h + 1)
  let M (a : T) := (2 : ℤ) ^ a.1.val * 3 ^ a.2.1.val
  let e := (2 : ℕ) ^ padicValNat 2 k
  let d := k / e
  let A := (3 ^ k - 1) / e
  let C := (L : ℤ) * (((3 ^ d - 1) / 2 : ℕ) : ℤ) - 1
  Nat.gcd (L * U * R) ((2 : ℤ) ^ A - C).natAbs = L * U →
  R.Coprime (Nat.fib (k + 2) + Nat.fib k) →
  (∀ a b : ℕ, a ≤ k / 2 → b ≤ k / 2 → 0 < b →
    R.Coprime ((3 : ℤ) ^ (2 * a) + 1 -
      ((Nat.fib (2 * b + 1) + Nat.fib (2 * b - 1) : ℕ) : ℤ) * (3 : ℤ) ^ a).natAbs) →
  (∀ (a b : ℕ) (e : ℤ), a ≤ k / 2 → 0 < b → 3 * b ≤ k → e = 1 ∨ e = -1 →
    R.Coprime ((3 : ℤ) ^ (2 * a) + 1 - e * (2 * (P ^ b).re) * (3 : ℤ) ^ a).natAbs) →
  (∀ a b : T, a ≠ b → R.Coprime
    ((M a) ^ 2 + (M b) ^ 2 - M a * M b * (2 * (P ^ a.2.2.val.dist b.2.2.val).re)).natAbs) →
  (2 : ZMod R) ^ ((R - 1) / (k + 1)) = 3 ^ ((((2 : ℕ) ^ k - 1) / (k + 1)) % (k + 1)) →
  ((5 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime → ¬ ((3 ^ (k + 1) - 1) / 2).Prime

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249902.main := by
  intro h₁ h₂
  ext n
  change (0 < n ∧ (2 * n - 1).Prime ∧ (2 * n + 1).Prime ∧ (sigma 1 n).Prime) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨pos, hl, hu, hs⟩
    by_cases hn : n ≤ 2
    · left
      by_contra e
      have : n = 1 := by omega
      subst n
      exact Nat.not_prime_one hl
    obtain ⟨k, hk, eq, hp⟩ := root_shape n (by omega) hl hu hs
    subst n
    have sum_eq : sigma 1 (3 ^ k) = (3 ^ (k + 1) - 1) / 2 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      have h := geom_sum_mul_add (2 : ℕ) (k + 1)
      change (∑ i ∈ range (k + 1), 3 ^ i) * 2 + 1 = 3 ^ (k + 1) at h
      omega
    rw [sum_eq] at hs
    rcases Nat.lt_or_ge k 3 with small | large
    · interval_cases k
      · exact False.elim ((by decide : ¬ Nat.Prime 4) hs)
      · exact Or.inr (by decide)
    rcases le_or_gt k 12000 with bounded | tail
    · exact (no_triple_through_12000 k large bounded hp ⟨hl, hu, hs⟩).elim
    have low : (3 : ℕ) ^ 40 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at low
    have size : 6046539385975627 < 2 * 3 ^ k - 1 := by omega
    have repSize : 5 < (3 ^ (k + 1) - 1) / 2 := by rw [pow_succ]; omega
    have baseTwo := by
      let : Fact (k + 1).Prime := ⟨hp⟩
      simpa only [Nat.add_sub_cancel] using repunit_base_two_fermat_quotient (p := k + 1) (by omega) hs
    have baseFive := repunit_character_value_dvd k 5 (by omega) hp hs (by decide) repSize
    have lucas : ((3 ^ (k + 1) - 1) / 2).Coprime (Nat.fib (k + 2) + Nat.fib k) := by
      simpa only [Nat.add_sub_cancel] using
        prime_repunit_coprime_short_lucas (p := k + 1) (by omega) hs
    have smallNorm (a b : ℕ) (ha : a ≤ k / 2) (hb : b ≤ k / 2) (hbpos : 0 < b) :=
      prime_repunit_coprime_small_lucas_norm (p := k + 1) (by omega)
        (by simpa only [Nat.add_sub_cancel] using ha) (by simpa only [Nat.add_sub_cancel] using hb) hbpos hs
    have pellNorm (a b : ℕ) (e : ℤ) (ha : a ≤ k / 2) (hb0 : 0 < b) (hb : 3 * b ≤ k)
        (he : e = 1 ∨ e = -1) :=
      prime_repunit_coprime_pell_norm (p := k + 1) (hp.odd_of_ne_two (by omega))
        (by simpa only [Nat.add_sub_cancel] using ha) (by simpa only [Nat.add_sub_cancel] using hb) hb0 he hs
    let h := (k - 1) / 5
    let T := Fin (h + 1) × Fin (h + 1) × Fin (h + 1)
    have hsize : 5 * h + 2 ≤ k + 1 := by dsimp [h]; omega
    have collisionNorm (a b : T) (hab : a ≠ b) := prime_repunit_coprime_pell_collision hsize hs hab
    have lengthWheel := coprime_small hp (by decide : 0 < 9240) (by omega)
    have pairWheel := wheel k 6046539385975627 9240 (by decide)
      (by decide +kernel) size hl hu
    have no47 := avoid_residue k 47 23 6 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no59 := avoid_residue k 59 29 11 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no127 := avoid_residue k 127 126 54 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no233 := avoid_residue k 233 116 44 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no2089 := avoid_residue k 2089 522 90 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no131 := avoid_residue k 131 65 37 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no137 := avoid_residue k 137 68 58 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no223 := avoid_residue k 223 111 42 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no283 := avoid_residue k 283 141 123 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no431 := avoid_residue k 431 43 33 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no257 := avoid_residue k 257 128 80 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no3259 := avoid_residue k 3259 1629 669 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have parity : Even k := by
      apply Nat.even_iff.mpr
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    have dyadic (hk3 : 3 ∣ k) := triple_prime_dyadic_gcd (by omega : 10 ≤ k) parity hk3 hl hu hs
    rcases classes_mod_thirty k tail hl hu hp (by omega) with c | c
    · have no251 := avoid_residue k 251 125 40 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      have no3761 := avoid_residue k 3761 1880 1540 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      exact (h₁ k tail c hp lengthWheel pairWheel no47 no59 no127 no233 no2089
        no137 no223 no283 no431 no251 no3761 no257 no3259 (dyadic (by omega)) lucas smallNorm pellNorm collisionNorm
        baseTwo baseFive hl hu hs).elim
    · have no601 := avoid_residue k 601 75 42 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      exact (h₂ k tail c hp lengthWheel pairWheel no47 no59 no127 no233 no2089 no131
        no137 no223 no283 no431 no601 no257 no3259 (dyadic (by omega)) lucas smallNorm pellNorm collisionNorm
        baseTwo baseFive hl hu hs).elim
  · rintro (rfl | rfl)
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel

end OMA.R_oeis_a249902_R3
