import OMAReductions.R_mse_468037_R1_H2_R1
import Mathlib

/-!
When 101 divides an odd perfect number, its own prime-power component forces
other prime divisors through the geometric sum for its divisor sum. In the
square-part case, each prime divisor t of the component length gives a prime
r > 101 of multiplicative order t for base 101. For t > 50 the order bound
suffices. For smaller t an exact coprimality certificate removes small primes.

The Euler-prime observation that 3 and 17 divide the square part appears in
Math Stack Exchange question 468037. The other existing reduction studies
prime powers whose divisor sums are divisible by 101.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R2

open ArithmeticFunction Finset


/-- Group the geometric sum into blocks of the shorter length. -/
lemma repunit_dvd {x t b : ℕ} (ht : t ∣ b) :
    (∑ i ∈ range t, x ^ i) ∣ ∑ i ∈ range b, x ^ i := by
  obtain ⟨d, rfl⟩ := ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

/-- The divisor sum of the entire 101-primary component divides the divisor sum of N. -/
lemma component_dvd {N : ℕ} (hN : Nat.Perfect N) (hd : 101 ∣ N) :
    sigma 1 (101 ^ N.factorization 101) ∣ 2 * N := by
  have h101 : Nat.Prime 101 := by decide
  have hmem := Nat.mem_primeFactors.mpr ⟨h101, hd, hN.2.ne'⟩
  have heq : sigma 1 N = 2 * N := (sigma_one_apply N).trans
    ((Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN)
  rw [← heq, isMultiplicative_sigma.multiplicative_factorization _ hN.2.ne']
  exact Finset.dvd_prod_of_mem (fun p => sigma 1 (p ^ N.factorization p)) hmem

lemma large_dvd_number {t r N : ℕ} (hn : Nat.Perfect N) (hd : 101 ∣ N)
    (ht : t ∣ N.factorization 101 + 1) (hr : r.Prime) (hb : 101 < r)
    (hrep : r ∣ ∑ i ∈ range t, (101:ℕ)^i) : r ∣ N := by
  have hs : r ∣ sigma 1 (101 ^ N.factorization 101) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
    exact hrep.trans (repunit_dvd ht)
  exact (hr.dvd_mul.mp (hs.trans (component_dvd hn hd))).resolve_left
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)

lemma square_exponent {N q k m : ℕ} (hn : Nat.Perfect N) (hq : q.Prime)
    (hne : q ≠ 101) (hform : N = q ^ k * m ^ 2) :
    N.factorization 101 = 2 * m.factorization 101 := by
  have hm : m ≠ 0 := by
    intro hz
    have := hn.2
    simp [hform, hz] at this
  have hq0 := Nat.factorization_eq_zero_of_not_dvd
    (mt (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 101) hq).mp (Ne.symm hne))
  rw [hform, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm)]
  simp [Nat.factorization_pow, hq0]

/- After removing the gcd with 101!, a nontrivial factor coprime to 101! remains
for every odd prime length at most 50. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma finite_certificate : ∀ t : Fin 51, t.val.Prime → Odd t.val →
    let n := ∑ i ∈ range t.val, (101 : ℕ)^i
    let d := n / n.gcd (Nat.factorial 101)
    1 < d ∧ d.Coprime (Nat.factorial 101) := by decide

lemma small_outgoing (t : ℕ) (ht : t.Prime) (ho : Odd t) (hsmall : t ≤ 50) :
    ∃ r : ℕ, r.Prime ∧ 101 < r ∧ r ∣ ∑ i ∈ range t, (101 : ℕ)^i := by
  let n := ∑ i ∈ range t, (101 : ℕ)^i
  let d := n / n.gcd (Nat.factorial 101)
  obtain ⟨hpos, hcop⟩ : 1 < d ∧ d.Coprime (Nat.factorial 101) :=
    finite_certificate ⟨t, by omega⟩ ht ho
  have hp := Nat.minFac_prime (by omega : d ≠ 1)
  refine ⟨d.minFac, hp, ?_, ?_⟩
  · by_contra! hsmall
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd d)
      (Nat.dvd_factorial (Nat.minFac_pos d) hsmall))
  · exact (Nat.minFac_dvd d).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n _))

lemma outgoing_order {t r : ℕ} (ht : t.Prime) (hr : r.Prime) (hr101 : 101 < r)
    (hd : r ∣ ∑ i ∈ range t, 101^i) : orderOf (101 : ZMod r) = t := by
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [Nat.cast_sum] at hz
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hz
  have hgeom := geom_sum_mul (101 : ZMod r) t
  rw [hz, zero_mul] at hgeom
  have hpow : (101 : ZMod r)^t = 1 := sub_eq_zero.mp hgeom.symm
  apply ((Nat.dvd_prime ht).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
  intro ho
  have h := orderOf_eq_one_iff.mp ho
  have h100 : r ∣ 100 := (ZMod.natCast_eq_zero_iff 100 r).mp (by
    have hd' : (101 : ZMod r) = 100+1 := by norm_num
    linear_combination h - hd')
  have := Nat.le_of_dvd (by decide : 0 < 100) h100
  omega

lemma large_outgoing_factor {t r : ℕ} (ht : t.Prime) (ht50 : 50 < t) (hr : r.Prime)
    (hd : r ∣ ∑ i ∈ range t, 101^i) : 101 < r ∧ t ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  rw [Nat.cast_sum] at hz
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hz
  have hgeom := geom_sum_mul (101 : ZMod r) t
  rw [hz, zero_mul] at hgeom
  have hpow : (101 : ZMod r)^t = 1 := sub_eq_zero.mp hgeom.symm
  have hx : (101 : ZMod r) ≠ 0 := by
    rintro h
    simp [h, ht.ne_zero] at hpow
  have hno : (101 : ZMod r) ≠ 1 := by
    intro h
    have hrt : r ∣ t := (ZMod.natCast_eq_zero_iff t r).mp (by simpa [h] using hz)
    have he := (Nat.prime_dvd_prime_iff_eq hr ht).mp hrt
    have h100 : r ∣ 100 := (ZMod.natCast_eq_zero_iff 100 r).mp (by
      have hd' : (101 : ZMod r) = 100+1 := by norm_num
      linear_combination h - hd')
    rcases hr.dvd_mul.mp (show r ∣ 2^2*5^2 by simpa using h100) with h2 | h5
    · have h2' := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)
      omega
    · have h5' := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h5)
      omega
  have horder := (Nat.dvd_prime ht).mp (orderOf_dvd_of_pow_eq_one hpow)
  have heq : orderOf (101 : ZMod r) = t := horder.resolve_left (by
    intro ho
    exact hno (orderOf_eq_one_iff.mp ho))
  have htr := ZMod.orderOf_dvd_card_sub_one hx
  rw [heq] at htr
  refine ⟨?_, htr⟩
  rcases htr with ⟨z,hz'⟩
  have hr2 := hr.two_le
  by_contra! hsmall
  have hlt : z < 2 := by
    by_contra! hz2
    have hlarge := Nat.mul_le_mul_left t hz2
    omega
  interval_cases z
  · simp at hz'
    omega
  · simp at hz'
    have hrOdd := hr.odd_of_ne_two (by omega)
    have htOdd := ht.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := hrOdd
    obtain ⟨v,hv⟩ := htOdd
    omega

lemma large_outgoing {t : ℕ} (ht : t.Prime) (ht50 : 50 < t) :
    ∃ r : ℕ, r.Prime ∧ 101 < r ∧ t ∣ r-1 ∧ r ∣ ∑ i ∈ range t, 101^i := by
  have heavy : 101^1 ≤ ∑ i ∈ range t, 101^i :=
    single_le_sum (f:=fun i => (101:ℕ)^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  let r := (∑ i ∈ range t, 101^i).minFac
  have hr : r.Prime := Nat.minFac_prime (by simpa using (show (∑ i ∈ range t, 101^i) ≠ 1 by omega))
  have hd : r ∣ ∑ i ∈ range t, 101^i := Nat.minFac_dvd _
  obtain ⟨hgt, htr⟩ := large_outgoing_factor ht ht50 hr hd
  exact ⟨r,hr,hgt,htr,hd⟩


/-- The factor 101+1 appears in every geometric sum of even length. -/
lemma sigma101 (k : ℕ) (hk : k % 4 = 1) : 102 ∣ sigma 1 (101^k) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2*t+1 := ⟨k/2, by omega⟩
  clear hk
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2*(t+1)+1+1 = (2*t+1+1)+1+1 by omega, sum_range_succ, sum_range_succ]
    have he (n : ℕ) : 101^n + 101^(n+1) = 102 * 101^n := by ring
    rw [add_assoc, he]
    exact dvd_add ih (dvd_mul_right _ _)

lemma squarePartPrime {s k m : ℕ} (hs : s.Prime) (hs101 : s ≠ 101) (hs2 : s ≠ 2)
    (hd : s ∣ 2 * (101^k * m^2)) : s ∣ m := by
  have h1 := (hs.dvd_mul.mp hd).resolve_left (fun h => hs2 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h))
  have h2 := (hs.dvd_mul.mp h1).resolve_left (fun h => hs101 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp (hs.dvd_of_dvd_pow h)))
  exact hs.dvd_of_dvd_pow h2

/-- If 101 is the Euler prime, both 3 and 17 divide the square root of the other components. -/
lemma forced51 {k m : ℕ} (hk : k % 4 = 1) (hc : Nat.Coprime 101 m)
    (hp : Nat.Perfect (101^k * m^2)) : 51 ∣ m := by
  have hv : sigma 1 (101^k) * sigma 1 (m^2) = 2 * (101^k * m^2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left k).pow_right 2), sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  have hd : 102 ∣ 2 * (101^k * m^2) := hv ▸ (sigma101 k hk).trans (dvd_mul_right _ _)
  exact (by decide : Nat.Coprime 3 17).mul_dvd_of_dvd_of_dvd
    (squarePartPrime (by decide) (by decide) (by decide) ((by decide : 3 ∣ 102).trans hd))
    (squarePartPrime (by decide) (by decide) (by decide) ((by decide : 17 ∣ 102).trans hd))

/-- A square prime appearing exactly to exponent two forces every prime divisor
of its divisor sum into the square part, apart from the Euler prime. -/
lemma outgoing_or_fourth {k m r s : ℕ} (hN : Nat.Perfect (101^k * m^2))
    (hr : r.Prime) (hr101 : r ≠ 101) (hmr : r ∣ m) (hs : s.Prime)
    (hs101 : s ≠ 101) (hs2 : s ≠ 2) (hlink : s ∣ sigma 1 (r^2)) :
    r^2 ∣ m ∨ s ∣ m := by
  let N := 101^k * m^2
  by_cases h4 : r^2 ∣ m
  · exact Or.inl h4
  right
  have hn : N ≠ 0 := hN.2.ne'
  have hm : m ≠ 0 := by intro h; simp [N, h] at hn
  have hz : (101 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr101 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
  have hf : N.factorization r = 2 * m.factorization r := by
    dsimp [N]
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hm)]
    simp [Nat.factorization_pow, hz]
  have he : N.factorization r = 2 := by
    have hpos := hr.factorization_pos_of_dvd hm hmr
    have hlt : ¬ 2 ≤ m.factorization r := fun h => h4 ((hr.pow_dvd_iff_le_factorization hm).mpr h)
    omega
  let M := N / r ^ N.factorization r
  have hcop : Nat.Coprime (r ^ N.factorization r) M := (Nat.coprime_ordCompl hr hn).pow_left _
  have hprod : r ^ N.factorization r * M = N := Nat.ordProj_mul_ordCompl_eq_self N r
  have hSigma : sigma 1 (r ^ N.factorization r) * sigma 1 M = 2 * N := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hprod, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  apply squarePartPrime hs hs101 hs2
  change s ∣ 2 * N
  rw [← hSigma, he]
  exact hlink.trans (dvd_mul_right _ _)

set_option maxRecDepth 8192 in
lemma forcedBranches {k m : ℕ} (hk : k % 4 = 1) (hc : Nat.Coprime 101 m)
    (hN : Nat.Perfect (101 ^ k * m ^ 2)) :
    51 ∣ m ∧ (9 ∣ m ∨ 13 ∣ m) ∧ (289 ∣ m ∨ 307 ∣ m) := by
  have h51 := forced51 hk hc hN
  refine ⟨h51, outgoing_or_fourth hN (by decide) (by decide) ((by decide : 3 ∣ 51).trans h51)
    (by decide) (by decide) (by decide) ?_, outgoing_or_fourth hN (by decide) (by decide)
    ((by decide : 17 ∣ 51).trans h51) (by decide) (by decide) (by decide) ?_⟩
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
    decide

private lemma with13 : Nat.Abundant (101^1 * (3 * (5 * (13 * 17)))^2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply, show (101^1 * (3 * (5 * (13 * 17)))^2 : ℕ) = (101^1 * (3^2 * (5^2 * (13^2 * 17^2)))) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (101^1) (3^2 * (5^2 * (13^2 * 17^2)))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2 * (13^2 * 17^2))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5^2) (13^2 * 17^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13^2) (17^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
  decide

private lemma deep5 : Nat.Abundant (101^1 * (9 * (25 * 17))^2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply, show (101^1 * (9 * (25 * 17))^2 : ℕ) = (101^1 * (3^4 * (5^4 * 17^2))) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (101^1) (3^4 * (5^4 * 17^2))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^4 * 17^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5^4) (17^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
  decide

private lemma with31 : Nat.Abundant (101^1 * (9 * (5 * (17 * 31)))^2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply, show (101^1 * (9 * (5 * (17 * 31)))^2 : ℕ) = (101^1 * (3^4 * (5^2 * (17^2 * 31^2)))) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (101^1) (3^4 * (5^2 * (17^2 * 31^2)))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2 * (17^2 * 31^2))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5^2) (17^2 * 31^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (17^2) (31^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  decide

private lemma excludeSquare {d k m : ℕ} (hk : k % 4 = 1) (hN : Nat.Perfect (101^k*m^2))
    (ha : Nat.Abundant (101^1 * d^2)) : ¬ d ∣ m := by
  intro hd
  have hn := ha.of_dvd (Nat.mul_dvd_mul (pow_dvd_pow 101 (show 1 ≤ k by omega)) (pow_dvd_pow_of_dvd hd 2)) hN.2.ne'
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient hN.2.ne).mp hN).1 hn

/-- Five cannot divide an odd perfect number whose Euler prime is 101. -/
lemma not_five {k m : ℕ} (hk : k % 4 = 1) (hc : Nat.Coprime 101 m)
    (hN : Nat.Perfect (101^k*m^2)) : ¬5 ∣ m := by
  intro h5
  obtain ⟨h51, h3branch, _⟩ := forcedBranches hk hc hN
  have h3 := (by decide : 3 ∣ 51).trans h51
  have h17 := (by decide : 17 ∣ 51).trans h51
  have h5branch : 25 ∣ m ∨ 31 ∣ m := by
    apply outgoing_or_fourth hN (by decide : Nat.Prime 5) (by decide) h5 (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  rcases h3branch with h9 | h13
  · rcases h5branch with h25 | h31
    · exact excludeSquare hk hN deep5
          ((by decide : Nat.Coprime 9 (25 * 17)).mul_dvd_of_dvd_of_dvd h9 ((by decide : Nat.Coprime 25 17).mul_dvd_of_dvd_of_dvd h25 h17))
    · exact excludeSquare hk hN with31
          ((by decide : Nat.Coprime 9 (5 * (17 * 31))).mul_dvd_of_dvd_of_dvd h9 ((by decide : Nat.Coprime 5 (17 * 31)).mul_dvd_of_dvd_of_dvd h5 ((by decide : Nat.Coprime 17 31).mul_dvd_of_dvd_of_dvd h17 h31)))
  · exact excludeSquare hk hN with13
        ((by decide : Nat.Coprime 3 (5 * (13 * 17))).mul_dvd_of_dvd_of_dvd h3 ((by decide : Nat.Coprime 5 (13 * 17)).mul_dvd_of_dvd_of_dvd h5 ((by decide : Nat.Coprime 13 17).mul_dvd_of_dvd_of_dvd h13 h17)))

/-- The Euler case after forcing factors from 101, 3 and 17. Abundant divisors
exclude 5 from the square part. -/
def H1 : Prop := ∀ k m : ℕ, k % 4 = 1 → Nat.Coprime 101 m →
    Odd (101^k * m^2) → 51 ∣ m → (9 ∣ m ∨ 13 ∣ m) →
    (289 ∣ m ∨ 307 ∣ m) → (¬ 5 ∣ m) → ¬ Nat.Perfect (101^k * m^2)

/-- If 101 divides the square part, each prime divisor t of the component length
forces a prime divisor r > 101 of the perfect number, of order t for base 101.
Distinct lengths t therefore give distinct prime divisors r. -/
def H2 : Prop := ∀ q k m : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    Odd (q^k * m^2) → 101 ∣ m →
    (∀ t ∈ (2 * m.factorization 101 + 1).primeFactors,
      ∃ r ∈ (q^k * m^2).primeFactors, 101 < r ∧
        r ∣ (∑ i ∈ range t, (101 : ℕ)^i) ∧ orderOf (101 : ZMod r) = t) →
    ¬ Nat.Perfect (q^k * m^2)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1.H2 := by
  intro hEuler hSquare N q k m hodd hn hq hq4 hk hcop hform hd _
  subst N
  by_cases he : q = 101
  · subst q
    obtain ⟨h51, h3, h17⟩ := forcedBranches hk hcop hn
    exact hEuler k m hk hcop hodd h51 h3 h17 (not_five hk hcop hn) hn
  · have hp : Nat.Prime 101 := by decide
    have heq := square_exponent hn hq he rfl
    have hm : 101 ∣ m := by
      rcases hp.dvd_mul.mp hd with h | h
      · exact False.elim (he ((Nat.prime_dvd_prime_iff_eq hp hq).mp
          (hp.dvd_of_dvd_pow h)).symm)
      · exact hp.dvd_of_dvd_pow h
    apply hSquare q k m hq hq4 hk hcop hodd hm _ hn
    intro t hmem
    have ht := Nat.prime_of_mem_primeFactors hmem
    have hlen := Nat.dvd_of_mem_primeFactors hmem
    have ho := ht.odd_of_ne_two (by rintro rfl; omega)
    obtain ⟨r, hr, hbig, hrep⟩ : ∃ r : ℕ, r.Prime ∧ 101 < r ∧
        r ∣ ∑ i ∈ range t, (101 : ℕ)^i := by
      by_cases h : t ≤ 50
      · exact small_outgoing t ht ho h
      · obtain ⟨r, hr, hb, _, hs⟩ := large_outgoing ht (by omega)
        exact ⟨r, hr, hb, hs⟩
    have hrN := large_dvd_number hn hd (by rwa [heq]) hr hbig hrep
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrN, hn.2.ne'⟩, hbig, hrep,
      outgoing_order ht hr hbig hrep⟩

end OMA.R_mse_468037_R1_H2_R1_H2_R2
