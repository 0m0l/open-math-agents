import OMAReductions.R_OeisA1157_conjecture_R2

/-! A collision at a prime exponent restricts that exponent to a finite set computed from the
ordinary divisor sums and prime factorizations of the two inputs. -/

-- Credit: @Wineondili
namespace OMA.R_OeisA1157_conjecture_R2_H2_R2

open ArithmeticFunction Finset

private theorem not_dvd_prime_geometric_sum {r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hne : p ≠ r) (hmod : ¬ r ∣ p - 1) (x : ℕ) : ¬ p ∣ ∑ j ∈ range r, x ^ j := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  have hz : (∑ j ∈ range r, (x : ZMod p) ^ j) = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ p).mpr h
  have hpow : (x : ZMod p) ^ r = 1 := by
    have hgeom := geom_sum_mul (x : ZMod p) r
    rw [hz, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with horder | horder
  · have hx := orderOf_eq_one_iff.mp horder
    have hcast : (r : ZMod p) = 0 := by simpa [hx] using hz
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff r p).mp hcast))
  · have hx : (x : ZMod p) ≠ 0 := by
      intro hx
      simp [hx, zero_pow hr.ne_zero] at hpow
    exact hmod (horder ▸ ZMod.orderOf_dvd_card_sub_one hx)

private theorem geometric_interchange {q : ℕ} (hq : 1 < q) (r t : ℕ) :
    (∑ i ∈ range t, (q ^ r) ^ i) * (∑ j ∈ range r, q ^ j) =
    (∑ j ∈ range r, (q ^ t) ^ j) * (∑ i ∈ range t, q ^ i) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega)
  rw [Nat.mul_assoc, geom_sum_mul_of_one_le hq.le, geom_sum_mul_of_one_le (one_le_pow₀ hq.le),
    Nat.mul_assoc, geom_sum_mul_of_one_le hq.le, geom_sum_mul_of_one_le (one_le_pow₀ hq.le),
    ← pow_mul, ← pow_mul, Nat.mul_comm r t]

/-- At every prime outside the two exceptional classes, the entire valuation of the generalized
sum of divisors agrees with the valuation of the ordinary sum of divisors. -/
theorem sigma_factorization_eq_one_exponent {r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hne : p ≠ r) (hmod : ¬ r ∣ p - 1) {n : ℕ} (hn : 0 < n) :
    (sigma r n).factorization p = (sigma 1 n).factorization p := by
  have hlocal (q t : ℕ) (hq : 1 < q) (ht : t ≠ 0) :
      (∑ i ∈ range t, (q ^ r) ^ i : ℕ).factorization p =
      (∑ i ∈ range t, q ^ i : ℕ).factorization p := by
    have h := congrArg (fun a : ℕ => a.factorization p) (geometric_interchange hq r t)
    simp only [Nat.factorization_mul (geom_sum_pos (Nat.zero_le _) ht).ne'
        (geom_sum_pos (Nat.zero_le _) hr.ne_zero).ne',
      Nat.factorization_mul (geom_sum_pos (Nat.zero_le _) hr.ne_zero).ne'
        (geom_sum_pos (Nat.zero_le _) ht).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_prime_geometric_sum hr hp hne hmod _),
      Nat.add_zero, Nat.zero_add] at h
    exact h
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne',
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [Nat.mul_one]
  simp_rw [Nat.mul_comm _ r, pow_mul]
  rw [Nat.factorization_prod_apply (fun q _ => (geom_sum_pos (Nat.zero_le _) (Nat.succ_ne_zero _)).ne'),
    Nat.factorization_prod_apply (fun q _ => (geom_sum_pos (Nat.zero_le _) (Nat.succ_ne_zero _)).ne')]
  exact sum_congr rfl fun q hq => hlocal q _ (Nat.prime_of_mem_primeFactors hq).one_lt (Nat.succ_ne_zero _)

private theorem cross_eq_iff_cancel_gcd {n m : ℕ} (hn : 0 < n) (A B k : ℕ) :
    A * m ^ k = B * n ^ k ↔ A * (m / n.gcd m) ^ k = B * (n / n.gcd m) ^ k := by
  have hm' : (A * (m / n.gcd m) ^ k) * (n.gcd m) ^ k = A * m ^ k := by
    rw [Nat.mul_assoc, ← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_right n m)]
  have hn' : (B * (n / n.gcd m) ^ k) * (n.gcd m) ^ k = B * n ^ k := by
    rw [Nat.mul_assoc, ← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left n m)]
  rw [← hm', ← hn']
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.gcd_pos_of_pos_left m hn) k),
    fun h => congrArg (· * (n.gcd m) ^ k) h⟩

/-- Each prime with `ℓ - 1 ∣ k - 1` divides the primitive ordinary cross-difference
of a pair with equal normalized `k`-th divisor sums. -/
theorem prime_dvd_ordinary_difference {k n m ℓ : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hℓ : ℓ.Prime) (hd : ℓ - 1 ∣ k - 1) (h : sigma k n * m ^ k = sigma k m * n ^ k) :
    ℓ ∣ Nat.dist (sigma 1 n * (m / n.gcd m)) (sigma 1 m * (n / n.gcd m)) := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hpow (x : ZMod ℓ) : x ^ k = x := by
    by_cases hx : x = 0
    · simp [hx, zero_pow hk.ne']
    obtain ⟨c, hc⟩ := hd
    have he : k = (ℓ - 1) * c + 1 := by omega
    rw [he, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hs (a : ℕ) : (sigma k a : ZMod ℓ) = (sigma 1 a : ZMod ℓ) := by
    simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, hpow, pow_one]
  have hred := (cross_eq_iff_cancel_gcd hn _ _ k).mp h
  have hz := congrArg (fun a : ℕ => (a : ZMod ℓ)) hred
  simp only [Nat.cast_mul, Nat.cast_pow, hpow, hs] at hz
  have hcong : sigma 1 n * (m / n.gcd m) ≡ sigma 1 m * (n / n.gcd m) [MOD ℓ] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using hz)
  rcases le_total (sigma 1 n * (m / n.gcd m)) (sigma 1 m * (n / n.gcd m)) with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]; exact (Nat.modEq_iff_dvd' hle).mp hcong
  · rw [Nat.dist_eq_sub_of_le_right hle]; exact (Nat.modEq_iff_dvd' hle).mp hcong.symm

private theorem cross_valuation {k n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p : ℕ)
    (h : sigma k n * m ^ k = sigma k m * n ^ k) :
    (sigma k n).factorization p + k * m.factorization p =
    (sigma k m).factorization p + k * n.factorization p := by
  have e := congrArg (fun a : ℕ => a.factorization p) h
  simpa only [Nat.factorization_mul (sigma_pos k n hn.ne').ne' (pow_ne_zero k hm.ne'),
    Nat.factorization_mul (sigma_pos k m hm.ne').ne' (pow_ne_zero k hn.ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using e

/-- For two ordinary friends, every prime of different multiplicity must be the exponent
itself or be congruent to one modulo that exponent if a collision occurs. -/
theorem exceptional_of_friendly_collision {r n m p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hn : 0 < n) (hm : 0 < m) (hf : sigma 1 n * m = sigma 1 m * n)
    (h : sigma r n * m ^ r = sigma r m * n ^ r) (hd : n.factorization p ≠ m.factorization p) :
    p = r ∨ r ∣ p - 1 := by
  by_contra! hreg
  obtain ⟨hne, hmod⟩ := hreg
  have hbase := cross_valuation (k := 1) hn hm p (by simpa only [pow_one] using hf)
  have hpow := cross_valuation hn hm p h
  rw [sigma_factorization_eq_one_exponent hr hp hne hmod hn,
    sigma_factorization_eq_one_exponent hr hp hne hmod hm] at hpow
  simp only [one_mul] at hbase
  zify at hbase hpow
  have he : ((r : ℤ) - 1) * ((n.factorization p : ℤ) - m.factorization p) = 0 := by
    linear_combination hbase - hpow
  have hr1 : (r : ℤ) ≠ 1 := by exact_mod_cast hr.one_lt.ne'
  have hfacs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hr1))
  exact hd (by exact_mod_cast hfacs)

theorem cross_of_fract_eq {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (h : Int.fract ((sigma k n : ℚ) / (n : ℚ) ^ k) =
         Int.fract ((sigma k m : ℚ) / (m : ℚ) ^ k)) : sigma k n * m ^ k = sigma k m * n ^ k := by
  have hfloor (a : ℕ) (ha : 0 < a) : ⌊(sigma k a : ℚ) / (a : ℚ) ^ k⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    simpa only [Int.cast_one, one_add_one_eq_two] using
      OMA.R_OeisA1157_conjecture_R2.ratio_bounds k a hk ha
  have heq : (sigma k n : ℚ) / (n : ℚ) ^ k = (sigma k m : ℚ) / (m : ℚ) ^ k := by
    simpa only [Int.fract, hfloor n hn, hfloor m hm, sub_left_inj] using h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  exact_mod_cast (div_eq_div_iff (pow_ne_zero k hnq) (pow_ne_zero k hmq)).mp heq

theorem prime_mem_friendly_candidates {r n m : ℕ} (hr : r.Prime) (hn : 0 < n) (hm : 0 < m)
    (hs : n.primeFactors ≠ m.primeFactors) (hf : sigma 1 n * m = sigma 1 m * n)
    (h : sigma r n * m ^ r = sigma r m * n ^ r) :
    r ∈ (((n.primeFactors ∪ m.primeFactors).filter
      (fun p => n.factorization p ≠ m.factorization p)).gcd (fun p => p * (p - 1))).primeFactors := by
  let S := (n.primeFactors ∪ m.primeFactors).filter (fun p => n.factorization p ≠ m.factorization p)
  have hprime {p : ℕ} (hp : p ∈ S) : p.Prime :=
    (mem_union.mp (mem_filter.mp hp).1).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hnon : S.Nonempty := by
    by_contra hempty
    apply hs
    ext p
    by_cases hp : p ∈ n.primeFactors ∪ m.primeFactors
    · have heq : n.factorization p = m.factorization p := by
        by_contra hne
        exact hempty ⟨p, mem_filter.mpr ⟨hp, hne⟩⟩
      simp only [← Nat.support_factorization, Finsupp.mem_support_iff, heq]
    · exact iff_of_false (fun h => hp (mem_union_left _ h)) (fun h => hp (mem_union_right _ h))
  change r ∈ (S.gcd (fun p => p * (p - 1))).primeFactors
  refine Nat.mem_primeFactors.mpr ⟨hr, dvd_gcd ?_, gcd_ne_zero_iff.mpr ?_⟩
  · intro p hp
    rcases exceptional_of_friendly_collision hr (hprime hp) hn hm hf h (mem_filter.mp hp).2 with he | hd
    · rw [he]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right hd _
  · obtain ⟨p, hp⟩ := hnon
    have htwo := (hprime hp).two_le
    exact ⟨p, hp, mul_ne_zero (hprime hp).ne_zero (by omega)⟩

/-- Nonfriends: test prime factors of the nonzero ordinary cross-difference after clearing the common gcd.
Test the Fermat congruences and all valuation identities away from the primes dividing `r` or congruent to 1 modulo `r`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
    sigma 1 n * m ≠ sigma 1 m * n →
    let D := Nat.dist (sigma 1 n * (m / n.gcd m)) (sigma 1 m * (n / n.gcd m))
    ∀ r ∈ D.primeFactors,
      (∀ ℓ : ℕ, ℓ.Prime → ℓ - 1 ∣ r - 1 → ℓ ∣ D) →
      (∀ p : ℕ, p.Prime → p ≠ r → ¬ r ∣ p - 1 →
        (sigma 1 n).factorization p + r * m.factorization p =
        (sigma 1 m).factorization p + r * n.factorization p) →
      sigma r n * m ^ r ≠ sigma r m * n ^ r

/-- Friends: test only prime factors of the gcd of `p * (p - 1)` over primes whose
multiplicities differ between the inputs. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
    sigma 1 n * m = sigma 1 m * n →
    ∀ r ∈ (((n.primeFactors ∪ m.primeFactors).filter
      (fun p => n.factorization p ≠ m.factorization p)).gcd (fun p => p * (p - 1))).primeFactors,
      sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2.H2 := by
  intro h1 h2 r hr n m hn hm hs hfract
  have h := cross_of_fract_eq hr.two_le hn hm hfract
  by_cases hf : sigma 1 n * m = sigma 1 m * n
  · exact h2 n m hn hm hs hf r (prime_mem_friendly_candidates hr hn hm hs hf h) h
  · have hne : sigma 1 n * (m / n.gcd m) ≠ sigma 1 m * (n / n.gcd m) := by
      simpa only [pow_one] using (cross_eq_iff_cancel_gcd hn (sigma 1 n) (sigma 1 m) 1).not.mp
        (by simpa only [pow_one] using hf)
    have hd := prime_dvd_ordinary_difference hr.pos hn hr (dvd_refl _) h
    apply h1 n m hn hm hs hf r (Nat.mem_primeFactors.mpr ⟨hr, hd, (Nat.dist_pos_of_ne hne).ne'⟩)
      (fun ℓ hℓ ht => prime_dvd_ordinary_difference hr.pos hn hℓ ht h) _ h
    intro p hp hne hmod
    rw [← sigma_factorization_eq_one_exponent hr hp hne hmod hn,
      ← sigma_factorization_eq_one_exponent hr hp hne hmod hm]
    exact cross_valuation hn hm p h

end OMA.R_OeisA1157_conjecture_R2_H2_R2
