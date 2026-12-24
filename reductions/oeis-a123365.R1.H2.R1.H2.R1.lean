import OMAReductions.R_oeis_a123365_R1_H2_R1

-- Reduction oeis-a123365.R1.H2.R1.H2.R1 of step oeis-a123365.R1.H2.R1.H2
-- Credit: @Wineondili

namespace OMA.R_oeis_a123365_R1_H2_R1_H2_R1

open OMA.S_oeis_a123365 OMA.R_oeis_a123365_R1 OMA.R_oeis_a123365_R1_H2_R1

/-- Last prime exponent congruent to 0 modulo three. Each cofactor gives a finite divisor test. -/
def H1 : Prop := ∀ m p q : ℕ, Odd m → 2 ≤ m.primeFactors.card → p.Prime → p % 3 = 1 →
    (∀ r ∈ m.primeFactors, r % 3 = 2 ∧ r ^ 2 ∣ m ∧ p < 2 * r ∧ r < q) →
    (∀ r ∈ m.primeFactors, m.factorization r % 3 ≠ 1) → q % 3 = 2 → p < 2 * q →
    let A := (p + 2) * m.factorization.prod fun r d =>
      (r ^ (d + 2) + (if d % 3 = 0 then r + 1 else if d % 3 = 1 then r ^ 2 + r else r ^ 2 + 1)) /
        (r ^ 2 + r + 1)
    let D : ℤ := (q : ℤ) ^ 2 + q + 1
    let R : ℤ := (A : ℤ) * (q + 1) - 2 * D
    let e := R.natAbs.factorization q
    q ∈ (A - 2).primeFactors → 2 ≡ A [MOD q ^ 2] → 3025 < m → q ^ 2 ≤ A → 2 ≤ e → e % 3 = 0 →
      (((p * m : ℕ) : ℤ) * D - A * q ^ 2) * q ^ e ≠ R

/-- Last prime exponent congruent to 2 modulo three. Each cofactor gives a finite divisor test. -/
def H2 : Prop := ∀ m p q : ℕ, Odd m → 2 ≤ m.primeFactors.card → p.Prime → p % 3 = 1 →
    (∀ r ∈ m.primeFactors, r % 3 = 2 ∧ r ^ 2 ∣ m ∧ p < 2 * r ∧ r < q) →
    (∀ r ∈ m.primeFactors, m.factorization r % 3 ≠ 1) → q % 3 = 2 → p < 2 * q →
    let A := (p + 2) * m.factorization.prod fun r d =>
      (r ^ (d + 2) + (if d % 3 = 0 then r + 1 else if d % 3 = 1 then r ^ 2 + r else r ^ 2 + 1)) /
        (r ^ 2 + r + 1)
    let D : ℤ := (q : ℤ) ^ 2 + q + 1
    let R : ℤ := (A : ℤ) * (q ^ 2 + 1) - 2 * D
    let e := R.natAbs.factorization q
    q ∈ (A - 2).primeFactors → 2 + 2 * q ≡ A [MOD q ^ 2] → 3025 < m → q ^ 2 ≤ A → 2 ≤ e → e % 3 = 2 →
      (((p * m : ℕ) : ℤ) * D - A * q ^ 2) * q ^ e ≠ R

/-- Scaling a cube by `q^3` identifies the smaller cube image with the nonunit cubes. -/
theorem nonunitCubeCount (q n : ℕ) (hq : q.Prime) :
    Nat.card {y : ZMod (q ^ (n + 3)) | ∃ x : ZMod (q ^ (n + 3)), ¬ IsUnit x ∧ x ^ 3 = y} =
      cubes (q ^ n) := by
  classical
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let : NeZero (q ^ (n + 3)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let scale : ZMod (q ^ n) → ZMod (q ^ (n + 3)) := fun y => ((q ^ 3 * y.val : ℕ) : _)
  have modulus : q ^ (n + 3) = q ^ 3 * q ^ n := by rw [pow_add, mul_comm]
  have scaleNat (t : ℕ) : scale (t : ZMod (q ^ n)) = ((q ^ 3 * t : ℕ) : _) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    rw [ZMod.val_natCast, modulus]
    exact (Nat.mod_modEq t _).mul_left' _
  have injective : Function.Injective scale := by
    intro x y same
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).1 same
    rw [modulus] at h
    have cancel := Nat.ModEq.mul_left_cancel' (pow_ne_zero 3 hq.ne_zero) h
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).2 cancel
  have nonunit (t : ℕ) : ¬ IsUnit (t : ZMod (q ^ (n + 3))) ↔ q ∣ t := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      hq.coprime_iff_not_dvd, not_not]
  have image : {y : ZMod (q ^ (n + 3)) | ∃ x : ZMod (q ^ (n + 3)), ¬ IsUnit x ∧ x ^ 3 = y} =
      scale '' (Set.range fun x : ZMod (q ^ n) => x ^ 3) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hd : q ∣ x.val := (nonunit _).1 (by simpa only [ZMod.natCast_zmod_val] using hx)
      obtain ⟨t, ht⟩ := hd
      refine ⟨(t : ZMod (q ^ n)) ^ 3, ⟨_, rfl⟩, ?_⟩
      rw [← Nat.cast_pow, scaleNat, ← ZMod.natCast_zmod_val x, ht, ← Nat.cast_pow, mul_pow]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨((q * x.val : ℕ) : _), (nonunit _).2 (dvd_mul_right _ _), ?_⟩
      change ((q * x.val : ℕ) : ZMod (q ^ (n + 3))) ^ 3 = scale (x ^ 3)
      conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, scaleNat]
      rw [← Nat.cast_pow, mul_pow]
  rw [image, Nat.card_image_of_injective injective]
  rfl

/-- Removing one block of three powers leaves exactly the unit cube stratum. -/
theorem cubeRecurrence (q n : ℕ) (hq : q.Prime) (hr : q % 3 = 2) :
    cubes (q ^ (n + 3)) = q ^ (n + 2) * (q - 1) + cubes (q ^ n) := by
  let : NeZero (q ^ (n + 3)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have units : Nat.card (ZMod (q ^ (n + 3)))ˣ = q ^ (n + 2) * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hq (by omega)]
    rfl
  have cq : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have cp : (q - 1).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have cop : (Nat.card (ZMod (q ^ (n + 3)))ˣ).Coprime 3 := units ▸ (cq.pow_left _).mul_left cp
  have cover : Set.range (fun u : (ZMod (q ^ (n + 3)))ˣ => u ^ 3) = Set.univ :=
    Set.range_eq_univ.mpr (powCoprime cop).surjective
  rw [L4_cubes_decomp, cover, Nat.card_univ, units, nonunitCubeCount _ _ hq]

private theorem cubeBaseOne (q : ℕ) (hq : q.Prime) (hr : q % 3 = 2) : cubes q = q := by
  have lo := (powerBounds q 1 hq hr (by decide)).1
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at lo
  have hi := L2_cubes_le q hq.pos
  have := hq.pos
  omega

private theorem cubeBaseTwo (q : ℕ) (hq : q.Prime) (hr : q % 3 = 2) :
    cubes (q ^ 2) = q * (q - 1) + 1 := by
  have ⟨lo, hi⟩ := powerBounds q 2 hq hr (by decide)
  exact le_antisymm (by simpa using hi (by decide)) (by simpa using lo)

/-- The closed form has a single denominator and one correction per exponent class. -/
theorem cubePowerScaled (q e : ℕ) (hq : q.Prime) (hr : q % 3 = 2) :
    (q ^ 2 + q + 1) * cubes (q ^ e) = q ^ (e + 2) +
      (if e % 3 = 0 then q + 1 else if e % 3 = 1 then q ^ 2 + q else q ^ 2 + 1) := by
  have pred : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_lt.le
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => simp [L1_cubes_one, Nat.add_assoc]
    | 1 => simp [cubeBaseOne q hq hr]; ring
    | 2 => simp [cubeBaseTwo q hq hr]; nlinarith only [congrArg (fun t => q ^ 3 * t) pred,
        congrArg (fun t => q ^ 2 * t) pred, congrArg (fun t => q * t) pred]
    | n + 3 =>
      have prev := ih n (by omega)
      rw [cubeRecurrence q n hq hr, mul_add, prev, show (n + 3) % 3 = n % 3 by omega,
        show n + 3 + 2 = (n + 2) + 3 by omega, pow_add q (n + 2) 3]
      have step : (q ^ 2 + q + 1) * (q - 1) + 1 = q ^ 3 := by
        nlinarith only [congrArg (fun t => q ^ 2 * t) pred, congrArg (fun t => q * t) pred, pred]
      nlinarith only [congrArg (fun t => q ^ (n + 2) * t) step]

/-- Numeric evaluation on a cofactor supported on primes congruent to 2 modulo 3. -/
theorem cubeProduct (m : ℕ) (hm : m ≠ 0) (labels : ∀ q ∈ m.primeFactors, q % 3 = 2) :
    cubes m = ∏ q ∈ m.primeFactors, let e := m.factorization q;
      (q ^ (e + 2) + (if e % 3 = 0 then q + 1 else if e % 3 = 1 then q ^ 2 + q else q ^ 2 + 1)) /
        (q ^ 2 + q + 1) := by
  rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one hm]
  apply Finset.prod_congr rfl
  intro q hq
  dsimp only
  have eqn := cubePowerScaled q (m.factorization q) (Nat.prime_of_mem_primeFactors hq) (labels q hq)
  rw [← eqn, Nat.mul_div_right _ (by positivity)]

/-- The coefficient of the unknown last prime power is a `q`-adic unit. -/
private theorem recoverExponent (q e M A T : ℕ) (hq : q.Prime) (hM : ¬ q ∣ M)
    (equation : ((M : ℤ) * (q ^ 2 + q + 1) - A * q ^ 2) * q ^ e =
      A * (T : ℤ) - 2 * (q ^ 2 + q + 1)) :
    (A * (T : ℤ) - 2 * (q ^ 2 + q + 1)).natAbs.factorization q = e := by
  let coeff : ℤ := (M : ℤ) * (q ^ 2 + q + 1) - A * q ^ 2
  have unit : ¬ q ∣ coeff.natAbs := by
    intro h
    obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr h
    dsimp [coeff] at hu
    apply hM
    apply Int.natCast_dvd_natCast.mp
    refine ⟨u - (M : ℤ) * (q + 1) + A * q, ?_⟩
    linear_combination hu
  have nonzero : coeff.natAbs ≠ 0 := fun hz => unit (hz ▸ dvd_zero _)
  change coeff * (q : ℤ) ^ e = _ at equation
  have absolute := congrArg Int.natAbs equation
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at absolute
  rw [← absolute, Nat.factorization_mul nonzero (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd unit, Nat.factorization_pow_self hq, zero_add]

private theorem residualEquation (q e M A T C : ℕ)
    (scaled : (q ^ 2 + q + 1) * C = q ^ (e + 2) + T) (total : A * C = M * q ^ e + 2) :
    ((M : ℤ) * (q ^ 2 + q + 1) - A * q ^ 2) * q ^ e =
      A * (T : ℤ) - 2 * (q ^ 2 + q + 1) := by
  rw [pow_add] at scaled
  zify at scaled total
  linear_combination (A : ℤ) * scaled - ((q : ℤ) ^ 2 + q + 1) * total

private theorem squareDividesResidual (q e M A T : ℕ) (he : 2 ≤ e)
    (equation : ((M : ℤ) * (q ^ 2 + q + 1) - A * q ^ 2) * q ^ e =
      A * (T : ℤ) - 2 * (q ^ 2 + q + 1)) :
    (q : ℤ) ^ 2 ∣ A * (T : ℤ) - 2 * (q ^ 2 + q + 1) := by
  rw [← equation]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _

private theorem residueZero (q A : ℕ)
    (divides : (q : ℤ) ^ 2 ∣ A * (q + 1 : ℤ) - 2 * (q ^ 2 + q + 1)) :
    2 ≡ A [MOD q ^ 2] := by
  obtain ⟨u, hu⟩ := divides
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  refine ⟨(A : ℤ) - 2 + (u + 2) * (1 - q), ?_⟩
  linear_combination (1 - (q : ℤ)) * hu

private theorem residueTwo (q A : ℕ)
    (divides : (q : ℤ) ^ 2 ∣ A * ((q : ℤ) ^ 2 + 1) - 2 * (q ^ 2 + q + 1)) :
    2 + 2 * q ≡ A [MOD q ^ 2] := by
  obtain ⟨u, hu⟩ := divides
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  refine ⟨u - (A - 2 : ℤ), ?_⟩
  linear_combination hu

private theorem impossibleResidueOne (q A : ℕ) (hq : 2 < q)
    (divides : (q : ℤ) ^ 2 ∣ A * ((q : ℤ) ^ 2 + q) - 2 * (q ^ 2 + q + 1)) : False := by
  obtain ⟨u, hu⟩ := divides
  have h : (q : ℤ) ∣ 2 := by
    refine ⟨(A - 2 : ℤ) * (q + 1) - u * q, ?_⟩
    linear_combination -hu
  have hnat : q ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by decide : 0 < 2) hnat
  omega

private theorem finitePrime (q A j : ℕ) (hq : q.Prime) (hA : 2 < A)
    (residue : 2 + j * q ≡ A [MOD q ^ 2]) : q ∈ (A - 2).primeFactors := by
  have base : 2 ≡ 2 + j * q [MOD q] := by
    apply (Nat.modEq_iff_dvd' (by omega)).2
    simp
  have reduced := residue.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
  exact Nat.mem_primeFactors.mpr ⟨hq, (base.trans reduced).dvd', by omega⟩

/-- Every odd prime factor of a hypothetical equality avoids exponent class one. -/
theorem exponentRestriction (p b r : ℕ) (hb : b ≠ 0) (hr : r ∈ b.primeFactors)
    (large : 2 < r) (label : r % 3 = 2) (total : (p + 2) * cubes b = p * b + 2) :
    b.factorization r % 3 ≠ 1 := by
  intro rem1
  have scaled := cubePowerScaled r (b.factorization r) (Nat.prime_of_mem_primeFactors hr) label
  simp only [rem1, if_true] at scaled
  rw [pow_add] at scaled
  have reduced := congrArg (fun t : ℕ => (t : ZMod r)) scaled
  push_cast at reduced
  simp only [ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, one_mul, mul_zero] at reduced
  have localDiv := (ZMod.natCast_eq_zero_iff _ r).mp reduced
  have whole : r ∣ cubes b := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one hb,
      Nat.prod_factorization_eq_prod_primeFactors]
    exact localDiv.trans (Finset.dvd_prod_of_mem (fun t => cubes (t ^ b.factorization t)) hr)
  have left : r ∣ (p + 2) * cubes b := dvd_mul_of_dvd_right whole _
  rw [total] at left
  have two := (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) p)).mp left
  exact (not_le.mpr large) (Nat.le_of_dvd (by decide) two)

private theorem boundFromParity (q A c : ℕ) (odd : Odd A) (even : Even c) (small : c < q ^ 2)
    (res : c ≡ A [MOD q ^ 2]) : q ^ 2 ≤ A := by
  by_contra! h
  obtain ⟨u, hu⟩ := odd
  obtain ⟨v, hv⟩ := even
  have same : c = A := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h] using res
  omega

/-- Two distinct admissible square divisors already contribute at least `5²·11²`. -/
private theorem cofactorMinimum (m p q : ℕ) (hm : m ≠ 0) (count : 2 ≤ m.primeFactors.card) (hp : 7 ≤ p)
    (support : ∀ r ∈ m.primeFactors, r % 3 = 2 ∧ r ^ 2 ∣ m ∧ p < 2 * r ∧ r < q) : 3025 ≤ m := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp count
  have bounds (r : ℕ) (hr : r ∈ m.primeFactors) : 5 ≤ r ∧ (r ≠ 5 → 11 ≤ r) := by
    obtain ⟨label, _, above, _⟩ := support r hr
    have prime := Nat.prime_of_mem_primeFactors hr
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega)
    omega
  have primeX := Nat.prime_of_mem_primeFactors hx
  have primeY := Nat.prime_of_mem_primeFactors hy
  have pair := (((Nat.coprime_primes primeX primeY).mpr hxy).pow 2 2).mul_dvd_of_dvd_of_dvd
    (support x hx).2.1 (support y hy).2.1
  have high := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pair
  have bx := bounds x hx
  have by' := bounds y hy
  by_cases smallX : x = 5
  · have largeY := by'.2 (by omega)
    have yy : 11 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left largeY _
    subst x
    omega
  · have largeX := bx.2 smallX
    have low := Nat.mul_le_mul (Nat.pow_le_pow_left largeX 2) (Nat.pow_le_pow_left by'.1 2)
    omega

private theorem smallestCofactorImpossible (p q : ℕ) (hp3 : p % 3 = 1)
    (seven : 7 ≤ p) (support : ∀ r ∈ (3025 : ℕ).primeFactors,
      r % 3 = 2 ∧ r ^ 2 ∣ 3025 ∧ p < 2 * r ∧ r < q)
    (divisor : q ∈ ((p + 2) * cubes 3025 - 2).primeFactors)
    (bound : q ^ 2 ≤ (p + 2) * cubes 3025) : False := by
  have h5 : 5 ∈ (3025 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have h11 : 11 ∈ (3025 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have low := (support 5 h5).2.2.1
  have high := (support 11 h11).2.2.2
  have hval : cubes 3025 = 2331 := by
    rw [show (3025 : ℕ) = 5 ^ 2 * 11 ^ 2 by decide,
      L3_cubes_mul _ _ (by decide), cubeBaseTwo 5 (by decide) (by decide),
      cubeBaseTwo 11 (by decide) (by decide)]
  have eqp : p = 7 := by omega
  subst p
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp divisor
  rw [hval] at divides bound
  change q ∣ 11 * 1907 at divides
  rcases prime.dvd_mul.mp divides with first | last
  · have := Nat.le_of_dvd (by decide : 0 < 11) first
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq prime (by norm_num : Nat.Prime 1907)).mp last
    subst q
    norm_num at bound

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1_H2_R1.H2 := by
  intro zero two p b hp hp3 hb odd labels many equality
  have nonempty : b.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := b.primeFactors.max' nonempty
  have member : q ∈ b.primeFactors := Finset.max'_mem _ _
  obtain ⟨hq, qb, _⟩ := Nat.mem_primeFactors.mp member
  obtain ⟨q3, square, pq⟩ := labels q hq qb
  have seven := prime_ge_seven p hp hp3
  obtain ⟨e, m, positive, missing, shape, cop⟩ := split_pow q b hq (by omega) qb
  have m0 : m ≠ 0 := by rintro rfl; simp_all
  have he : 2 ≤ e := by
    by_contra! hsmall
    have one : e = 1 := by omega
    rw [shape, one, pow_one, pow_two] at square
    exact missing ((Nat.mul_dvd_mul_iff_left hq.pos).mp square)
  have mf : q ∉ m.primeFactors := fun h => missing (Nat.dvd_of_mem_primeFactors h)
  have size : 2 ≤ m.primeFactors.card := by
    rw [shape, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) m0,
      Nat.primeFactors_prime_pow (by omega) hq, Finset.singleton_union, Finset.card_insert_of_notMem mf] at many
    omega
  have mOdd := (Nat.odd_mul.mp (shape ▸ odd)).2
  have support : ∀ r ∈ m.primeFactors, r % 3 = 2 ∧ r ^ 2 ∣ m ∧ p < 2 * r ∧ r < q := by
    intro r hr
    obtain ⟨prime, divisor, _⟩ := Nat.mem_primeFactors.mp hr
    have rb : r ∣ b := shape ▸ dvd_mul_of_dvd_right divisor _
    have rn : r ≠ q := fun h => mf (h ▸ hr)
    have small : r ≤ q := Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨prime, rb, by omega⟩)
    obtain ⟨res, sqr, ps⟩ := labels r prime rb
    have cp := ((Nat.coprime_primes prime hq).mpr rn).pow 2 e
    exact ⟨res, cp.dvd_of_dvd_mul_left (shape ▸ sqr), ps, lt_of_le_of_ne small rn⟩
  have exponents : ∀ r ∈ m.primeFactors, m.factorization r % 3 ≠ 1 := by
    intro r hr
    obtain ⟨label, _, rangeP, ltq⟩ := support r hr
    have prime := Nat.prime_of_mem_primeFactors hr
    have rb : r ∣ b := shape ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
    have nr : ¬ r ∣ q ^ e := fun h => (ne_of_lt ltq) ((Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow h))
    have rest := exponentRestriction p b r (by omega) (Nat.mem_primeFactors.mpr ⟨prime, rb, by omega⟩)
      (by omega) label equality
    rwa [shape, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) m0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nr, zero_add] at rest
  let A := (p + 2) * cubes m
  have total : A * cubes (q ^ e) = (p * m) * q ^ e + 2 := by
    rw [shape, L3_cubes_mul _ _ cop] at equality
    dsimp [A]
    linear_combination equality
  have large : 2 < A := by
    have pos : 0 < cubes m := by
      by_contra! h
      simp [A, show cubes m = 0 by omega] at total
    dsimp [A]
    nlinarith
  have unit : ¬ q ∣ p * m := by
    intro divides
    rcases hq.dvd_mul.mp divides with divides | divides
    · have same := (Nat.prime_dvd_prime_iff_eq hq hp).mp divides
      omega
    · exact missing divides
  have oddA : Odd A := ((hp.odd_of_ne_two (by omega)).add_even (by decide : Even 2)).mul (oddCubes m mOdd)
  have qlarge : 4 ≤ q := by omega
  have width : 2 + 2 * q < q ^ 2 := by nlinarith [Nat.mul_le_mul_right q qlarge]
  have minimum := cofactorMinimum m p q m0 size seven support
  have strictMinimum (divisor : q ∈ (A - 2).primeFactors) (bound : q ^ 2 ≤ A) : 3025 < m := by
    by_contra! le
    have same : m = 3025 := by omega
    subst m
    exact smallestCofactorImpossible p q hp3 seven support divisor bound
  have scaled := cubePowerScaled q e hq q3
  have product := cubeProduct m m0 (fun r hr => (support r hr).1)
  have zcase := zero m p q mOdd size hp hp3 support exponents q3 pq
  have tcase := two m p q mOdd size hp hp3 support exponents q3 pq
  dsimp only at zcase tcase
  simp only [Nat.prod_factorization_eq_prod_primeFactors] at zcase tcase
  rw [← product] at zcase tcase
  rw [show (p + 2) * cubes m = A from rfl] at zcase tcase
  by_cases rem0 : e % 3 = 0
  · simp only [rem0, if_pos] at scaled
    have eqn := residualEquation _ _ _ _ _ _ scaled total
    have squareD := squareDividesResidual _ _ _ _ _ he eqn
    have exponent := recoverExponent _ _ _ _ _ hq unit eqn
    push_cast at eqn squareD exponent
    have res := residueZero _ _ squareD
    have primeDiv := finitePrime q A 0 hq large (by simpa using res)
    have radius := boundFromParity q A 2 oddA (by decide) (by omega) res
    apply zcase primeDiv res (strictMinimum primeDiv radius) radius (exponent.symm ▸ he) (exponent.symm ▸ rem0)
    rw [exponent, Nat.cast_mul]
    exact eqn
  · by_cases rem1 : e % 3 = 1
    · simp only [rem1, if_true] at scaled
      have eqn := residualEquation _ _ _ _ _ _ scaled total
      have squareD := squareDividesResidual _ _ _ _ _ he eqn
      push_cast at squareD
      exact impossibleResidueOne q A (by omega) squareD
    · have rem2 : e % 3 = 2 := by omega
      simp only [rem0, rem1, if_false] at scaled
      have eqn := residualEquation _ _ _ _ _ _ scaled total
      have squareD := squareDividesResidual _ _ _ _ _ he eqn
      have exponent := recoverExponent _ _ _ _ _ hq unit eqn
      push_cast at eqn squareD exponent
      have res := residueTwo _ _ squareD
      have primeDiv := finitePrime q A 2 hq large res
      have radius := boundFromParity q A (2 + 2 * q) oddA ⟨q + 1, by omega⟩ width res
      apply tcase primeDiv res (strictMinimum primeDiv radius) radius (exponent.symm ▸ he) (exponent.symm ▸ rem2)
      rw [exponent, Nat.cast_mul]
      exact eqn

end OMA.R_oeis_a123365_R1_H2_R1_H2_R1
