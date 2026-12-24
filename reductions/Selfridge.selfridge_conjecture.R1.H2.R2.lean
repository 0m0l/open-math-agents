import OMAReductions.R_Selfridge_selfridge_conjecture_R1

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2

def H1 : Prop :=
  ∀ prime : ℕ, prime.Prime → prime ≠ 2 → (prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5]) →
    (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) → ¬ prime ^ 3 ∣ (prime + 1).fib

def H2 : Prop :=
  ∀ candidate : ℕ, 10000 < candidate → ¬ IsPrimePow candidate → Odd candidate →
    (candidate ≡ 2 [MOD 5] ∨ candidate ≡ 3 [MOD 5]) →
    (∀ index : ℕ, index.Prime → 2 < index →
      candidate.Coprime (2 ^ index - 1) ∨ candidate.Coprime index.fib) →
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ candidate ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) (candidate - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) (candidate + 1)).fib)

theorem powIndex {candidate index divisor : ℕ} (test : Selfridge.IsSelfridge candidate)
    (primeIndex : index.Prime) (large : 1 < divisor) (factor : divisor ∣ candidate)
    (sequence : divisor ∣ 2 ^ index - 1) : index ∣ candidate - 1 := by
  by_contra absent
  have coprime := primeIndex.coprime_iff_not_dvd.mpr absent
  have shared := Nat.dvd_gcd sequence (factor.trans test.pow_2.symm.dvd')
  rw [Nat.pow_sub_one_gcd_pow_sub_one, coprime.gcd_eq_one] at shared
  norm_num at shared
  omega

theorem fibIndex {candidate index divisor : ℕ} (test : Selfridge.IsSelfridge candidate)
    (primeIndex : index.Prime) (large : 1 < divisor) (factor : divisor ∣ candidate)
    (sequence : divisor ∣ index.fib) : index ∣ candidate + 1 := by
  by_contra absent
  have coprime := primeIndex.coprime_iff_not_dvd.mpr absent
  have shared := Nat.dvd_gcd sequence (factor.trans (Nat.modEq_zero_iff_dvd.mp test.fib))
  rw [← Nat.fib_gcd, coprime.gcd_eq_one, Nat.fib_one] at shared
  exact (by omega : divisor ≠ 1) (Nat.dvd_one.mp shared)

theorem forbiddenPair {candidate index left right : ℕ} (test : Selfridge.IsSelfridge candidate)
    (primeIndex : index.Prime) (oddIndex : 2 < index) (largeLeft : 1 < left) (largeRight : 1 < right)
    (leftSequence : left ∣ 2 ^ index - 1) (rightSequence : right ∣ index.fib) :
    ¬ (left ∣ candidate ∧ right ∣ candidate) := by
  rintro ⟨leftFactor, rightFactor⟩
  have lower := powIndex test primeIndex largeLeft leftFactor leftSequence
  have upper := fibIndex test primeIndex largeRight rightFactor rightSequence
  obtain ⟨half, oddEquation⟩ := test.is_odd
  have gap : candidate + 1 - (candidate - 1) = 2 := by omega
  have divides := Nat.dvd_sub upper lower
  rw [gap] at divides
  exact (not_le.mpr oddIndex) (Nat.le_of_dvd (by decide) divides)

theorem primeIndexSieve {candidate index : ℕ} (test : Selfridge.IsSelfridge candidate)
    (primeIndex : index.Prime) (oddIndex : 2 < index) :
    candidate.Coprime (2 ^ index - 1) ∨ candidate.Coprime index.fib := by
  by_contra! both
  let left := candidate.gcd (2 ^ index - 1)
  let right := candidate.gcd index.fib
  obtain ⟨half, equation⟩ := test.is_odd
  have positive : 0 < candidate := by omega
  have positiveLeft : 0 < left := Nat.gcd_pos_of_pos_left _ positive
  have positiveRight : 0 < right := Nat.gcd_pos_of_pos_left _ positive
  have notLeft : left ≠ 1 := both.1
  have notRight : right ≠ 1 := both.2
  exact forbiddenPair test primeIndex oddIndex (by omega : 1 < left) (by omega : 1 < right)
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_left _ _⟩

theorem primePowerFermat {candidate prime exponent : ℕ} (odd : Odd candidate)
    (primality : prime.Prime) (factor : prime ^ (exponent + 1) ∣ candidate)
    (fermat : 2 ^ (candidate - 1) ≡ 1 [MOD prime ^ (exponent + 1)]) :
    2 ^ (prime - 1) ≡ 1 [MOD prime ^ (exponent + 1)] := by
  have baseFactor : prime ∣ candidate := (dvd_pow_self prime (by omega : exponent + 1 ≠ 0)).trans factor
  have oddPrime : prime ≠ 2 := by
    rintro rfl
    obtain ⟨half, equation⟩ := odd
    omega
  have coprimeTwo : Nat.Coprime 2 prime :=
    (primality.coprime_iff_not_dvd.mpr (fun divides => oddPrime
      ((Nat.prime_dvd_prime_iff_eq primality Nat.prime_two).mp divides))).symm
  obtain ⟨half, equation⟩ := odd
  have coprimePre : prime.Coprime (candidate - 1) := by
    apply primality.coprime_iff_not_dvd.mpr
    intro divides
    have difference := Nat.dvd_sub baseFactor divides
    have one : candidate - (candidate - 1) = 1 := by omega
    rw [one] at difference
    exact primality.not_dvd_one difference
  let quantity : ZMod (prime ^ (exponent + 1)) := 2
  have period (index : ℕ) : 2 ^ index ≡ 1 [MOD prime ^ (exponent + 1)] ↔ orderOf quantity ∣ index := by
    rw [← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
    simp [quantity]
  have euler := Nat.ModEq.pow_totient (coprimeTwo.pow_right (exponent + 1))
  rw [Nat.totient_prime_pow_succ primality exponent] at euler
  have pre := (period _).mp fermat
  have cancel := (coprimePre.symm.of_dvd_left pre).pow_right exponent
  exact (period _).mpr (cancel.dvd_of_dvd_mul_left ((period _).mp euler))

open QuadraticAlgebra

theorem goldenRelation {ring : Type*} [CommRing ring] :
    (omega : QuadraticAlgebra ring 1 1) ^ 2 = omega + 1 := by
  simp [sq, omega_mul_omega_eq_add, add_comm]

theorem fibIm {ring : Type*} [CommRing ring] (index : ℕ) :
    ((omega : QuadraticAlgebra ring 1 1) ^ index).im = (index.fib : ring) := by
  induction index using Nat.twoStepInduction with
  | zero => simp [im_one]
  | one => simp
  | more index left right =>
    rw [pow_add, goldenRelation, mul_add, mul_one, ← pow_succ, im_add, right, left, Nat.fib_add_two, Nat.cast_add]
    exact add_comm _ _

theorem liftFibonacci {base times index : ℕ} (small : times ∣ base) (factor : base ∣ index.fib) :
    base * times ∣ (index * times).fib := by
  let ring := ZMod (base * times)
  let extension := QuadraticAlgebra ring 1 1
  let root : extension := omega
  let scalar := algebraMap ring extension (root ^ index).re
  obtain ⟨quotient, product⟩ := factor
  let term : extension := (base : extension) * ((quotient : extension) * root)
  have decomposition : root ^ index = scalar + term := by
    apply QuadraticAlgebra.ext
    · simp [scalar, term, root, extension, ring]
    · simp [scalar, term, root, extension, ring, fibIm, product]
  have vanishes (amount : ℕ) (multiple : base * times ∣ amount) : (amount : extension) = 0 := by
    have zero : (amount : ring) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr multiple
    simpa [extension, ring] using congrArg (algebraMap ring extension) zero
  have baseSquare : (base : extension) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact vanishes _ (by simpa [sq] using mul_dvd_mul_left base small)
  have baseTimes : (base : extension) * (times : extension) = 0 := by
    rw [← Nat.cast_mul]
    exact vanishes _ dvd_rfl
  have termSquare : term ^ 2 = 0 := by simp [term, mul_pow, baseSquare]
  have correction : scalar ^ (times - 1) * term * times = 0 := by
    dsimp only [term]
    linear_combination (scalar ^ (times - 1) * ((quotient : extension) * root)) * baseTimes
  have expansion := sq_dvd_add_pow_sub_sub term scalar times
  rw [termSquare, zero_dvd_iff, ← decomposition, correction, sub_zero, sub_eq_zero, ← pow_mul] at expansion
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← fibIm, show (omega : extension) = root from rfl, expansion]
  simp only [scalar, ← map_pow]; rfl

theorem liftFibonacciPower {prime index : ℕ} (initial : prime ∣ index.fib) (level : ℕ) :
    prime ^ (level + 1) ∣ (index * prime ^ level).fib := by
  induction level with
  | zero => simpa using initial
  | succ level prior =>
    have lifted := liftFibonacci (dvd_pow_self prime (by omega : level + 1 ≠ 0)) prior
    simpa only [pow_succ prime (level + 1), pow_succ prime level, mul_assoc] using lifted

theorem contractFibonacci {prime index full : ℕ} (level : ℕ) (initial : prime ∣ index.fib)
    (test : prime ^ (level + 1) ∣ full.fib) (coprime : Nat.Coprime prime full) :
    prime ^ (level + 1) ∣ (index.gcd full).fib := by
  have joint := Nat.dvd_gcd (liftFibonacciPower initial level) test
  rw [← Nat.fib_gcd, Nat.Coprime.gcd_mul_right_cancel index (coprime.pow_left level)] at joint
  exact joint

theorem universalFibIndex {prime : ℕ} (primality : prime.Prime) (oddPrime : prime ≠ 2)
    (notFive : prime ≠ 5) : prime ∣ (prime ^ 2 - 1).fib := by
  let : Fact prime.Prime := ⟨primality⟩
  let field := ZMod prime
  let extension := QuadraticAlgebra field 1 1
  let : CharP extension prime := charP_of_injective_algebraMap
    (R := field) (A := extension) QuadraticAlgebra.algebraMap_injective prime
  let root : extension := omega
  let discriminant : extension := 2 * root - 1
  have baseTwo : (2 : field) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod prime) = 0
    exact fun zero => oddPrime ((Nat.prime_dvd_prime_iff_eq primality Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have baseFive : (5 : field) ≠ 0 := by
    change ¬ ((5 : ℕ) : ZMod prime) = 0
    exact fun zero => notFive ((Nat.prime_dvd_prime_iff_eq primality (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have rootSquare : root ^ 2 = root + 1 := goldenRelation
  have discSquare : discriminant ^ 2 = 5 := by
    dsimp only [discriminant]
    linear_combination 4 * rootSquare
  have fiveFermat : (5 : extension) ^ (prime - 1) = 1 := by
    have fermat := ZMod.pow_card_sub_one_eq_one baseFive
    simpa only [map_pow, map_one, map_ofNat] using congrArg (algebraMap field extension) fermat
  obtain ⟨half, representation⟩ := primality.odd_of_ne_two oddPrime
  have powerShape : prime ^ 2 = 2 * ((prime - 1) * (half + 1)) + 1 := by
    have predecessor : prime - 1 = 2 * half := by omega
    rw [predecessor, representation]
    ring
  have discFixed : discriminant ^ (prime ^ 2) = discriminant := by
    rw [powerShape, pow_succ, pow_mul, discSquare, pow_mul, fiveFermat, one_pow, one_mul]
  have twoFixed : (2 : extension) ^ prime = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap field extension) (ZMod.pow_card (2 : field))
  have twoUnit : IsUnit (2 : extension) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr baseTwo).map (algebraMap field extension)
  have discRule : discriminant ^ (prime ^ 2) = 2 * root ^ (prime ^ 2) - 1 := by
    dsimp only [discriminant]
    rw [sq prime, pow_mul, sub_pow_char, mul_pow, one_pow, twoFixed, sub_pow_char, mul_pow, one_pow, twoFixed, ← pow_mul]
  have rootFixed : root ^ (prime ^ 2) = root := by
    apply twoUnit.mul_left_cancel
    dsimp only [discriminant] at discFixed
    linear_combination discRule.symm + discFixed
  have inverse : root * (root - 1) = 1 := by linear_combination rootSquare
  have positive : 1 ≤ prime ^ 2 := Nat.one_le_pow _ _ primality.pos
  have rootPeriod : root ^ (prime ^ 2 - 1) = 1 := by
    calc
      _ = (root ^ (prime ^ 2 - 1) * root) * (root - 1) := by rw [mul_assoc, inverse, mul_one]
      _ = root * (root - 1) := by rw [← pow_succ, Nat.sub_add_cancel positive, rootFixed]
      _ = 1 := inverse
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← fibIm, show (omega : extension) = root from rfl, rootPeriod]; rfl

theorem ordinaryPrime {candidate prime : ℕ} (test : Selfridge.IsSelfridge candidate)
    (factor : prime ∣ candidate) (primality : prime.Prime) : prime ≠ 2 ∧ prime ≠ 5 := by
  constructor
  · rintro rfl
    obtain ⟨half, equal⟩ := test.is_odd
    omega
  · rintro rfl
    have residues := test.mod_5
    unfold Nat.ModEq at residues
    omega

theorem localEquivalence {candidate prime : ℕ} (odd : Odd candidate) (primality : prime.Prime)
    (oddPrime : prime ≠ 2) (notFive : prime ≠ 5) (exponent : ℕ) (factor : prime ^ (exponent + 1) ∣ candidate) :
    ((2 ^ (candidate - 1) ≡ 1 [MOD prime ^ (exponent + 1)]) ∧ prime ^ (exponent + 1) ∣ (candidate + 1).fib) ↔
    (2 ^ (Nat.gcd (prime - 1) (candidate - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∧
    prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) (candidate + 1)).fib := by
  have baseFactor := (dvd_pow_self prime (by omega : exponent + 1 ≠ 0)).trans factor
  constructor
  · rintro ⟨fermat, fibonacci⟩
    constructor
    · have narrow := (primePowerFermat odd primality factor fermat).symm.dvd'
      have both := Nat.dvd_gcd narrow fermat.symm.dvd'
      rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
      have positive : 1 ≤ 2 ^ (Nat.gcd (prime - 1) (candidate - 1)) := Nat.one_le_pow _ _ (by decide)
      exact (Nat.modEq_of_dvd' positive both).symm
    · have coprime : prime.Coprime (candidate + 1) := by
        apply primality.coprime_iff_not_dvd.mpr
        intro divides
        have gap := Nat.dvd_sub divides baseFactor
        simp at gap
        exact primality.ne_one gap
      exact contractFibonacci exponent (universalFibIndex primality oddPrime notFive) fibonacci coprime
  · rintro ⟨fermat, fibonacci⟩
    refine ⟨?_, fibonacci.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_right _ _))⟩
    obtain ⟨multiple, equal⟩ := Nat.gcd_dvd_right (prime - 1) (candidate - 1)
    calc
      _ = (2 ^ (Nat.gcd (prime - 1) (candidate - 1))) ^ multiple := by rw [← pow_mul, ← equal]
      _ ≡ 1 ^ multiple [MOD prime ^ (exponent + 1)] := fermat.pow multiple
      _ = 1 := one_pow _

theorem localTests {candidate prime : ℕ} (test : Selfridge.IsSelfridge candidate)
    (primality : prime.Prime) (exponent : ℕ) (factor : prime ^ (exponent + 1) ∣ candidate) :
    (2 ^ (Nat.gcd (prime - 1) (candidate - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∧
    prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) (candidate + 1)).fib := by
  have baseFactor := (dvd_pow_self prime (by omega : exponent + 1 ≠ 0)).trans factor
  obtain ⟨oddPrime, notFive⟩ := ordinaryPrime test baseFactor primality
  exact (localEquivalence test.is_odd primality oddPrime notFive exponent factor).mp
    ⟨Nat.ModEq.of_dvd factor test.pow_2, factor.trans (Nat.modEq_zero_iff_dvd.mp test.fib)⟩

theorem noSquareResidue {candidate : ℕ} (residues : candidate ≡ 2 [MOD 5] ∨ candidate ≡ 3 [MOD 5])
    (root : ℕ) : ¬ root ^ 2 ≡ candidate [MOD 5] := by
  intro square
  have reduced := ((Nat.mod_modEq root 5).pow 2).trans square
  have bound := Nat.mod_lt root (by decide : 0 < 5)
  rcases residues with left | right
  · have impossible := reduced.trans left
    unfold Nat.ModEq at impossible
    interval_cases root % 5 <;> norm_num at impossible
  · have impossible := reduced.trans right
    unfold Nat.ModEq at impossible
    interval_cases root % 5 <;> norm_num at impossible

theorem inertBase {base exponent : ℕ} (test : Selfridge.IsSelfridge (base ^ exponent)) :
    base ≡ 2 [MOD 5] ∨ base ≡ 3 [MOD 5] := by
  by_contra! wrong
  have bounded := Nat.mod_lt base (by decide : 0 < 5)
  have alternatives : base % 5 = 0 ∨ base % 5 = 1 ∨ base % 5 = 4 := by
    unfold Nat.ModEq at wrong
    omega
  obtain ⟨seed, congruence⟩ : ∃ seed : ℕ, seed ^ 2 ≡ base [MOD 5] := by
    rcases alternatives with zero | one | four
    · exact ⟨0, by simpa [Nat.ModEq] using zero.symm⟩
    · exact ⟨1, by simpa [Nat.ModEq] using one.symm⟩
    · exact ⟨2, by simpa [Nat.ModEq] using four.symm⟩
  apply noSquareResidue test.mod_5 (seed ^ exponent)
  calc
    _ = (seed ^ 2) ^ exponent := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≡ base ^ exponent [MOD 5] := congruence.pow exponent

theorem noSquare {candidate : ℕ} (test : Selfridge.IsSelfridge candidate) : ¬ IsSquare candidate := by
  rintro ⟨base, rfl⟩
  have residues := test.mod_5
  unfold Nat.ModEq at residues
  rw [Nat.mul_mod] at residues
  have bound := Nat.mod_lt base (by decide : 0 < 5)
  interval_cases base % 5 <;> norm_num at residues

theorem oddPowerGcd {prime exponent : ℕ} (positive : 2 ≤ prime) (odd : Odd exponent) :
    Nat.gcd (prime ^ 2 - 1) (prime ^ exponent + 1) = prime + 1 := by
  obtain ⟨half, rfl⟩ := odd
  let modulus := prime ^ 2 - 1
  have bounded : 1 ≤ prime ^ 2 := Nat.one_le_pow _ _ (by omega)
  have square : prime ^ 2 ≡ 1 [MOD modulus] := (Nat.modEq_of_dvd' bounded (dvd_rfl : modulus ∣ modulus)).symm
  have base : prime ^ (2 * half + 1) ≡ prime [MOD modulus] := by
    rw [pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using (square.pow half).mul_right prime
  have divides : prime + 1 ∣ modulus := by
    refine ⟨prime - 1, ?_⟩
    dsimp only [modulus]
    have shift : prime - 1 + 1 = prime := by omega
    nlinarith [Nat.sub_add_cancel bounded, congrArg (fun value : ℕ => (prime + 1) * value) shift]
  calc
    _ = Nat.gcd ((prime ^ (2 * half + 1) + 1) % modulus) modulus := Nat.gcd_rec _ _
    _ = Nat.gcd ((prime + 1) % modulus) modulus := congrArg (fun item : ℕ => Nat.gcd item modulus) (base.add_right 1)
    _ = Nat.gcd modulus (prime + 1) := (Nat.gcd_rec _ _).symm
    _ = prime + 1 := Nat.gcd_eq_right divides

theorem cubicConverse {prime : ℕ} (odd : Odd prime) (inert : prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5])
    (fermat : 2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) (fibonacci : prime ^ 3 ∣ (prime + 1).fib) :
    Selfridge.IsSelfridge (prime ^ 3) := by
  refine ⟨odd.pow, ?_, ?_, ?_⟩
  · rcases inert with left | right
    · exact Or.inr ((left.pow 3).trans (by decide))
    · exact Or.inl ((right.pow 3).trans (by decide))
  · have divides : prime - 1 ∣ prime ^ 3 - 1 := by
      simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one prime (one_dvd 3)
    obtain ⟨multiple, equal⟩ := divides
    rw [equal, pow_mul]
    simpa only [one_pow] using fermat.pow multiple
  · have divides : prime + 1 ∣ prime ^ 3 + 1 := by
      simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow prime 1
    exact Nat.modEq_zero_iff_dvd.mpr (fibonacci.trans (Nat.fib_dvd _ _ divides))

theorem cubicEvidence {prime exponent : ℕ} (primality : prime.Prime) (nonzero : 0 < exponent)
    (nonlinear : exponent ≠ 1) (test : Selfridge.IsSelfridge (prime ^ exponent)) :
    (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) ∧ prime ^ 3 ∣ (prime + 1).fib := by
  have odd : Odd exponent := by
    by_contra even
    obtain ⟨half, shape⟩ := Nat.not_odd_iff_even.mp even
    apply noSquare test
    exact ⟨prime ^ half, by rw [shape, pow_add]⟩
  have cubeBound : 3 ≤ exponent := by obtain ⟨half, shape⟩ := odd; omega
  have cube : prime ^ (2 + 1) ∣ prime ^ exponent := pow_dvd_pow prime cubeBound
  have localEvidence := localTests test primality 2 cube
  rw [oddPowerGcd primality.two_le odd] at localEvidence
  exact ⟨primePowerFermat test.is_odd primality cube (Nat.ModEq.of_dvd cube test.pow_2), localEvidence.2⟩

theorem collapsePurePower {prime exponent : ℕ} (primality : prime.Prime) (nonzero : 0 < exponent)
    (nonlinear : exponent ≠ 1) (test : Selfridge.IsSelfridge (prime ^ exponent)) :
    Selfridge.IsSelfridge (prime ^ 3) := by
  have baseFactor := dvd_pow_self prime nonzero.ne'
  have oddPrime := primality.odd_of_ne_two (ordinaryPrime test baseFactor primality).1
  obtain ⟨fermat, fibonacci⟩ := cubicEvidence primality nonzero nonlinear test
  exact cubicConverse oddPrime (inertBase test) fermat fibonacci

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1.H2 := by
  intro cubic mixed candidate lower test
  by_cases power : IsPrimePow candidate
  · obtain ⟨prime, exponent, primality, nonzero, equal⟩ := (isPrimePow_nat_iff candidate).mp power
    subst candidate
    by_cases linear : exponent = 1
    · simpa [linear] using primality
    have oddPrime := (ordinaryPrime test (dvd_pow_self prime nonzero.ne') primality).1
    obtain ⟨fermat, fibonacci⟩ := cubicEvidence primality nonzero linear test
    exact False.elim (cubic prime primality oddPrime (inertBase test) fermat fibonacci)
  · obtain ⟨prime, exponent, primality, factor, failure⟩ := mixed candidate lower power test.is_odd test.mod_5
      (fun _ primality odd => primeIndexSieve test primality odd)
    have verified := localTests test primality exponent factor
    exact False.elim (failure.elim (fun fail => fail verified.1) (fun fail => fail verified.2))

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2
