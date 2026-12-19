import OMAReductions.R_OeisA236998_conjecture_3_R1

/-!
For prime totals, fix the complement's prime support and solve a positive diagonal quadratic form.
The index divides its weight, and a failed quadratic-residue test rules out the entire support.
For composite totals, normalize the two summands by their gcd. Only the new primes of this scale,
not their multiplicities, affect the square test. Both descriptions recover every witness.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R2

def H1 : Prop :=
  ∀ prime : ℕ, prime.Prime → 401 < prime →
    ∃ (support : Finset ℕ) (horizontal vertical index : ℕ),
      0 < horizontal ∧ 0 < vertical ∧ 0 < index ∧ horizontal.Coprime vertical ∧
      horizontal ^ 2 < prime ∧ index ∣ (∏ factor ∈ support, factor * (factor - 1)) ∧ index ∣ vertical ^ 2 ∧
      (vertical ^ 2 / index).primeFactors = support ∧
      prime * index = (∏ factor ∈ support, factor * (factor - 1)) * horizontal ^ 2 + vertical ^ 2

def H2 : Prop :=
  ∀ total : ℕ, ¬ total.Prime → 401 < total →
    ∃ scale left right : ℕ, 0 < scale ∧ 0 < left ∧ 0 < right ∧ left.Coprime right ∧
      total = scale * (left + right) ∧
      let newcomers := ∏ factor ∈ scale.primeFactors \ right.primeFactors, factor
      IsSquare (left * right.totient * newcomers * newcomers.totient)

theorem cancelSquare {scale value : ℕ} (positive : 0 < scale) :
    IsSquare (scale ^ 2 * value) ↔ IsSquare value := by
  constructor
  · rintro ⟨root, equation⟩
    have divides : scale ^ 2 ∣ root ^ 2 := ⟨value, by simpa [pow_two] using equation.symm⟩
    obtain ⟨part, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp divides
    refine ⟨part, Nat.eq_of_mul_eq_mul_left (pow_pos positive 2) ?_⟩
    calc
      scale ^ 2 * value = (scale * part) * (scale * part) := equation
      _ = scale ^ 2 * (part * part) := by ring
  · rintro ⟨root, rfl⟩
    exact ⟨scale * root, by ring⟩

theorem supportWeight (left right : ℕ) :
    IsSquare ((∏ factor ∈ right.primeFactors, factor * (factor - 1)) * left * right) ↔
      IsSquare (left * right.totient) := by
  let radical := ∏ factor ∈ right.primeFactors, factor
  have positive : 0 < radical := Finset.prod_pos fun _ member => Nat.pos_of_mem_primeFactors member
  have equation : (∏ factor ∈ right.primeFactors, factor * (factor - 1)) * left * right =
      radical ^ 2 * (left * right.totient) := by
    rw [Finset.prod_mul_distrib]
    calc
      _ = radical * left * (right * ∏ factor ∈ right.primeFactors, (factor - 1)) := by dsimp [radical]; ring
      _ = _ := by rw [← Nat.totient_mul_prod_primeFactors]; dsimp [radical]; ring
  rw [equation]
  exact cancelSquare positive

theorem coordinates {weight left right : ℕ} (weightPos : 0 < weight) (leftPos : 0 < left)
    (rightPos : 0 < right) (primitive : left.Coprime right)
    (square : IsSquare (weight * left * right)) :
    ∃ horizontal vertical index : ℕ, 0 < horizontal ∧ 0 < vertical ∧ 0 < index ∧
      horizontal.Coprime vertical ∧ index ∣ weight ∧
      weight * horizontal ^ 2 = index * left ∧ vertical ^ 2 = index * right := by
  obtain ⟨root, equation⟩ := square
  have rootPos : 0 < root := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at equation; omega
  let common := left.gcd root
  let horizontal := left / common
  let vertical := root / common
  have commonPos : 0 < common := Nat.gcd_pos_of_pos_left _ leftPos
  have hx : horizontal * common = left := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy : vertical * common = root := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have horizontalPos : 0 < horizontal := Nat.div_pos (Nat.le_of_dvd leftPos (Nat.gcd_dvd_left _ _)) commonPos
  have verticalPos : 0 < vertical := Nat.div_pos (Nat.le_of_dvd rootPos (Nat.gcd_dvd_right _ _)) commonPos
  have slope : horizontal.Coprime vertical := Nat.coprime_div_gcd_div_gcd commonPos
  have cross : left * vertical ^ 2 = right * (weight * horizontal ^ 2) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos commonPos 2)
    calc
      _ = left * ((vertical * common) * (vertical * common)) := by ring
      _ = left * (weight * left * right) := by rw [hy, equation]
      _ = right * weight * ((horizontal * common) * (horizontal * common)) := by rw [hx]; ring
      _ = _ := by ring
  have rightDivides : right ∣ vertical ^ 2 := primitive.symm.dvd_of_dvd_mul_left ⟨_, cross⟩
  obtain ⟨index, indexEq⟩ := rightDivides
  have indexPos : 0 < index := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at indexEq; omega
  have numerator : weight * horizontal ^ 2 = index * left := by
    apply Nat.eq_of_mul_eq_mul_left rightPos
    calc
      _ = left * vertical ^ 2 := cross.symm
      _ = _ := by rw [indexEq]; ring
  have indexCoprime : index.Coprime (horizontal ^ 2) :=
    Nat.Coprime.of_dvd_left (show index ∣ vertical ^ 2 from ⟨right, by simpa [mul_comm] using indexEq⟩)
      ((slope.symm.pow_left 2).pow_right 2)
  exact ⟨horizontal, vertical, index, horizontalPos, verticalPos, indexPos, slope,
    indexCoprime.dvd_of_dvd_mul_right ⟨left, numerator⟩, numerator, by simpa [mul_comm] using indexEq⟩

theorem recoverCoordinates {weight index horizontal vertical left right : ℕ}
    (positive : 0 < index) (numerator : weight * horizontal ^ 2 = index * left)
    (denominator : vertical ^ 2 = index * right) : IsSquare (weight * left * right) := by
  apply (cancelSquare positive).mp
  refine ⟨weight * horizontal * vertical, ?_⟩
  calc
    _ = weight * (index * left) * (index * right) := by ring
    _ = _ := by rw [← numerator, ← denominator]; ring

theorem smoothTotient {scale right : ℕ} (scalePos : 0 < scale) (rightPos : 0 < right)
    (support : scale.primeFactors ⊆ right.primeFactors) :
    (scale * right).totient = scale * right.totient := by
  have same : (scale * right).primeFactors = right.primeFactors := by
    rw [Nat.primeFactors_mul scalePos.ne' rightPos.ne', Finset.union_eq_right.mpr support]
  have radicalPos : 0 < ∏ factor ∈ right.primeFactors, factor :=
    Finset.prod_pos fun _ member => Nat.pos_of_mem_primeFactors member
  apply Nat.eq_of_mul_eq_mul_left radicalPos
  calc
    _ = (scale * right).totient * ∏ factor ∈ (scale * right).primeFactors, factor := by rw [same, mul_comm]
    _ = (scale * right) * ∏ factor ∈ (scale * right).primeFactors, (factor - 1) := Nat.totient_mul_prod_primeFactors _
    _ = _ := by rw [same, mul_assoc, ← Nat.totient_mul_prod_primeFactors]; ring

theorem newcomerCriterion {scale left right : ℕ} (scalePos : 0 < scale) (rightPos : 0 < right) :
    let newcomers := ∏ factor ∈ scale.primeFactors \ right.primeFactors, factor
    IsSquare ((scale * left) * (scale * right).totient) ↔
      IsSquare (left * right.totient * newcomers * newcomers.totient) := by
  let fresh := scale.primeFactors \ right.primeFactors
  let seed := ∏ factor ∈ fresh, factor
  change _ ↔ IsSquare (left * right.totient * seed * seed.totient)
  have primes : ∀ factor ∈ fresh, Nat.Prime factor := fun _ member =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp member).1
  have seedPos : 0 < seed := Finset.prod_pos fun factor member => (primes factor member).pos
  have seedSupport : seed.primeFactors = fresh := Nat.primeFactors_prod primes
  have seedDivides : seed ∣ scale := (Finset.prod_dvd_prod_of_subset fresh scale.primeFactors
    (fun factor => factor) Finset.sdiff_subset).trans (Nat.prod_primeFactors_dvd _)
  let rest := scale / seed
  have factorization : rest * seed = scale := Nat.div_mul_cancel seedDivides
  have restPos : 0 < rest := Nat.div_pos (Nat.le_of_dvd scalePos seedDivides) seedPos
  have coprime : seed.Coprime right := by
    by_contra failure
    obtain ⟨prime, primeIs, inSeed, inRight⟩ := Nat.Prime.not_coprime_iff_dvd.mp failure
    have member := Nat.mem_primeFactors.mpr ⟨primeIs, inSeed, seedPos.ne'⟩
    rw [seedSupport] at member
    exact (Finset.mem_sdiff.mp member).2 (Nat.mem_primeFactors.mpr ⟨primeIs, inRight, rightPos.ne'⟩)
  have subset : rest.primeFactors ⊆ (seed * right).primeFactors := by
    rw [Nat.primeFactors_mul seedPos.ne' rightPos.ne', seedSupport]
    intro prime member
    obtain ⟨primeIs, dividesRest, _⟩ := Nat.mem_primeFactors.mp member
    by_cases existing : prime ∈ right.primeFactors
    · exact Finset.mem_union_right _ existing
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨primeIs, dividesRest.trans ⟨seed, factorization.symm⟩, scalePos.ne'⟩, existing⟩)
  have totientEq : (scale * right).totient = rest * (seed.totient * right.totient) := by
    calc
      _ = (rest * (seed * right)).totient := by rw [← mul_assoc, factorization]
      _ = _ := by rw [smoothTotient restPos (Nat.mul_pos seedPos rightPos) subset, Nat.totient_mul coprime]
  have scaled : scale * left * (scale * right).totient = rest ^ 2 *
      (left * right.totient * seed * seed.totient) := by rw [totientEq, ← factorization]; ring
  rw [scaled]
  exact cancelSquare restPos

theorem weightPositive (right : ℕ) :
    0 < ∏ factor ∈ right.primeFactors, factor * (factor - 1) := by
  apply Finset.prod_pos
  intro factor member
  have prime := Nat.prime_of_mem_primeFactors member
  exact Nat.mul_pos prime.pos (by have := prime.two_le; omega)

theorem primitiveObstruction {weight left right : ℕ} (primitive : left.Coprime right)
    (square : IsSquare (weight * left * right)) : IsSquare (-(weight : ZMod (left + right))) := by
  obtain ⟨root, equation⟩ := square
  have coprime : right.Coprime (left + right) := Nat.coprime_add_self_right.mpr primitive.symm
  let unit := ZMod.unitOfCoprime right coprime
  have coeUnit : (unit : ZMod (left + right)) = right := ZMod.coe_unitOfCoprime _ _
  have zero : (left : ZMod (left + right)) + right = 0 := by rw [← Nat.cast_add, ZMod.natCast_self]
  have negative : (left : ZMod (left + right)) = -right := eq_neg_of_add_eq_zero_left zero
  have castEq := congrArg (fun value : ℕ => (value : ZMod (left + right))) equation
  push_cast at castEq
  have rootEq : -(weight : ZMod (left + right)) * (unit : ZMod (left + right)) ^ 2 = (root : ZMod (left + right)) ^ 2 := by
    calc
      _ = (weight : ZMod (left + right)) * left * right := by rw [coeUnit, negative]; ring
      _ = _ := by simpa [pow_two] using castEq
  refine ⟨(root : ZMod (left + right)) * ↑unit⁻¹, ?_⟩
  calc
    _ = -(weight : ZMod (left + right)) * ((unit : ZMod (left + right)) * ↑unit⁻¹) ^ 2 := by simp
    _ = (-(weight : ZMod (left + right)) * (unit : ZMod (left + right)) ^ 2) * (↑unit⁻¹ : ZMod (left + right)) ^ 2 := by ring
    _ = _ := by rw [rootEq]; ring

theorem supportObstruction {scale left right : ℕ} (scalePos : 0 < scale) (primitive : left.Coprime right)
    (square : IsSquare ((scale * left) * (scale * right).totient)) :
    IsSquare (-(↑(∏ factor ∈ (scale * right).primeFactors, factor * (factor - 1)) : ZMod (left + right))) := by
  let weight := ∏ factor ∈ (scale * right).primeFactors, factor * (factor - 1)
  have full : IsSquare (weight * (scale * left) * (scale * right)) := (supportWeight _ _).mpr square
  have reordered : weight * (scale * left) * (scale * right) = scale ^ 2 * (weight * left * right) := by ring
  rw [reordered] at full
  exact primitiveObstruction primitive ((cancelSquare scalePos).mp full)

theorem squareProductParam {left right : ℕ} (leftPos : 0 < left) (rightPos : 0 < right) :
    IsSquare (left * right) ↔ ∃ scale horizontal vertical : ℕ,
      0 < scale ∧ 0 < horizontal ∧ 0 < vertical ∧ horizontal.Coprime vertical ∧
      left = scale * horizontal ^ 2 ∧ right = scale * vertical ^ 2 := by
  constructor
  · intro square
    let scale := left.gcd right
    let first := left / scale
    let second := right / scale
    have scalePos : 0 < scale := Nat.gcd_pos_of_pos_left _ leftPos
    have firstPos : 0 < first := Nat.div_pos (Nat.le_of_dvd leftPos (Nat.gcd_dvd_left _ _)) scalePos
    have secondPos : 0 < second := Nat.div_pos (Nat.le_of_dvd rightPos (Nat.gcd_dvd_right _ _)) scalePos
    have splitFirst : scale * first = left := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have splitSecond : scale * second = right := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have product : scale ^ 2 * (first * second) = left * right := by
      calc
        _ = (scale * first) * (scale * second) := by ring
        _ = _ := by rw [splitFirst, splitSecond]
    have primitiveSquare := (cancelSquare scalePos).mp (product.symm ▸ square)
    obtain ⟨horizontal, vertical, index, hx, hy, _, slope, divides, numerator, denominator⟩ :=
      coordinates (show 0 < 1 by decide) firstPos secondPos (Nat.coprime_div_gcd_div_gcd scalePos)
        (by simpa only [one_mul] using primitiveSquare)
    obtain rfl := Nat.dvd_one.mp divides
    refine ⟨scale, horizontal, vertical, scalePos, hx, hy, slope, ?_, ?_⟩
    · simp only [one_mul] at numerator; rw [numerator, splitFirst]
    · simp only [one_mul] at denominator; rw [denominator, splitSecond]
  · rintro ⟨scale, horizontal, vertical, _, _, _, _, rfl, rfl⟩
    exact ⟨scale * horizontal * vertical, by ring⟩

theorem primeComplementClassification {left complement : ℕ} (leftPos : 0 < left)
    (primeIs : complement.Prime)
    (oddFactors : ∀ factor : ℕ, factor.Prime → factor ∣ left + complement - 1 → factor ≠ 2 → factor % 4 = 3) :
    IsSquare (left * complement.totient) ↔ left = complement - 1 := by
  rw [Nat.totient_prime primeIs]
  constructor
  · intro square
    have totientPos : 0 < complement - 1 := by have := primeIs.two_le; omega
    obtain ⟨scale, horizontal, vertical, _, hx, hy, primitive, first, second⟩ :=
      (squareProductParam leftPos totientPos).mp square
    let reduced := horizontal ^ 2 + vertical ^ 2
    have large : 1 < reduced := by have := pow_pos hx 2; have := pow_pos hy 2; dsimp [reduced]; omega
    have divisor : reduced ∣ left + complement - 1 := by
      refine ⟨scale, ?_⟩
      calc
        _ = left + (complement - 1) := by omega
        _ = _ := by rw [first, second]; dsimp [reduced]; ring
    have residue : IsSquare (-1 : ZMod reduced) := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl primitive
    have onlyTwo : ∀ factor : ℕ, factor.Prime → factor ∣ reduced → factor = 2 := by
      intro factor factorPrime divides
      by_contra odd
      exact (Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
        (Nat.mem_primeFactors.mpr ⟨factorPrime, divides, by omega⟩) residue) (oddFactors _ factorPrime (divides.trans divisor) odd)
    have notFour : ¬4 ∣ reduced := by
      intro divides
      obtain ⟨root, equation⟩ := ZMod.isSquare_neg_one_of_dvd divides residue
      exact (show ∀ root : ZMod 4, (-1 : ZMod 4) ≠ root * root by decide) root equation
    obtain ⟨factor, factorPrime, divides⟩ := Nat.exists_prime_and_dvd (by omega : reduced ≠ 1)
    obtain rfl := onlyTwo factor factorPrime divides
    obtain ⟨half, halfEq⟩ := divides
    have halfOne : half = 1 := by
      by_contra different
      obtain ⟨factor, factorPrime, dividesHalf⟩ := Nat.exists_prime_and_dvd different
      have inReduced : factor ∣ reduced := dividesHalf.trans ⟨2, by simpa only [mul_comm half] using halfEq⟩
      obtain rfl := onlyTwo factor factorPrime inReduced
      obtain ⟨quarter, quarterEq⟩ := dividesHalf
      exact notFour ⟨quarter, by rw [halfEq, quarterEq]; ring⟩
    have small : horizontal ^ 2 + vertical ^ 2 = 2 := by simpa only [halfOne, mul_one] using halfEq
    have equal : horizontal ^ 2 = vertical ^ 2 := by have := pow_pos hx 2; have := pow_pos hy 2; omega
    rw [first, second, equal]
  · rintro rfl; exact IsSquare.mul_self _

theorem primeConverse (witnesses : ∀ prime : ℕ, prime.Prime → 401 < prime →
    ∃ left : ℕ, 0 < left ∧ left < prime ∧ IsSquare (left * (prime - left).totient)) : H1 := by
  intro prime primeIs large
  obtain ⟨left, leftPos, below, square⟩ := witnesses prime primeIs large
  let right := prime - left
  have rightPos : 0 < right := Nat.sub_pos_of_lt below
  have sum : prime = left + right := by dsimp [right]; omega
  have coprimePrime : left.Coprime prime :=
    (primeIs.coprime_iff_not_dvd.mpr (fun divides => (not_le_of_gt below) (Nat.le_of_dvd leftPos divides))).symm
  have coprime : left.Coprime right := Nat.coprime_add_self_right.mp (by simpa only [add_comm right left, ← sum] using coprimePrime)
  let weight := ∏ factor ∈ right.primeFactors, factor * (factor - 1)
  have weighted : IsSquare (weight * left * right) := (supportWeight left right).mpr square
  obtain ⟨horizontal, vertical, index, hx, hy, hi, slope, inWeight, numerator, denominator⟩ :=
    coordinates (weightPositive right) leftPos rightPos coprime weighted
  have bound : horizontal ^ 2 < prime := by
    have bounded : index * horizontal ^ 2 ≤ index * left := numerator ▸
      Nat.mul_le_mul_right (horizontal ^ 2) (Nat.le_of_dvd (weightPositive right) inWeight)
    exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left bounded hi) below
  refine ⟨right.primeFactors, horizontal, vertical, index, hx, hy, hi, slope, bound, inWeight,
    ⟨right, denominator⟩, ?_, ?_⟩
  · rw [denominator, Nat.mul_div_cancel_left _ hi]
  · change prime * index = weight * horizontal ^ 2 + vertical ^ 2
    rw [sum, numerator, denominator]; ring

theorem compositeConverse (witnesses : ∀ total : ℕ, ¬total.Prime → 401 < total →
    ∃ left : ℕ, 0 < left ∧ left < total ∧ IsSquare (left * (total - left).totient)) : H2 := by
  intro total composite large
  obtain ⟨chosen, positive, below, square⟩ := witnesses total composite large
  let complement := total - chosen
  have compPos : 0 < complement := Nat.sub_pos_of_lt below
  let scale := chosen.gcd complement
  let left := chosen / scale
  let right := complement / scale
  have scalePos : 0 < scale := Nat.gcd_pos_of_pos_left _ positive
  have leftPos : 0 < left := Nat.div_pos (Nat.le_of_dvd positive (Nat.gcd_dvd_left _ _)) scalePos
  have rightPos : 0 < right := Nat.div_pos (Nat.le_of_dvd compPos (Nat.gcd_dvd_right _ _)) scalePos
  have extractLeft : scale * left = chosen := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have extractRight : scale * right = complement := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨scale, left, right, scalePos, leftPos, rightPos, Nat.coprime_div_gcd_div_gcd scalePos, ?_, ?_⟩
  · rw [Nat.mul_add, extractLeft, extractRight]; dsimp [complement]; omega
  · exact (newcomerCriterion scalePos rightPos).mp (by simpa only [extractLeft, extractRight] using square)

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1.H2 := by
  intro primeCase compositeCase total _ _ _ _ _ _ large
  by_cases prime : total.Prime
  · obtain ⟨support, horizontal, vertical, index, hx, hy, hi, _, _, dividesWeight, dividesSquare, same, form⟩ := primeCase total prime large
    let right := vertical ^ 2 / index
    have rightPos : 0 < right := Nat.div_pos (Nat.le_of_dvd (pow_pos hy 2) dividesSquare) hi
    have denominator : vertical ^ 2 = index * right := by simpa only [mul_comm index] using (Nat.div_mul_cancel dividesSquare).symm
    let weight := ∏ factor ∈ support, factor * (factor - 1)
    have weightPos : 0 < weight := by simpa only [same, right, weight] using weightPositive right
    obtain ⟨quotient, split⟩ : index ∣ weight := dividesWeight
    have quotientPos : 0 < quotient := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at split; omega
    let left := quotient * horizontal ^ 2
    have leftPos : 0 < left := Nat.mul_pos quotientPos (pow_pos hx 2)
    have numerator : weight * horizontal ^ 2 = index * left := by rw [split]; dsimp [left]; ring
    have sum : total = left + right := by
      apply Nat.eq_of_mul_eq_mul_left hi
      calc
        _ = total * index := mul_comm _ _
        _ = weight * horizontal ^ 2 + vertical ^ 2 := form
        _ = _ := by rw [numerator, denominator]; ring
    have weighted := recoverCoordinates hi numerator denominator
    have square : IsSquare (left * right.totient) := (supportWeight _ _).mp (by simpa only [right, same, weight] using weighted)
    have complement : total - left = right := by omega
    exact ⟨left, leftPos, by omega, by rwa [complement]⟩
  · obtain ⟨scale, left, right, scalePos, leftPos, rightPos, _, sum, seed⟩ := compositeCase total prime large
    have square := (newcomerCriterion scalePos rightPos).mpr seed
    have additive : total = scale * left + scale * right := by rw [sum, Nat.mul_add]
    have complement : total - scale * left = scale * right := by omega
    exact ⟨scale * left, Nat.mul_pos scalePos leftPos, by have := Nat.mul_pos scalePos rightPos; omega, by rwa [complement]⟩

end OMA.R_OeisA236998_conjecture_3_R1_H2_R2
