import OMAReductions.R_oeis_a100351_R1

/-! Separate proper powers from the remaining integers. Each fixed odd base has
only finitely many qualifying powers. Moreover, every base above 21 of a
qualifying proper power belongs to the prime-translate sequence A039669. -/

namespace OMA.R_oeis_a100351_R1_H1_R2

open OMA.S_oeis_a100351

def H1 : Prop :=
  {value : ℕ | value % 4 = 1 ∧
    (∀ shift : ℕ, 0 < shift → 2 ^ shift < value → IsSemiprime (value - 2 ^ shift)) ∧
    ¬ ∃ base power : ℕ, 2 ≤ base ∧ 2 ≤ power ∧ value = base ^ power}.Finite

def H2 : Prop :=
  {base : ℕ | ∀ shift : ℕ, 0 < shift → 2 ^ shift < base → (base - 2 ^ shift).Prime}.Finite

lemma proper_divisor_prime {value divisor : ℕ} (semi : IsSemiprime value)
    (divides : divisor ∣ value) (nontrivial : 1 < divisor) (proper : divisor < value) : divisor.Prime := by
  obtain ⟨cofactor, rfl⟩ := divides
  have large : 1 < cofactor := by
    by_contra! small
    interval_cases cofactor <;> simp_all
  have count := OMA.R_oeis_a100351_R1.omega_semi semi
  rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at count
  have left := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr nontrivial
  have right := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr large
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)

lemma fixed_base_finite (base : ℕ) (oddBase : Odd base) :
    {value : ℕ | (∃ power : ℕ, value = base ^ power) ∧
      ∀ shift : ℕ, 0 < shift → 2 ^ shift < value → IsSemiprime (value - 2 ^ shift)}.Finite := by
  let start := base + 2
  let seed := 2 ^ start - base
  have startPos : 0 < start := by dsimp [start]; omega
  have seedBound : base + 1 < 2 ^ start := by
    have bound : start < 2 ^ start := Nat.lt_two_pow_self
    dsimp [start] at *
    omega
  have seedLarge : 1 < seed := by dsimp [seed]; omega
  have seedOdd : Odd seed := Nat.Even.sub_odd (by omega)
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero startPos.ne') oddBase
  let index := start + seed.totient
  let modulus := 2 ^ index - base
  have indexGt : start < index := by
    have period := Nat.totient_pos.mpr (by omega : 0 < seed)
    dsimp [index]; omega
  have growth : (2 : ℕ) ^ start < 2 ^ index := Nat.pow_lt_pow_right (by decide) indexGt
  have modulusGt : seed < modulus := by dsimp [seed, modulus]; omega
  have seedHits : 2 ^ index ≡ 2 ^ start [MOD seed] :=
    Nat.pow_add_totient_mod_eq seedLarge seedOdd.coprime_two_left
  have divides : seed ∣ modulus :=
    ((Nat.modEq_sub (by omega : base ≤ 2 ^ start)).symm.trans seedHits.symm).dvd'
  have composite : ¬ modulus.Prime := by
    intro prime
    rcases (Nat.dvd_prime prime).mp divides with small | same <;> omega
  have modulusOdd : Odd modulus := Nat.Even.sub_odd (by omega)
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega : index ≠ 0)) oddBase
  have modulusLarge : 1 < modulus := by omega
  have periodPos := Nat.totient_pos.mpr (by omega : 0 < modulus)
  apply (Set.finite_Iic (2 ^ (2 * modulus.totient) + modulus)).subset
  rintro value ⟨⟨power, rfl⟩, qualify⟩
  change base ^ power ≤ 2 ^ (2 * modulus.totient) + modulus
  by_contra! large
  let residue := index * power % modulus.totient
  let shift := residue + modulus.totient
  have remSmall : residue < modulus.totient := Nat.mod_lt _ periodPos
  have shiftPos : 0 < shift := by dsimp [shift]; omega
  have shiftBound : (2 : ℕ) ^ shift ≤ 2 ^ (2 * modulus.totient) :=
    Nat.pow_le_pow_right (by decide) (by dsimp [shift]; omega)
  have onePeriod : 2 ^ shift ≡ 2 ^ residue [MOD modulus] :=
    Nat.pow_add_totient_mod_eq modulusLarge modulusOdd.coprime_two_left
  have allPeriods : 2 ^ (index * power) ≡ 2 ^ residue [MOD modulus] :=
    Nat.pow_totient_mod modulusLarge modulusOdd.coprime_two_left
  have hits : 2 ^ (index * power) ≡ base ^ power [MOD modulus] := by
    simpa only [pow_mul] using (Nat.modEq_sub (by omega : base ≤ 2 ^ index)).pow power
  have witness : modulus ∣ base ^ power - 2 ^ shift :=
    (onePeriod.trans (allPeriods.symm.trans hits)).dvd'
  exact composite (proper_divisor_prime (qualify shift shiftPos (by omega)) witness modulusLarge (by omega))

lemma power_gap {lower upper power : ℕ} (lowerLarge : 1 < lower)
    (ordered : lower < upper) (powerLarge : 2 ≤ power) : upper - lower < upper ^ power - lower ^ power := by
  obtain ⟨rest, rfl⟩ : ∃ rest, power = rest + 2 := ⟨power - 2, by omega⟩
  have powerGt : 1 < upper ^ (rest + 1) := one_lt_pow₀ (by omega) (by omega)
  have termLe := Nat.mul_le_mul_right lower (Nat.pow_le_pow_left ordered.le (rest + 1))
  have termGt := Nat.mul_lt_mul_of_pos_left powerGt (by omega : 0 < upper - lower)
  rw [Nat.mul_one] at termGt
  have expanded : upper ^ (rest + 1) * upper =
      upper ^ (rest + 1) * lower + (upper - lower) * upper ^ (rest + 1) := by
    conv_lhs => arg 2; rw [show upper = lower + (upper - lower) by omega]
    ring
  change upper - lower < upper ^ (rest + 1) * upper - lower ^ (rest + 1) * lower
  rw [expanded]
  omega

lemma base_translate {base power shift : ℕ} (exponent : 2 ≤ power)
    (qualify : ∀ index : ℕ, 0 < index → 2 ^ index < base ^ power → IsSemiprime (base ^ power - 2 ^ index))
    (positive : 0 < shift) (gap : 1 < base - 2 ^ shift) : (base - 2 ^ shift).Prime := by
  have ordered : (2 : ℕ) ^ shift < base := by omega
  have below : (2 ^ shift : ℕ) ^ power < base ^ power := Nat.pow_lt_pow_left ordered (by omega)
  have below' : (2 : ℕ) ^ (shift * power) < base ^ power := by simpa only [pow_mul] using below
  have semi := qualify (shift * power) (Nat.mul_pos positive (by omega)) below'
  rw [pow_mul] at semi
  exact proper_divisor_prime semi (Nat.sub_dvd_pow_sub_pow base (2 ^ shift) power) gap
    (power_gap (one_lt_pow₀ (by decide) positive.ne') ordered exponent)

lemma prime_translates_of_large_base {base power : ℕ} (large : 21 < base) (exponent : 2 ≤ power)
    (qualify : ∀ index : ℕ, 0 < index → 2 ^ index < base ^ power → IsSemiprime (base ^ power - 2 ^ index)) :
    ∀ shift : ℕ, 0 < shift → 2 ^ shift < base → (base - 2 ^ shift).Prime := by
  have divisible : base % 15 = 0 := by
    by_contra notZero
    have sieve : ∀ residue : Fin 15, residue.val ≠ 0 → ∃ index : Fin 5, 0 < index.val ∧
        ∃ divisor : Fin 6, divisor.val.Prime ∧ divisor.val ∣ 15 ∧
          (2 : ℕ) ^ index.val % divisor.val = residue.val % divisor.val := by decide +kernel
    obtain ⟨index, positive, divisor, prime, dividesWheel, congruent⟩ :=
      sieve ⟨base % 15, Nat.mod_lt _ (by decide)⟩ notZero
    have bounded : (2 : ℕ) ^ index.val ≤ 16 :=
      Nat.pow_le_pow_right (n := 2) (by decide) (by have := index.isLt; omega : index.val ≤ 4)
    have hits : 2 ^ index.val ≡ base [MOD divisor.val] := by
      change 2 ^ index.val % divisor.val = base % divisor.val
      simpa only [Nat.mod_mod_of_dvd base dividesWheel] using congruent
    have primeGap := base_translate exponent qualify positive (by omega)
    have same := (Nat.prime_dvd_prime_iff_eq prime primeGap).mp hits.dvd'
    have divisorBound := divisor.isLt
    omega
  intro shift positive below
  apply base_translate exponent qualify positive
  by_contra! small
  have same : base = 2 ^ shift + 1 := by omega
  have reduced := Nat.pow_totient_mod (x := 2) (n := 15) (k := shift) (by decide) (by decide)
  rw [show Nat.totient 15 = 8 by decide] at reduced
  have avoids : ∀ residue : Fin 8, (2 : ℕ) ^ residue.val % 15 ≠ 14 := by decide +kernel
  have notHit := avoids ⟨shift % 8, Nat.mod_lt _ (by decide)⟩
  change 2 ^ (shift % 8) % 15 ≠ 14 at notHit
  omega

theorem main : H1 → H2 → OMA.R_oeis_a100351_R1.H1 := by
  intro primitive primeBases
  let bases : Set ℕ := {base | Odd base ∧ (base ≤ 21 ∨
    ∀ shift : ℕ, 0 < shift → 2 ^ shift < base → (base - 2 ^ shift).Prime)}
  have finiteBases : bases.Finite :=
    ((Set.finite_Iic (21 : ℕ)).union primeBases).subset (fun _ member => member.2)
  let fiber (base : ℕ) : Set ℕ := {value | (∃ power : ℕ, value = base ^ power) ∧
    ∀ shift : ℕ, 0 < shift → 2 ^ shift < value → IsSemiprime (value - 2 ^ shift)}
  have fibers : (⋃ base ∈ bases, fiber base).Finite :=
    finiteBases.biUnion (fun base member => fixed_base_finite base member.1)
  apply (primitive.union fibers).subset
  rintro value ⟨qualify, residue, _⟩
  by_cases isPower : ∃ base power : ℕ, 2 ≤ base ∧ 2 ≤ power ∧ value = base ^ power
  · obtain ⟨base, power, _, exponent, rfl⟩ := isPower
    have oddPower : Odd (base ^ power) := Nat.odd_iff.mpr (by omega)
    have oddBase := (Nat.odd_pow_iff (by omega : power ≠ 0)).mp oddPower
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨base, ⟨oddBase, ?_⟩, ⟨⟨power, rfl⟩, qualify⟩⟩)
    by_cases small : base ≤ 21
    · exact Or.inl small
    · exact Or.inr (prime_translates_of_large_base (by omega) exponent qualify)
  · exact Or.inl ⟨residue, qualify, isPower⟩

end OMA.R_oeis_a100351_R1_H1_R2
