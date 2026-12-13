import OMAStatements.S_oeis_a273458

namespace OMA.R_oeis_a273458_R2

def H1 : Prop :=
  ∀ number : ℕ, (¬ ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)) →
    ∃ first second third : ℕ, first ^ 2 + second ^ 2 + third ^ 2 = number

def H2 : Prop :=
  ∀ number : ℕ, Odd number → number ∉ ({1, 5, 11, 41, 53, 67, 101, 107, 221, 377} : Finset ℕ) →
    (¬ ∃ top middle low : ℤ, 1 ≤ low ∧ low ≤ middle ∧ middle ≤ top ∧ Odd top ∧ Odd middle ∧ Odd low ∧
      4 * (number : ℤ) = 1 + top ^ 2 + middle ^ 2 + low ^ 2 ∧ (middle + low < top ∨ 3 ∣ middle + low - top)) →
    ∃ top middle low : ℤ,
    1 ≤ low ∧ low ≤ middle ∧ middle ≤ top ∧ Odd top ∧ Odd middle ∧ Odd low ∧
    4 * (number : ℤ) = 1 + top ^ 2 + middle ^ 2 + low ^ 2 ∧ 4 ∣ 1 + top + middle + low

theorem ordered_rows (number target largest first second last : ℤ)
    (norm : largest ^ 2 + first ^ 2 + second ^ 2 + last ^ 2 = number)
    (linear : largest + first + second + last = target)
    (negative : last ≤ 0) (balanced : -last ≤ largest)
    (small : min |first| |second| ≤ largest) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = target := by
  rcases le_total |first| |second| with order | order
  · rw [min_eq_left order] at small
    exact ⟨largest, -last, first, second, by nlinarith only [norm], by omega,
      balanced, small, order, by linarith only [linear]⟩
  · rw [min_eq_right order] at small
    exact ⟨largest, -last, second, first, by nlinarith only [norm], by omega,
      balanced, small, order, by linarith only [linear]⟩

private theorem row_norm (divisor offset top middle low first second third fourth : ℤ)
    (row1 : divisor * first = offset + top + middle + low)
    (row2 : divisor * second = offset + top - middle - low)
    (row3 : divisor * third = offset - top + middle - low)
    (row4 : divisor * fourth = offset - top - middle + low) :
    divisor ^ 2 * (first ^ 2 + second ^ 2 + third ^ 2 + fourth ^ 2) =
      4 * (offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2) := by
  calc
    _ = (divisor * first) ^ 2 + (divisor * second) ^ 2 +
        (divisor * third) ^ 2 + (divisor * fourth) ^ 2 := by ring
    _ = _ := by rw [row1, row2, row3, row4]; ring

theorem half_transform (number offset top middle low : ℤ)
    (base : 0 ≤ low) (lower : low ≤ middle)
    (nonnegative : 0 ≤ offset) (fits : offset ≤ top)
    (evenSum : 2 ∣ offset + top + middle + low)
    (identity : offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2 = number) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 2 * offset := by
  let first := (offset + top + middle + low) / 2
  let second := (offset + top - middle - low) / 2
  let third := (offset - top + middle - low) / 2
  let fourth := (offset - top - middle + low) / 2
  have row1 : 2 * first = offset + top + middle + low := by dsimp [first]; omega
  have row2 : 2 * second = offset + top - middle - low := by dsimp [second]; omega
  have row3 : 2 * third = offset - top + middle - low := by dsimp [third]; omega
  have row4 : 2 * fourth = offset - top - middle + low := by dsimp [fourth]; omega
  have norm := row_norm 2 offset top middle low first second third fourth row1 row2 row3 row4
  exact ordered_rows number (2 * offset) first second third fourth (by nlinarith only [norm, identity])
    (by omega) (by omega) (by omega) ((min_le_left _ _).trans (abs_le.mpr ⟨by omega, by omega⟩))

theorem odd_transform (number top middle low : ℤ)
    (base : 1 ≤ low) (lower : low ≤ middle) (upper : middle ≤ top)
    (oddTop : Odd top) (oddMiddle : Odd middle) (oddLow : Odd low)
    (identity : 4 * number = 1 + top ^ 2 + middle ^ 2 + low ^ 2)
    (admissible : 4 ∣ 1 + top + middle + low ∨ middle + low < top) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 1 := by
  obtain ⟨topHalf, topParity⟩ := oddTop
  obtain ⟨middleHalf, middleParity⟩ := oddMiddle
  obtain ⟨lowHalf, lowParity⟩ := oddLow
  by_cases orientation : 4 ∣ 1 + top + middle + low
  · let first := (1 + top + middle + low) / 4
    let second := (1 + top - middle - low) / 4
    let third := (1 - top + middle - low) / 4
    let fourth := (1 - top - middle + low) / 4
    have row1 : 4 * first = 1 + top + middle + low := by dsimp [first]; omega
    have row2 : 4 * second = 1 + top - middle - low := by dsimp [second]; omega
    have row3 : 4 * third = 1 - top + middle - low := by dsimp [third]; omega
    have row4 : 4 * fourth = 1 - top - middle + low := by dsimp [fourth]; omega
    have norm := row_norm 4 1 top middle low first second third fourth row1 row2 row3 row4
    exact ordered_rows number 1 first second third fourth (by nlinarith only [norm, identity])
      (by omega) (by omega) (by omega) ((min_le_left _ _).trans (abs_le.mpr ⟨by omega, by omega⟩))
  · have dominates := admissible.resolve_left orientation
    let first := (1 - top - middle - low) / 4
    let second := (1 - top + middle + low) / 4
    let third := (1 + top - middle + low) / 4
    let fourth := (1 + top + middle - low) / 4
    have row1 : 4 * first = 1 + -top + -middle + -low := by dsimp [first]; omega
    have row2 : 4 * second = 1 + -top - -middle - -low := by dsimp [second]; omega
    have row3 : 4 * third = 1 - -top + -middle - -low := by dsimp [third]; omega
    have row4 : 4 * fourth = 1 - -top - -middle + -low := by dsimp [fourth]; omega
    have norm := row_norm 4 1 (-top) (-middle) (-low) first second third fourth row1 row2 row3 row4
    exact ordered_rows number 1 fourth third first second (by nlinarith only [norm, identity])
      (by omega) (by omega) (by omega) ((min_le_left _ _).trans (abs_le.mpr ⟨by omega, by omega⟩))

theorem reflected_odd_transform (number top middle low : ℤ)
    (base : 1 ≤ low) (lower : low ≤ middle) (upper : middle ≤ top)
    (oddTop : Odd top) (oddMiddle : Odd middle) (oddLow : Odd low)
    (identity : 4 * number = 1 + top ^ 2 + middle ^ 2 + low ^ 2)
    (admissible : (4 ∣ 1 + top + middle + low ∨ middle + low < top) ∨ 3 ∣ middle + low - top) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = number ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 1 := by
  rcases admissible with direct | divisible
  · exact odd_transform number top middle low base lower upper oddTop oddMiddle oddLow identity direct
  by_cases dominant : middle + low < top
  · exact odd_transform number top middle low base lower upper oddTop oddMiddle oddLow identity (Or.inr dominant)
  obtain ⟨part, cut⟩ := divisible
  obtain ⟨topHalf, topParity⟩ := oddTop
  obtain ⟨middleHalf, middleParity⟩ := oddMiddle
  obtain ⟨lowHalf, lowParity⟩ := oddLow
  have positive : 0 < part := by omega
  apply odd_transform number (top + 2 * part) (middle - 2 * part) (low - 2 * part)
  · omega
  · omega
  · omega
  · exact ⟨topHalf + part, by omega⟩
  · exact ⟨middleHalf - part, by omega⟩
  · exact ⟨lowHalf - part, by omega⟩
  · have replaced : top = middle + low - 3 * part := by omega
    rw [replaced] at identity ⊢
    nlinarith only [identity]
  · right; omega

private theorem sort_three (first second third number : ℕ)
    (norm : first ^ 2 + second ^ 2 + third ^ 2 = number) :
    ∃ top middle low : ℕ, low ≤ middle ∧ middle ≤ top ∧ top ^ 2 + middle ^ 2 + low ^ 2 = number := by
  rcases le_total first second with orderA | orderA <;>
    rcases le_total second third with orderB | orderB <;>
    rcases le_total first third with orderC | orderC
  all_goals first
    | exact ⟨first, second, third, by omega, by omega, by omega⟩
    | exact ⟨first, third, second, by omega, by omega, by omega⟩
    | exact ⟨second, first, third, by omega, by omega, by omega⟩
    | exact ⟨second, third, first, by omega, by omega, by omega⟩
    | exact ⟨third, first, second, by omega, by omega, by omega⟩
    | exact ⟨third, second, first, by omega, by omega, by omega⟩

private theorem square_mod_two (value : ℤ) : value ^ 2 % 2 = value % 2 := by
  rw [pow_two, Int.mul_emod]
  have cases : value % 2 = 0 ∨ value % 2 = 1 := by omega
  rcases cases with even | odd <;> simp [*]

private theorem lift_three (number offset root top middle low : ℕ)
    (evenNumber : Even number) (lower : low ≤ middle)
    (fits : offset ≤ top) (cube : 2 * offset = root ^ 3)
    (identity : offset ^ 2 + top ^ 2 + middle ^ 2 + low ^ 2 = number) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ ∃ score : ℕ,
      high - next + inner + outer = (score : ℤ) ^ 3 := by
  obtain ⟨half, double⟩ := evenNumber
  have castDouble : (number : ℤ) = (half : ℤ) + half := by exact_mod_cast double
  have expressed : (offset : ℤ) ^ 2 + (top : ℤ) ^ 2 + (middle : ℤ) ^ 2 + (low : ℤ) ^ 2 = number := by
    exact_mod_cast identity
  have parity : (2 : ℤ) ∣ (offset : ℤ) + top + middle + low := by
    have parity1 := square_mod_two (offset : ℤ)
    have parity2 := square_mod_two (top : ℤ)
    have parity3 := square_mod_two (middle : ℤ)
    have parity4 := square_mod_two (low : ℤ)
    omega
  obtain ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, linear⟩ :=
    half_transform (number : ℤ) offset top middle low (by positivity) (by exact_mod_cast lower)
      (by positivity) (by exact_mod_cast fits) parity expressed
  refine ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, root, linear.trans ?_⟩
  exact_mod_cast cube

private theorem exceptional_residues (number : ℕ)
    (bad : ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)) :
    number % 8 = 7 ∨ number % 32 = 28 ∨ number % 128 = 112 ∨ 64 ∣ number := by
  obtain ⟨exponent, rest, rfl⟩ := bad
  rcases exponent with _ | exponent
  · left; simp
  rcases exponent with _ | exponent
  · right; left; change (4 * (8 * rest + 7)) % 32 = 28; omega
  rcases exponent with _ | exponent
  · right; right; left; change (16 * (8 * rest + 7)) % 128 = 112; omega
  · right; right; right
    refine ⟨4 ^ exponent * (8 * rest + 7), ?_⟩
    simp only [pow_succ]
    ring

theorem ordered_even (threeSquares : H1) : ∀ number : ℕ, Even number →
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ ∃ score : ℕ,
      high - next + inner + outer = (score : ℤ) ^ 3 := by
  intro number
  induction number using Nat.strong_induction_on with
  | h number earlier =>
    intro even
    by_cases zero : number = 0
    · subst number
      refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, 0, ?_⟩ <;> norm_num
    by_cases scaled : 128 ∣ number
    · obtain ⟨half, scaledEq⟩ := scaled
      let smaller := 2 * half
      have multiple : number = 64 * smaller := by dsimp [smaller]; omega
      have evenSmaller : Even smaller := ⟨half, by dsimp [smaller]; omega⟩
      have decreases : smaller < number := by omega
      obtain ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, root, cube⟩ :=
        earlier smaller decreases evenSmaller
      refine ⟨8 * high, 8 * next, 8 * inner, 8 * outer, ?_, by omega, by omega, ?_, ?_, 2 * root, ?_⟩
      · rw [multiple]; push_cast; nlinarith only [norm]
      · rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (8 : ℤ))]; omega
      · rw [abs_mul, abs_mul, abs_of_nonneg (by decide : 0 ≤ (8 : ℤ))]; omega
      · push_cast; nlinarith only [cube]
    by_cases obstruction : ∃ exponent rest : ℕ, number = 4 ^ exponent * (8 * rest + 7)
    · have residues := exceptional_residues number obstruction
      have evenMod := Nat.even_iff.mp even
      by_cases small : number = 28
      · subst number
        refine ⟨3, 1, 3, 3, ?_, ?_, ?_, ?_, ?_, 2, ?_⟩ <;> norm_num
      have large : 44 ≤ number := by omega
      have admissible : ¬ ∃ exponent rest : ℕ, number - 16 = 4 ^ exponent * (8 * rest + 7) := by
        intro bad
        have other := exceptional_residues (number - 16) bad
        omega
      obtain ⟨first, second, third, norm⟩ := threeSquares (number - 16) admissible
      obtain ⟨top, middle, low, lower, upper, sum⟩ := sort_three first second third _ norm
      have fits : 4 ≤ top := by
        by_contra! smallTop
        have aBound := Nat.pow_le_pow_left (show top ≤ 3 by omega) 2
        have bBound := Nat.pow_le_pow_left (show middle ≤ 3 by omega) 2
        have cBound := Nat.pow_le_pow_left (show low ≤ 3 by omega) 2
        omega
      exact lift_three number 4 2 top middle low even lower fits (by decide) (by omega)
    · obtain ⟨first, second, third, norm⟩ := threeSquares number obstruction
      obtain ⟨top, middle, low, lower, _upper, sum⟩ := sort_three first second third _ norm
      exact lift_three number 0 0 top middle low even lower (Nat.zero_le _) (by decide) (by simpa using sum)

private theorem ten_scores (number : ℕ) (member : number ∈ ({1, 5, 11, 41, 53, 67, 101, 107, 221, 377} : Finset ℕ)) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨2, 1, 0, 0, by decide⟩
  · exact ⟨3, 1, 0, -1, by decide⟩
  · exact ⟨5, 4, 0, 0, by decide⟩
  · exact ⟨6, 4, 0, -1, by decide⟩
  · exact ⟨7, 4, -1, -1, by decide⟩
  · exact ⟨8, 6, 0, -1, by decide⟩
  · exact ⟨9, 4, -1, -3, by decide⟩
  · exact ⟨11, 10, 0, 0, by decide⟩
  · exact ⟨17, 6, -4, -6, by decide⟩

theorem ordered_odd (oddWitness : H2) (number : ℕ) (odd : Odd number) :
    ∃ high next inner outer : ℤ, high ^ 2 + next ^ 2 + inner ^ 2 + outer ^ 2 = (number : ℤ) ∧
      0 ≤ next ∧ next ≤ high ∧ |inner| ≤ high ∧ |inner| ≤ |outer| ∧ high - next + inner + outer = 1 := by
  by_cases concrete : number ∈ ({1, 5, 11, 41, 53, 67, 101, 107, 221, 377} : Finset ℕ)
  · exact ten_scores number concrete
  by_cases available : ∃ top middle low : ℤ, 1 ≤ low ∧ low ≤ middle ∧ middle ≤ top ∧
      Odd top ∧ Odd middle ∧ Odd low ∧ 4 * (number : ℤ) = 1 + top ^ 2 + middle ^ 2 + low ^ 2 ∧
      (middle + low < top ∨ 3 ∣ middle + low - top)
  · obtain ⟨top, middle, low, pos, lower, upper, oddTop, oddMiddle, oddLow, norm, allowed⟩ := available
    apply reflected_odd_transform number top middle low pos lower upper oddTop oddMiddle oddLow norm
    rcases allowed with dominant | divisible
    · exact Or.inl (Or.inr dominant)
    · exact Or.inr divisible
  · obtain ⟨top, middle, low, pos, lower, upper, oddTop, oddMiddle, oddLow, norm, congruent⟩ :=
      oddWitness number odd concrete available
    exact odd_transform number top middle low pos lower upper oddTop oddMiddle oddLow norm (Or.inl congruent)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273458.main := by
  intro threeSquares oddWitness number
  rcases Nat.even_or_odd number with even | odd
  · exact ordered_even threeSquares number even
  · obtain ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, linear⟩ :=
      ordered_odd oddWitness number odd
    exact ⟨high, next, inner, outer, norm, nonnegative, topBound, innerBound, outerBound, 1, by simpa using linear⟩

end OMA.R_oeis_a273458_R2
