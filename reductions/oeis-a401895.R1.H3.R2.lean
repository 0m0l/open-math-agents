import OMAReductions.R_oeis_a401895_R1

namespace OMA.R_oeis_a401895_R1_H3_R2

open Pell Pell.Solution₁

variable {rad : ℤ}

theorem next (base : Solution₁ rad) (index : ℕ) :
    (base ^ (index + 2)).x = 2 * base.x * (base ^ (index + 1)).x - (base ^ index).x := by
  simp only [pow_succ, x_mul, y_mul]
  linear_combination -(base ^ index).x * base.prop

theorem zeroTrace (base : Solution₁ rad) (index : ℕ) (divides : (10 : ℤ) ∣ (base ^ index).x) :
    (10 : ℤ) ∣ base.x ∧ index % 2 = 1 := by
  let state (entry : ZMod 10) (count : ℕ) : ZMod 10 × ZMod 10 :=
    ((fun pair : ZMod 10 × ZMod 10 ↦ (pair.2, 2 * entry * pair.2 - pair.1))^[count]) (1, entry)
  have cycle : ∀ entry : ZMod 10, ∀ slot : Fin 12, state entry ((slot.val + 1) % 12) =
      ((state entry slot.val).2, 2 * entry * (state entry slot.val).2 - (state entry slot.val).1) := by decide +kernel
  have pattern (count : ℕ) : (((base ^ count).x : ZMod 10), ((base ^ (count + 1)).x : ZMod 10)) =
      state base.x (count % 12) := by
    induction count with
    | zero => simp [state]
    | succ count prior =>
      rw [show (count + 1) % 12 = (count % 12 + 1) % 12 by omega, cycle _ ⟨count % 12, Nat.mod_lt _ (by decide)⟩, ← prior]
      refine Prod.ext ?_ ?_
      · rfl
      change ((base ^ (count + 2)).x : ZMod 10) = _
      rw [next, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  have table : ∀ entry : ZMod 10, ∀ slot : Fin 12, (state entry slot.val).1 = 0 →
      entry = 0 ∧ slot.val % 2 = 1 := by decide +kernel
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr divides
  have first := congrArg Prod.fst (pattern index)
  change ((base ^ index).x : ZMod 10) = _ at first
  rw [first] at zero
  obtain ⟨entry, oddIndex⟩ := table base.x ⟨index % 12, Nat.mod_lt _ (by decide)⟩ zero
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp entry, by change (index % 12) % 2 = 1 at oddIndex; omega⟩

theorem expansion (base : Solution₁ rad) (index : ℕ) :
    ∃ evenCoeff oddCoeff : ℤ,
      (base ^ (2 * index)).x = (-1 : ℤ) ^ index + base.x ^ 2 * evenCoeff ∧
      (base ^ (2 * index + 1)).x = base.x *
        ((-1 : ℤ) ^ index * (2 * (index : ℤ) + 1) + base.x ^ 2 * oddCoeff) := by
  induction index with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ index prior =>
    obtain ⟨evenCoeff, oddCoeff, evenValue, oddValue⟩ := prior
    let newCoeff := 2 * ((-1 : ℤ) ^ index * (2 * (index : ℤ) + 1) + base.x ^ 2 * oddCoeff) - evenCoeff
    have newEven : (base ^ (2 * index + 2)).x = (-1 : ℤ) ^ (index + 1) + base.x ^ 2 * newCoeff := by
      rw [next, oddValue, evenValue, pow_succ]; dsimp [newCoeff]; ring
    refine ⟨newCoeff, 2 * newCoeff - oddCoeff, ?_, ?_⟩
    · simpa only [Nat.mul_succ] using newEven
    · rw [show 2 * (index + 1) + 1 = (2 * index + 1) + 2 by omega, next]
      rw [show 2 * index + 1 + 1 = 2 * index + 2 by omega, newEven, oddValue, pow_succ, Nat.cast_succ]
      ring

theorem increasing (base : Solution₁ rad) (realPart : 1 < base.x) (imaginary : 0 < base.y) :
    StrictMono (fun index : ℕ ↦ (base ^ index).x) := by
  apply strictMono_nat_of_lt_succ
  intro index
  have positive := x_pow_pos (zero_lt_one.trans realPart) index
  have nonneg : 0 ≤ (base ^ index).y := by
    cases index with
    | zero => simp
    | succ previous => exact (y_pow_succ_pos (zero_lt_one.trans realPart) imaginary previous).le
  have mixed := mul_nonneg (d_pos_of_one_lt_x realPart).le (mul_nonneg nonneg imaginary.le)
  change (base ^ index).x < (base ^ (index + 1)).x
  rw [pow_succ, x_mul]
  nlinarith [mul_pos positive (sub_pos.mpr realPart)]

theorem oddDivisor (factor : ℤ) (length : ℕ) (nonneg : 0 ≤ factor)
    (oddFactor : ¬(2 : ℤ) ∣ factor) (divides : factor ∣ (10 : ℤ) ^ length) :
    ∃ exponent : ℕ, factor = (5 : ℤ) ^ exponent := by
  lift factor to ℕ using nonneg
  have oddNat : ¬(2 : ℕ) ∣ factor := by exact_mod_cast oddFactor
  have natural : factor ∣ (10 : ℕ) ^ length := by exact_mod_cast divides
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow] at natural
  have reduced := ((Nat.prime_two.coprime_iff_not_dvd.mpr oddNat).symm.pow_right length).dvd_of_dvd_mul_left natural
  obtain ⟨exponent, _, result⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp reduced
  exact ⟨exponent, by exact_mod_cast result⟩

theorem fifth (base : Solution₁ rad) :
    (base ^ 5).x = base.x * (16 * base.x ^ 4 - 20 * base.x ^ 2 + 5) := by
  rw [next base 3, next base 2, next base 1, next base 0]; simp; ring

theorem notFifth (base : Solution₁ rad) (realPart : 1 < base.x) (length : ℕ) (positive : 0 < length) :
    (base ^ 5).x ≠ (10 : ℤ) ^ length := by
  intro equals
  obtain ⟨timesTen, baseEq⟩ := (zeroTrace base 5 (equals ▸ dvd_pow_self 10 positive.ne')).1
  let cofactor := 16 * base.x ^ 4 - 20 * base.x ^ 2 + 5
  have product : base.x * cofactor = (10 : ℤ) ^ length := (fifth base).symm.trans equals
  have squareBound : 4 ≤ base.x ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ base.x - 2 by omega) (show 0 ≤ base.x + 2 by omega)]
  have big : 5 < cofactor := by
    dsimp [cofactor]; nlinarith [mul_pos (show 0 < base.x ^ 2 by positivity) (show 0 < 16 * base.x ^ 2 - 20 by omega)]
  have oddFactor : ¬(2 : ℤ) ∣ cofactor := by dsimp [cofactor]; omega
  obtain ⟨power, hp⟩ := oddDivisor cofactor length (by omega) oddFactor (product ▸ dvd_mul_left _ _)
  have not25 : ¬ (25 : ℤ) ∣ cofactor := by
    have residue : cofactor = 25 * (6400 * timesTen ^ 4 - 80 * timesTen ^ 2) + 5 := by
      dsimp [cofactor]; rw [baseEq]; ring
    omega
  cases power with
  | zero => simp at hp; omega
  | succ power => cases power with
    | zero => simp at hp; omega
    | succ exponent => exact not25 ⟨5 ^ exponent, by rw [hp, pow_succ, pow_succ]; ring⟩

theorem fundamental (point : Solution₁ rad) (length : ℕ) (positive : 0 < length)
    (imaginary : 0 < point.y) (decimal : point.x = (10 : ℤ) ^ length) : IsFundamental point := by
  have realPart : 1 < point.x := decimal ▸ one_lt_pow₀ (by decide : (1 : ℤ) < 10) positive.ne'
  obtain ⟨base, minimum⟩ := IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x realPart) (d_nonsquare_of_one_lt_x realPart)
  obtain ⟨index, generation⟩ := minimum.eq_pow_of_nonneg (zero_lt_one.trans realPart) imaginary.le
  by_cases first : index = 1
  · simpa [generation, first] using minimum
  have decimalPower : (base ^ index).x = (10 : ℤ) ^ length := generation ▸ decimal
  obtain ⟨tenDivides, parity⟩ := zeroTrace base index (decimalPower ▸ dvd_pow_self 10 positive.ne')
  obtain ⟨timesTen, baseEq⟩ := tenDivides
  let half := index / 2
  have indexEq : index = 2 * half + 1 := by dsimp [half]; omega
  obtain ⟨_, coeff, _, expanded⟩ := expansion base half
  let quotient := (-1 : ℤ) ^ half * (2 * (half : ℤ) + 1) + base.x ^ 2 * coeff
  have product : base.x * quotient = (10 : ℤ) ^ length := expanded.symm.trans (indexEq ▸ decimalPower)
  have larger : base.x < (base ^ index).x := by
    simpa using increasing base minimum.1 minimum.2.1 (show 1 < index by omega)
  have above : 1 < quotient := by
    rw [decimalPower, ← product] at larger
    exact (lt_mul_iff_one_lt_right minimum.x_pos).mp larger
  have correction : base.x ^ 2 * coeff = 100 * (timesTen ^ 2 * coeff) := by rw [baseEq]; ring
  have oddFactor : ¬(2 : ℤ) ∣ quotient := by
    dsimp [quotient]; rw [correction]; rcases neg_one_pow_eq_or ℤ half with h | h <;> rw [h] <;> omega
  obtain ⟨power, pentadic⟩ := oddDivisor quotient length (by omega) oddFactor (product ▸ dvd_mul_left _ _)
  have notZero : power ≠ 0 := by intro zero; simp [zero] at pentadic; omega
  have fiveDivides : (5 : ℤ) ∣ quotient := pentadic ▸ dvd_pow_self 5 notZero
  have dividesIndex : 5 ∣ index := by
    have integer : (5 : ℤ) ∣ 2 * (half : ℤ) + 1 := by
      dsimp [quotient] at fiveDivides; rw [correction] at fiveDivides
      rcases neg_one_pow_eq_or ℤ half with h | h <;> rw [h] at fiveDivides <;> omega
    rw [indexEq]; exact_mod_cast integer
  obtain ⟨block, blockEq⟩ := dividesIndex
  have blockPositive : 0 < block := by omega
  have blockGt : 1 < (base ^ block).x := by simpa using increasing base minimum.1 minimum.2.1 (show 0 < block from blockPositive)
  exact (notFifth (base ^ block) blockGt length positive (by rw [← pow_mul, Nat.mul_comm block 5, ← blockEq]; exact decimalPower)).elim

open OMA.S_oeis_a401895

def H1 : Prop := ∀ evenPart oddPart : ℕ, evenPart.Coprime oddPart →
    ∀ point : Pell.Solution₁ (3 * (evenPart : ℤ) * (oddPart : ℤ)), Pell.IsFundamental point →
    ∀ length : ℕ, point.x = (10 : ℤ) ^ length → length % 297 ∈ ([66, 165, 264] : List ℕ) →
    let scale := point.y.toNat
    33 ∣ scale → ¬9 ∣ scale → ¬3 ∣ evenPart * oddPart →
    (2 * scale * evenPart) % 10 = 8 → (scale * oddPart) % 10 = 7 →
    (Nat.digits 10 (2 * scale * evenPart)).length = length → R (2 * scale * evenPart) ≠ scale * oddPart

def H2 : Prop := ∀ evenPart oddPart : ℕ, evenPart.Coprime oddPart →
    ∀ point : Pell.Solution₁ (3 * (evenPart : ℤ) * (oddPart : ℤ)), Pell.IsFundamental point →
    ∀ length : ℕ, point.x = (10 : ℤ) ^ length → 297 ∣ length →
    let scale := point.y.toNat
    99 ∣ scale → (2 * scale * evenPart) % 10 = 8 → (scale * oddPart) % 10 = 7 →
    (Nat.digits 10 (2 * scale * evenPart)).length = length → R (2 * scale * evenPart) ≠ scale * oddPart

theorem reversedDigits (number : ℕ) (last : number % 10 ≠ 0) :
    Nat.digits 10 (R number) = (Nat.digits 10 number).reverse := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro digit member
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp member)
  · intro nonempty
    rw [List.getLast_reverse]
    simpa [Nat.digits_def' (by decide : 1 < 10) (show 0 < number by omega)] using last

theorem sixValue (count : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate count 6) + 2 = 2 * 10 ^ count := by
  induction count with
  | zero => decide
  | succ count prior => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

theorem valuations (evenNumber oddNumber length : ℕ) (back : R evenNumber = oddNumber)
    (product : evenNumber * oddNumber = Nat.ofDigits 10 (List.replicate (2 * length) 6)) :
    (11 ∣ evenNumber ∧ 11 ∣ oddNumber) ∧ (3 ∣ evenNumber ∧ 3 ∣ oddNumber) ∧
    (27 ∣ evenNumber * oddNumber ↔ length % 9 = 0) ∧
    (length % 9 = 0 → 9 ∣ evenNumber ∧ 9 ∣ oddNumber) := by
  have same := (OMA.R_oeis_a401895_R1.rev9 evenNumber).symm
  rw [back] at same
  have elevenProd : 11 ∣ evenNumber * oddNumber := by
    rw [product]
    have periodOne := OMA.R_oeis_a401895_R1.word_period 6 1 11 (by decide) (by decide) length
    rw [Nat.mod_one] at periodOne
    exact Nat.modEq_zero_iff_dvd.mp periodOne
  have sign := OMA.R_oeis_a401895_R1.rev11_list (Nat.digits 10 evenNumber)
  rw [Nat.ofDigits_digits] at sign
  change (R evenNumber : ZMod 11) = _ at sign
  rw [back] at sign
  have agree11 : 11 ∣ oddNumber ↔ 11 ∣ evenNumber := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, sign]; simp
  have first11 := ((show Nat.Prime 11 by decide).dvd_mul.mp elevenProd).elim id agree11.mp
  have cycle := OMA.R_oeis_a401895_R1.word_period 6 9 27 (by decide) (by decide) length
  rw [← product] at cycle
  have table : ∀ slot : Fin 9, let value := Nat.ofDigits 10 (List.replicate (2 * slot.val) 6)
      3 ∣ value ∧ (27 ∣ value ↔ slot.val = 0) := by decide +kernel
  obtain ⟨common, level⟩ := table ⟨length % 9, Nat.mod_lt _ (by decide)⟩
  have deep := (cycle.dvd_iff (dvd_refl 27)).trans level
  have threeProd := (cycle.dvd_iff (by decide : 3 ∣ 27)).mpr common
  have agree3 := same.dvd_iff (by decide : 3 ∣ 9)
  have first3 := (Nat.prime_three.dvd_mul.mp threeProd).elim id agree3.mpr
  refine ⟨⟨first11, agree11.mpr first11⟩, ⟨first3, agree3.mp first3⟩, deep, ?_⟩
  intro exceptional
  have localTable : ∀ left right : Fin 27, left.val % 9 = right.val % 9 → (left.val * right.val) % 27 = 0 →
      left.val % 9 = 0 ∧ right.val % 9 = 0 := by decide +kernel
  have exactProduct := Nat.mod_eq_zero_of_dvd (deep.mpr exceptional)
  rw [Nat.mul_mod] at exactProduct
  obtain ⟨left, right⟩ := localTable ⟨evenNumber % 27, Nat.mod_lt _ (by decide)⟩ ⟨oddNumber % 27, Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] using (show evenNumber % 9 = oddNumber % 9 from same)) exactProduct
  simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] using And.intro left right

theorem main : H1 → H2 → OMA.R_oeis_a401895_R1.H3 := by
  intro regular singular number
  let length := (Nat.digits 10 number).length
  change 3 < number → length % 297 ∈ _ → _ → Nat.digits 10 (number * R number) ≠ List.replicate (2 * length) 6
  intro nontrivial permitted ends digits
  have positive : 0 < length := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  obtain ⟨evenNumber, oddNumber, evenLast, oddLast, back, size, sameProduct⟩ :
      ∃ evenNumber oddNumber : ℕ, evenNumber % 10 = 8 ∧ oddNumber % 10 = 7 ∧ R evenNumber = oddNumber ∧
        (Nat.digits 10 evenNumber).length = length ∧ evenNumber * oddNumber = number * R number := by
    rcases ends with ⟨first, second⟩ | ⟨first, second⟩
    · have rev := reversedDigits number (by omega)
      refine ⟨R number, number, second, first, ?_, by simp [rev, length], Nat.mul_comm _ _⟩
      change Nat.ofDigits 10 (Nat.digits 10 (R number)).reverse = number
      rw [rev, List.reverse_reverse, Nat.ofDigits_digits]
    · exact ⟨number, R number, first, second, rfl, rfl, rfl⟩
  have product : evenNumber * oddNumber = Nat.ofDigits 10 (List.replicate (2 * length) 6) := by
    rw [sameProduct, ← digits, Nat.ofDigits_digits]
  obtain ⟨eleven, three, deep, bothNine⟩ := valuations evenNumber oddNumber length back product
  let half := evenNumber / 2
  let scale := half.gcd oddNumber
  let evenPart := half / scale
  let oddPart := oddNumber / scale
  have halfEq : 2 * half = evenNumber := by dsimp [half]; omega
  have scalePos : 0 < scale := Nat.gcd_pos_of_pos_right half (by omega)
  have coprime : evenPart.Coprime oddPart := Nat.gcd_div_gcd_div_gcd_of_pos_right (by omega : 0 < oddNumber)
  have rebuiltOdd : oddNumber = scale * oddPart := (Nat.mul_div_cancel' (Nat.gcd_dvd_right half oddNumber)).symm
  have rebuiltEven : evenNumber = 2 * scale * evenPart := by
    rw [Nat.mul_assoc, show scale * evenPart = half from Nat.mul_div_cancel' (Nat.gcd_dvd_left half oddNumber)]; exact halfEq.symm
  have scaleDvd (modulus : ℕ) (unit : modulus.Coprime 2) (both : modulus ∣ evenNumber ∧ modulus ∣ oddNumber) : modulus ∣ scale :=
    Nat.dvd_gcd (unit.dvd_of_dvd_mul_left (halfEq ▸ both.1)) both.2
  have shared3 := scaleDvd 3 (by decide) three
  have shared11 := scaleDvd 11 (by decide) eleven
  have arithmetic : 3 * (evenNumber * oddNumber) + 2 = 2 * (10 ^ length) ^ 2 := by
    rw [product, ← pow_mul, Nat.mul_comm length 2]; exact sixValue _
  rw [rebuiltEven, rebuiltOdd] at arithmetic
  have exactInt : 3 * ((2 * (scale : ℤ) * (evenPart : ℤ)) * ((scale : ℤ) * (oddPart : ℤ))) + 2 = 2 * ((10 : ℤ) ^ length) ^ 2 := by exact_mod_cast arithmetic
  let point : Pell.Solution₁ (3 * (evenPart : ℤ) * (oddPart : ℤ)) := Pell.Solution₁.mk (10 ^ length) scale (by nlinarith only [exactInt])
  have minimum := fundamental point length positive (by change 0 < (scale : ℤ); exact_mod_cast scalePos) rfl
  have classes : length % 297 = 0 ∨ length % 297 = 66 ∨ length % 297 = 165 ∨ length % 297 = 264 := by simpa using permitted
  by_cases divisible : length % 9 = 0
  · have long : 297 ∣ length := Nat.dvd_of_mod_eq_zero (by omega)
    have shared9 := scaleDvd 9 (by decide) (bothNine divisible)
    have shared99 : 99 ∣ scale := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 11) shared9 shared11
    have noMatch := singular evenPart oddPart coprime point minimum length rfl long
    simp only [point, y_mk, Int.toNat_natCast, ← rebuiltEven, ← rebuiltOdd] at noMatch
    exact noMatch shared99 evenLast oddLast size back
  · have ordinary : length % 297 ∈ ([66,165,264] : List ℕ) := by simp; omega
    have shared33 : 33 ∣ scale := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 11) shared3 shared11
    have normProduct : evenNumber * oddNumber = 2 * scale ^ 2 * (evenPart * oddPart) := by rw [rebuiltEven, rebuiltOdd]; ring
    have nonNine : ¬9 ∣ scale := by
      rintro ⟨multiple, factor⟩; apply divisible; apply deep.mp
      exact ⟨6 * multiple ^ 2 * (evenPart * oddPart), by rw [normProduct, factor]; ring⟩
    have primitive : ¬3 ∣ evenPart * oddPart := by
      rintro ⟨extra, factor⟩; obtain ⟨multiple, gcdEq⟩ := shared3; apply divisible; apply deep.mp
      exact ⟨2 * multiple ^ 2 * extra, by rw [normProduct, factor, gcdEq]; ring⟩
    have noMatch := regular evenPart oddPart coprime point minimum length rfl ordinary
    simp only [point, y_mk, Int.toNat_natCast, ← rebuiltEven, ← rebuiltOdd] at noMatch
    exact noMatch shared33 nonNine primitive evenLast oddLast size back

end OMA.R_oeis_a401895_R1_H3_R2
