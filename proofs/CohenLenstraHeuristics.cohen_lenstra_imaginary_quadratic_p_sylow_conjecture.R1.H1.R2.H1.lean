import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2
import Mathlib

/-! Syxtek (@Atlascassiel). A formal proof of Dirichlet's quadratic excess identity.
Built on the Mathlib contributors' number-field and analytic libraries. -/

/-
# The quadratic character used in the registered excess

On positive arguments `symbol` is exactly the function in R1.H1.R2.H1.
At zero we use the usual character extension for a nontrivial conductor.
-/

namespace CohenLenstraWork.KroneckerArithmetic

open ZMod

def atTwo (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 then 1 else -1

def symbol (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    (atTwo D) ^ (n.factorization 2) * jacobiSym D (n / 2^(n.factorization 2))

private theorem odd_at_two (s : ℕ) (hs : s % 4 = 3) :
    atTwo (-(s : ℤ)) = jacobiSym 2 s := by
  have hos : Odd s := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hos, χ₈_nat_eq_if_mod_eight, atTwo]
  split_ifs <;> omega

private theorem reciprocal_negative (s t : ℕ) (hs : s % 4 = 3) (ht : Odd t) :
    jacobiSym (-(s : ℤ)) t = jacobiSym (t : ℤ) s := by
  have hos : Odd s := by exact Nat.odd_iff.mpr (by omega)
  have hot := Nat.odd_iff.mp ht
  rw [jacobiSym.neg _ ht]
  rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hos h]
  · rw [χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hs h]
    ring

/-- At an odd negative fundamental discriminant the whole registered function,
including its even arguments, is one Jacobi symbol in the numerator. -/
theorem odd_conductor (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-(s : ℤ)) n = jacobiSym (n : ℤ) s := by
  by_cases hn : n = 0
  · subst n
    simp [symbol, jacobiSym.zero_left (show 1 < s by omega)]
  let b := n.factorization 2
  let t := n / 2^b
  have reconstruct : 2^b * t = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hnd : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hn
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  rw [symbol, if_neg hn]
  change (atTwo (-(s : ℤ))) ^ b * jacobiSym (-(s : ℤ)) t = jacobiSym (n : ℤ) s
  rw [odd_at_two s hs, reciprocal_negative s t hs ht, ← jacobiSym.pow_left,
    ← jacobiSym.mul_left]
  congr 1
  exact_mod_cast reconstruct

private theorem even_discriminant (D : ℤ) (hD : D % 2 = 0) (n : ℕ) :
    symbol D n = if n % 2 = 0 then 0 else jacobiSym D n := by
  by_cases hn : n = 0
  · subst n
    simp [symbol]
  rw [symbol, if_neg hn, atTwo, if_pos hD]
  by_cases h : 2 ∣ n
  · have pos := Nat.prime_two.factorization_pos_of_dvd hn h
    simp [show n % 2 = 0 by omega, zero_pow (Nat.ne_of_gt pos)]
  · simp [Nat.factorization_eq_zero_of_not_dvd h, show n % 2 ≠ 0 by omega]

/-- The conductor has exactly two powers of two. -/
theorem four_conductor (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-4 * (s : ℤ)) n = χ₄ (n : ZMod 4) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₄_nat_eq_if_mod_four, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -4 * (s : ℤ) = 4 * (-(s : ℤ)) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.neg _ hot,
      jacobiSym.quadratic_reciprocity_one_mod_four hs hot]

/-- For `s = 1 mod 4`, the 2-part of the conductor contributes the character of −8. -/
theorem eight_conductor_one (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-8 * (s : ℤ)) n = χ₈' (n : ZMod 8) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₈'_nat_eq_if_mod_eight, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -8 * (s : ℤ) = 4 * ((-2) * (s : ℤ)) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.mul_left, jacobiSym.at_neg_two hot,
      jacobiSym.quadratic_reciprocity_one_mod_four hs hot]

/-- For `s = 3 mod 4`, reciprocity changes the 2-part to the character of 8. -/
theorem eight_conductor_three (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-8 * (s : ℤ)) n = χ₈ (n : ZMod 8) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₈_nat_eq_if_mod_eight, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -8 * (s : ℤ) = 4 * (2 * (-(s : ℤ))) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.mul_left, jacobiSym.at_two hot,
      reciprocal_negative s n hs hot]

private theorem jacobi_shift (s n k : ℕ) :
    jacobiSym (↑(n + k*s) : ℤ) s = jacobiSym (n : ℤ) s := by
  apply jacobiSym.mod_left'
  push_cast
  simp

theorem odd_reflect (s n : ℕ) (hs : s % 4 = 3) (hn : n ≤ s) :
    symbol (-(s : ℤ)) (s-n) = -symbol (-(s : ℤ)) n := by
  rw [odd_conductor _ _ hs, odd_conductor _ _ hs]
  have hmod : jacobiSym (↑(s-n) : ℤ) s = jacobiSym (-(n : ℤ)) s := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_sub hn]
    simp [sub_eq_add_neg]
  rw [hmod, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), χ₄_nat_three_mod_four hs]
  ring

theorem odd_double (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-(s : ℤ)) (2*n) = atTwo (-(s : ℤ)) * symbol (-(s : ℤ)) n := by
  rw [odd_conductor _ _ hs, odd_conductor _ _ hs, odd_at_two s hs, Nat.cast_mul,
    Nat.cast_ofNat, jacobiSym.mul_left]

theorem four_half_shift (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-4*(s : ℤ)) (n+2*s) = -symbol (-4*(s : ℤ)) n := by
  have h : χ₄ (↑(n+2*s) : ZMod 4) = -χ₄ (n : ZMod 4) := by
    simp only [χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  rw [four_conductor _ _ hs, four_conductor _ _ hs, jacobi_shift, h]
  ring

theorem eight_half_shift (s n : ℕ) (hs : Odd s) :
    symbol (-8*(s : ℤ)) (n+4*s) = -symbol (-8*(s : ℤ)) n := by
  have hos := Nat.odd_iff.mp hs
  rcases (show s % 4 = 1 ∨ s % 4 = 3 by omega) with h | h
  · have hχ : χ₈' (↑(n+4*s) : ZMod 8) = -χ₈' (n : ZMod 8) := by
      simp only [χ₈'_nat_eq_if_mod_eight]
      split_ifs <;> omega
    rw [eight_conductor_one _ _ h, eight_conductor_one _ _ h, jacobi_shift, hχ]
    ring
  · have hχ : χ₈ (↑(n+4*s) : ZMod 8) = -χ₈ (n : ZMod 8) := by
      simp only [χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega
    rw [eight_conductor_three _ _ h, eight_conductor_three _ _ h, jacobi_shift, hχ]
    ring

end CohenLenstraWork.KroneckerArithmetic

/-
# The half-period sum and the signed first moment

These finite integer identities require reflection and doubling at odd
conductor, or a sign change after half a period at even conductor.
-/

namespace CohenLenstraWork.HalfPeriodMoment

open scoped BigOperators

def excess (q : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range (q/2), f (i+1)

def firstMoment (q : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range q, (i : ℤ) * f i

private theorem two_rows (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), g i =
      ∑ i ∈ Finset.range k, (g (2*i) + g (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem reflected_pairs (g : ℕ → ℤ) (k : ℕ) (g0 : g 0 = 0) :
    ∑ i ∈ Finset.range (2*k+1), g i =
      ∑ i ∈ Finset.range k, (g (i+1) + g (2*k+1-(i+1))) := by
  have upper : (∑ i ∈ Finset.range k, g (k+1+i)) =
      ∑ i ∈ Finset.range k, g (2*k+1-(i+1)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ g (k+1+j)) k]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega
  conv_lhs => rw [show 2*k+1 = (k+1)+k by omega, Finset.sum_range_add]
  rw [Finset.sum_range_succ', g0, add_zero, upper, Finset.sum_add_distrib]

private theorem even_reflected_pairs (g : ℕ → ℤ) (k : ℕ) (g0 : g 0 = 0) :
    ∑ i ∈ Finset.range (2*k+1), g i =
      ∑ i ∈ Finset.range k, (g (2*(i+1)) + g (2*k+1-2*(i+1))) := by
  rw [Finset.sum_range_succ', g0, add_zero, two_rows (fun i ↦ g (i+1)) k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (fun x y : ℤ ↦ x + y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    rw [show 2*i+1+1 = 2*(i+1) by omega]
  · rw [← Finset.sum_range_reflect (fun j ↦ g (2*j+1)) k]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega

theorem odd_half_moment (k : ℕ) (f : ℕ → ℤ) (a : ℤ) (unit : a*a = 1)
    (reflect : ∀ n, n ≤ 2*k+1 → f (2*k+1-n) = -f n)
    (double : ∀ n, f (2*n) = a*f n) :
    ((2*k+1 : ℕ) : ℤ) * excess (2*k+1) f = (a-2) * firstMoment (2*k+1) f := by
  let q := 2*k+1
  let L := ∑ i ∈ Finset.range k, f (i+1)
  let W := ∑ i ∈ Finset.range k, ((i+1 : ℕ) : ℤ) * f (i+1)
  let S := firstMoment q f
  let g (i : ℕ) := (i : ℤ)*f i
  have g0 : g 0 = 0 := by simp [g]
  have pair (n : ℕ) (hn : n ≤ q) :
      g n + g (q-n) = (2*(n : ℤ) - q)*f n := by
    have reflected : f (q-n) = -f n := reflect n hn
    simp only [g, Nat.cast_sub hn, reflected]
    ring
  have first : S = 2*W - (q : ℤ)*L := by
    change (∑ i ∈ Finset.range q, g i) = _
    rw [reflected_pairs g k g0]
    dsimp only [W, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pair (i+1) (by dsimp [q]; omega)]
    ring
  have second : S = a*(4*W - (q : ℤ)*L) := by
    change (∑ i ∈ Finset.range q, g i) = _
    rw [even_reflected_pairs g k g0]
    dsimp only [W, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pair (2*(i+1)) (by dsimp [q]; omega), double, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have multiplied : a*S = 4*W - (q : ℤ)*L := by
    rw [second, ← mul_assoc, unit, one_mul]
  have e : excess q f = L := by simp only [excess, q, show (2*k+1)/2 = k by omega, L]
  change (q : ℤ) * excess q f = (a-2)*S
  rw [e]
  linarith

theorem even_half_moment (k : ℕ) (f : ℕ → ℤ) (f0 : f 0 = 0)
    (shift : ∀ n, f (n+k) = -f n) :
    ((2*k : ℕ) : ℤ) * excess (2*k) f = (-2) * firstMoment (2*k) f := by
  have fk : f k = 0 := by simpa [f0] using shift 0
  have e : excess (2*k) f = ∑ i ∈ Finset.range k, f i := by
    have s := Finset.sum_range_succ' f k
    rw [Finset.sum_range_succ, fk, f0, add_zero, add_zero] at s
    simpa only [excess, show 2*k/2 = k by omega] using s.symm
  have s : firstMoment (2*k) f = -(k : ℤ) * ∑ i ∈ Finset.range k, f i := by
    rw [firstMoment, show 2*k = k+k by omega, Finset.sum_range_add,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm k i, shift, Nat.cast_add]
    ring
  rw [e, s, Nat.cast_mul, Nat.cast_ofNat]
  ring

end CohenLenstraWork.HalfPeriodMoment

/-
# Dirichlet's weighted class number formula implies the registered first hypothesis

The sole arithmetic hypothesis is the classical signed first moment. The
finite argument uses the exact character expression in the registered file.
-/

namespace CohenLenstraWork.QuadraticExcessFirstMoment

open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment NumberField
open scoped Classical BigOperators NumberField

/-- The three possible shapes of a negative fundamental discriminant. -/
theorem conductor_cases (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (∃ s : ℕ, s % 4 = 3 ∧ quadFundDisc d = -(s : ℤ)) ∨
    (∃ s : ℕ, s % 4 = 1 ∧ quadFundDisc d = -4*(s : ℤ)) ∨
    (∃ s : ℕ, Odd s ∧ quadFundDisc d = -8*(s : ℤ)) := by
  let n := d.natAbs
  have hn : (n : ℤ) = -d := (Int.natCast_natAbs d).trans (abs_of_neg hd)
  have h4 : ¬4 ∣ n :=
    Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hs) 2 Nat.prime_two
  by_cases h : d % 4 = 1
  · left
    exact ⟨n, by omega, by rw [quadFundDisc, if_pos h]; omega⟩
  · rw [quadFundDisc, if_neg h]
    by_cases ho : n % 2 = 1
    · exact Or.inr (Or.inl ⟨n, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨n/2, Nat.odd_iff.mpr (by omega), by omega⟩)

private theorem even_case (D : ℤ) (k : ℕ) (hq : D.natAbs = 2*k)
    (h2 : atTwo D = 0) (shift : ∀ n, symbol D (n+k) = -symbol D n) :
    (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
      (atTwo D - 2) * firstMoment D.natAbs (symbol D) := by
  rw [hq, h2, zero_sub]
  exact even_half_moment k (symbol D) (by simp [symbol]) shift

/-- Unconditional finite identity for every radicand in the exact registry. -/
theorem registered_symbol_moment (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    let D := quadFundDisc d
    (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
      (atTwo D - 2) * firstMoment D.natAbs (symbol D) := by
  dsimp only
  rcases conductor_cases d hs hd with ⟨s, hs, hD⟩ | ⟨s, hs, hD⟩ | ⟨s, hs, hD⟩
  · rw [hD, Int.natAbs_neg, Int.natAbs_natCast]
    have hq : 2*(s/2)+1 = s := by omega
    have unit : atTwo (-(s : ℤ)) * atTwo (-(s : ℤ)) = 1 := by
      unfold atTwo
      split_ifs <;> omega
    have ref : ∀ n, n ≤ 2*(s/2)+1 →
        symbol (-(s : ℤ)) (2*(s/2)+1-n) = -symbol (-(s : ℤ)) n := by
      rw [hq]
      exact fun n hn ↦ odd_reflect s n hs hn
    simpa only [hq] using odd_half_moment (s/2) (symbol (-(s : ℤ)))
      (atTwo (-(s : ℤ))) unit ref (fun n ↦ odd_double s n hs)
  · rw [hD]
    apply even_case _ (2*s) _ _ (fun n ↦ four_half_shift s n hs)
    · simp [Int.natAbs_mul]
      omega
    · exact if_pos (show (-4*(s : ℤ)) % 2 = 0 by omega)
  · rw [hD]
    apply even_case _ (4*s) _ _ (fun n ↦ eight_half_shift s n hs)
    · simp [Int.natAbs_mul]
      omega
    · exact if_pos (show (-8*(s : ℤ)) % 2 = 0 by omega)

def rootsFactor (d : ℤ) : ℤ :=
  if d = -1 then 4 else if d = -3 then 6 else 2

def registeredFactor (d : ℤ) : ℕ :=
  if d = -1 ∨ d = -3 then 1 else if quadFundDisc d % 2 = 0 then 2
  else if quadFundDisc d % 8 = 1 then 1 else 3

private theorem factors (d : ℤ) :
    rootsFactor d * (registeredFactor d : ℤ) = 2 * (2 - atTwo (quadFundDisc d)) := by
  by_cases h1 : d = -1
  · subst d
    decide
  by_cases h3 : d = -3
  · subst d
    decide
  simp only [rootsFactor, registeredFactor, atTwo, h1, h3, false_or, if_false]
  split_ifs <;> norm_num

/-- Dirichlet's signed first-moment formula with the exact class group in
the site statement. Its proof is the remaining classical arithmetic input. -/
def WeightedClassNumberFormula : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    let D := quadFundDisc d
    rootsFactor d * firstMoment D.natAbs (symbol D) =
      -2 * (D.natAbs : ℤ) * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) : ℤ)

/-- The weighted formula alone gives the exact registered H1. -/
theorem registered_h1 (weighted : WeightedClassNumberFormula) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 := by
  intro d hs hd
  let _ : Fact (Squarefree d) := ⟨hs⟩
  let _ : Fact (d ≠ 1) := ⟨by omega⟩
  let D := quadFundDisc d
  let q := D.natAbs
  let E := excess q (symbol D)
  let S := firstMoment q (symbol D)
  let h := Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))
  have finite : (q : ℤ)*E = (atTwo D-2)*S := registered_symbol_moment d hs hd
  have analytic : rootsFactor d*S = -2*(q : ℤ)*(h : ℤ) := weighted d hs hd
  have Dneg : D < 0 := by dsimp [D, quadFundDisc]; split_ifs <;> omega
  have qne : (q : ℤ) ≠ 0 := by
    exact_mod_cast (Int.natAbs_pos.mpr Dneg.ne).ne'
  have large : (q : ℤ) * (rootsFactor d*E) =
      (q : ℤ) * (rootsFactor d*((registeredFactor d : ℤ)*(h : ℤ))) := by
    calc
      _ = rootsFactor d * ((q : ℤ)*E) := by ring
      _ = (atTwo D-2) * (rootsFactor d*S) := by rw [finite]; ring
      _ = (q : ℤ) * ((2*(2-atTwo D))*(h : ℤ)) := by rw [analytic]; ring
      _ = _ := by rw [← factors d]; ring
  have wne : rootsFactor d ≠ 0 := by unfold rootsFactor; split_ifs <;> decide
  have e : E = (registeredFactor d : ℤ)*(h : ℤ) :=
    mul_left_cancel₀ wne (mul_left_cancel₀ qne large)
  have natE : E.natAbs = registeredFactor d * h := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs e
  simpa only [E, excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, q, D,
    registeredFactor, h] using natE

/-- The magnitude is sufficient because the registered statement takes
the absolute value of the half-period character sum. -/
def AbsoluteClassNumberFormula : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    let D := quadFundDisc d
    rootsFactor d * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) =
      2 * (D.natAbs : ℤ) * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) : ℤ)

private theorem cancel_factors {q w c k E S h : ℤ} (hq : q ≠ 0) (hw : w ≠ 0)
    (hk : k ≠ 0) (finite : q*E = k*S) (factor : w*c = 2*k) :
    w*S = 2*q*h ↔ E = c*h := by
  constructor
  · intro hs
    apply mul_left_cancel₀ hw
    apply mul_left_cancel₀ hq
    calc
      q * (w*E) = w*(q*E) := by ring
      _ = k*(w*S) := by rw [finite]; ring
      _ = q*((2*k)*h) := by rw [hs]; ring
      _ = q*(w*(c*h)) := by rw [← factor]; ring
  · intro he
    apply mul_left_cancel₀ hk
    calc
      k * (w*S) = w*(k*S) := by ring
      _ = q*((w*c)*h) := by rw [← finite, he]; ring
      _ = k*(2*q*h) := by rw [factor]; ring

private theorem absolute_at (d : ℤ) (hs : Squarefree d) (hd : d < 0) (h : ℕ) :
    let D := quadFundDisc d
    rootsFactor d * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) = 2*(D.natAbs : ℤ)*h ↔
      (excess D.natAbs (symbol D)).natAbs = registeredFactor d * h := by
  dsimp only
  let D := quadFundDisc d
  have Dneg : D < 0 := by dsimp [D, quadFundDisc]; split_ifs <;> omega
  have qpos : (0 : ℤ) < D.natAbs := by exact_mod_cast Int.natAbs_pos.mpr Dneg.ne
  have kpos : 0 < 2 - atTwo D := by unfold atTwo; split_ifs <;> decide
  have wne : rootsFactor d ≠ 0 := by unfold rootsFactor; split_ifs <;> decide
  have finite := registered_symbol_moment d hs hd
  change (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
    (atTwo D-2) * firstMoment D.natAbs (symbol D) at finite
  have af : (D.natAbs : ℤ) * ((excess D.natAbs (symbol D)).natAbs : ℤ) =
      (2-atTwo D) * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs, abs_mul, abs_of_neg Dneg,
      abs_neg, abs_abs, abs_of_nonpos (show atTwo D - 2 ≤ 0 by omega), neg_sub] using
      congrArg (fun z : ℤ ↦ |z|) finite
  have bridge := cancel_factors (h := (h : ℤ)) qpos.ne' wne kpos.ne' af (factors d)
  exact_mod_cast bridge

/-- The exact registered first hypothesis is equivalent to the unsigned
class number first moment. An analytic proof may use the norm of a Gauss sum. -/
theorem registered_h1_iff_absolute :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 ↔
      AbsoluteClassNumberFormula := by
  constructor <;> intro term d hs hd <;>
    let _ : Fact (Squarefree d) := ⟨hs⟩ <;>
    let _ : Fact (d ≠ 1) := ⟨by omega⟩
  · apply (absolute_at d hs hd _).mpr
    simpa only [excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, registeredFactor] using term d hs hd
  · have result := (absolute_at d hs hd _).mp (term d hs hd)
    simpa only [excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, registeredFactor] using result

end CohenLenstraWork.QuadraticExcessFirstMoment

/-
# The class number residue for the quadratic algebra in the conjecture

The field signature and regulator are proved from the negative radicand.
The Dirichlet L-value corollary takes the quadratic zeta factorization on
the real interval above one as its hypothesis.
-/

namespace CohenLenstraWork.ImaginaryQuadraticResidue

open NumberField NumberField.InfinitePlace Filter
open scoped Classical NumberField Topology

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

/-- The exact quadratic algebra used by the registry. -/
abbrev K := QuadraticAlgebra ℚ (d : ℚ) 0

theorem totally_complex (hd : d < 0) : IsTotallyComplex (K d) := by
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro hr
  let φ := v.embedding_of_isReal hr
  let x : K d := QuadraticAlgebra.omega
  have hx : x*x = (d : K d) := by
    simpa only [x, map_zero, zero_mul, add_zero, map_intCast] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ℚ) (a := (d : ℚ)) (b := 0))
  have hs := congrArg φ hx
  change φ (x*x) = φ (d : K d) at hs
  rw [map_mul, map_intCast] at hs
  have neg : (d : ℝ) < 0 := by exact_mod_cast hd
  nlinarith [sq_nonneg (φ x)]

theorem signature (hd : d < 0) :
    nrRealPlaces (K d) = 0 ∧ nrComplexPlaces (K d) = 1 := by
  let := totally_complex d hd
  have deg := IsTotallyComplex.finrank (K d)
  rw [show Module.finrank ℚ (K d) = 2 from
    QuadraticAlgebra.finrank_eq_two (R := ℚ) (a := (d : ℚ)) (b := 0)] at deg
  exact ⟨IsTotallyComplex.nrRealPlaces_eq_zero _, by omega⟩

theorem unit_rank (hd : d < 0) : Units.rank (K d) = 0 := by
  obtain ⟨hr, hc⟩ := signature d hd
  simp only [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]

theorem regulator_one (hd : d < 0) : Units.regulator (K d) = 1 := by
  classical
  have rank0 := unit_rank d hd
  have det0 {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin (Units.rank (K d)) ≃ ι)
      (M : Matrix ι ι ℝ) : |M.det| = 1 := by
    let _ : IsEmpty ι := ⟨fun i ↦ by have := (e.symm i).isLt; omega⟩
    simp
  rw [Units.regulator_eq_det']
  exact det0 (Units.equivFinRank (K d)) _

/-- The analytic residue with exactly the class group in the conjecture. -/
theorem residue (hd : d < 0) :
    dedekindZeta_residue (K d) =
      (2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) := by
  obtain ⟨hr, hc⟩ := signature d hd
  simp [dedekindZeta_residue_def, hr, hc, regulator_one d hd, classNumber,
    Nat.card_eq_fintype_card]

/-- Taking the residue in a factorization on the real ray needs no
analytic continuation of the Dedekind zeta function. -/
theorem lvalue_of_factorization (F : Type*) [Field F] [NumberField F]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (factor : ∀ s : ℝ, 1 < s →
      dedekindZeta F s = riemannZeta s * χ.LFunction s) :
    χ.LFunction 1 = (dedekindZeta_residue F : ℂ) := by
  have coe_one : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have punctured : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨coe_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact show (s : ℂ) ≠ 1 by exact_mod_cast (show (1 : ℝ) < s from hs).ne'
  have rz := riemannZeta_residue_one.comp punctured
  have atone := ((DirichletCharacter.differentiable_LFunction hne 1).continuousAt.tendsto).comp coe_one
  have limit : Tendsto (fun s : ℝ ↦ ((s : ℂ)-1)*dedekindZeta F s)
      (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have product := rz.mul atone
    rw [one_mul] at product
    apply product.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, factor s hs, mul_assoc]
  apply tendsto_nhds_unique limit
  simpa using tendsto_sub_one_mul_dedekindZeta_nhdsGT F

/-- Counting ideals of each positive norm by the quadratic divisor sum gives
the complete zeta factorization on the half-plane of absolute convergence. -/
theorem factorization_of_counts (F : Type*) [Field F] [NumberField F]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ) =
        ∑ a ∈ n.divisors, χ a) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = riemannZeta s * χ.LFunction s := by
  unfold dedekindZeta
  rw [← LSeries_one_eq_riemannZeta hs, DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)]
  apply LSeries_congr
  intro n hn
  rw [counts n hn, LSeries.convolution_def]
  symm
  simpa using (Nat.sum_divisorsAntidiagonal' (n := n)
    (fun (_ : ℕ) (a : ℕ) ↦ χ (a : ZMod N)))

/-- For the registered field, the finite ideal counts determine L(1,χ) in
terms of the literal class-group cardinality. -/
theorem lvalue_of_counts (hd : d < 0) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} : ℂ) =
        ∑ a ∈ n.divisors, χ a) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  rw [← residue d hd]
  exact lvalue_of_factorization _ χ hne (fun _ hs ↦ factorization_of_counts _ χ counts hs)

end CohenLenstraWork.ImaginaryQuadraticResidue

/-
# Quadratic ideals in triangular lattice coordinates

Use the basis 1, ω with ω² = uω - v. The two lattice generators have
coordinates (r,0) and (b,c). Multiplication by ω sends (x,y) to
(-vy,x+uy).
-/

namespace CohenLenstraWork.QuadraticIdealLattice

def member (r b c x y : ℤ) : Prop :=
  ∃ i j : ℤ, x = r*i + b*j ∧ y = c*j

def stable (u v r b c : ℤ) : Prop :=
  ∀ x y, member r b c x y → member r b c (-v*y) (x+u*y)

/-- Stability of a full-rank triangular lattice under ω is exactly a
single quadratic congruence after removing the common factor c. -/
theorem stable_iff (u v r b c : ℤ) (hr : r ≠ 0) (hc : c ≠ 0) :
    stable u v r b c ↔
      ∃ a t : ℤ, r = c*a ∧ b = c*t ∧ a ∣ t^2 + u*t + v := by
  constructor
  · intro closed
    have first : member r b c r 0 := ⟨1, 0, by ring, by ring⟩
    have second : member r b c b c := ⟨0, 1, by ring, by ring⟩
    obtain ⟨i, a, hx, hy⟩ := closed r 0 first
    have r_eq : r = c*a := by simpa using hy
    have a_ne : a ≠ 0 := by intro h; apply hr; simp [r_eq,h]
    have z : a * (c*i+b) = 0 := by
      calc
        _ = r*i+b*a := by rw [r_eq]; ring
        _ = 0 := by simpa using hx.symm
    have bi := (mul_eq_zero.mp z).resolve_left a_ne
    let t := -i
    have b_eq : b = c*t := by dsimp [t]; linarith
    obtain ⟨j, s, sx, sy⟩ := closed b c second
    have s_eq : s = t+u := by
      apply mul_left_cancel₀ hc
      rw [← sy, b_eq]
      ring
    refine ⟨a,t,r_eq,b_eq,-j,?_⟩
    have identity : c*(-v) = c*(a*j+t*(t+u)) := by
      calc
        _ = -v*c := by ring
        _ = r*j+b*s := sx
        _ = _ := by rw [r_eq,b_eq,s_eq]; ring
    have reduced := mul_left_cancel₀ hc identity
    linarith only [show -v = a*j+t*(t+u) from reduced]
  · rintro ⟨a,t,rfl,rfl,k,hk⟩ x y ⟨i,j,rfl,rfl⟩
    refine ⟨-t*i-k*j, a*i+(t+u)*j, ?_, by ring⟩
    calc
      _ = c*(-v*j) := by ring
      _ = c*((-(a*k)+t^2+u*t)*j) := by rw [← hk]; ring
      _ = _ := by ring

/-- A stable lattice gives an ideal of the integral quadratic order. -/
def asIdeal (u v r b c : ℤ) (closed : stable u v r b c) :
    Ideal (QuadraticAlgebra ℤ (-v) u) where
  carrier := {z | member r b c z.re z.im}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    intro z w hz hw
    obtain ⟨i,j,hx,hy⟩ := hz
    obtain ⟨k,l,wx,wy⟩ := hw
    refine ⟨i+k,j+l,?_,?_⟩
    · change z.re+w.re = _
      rw [hx,wx]
      ring
    · change z.im+w.im = _
      rw [hy,wy]
      ring
  smul_mem' := by
    intro z w hw
    obtain ⟨k,l,ox,oy⟩ := closed w.re w.im hw
    obtain ⟨i,j,hx,hy⟩ := hw
    refine ⟨z.re*i+z.im*k,z.re*j+z.im*l,?_,?_⟩
    · change z.re*w.re+(-v)*z.im*w.im = _
      linear_combination z.re*hx + z.im*ox
    · change z.re*w.im+z.im*w.re+u*z.im*w.im = _
      linear_combination z.re*hy + z.im*oy

/-- The congruence characterizes genuine ideals with the stated lattice. -/
theorem ideal_iff (u v r b c : ℤ) (hr : r ≠ 0) (hc : c ≠ 0) :
    (∃ I : Ideal (QuadraticAlgebra ℤ (-v) u),
      ∀ z, z ∈ I ↔ member r b c z.re z.im) ↔
      ∃ a t : ℤ, r = c*a ∧ b = c*t ∧ a ∣ t^2 + u*t + v := by
  rw [← stable_iff u v r b c hr hc]
  constructor
  · rintro ⟨I,hi⟩ x y hxy
    let w : QuadraticAlgebra ℤ (-v) u := ⟨x,y⟩
    have hw : w ∈ I := (hi w).mpr hxy
    have prod := (hi _).mp (I.mul_mem_left QuadraticAlgebra.omega hw)
    simpa only [w, QuadraticAlgebra.omega_mul_mk] using prod
  · exact fun h ↦ ⟨asIdeal u v r b c h, fun _ ↦ Iff.rfl⟩

end CohenLenstraWork.QuadraticIdealLattice

/-
# The index of a triangular ideal in an integral quadratic order

Reducing the second coordinate changes the first coordinate by the shear b.
Each residue class has one representative in the rectangle [0,r) × [0,c).
-/

namespace CohenLenstraWork.QuadraticIdealLattice

private theorem eq_of_dvd_sub {m x y : ℤ} (hx : 0 ≤ x) (hxm : x < m)
    (hy : 0 ≤ y) (hym : y < m) (h : m ∣ x-y) : x = y := by
  have hmod : y % m = x % m := Int.modEq_iff_dvd.mpr h
  simpa only [Int.emod_eq_of_lt hx hxm, Int.emod_eq_of_lt hy hym] using hmod.symm

theorem unique_representative {r b c x y x' y' : ℤ} (hc : 0 < c)
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < c)
    (hx' : 0 ≤ x' ∧ x' < r) (hy' : 0 ≤ y' ∧ y' < c)
    (h : member r b c (x-x') (y-y')) : x = x' ∧ y = y' := by
  obtain ⟨i,j,xx,yy⟩ := h
  have same_y := eq_of_dvd_sub hy.1 hy.2 hy'.1 hy'.2 (show c ∣ y-y' from ⟨j,yy⟩)
  rw [same_y, sub_self] at yy
  have j0 := (mul_eq_zero.mp yy.symm).resolve_left hc.ne'
  rw [j0,mul_zero,add_zero] at xx
  exact ⟨eq_of_dvd_sub hx.1 hx.2 hx'.1 hx'.2 ⟨i,xx⟩,same_y⟩

theorem reduce_to_rectangle (r b c x y : ℤ) :
    member r b c (x - ((x-b*(y/c))%r)) (y-y%c) := by
  refine ⟨(x-b*(y/c))/r,y/c,?_,?_⟩
  · linarith only [Int.emod_add_mul_ediv (x-b*(y/c)) r]
  · linarith only [Int.emod_add_mul_ediv y c]

/-- Every triangular ideal has index equal to the product of the positive
diagonal entries, for any value of the shear b. -/
theorem quotient_card (u v b : ℤ) (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (closed : stable u v r b c) :
    Nat.card (QuadraticAlgebra ℤ (-v) u ⧸ asIdeal u v r b c closed) = r*c := by
  let I := asIdeal u v r b c closed
  let f (p : Fin r × Fin c) := Ideal.Quotient.mk I
    (⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ : QuadraticAlgebra ℤ (-v) u)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have xy := Ideal.Quotient.eq.mp h
    have pair := unique_representative (b := b) (r := (r : ℤ)) (c := (c : ℤ))
      (by exact_mod_cast hc)
      (x := (i.val : ℤ)) (y := (j.val : ℤ)) (x' := (k.val : ℤ)) (y' := (l.val : ℤ))
      ⟨by positivity, by exact_mod_cast i.isLt⟩ ⟨by positivity, by exact_mod_cast j.isLt⟩
      ⟨by positivity, by exact_mod_cast k.isLt⟩ ⟨by positivity, by exact_mod_cast l.isLt⟩ xy
    exact Prod.ext (Fin.ext (Int.ofNat_inj.mp pair.1)) (Fin.ext (Int.ofNat_inj.mp pair.2))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    let x := w.re
    let y := w.im
    let X := (x-b*(y/(c : ℤ)))%(r : ℤ)
    let Y := y%(c : ℤ)
    have rpos : (0 : ℤ) < r := by exact_mod_cast hr
    have cpos : (0 : ℤ) < c := by exact_mod_cast hc
    have hX : 0 ≤ X := Int.emod_nonneg _ rpos.ne'
    have hY : 0 ≤ Y := Int.emod_nonneg _ cpos.ne'
    refine ⟨(⟨X.toNat, (Int.toNat_lt hX).mpr (Int.emod_lt_of_pos _ rpos)⟩,
      ⟨Y.toNat, (Int.toNat_lt hY).mpr (Int.emod_lt_of_pos _ cpos)⟩),?_⟩
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    change member r b c (x-(X.toNat : ℤ)) (y-(Y.toNat : ℤ))
    rw [Int.toNat_of_nonneg hX, Int.toNat_of_nonneg hY]
    exact reduce_to_rectangle _ _ _ _ _
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

end CohenLenstraWork.QuadraticIdealLattice

/-
# Normal forms for finite-index ideals of integral quadratic orders

The horizontal intersection and the vertical projection are integer ideals.
Their positive generators give the two diagonal entries of the normal form.
-/

namespace CohenLenstraWork.QuadraticIdealLattice

abbrev Order (u v : ℤ) := QuadraticAlgebra ℤ (-v) u

variable {u v : ℤ}

private theorem scale_mem (I : Ideal (Order u v)) (k : ℤ) {x y : ℤ}
    (h : (⟨x,y⟩ : Order u v) ∈ I) : (⟨k*x,k*y⟩ : Order u v) ∈ I := by
  simpa [QuadraticAlgebra.mk_mul_mk] using I.mul_mem_left (⟨k,0⟩ : Order u v) h

private def horizontal (I : Ideal (Order u v)) : Ideal ℤ where
  carrier := {x | (⟨x,0⟩ : Order u v) ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := by
    intro x y hx hy
    have h := I.add_mem hx hy
    change (⟨x+y,0+0⟩ : Order u v) ∈ I at h
    change (⟨x+y,0⟩ : Order u v) ∈ I
    simpa only [add_zero] using h
  smul_mem' := by intro k x hx; simpa using scale_mem I k hx

private def vertical (I : Ideal (Order u v)) : Ideal ℤ where
  carrier := {y | ∃ x : ℤ, (⟨x,y⟩ : Order u v) ∈ I}
  zero_mem' := ⟨0,I.zero_mem⟩
  add_mem' := by
    rintro y z ⟨x,hx⟩ ⟨w,hw⟩
    exact ⟨x+w,I.add_mem hx hw⟩
  smul_mem' := by rintro k y ⟨x,hx⟩; exact ⟨k*x,scale_mem I k hx⟩

private theorem generator (J : Ideal ℤ) (x : ℤ) :
    x ∈ J ↔ (Ideal.absNorm J : ℤ) ∣ x := by
  conv_lhs => rw [← Int.ideal_span_absNorm_eq_self J]
  exact Ideal.mem_span_singleton

def Normal (I : Ideal (Order u v)) (r c : ℕ) (b : ℤ) : Prop :=
  0 < r ∧ 0 < c ∧ 0 ≤ b ∧ b < r ∧ ∀ z, z ∈ I ↔ member r b c z.re z.im

private theorem exists_normal_of_integer (I : Ideal (Order u v)) (k : ℤ) (hk : k ≠ 0)
    (hI : (⟨k,0⟩ : Order u v) ∈ I) : ∃ r c b, Normal I r c b := by
  let r := Ideal.absNorm (horizontal I)
  let c := Ideal.absNorm (vertical I)
  have horizontal_iff (x : ℤ) : (⟨x,0⟩ : Order u v) ∈ I ↔ (r : ℤ) ∣ x :=
    generator (horizontal I) x
  have vertical_iff (y : ℤ) :
      (∃ x : ℤ, (⟨x,y⟩ : Order u v) ∈ I) ↔ (c : ℤ) ∣ y := generator (vertical I) y
  have hvk : (⟨0,k⟩ : Order u v) ∈ I := by
    simpa only [QuadraticAlgebra.omega_mul_mk, mul_zero, add_zero] using
      I.mul_mem_left QuadraticAlgebra.omega hI
  have pos_of_dvd (m : ℕ) (hm : (m : ℤ) ∣ k) : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0,hk] at hm
  have hr := pos_of_dvd r ((horizontal_iff k).mp hI)
  have hc := pos_of_dvd c ((vertical_iff k).mp ⟨0,hvk⟩)
  have hR : (⟨(r : ℤ),0⟩ : Order u v) ∈ I := (horizontal_iff _).mpr dvd_rfl
  obtain ⟨w,hw⟩ := (vertical_iff (c : ℤ)).mpr dvd_rfl
  let b := w%(r : ℤ)
  have rp : (0 : ℤ) < r := by exact_mod_cast hr
  have hb : (⟨b,(c : ℤ)⟩ : Order u v) ∈ I := by
    have hsub := I.sub_mem hw (scale_mem I (w/(r : ℤ)) hR)
    have mod_eq : w-(w/(r : ℤ))*(r : ℤ) = b := by
      dsimp [b]
      linarith only [Int.emod_add_mul_ediv w (r : ℤ)]
    simpa only [QuadraticAlgebra.mk_sub_mk, mul_zero, sub_zero, mod_eq] using hsub
  refine ⟨r,c,b,hr,hc,Int.emod_nonneg _ rp.ne',Int.emod_lt_of_pos _ rp,?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := (vertical_iff y).mp ⟨x,hz⟩
    have hh : (⟨x-j*b,0⟩ : Order u v) ∈ I := by
      have hsub := I.sub_mem hz (scale_mem I j hb)
      simpa only [QuadraticAlgebra.mk_sub_mk, hj, mul_comm j (c : ℤ), sub_self] using hsub
    obtain ⟨i,hi⟩ := (horizontal_iff _).mp hh
    exact ⟨i,j,by dsimp; linarith only [hi],hj⟩
  · rintro ⟨i,j,hx,hy⟩
    have hsum := I.add_mem (scale_mem I i hR) (scale_mem I j hb)
    change (⟨i*(r : ℤ)+j*b,i*0+j*(c : ℤ)⟩ : Order u v) ∈ I at hsum
    change x = _ at hx
    change y = _ at hy
    simpa only [mul_zero, zero_add, mul_comm i (r : ℤ),
      mul_comm j b, mul_comm j (c : ℤ), ← hx, ← hy] using hsum

/-- Every ideal with positive quotient cardinality has a reduced triangular basis. -/
theorem exists_normal (I : Ideal (Order u v)) (hq : Nat.card (Order u v ⧸ I) ≠ 0) :
    ∃ r c b, Normal I r c b := by
  let _ : Finite (Order u v ⧸ I) := Nat.finite_of_card_ne_zero hq
  let _ := Fintype.ofFinite (Order u v ⧸ I)
  let n := Nat.card (Order u v ⧸ I)
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hq
  apply exists_normal_of_integer I (n : ℤ) hn
  have hcast : (n : Order u v) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_natCast]
    simpa only [n,Nat.card_eq_fintype_card] using Nat.cast_card_eq_zero (Order u v ⧸ I))
  exact hcast

private theorem axis_iff (r b c x : ℤ) (hc : c ≠ 0) :
    member r b c x 0 ↔ r ∣ x := by
  constructor
  · rintro ⟨i,j,xx,yy⟩
    have j0 := (mul_eq_zero.mp yy.symm).resolve_left hc
    exact ⟨i,by simpa [j0] using xx⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,0,by simpa using hi,by simp⟩

private theorem projection_iff (r b c y : ℤ) : (∃ x, member r b c x y) ↔ c ∣ y := by
  constructor
  · rintro ⟨x,i,j,_,hy⟩
    exact ⟨j,hy⟩
  · rintro ⟨j,hy⟩
    exact ⟨b*j,0,j,by ring,hy⟩

/-- The two positive diagonals and the reduced shear are uniquely determined
by the ideal. -/
theorem normal_unique {I : Ideal (Order u v)} {r c r' c' : ℕ} {b b' : ℤ}
    (h : Normal I r c b) (h' : Normal I r' c' b') : r = r' ∧ c = c' ∧ b = b' := by
  obtain ⟨hr,hc,hb,hbr,rep⟩ := h
  obtain ⟨hr',hc',hb',hbr',rep'⟩ := h'
  have same (x y : ℤ) : member r b c x y ↔ member r' b' c' x y :=
    (rep ⟨x,y⟩).symm.trans (rep' ⟨x,y⟩)
  have slices (x : ℤ) : (r : ℤ) ∣ x ↔ (r' : ℤ) ∣ x :=
    (axis_iff r b c x (by exact_mod_cast hc.ne')).symm.trans <|
      (same x 0).trans (axis_iff r' b' c' x (by exact_mod_cast hc'.ne'))
  have projections (y : ℤ) : (c : ℤ) ∣ y ↔ (c' : ℤ) ∣ y :=
    (projection_iff r b c y).symm.trans <|
      (exists_congr fun x ↦ same x y).trans (projection_iff r' b' c' y)
  have re : r = r' := by
    exact_mod_cast Int.dvd_antisymm (Int.natCast_nonneg r) (Int.natCast_nonneg r')
      ((slices _).mpr dvd_rfl) ((slices _).mp dvd_rfl)
  have ce : c = c' := by
    exact_mod_cast Int.dvd_antisymm (Int.natCast_nonneg c) (Int.natCast_nonneg c')
      ((projections _).mpr dvd_rfl) ((projections _).mp dvd_rfl)
  subst r'
  subst c'
  obtain ⟨i,j,hx,hy⟩ := (same b (c : ℤ)).mp ⟨0,1,by ring,by ring⟩
  have jne : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have j1 : j = 1 := mul_left_cancel₀ jne (by simpa using hy.symm)
  rw [j1,mul_one] at hx
  have mod_eq : b' % (r : ℤ) = b % (r : ℤ) := Int.modEq_iff_dvd.mpr
    (show (r : ℤ) ∣ b-b' from ⟨i,by linarith only [hx]⟩)
  exact ⟨rfl,rfl,by simpa only [Int.emod_eq_of_lt hb hbr,Int.emod_eq_of_lt hb' hbr']
    using mod_eq.symm⟩

theorem normal_card {I : Ideal (Order u v)} {r c : ℕ} {b : ℤ} (h : Normal I r c b) :
    Nat.card (Order u v ⧸ I) = r*c := by
  obtain ⟨hr,hc,_,_,rep⟩ := h
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have closed := (stable_iff u v r b c hr0 hc0).mpr
    ((ideal_iff u v r b c hr0 hc0).mp ⟨I,rep⟩)
  have eqI : I = asIdeal u v r b c closed := SetLike.ext rep
  rw [eqI]
  exact quotient_card u v b r c hr hc closed

end CohenLenstraWork.QuadraticIdealLattice

/-
# Exact parameters for ideals of each positive index

An ideal of index n in the order generated by ω, with ω² = uω - v,
corresponds to three natural numbers c,a,t satisfying a c² = n,
0 ≤ t < a, and t² + ut + v = 0 modulo a.
-/

namespace CohenLenstraWork.QuadraticIdealLattice

structure Parameters (u v : ℤ) (n : ℕ) where
  c : ℕ
  a : ℕ
  t : ℕ
  c_pos : 0 < c
  a_pos : 0 < a
  t_lt : t < a
  index_eq : a*c^2 = n
  root : (a : ℤ) ∣ (t : ℤ)^2 + u*t + v

variable {u v : ℤ} {n : ℕ}

private theorem parameters_stable (p : Parameters u v n) :
    stable u v (p.c*p.a) (p.c*p.t) p.c := by
  have cp : (0 : ℤ) < p.c := by exact_mod_cast p.c_pos
  have ap : (0 : ℤ) < p.a := by exact_mod_cast p.a_pos
  apply (stable_iff _ _ _ _ _ (mul_pos cp ap).ne' cp.ne').mpr
  exact ⟨p.a,p.t,rfl,rfl,p.root⟩

def Parameters.ideal (p : Parameters u v n) : Ideal (Order u v) :=
  asIdeal u v (p.c*p.a) (p.c*p.t) p.c (parameters_stable p)

private theorem Parameters.normal (p : Parameters u v n) :
    Normal p.ideal (p.c*p.a) p.c ((p.c : ℤ)*p.t) := by
  refine ⟨Nat.mul_pos p.c_pos p.a_pos,p.c_pos,by positivity,?_,?_⟩
  · exact_mod_cast Nat.mul_lt_mul_of_pos_left p.t_lt p.c_pos
  · intro z
    rw [Nat.cast_mul]
    rfl

theorem Parameters.card (p : Parameters u v n) : Nat.card (Order u v ⧸ p.ideal) = n := by
  calc
    _ = p.c*p.a*p.c := normal_card p.normal
    _ = p.a*p.c^2 := by ring
    _ = n := p.index_eq

private def parametersMap (p : Parameters u v n) :
    {I : Ideal (Order u v) // Nat.card (Order u v ⧸ I) = n} := ⟨p.ideal,p.card⟩

private theorem parameters_injective : Function.Injective (@parametersMap u v n) := by
  intro p q h
  have he : p.ideal = q.ideal := congrArg Subtype.val h
  have normalQ : Normal p.ideal (q.c*q.a) q.c ((q.c : ℤ)*q.t) := he ▸ q.normal
  obtain ⟨hra,hc,hct⟩ := normal_unique p.normal normalQ
  have ha : p.a = q.a := Nat.eq_of_mul_eq_mul_left p.c_pos (hc ▸ hra)
  have ht : p.t = q.t := by
    have cp : (p.c : ℤ) ≠ 0 := by exact_mod_cast p.c_pos.ne'
    exact_mod_cast mul_left_cancel₀ cp (show (p.c : ℤ)*p.t = (p.c : ℤ)*q.t by
      simpa only [← hc] using hct)
  cases p
  cases q
  congr

private theorem parameters_surjective (hn : n ≠ 0) : Function.Surjective (@parametersMap u v n) := by
  rintro ⟨I,hi⟩
  obtain ⟨r,c,b,h⟩ := exists_normal I (hi ▸ hn)
  obtain ⟨hr,hc,hb,hbr,rep⟩ := h
  have rp : (0 : ℤ) < r := by exact_mod_cast hr
  have cp : (0 : ℤ) < c := by exact_mod_cast hc
  obtain ⟨a,t,hra,hct,root⟩ := (ideal_iff u v r b c rp.ne' cp.ne').mp ⟨I,rep⟩
  have ap : 0 < a := pos_of_mul_pos_right (hra ▸ rp) cp.le
  have tp : 0 ≤ t := nonneg_of_mul_nonneg_right (hct ▸ hb) cp
  have ta : t < a := (mul_lt_mul_iff_of_pos_left cp).mp (hct ▸ hra ▸ hbr)
  let A := a.toNat
  let T := t.toNat
  have ae : (A : ℤ) = a := Int.toNat_of_nonneg ap.le
  have te : (T : ℤ) = t := Int.toNat_of_nonneg tp
  have ran : r = c*A := by exact_mod_cast (show (r : ℤ) = (c : ℤ)*A by rw [ae,hra])
  have cardI := normal_card (show Normal I r c b from ⟨hr,hc,hb,hbr,rep⟩)
  let p : Parameters u v n :=
    {c := c, a := A, t := T, c_pos := hc,
     a_pos := by exact_mod_cast (ae ▸ ap),
     t_lt := by exact_mod_cast (show (T : ℤ) < (A : ℤ) by rw [te,ae]; exact ta),
     index_eq := by rw [← hi,cardI,ran]; ring,
     root := by simpa only [ae,te] using root}
  refine ⟨p,Subtype.ext ?_⟩
  apply SetLike.ext
  intro z
  change member ((c : ℤ)*A) ((c : ℤ)*T) c z.re z.im ↔ z ∈ I
  rw [ae,te,← hra,← hct]
  exact (rep z).symm

/-- Each ideal of positive index occurs exactly once among the parameters. -/
theorem parameters_bijective (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (fun p : Parameters u v n ↦
      (⟨p.ideal,p.card⟩ : {I : Ideal (Order u v) // Nat.card (Order u v ⧸ I) = n})) :=
  ⟨parameters_injective,parameters_surjective hn⟩

/-- The equivalence used for counting ideals of any positive index. -/
noncomputable def idealsEquivParameters (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Parameters u v n ≃ {I : Ideal (Order u v) // Nat.card (Order u v ⧸ I) = n} :=
  Equiv.ofBijective parametersMap (parameters_bijective u v n hn)

theorem ideal_count (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal (Order u v) // Nat.card (Order u v ⧸ I) = n} =
      Nat.card (Parameters u v n) := (Nat.card_congr (idealsEquivParameters u v n hn)).symm

end CohenLenstraWork.QuadraticIdealLattice

/-
# Integral coordinates in the registered imaginary quadratic field

The trace and norm are rational integers. Squarefreeness then bounds the
denominators of both coordinates, and reduction modulo four determines
which quadratic integral basis is needed.
-/

namespace CohenLenstraWork.QuadraticIntegralCoordinates

abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

/-- If d is squarefree and d x² is a rational integer, the denominator of
x is one. -/
theorem denominator_one (d : ℤ) (hd : Squarefree d) (x : ℚ) (k : ℤ)
    (h : (d : ℚ)*x^2 = k) : x.den = 1 := by
  have identity : d*x.num^2 = k*(x.den : ℤ)^2 := by
    exact_mod_cast (show (d : ℚ)*(x.num : ℚ)^2 = (k : ℚ)*(x.den : ℚ)^2 by
      rw [← x.mul_den_eq_num, ← h]
      ring)
  have nat_eq := congrArg Int.natAbs identity
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at nat_eq
  have cop := (x.reduced.symm.pow_left 2).pow_right 2
  have dvd : x.den^2 ∣ d.natAbs*x.num.natAbs^2 :=
    ⟨k.natAbs,nat_eq.trans (Nat.mul_comm _ _)⟩
  have hdvd := cop.dvd_of_dvd_mul_right dvd
  exact Nat.isUnit_iff.mp (Int.squarefree_natAbs.mpr hd x.den (by simpa [pow_two] using hdvd))

private theorem square_mod_four (a : ℤ) : a^2 % 4 = a%2 := by
  rw [pow_two,Int.mul_emod]
  have h0 := Int.emod_nonneg a (show (4 : ℤ) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 4 by decide)
  rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

private theorem parities (d m k N : ℤ) (hs : Squarefree d)
    (eqn : m^2-d*k^2=4*N) :
    (d%4=1 → m%2=k%2) ∧ (d%4≠1 → m%2=0 ∧ k%2=0) := by
  have four : ¬4 ∣ d := by
    intro h
    have bad := hs 2 (show (2 : ℤ)*2 ∣ d from h)
    norm_num [Int.isUnit_iff] at bad
  have congr := congrArg (fun z : ℤ ↦ z%4) eqn
  change (m^2-d*k^2)%4 = (4*N)%4 at congr
  rw [Int.sub_emod,Int.mul_emod d, square_mod_four, square_mod_four] at congr
  have hm : 0 ≤ m%2 ∧ m%2<2 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hk : 0 ≤ k%2 ∧ k%2<2 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm0|hm0 <;>
    rcases (show k%2=0 ∨ k%2=1 by omega) with hk0|hk0 <;>
    simp_all <;> omega

/-- Trace and norm of an integral element lie in ℤ. The proof uses
conjugation in the very quadratic algebra that appears in the registry. -/
theorem trace_norm_integers (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (z : K d) (hz : IsIntegral ℤ z) :
    ∃ m N : ℤ, 2*z.re = (m : ℚ) ∧ z.re^2-(d : ℚ)*z.im^2 = (N : ℚ) := by
  have star_integral : IsIntegral ℤ (star z) := IsIntegral.map (starRingEnd (K d)).toIntAlgHom hz
  have trace_integral : IsIntegral ℤ (QuadraticAlgebra.trace z) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ (K d)).injective).mp
    have sum := hz.add star_integral
    rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star z] at sum
    apply (congrArg (fun x : K d ↦ IsIntegral ℤ x) ?_).mpr sum
    exact DFunLike.congr_fun (RingHom.ext_rat _ _) _
  have norm_integral : IsIntegral ℤ z.norm := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ (K d)).injective).mp
    have product := hz.mul star_integral
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star z] at product
    apply (congrArg (fun x : K d ↦ IsIntegral ℤ x) ?_).mpr product
    exact DFunLike.congr_fun (RingHom.ext_rat _ _) _
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral trace_integral
  obtain ⟨N,hN⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral norm_integral
  refine ⟨m,N,?_,?_⟩
  · simpa [QuadraticAlgebra.trace_def] using hm.symm
  · simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hN.symm

/-- The coordinates of every integral element are integer combinations
of 1 and either (1+√d)/2 or √d, as determined by d modulo four. -/
theorem coordinates (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (z : K d) (hz : IsIntegral ℤ z) :
    if d%4=1 then ∃ i j : ℤ, z.re = i+(j : ℚ)/2 ∧ z.im = (j : ℚ)/2
    else ∃ i j : ℤ, z.re = (i : ℚ) ∧ z.im = (j : ℚ) := by
  obtain ⟨m,N,hm,hN⟩ := trace_norm_integers d z hz
  let k := (2*z.im).num
  have relation : (d : ℚ)*(2*z.im)^2 = ((m^2-4*N : ℤ) : ℚ) := by
    push_cast
    rw [← hm,← hN]
    ring
  have den := denominator_one d Fact.out (2*z.im) (m^2-4*N) relation
  have hk : (k : ℚ) = 2*z.im := (Rat.den_eq_one_iff _).mp den
  have eqn : m^2-d*k^2=4*N := by
    exact_mod_cast (show (m : ℚ)^2-(d : ℚ)*(k : ℚ)^2=4*(N : ℚ) by
      rw [hk,← hm,← hN]
      ring)
  have parity := parities d m k N Fact.out eqn
  split_ifs with h
  · have hm2 := parity.1 h
    have hi : 2*((m-k)/2)=m-k := by omega
    have hiq : (2 : ℚ)*(((m-k)/2 : ℤ) : ℚ)=(m : ℚ)-(k : ℚ) := by exact_mod_cast hi
    exact ⟨(m-k)/2,k,by linarith,by linarith⟩
  · obtain ⟨pm,pk⟩ := parity.2 h
    have mi : 2*(m/2) = m := by omega
    have ki : 2*(k/2) = k := by omega
    have mq : (2 : ℚ)*((m/2 : ℤ) : ℚ) = (m : ℚ) := by exact_mod_cast mi
    have kq : (2 : ℚ)*((k/2 : ℤ) : ℚ) = (k : ℚ) := by exact_mod_cast ki
    exact ⟨m/2,k/2,by linarith,by linarith⟩

end CohenLenstraWork.QuadraticIntegralCoordinates

/-
# A concrete integral basis for the registry’s quadratic field

The quadratic order with its integral generator maps isomorphically onto
the full ring of integers of the field appearing in the conjecture.
-/

namespace CohenLenstraWork.QuadraticIntegralCoordinates

open NumberField CohenLenstraWork.QuadraticIdealLattice
open scoped NumberField

def U (d : ℤ) : ℤ := if d%4=1 then 1 else 0

def V (d : ℤ) : ℤ := if d%4=1 then (1-d)/4 else -d

abbrev A (d : ℤ) := Order (U d) (V d)

/-- Send the integral generator to (1+√d)/2 or √d. -/
def basisMap (d : ℤ) : A d →+* K d where
  toFun z := if d%4=1 then ⟨(z.re : ℚ)+(z.im : ℚ)/2,(z.im : ℚ)/2⟩
    else ⟨(z.re : ℚ),(z.im : ℚ)⟩
  map_zero' := by split_ifs <;> ext <;> simp
  map_one' := by
    change (if d%4=1 then (⟨(1 : ℚ)+0/2,0/2⟩ : K d) else ⟨1,0⟩) = ⟨1,0⟩
    split_ifs <;> norm_num
  map_add' := by
    intro z w
    split_ifs <;> ext <;> simp <;> ring
  map_mul' := by
    intro z w
    by_cases h : d%4=1
    · have iv : 4*((1-d)/4) = 1-d := by omega
      have qv : (((1-d)/4 : ℤ) : ℚ) = (1-(d : ℚ))/4 := by
        have casted : (4 : ℚ)*(((1-d)/4 : ℤ) : ℚ) = 1-(d : ℚ) := by exact_mod_cast iv
        linarith
      apply QuadraticAlgebra.ext <;> simp [h, U, V, qv] <;> ring
    · apply QuadraticAlgebra.ext <;> simp [h, U, V]

theorem basisMap_injective (d : ℤ) : Function.Injective (basisMap d) := by
  intro z w eqn
  have hr := congrArg QuadraticAlgebra.re eqn
  have hi := congrArg QuadraticAlgebra.im eqn
  by_cases h : d%4=1
  · simp only [basisMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, if_pos h] at hr hi
    apply QuadraticAlgebra.ext
    · exact_mod_cast (show (z.re : ℚ) = (w.re : ℚ) by linarith)
    · exact_mod_cast (show (z.im : ℚ) = (w.im : ℚ) by linarith)
  · simp only [basisMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h] at hr hi
    exact QuadraticAlgebra.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

theorem integral_iff_in_range (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (z : K d) :
    IsIntegral ℤ z ↔ z ∈ Set.range (basisMap d) := by
  constructor
  · intro hz
    have coord := coordinates d z hz
    by_cases h : d%4=1
    · rw [if_pos h] at coord
      obtain ⟨i,j,hr,hi⟩ := coord
      exact ⟨⟨i,j⟩,QuadraticAlgebra.ext (by simpa [basisMap,h] using hr.symm)
        (by simpa [basisMap,h] using hi.symm)⟩
    · rw [if_neg h] at coord
      obtain ⟨i,j,hr,hi⟩ := coord
      exact ⟨⟨i,j⟩,QuadraticAlgebra.ext (by simpa [basisMap,h] using hr.symm)
        (by simpa [basisMap,h] using hi.symm)⟩
  · rintro ⟨x,rfl⟩
    exact IsIntegral.map (basisMap d).toIntAlgHom (IsIntegral.of_finite ℤ x)

def integerMap (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] : A d →+* 𝓞 (K d) where
  toFun x := ⟨basisMap d x,(integral_iff_in_range d _).mpr ⟨x,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem integerMap_bijective (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    Function.Bijective (integerMap d) := by
  constructor
  · exact fun _ _ h ↦ basisMap_injective d (congrArg Subtype.val h)
  · intro z
    obtain ⟨x,hx⟩ := (integral_iff_in_range d z.val).mp z.property
    exact ⟨x,Subtype.ext hx⟩

/-- A ring isomorphism onto the full ring of integers used in the site statement. -/
noncomputable def ringOfIntegersEquiv (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    A d ≃+* 𝓞 (K d) := RingEquiv.ofBijective (integerMap d) (integerMap_bijective d)

/-- The exact field’s number of ideals of norm n is the number of triples
of integral quadratic congruence parameters. -/
theorem field_ideal_count (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} =
      Nat.card (Parameters (U d) (V d) n) := by
  let e := ringOfIntegersEquiv d
  let ideals : Ideal (A d) ≃ Ideal (𝓞 (K d)) :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.comap e.toRingHom
      left_inv := fun _ ↦ Ideal.comap_map_of_bijective _ e.bijective
      right_inv := fun I ↦ Ideal.map_comap_of_surjective _ e.surjective I }
  have fiber (I : Ideal (A d)) :
      Nat.card (A d ⧸ I) = n ↔ Ideal.absNorm (ideals I) = n := by
    change Nat.card (A d ⧸ I) = n ↔ Nat.card (𝓞 (K d) ⧸ I.map e.toRingHom) = n
    rw [Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv]
  exact (Nat.card_congr (Equiv.subtypeEquiv ideals fiber)).symm.trans
    (ideal_count (U d) (V d) n hn)

/-- Counting roots of integer quadratic congruences now suffices for the
specific field's analytic class number residue. -/
theorem lvalue_of_root_counts (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card (Parameters (U d) (V d) n) : ℂ) = ∑ a ∈ n.divisors, χ a) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
      (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  apply CohenLenstraWork.ImaginaryQuadraticResidue.lvalue_of_counts d hd χ hne
  intro n hn
  rw [field_ideal_count d n hn]
  exact counts n hn

end CohenLenstraWork.QuadraticIntegralCoordinates

/-
# Quadratic congruences in ideal counting

The roots below use the same bounded integer representatives as the
ideal parameters. At odd primes the first count is a Legendre symbol.
At coprime moduli the Chinese remainder theorem multiplies the counts.
-/

namespace CohenLenstraWork.QuadraticCongruence

def value {R : Type*} [CommRing R] (u v : ℤ) (x : R) : R := x^2 + u*x + v

abbrev Roots (u v : ℤ) (m : ℕ) := {t : Fin m // (m : ℤ) ∣ value u v (t.val : ℤ)}

abbrev ModularRoots (u v : ℤ) (m : ℕ) := {x : ZMod m // value u v x = 0}

noncomputable def rootCount (u v : ℤ) (m : ℕ) := Nat.card (Roots u v m)

theorem value_mod_eq_zero (u v x : ℤ) (m : ℕ) :
    value u v (x : ZMod m) = 0 ↔ (m : ℤ) ∣ value u v x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [value]

theorem value_dvd_remainder (u v : ℤ) (x m : ℕ) :
    (m : ℤ) ∣ value u v ((x%m : ℕ) : ℤ) ↔ (m : ℤ) ∣ value u v (x : ℤ) := by
  rw [← value_mod_eq_zero, ← value_mod_eq_zero]
  simp only [Int.cast_natCast,ZMod.natCast_mod]

/-- The bounded and residue-ring forms of the root condition agree. -/
def rootsEquiv (u v : ℤ) (m : ℕ) [NeZero m] : Roots u v m ≃ ModularRoots u v m where
  toFun t := ⟨(t.val.val : ZMod m),by
    simpa only [Int.cast_natCast] using (value_mod_eq_zero u v t.val.val m).mpr t.property⟩
  invFun x := ⟨⟨x.val.val,x.val.val_lt⟩,(value_mod_eq_zero u v x.val.val m).mp (by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using x.property)⟩
  left_inv t := Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt t.val.isLt))
  right_inv x := Subtype.ext (ZMod.natCast_zmod_val _)

theorem root_count_one (u v : ℤ) : rootCount u v 1 = 1 := by
  let _ : Nonempty (Roots u v 1) := ⟨⟨0,by simp⟩⟩
  exact Nat.card_unique

private theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u v : ℤ) (x : R) : f (value u v x) = value u v (f x) := by simp [value]

private def rootPair {R S : Type*} [CommRing R] [CommRing S] (u v : ℤ) :
    {x : R × S // value u v x = 0} ≃
      {x : R // value u v x = 0} × {y : S // value u v y = 0} where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun y := ⟨(y.1.val,y.2.val),Prod.ext y.1.property y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem root_count_coprime (u v : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    rootCount u v (m*n) = rootCount u v m * rootCount u v n := by
  let e := ZMod.chineseRemainder hc
  have condition (x : ZMod (m*n)) : value u v x = 0 ↔ value u v (e x) = 0 := by
    change _ ↔ value u v (e.toRingHom x) = 0
    rw [← map_value e.toRingHom]
    exact (map_eq_zero_iff e.toRingHom e.injective).symm
  let crt := (rootsEquiv u v (m*n)).trans <|
    (e.toEquiv.subtypeEquiv condition).trans <| (rootPair u v).trans
      ((rootsEquiv u v m).symm.prodCongr (rootsEquiv u v n).symm)
  exact (Nat.card_congr crt).trans (Nat.card_prod _ _)

theorem square_discriminant {R : Type*} [CommRing R] (u v : ℤ) (x : R) :
    (2*x+u)^2 - ((u^2-4*v : ℤ) : R) = 4 * value u v x := by
  simp only [value,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  ring

private def oddRootEquiv (u v : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ModularRoots u v p ≃ {x : ZMod p // x^2 = ((u^2-4*v : ℤ) : ZMod p)} := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  refine
    { toFun := fun x ↦ ⟨2*x.val+u,?_⟩
      invFun := fun y ↦ ⟨(y.val-u)/2,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := square_discriminant u v x.val
    rw [x.property,mul_zero] at h
    exact sub_eq_zero.mp h
  · have h := square_discriminant u v ((y.val-u)/2)
    have same : 2*((y.val-u)/2)+(u : ZMod p) = y.val := by field_simp; ring
    rw [same,y.property,sub_self] at h
    apply (mul_eq_zero.mp h.symm).resolve_left
    exact_mod_cast (show (2 : ZMod p)*2 ≠ 0 from mul_ne_zero h2 h2)
  · intro x
    apply Subtype.ext
    change (2*x.val+u-u)/2 = x.val
    field_simp
    ring
  · intro y
    apply Subtype.ext
    change 2*((y.val-u)/2)+u = y.val
    field_simp
    ring

theorem root_count_odd_prime (u v : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (rootCount u v p : ℤ) = 1 + legendreSym p (u^2-4*v) := by
  classical
  have c := Nat.card_congr ((rootsEquiv u v p).trans (oddRootEquiv u v p hp))
  rw [rootCount,c,Nat.card_eq_fintype_card,add_comm,← legendreSym.card_sqrts p hp,
    Set.toFinset_card]
  rfl

end CohenLenstraWork.QuadraticCongruence

/-
# Lifting the roots of an integral quadratic polynomial

At a root with invertible derivative, exactly one next base-p digit lifts
the congruence. This also applies at two when the linear coefficient is odd.
-/

namespace CohenLenstraWork.QuadraticCongruence

theorem lift_digit_iff (u v t s q : ℤ) {p m : ℕ} (hm : m ≠ 0) (pm : p ∣ m)
    (ht : value u v t = (m : ℤ)*q) :
    ((p*m : ℕ) : ℤ) ∣ value u v (t+m*s) ↔ (p : ℤ) ∣ q+(2*t+u)*s := by
  have expansion : value u v (t+m*s) = (m : ℤ)*(q+(2*t+u)*s+m*s^2) := by
    unfold value at ht ⊢
    linear_combination ht
  have mne : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  rw [expansion,Nat.cast_mul,mul_comm (p : ℤ),mul_dvd_mul_iff_left mne]
  exact dvd_add_left ((Int.ofNat_dvd.mpr pm).mul_right (s^2))

/-- The lift digit is the unique solution of one linear equation over the prime field. -/
theorem unique_lift_digit (u v t : ℤ) (p m : ℕ) [Fact p.Prime] (hm : m ≠ 0)
    (pm : p ∣ m) (root : (m : ℤ) ∣ value u v t) (simple : ¬(p : ℤ) ∣ 2*t+u) :
    ∃! k : Fin p, ((p*m : ℕ) : ℤ) ∣ value u v (t+(m : ℤ)*(k.val : ℤ)) := by
  obtain ⟨q,hq⟩ := root
  let d := 2*t+u
  have dn : (d : ZMod p) ≠ 0 := by
    exact fun h ↦ simple ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  let z : ZMod p := -(q : ZMod p)/(d : ZMod p)
  have test (k : Fin p) :
      ((p*m : ℕ) : ℤ) ∣ value u v (t+(m : ℤ)*(k.val : ℤ)) ↔ (k.val : ZMod p) = z := by
    rw [lift_digit_iff u v _ _ _ hm pm hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((q+d*(k.val : ℤ) : ℤ) : ZMod p) = 0 ↔ _ = -(q : ZMod p)/(d : ZMod p)
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,eq_div_iff dn]
    constructor <;> intro h <;> linear_combination h
  refine ⟨⟨z.val,z.val_lt⟩,(test _).mpr (ZMod.natCast_zmod_val _),?_⟩
  intro k hk
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt k.isLt] using congrArg ZMod.val ((test k).mp hk)

private def reduceRoot (u v : ℤ) (p m : ℕ) (hm : 0 < m) : Roots u v (p*m) → Roots u v m :=
  fun x ↦ ⟨⟨x.val.val%m,Nat.mod_lt _ hm⟩,(value_dvd_remainder _ _ _ _).mpr <|
    (show (m : ℤ) ∣ ((p*m : ℕ) : ℤ) by exact_mod_cast dvd_mul_left m p).trans x.property⟩

/-- If all roots modulo m have derivative prime to p, reduction from p m
to m is a bijection. The lower modulus must already contain a factor p. -/
theorem simple_root_count (u v : ℤ) (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (pm : p ∣ m)
    (simple : ∀ t : Roots u v m, ¬(p : ℤ) ∣ 2*(t.val.val : ℤ)+u) :
    rootCount u v (p*m) = rootCount u v m := by
  let low := reduceRoot u v p m hm
  let high (s : Roots u v (p*m)) : Fin p :=
    ⟨s.val.val/m,(Nat.div_lt_iff_lt_mul hm).mpr s.val.isLt⟩
  have join (s : Roots u v (p*m)) : (low s).val.val + m*(high s).val = s.val.val :=
    Nat.mod_add_div _ _
  have lifts (t : Roots u v m) : ∃! k : Fin p, ((p*m : ℕ) : ℤ) ∣
      value u v ((t.val.val+m*k.val : ℕ) : ℤ) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using
      unique_lift_digit u v (t.val.val : ℤ) p m hm.ne' pm t.property (simple t)
  have valid (s : Roots u v (p*m)) : ((p*m : ℕ) : ℤ) ∣
      value u v (((low s).val.val+m*(high s).val : ℕ) : ℤ) := by
    rw [join]
    exact s.property
  apply Nat.card_congr (Equiv.ofBijective low ?_)
  constructor
  · intro x y he
    have digits : high x = high y := (lifts (low x)).unique (valid x) (he ▸ valid y)
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = (low x).val.val+m*(high x).val := (join x).symm
      _ = (low y).val.val+m*(high y).val := by rw [he,digits]
      _ = _ := join y
  · intro t
    obtain ⟨k,hk,_⟩ := lifts t
    have cap := Nat.mul_le_mul_left m (show k.val+1 ≤ p from k.isLt)
    have lt : t.val.val+m*k.val < p*m := by
      have := t.val.isLt
      nlinarith
    refine ⟨⟨⟨t.val.val+m*k.val,lt⟩,hk⟩,Subtype.ext (Fin.ext ?_)⟩
    change (t.val.val+m*k.val)%m = t.val.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.val.isLt]

/-- For unramified primes, the completed square prevents a zero derivative
at any root, at all higher powers as well. -/
theorem simple_of_discriminant (u v t : ℤ) (p m : ℕ) [Fact p.Prime] (pm : p ∣ m)
    (root : (m : ℤ) ∣ value u v t) (unramified : ¬(p : ℤ) ∣ u^2-4*v) :
    ¬(p : ℤ) ∣ 2*t+u := by
  intro divides
  apply unramified
  have a := dvd_pow divides (show 2 ≠ 0 by decide)
  have b := ((Int.ofNat_dvd.mpr pm).trans root).mul_left 4
  have eqn := square_discriminant u v t
  change (2*t+u)^2-(u^2-4*v) = 4*value u v t at eqn
  rw [show u^2-4*v = (2*t+u)^2-4*value u v t by linarith only [eqn]]
  exact dvd_sub a b

theorem root_count_unramified_power (u v : ℤ) (p : ℕ) [Fact p.Prime]
    (unramified : ¬(p : ℤ) ∣ u^2-4*v) (k : ℕ) :
    rootCount u v (p^(k+1)) = rootCount u v p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' p (k+1)]
    have pm : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
    refine (simple_root_count u v p _ (pow_pos (Fact.out : p.Prime).pos _) pm ?_).trans ih
    exact fun t ↦ simple_of_discriminant _ _ _ _ _ pm t.property unramified

end CohenLenstraWork.QuadraticCongruence

/-
# All prime-power root counts for a quadratic field

The sign is the exact integer character in the registered quadratic
excess. Ramified primes, including two, have one root modulo the prime
and no roots from the second level onward.
-/

namespace CohenLenstraWork.QuadraticCongruence

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic

theorem generator_discriminant (d : ℤ) : U d ^ 2 - 4*V d = quadFundDisc d := by
  by_cases h : d%4=1
  · simp only [U,V,quadFundDisc,h,if_true,one_pow]
    omega
  · simp [U,V,quadFundDisc,h]

theorem odd_prime_symbol (D : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    symbol D p = legendreSym p D := by
  have prime := (Fact.out : p.Prime)
  have nd : ¬2 ∣ p := fun h ↦ by rcases (Nat.dvd_prime prime).mp h with ha|ha <;> omega
  simp [symbol,prime.ne_zero,Nat.factorization_eq_zero_of_not_dvd nd,jacobiSym.legendreSym.to_jacobiSym]

theorem symbol_at_two (D : ℤ) : symbol D 2 = atTwo D := by
  simp [symbol,Nat.Prime.factorization Nat.prime_two]

private theorem count_two (u v : ℤ) : (rootCount u v 2 : ℤ) =
    (if 2 ∣ v then 1 else 0) + (if 2 ∣ 1+u+v then 1 else 0) := by
  classical
  rw [rootCount,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_two]
  simp [value]

theorem field_roots_prime (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (rootCount (U d) (V d) p : ℤ) = 1 + symbol (quadFundDisc d) p := by
  by_cases hp : p = 2
  · subst p
    rw [count_two,symbol_at_two]
    unfold U V quadFundDisc atTwo
    split_ifs <;> omega
  · rw [root_count_odd_prime (U d) (V d) _ hp,generator_discriminant,odd_prime_symbol _ _ hp]

theorem symbol_zero_iff (D : ℤ) (p : ℕ) [Fact p.Prime] :
    symbol D p = 0 ↔ (p : ℤ) ∣ D := by
  by_cases hp : p = 2
  · subst p
    change symbol D 2 = 0 ↔ (2 : ℤ) ∣ D
    rw [symbol_at_two,atTwo,Int.dvd_iff_emod_eq_zero]
    split_ifs <;> simp_all
  · rw [odd_prime_symbol _ _ hp,legendreSym.eq_zero_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem unramified_sign (D : ℤ) (p : ℕ) [Fact p.Prime] (h : ¬(p : ℤ) ∣ D) :
    symbol D p = 1 ∨ symbol D p = -1 := by
  by_cases hp : p = 2
  · subst p
    rw [symbol_at_two,atTwo]
    split_ifs <;> omega
  · rw [odd_prime_symbol _ _ hp]
    exact legendreSym.eq_one_or_neg_one _ (fun hz ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hz))

private theorem no_square_ramified_root (u v t : ℤ) (p : ℕ) [Fact p.Prime]
    (ram : (p : ℤ) ∣ u^2-4*v) (sq : ¬(p : ℤ)^2 ∣ u^2-4*v) :
    ¬(p : ℤ)^2 ∣ value u v t := by
  intro bad
  have pval := (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans bad
  have id := square_discriminant u v t
  change (2*t+u)^2-(u^2-4*v) = 4*value u v t at id
  have derivative : (p : ℤ) ∣ 2*t+u := by
    apply (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow (n := 2)
    rw [show (2*t+u)^2 = (u^2-4*v)+4*value u v t by linarith only [id]]
    exact dvd_add ram (pval.mul_left 4)
  apply sq
  rw [show u^2-4*v = (2*t+u)^2-4*value u v t by linarith only [id]]
  exact dvd_sub (pow_dvd_pow_of_dvd derivative 2) (bad.mul_left 4)

theorem no_odd_prime_square (d : ℤ) (hs : Squarefree d) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) : ¬(p : ℤ)^2 ∣ quadFundDisc d := by
  have prime := (Fact.out : p.Prime)
  have sf : ¬p^2 ∣ d.natAbs := by
    simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hs) p prime
  intro bad
  have hnat : p^2 ∣ (quadFundDisc d).natAbs := by
    exact_mod_cast (Int.dvd_natAbs.mpr bad)
  unfold quadFundDisc at hnat
  split_ifs at hnat
  · exact sf hnat
  · have nd : ¬p ∣ 2 := fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim prime.ne_one hp
    have cop := prime.coprime_iff_not_dvd.mpr nd
    have cop4 : (p^2).Coprime 4 := cop.pow 2 2
    apply sf
    apply cop4.dvd_of_dvd_mul_left
    norm_num [Int.natAbs_mul] at hnat
    exact hnat

private theorem no_even_discriminant_root_mod_four (d : ℤ) (hs : Squarefree d)
    (hd : d%4 ≠ 1) (t : ℤ) : ¬4 ∣ value (U d) (V d) t := by
  have h4 : ¬4 ∣ d := fun h ↦ by
    have bad := hs 2 (show (2 : ℤ)*2 ∣ d from h)
    norm_num [Int.isUnit_iff] at bad
  simp [U,V,hd,value]
  have sq : t^2%4=0 ∨ t^2%4=1 := by
    rw [pow_two,Int.mul_emod]
    rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h <;> rw [h] <;> decide
  intro hp
  have same : t^2 % 4 = d%4 := by omega
  omega

theorem field_roots_ramified (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime]
    (ram : (p : ℤ) ∣ quadFundDisc d) (k : ℕ) :
    rootCount (U d) (V d) (p^(k+2)) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun x ↦ ?_⟩
  have div : (p : ℤ)^2 ∣ ((p^(k+2) : ℕ) : ℤ) := by
    exact_mod_cast pow_dvd_pow p (by omega : 2 ≤ k+2)
  have bad := div.trans x.property
  by_cases hp : p = 2
  · subst p
    have hd : d%4 ≠ 1 := by intro h; rw [quadFundDisc,if_pos h] at ram; omega
    exact no_even_discriminant_root_mod_four _ hs hd _ (by norm_num at bad; exact bad)
  · have ram' : (p : ℤ) ∣ U d^2-4*V d := generator_discriminant d ▸ ram
    have sq : ¬(p : ℤ)^2 ∣ U d^2-4*V d := generator_discriminant d ▸ no_odd_prime_square d hs p hp
    exact no_square_ramified_root _ _ _ _ ram' sq bad

/-- At every prime and every positive exponent, the root count is
(1+χ(p)) χ(p)^k. This includes the zero values of χ at ramified primes. -/
theorem field_roots_prime_power (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (rootCount (U d) (V d) (p^(k+1)) : ℤ) =
      (1+symbol (quadFundDisc d) p) * (symbol (quadFundDisc d) p)^k := by
  by_cases ram : (p : ℤ) ∣ quadFundDisc d
  · have zero := (symbol_zero_iff _ p).mpr ram
    cases k with
    | zero => simpa using field_roots_prime d p
    | succ k => simp [zero,field_roots_ramified _ hs _ ram k]
  · rw [root_count_unramified_power _ _ p (by rwa [generator_discriminant]) k,field_roots_prime]
    rcases unramified_sign _ p ram with h|h <;> simp [h]

end CohenLenstraWork.QuadraticCongruence

/-
# Multiplicativity of the quadratic ideal count

For positive n each divisor pair (a,b) with ab=n contributes one
copy of the roots modulo a for each natural c with c²=b.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open scoped BigOperators

abbrev SquareRoots (b : ℕ) := {c : ℕ // c^2 = b}

instance (b : ℕ) : Subsingleton (SquareRoots b) :=
  ⟨fun x y ↦ Subtype.ext (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (x.property.trans y.property.symm))⟩

private abbrev Fibers (u v : ℤ) (n : ℕ) :=
  (w : ↥n.divisorsAntidiagonal) × Roots u v w.val.1 × SquareRoots w.val.2

private def toFibers {u v : ℤ} {n : ℕ} (hn : n ≠ 0) (x : Parameters u v n) : Fibers u v n :=
  ⟨⟨(x.a,x.c^2),Nat.mem_divisorsAntidiagonal.mpr ⟨x.index_eq,hn⟩⟩,
    ⟨⟨x.t,x.t_lt⟩,x.root⟩,⟨x.c,rfl⟩⟩

private def fromFibers {u v : ℤ} {n : ℕ} (f : Fibers u v n) : Parameters u v n := by
  rcases f with ⟨⟨⟨a,b⟩,hb⟩,⟨⟨t,ht⟩,hr⟩,⟨c,hc⟩⟩
  have hab : a*b=n := (Nat.mem_divisorsAntidiagonal.mp hb).1
  have hn : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hb).2
  refine ⟨c,a,t,?_,?_,ht,by rw [hc,hab],hr⟩
  · by_contra! hz
    simp [show c=0 by omega] at hc
    simp [← hc] at hab
    omega
  · by_contra! hz
    simp [show a=0 by omega] at hab
    omega

private def fibersEquiv (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Parameters u v n ≃ Fibers u v n where
  toFun := toFibers hn
  invFun := fromFibers
  left_inv x := by cases x; rfl
  right_inv f := by
    rcases f with ⟨⟨⟨a,b⟩,hb⟩,⟨⟨t,ht⟩,hr⟩,⟨c,hc⟩⟩
    cases hc
    rfl

theorem finite_parameters (u v : ℤ) (n : ℕ) (hn : n ≠ 0) : Finite (Parameters u v n) := by
  classical
  exact Finite.of_equiv _ (fibersEquiv u v n hn).symm

private theorem card_square_roots (b : ℕ) :
    Nat.card (SquareRoots b) = if IsSquare b then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨c,hc⟩ := h
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨c,by simpa [pow_two] using hc.symm⟩⟩⟩
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun x ↦ h ⟨x.val,by simpa [pow_two] using x.property.symm⟩⟩)

noncomputable def rootFunction (u v : ℤ) : ArithmeticFunction ℕ :=
  ⟨rootCount u v,by simp [rootCount,Roots]⟩

def squareFunction : ArithmeticFunction ℕ :=
  ⟨fun n ↦ if n=0 then 0 else if IsSquare n then 1 else 0,rfl⟩

theorem parameters_convolution (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Parameters u v n) = (rootFunction u v * squareFunction) n := by
  classical
  rw [Nat.card_congr (fibersEquiv u v n hn),Nat.card_sigma,ArithmeticFunction.mul_apply]
  simp only [Nat.card_prod,card_square_roots]
  change (∑ x ∈ n.divisorsAntidiagonal.attach,
    (fun y : ℕ × ℕ ↦ Nat.card (Roots u v y.1) * (if IsSquare y.2 then 1 else 0)) x.val) = _
  rw [Finset.sum_attach n.divisorsAntidiagonal
    (fun y : ℕ × ℕ ↦ Nat.card (Roots u v y.1) * (if IsSquare y.2 then 1 else 0))]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hab,hn'⟩ := Nat.mem_divisorsAntidiagonal.mp hw
  have nz : w.2 ≠ 0 := fun h ↦ hn (by simpa [h] using hab.symm)
  simp [rootFunction,squareFunction,nz,rootCount]

theorem root_multiplicative (u v : ℤ) : (rootFunction u v).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨root_count_one u v,?_⟩
  intro m n hm hn hc
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  exact root_count_coprime u v hc

private theorem square_coprime {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨c,he⟩
    have he' : m*n = c^2 := by simpa only [pow_two] using he
    have leftUnit : IsUnit (gcd m n) := by change IsUnit (Nat.gcd m n); rw [hc.gcd_eq_one]; exact isUnit_one
    have rightUnit : IsUnit (gcd n m) := by change IsUnit (Nat.gcd n m); rw [hc.symm.gcd_eq_one]; exact isUnit_one
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow leftUnit he'
    obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow rightUnit ((Nat.mul_comm n m).trans he')
    exact ⟨⟨a,by simpa [pow_two] using ha⟩,⟨b,by simpa [pow_two] using hb⟩⟩
  · exact fun ⟨hm,hn⟩ ↦ hm.mul hn

theorem square_multiplicative : squareFunction.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by decide,?_⟩
  intro m n hm hn hc
  simp only [squareFunction,ArithmeticFunction.coe_mk,hm,hn,Nat.mul_ne_zero hm hn,
    if_false,square_coprime hc]
  split_ifs <;> simp_all

end CohenLenstraWork.QuadraticIdealCoefficients

/-
# Prime-power ideal counts

In a normal form of index p^(k+2), either c=1 or p divides c.
In the second case dividing c by p lowers the index by p².
This accounts for ideals that the primitive congruence misses.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open NumberField CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic
open scoped NumberField BigOperators

private theorem params_ext {u v : ℤ} {n : ℕ} {x y : Parameters u v n}
    (hc : x.c=y.c) (ha : x.a=y.a) (ht : x.t=y.t) : x=y := by
  cases x; cases y; simp_all

private def primitive {u v : ℤ} {n : ℕ} (hn : 0 < n) (x : Roots u v n) : Parameters u v n :=
  ⟨1,n,x.val.val,by decide,hn,x.val.isLt,by simp,x.property⟩

private theorem primitive_injective {u v : ℤ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (primitive (u := u) (v := v) hn) :=
  fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg Parameters.t h))

private theorem primitive_of_one {u v : ℤ} {n : ℕ} (hn : 0 < n) (x : Parameters u v n)
    (hc : x.c=1) : ∃ t, primitive hn t = x := by
  rcases x with ⟨c,a,t,cp,ap,tl,idx,root⟩
  change c=1 at hc
  subst c
  simp at idx
  subst a
  exact ⟨⟨⟨t,tl⟩,root⟩,rfl⟩

theorem squarefree_index (u v : ℤ) (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    Nat.card (Parameters u v n) = rootCount u v n := by
  apply Nat.card_congr (Equiv.ofBijective (primitive hn) ⟨primitive_injective hn,?_⟩).symm
  intro x
  apply primitive_of_one hn x
  apply Nat.isUnit_iff.mp
  exact hs x.c ⟨x.a,x.index_eq.symm.trans (by ring)⟩

private def scale {u v : ℤ} {p k : ℕ} (hp : Nat.Prime p) (x : Parameters u v (p^k)) :
    Parameters u v (p^(k+2)) :=
  ⟨p*x.c,x.a,x.t,Nat.mul_pos hp.pos x.c_pos,x.a_pos,x.t_lt,by
    calc x.a*(p*x.c)^2 = (x.a*x.c^2)*p^2 := by ring
         _ = p^(k+2) := by rw [x.index_eq,pow_add],x.root⟩

private def assemble (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Roots u v (p^(k+2)) ⊕ Parameters u v (p^k) → Parameters u v (p^(k+2)) :=
  Sum.elim (primitive (pow_pos hp.pos _)) (scale hp)

private theorem assemble_bijective (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Function.Bijective (assemble u v p k hp) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (primitive_injective _ h)
      | inr y =>
        have hc : 1=p*y.c := congrArg Parameters.c h
        have lb := Nat.le_mul_of_pos_right p y.c_pos
        have := hp.two_le
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hc : p*x.c=1 := congrArg Parameters.c h
        have lb := Nat.le_mul_of_pos_right p x.c_pos
        have := hp.two_le
        omega
      | inr y =>
        apply congrArg Sum.inr
        exact params_ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Parameters.c h))
          (congrArg (Parameters.a (n := p^(k+2))) h) (congrArg (Parameters.t (n := p^(k+2))) h)
  · intro x
    by_cases hc : x.c=1
    · obtain ⟨t,ht⟩ := primitive_of_one (pow_pos hp.pos _) x hc
      exact ⟨.inl t,ht⟩
    · rcases x with ⟨c,a,t,cp,ap,tl,idx,root⟩
      change c ≠ 1 at hc
      have divides : c ∣ p^(k+2) := ⟨a*c,by rw [← idx]; ring⟩
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp divides
      have pc : p ∣ c := by
        cases j with
        | zero => simp_all
        | succ j => rw [hj]; exact dvd_pow_self p (by omega)
      obtain ⟨e,rfl⟩ := pc
      have ep : 0 < e := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at cp)
      have small : a*e^2=p^k := by
        apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
        calc (a*e^2)*p^2 = a*(p*e)^2 := by ring
             _ = p^(k+2) := idx
             _ = p^k*p^2 := pow_add _ _ _
      exact ⟨.inr ⟨e,a,t,ep,ap,tl,small,root⟩,rfl⟩

theorem prime_recurrence (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Nat.card (Parameters u v (p^(k+2))) =
      rootCount u v (p^(k+2)) + Nat.card (Parameters u v (p^k)) := by
  classical
  let _ := finite_parameters u v (p^k) (pow_ne_zero _ hp.ne_zero)
  rw [Nat.card_congr (Equiv.ofBijective _ (assemble_bijective u v p k hp)).symm,Nat.card_sum]
  rfl

theorem parameters_prime_power (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Nat.card (Parameters (U d) (V d) (p^k)) : ℤ) =
      ∑ i ∈ Finset.range (k+1), (symbol (quadFundDisc d) p)^i := by
  have hp := (Fact.out : p.Prime)
  let Q (j : ℕ) := (Nat.card (Parameters (U d) (V d) (p^j)) : ℤ) =
    ∑ i ∈ Finset.range (j+1), (symbol (quadFundDisc d) p)^i
  have both (j : ℕ) : Q j ∧ Q (j+1) := by
    induction j with
    | zero =>
      constructor
      · simp [Q,squarefree_index _ _ 1 Nat.zero_lt_one squarefree_one,root_count_one]
      · simpa [Q,Finset.sum_range_succ,squarefree_index _ _ p hp.pos hp.squarefree] using
          field_roots_prime d p
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      change (Nat.card (Parameters (U d) (V d) (p^(j+2))) : ℤ) = _
      rw [prime_recurrence _ _ p j hp,Nat.cast_add,field_roots_prime_power d hs p (j+1),ih.1]
      rw [Finset.sum_range_succ (n := j+1+1),Finset.sum_range_succ (n := j+1)]
      ring
  exact (both k).1

/-- The coefficient counts actual ideals of the full ring of integers. -/
theorem field_ideals_prime_power (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = p^k} : ℤ) =
      ∑ i ∈ Finset.range (k+1), (symbol (quadFundDisc d) p)^i := by
  rw [field_ideal_count d _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  exact parameters_prime_power d Fact.out p k

end CohenLenstraWork.QuadraticIdealCoefficients

/-
# The coefficient formula for all positive ideal norms

Both the lattice count and the divisor sum are multiplicative.
Their prime-power values agree, giving the coefficients of the
exact field in the registered conjecture.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open NumberField CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic
open scoped NumberField BigOperators

theorem symbol_one (D : ℤ) : symbol D 1 = 1 := by simp [symbol]

theorem symbol_mul (D : ℤ) (m n : ℕ) : symbol D (m*n) = symbol D m * symbol D n := by
  by_cases hm : m=0
  · simp [hm,symbol]
  by_cases hn : n=0
  · simp [hn,symbol]
  have parts : m*n/2^((m*n).factorization 2) =
      (m/2^(m.factorization 2))*(n/2^(n.factorization 2)) := Nat.ordCompl_mul m n 2
  simp only [symbol,Nat.mul_ne_zero hm hn,hm,hn,if_false]
  rw [parts,jacobiSym.mul_right' D (Nat.ordCompl_pos 2 hm).ne' (Nat.ordCompl_pos 2 hn).ne',
    Nat.factorization_mul hm hn,Finsupp.add_apply,pow_add]
  ring

theorem symbol_pow (D : ℤ) (n k : ℕ) : symbol D (n^k) = symbol D n ^ k := by
  induction k with
  | zero => simp [symbol_one]
  | succ k ih => rw [pow_succ,symbol_mul,ih,pow_succ]

private def symbolFunction (D : ℤ) : ArithmeticFunction ℤ := ⟨symbol D,rfl⟩

private theorem symbol_multiplicative (D : ℤ) : (symbolFunction D).IsMultiplicative :=
  ⟨symbol_one D, fun {_ _} _ ↦ symbol_mul D _ _⟩

theorem parameters_divisor_sum (d : ℤ) (hs : Squarefree d) (n : ℕ) (hn : n ≠ 0) :
    (Nat.card (Parameters (U d) (V d) n) : ℤ) =
      ∑ j ∈ n.divisors, symbol (quadFundDisc d) j := by
  let f : ArithmeticFunction ℤ := ↑(rootFunction (U d) (V d) * squareFunction)
  let g : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta * symbolFunction (quadFundDisc d)
  have hf : f.IsMultiplicative := ((root_multiplicative _ _).mul square_multiplicative).natCast
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (symbol_multiplicative _)
  have expand (m : ℕ) : g m = ∑ j ∈ m.divisors, symbol (quadFundDisc d) j :=
    ArithmeticFunction.coe_zeta_mul_apply
  have eq : f=g := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg).mpr
    intro p k hp
    let _ : Fact p.Prime := ⟨hp⟩
    change ((rootFunction (U d) (V d) * squareFunction) (p^k) : ℤ) = _
    rw [← parameters_convolution _ _ _ (pow_ne_zero _ hp.ne_zero),parameters_prime_power d hs p k]
    rw [expand,Nat.divisors_prime_pow hp]
    simp [symbol_pow]
  calc
    (Nat.card (Parameters (U d) (V d) n) : ℤ) = f n :=
      congrArg Nat.cast (parameters_convolution _ _ n hn)
    _ = g n := congrArg (fun h : ArithmeticFunction ℤ ↦ h n) eq
    _ = _ := expand n

/-- Count ideals in the actual maximal order, including all imprimitive ideals. -/
theorem field_ideals_divisor_sum (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} : ℤ) =
      ∑ j ∈ n.divisors, symbol (quadFundDisc d) j := by
  rw [field_ideal_count d n hn]
  exact parameters_divisor_sum d Fact.out n hn

theorem lvalue_of_registered_character (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (hχ : ∀ j : ℕ, χ j = (symbol (quadFundDisc d) j : ℂ)) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
      (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  apply lvalue_of_root_counts d hd χ hne
  intro n hn
  simpa [hχ] using congrArg (Int.cast (R := ℂ)) (parameters_divisor_sum d Fact.out n hn)

end CohenLenstraWork.QuadraticIdealCoefficients

/-
# The complex Dirichlet character of the registered imaginary quadratic field

The integer symbol depends only on the residue modulo the absolute
fundamental discriminant. It vanishes on nonunits, and takes the
value -1 on at least one residue. These facts realize the function
as a nontrivial Dirichlet character in Mathlib.
-/

namespace CohenLenstraWork.QuadraticRegisteredCharacter

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticCongruence CohenLenstraWork.QuadraticIntegralCoordinates
open CohenLenstraWork.QuadraticExcessFirstMoment
open scoped NumberField BigOperators

theorem jacobi_congr {m n s : ℕ} (h : m ≡ n [MOD s]) :
    jacobiSym (m : ℤ) s = jacobiSym (n : ℤ) s := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show m%s=n%s from h)

private theorem product_congr {m n b s : ℕ} (f : ZMod b → ℤ) (h : m ≡ n [MOD b*s]) :
    f m * jacobiSym (m : ℤ) s = f n * jacobiSym (n : ℤ) s := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd (dvd_mul_right b s) h),
    jacobi_congr (Nat.ModEq.of_dvd (dvd_mul_left s b) h)]

theorem registered_periodic (d : ℤ) (hs : Squarefree d) (hd : d < 0) {m n : ℕ}
    (h : m ≡ n [MOD (quadFundDisc d).natAbs]) :
    symbol (quadFundDisc d) m = symbol (quadFundDisc d) n := by
  rcases conductor_cases d hs hd with ⟨s,hs,he⟩|⟨s,hs,he⟩|⟨s,hs,he⟩
  · rw [he,odd_conductor _ _ hs,odd_conductor _ _ hs]
    apply jacobi_congr
    simpa [he] using h
  · rw [he,four_conductor _ _ hs,four_conductor _ _ hs]
    apply product_congr
    simpa [he,Int.natAbs_mul] using h
  · have hm : m ≡ n [MOD 8*s] := by simpa [he,Int.natAbs_mul] using h
    have odd := Nat.odd_iff.mp hs
    rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
    · rw [he,eight_conductor_one _ _ h1,eight_conductor_one _ _ h1]
      exact product_congr _ hm
    · rw [he,eight_conductor_three _ _ h3,eight_conductor_three _ _ h3]
      exact product_congr _ hm

theorem symbol_zero_of_not_coprime (D : ℤ) (n : ℕ) (h : ¬n.Coprime D.natAbs) : symbol D n = 0 := by
  obtain ⟨p,hp,hpn,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let _ : Fact p.Prime := ⟨hp⟩
  have div : (p : ℤ) ∣ D := Int.dvd_natAbs.mp (by exact_mod_cast hpD)
  obtain ⟨t,rfl⟩ := hpn
  rw [symbol_mul,(symbol_zero_iff _ p).mpr div,zero_mul]

theorem negative_value (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    ∃ n : ℕ, symbol (quadFundDisc d) n = -1 := by
  rcases conductor_cases d hs hd with ⟨s,hs,he⟩|⟨s,hs,he⟩|⟨s,hs,he⟩
  · exact ⟨s-1,by rw [he,odd_reflect s 1 hs (by omega),symbol_one]⟩
  · exact ⟨1+2*s,by rw [he,four_half_shift s 1 hs,symbol_one]⟩
  · exact ⟨1+4*s,by rw [he,eight_half_shift s 1 hs,symbol_one]⟩

private theorem val_symbol (d : ℤ) (hs : Squarefree d) (hd : d < 0) (n : ℕ) :
    symbol (quadFundDisc d) (n : ZMod (quadFundDisc d).natAbs).val = symbol (quadFundDisc d) n := by
  apply registered_periodic d hs hd
  rw [ZMod.val_natCast]
  exact Nat.mod_modEq _ _

theorem modulus_ne_zero (d : ℤ) (hd : d < 0) : (quadFundDisc d).natAbs ≠ 0 := by
  have h : quadFundDisc d < 0 := by unfold quadFundDisc; split_ifs <;> omega
  exact Int.natAbs_ne_zero.mpr h.ne

noncomputable def character (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    DirichletCharacter ℂ (quadFundDisc d).natAbs := by
  let q := (quadFundDisc d).natAbs
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  refine { toFun := fun x ↦ (symbol (quadFundDisc d) x.val : ℂ)
           map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }
  · simpa [symbol_one] using congrArg (Int.cast (R := ℂ)) (val_symbol d hs hd 1)
  · intro x y
    have h : ((x.val*y.val : ℕ) : ZMod q) = x*y := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have v := val_symbol d hs hd (x.val*y.val)
    rw [h] at v
    rw [v,symbol_mul,Int.cast_mul]
  · intro x hx
    apply Int.cast_eq_zero.mpr
    apply symbol_zero_of_not_coprime
    intro h
    apply hx
    have hu := (ZMod.isUnit_iff_coprime x.val q).mpr h
    simpa only [ZMod.natCast_zmod_val] using hu

theorem character_nat (d : ℤ) (hs : Squarefree d) (hd : d < 0) (n : ℕ) :
    character d hs hd n = (symbol (quadFundDisc d) n : ℂ) :=
  congrArg (Int.cast (R := ℂ)) (val_symbol d hs hd n)

theorem character_nontrivial (d : ℤ) (hs : Squarefree d) (hd : d < 0) : character d hs hd ≠ 1 := by
  obtain ⟨n,hn⟩ := negative_value d hs hd
  intro eq
  have eval := character_nat d hs hd n
  rw [eq,hn] at eval
  by_cases hu : IsUnit (n : ZMod (quadFundDisc d).natAbs)
  · rw [MulChar.one_apply hu] at eval
    norm_num at eval
  · rw [MulChar.map_nonunit _ hu] at eval
    norm_num at eval

/-- Unconditional value at one for the registered character of each negative squarefree radicand. -/
theorem character_lvalue (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact lvalue_of_registered_character d hd _ (character_nontrivial d Fact.out hd)
    (character_nat d Fact.out hd)

theorem character_factorization (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {s : ℂ} (hs : 1 < s.re) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    dedekindZeta (K d) s = riemannZeta s * (character d Fact.out hd).LFunction s := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  apply CohenLenstraWork.ImaginaryQuadraticResidue.factorization_of_counts _ _ _ hs
  intro n hn
  simpa [character_nat] using congrArg (Int.cast (R := ℂ)) (field_ideals_divisor_sum d n hn)

end CohenLenstraWork.QuadraticRegisteredCharacter

/-
# The field discriminant in the analytic class number formula

The integral basis already identified for the registered field gives
discriminant u²−4v by the determinant of its trace pairing.
-/

namespace CohenLenstraWork.QuadraticFieldDiscriminant

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticRegisteredCharacter
open scoped NumberField

private noncomputable abbrev basis (u v : ℤ) := QuadraticAlgebra.basis (-v) u

private theorem basis_zero (u v : ℤ) : basis u v 0 = (1 : Order u v) := by
  apply (basis u v).repr.injective
  ext i
  rw [Module.Basis.repr_self]
  fin_cases i <;> simp [basis] <;> rfl

private theorem basis_one (u v : ℤ) : basis u v 1 = (⟨0,1⟩ : Order u v) := by
  apply (basis u v).repr.injective
  ext i
  rw [Module.Basis.repr_self]
  fin_cases i <;> simp [basis]

theorem order_trace (u v : ℤ) (x : Order u v) :
    Algebra.trace ℤ (Order u v) x = 2*x.re+u*x.im := by
  rw [Algebra.trace_eq_matrix_trace (basis u v),Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,basis_zero,basis_one,mul_one]
  simp [basis]
  ring

theorem order_discriminant (u v : ℤ) : Algebra.discr ℤ (QuadraticAlgebra.basis (-v) u) = u^2-4*v := by
  change Algebra.discr ℤ (basis u v) = _
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_zero,basis_one,order_trace]
  simp [show (1 : Order u v).re=1 from rfl,show (1 : Order u v).im=0 from rfl]
  ring

theorem field_discriminant (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    discr (K d) = quadFundDisc d := by
  let e : A d ≃ₐ[ℤ] 𝓞 (K d) := AlgEquiv.ofRingEquiv (f := ringOfIntegersEquiv d) (by simp)
  let b := basis (U d) (V d)
  rw [← NumberField.discr_eq_discr _ (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv,order_discriminant,generator_discriminant]

theorem character_lvalue_discriminant (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(quadFundDisc d : ℝ)|) : ℝ) := by
  simpa only [field_discriminant] using character_lvalue d hd

end CohenLenstraWork.QuadraticFieldDiscriminant

/-
# The roots of unity in the registered field

An integral unit has norm one. Completing the square in its two
coordinates bounds both by one in absolute value. The nine candidate
points give six units at discriminant -3, four at -4, and two elsewhere.
-/

namespace CohenLenstraWork.QuadraticFieldUnits

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticFieldDiscriminant
open CohenLenstraWork.QuadraticExcessFirstMoment
open scoped NumberField

def normForm (d x y : ℤ) : ℤ := x^2+U d*x*y+V d*y^2

private theorem norm_form (d : ℤ) (z : A d) : z.norm = normForm d z.re z.im := by
  simp only [QuadraticAlgebra.norm_def,normForm]
  ring

private theorem discriminant_bound (d : ℤ) (hd : d < 0) : quadFundDisc d ≤ -3 := by
  unfold quadFundDisc
  split_ifs <;> omega

private theorem form_identity (d x y : ℤ) :
    (2*x+U d*y)^2+(-quadFundDisc d)*y^2=4*normForm d x y := by
  rw [← generator_discriminant,normForm]
  ring

private theorem form_nonneg (d : ℤ) (hd : d < 0) (x y : ℤ) : 0 ≤ normForm d x y := by
  have pos : 0 ≤ -quadFundDisc d := by have := discriminant_bound d hd; omega
  nlinarith only [form_identity d x y,sq_nonneg (2*x+U d*y),mul_nonneg pos (sq_nonneg y)]

theorem unit_norm_one (d : ℤ) (hd : d < 0) (x : (A d)ˣ) : x.val.norm=1 := by
  have un := x.isUnit.map (QuadraticAlgebra.norm (R := ℤ))
  rcases Int.isUnit_iff.mp un with h|h
  · exact h
  · have nn := form_nonneg d hd x.val.re x.val.im
    rw [← norm_form] at nn
    omega

private def normOneEquiv (d : ℤ) (hd : d < 0) : (A d)ˣ ≃ {z : A d // z.norm=1} where
  toFun x := ⟨x.val,unit_norm_one d hd x⟩
  invFun x :=
    let h : x.val*star x.val=1 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,x.property,map_one]
    ⟨x.val,star x.val,h,(mul_comm _ _).trans h⟩
  left_inv _ := Units.ext rfl
  right_inv _ := rfl

theorem unit_coordinate_bounds (d : ℤ) (hd : d < 0) (x y : ℤ) (h : normForm d x y=1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  have disc := discriminant_bound d hd
  have id := form_identity d x y
  rw [h] at id
  have hy1 : 3*y^2 ≤ 4 := by
    nlinarith only [id,sq_nonneg (2*x+U d*y),mul_nonneg (show 0≤ -quadFundDisc d-3 by omega) (sq_nonneg y)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1)]
  let z := 2*x+U d*y
  have hz2 : z^2 ≤ 4 := by
    nlinarith only [id,mul_nonneg (show 0≤ -quadFundDisc d by omega) (sq_nonneg y)]
  have hz : -2 ≤ z ∧ z ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg (z+2),sq_nonneg (z-2)]
  dsimp [z,U] at hz
  split_ifs at hz <;> simp at hz <;> omega

private def digit (i : Fin 3) : ℤ := (i.val : ℤ)-1
private def index (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) : Fin 3 := ⟨(x+1).toNat,by omega⟩
private theorem digit_index (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) : digit (index x h) = x := by
  dsimp [digit,index]; omega

private abbrev Grid (d : ℤ) := {ij : Fin 3 × Fin 3 // normForm d (digit ij.1) (digit ij.2)=1}

private def gridEquiv (d : ℤ) (hd : d < 0) : {z : A d // z.norm=1} ≃ Grid d where
  toFun z :=
    let f := (norm_form d z.val).symm.trans z.property
    let h := unit_coordinate_bounds d hd _ _ f
    ⟨(index z.val.re h.1,index z.val.im h.2),by simpa only [digit_index] using f⟩
  invFun v := ⟨⟨digit v.val.1,digit v.val.2⟩,(norm_form _ _).trans v.property⟩
  left_inv z := by
    have h := unit_coordinate_bounds d hd _ _ ((norm_form d z.val).symm.trans z.property)
    exact Subtype.ext (QuadraticAlgebra.ext (digit_index _ h.1) (digit_index _ h.2))
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp [index,digit] <;> omega

private theorem ordinary_form (d : ℤ) (hd : d < 0) (h1 : d ≠ -1) (h3 : d ≠ -3) (x y : ℤ) :
    normForm d x y = 1 ↔ y=0 ∧ x^2=1 := by
  constructor
  · intro h
    have disc : quadFundDisc d ≤ -5 := by unfold quadFundDisc; split_ifs <;> omega
    have id := form_identity d x y
    rw [h] at id
    have small : 5*y^2 ≤ 4 := by
      nlinarith only [id,sq_nonneg (2*x+U d*y),mul_nonneg (show 0 ≤ -quadFundDisc d-5 by omega) (sq_nonneg y)]
    have yz : y=0 := by by_contra hn; have := pow_ne_zero 2 hn; have := sq_nonneg y; omega
    exact ⟨yz,by simpa [normForm,yz] using h⟩
  · rintro ⟨rfl,hs⟩
    simpa [normForm] using hs

private theorem grid_card (d : ℤ) (hd : d < 0) :
    Nat.card (Grid d) = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  by_cases h1 : d = -1
  · subst d
    rw [Nat.card_eq_fintype_card]
    decide
  by_cases h3 : d = -3
  · subst d
    rw [Nat.card_eq_fintype_card]
    decide
  rw [if_neg h1,if_neg h3]
  let ordinary := {ij : Fin 3 × Fin 3 // digit ij.2=0 ∧ digit ij.1^2=1}
  have eq : Grid d ≃ ordinary := Equiv.subtypeEquivRight fun _ ↦ ordinary_form d hd h1 h3 _ _
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card]
  decide

theorem field_torsion_order (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    Units.torsionOrder (K d) = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  let e := ((_root_.Units.mapEquiv (ringOfIntegersEquiv d).symm.toMulEquiv).toEquiv.trans
    (normOneEquiv d hd)).trans (gridEquiv d hd)
  let _ : Finite (𝓞 (K d))ˣ := Finite.of_equiv _ e.symm
  let allUnits : Units.torsion (K d) ≃ (𝓞 (K d))ˣ :=
    { toFun := (↑)
      invFun := fun x ↦ ⟨x,isOfFinOrder_of_finite x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr (allUnits.trans e)).trans (grid_card d hd)

theorem character_lvalue_explicit (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        ((rootsFactor d : ℝ) * Real.sqrt ((quadFundDisc d).natAbs : ℝ)) : ℝ) := by
  have e := character_lvalue_discriminant d hd
  rw [field_torsion_order d hd] at e
  have absD : |(quadFundDisc d : ℝ)| = ((quadFundDisc d).natAbs : ℝ) := by
    calc |(quadFundDisc d : ℝ)| = ((|quadFundDisc d| : ℤ) : ℝ) := Int.cast_abs.symm
         _ = (((quadFundDisc d).natAbs : ℤ) : ℝ) :=
           congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs (quadFundDisc d)).symm
         _ = _ := by simp
  rw [absD] at e
  unfold rootsFactor
  split_ifs at e ⊢ <;> simpa using e

end CohenLenstraWork.QuadraticFieldUnits

/-
# A finite Fourier evaluation suffices for the registered class number identity

For the exact constructed character, the field's constants in the
residue at one are now explicit. Its value at one has the required
size exactly when the registered half-period class number formula holds.
-/

namespace CohenLenstraWork.QuadraticAnalyticFirstMoment

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticRegisteredCharacter
open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment
open CohenLenstraWork.QuadraticExcessFirstMoment CohenLenstraWork.QuadraticFieldUnits
open scoped NumberField

/-- The remaining statement involves only the registered character and a finite sum. -/
def FiniteCharacterValue : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    let D := quadFundDisc d
    letI : NeZero D.natAbs := ⟨modulus_ne_zero d hd⟩
    ‖(character d hs hd).LFunction 1‖ =
      Real.pi * ((firstMoment D.natAbs (symbol D)).natAbs : ℝ) /
        ((D.natAbs : ℝ) * Real.sqrt (D.natAbs : ℝ))

theorem cancel_constants (h m w q r : ℝ) (hw : w ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    2*Real.pi*h/(w*r) = Real.pi*m/(q*r) ↔ w*m=2*q*h := by
  rw [div_eq_div_iff (mul_ne_zero hw hr) (mul_ne_zero hq hr)]
  calc
    2*Real.pi*h*(q*r) = Real.pi*m*(w*r) ↔
      (Real.pi*r)*(2*q*h) = (Real.pi*r)*(w*m) := by
        constructor <;> intro e <;> linear_combination e
    _ ↔ _ := by rw [mul_right_inj' (mul_ne_zero Real.pi_ne_zero hr)]; exact eq_comm

private theorem value_iff_moment (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    let D := quadFundDisc d
    let q := D.natAbs
    let m := (firstMoment q (symbol D)).natAbs
    let h := Nat.card (ClassGroup (𝓞 (K d)))
    letI : NeZero q := ⟨modulus_ne_zero d hd⟩
    ‖(character d Fact.out hd).LFunction 1‖ = Real.pi*(m : ℝ)/((q : ℝ)*Real.sqrt q) ↔
      rootsFactor d*(m : ℤ) = 2*(q : ℤ)*h := by
  dsimp only
  let q := (quadFundDisc d).natAbs
  let m := (firstMoment q (symbol (quadFundDisc d))).natAbs
  let h := Nat.card (ClassGroup (𝓞 (K d)))
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  have qp : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (modulus_ne_zero d hd))
  have wp : (0 : ℝ) < rootsFactor d := by unfold rootsFactor; split_ifs <;> norm_num
  have sp := Real.sqrt_pos.mpr qp
  rw [character_lvalue_explicit d hd,Complex.norm_real,Real.norm_eq_abs]
  change |2*Real.pi*(h : ℝ)/((rootsFactor d : ℝ)*Real.sqrt q)| = _ ↔ _
  rw [abs_of_nonneg (by positivity),cancel_constants (h : ℝ) (m : ℝ) _ (q : ℝ) _ wp.ne' qp.ne' sp.ne']
  norm_cast
  simp [m,q,h]

theorem registered_h1_iff_finite_value :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 ↔
      FiniteCharacterValue := by
  rw [registered_h1_iff_absolute]
  constructor <;> intro hypothesis d hs hd <;>
    let _ : Fact (Squarefree d) := ⟨hs⟩ <;> let _ : Fact (d ≠ 1) := ⟨by omega⟩
  · exact (value_iff_moment d hd).mpr (hypothesis d hs hd)
  · exact (value_iff_moment d hd).mp (hypothesis d hs hd)

end CohenLenstraWork.QuadraticAnalyticFirstMoment

/-
# Signs of the registered character

At the residue -1, reciprocity gives -1 for each of the three
possible shapes of the discriminant. On units, integrality and
multiplicativity force the values to be 1 or -1.
-/

namespace CohenLenstraWork.QuadraticCharacterParity

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticExcessFirstMoment

private theorem jacobi_before_multiple (b s : ℕ) (hb : 0 < b*s) (hs : Odd s) :
    jacobiSym ((b*s-1 : ℕ) : ℤ) s = χ₄ (s : ZMod 4) := by
  rw [← jacobiSym.at_neg_one hs]
  apply jacobiSym.mod_left'
  rw [Nat.cast_sub (by omega : 1 ≤ b*s),Nat.cast_mul,Nat.cast_one]
  simp [sub_eq_add_neg]

theorem last_symbol (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    symbol (quadFundDisc d) ((quadFundDisc d).natAbs-1) = -1 := by
  rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
  · rw [he]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,odd_reflect s 1 h (by omega),symbol_one]
  · have odd : Odd s := Nat.odd_iff.mpr (by omega)
    rw [he, four_conductor _ _ h]
    norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [jacobi_before_multiple 4 s (by omega) odd,χ₄_nat_one_mod_four h,mul_one,
      χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  · have ho := Nat.odd_iff.mp h
    rw [he]
    norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
    rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
    · rw [eight_conductor_one _ _ h1,jacobi_before_multiple 8 s (by omega) h,
        χ₄_nat_one_mod_four h1,mul_one,χ₈'_nat_eq_if_mod_eight]
      split_ifs <;> omega
    · rw [eight_conductor_three _ _ h3,jacobi_before_multiple 8 s (by omega) h,
        χ₄_nat_three_mod_four h3,χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega

theorem character_odd (d : ℤ) (hs : Squarefree d) (hd : d < 0) : (character d hs hd).Odd := by
  let q := (quadFundDisc d).natAbs
  have pos : 0 < q := Nat.pos_of_ne_zero (modulus_ne_zero d hd)
  have rep : ((q-1 : ℕ) : ZMod q) = -1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
  change character d hs hd (-1) = -1
  rw [← rep,character_nat,last_symbol d hs hd]
  norm_num

theorem character_quadratic (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd).IsQuadratic := by
  intro z
  by_cases unit : IsUnit z
  · obtain ⟨u,rfl⟩ := unit
    let a := symbol (quadFundDisc d) u.val.val
    let b := symbol (quadFundDisc d) u.inv.val
    have h : a*b=1 := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_mul,Int.cast_one]
      change character d hs hd u.val * character d hs hd u.inv = 1
      rw [← map_mul,u.val_inv,map_one]
    have hu : IsUnit a := ⟨⟨a,b,h,(mul_comm _ _).trans h⟩,rfl⟩
    change (a : ℂ)=0 ∨ (a : ℂ)=1 ∨ (a : ℂ) = -1
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  · exact .inl (MulChar.map_nonunit _ unit)

theorem character_self_inverse (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd)⁻¹ = character d hs hd := (character_quadratic d hs hd).inv

end CohenLenstraWork.QuadraticCharacterParity

/-
# The registered character has its full conductor

For each prime p dividing q, we construct a residue congruent to one
modulo q/p on which the character is -1. At an odd prime the Chinese
remainder theorem isolates a nonsquare modulo p. At two the witness
is the half-period shift of one.
-/

namespace CohenLenstraWork.QuadraticCharacterConductor

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticExcessFirstMoment
open CohenLenstraWork.QuadraticCongruence

private theorem nonsquare_digit (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a : ℕ, jacobiSym (a : ℤ) p = -1 := by
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨x.val,?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) = -1
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hx

private theorem odd_witness (b s p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hb : ¬p ∣ b) (div : p ∣ b*s) (sq : ¬p^2 ∣ b*s) :
    ∃ n : ℕ, n ≡ 1 [MOD b*s/p] ∧ (n : ZMod b) = 1 ∧ jacobiSym (n : ℤ) s = -1 := by
  have prime := (Fact.out : p.Prime)
  obtain ⟨r,rfl⟩ := (prime.dvd_mul.mp div).resolve_left hb
  have rearrange : b*(p*r) = p*(b*r) := by ring
  have nd : ¬p ∣ b*r := by
    rintro ⟨c,hc⟩
    exact sq ⟨c,by rw [rearrange,hc]; ring⟩
  have rn : r ≠ 0 := by rintro rfl; simp at sq
  obtain ⟨t,ht⟩ := nonsquare_digit p hp
  let n := Nat.chineseRemainder (prime.coprime_iff_not_dvd.mpr nd) t 1
  have sr := Nat.ModEq.of_dvd (dvd_mul_left r b) n.property.2
  have sb := Nat.ModEq.of_dvd (dvd_mul_right b r) n.property.2
  refine ⟨n.val,?_,by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr sb,?_⟩
  · simpa only [rearrange,Nat.mul_div_cancel_left _ prime.pos] using n.property.2
  · rw [jacobiSym.mul_right' _ prime.ne_zero rn,jacobi_congr n.property.1,ht,jacobi_congr sr]
    simp

private theorem odd_model (D : ℤ) (b s p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hb : ¬p ∣ b)
    (modulus : D.natAbs=b*s) (div : p ∣ D.natAbs) (sq : ¬p^2 ∣ D.natAbs)
    (model : ∀ n : ℕ, (n : ZMod b)=1 → symbol D n = jacobiSym (n : ℤ) s) :
    ∃ n : ℕ, n ≡ 1 [MOD D.natAbs/p] ∧ symbol D n = -1 := by
  rw [modulus] at div sq ⊢
  obtain ⟨n,hq,hb,hs⟩ := odd_witness b s p hp hb div sq
  exact ⟨n,hq,(model n hb).trans hs⟩

theorem prime_conductor_witness (d : ℤ) (hs : Squarefree d) (hd : d < 0)
    (p : ℕ) [Fact p.Prime] (div : p ∣ (quadFundDisc d).natAbs) :
    ∃ n : ℕ, n ≡ 1 [MOD (quadFundDisc d).natAbs/p] ∧ symbol (quadFundDisc d) n = -1 := by
  have prime := (Fact.out : p.Prime)
  by_cases hp : p=2
  · subst p
    rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
    · simp [he] at div
      omega
    · rw [he]
      norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
      refine ⟨1+2*s,?_,by rw [four_half_shift _ _ h,symbol_one]⟩
      change (1+2*s) % (4*s/2) = 1 % (4*s/2)
      rw [show 4*s/2=2*s by omega,Nat.add_mod_right]
    · rw [he]
      norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
      refine ⟨1+4*s,?_,by rw [eight_half_shift _ _ h,symbol_one]⟩
      change (1+4*s) % (8*s/2) = 1 % (8*s/2)
      rw [show 8*s/2=4*s by omega,Nat.add_mod_right]
  · have sq : ¬p^2 ∣ (quadFundDisc d).natAbs := by
      intro h
      apply no_odd_prime_square d hs p hp
      apply Int.dvd_natAbs.mp
      exact_mod_cast h
    have nd2 : ¬p ∣ 2 := fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim prime.ne_one hp
    rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
    · apply odd_model _ 1 s p hp (by simpa using prime.ne_one) (by simp [he]) div sq
      intro n _
      rw [he,odd_conductor _ _ h]
    · apply odd_model _ 4 s p hp (fun dvd ↦ nd2 (prime.dvd_of_dvd_pow (n := 2) dvd))
        (by norm_num [he,Int.natAbs_mul]) div sq
      intro n hn
      rw [he,four_conductor _ _ h,hn,map_one,one_mul]
    · apply odd_model _ 8 s p hp (fun dvd ↦ nd2 (prime.dvd_of_dvd_pow (n := 3) dvd))
        (by norm_num [he,Int.natAbs_mul]) div sq
      intro n hn
      have oh := Nat.odd_iff.mp h
      rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
      · rw [he,eight_conductor_one _ _ h1,hn,map_one,one_mul]
      · rw [he,eight_conductor_three _ _ h3,hn,map_one,one_mul]

theorem character_primitive (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd).IsPrimitive := by
  let q := (quadFundDisc d).natAbs
  let χ := character d hs hd
  change χ.conductor=q
  by_contra neq
  obtain ⟨t,ht⟩ := χ.conductor_dvd_level
  change q=χ.conductor*t at ht
  have tne : t ≠ 1 := fun h ↦ neq (by simpa [h] using ht.symm)
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd tne
  let _ : Fact p.Prime := ⟨hp⟩
  have factor : q = (χ.conductor*m)*p := ht.trans (by rw [hm]; ring)
  have dvd : p ∣ q := ⟨χ.conductor*m,factor.trans (mul_comm _ _)⟩
  have cd : χ.conductor ∣ q/p := ⟨m,by rw [factor,Nat.mul_div_cancel _ hp.pos]⟩
  obtain ⟨n,hn,hnχ⟩ := prime_conductor_witness d hs hd p dvd
  have ne : χ (n : ZMod q) = -1 := by rw [character_nat,hnχ]; norm_num
  have cop : IsCoprime (n : ℤ) (q : ℤ) := by
    apply (χ.apply_ne_zero_iff _).mp
    simpa only [Int.cast_natCast,ne,ne_eq] using (show (-1 : ℂ) ≠ 0 by norm_num)
  have same : (n : ZMod χ.conductor) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd cd hn)
  have val := χ.primitiveCharacter_apply_of_isCoprime cop
  rw [Int.cast_natCast,Int.cast_natCast,same,map_one,ne] at val
  norm_num at val

end CohenLenstraWork.QuadraticCharacterConductor

/-
# The Gauss sum at the registered discriminant

Fourier inversion determines the square of the Gauss sum at a
composite conductor as well as at a prime conductor.
-/

namespace CohenLenstraWork.QuadraticCharacterFourier

open NumberField ZMod DirichletCharacter CohenLenstraWork.QuadraticRegisteredCharacter
open CohenLenstraWork.QuadraticCharacterParity CohenLenstraWork.QuadraticCharacterConductor

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem dft_odd_quadratic (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    dft (χ : ZMod q → ℂ) = (-gaussSum χ stdAddChar) • (χ : ZMod q → ℂ) := by
  funext k
  rw [hp.fourierTransform_eq_inv_mul_gaussSum,hq.inv,ho.to_fun k,Pi.smul_apply,smul_eq_mul]
  ring

theorem gauss_square (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    gaussSum χ stdAddChar ^ 2 = -(q : ℂ) := by
  have h := congrFun (dft_dft (χ : ZMod q → ℂ)) 1
  rw [dft_odd_quadratic hp ho hq,dft_const_smul,dft_odd_quadratic hp ho hq] at h
  simp only [Pi.smul_apply,smul_eq_mul,map_one,mul_one] at h
  change (-gaussSum χ stdAddChar) * (-gaussSum χ stdAddChar) = (q : ℂ) * χ (-1) at h
  rw [show χ (-1) = -1 from ho] at h
  linear_combination h

theorem gauss_norm (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have h := congrArg norm (gauss_square hp ho hq)
  simpa only [norm_pow,norm_neg,Complex.norm_natCast,Real.sqrt_sq (norm_nonneg _)] using
    congrArg Real.sqrt h

theorem registered_gauss_square (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    gaussSum (character d hs hd) stdAddChar ^ 2 = -((quadFundDisc d).natAbs : ℂ) := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact gauss_square (character_primitive d hs hd) (character_odd d hs hd) (character_quadratic d hs hd)

theorem registered_gauss_norm (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    ‖gaussSum (character d hs hd) stdAddChar‖ = Real.sqrt (quadFundDisc d).natAbs := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact gauss_norm (character_primitive d hs hd) (character_odd d hs hd) (character_quadratic d hs hd)

theorem fourier_value_at_one (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    -gaussSum χ stdAddChar * χ.LFunction 1 =
    ∑ j : ZMod q, χ j * HurwitzZeta.expZeta (toAddCircle (-j)) 1 := by
  have zero : χ 0 = 0 := by
    have h := ho.to_fun 0
    simp only [neg_zero] at h
    linear_combination h / 2
  rw [← LFunction_dft _ (.inl zero),dft_odd_quadratic hp ho hq]
  simp only [DirichletCharacter.LFunction,ZMod.LFunction,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  ring

end CohenLenstraWork.QuadraticCharacterFourier

/-
# The sine boundary value implies the registered class number identity

The even cosine part cancels by reflection. The constant in the
sine boundary value cancels by the zero character sum. What remains
is exactly the registered integer first moment.
-/

namespace CohenLenstraWork.QuadraticSineFirstMoment

open Complex HurwitzZeta NumberField ZMod DirichletCharacter Finset
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticCharacterParity
open CohenLenstraWork.QuadraticCharacterConductor CohenLenstraWork.QuadraticCharacterFourier
open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment
open CohenLenstraWork.QuadraticAnalyticFirstMoment

def SineBoundary : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → sinZeta (x : UnitAddCircle) 1 = (Real.pi * (1/2-x) : ℝ)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem cosine_cancels (ho : χ.Odd) :
    ∑ j : ZMod q, χ j * cosZeta (toAddCircle j) 1 = 0 := by
  let t := ∑ j : ZMod q, χ j * cosZeta (toAddCircle j) 1
  have e : t = -t := by
    dsimp [t]
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (.neg _) _ _ fun j ↦ ?_
    simp only [Equiv.neg_apply,ho.to_fun j,map_neg,cosZeta_neg,neg_mul,neg_neg]
  change t = 0
  linear_combination e/2

theorem gauss_mul_lvalue_sine (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    gaussSum χ stdAddChar * χ.LFunction 1 =
      I * ∑ j : ZMod q, χ j * sinZeta (toAddCircle j) 1 := by
  have e := fourier_value_at_one hp ho hq
  simp only [expZeta,map_neg,cosZeta_neg,sinZeta_neg,mul_neg,mul_add,sum_add_distrib,
    cosine_cancels ho,zero_add,sum_neg_distrib] at e
  rw [mul_sum]
  convert congrArg Neg.neg e using 1
  · ring
  · simp only [neg_neg]
    apply sum_congr rfl
    intro j _
    ring

theorem weighted_sine (boundary : SineBoundary) (ho : χ.Odd) (hn : χ ≠ 1) :
    ∑ j : ZMod q, χ j * sinZeta (toAddCircle j) 1 =
      -((Real.pi : ℂ) / (q : ℂ)) * ∑ j : ZMod q, χ j * (j.val : ℂ) := by
  have term (j : ZMod q) : χ j * sinZeta (toAddCircle j) 1 =
      ((Real.pi : ℂ)/2) * χ j - ((Real.pi : ℂ)/(q : ℂ)) * (χ j * (j.val : ℂ)) := by
    by_cases hj : j = 0
    · subst j
      have h := ho.to_fun 0
      simp only [neg_zero] at h
      have z : χ 0 = 0 := by linear_combination h/2
      simp [z]
    · have pv : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj (by rw [← ZMod.natCast_zmod_val j,h,Nat.cast_zero]))
      have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      rw [toAddCircle_apply,boundary _ (div_pos (by exact_mod_cast pv) qp)
        ((div_lt_one qp).mpr (by exact_mod_cast j.val_lt))]
      push_cast
      ring
  simp only [term,sum_sub_distrib,← mul_sum,MulChar.sum_eq_zero_of_ne_one hn,mul_zero,
    zero_sub,neg_mul]

theorem registered_weighted_sum (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    let q := (quadFundDisc d).natAbs
    letI : NeZero q := ⟨modulus_ne_zero d hd⟩
    ∑ j : ZMod q, character d hs hd j * (j.val : ℂ) =
      (firstMoment q (symbol (quadFundDisc d)) : ℂ) := by
  let q := (quadFundDisc d).natAbs
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  let e : Fin q ≃ ZMod q :=
    ⟨fun n ↦ (n.val : ZMod q),fun j ↦ ⟨j.val,j.val_lt⟩,
     fun n ↦ Fin.ext (ZMod.val_natCast_of_lt n.isLt),fun j ↦ ZMod.natCast_zmod_val j⟩
  dsimp only
  rw [firstMoment,Int.cast_sum,← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  change character d hs hd j * (j.val : ℂ) = ((j.val : ℤ) * symbol (quadFundDisc d) j.val : ℤ)
  rw [Int.cast_mul,Int.cast_natCast,← character_nat d hs hd,ZMod.natCast_zmod_val,mul_comm]

theorem finite_value_of_sine (boundary : SineBoundary) : FiniteCharacterValue := by
  intro d hs hd
  let q := (quadFundDisc d).natAbs
  let χ := character d hs hd
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  let S := firstMoment q (symbol (quadFundDisc d))
  have hp := character_primitive d hs hd
  have ho := character_odd d hs hd
  have eq := gauss_mul_lvalue_sine hp ho (character_quadratic d hs hd)
  rw [weighted_sine boundary ho (character_nontrivial d hs hd), registered_weighted_sum] at eq
  have eqn := congrArg norm eq
  simp only [norm_mul,registered_gauss_norm,Complex.norm_I,one_mul,norm_neg,norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,Complex.norm_natCast,
    Complex.norm_intCast] at eqn
  change ‖χ.LFunction 1‖ = Real.pi*(S.natAbs : ℝ)/((q : ℝ)*Real.sqrt q)
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have sp := Real.sqrt_pos.mpr qp
  rw [eq_div_iff (mul_pos qp sp).ne']
  change Real.sqrt (q : ℝ) * ‖χ.LFunction 1‖ = Real.pi / (q : ℝ) * |(S : ℝ)| at eqn
  rw [show (S.natAbs : ℝ) = |(S : ℝ)| by simp]
  field_simp [qp.ne'] at eqn
  linarith only [eqn]

theorem registered_h1_of_sine (boundary : SineBoundary) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 :=
  registered_h1_iff_finite_value.mpr (finite_value_of_sine boundary)

end CohenLenstraWork.QuadraticSineFirstMoment

/-
# A uniform tail bound for a geometric phase

For a phase of norm one, a decreasing nonnegative weight bounds every
finite tail after multiplication by one minus the phase. The same bound
passes to a convergent series and then to a boundary parameter.
-/

namespace CohenLenstraWork.FourierBoundaryTail

open Complex Filter Finset Topology

theorem finite_tail (z : ℂ) (hz : ‖z‖ = 1) (w : ℕ → ℝ)
    (fall : Antitone w) (pos : ∀ n, 0 ≤ w n) (N m : ℕ) :
    ‖(1-z) * ∑ k ∈ range m, z^(N+k+1) * (w (N+k) : ℂ)‖ ≤ 2*w N := by
  let t (m : ℕ) := (1-z) * (∑ k ∈ range m, z^(N+k+1) * (w (N+k) : ℂ)) +
    z^(N+m+1) * (w (N+m) : ℂ)
  have step (k : ℕ) : t (k+1) =
      t k + z^(N+k+2) * ((w (N+k+1) - w (N+k) : ℝ) : ℂ) := by
    simp only [t,sum_range_succ,Nat.add_succ,ofReal_sub,pow_succ]
    ring
  have bound (m : ℕ) : ‖t m‖ ≤ 2*w N - w (N+m) := by
    induction m with
    | zero =>
      simp only [t,range_zero,sum_empty,mul_zero,zero_add,Nat.add_zero,norm_mul,norm_pow,hz,
        one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos N)]
      linarith
    | succ k ih =>
      rw [step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (fall (Nat.le_succ _)))]
      change ‖t k‖ + -(w (N+k+1)-w (N+k)) ≤ 2*w N-w (N+k+1)
      linarith only [ih]
  have normLast : ‖z^(N+m+1) * (w (N+m) : ℂ)‖ = w (N+m) := by
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)]
  have h := norm_sub_le (t m) (z^(N+m+1)*(w (N+m) : ℂ))
  rw [show t m - z^(N+m+1)*(w (N+m) : ℂ) = _ by exact add_sub_cancel_right _ _,normLast] at h
  linarith only [bound m,h]

theorem series_tail (z : ℂ) (hz : ‖z‖ = 1) (w : ℕ → ℝ)
    (fall : Antitone w) (pos : ∀ n, 0 ≤ w n) {L : ℂ}
    (h : HasSum (fun n : ℕ ↦ z^(n+1)*(w n : ℂ)) L) (N : ℕ) :
    ‖(1-z)*(L - ∑ n ∈ range N, z^(n+1)*(w n : ℂ))‖ ≤ 2*w N := by
  let f (n : ℕ) := z^(n+1)*(w n : ℂ)
  have e : Tendsto (fun m : ℕ ↦ ∑ n ∈ range (N+m), f n) atTop (𝓝 L) :=
    h.tendsto_sum_nat.comp (tendsto_atTop.mpr fun b ↦
      (eventually_ge_atTop b).mono (fun m hm ↦ (show b ≤ N+m by omega)))
  apply le_of_tendsto' ((e.sub_const (∑ n ∈ range N, f n)).const_mul (1-z)).norm
  intro m
  simp only [sum_range_add,add_sub_cancel_left,f]
  exact finite_tail z hz w fall pos N m

theorem boundary_estimate {α : Type*} {l : Filter α} [l.NeBot]
    (z : ℂ) (hz : ‖z‖=1) (w : α → ℕ → ℝ) (w₀ : ℕ → ℝ) (F : α → ℂ) (L : ℂ)
    (hw : ∀ n, Tendsto (fun a ↦ w a n) l (𝓝 (w₀ n))) (hF : Tendsto F l (𝓝 L))
    (h : ∀ᶠ a in l, Antitone (w a) ∧ (∀ n, 0 ≤ w a n) ∧
      HasSum (fun n : ℕ ↦ z^(n+1) * (w a n : ℂ)) (F a)) (N : ℕ) :
    ‖(1-z)*(L - ∑ n ∈ range N, z^(n+1)*(w₀ n : ℂ))‖ ≤ 2*w₀ N := by
  have finite := tendsto_finsetSum (range N) (fun n _ ↦
    (continuous_ofReal.continuousAt.tendsto.comp (hw n)).const_mul (z^(n+1)))
  apply le_of_tendsto_of_tendsto ((hF.sub finite).const_mul (1-z)).norm ((hw N).const_mul 2)
  filter_upwards [h] with a ha using series_tail z hz _ ha.1 ha.2.1 ha.2.2 N

end CohenLenstraWork.FourierBoundaryTail

/-
# The logarithmic boundary value of the exponential zeta function

We compare its absolutely convergent Dirichlet series for real s > 1
and the Taylor series of the logarithm on a radius r < 1. Their
first N terms have the same limit. Both limiting errors are at most
2 / ((N+1) |1-z|) for a unit phase z distinct from one.
-/

namespace CohenLenstraWork.ExponentialZetaBoundary

open Complex HurwitzZeta Filter Finset Topology Real
open CohenLenstraWork.FourierBoundaryTail

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*π*x : ℝ)*I)

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := norm_exp_ofReal_mul_I _

theorem phase_real_gap (x : ℝ) (hx : 0<x) (hx' : x<1) : 0 < (1-phase x).re := by
  have s := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
    (show π*x < π by nlinarith only [mul_lt_mul_of_pos_left hx' Real.pi_pos])
  rw [phase,sub_re,one_re,show 2*π*x = 2*(π*x) by ring,exp_mul_I]
  simp only [add_re,mul_I_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im,neg_zero,add_zero,
    Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (π*x),sq_pos_of_pos s]

private theorem dirichlet_series (x s : ℝ) (hs : 1<s) :
    HasSum (fun n : ℕ ↦ phase x^(n+1) * ((((n : ℝ)+1)^(-s) : ℝ) : ℂ)) (expZeta x s) := by
  let f (n : ℕ) := Complex.exp (2*(π : ℂ)*I*x*n) / (n : ℂ)^(s : ℂ)
  have orig : HasSum f (expZeta x s) := hasSum_expZeta_of_one_lt_re x (by simpa using hs)
  have f0 : f 0=0 := by simp [f,Complex.zero_cpow (show (s : ℂ) ≠ 0 by exact_mod_cast (show s ≠ 0 by linarith))]
  have shifted : HasSum (fun n : ℕ ↦ f (n+1)) (expZeta x s) := by
    simpa only [sum_range_one,f0,sub_zero] using (hasSum_nat_add_iff' 1).mpr orig
  apply shifted.congr_fun
  intro n
  rw [phase,← Complex.exp_nat_mul,Complex.ofReal_cpow (by positivity),ofReal_neg,Complex.cpow_neg]
  dsimp [f]
  push_cast
  congr 1
  · congr 1
    ring

private theorem dirichlet_estimate (x : ℝ) (hx : 0<x) (hx' : x<1) (N : ℕ) :
    ‖(1-phase x)*(expZeta x 1 -
      ∑ n ∈ range N, phase x^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ))‖ ≤ 2*(1/((N : ℝ)+1)) := by
  have ha : (x : UnitAddCircle) ≠ 0 :=
    fun h ↦ hx.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hx.le,hx'⟩).mp h)
  apply boundary_estimate (l := 𝓝[>] (1 : ℝ)) _ (phase_norm x)
    (fun s n ↦ ((n : ℝ)+1)^(-s)) _ (fun s : ℝ ↦ expZeta x s)
  · intro n
    have c : Continuous (fun s : ℝ ↦ ((n : ℝ)+1)^(-s)) :=
      (Real.continuous_const_rpow (by positivity)).comp continuous_neg
    simpa [ContinuousWithinAt,Real.rpow_neg_one,one_div] using c.continuousAt.continuousWithinAt (s := Set.Ioi 1) (x := 1)
  · have g : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
      continuous_ofReal.continuousAt.continuousWithinAt
    simpa only [Function.comp_def,ofReal_one] using
      ((differentiable_expZeta_of_ne_zero ha ((1 : ℝ) : ℂ)).continuousAt.tendsto.comp g)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1<s at hs
    refine ⟨fun i j hij ↦ Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      (by linarith),fun n ↦ Real.rpow_nonneg (by positivity) _,dirichlet_series x s hs⟩

private theorem radial_estimate (z : ℂ) (hz : ‖z‖=1) (cut : 0 < (1-z).re) (N : ℕ) :
    ‖(1-z)*(-Complex.log (1-z) -
      ∑ n ∈ range N, z^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ))‖ ≤ 2*(1/((N : ℝ)+1)) := by
  apply boundary_estimate (l := 𝓝[<] (1 : ℝ)) _ hz
    (fun r n ↦ r^(n+1)/((n : ℝ)+1)) _ (fun r : ℝ ↦ -Complex.log (1-z*r))
  · intro n
    have c : Continuous (fun r : ℝ ↦ r^(n+1)/((n : ℝ)+1)) := by fun_prop
    simpa only [ContinuousWithinAt,one_pow] using c.continuousAt.continuousWithinAt (s := Set.Iio 1) (x := 1)
  · have g : Continuous (fun r : ℝ ↦ 1-z*r) := by fun_prop
    have J : 1-z*(1 : ℝ) ∈ slitPlane := by simpa using mem_slitPlane_iff.mpr (Or.inl cut)
    have g' : Tendsto (fun r : ℝ ↦ 1-z*r) (𝓝[<] (1 : ℝ)) (𝓝 (1-z*(1 : ℝ))) :=
      g.continuousAt.continuousWithinAt
    simpa only [Function.comp_def,ofReal_one,mul_one] using ((continuousAt_clog J).tendsto.comp g').neg
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with r hr hr0
    change r<1 at hr
    change 0<r at hr0
    refine ⟨?_,fun n ↦ by positivity,?_⟩
    · intro i j hij
      apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hr0.le hr.le (by omega)) (by positivity)
      exact_mod_cast Nat.add_le_add_right hij 1
    · have good : ‖z*(r : ℂ)‖ < 1 := by simpa [hz,Real.norm_eq_abs,abs_of_pos hr0] using hr
      apply (Complex.hasSum_taylorSeries_neg_log' good).congr_fun
      intro n
      push_cast
      rw [mul_pow]
      ring

theorem expZeta_one (x : ℝ) (hx : 0<x) (hx' : x<1) :
    expZeta x 1 = -Complex.log (1-phase x) := by
  let z := phase x
  let L := expZeta x 1
  let M := -Complex.log (1-z)
  have cut := phase_real_gap x hx hx'
  have estimate (N : ℕ) : ‖(1-z)*(L-M)‖ ≤ 4*(1/((N : ℝ)+1)) := by
    let P := ∑ n ∈ range N, z^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ)
    have h₁ : ‖(1-z)*(L-P)‖ ≤ 2*(1/((N : ℝ)+1)) := dirichlet_estimate x hx hx' N
    have h₂ : ‖(1-z)*(M-P)‖ ≤ 2*(1/((N : ℝ)+1)) := radial_estimate z (phase_norm x) cut N
    rw [show (1-z)*(L-M) = (1-z)*(L-P) - (1-z)*(M-P) by ring]
    linarith only [norm_sub_le ((1-z)*(L-P)) ((1-z)*(M-P)),h₁,h₂]
  have limit : Tendsto (fun n : ℕ ↦ 4*(1/((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  have zero := le_of_tendsto_of_tendsto' tendsto_const_nhds limit estimate
  have ne : (1-z) ≠ 0 := fun h ↦ cut.ne' (congrArg Complex.re h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm zero (norm_nonneg _)))).resolve_left ne)

end CohenLenstraWork.ExponentialZetaBoundary

/-
# The first sine value and the registered class number theorem

At an interior point x of the unit interval, the principal argument of
1 - exp(2πix) is πx - π/2. Reflection conjugates the logarithm.
The resulting sine value closes the registered half-period class
number identity for every negative squarefree radicand.
-/

namespace CohenLenstraWork.QuadraticClassNumberIdentity

open Complex Real HurwitzZeta
open scoped ComplexConjugate
open CohenLenstraWork.ExponentialZetaBoundary CohenLenstraWork.QuadraticSineFirstMoment

theorem phase_reflect (x : ℝ) : phase (1-x) = conj (phase x) := by
  apply Complex.ext
  · simp only [phase,exp_ofReal_mul_I_re,conj_re,show 2*π*(1-x) = 2*π-2*π*x by ring,
      Real.cos_two_pi_sub]
  · simp only [phase,exp_ofReal_mul_I_im,conj_im,show 2*π*(1-x) = 2*π-2*π*x by ring,
      Real.sin_two_pi_sub]

theorem phase_argument (x : ℝ) (hx : 0<x) (hx' : x<1) :
    (1-phase x).arg = π*x - π/2 := by
  let t := π*x
  have ht : 0<t := mul_pos Real.pi_pos hx
  have ht' : t<π := by simpa [t] using mul_lt_mul_of_pos_left hx' Real.pi_pos
  have polar : 1-phase x = ((2*Real.sin t : ℝ) : ℂ) *
      (Complex.cos (t-π/2 : ℝ) + Complex.sin (t-π/2 : ℝ)*I) := by
    apply Complex.ext
    · simp only [phase,sub_re,one_re,exp_ofReal_mul_I_re,show 2*π*x = 2*t by dsimp [t]; ring,
        re_ofReal_mul,add_re,mul_I_re,cos_ofReal_re,sin_ofReal_im,neg_zero,add_zero,
        Real.cos_two_mul,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_add]
      nlinarith only [Real.sin_sq_add_cos_sq t]
    · simp only [phase,sub_im,one_im,exp_ofReal_mul_I_im,show 2*π*x = 2*t by dsimp [t]; ring,
        im_ofReal_mul,add_im,mul_I_im,cos_ofReal_im,sin_ofReal_re,Real.sin_two_mul,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,zero_add]
      ring
  rw [polar]
  exact arg_mul_cos_add_sin_mul_I (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ht ht'))
    ⟨by dsimp [t] at *; linarith [Real.pi_pos],by dsimp [t] at *; linarith [Real.pi_pos]⟩

theorem sine_boundary : SineBoundary := by
  intro x hx hx'
  have mirror : ((1-x : ℝ) : UnitAddCircle) = -(x : UnitAddCircle) := by
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  have gap := phase_real_gap x hx hx'
  have cut := slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (Or.inl gap))
  rw [sinZeta_eq,← mirror,expZeta_one x hx hx',expZeta_one (1-x) (by linarith) (by linarith),
    phase_reflect,show 1-conj (phase x) = conj (1-phase x) by simp,log_conj _ cut,
    ← map_neg,← Complex.im_eq_sub_conj,neg_im,log_im,phase_argument x hx hx']
  norm_cast
  ring

theorem finite_character_value : CohenLenstraWork.QuadraticAnalyticFirstMoment.FiniteCharacterValue :=
  finite_value_of_sine sine_boundary

theorem registered_class_number_identity :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 :=
  registered_h1_of_sine sine_boundary

end CohenLenstraWork.QuadraticClassNumberIdentity

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 :=
  CohenLenstraWork.QuadraticClassNumberIdentity.registered_class_number_identity
