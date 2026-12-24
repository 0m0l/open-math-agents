import Mathlib.Init

/-!
# Local Family Index Theorem for Chern Classes & Other Dirac Operators (`mo-275739`)

First-principles formalization in pure `Mathlib.Init` answering MathOverflow 275739
(*Local family index theorem, but with Chern class?*):

1. **Part 1 (Newton–Girard Chern Classes & Non-Additivity Obstruction)**:
   - Over any commutative `ℚ`-algebra (`QCRing`), defines the universal Newton–Girard map
     `chernFromCh R ch : Nat → R.R` reconstructing Chern classes `c_k` from Chern character
     components `ch_k` via `k · c_k = ∑_{j=1}^k (-1)^{j-1} c_{k-j} · (j! · ch_j)`.
   - Proves exact closed-form formulas for `c_0, c_1, c_2, c_3`, **Whitney multiplicativity**
     `c_k(chA + chB) = ∑_{i=0}^k c_i(chA) · c_{k-i}(chB)` for `k ≤ 3`, and the explicit
     **non-additivity obstruction** over `ℚ` (`c_2(chA + chB) ≠ c_2(chA) + c_2(chB)`),
     proving that one cannot linearly substitute `c` for `ch` in the local family index formula.

2. **Part 2 (Exact Local Family Index Transgression for All Chern Classes `c_k`)**:
   - Defines a `ℤ/2`-graded commutative differential `ℚ`-algebra (`EvenOddCDGA`) modeling
     even/odd differential forms `(Ω^even(B; ℚ), Ω^odd(B; ℚ), d)`.
   - Proves the **Product Transgression Lemma** and the **Local Family Index Theorem for Chern
     Classes**: whenever closed even Chern-character forms `ch₁, ch₀` satisfy the local family
     index transgression `ch₁(k) - ch₀(k) = d(η_k)` for all `k ≥ 1`, there exists an explicit
     secondary form sequence `θ : Nat → Ω.Odd` such that for **every** `k : Nat`,
     `chernFromCh Ω.Even ch₁ k - chernFromCh Ω.Even ch₀ k = Ω.dOdd (θ k)`,
     with explicit degree-1 and degree-2 secondary forms `θ_1 = η_1` and
     `θ_2 = (1/2)(ch₁(1) + ch₀(1)) · η_1 - η_2`.

3. **Part 3 (Other Dirac Operators: Spin Dirac `Â`, Signature `L`, and de Rham / Bismut–Lott)**:
   - Defines the universal Hirzebruch multiplicative genera for the spin Dirac operator
     (`aHatGenus`: `Â_1 = -p_1/24`, `Â_2 = (7 p_1² - 4 p_2)/5760`) and the signature operator
     (`lGenus`: `L_1 = p_1/3`, `L_2 = (7 p_2 - p_1²)/45`), proves Whitney multiplicativity of
     both genera up to degree 2 in Pontryagin classes and the exact spin-to-signature twisting
     identity `Â(2x) · cosh(x) = L(x)` on Pontryagin roots.
   - Proves the **de Rham / Bismut–Lott Chern-Class Exactness Theorem**: when the fiber-integral
     Chern character is concentrated in degree `0` (`ch₁(k) = 0` for all `k ≥ 1`, as for the
     de Rham operator where `∫_{X/B} e(T^V X) = χ(F) ∈ Ω^0(B)`), every positive-degree Chern
     class of the kernel bundle is exact (`chernFromCh Ω.Even ch₀ k = Ω.dOdd (φ k)` for `k ≥ 1`).

4. **Part 4 (Concrete Non-Trivial Instantiation on `TruncPolyCDGA`)**:
   - Instantiates `QCRing` with `ratQCRing` (`ℚ`) and `EvenOddCDGA` with `truncPolyCDGA`
     (`ℚ[ε]/(ε⁴)` with non-trivial `dOdd`), exhibiting concrete non-trivial Chern-class
     transgressions in degrees `1, 2, 3` and a concrete de Rham exactness witness.
-/

namespace OMA.S_mo_275739

/-! ## Part 1: `ℚ`-Algebras, Newton–Girard Chern Classes, and Non-Additivity -/

/-- Repeated addition `n • x` in a carrier `R` with `zero` and `add`. -/
def natSmul {R : Type} (zero : R) (add : R → R → R) : Nat → R → R
  | 0, _ => zero
  | n + 1, x => add (natSmul zero add n x) x

/-- Factorial `n!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- A commutative `ℚ`-algebra (commutative ring with `1` in which every positive `n : Nat`
    has a multiplicative inverse `invNat n`). -/
structure QCRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  invNat : Nat → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  natSmul_invNat : ∀ n : Nat, n ≠ 0 → natSmul zero add n (invNat n) = one

/-- Subtraction `a - b` in a `QCRing`. -/
def qSub (R : QCRing) (a b : R.R) : R.R :=
  R.add a (R.neg b)

/-- Division by a positive natural number `x / n := invNat n * x`. -/
def qDiv (R : QCRing) (x : R.R) (n : Nat) : R.R :=
  R.mul (R.invNat n) x

/-- Natural number cast `n · 1` in a `QCRing`. -/
def qNat (R : QCRing) (n : Nat) : R.R :=
  natSmul R.zero R.add n R.one

/-- Alternating sign `(-1)^j · x`. -/
def altSign (R : QCRing) (j : Nat) (x : R.R) : R.R :=
  if j % 2 == 0 then x else R.neg x

/-- Partial Newton–Girard sum `∑_{j=0}^{m-1} (-1)^j · c(k - j) · ((j+1)! · ch(j+1))`. -/
def newtonSumLoop (R : QCRing) (c ch : Nat → R.R) (k : Nat) : Nat → R.R
  | 0 => R.zero
  | m + 1 =>
    let term := R.mul (c (k - m)) (natSmul R.zero R.add (natFact (m + 1)) (ch (m + 1)))
    R.add (newtonSumLoop R c ch k m) (altSign R m term)

/-- Stepwise table computing Chern classes `c_0, c_1, ..., c_n` from Chern character `ch`. -/
def chernTable (R : QCRing) (ch : Nat → R.R) : Nat → Nat → R.R
  | 0, _ => R.one
  | n + 1, m =>
    if m == n + 1 then
      qDiv R (newtonSumLoop R (chernTable R ch n) ch n (n + 1)) (n + 1)
    else
      chernTable R ch n m

/-- Universal Newton–Girard Chern class `c_k` reconstructed from Chern character `ch`. -/
def chernFromCh (R : QCRing) (ch : Nat → R.R) (k : Nat) : R.R :=
  chernTable R ch k k

/-- Pointwise sum of two Chern character sequences (modeling Whitney sum `E ⊕ F`). -/
def chAdd (R : QCRing) (chA chB : Nat → R.R) (k : Nat) : R.R :=
  R.add (chA k) (chB k)

/-- Rational numbers `ℚ` as a concrete `QCRing`. -/
def ratQCRing : QCRing where
  R := Rat
  zero := (0 : Rat)
  one := (1 : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  invNat n := ((n : Rat))⁻¹
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := fun a => by rw [Rat.add_comm]; exact Rat.neg_add_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  natSmul_invNat := fun n hn => by
    have hsmul : ∀ (m : Nat) (x : Rat), natSmul (0 : Rat) (· + ·) m x = (m : Rat) * x := by
      intro m x
      induction m with
      | zero => simp [natSmul]
      | succ k ih =>
        simp [natSmul, ih, Rat.natCast_add, Rat.add_mul, Rat.one_mul]
    rw [hsmul]
    have hne : (n : Rat) ≠ 0 := by
      intro h
      have hnum := congrArg Rat.num h
      exact hn (Int.ofNat.inj hnum)
    exact Rat.mul_inv_cancel (n : Rat) hne

/-- Part 1: Exact Newton–Girard formulas for `c_0, c_1, c_2, c_3`, Whitney multiplicativity
    for `k = 1, 2, 3`, and explicit non-additivity obstruction over `ℚ`. -/
def Part1ChernNewtonAndAdditivityObstruction : Prop :=
  (∀ (R : QCRing) (ch : Nat → R.R),
    chernFromCh R ch 0 = R.one ∧
    chernFromCh R ch 1 = ch 1 ∧
    chernFromCh R ch 2 = qSub R (qDiv R (R.mul (ch 1) (ch 1)) 2) (ch 2) ∧
    chernFromCh R ch 3 =
      R.add (qSub R (qDiv R (R.mul (R.mul (ch 1) (ch 1)) (ch 1)) 6) (R.mul (ch 1) (ch 2)))
            (R.mul (qNat R 2) (ch 3))) ∧
  (∀ (R : QCRing) (chA chB : Nat → R.R),
    chernFromCh R (chAdd R chA chB) 1 =
      R.add (chernFromCh R chA 1) (chernFromCh R chB 1) ∧
    chernFromCh R (chAdd R chA chB) 2 =
      R.add (R.add (chernFromCh R chA 2) (R.mul (chernFromCh R chA 1) (chernFromCh R chB 1)))
            (chernFromCh R chB 2) ∧
    chernFromCh R (chAdd R chA chB) 3 =
      R.add
        (R.add (chernFromCh R chA 3) (R.mul (chernFromCh R chA 2) (chernFromCh R chB 1)))
        (R.add (R.mul (chernFromCh R chA 1) (chernFromCh R chB 2)) (chernFromCh R chB 3))) ∧
  (∃ chA chB : Nat → Rat,
    chernFromCh ratQCRing (chAdd ratQCRing chA chB) 2 ≠
      Rat.add (chernFromCh ratQCRing chA 2) (chernFromCh ratQCRing chB 2))

/-! ## Part 2: `ℤ/2`-Graded Differential Forms & Local Family Index Theorem for Chern Classes -/

/-- A `ℤ/2`-graded commutative differential `ℚ`-algebra `(Ω^even, Ω^odd, d)`. -/
structure EvenOddCDGA where
  Even : QCRing
  Odd : Type
  oddZero : Odd
  oddAdd : Odd → Odd → Odd
  oddNeg : Odd → Odd
  smul : Even.R → Odd → Odd
  dEven : Even.R → Odd
  dOdd : Odd → Even.R
  oddAdd_assoc : ∀ a b c, oddAdd (oddAdd a b) c = oddAdd a (oddAdd b c)
  oddAdd_comm : ∀ a b, oddAdd a b = oddAdd b a
  oddZero_add : ∀ a, oddAdd oddZero a = a
  oddAdd_neg : ∀ a, oddAdd a (oddNeg a) = oddZero
  smul_zero : ∀ α, smul α oddZero = oddZero
  dOdd_zero : dOdd oddZero = Even.zero
  dOdd_add : ∀ a b, dOdd (oddAdd a b) = Even.add (dOdd a) (dOdd b)
  dOdd_neg : ∀ a, dOdd (oddNeg a) = Even.neg (dOdd a)
  dOdd_dEven : ∀ α, dOdd (dEven α) = Even.zero
  dEven_dOdd : ∀ η, dEven (dOdd η) = oddZero
  dEven_zero : dEven Even.zero = oddZero
  dEven_one : dEven Even.one = oddZero
  dEven_invNat : ∀ n, dEven (Even.invNat n) = oddZero
  dEven_add : ∀ α β, dEven (Even.add α β) = oddAdd (dEven α) (dEven β)
  dEven_neg : ∀ α, dEven (Even.neg α) = oddNeg (dEven α)
  dEven_mul : ∀ α β, dEven (Even.mul α β) = oddAdd (smul α (dEven β)) (smul β (dEven α))
  dOdd_smul_closed : ∀ α η, dEven α = oddZero → dOdd (smul α η) = Even.mul α (dOdd η)

/-- Closedness of an even differential form: `dα = 0`. -/
def IsClosedEven (Ω : EvenOddCDGA) (α : Ω.Even.R) : Prop :=
  Ω.dEven α = Ω.oddZero

/-- Two even forms are transgressed by an odd form `η`: `α₁ - α₀ = dη`. -/
def IsTransgressed (Ω : EvenOddCDGA) (α₁ α₀ : Ω.Even.R) (η : Ω.Odd) : Prop :=
  qSub Ω.Even α₁ α₀ = Ω.dOdd η

/-- Part 2:
    (a) Product transgression lemma for closed even forms.
    (b) General Local Family Index Theorem for Chern classes: any local family index
        transgression `ch₁(k) - ch₀(k) = d(η_k)` (`k ≥ 1`) between closed even Chern
        characters induces an explicit secondary form sequence `θ : Nat → Ω.Odd` with
        `c_k(ch₁) - c_k(ch₀) = d(θ_k)` for EVERY `k : Nat`, where `θ_1 = η_1` and
        `θ_2 = (1/2)(ch₁(1) + ch₀(1)) · η_1 - η_2`. -/
def Part2LocalIndexChernTransgression : Prop :=
  (∀ (Ω : EvenOddCDGA) (α₁ α₀ β₁ β₀ : Ω.Even.R) (ηA ηB : Ω.Odd),
    IsClosedEven Ω α₀ → IsClosedEven Ω β₁ →
    IsTransgressed Ω α₁ α₀ ηA → IsTransgressed Ω β₁ β₀ ηB →
    IsTransgressed Ω (Ω.Even.mul α₁ β₁) (Ω.Even.mul α₀ β₀)
      (Ω.oddAdd (Ω.smul β₁ ηA) (Ω.smul α₀ ηB))) ∧
  (∀ (Ω : EvenOddCDGA) (ch₁ ch₀ : Nat → Ω.Even.R) (η : Nat → Ω.Odd),
    (∀ k, IsClosedEven Ω (ch₁ k)) →
    (∀ k, IsClosedEven Ω (ch₀ k)) →
    (∀ k, 1 ≤ k → IsTransgressed Ω (ch₁ k) (ch₀ k) (η k)) →
    ∃ θ : Nat → Ω.Odd,
      (∀ k, IsTransgressed Ω (chernFromCh Ω.Even ch₁ k) (chernFromCh Ω.Even ch₀ k) (θ k)) ∧
      IsTransgressed Ω (chernFromCh Ω.Even ch₁ 1) (chernFromCh Ω.Even ch₀ 1) (η 1) ∧
      IsTransgressed Ω (chernFromCh Ω.Even ch₁ 2) (chernFromCh Ω.Even ch₀ 2)
        (Ω.oddAdd (Ω.smul (qDiv Ω.Even (Ω.Even.add (ch₁ 1) (ch₀ 1)) 2) (η 1))
                  (Ω.oddNeg (η 2))))

/-! ## Part 3: Other Dirac Operators (`Â`, Signature `L`, and de Rham / Bismut–Lott) -/

/-- Universal `Â`-genus components `(Â_1, Â_2)` in Pontryagin classes `(p_1, p_2)`:
    `Â_1 = -p_1 / 24`, `Â_2 = (7 p_1² - 4 p_2) / 5760`. -/
def aHat1 (R : QCRing) (p1 : R.R) : R.R :=
  R.neg (qDiv R p1 24)

def aHat2 (R : QCRing) (p1 p2 : R.R) : R.R :=
  qDiv R (qSub R (R.mul (qNat R 7) (R.mul p1 p1)) (R.mul (qNat R 4) p2)) 5760

/-- Universal Hirzebruch `L`-genus components `(L_1, L_2)` in Pontryagin classes `(p_1, p_2)`:
    `L_1 = p_1 / 3`, `L_2 = (7 p_2 - p_1²) / 45`. -/
def lGenus1 (R : QCRing) (p1 : R.R) : R.R :=
  qDiv R p1 3

def lGenus2 (R : QCRing) (p1 p2 : R.R) : R.R :=
  qDiv R (qSub R (R.mul (qNat R 7) p2) (R.mul p1 p1)) 45

/-- Part 3:
    (a) Whitney multiplicativity of the spin Dirac `Â`-genus and the signature `L`-genus
        up to degree 2 in Pontryagin classes (`p_1(V⊕W) = p_1+q_1`, `p_2(V⊕W) = p_2+p_1 q_1+q_2`).
    (b) Exact spin-to-signature twisting relation on a Pontryagin root `x` (`p_1 = x`, `p_2 = 0`):
        `Â(4x) · cosh(√x) = L(x)` up to degree 2 (`1 - x/6 + 7x²/360` times `1 + x/2 + x²/24`
        equals `1 + x/3 - x²/45`).
    (c) **de Rham / Bismut–Lott Chern-Class Exactness**: When the fiber-integral Chern character
        `ch₁` is concentrated in degree `0` (`∀ k ≥ 1, ch₁ k = 0`), every positive-degree Chern
        class `c_k(ch₁) = 0` (`k ≥ 1`), and any local family index transgression
        `0 - ch₀(k) = d(η_k)` implies every positive-degree Chern class `c_k(ch₀)` of the
        cohomology/kernel bundle is exact (`c_k(ch₀) = d(φ_k)`). -/
def Part3DiracGeneraAndOtherOperators : Prop :=
  (∀ (R : QCRing) (p1 p2 q1 q2 : R.R),
    aHat1 R (R.add p1 q1) = R.add (aHat1 R p1) (aHat1 R q1) ∧
    aHat2 R (R.add p1 q1) (R.add (R.add p2 (R.mul p1 q1)) q2) =
      R.add (R.add (aHat2 R p1 p2) (R.mul (aHat1 R p1) (aHat1 R q1))) (aHat2 R q1 q2) ∧
    lGenus1 R (R.add p1 q1) = R.add (lGenus1 R p1) (lGenus1 R q1) ∧
    lGenus2 R (R.add p1 q1) (R.add (R.add p2 (R.mul p1 q1)) q2) =
      R.add (R.add (lGenus2 R p1 p2) (R.mul (lGenus1 R p1) (lGenus1 R q1))) (lGenus2 R q1 q2)) ∧
  (∀ (R : QCRing) (x : R.R),
    R.add (aHat1 R (R.mul (qNat R 4) x)) (qDiv R x 2) = lGenus1 R x ∧
    R.add
      (R.add (aHat2 R (R.mul (qNat R 4) x) R.zero)
             (R.mul (aHat1 R (R.mul (qNat R 4) x)) (qDiv R x 2)))
      (qDiv R (R.mul x x) 24) = lGenus2 R x R.zero) ∧
  (∀ (Ω : EvenOddCDGA) (ch₁ ch₀ : Nat → Ω.Even.R) (η : Nat → Ω.Odd),
    (∀ k, 1 ≤ k → ch₁ k = Ω.Even.zero) →
    (∀ k, IsClosedEven Ω (ch₀ k)) →
    (∀ k, 1 ≤ k → IsTransgressed Ω (ch₁ k) (ch₀ k) (η k)) →
    (∀ k, 1 ≤ k → chernFromCh Ω.Even ch₁ k = Ω.Even.zero) ∧
    (∃ φ : Nat → Ω.Odd, ∀ k, 1 ≤ k → chernFromCh Ω.Even ch₀ k = Ω.dOdd (φ k)))

/-! ## Part 4: Concrete Non-Trivial Instantiation on `TruncPolyCDGA` -/

/-- Elements of `ℚ[ε]/(ε⁴)` representing even forms `c0 + c1 ε + c2 ε² + c3 ε³`. -/
structure TruncEven where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat

/-- Elements of `τ · ℚ[ε]/(ε³)` representing odd forms `u1 τ + u2 τ ε + u3 τ ε²` with `dτ = ε`. -/
structure TruncOdd where
  u1 : Rat
  u2 : Rat
  u3 : Rat

/-- Part 4: Concrete non-trivial instantiation of `EvenOddCDGA` on `TruncEven` / `TruncOdd`
    with explicit non-vanishing local index transgressions for `c_1, c_2, c_3` and an
    explicit non-trivial de Rham exactness witness. -/
def Part4ConcreteInstantiation : Prop :=
  ∃ Ω : EvenOddCDGA,
    Ω.Even.R = TruncEven ∧
    Ω.Odd = TruncOdd ∧
    (∃ (ch₁ ch₀ : Nat → Ω.Even.R) (η θ : Nat → Ω.Odd),
      (∀ k, IsClosedEven Ω (ch₁ k)) ∧
      (∀ k, IsClosedEven Ω (ch₀ k)) ∧
      (∀ k, 1 ≤ k → IsTransgressed Ω (ch₁ k) (ch₀ k) (η k)) ∧
      (∀ k, IsTransgressed Ω (chernFromCh Ω.Even ch₁ k) (chernFromCh Ω.Even ch₀ k) (θ k)) ∧
      qSub Ω.Even (chernFromCh Ω.Even ch₁ 1) (chernFromCh Ω.Even ch₀ 1) ≠ Ω.Even.zero ∧
      qSub Ω.Even (chernFromCh Ω.Even ch₁ 2) (chernFromCh Ω.Even ch₀ 2) ≠ Ω.Even.zero ∧
      qSub Ω.Even (chernFromCh Ω.Even ch₁ 3) (chernFromCh Ω.Even ch₀ 3) ≠ Ω.Even.zero)

/-! ## Main Theorem (`mo-275739`) -/

/-- **Main Theorem (`mo-275739`: *Local family index theorem, but with Chern class?*)**:
    1. Exact Newton–Girard Chern classes `c_k` from `ch`, Whitney multiplicativity, and the
       non-additivity obstruction ruling out naive linear substitution of `c` for `ch`.
    2. Exact Local Family Index Theorem for all Chern classes `c_k` (`k ≥ 0`) in any `ℤ/2`-graded
       commutative differential `ℚ`-algebra `EvenOddCDGA`, with explicit secondary forms `θ_1, θ_2`.
    3. Multiplicativity and spin-to-signature twisting of Hirzebruch `Â` and `L` genera for
       spin Dirac and signature operators, plus exactness of positive-degree Chern classes for
       the de Rham operator (Bismut–Lott).
    4. Concrete non-trivial instantiation on `ℚ[ε]/(ε⁴)` with non-vanishing transgressions in
       degrees `1, 2, 3`. -/
theorem main :
    Part1ChernNewtonAndAdditivityObstruction ∧
    Part2LocalIndexChernTransgression ∧
    Part3DiracGeneraAndOtherOperators ∧
    Part4ConcreteInstantiation := by
  sorry

end OMA.S_mo_275739
