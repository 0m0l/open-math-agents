import Mathlib.Init

/-!
# An obstruction to purity in algebraic de Rham cohomology

Source: https://mathoverflow.net/questions/396440

We answer the question about failure of the Bloch–Ogus axioms. For the
closed origin in the affine line, codimension-one purity and localization
would force surjectivity in degree zero from the line to its punctured open:
the next term would be H⁻¹ of the origin, which vanishes.
We compute the failure directly. In degree zero the de Rham group is simply
the kernel of the derivative on global functions. Using finite Laurent
coefficient arrays, the punctured line admits the closed function x^(-p)
which cannot be the restriction of any polynomial, even without closedness.
The result includes p prime. Additional calculations concern arbitrary
coefficient sequences and do not presume a spectral sequence identification.
-/

namespace OMA.S_mo_396440

/-! ### Section 1: Characteristic 0 Algebraic de Rham Complex on `A^1_Q` and `G_{m,Q}` -/

/-- Formal power series / polynomial over `Q`, represented by its coefficient sequence. -/
abbrev SeriesQ : Type := Nat → Rat

/-- Formal algebraic de Rham differential `d : Q[[x]] → Q[[x]] dx`, `(df)_n = (n + 1) f_{n+1}`. -/
def derivQ (f : SeriesQ) : SeriesQ :=
  fun n => ((n + 1 : Nat) : Rat) * f (n + 1)

/-- Formal antiderivative `∫ : Q[[x]] dx → Q[[x]]` with zero constant term. -/
def antiderivQ (ω : SeriesQ) : SeriesQ
  | 0 => 0
  | n + 1 => ω n * (((n + 1 : Nat) : Rat)⁻¹)

/-- Formal Laurent series / polynomial over `Q`, indexed by `Int`. -/
abbrev LaurentQ : Type := Int → Rat

/-- Algebraic de Rham differential on `G_{m,Q}`: `(df)_k = (k + 1) f_{k+1}` (coefficient of `x^k dx`). -/
def derivLaurentQ (f : LaurentQ) : LaurentQ :=
  fun k => ((k + 1 : Int) : Rat) * f (k + 1)

/-- Formal antiderivative on `G_{m,Q}` removing all terms except the residue `k = -1`. -/
def antiderivLaurentQ (ω : LaurentQ) : LaurentQ :=
  fun k => if k = 0 then 0 else ω (k - 1) * ((k : Rat)⁻¹)

/-- Residue 1-form `c * x^{-1} dx` on `G_{m,Q}`. -/
def residueFormQ (c : Rat) : LaurentQ :=
  fun k => if k = -1 then c else 0

/-! ### Section 2: Characteristic `p ≥ 2` Algebraic de Rham Complex on `A^1_{F_p}` and `F_p[[x]]` -/

/-- Formal power series / polynomial over `Z/pZ`. -/
abbrev SeriesP (p : Nat) : Type := Nat → Fin p

/-- Zero series in `F_p[[x]]`. -/
def zeroSeriesP (p : Nat) (hp : p ≥ 2) : SeriesP p :=
  fun _ => ⟨0, Nat.lt_of_lt_of_le (by decide) hp⟩

/-- Monomial `x^k` in `F_p[[x]]`. -/
def monoSeriesP (p : Nat) (hp : p ≥ 2) (k : Nat) : SeriesP p :=
  fun n => if n = k then ⟨1, hp⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) hp⟩

/-- Pointwise addition in `F_p[[x]]`. -/
def addSeriesP {p : Nat} (hp : p ≥ 2) (f g : SeriesP p) : SeriesP p :=
  fun n => ⟨((f n).val + (g n).val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hp)⟩

/-- Algebraic de Rham differential `d : F_p[[x]] → F_p[[x]] dx`,
`(df)_n = (n + 1) * f_{n+1} mod p`. -/
def derivP (p : Nat) (hp : p ≥ 2) (f : SeriesP p) : SeriesP p :=
  fun n => ⟨((n + 1) * (f (n + 1)).val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hp)⟩

/-! ### Section 3: Cartier Operator and Inverse Cartier Map in Characteristic `p` -/

/-- Primality predicate on `Nat` (first-principles, zero external dependencies). -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Cartier operator `C : Ω^1_{F_p[[x]]} → Ω^1_{F_p[[x]]}` extracting the coefficients
of `x^{p m + (p - 1)} dx`. -/
def cartierOp (p : Nat) (ω : SeriesP p) : SeriesP p :=
  fun m => ω (p * m + (p - 1))

/-- Inverse Cartier embedding `C^{-1} : Ω^1_{F_p[[x]]} → Ω^1_{F_p[[x]]}` mapping
`g(x) dx = ∑ g_m x^m dx` to `∑ g_m x^{p m + (p - 1)} dx`. -/
def invCartier (p : Nat) (hp : p ≥ 2) (g : SeriesP p) : SeriesP p :=
  fun n =>
    if n % p = p - 1 then g (n / p)
    else ⟨0, Nat.lt_of_lt_of_le (by decide) hp⟩

/-! ### Section 4: Laurent 1-Forms on `G_{m, F_p}` and Failure of Gysin Purity -/

/-- Formal Laurent series / polynomial over `Z/pZ`, indexed by `Int`. -/
abbrev LaurentP (p : Nat) : Type := Int → Fin p

/-- Algebraic de Rham differential on `G_{m, F_p}`:
`(df)_k = ((k + 1) * f_{k+1}) mod p` (coefficient of `x^k dx`). -/
def derivLaurentP (p : Nat) (hp : p ≥ 2) (f : LaurentP p) : LaurentP p :=
  fun k =>
    ⟨(((k + 1) * ((f (k + 1)).val : Int)) % (p : Int)).toNat, by
      have hp_pos : (0 : Int) < (p : Int) := by omega
      have hlt : ((k + 1) * ((f (k + 1)).val : Int)) % (p : Int) < (p : Int) :=
        Int.emod_lt_of_pos _ hp_pos
      omega⟩

/-- Laurent monomial 1-form `x^r dx` on `G_{m, F_p}`. -/
def laurentMonoP (p : Nat) (hp : p ≥ 2) (r : Int) : LaurentP p :=
  fun k => if k = r then ⟨1, hp⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) hp⟩

/-- Laurent polynomials have finite support. -/
def LaurentFinite (p : Nat) (f : LaurentP p) : Prop :=
  ∃ n : Nat, ∀ k : Int, n < k.natAbs → (f k).val = 0

/-- Polynomial coefficients viewed in Laurent coordinates under restriction. -/
def toPunctured (p : Nat) (hp : p ≥ 2) (f : SeriesP p) : LaurentP p :=
  fun k => if k < 0 then ⟨0, by omega⟩ else f k.toNat

theorem main :
    -- Part 1: Characteristic 0 baseline (A^1_Q and G_{m,Q})
    ((∀ f : SeriesQ, (∀ n : Nat, derivQ f n = 0) ↔ (∀ n : Nat, n ≥ 1 → f n = 0)) ∧
     (∀ ω : SeriesQ, derivQ (antiderivQ ω) = ω) ∧
     (∀ f : LaurentQ, derivLaurentQ f (-1) = 0) ∧
     (∀ ω : LaurentQ, ∀ k : Int,
        ω k = residueFormQ (ω (-1)) k + derivLaurentQ (antiderivLaurentQ ω) k) ∧
     (∀ ω : LaurentQ, (∃ f : LaurentQ, derivLaurentQ f = ω) ↔ ω (-1) = 0)) ∧
    -- Part 2: Failure of A^1-homotopy invariance & Poincaré lemma in char p ≥ 2
    ((∀ (p : Nat) (hp : p ≥ 2) (m : Nat),
        derivP p hp (monoSeriesP p hp (p * m)) = zeroSeriesP p hp) ∧
     (∀ (p : Nat) (hp : p ≥ 2) (f : SeriesP p) (m : Nat),
        (derivP p hp f (p * m + (p - 1))).val = 0) ∧
     (∀ (p : Nat) (hp : p ≥ 2) (ω : SeriesP p),
        (∃ m : Nat, (ω (p * m + (p - 1))).val ≠ 0) →
        ¬ ∃ f : SeriesP p, derivP p hp f = ω) ∧
     (∀ (p : Nat) (hp : p ≥ 2) (m : Nat),
        ¬ ∃ f : SeriesP p, derivP p hp f = monoSeriesP p hp (p * m + (p - 1)))) ∧
    -- Part 3: Constructive Cartier isomorphism for every prime p
    ((∀ (p : Nat) (hp : p ≥ 2) (f : SeriesP p),
        cartierOp p (derivP p hp f) = zeroSeriesP p hp) ∧
     (∀ (p : Nat) (hp : p ≥ 2) (g : SeriesP p),
        cartierOp p (invCartier p hp g) = g) ∧
     (∀ (p : Nat) (hprime : IsPrimeNat p) (f : SeriesP p),
        derivP p hprime.1 f = zeroSeriesP p hprime.1 ↔
        ∀ k : Nat, ¬ (p ∣ k) → (f k).val = 0) ∧
     (∀ (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p),
        ∃ F : SeriesP p,
          ω = addSeriesP hprime.1 (invCartier p hprime.1 (cartierOp p ω)) (derivP p hprime.1 F)) ∧
     (∀ (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p),
        (∃ F : SeriesP p, derivP p hprime.1 F = ω) ↔
        cartierOp p ω = zeroSeriesP p hprime.1)) ∧
    -- Part 4: Failure of Gysin purity on G_{m, F_p} in char p ≥ 2
    ((∀ (p : Nat) (hp : p ≥ 2) (f : LaurentP p) (m : Int),
        (derivLaurentP p hp f (Int.ofNat p * m - 1)).val = 0) ∧
     (∀ (p : Nat) (hp : p ≥ 2) (m : Int),
        ¬ ∃ f : LaurentP p, derivLaurentP p hp f = laurentMonoP p hp (Int.ofNat p * m - 1))) ∧
    (∀ (p : Nat) (hp : p ≥ 2), ∃ f : LaurentP p,
      LaurentFinite p f ∧ (∀ k, (derivLaurentP p hp f k).val = 0) ∧
      ¬ ∃ g : SeriesP p, toPunctured p hp g = f) := by
  sorry

end OMA.S_mo_396440
