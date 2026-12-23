import Mathlib.ModelTheory.Satisfiability

/-!
# Independence and Truth in Peano Arithmetic (mo-456653)

Formalizes the characterization of predicates `P(x)` definable in first-order Peano Arithmetic
(`PA`) for which independence of the universal sentence `∀ x, P(x)` from `PA` implies its truth
in the standard model `ℕ`:

1. Soundness of `PA` in the standard model `ℕ`.
2. Exact pointwise characterization: for any predicate `P(x)`, independence of `∀ x, P(x)` from
   `PA` implies `ℕ ⊨ ∀ x, P(x)` if and only if falsity of `∀ x, P(x)` in `ℕ` implies its
   refutability in `PA`.
3. `Σ₁`-completeness of `PA`: every true `Σ₁` sentence is a logical consequence of `PA`.
4. Full `Π₁` sufficiency (generalizing recursive/`Δ₀` predicates): for every `Π₁` predicate
   `P(x)`, any standard counterexample `n` yields `PA ⊨ ¬ P([n])`, and independence of
   `∀ x, P(x)` from `PA` implies `ℕ ⊨ ∀ x, P(x)`.
5. Sharpness at `Σ₁`: every `Π₁` sentence independent of `PA` yields a `Σ₁` predicate `P(x)`
   whose universal closure `∀ x, P(x)` is independent of `PA` yet false in `ℕ`.
-/

namespace OMA.S_mo_456653

open FirstOrder Language

/-- The first-order language of Peano Arithmetic with constants `0`, `1`, binary functions `+`, `*`,
and binary relation `<`. -/
def arithLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | 2 => Bool
    | _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The standard `arithLang`-structure on `ℕ`. -/
instance arithNatStructure : arithLang.Structure ℕ where
  funMap := @fun n f v =>
    match n, f with
    | 0, false => 0
    | 0, true => 1
    | 2, false => v 0 + v 1
    | 2, true => v 0 * v 1
    | 1, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := @fun n r v =>
    match n, r with
    | 2, () => v 0 < v 1
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r

/-- The constant term `0`. -/
def zeroTerm {α : Type*} : arithLang.Term α :=
  Term.func (l := 0) false Fin.elim0

/-- The constant term `1`. -/
def oneTerm {α : Type*} : arithLang.Term α :=
  Term.func (l := 0) true Fin.elim0

/-- The addition term `t₁ + t₂`. -/
def addTerm {α : Type*} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func (l := 2) false ![t₁, t₂]

/-- The multiplication term `t₁ * t₂`. -/
def mulTerm {α : Type*} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func (l := 2) true ![t₁, t₂]

/-- The atomic strict-order formula `t₁ < t₂`. -/
def ltFormula {α : Type*} {n : ℕ} (t₁ t₂ : arithLang.Term (α ⊕ Fin n)) :
    arithLang.BoundedFormula α n :=
  BoundedFormula.rel (l := 2) () ![t₁, t₂]

/-- The standard numeral term `[n]` defined by `[0] = 0` and `[n + 1] = [n] + 1`. -/
def numeral {α : Type*} : ℕ → arithLang.Term α
  | 0 => zeroTerm
  | n + 1 => addTerm (numeral n) oneTerm

/-- Instantiation `P([n])` of a unary predicate `P(x)` at the numeral `[n]`. -/
def instNumeral (P : arithLang.BoundedFormula Empty 1) (n : ℕ) : arithLang.Sentence :=
  BoundedFormula.all
    (BoundedFormula.imp (BoundedFormula.equal (Term.var (Sum.inr 0)) (numeral n)) P)

/-- The first-order induction axiom for a formula `φ(y₁, ..., yₙ, x)`. -/
def inductionAxiom {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.Sentence :=
  BoundedFormula.alls
    (BoundedFormula.imp
      (BoundedFormula.all
          (BoundedFormula.imp
            (BoundedFormula.equal (Term.var (Sum.inr (Fin.last n))) zeroTerm) φ) ⊓
        BoundedFormula.all
          (BoundedFormula.imp φ
            (BoundedFormula.all
              (BoundedFormula.imp
                (BoundedFormula.equal
                  (Term.var (Sum.inr (Fin.last (n + 1))))
                  (addTerm (Term.var (Sum.inr (Fin.castSucc (Fin.last n)))) oneTerm))
                (φ.liftAt 1 n)))))
      (BoundedFormula.all φ))

/-- First-order Peano Arithmetic `PA` in `arithLang`: arithmetic and order axioms together with
the full first-order induction schema. -/
def PA : arithLang.Theory :=
  { -- ∀ x, x + 0 = x
    BoundedFormula.all
      (BoundedFormula.equal (addTerm (Term.var (Sum.inr 0)) zeroTerm) (Term.var (Sum.inr 0))),
    -- ∀ x y, x + (y + 1) = (x + y) + 1
    BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (addTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) oneTerm))),
    -- ∀ x, x * 0 = 0
    BoundedFormula.all
      (BoundedFormula.equal (mulTerm (Term.var (Sum.inr 0)) zeroTerm) zeroTerm),
    -- ∀ x y, x * (y + 1) = x * y + x
    BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (mulTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
          (Term.var (Sum.inr 0))))),
    -- ∀ x, ¬ (x < 0)
    BoundedFormula.all (ltFormula (Term.var (Sum.inr 0)) zeroTerm).not,
    -- ∀ x y, x < y + 1 ↔ x < y ∨ x = y
    BoundedFormula.all (BoundedFormula.all
      ((ltFormula (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm)).iff
        (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
          BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))),
    -- ∀ x, ¬ (x < x)
    BoundedFormula.all (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).not } ∪
  { s | ∃ (n : ℕ) (φ : arithLang.BoundedFormula Empty (n + 1)), s = inductionAxiom φ }

/-- Bounded universal quantifier `∀ x < t, φ`. -/
def bdAll {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.BoundedFormula Empty n :=
  BoundedFormula.all
    (BoundedFormula.imp (ltFormula (Term.var (Sum.inr (Fin.last n))) (t.liftAt 1 n)) φ)

/-- Bounded existential quantifier `∃ x < t, φ`. -/
def bdEx {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.BoundedFormula Empty n :=
  BoundedFormula.ex
    (ltFormula (Term.var (Sum.inr (Fin.last n))) (t.liftAt 1 n) ⊓ φ)

/-- Syntactic `Δ₀` (bounded-quantifier) formulas in `arithLang`. -/
inductive IsDelta0 : ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
  | falsum {n} : IsDelta0 (BoundedFormula.falsum : arithLang.BoundedFormula Empty n)
  | equal {n} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
      IsDelta0 (BoundedFormula.equal t₁ t₂)
  | lt {n} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
      IsDelta0 (ltFormula t₁ t₂)
  | imp {n} {φ ψ : arithLang.BoundedFormula Empty n} :
      IsDelta0 φ → IsDelta0 ψ → IsDelta0 (BoundedFormula.imp φ ψ)
  | bdAll {n} (t : arithLang.Term (Empty ⊕ Fin n))
      {φ : arithLang.BoundedFormula Empty (n + 1)} :
      IsDelta0 φ → IsDelta0 (bdAll t φ)
  | bdEx {n} (t : arithLang.Term (Empty ⊕ Fin n))
      {φ : arithLang.BoundedFormula Empty (n + 1)} :
      IsDelta0 φ → IsDelta0 (bdEx t φ)

mutual
  /-- Syntactic `Σ₁` formulas in `arithLang`. -/
  inductive IsSigma1 : ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
    | of_delta0 {n} {φ : arithLang.BoundedFormula Empty n} : IsDelta0 φ → IsSigma1 φ
    | inf {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ ⊓ ψ)
    | sup {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ ⊔ ψ)
    | not_pi1 {n} {φ : arithLang.BoundedFormula Empty n} : IsPi1 φ → IsSigma1 φ.not
    | imp {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPi1 φ → IsSigma1 ψ → IsSigma1 (BoundedFormula.imp φ ψ)
    | bdAll {n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigma1 φ → IsSigma1 (bdAll t φ)
    | bdEx {n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigma1 φ → IsSigma1 (bdEx t φ)
    | ex {n} {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigma1 φ → IsSigma1 φ.ex

  /-- Syntactic `Π₁` formulas in `arithLang`. -/
  inductive IsPi1 : ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
    | of_delta0 {n} {φ : arithLang.BoundedFormula Empty n} : IsDelta0 φ → IsPi1 φ
    | inf {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPi1 φ → IsPi1 ψ → IsPi1 (φ ⊓ ψ)
    | sup {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPi1 φ → IsPi1 ψ → IsPi1 (φ ⊔ ψ)
    | not_sigma1 {n} {φ : arithLang.BoundedFormula Empty n} : IsSigma1 φ → IsPi1 φ.not
    | imp {n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigma1 φ → IsPi1 ψ → IsPi1 (BoundedFormula.imp φ ψ)
    | bdAll {n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPi1 φ → IsPi1 (bdAll t φ)
    | bdEx {n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPi1 φ → IsPi1 (bdEx t φ)
    | all {n} {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPi1 φ → IsPi1 (BoundedFormula.all φ)
end

/-- Independence of a sentence `θ` from a theory `T`: neither `θ` nor `¬ θ` is a logical
consequence of `T`. -/
def Indep (T : arithLang.Theory) (θ : arithLang.Sentence) : Prop :=
  ¬ (T ⊨ᵇ θ) ∧ ¬ (T ⊨ᵇ θ.not)

/-- Complete characterization of predicates `P(x)` in `PA` for which independence of `∀ x, P(x)`
implies truth in `ℕ`: soundness of `PA`, exact pointwise equivalence, `Σ₁`-completeness, full
`Π₁` sufficiency with numeral refutability, and sharpness at `Σ₁`. -/
theorem main :
    (ℕ ⊨ PA) ∧
    (∀ P : arithLang.BoundedFormula Empty 1,
      (Indep PA (BoundedFormula.all P) → (ℕ ⊨ BoundedFormula.all P)) ↔
      (¬ (ℕ ⊨ BoundedFormula.all P) → PA ⊨ᵇ (BoundedFormula.all P).not)) ∧
    (∀ σ : arithLang.Sentence, IsSigma1 σ → (ℕ ⊨ σ) → PA ⊨ᵇ σ) ∧
    (∀ P : arithLang.BoundedFormula Empty 1, IsPi1 P →
      (∀ n : ℕ, ¬ (ℕ ⊨ instNumeral P n) → PA ⊨ᵇ (instNumeral P n).not) ∧
      (Indep PA (BoundedFormula.all P) → (ℕ ⊨ BoundedFormula.all P))) ∧
    (∀ σ : arithLang.Sentence, IsPi1 σ → Indep PA σ →
      ∃ P : arithLang.BoundedFormula Empty 1,
        IsSigma1 P ∧ Indep PA (BoundedFormula.all P) ∧ ¬ (ℕ ⊨ BoundedFormula.all P)) := by
  sorry

end OMA.S_mo_456653
