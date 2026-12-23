import Mathlib.Computability.PartrecCode

/-!
# MO-389132: McCarty's Constructive Proof of Tennenbaum's Theorem

We formalize Charles McCarty's constructive proof of Tennenbaum's theorem for Heyting
Arithmetic (HA) from first principles:
1. First-order syntax (`ArithTerm`, `ArithFormula`), Tarski satisfaction (`ArithStruct.Sat`),
   and models of Heyting Arithmetic (`HAModel`) with the full first-order induction schema.
2. Any nonstandard element `a` of an `HAModel` exceeds every standard numeral `numeral n`.
3. Double-negation bounded excluded middle holds in every `HAModel` for every first-order
   formula `φ`: `¬¬ ∀ y < x, φ(y) ∨ ¬ φ(y)`.
4. Using Mathlib's `Nat.Partrec.Code`, the sets `insepA` and `insepB` of codes evaluating
   on themselves to `0` and `1` are disjoint and computably inseparable.
5. `Σ₁` upward persistence: every `Σ₁` formula true in the standard model `ℕ` holds at the
   corresponding numerals in every `HAModel`.
6. Under constructive Church's Thesis (`CT₀`), every element of any `HAModel` (for which
   `insepA, insepB` are `Σ₁`-represented as disjoint sets) is not-not standard; adding
   Markov's Principle (`MP`) yields categoricity of `HA`, with `numeral : ℕ → M.carrier`
   a bijective structure isomorphism.
-/

namespace OMA.S_mo_389132

/-- First-order terms in the language of arithmetic `{0, S, +, *}`. -/
inductive ArithTerm : Type where
  | var : ℕ → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- First-order formulas in the language of Heyting Arithmetic. -/
inductive ArithFormula : Type where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | bot : ArithFormula
  | imp : ArithFormula → ArithFormula → ArithFormula
  | and : ArithFormula → ArithFormula → ArithFormula
  | or : ArithFormula → ArithFormula → ArithFormula
  | all : ℕ → ArithFormula → ArithFormula
  | ex : ℕ → ArithFormula → ArithFormula

/-- Environment update at variable index `v`. -/
def updateEnv {α : Type} (ρ : ℕ → α) (v : ℕ) (x : α) : ℕ → α :=
  fun k => if k = v then x else ρ k

/-- An arithmetic structure interpreting `{0, S, +, *}`. -/
structure ArithStruct where
  carrier : Type
  zero : carrier
  succ : carrier → carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier

/-- Evaluation of a first-order arithmetic term in `S` under environment `ρ`. -/
def ArithStruct.evalTerm (S : ArithStruct) (ρ : ℕ → S.carrier) : ArithTerm → S.carrier
  | .var k => ρ k
  | .zero => S.zero
  | .succ t => S.succ (S.evalTerm ρ t)
  | .add t₁ t₂ => S.add (S.evalTerm ρ t₁) (S.evalTerm ρ t₂)
  | .mul t₁ t₂ => S.mul (S.evalTerm ρ t₁) (S.evalTerm ρ t₂)

/-- Intuitionistic Tarski satisfaction of a first-order formula in `S`. -/
def ArithStruct.Sat (S : ArithStruct) : (ℕ → S.carrier) → ArithFormula → Prop
  | ρ, .eq t₁ t₂ => S.evalTerm ρ t₁ = S.evalTerm ρ t₂
  | _, .bot => False
  | ρ, .imp φ ψ => S.Sat ρ φ → S.Sat ρ ψ
  | ρ, .and φ ψ => S.Sat ρ φ ∧ S.Sat ρ ψ
  | ρ, .or φ ψ => S.Sat ρ φ ∨ S.Sat ρ ψ
  | ρ, .all v φ => ∀ x : S.carrier, S.Sat (updateEnv ρ v x) φ
  | ρ, .ex v φ => ∃ x : S.carrier, S.Sat (updateEnv ρ v x) φ

/-- Canonical numeral embedding `ℕ → S.carrier`. -/
def ArithStruct.numeral (S : ArithStruct) : ℕ → S.carrier
  | 0 => S.zero
  | n + 1 => S.succ (S.numeral n)

/-- An element of `S` is standard if it is the image of some natural number numeral. -/
def ArithStruct.isStd (S : ArithStruct) (a : S.carrier) : Prop :=
  ∃ n : ℕ, S.numeral n = a

/-- Strict order `a < b` defined existentially as `∃ z, a + S z = b`. -/
def ArithStruct.lt (S : ArithStruct) (a b : S.carrier) : Prop :=
  ∃ z : S.carrier, S.add a (S.succ z) = b

/-- The standard arithmetic structure on `ℕ`. -/
def stdStruct : ArithStruct where
  carrier := ℕ
  zero := 0
  succ := Nat.succ
  add := (· + ·)
  mul := (· * ·)

/-- A first-order model of Heyting Arithmetic (HA): Peano axioms plus first-order induction
for all `ArithFormula`. -/
structure HAModel extends ArithStruct where
  succ_ne_zero : ∀ x : carrier, succ x ≠ zero
  succ_inj : ∀ x y : carrier, succ x = succ y → x = y
  add_zero : ∀ x : carrier, add x zero = x
  add_succ : ∀ x y : carrier, add x (succ y) = succ (add x y)
  mul_zero : ∀ x : carrier, mul x zero = zero
  mul_succ : ∀ x y : carrier, mul x (succ y) = add (mul x y) x
  ind : ∀ (φ : ArithFormula) (v : ℕ) (ρ : ℕ → carrier),
    toArithStruct.Sat (updateEnv ρ v zero) φ →
    (∀ x : carrier, toArithStruct.Sat (updateEnv ρ v x) φ →
      toArithStruct.Sat (updateEnv ρ v (succ x)) φ) →
    ∀ x : carrier, toArithStruct.Sat (updateEnv ρ v x) φ

/-- Predicate asserting that variable index `z` does not appear in term `t`. -/
def termAvoids (z : ℕ) : ArithTerm → Prop
  | .var k => k ≠ z
  | .zero => True
  | .succ t => termAvoids z t
  | .add t₁ t₂ => termAvoids z t₁ ∧ termAvoids z t₂
  | .mul t₁ t₂ => termAvoids z t₁ ∧ termAvoids z t₂

/-- Syntactic class of bounded (`Δ₀`) arithmetic formulas. -/
inductive IsDelta0 : ArithFormula → Prop where
  | eq (t₁ t₂ : ArithTerm) : IsDelta0 (.eq t₁ t₂)
  | bot : IsDelta0 .bot
  | imp {φ ψ : ArithFormula} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.imp φ ψ)
  | and {φ ψ : ArithFormula} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.and φ ψ)
  | or {φ ψ : ArithFormula} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.or φ ψ)
  | ball {v z : ℕ} {t : ArithTerm} {φ : ArithFormula} :
      v ≠ z → termAvoids z t → termAvoids v t → IsDelta0 φ →
      IsDelta0 (.all v (.imp (.ex z (.eq (.add (.var v) (.succ (.var z))) t)) φ))
  | bex {v z : ℕ} {t : ArithTerm} {φ : ArithFormula} :
      v ≠ z → termAvoids z t → termAvoids v t → IsDelta0 φ →
      IsDelta0 (.ex v (.and (.ex z (.eq (.add (.var v) (.succ (.var z))) t)) φ))

/-- Syntactic class of `Σ₁` arithmetic formulas. -/
inductive IsSigma1 : ArithFormula → Prop where
  | delta0 {φ : ArithFormula} : IsDelta0 φ → IsSigma1 φ
  | and {φ ψ : ArithFormula} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (.and φ ψ)
  | or {φ ψ : ArithFormula} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (.or φ ψ)
  | ex (v : ℕ) {φ : ArithFormula} : IsSigma1 φ → IsSigma1 (.ex v φ)

/-- Constructive Church's Thesis (`CT₀`) for total Boolean relations on `ℕ`. -/
def ChurchThesis0 : Prop :=
  ∀ (R : ℕ → Bool → Prop), (∀ n : ℕ, ∃ b : Bool, R n b) →
    ∃ f : ℕ → Bool, Computable f ∧ ∀ n : ℕ, R n (f n)

/-- Markov's Principle (`MP`) for decidable predicates on `ℕ`. -/
def MarkovPrinciple : Prop :=
  ∀ (P : ℕ → Prop), (∀ n : ℕ, P n ∨ ¬ P n) → ¬¬ (∃ n : ℕ, P n) → ∃ n : ℕ, P n

/-- Standard r.e. set `A` of partial recursive codes evaluating to `0` on their own index. -/
def insepA (n : ℕ) : Prop :=
  (Nat.Partrec.Code.ofNatCode n).eval n = Part.some 0

/-- Standard r.e. set `B` of partial recursive codes evaluating to `1` on their own index. -/
def insepB (n : ℕ) : Prop :=
  (Nat.Partrec.Code.ofNatCode n).eval n = Part.some 1

/-- McCarty's constructive proof of Tennenbaum's theorem and categoricity of Heyting
Arithmetic under `CT₀` and `MP`. -/
theorem main :
    (∀ (M : HAModel) (a : M.carrier),
      ¬ M.toArithStruct.isStd a → ∀ n : ℕ, M.toArithStruct.lt (M.toArithStruct.numeral n) a) ∧
    (∀ (M : HAModel) (φ : ArithFormula) (v : ℕ) (ρ : ℕ → M.carrier) (x : M.carrier),
      ¬¬ (∀ y : M.carrier, M.toArithStruct.lt y x →
        M.toArithStruct.Sat (updateEnv ρ v y) φ ∨ ¬ M.toArithStruct.Sat (updateEnv ρ v y) φ)) ∧
    ((∀ n : ℕ, ¬ (insepA n ∧ insepB n)) ∧
      ¬ ∃ f : ℕ → Bool, Computable f ∧
        (∀ n : ℕ, insepA n → f n = true) ∧ (∀ n : ℕ, insepB n → f n = false)) ∧
    (∀ (M : HAModel) (φ : ArithFormula) (ρ : ℕ → ℕ),
      IsSigma1 φ → stdStruct.Sat ρ φ →
      M.toArithStruct.Sat (fun k => M.toArithStruct.numeral (ρ k)) φ) ∧
    (ChurchThesis0 →
      ∀ (M : HAModel) (α β : ArithFormula),
        IsSigma1 α → IsSigma1 β →
        (∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) α ↔ insepA n) →
        (∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) β ↔ insepB n) →
        (∀ x : M.carrier,
          ¬ (M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) α ∧
             M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) β)) →
        ∀ a : M.carrier, ¬¬ M.toArithStruct.isStd a) ∧
    (ChurchThesis0 → MarkovPrinciple →
      ∀ (M : HAModel) (α β : ArithFormula),
        IsSigma1 α → IsSigma1 β →
        (∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) α ↔ insepA n) →
        (∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) β ↔ insepB n) →
        (∀ x : M.carrier,
          ¬ (M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) α ∧
             M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) β)) →
        Function.Bijective M.toArithStruct.numeral ∧
        M.toArithStruct.numeral 0 = M.zero ∧
        (∀ n : ℕ, M.toArithStruct.numeral (n + 1) = M.succ (M.toArithStruct.numeral n)) ∧
        (∀ m n : ℕ, M.toArithStruct.numeral (m + n) =
          M.add (M.toArithStruct.numeral m) (M.toArithStruct.numeral n)) ∧
        (∀ m n : ℕ, M.toArithStruct.numeral (m * n) =
          M.mul (M.toArithStruct.numeral m) (M.toArithStruct.numeral n))) := by
  sorry

end OMA.S_mo_389132
