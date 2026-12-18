import Mathlib.Init

/-!
# Paris-Wilkie Propositional Translation and Bounded Hilbert Provability (mo-259449)

Formalizes the bounded arithmetic language `ℒ' = {+, ·, 0, S, =, <, |·|, #, R}` with a
`k`-ary relation symbol `R`, the exact Paris-Wilkie propositional translation `⟨φ(n̄)⟩`,
and a Hilbert-style propositional proof system with explicit proof-size bounds:

1. **Semantic preservation of the Paris-Wilkie translation**: for every bounded formula
   `φ` in `ℒ'`, environment `env`, and `k`-ary oracle `R`,
   `evalProp R (pwTrans env φ) = evalBForm R env φ`.
2. **Soundness and reflection of Hilbert proofs**: every Hilbert-provable propositional
   formula is a tautology; hence bounded Hilbert provability of `⟨φ(n̄)⟩` implies
   `φ(n̄)` holds in `(ℕ, R)` for all `R`.
3. **Exact structural size bound and short Hilbert proofs for `R`-free sentences**:
   every true `R`-free bounded sentence `φ` has a concrete Hilbert proof of
   `pwTrans env φ` of size at most `16 * propSize (pwTrans env φ) + 1`.
4. **Equivalence of truth and bounded Hilbert provability for `R`-free sentences**:
   for `R`-free `φ`, `evalBForm R env φ = true` iff `pwTrans env φ` is Hilbert-provable
   within size `16 * propSize (pwTrans env φ) + 1`.
5. **Oracle separation for `R`-formulas**: explicit linear-size Hilbert proofs for
   `∀ x < n, R(x) → R(x)` and unprovability of `∀ x < n, R(x)` for all `n ≥ 1`.
-/

namespace OMA.S_mo_259449

/-- Buss bit-length function `|n|`: `0` for `0`, and `⌊log₂ n⌋ + 1` for `n > 0`. -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.log2 (n + 1) + 1

/-- Buss smash function `x # y = 2 ^ (|x| * |y|)`. -/
def smash (x y : Nat) : Nat :=
  2 ^ (bitLen x * bitLen y)

/-- Terms of Buss's bounded arithmetic language `ℒ' = {+, ·, 0, S, |·|, #}`. -/
inductive Term : Type where
  | var : Nat → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | len : Term → Term
  | smash : Term → Term → Term

/-- Standard evaluation of `ℒ'`-terms in `ℕ`. -/
def evalTerm (env : Nat → Nat) : Term → Nat
  | .var i => env i
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .add s t => evalTerm env s + evalTerm env t
  | .mul s t => evalTerm env s * evalTerm env t
  | .len t => bitLen (evalTerm env t)
  | .smash s t => OMA.S_mo_259449.smash (evalTerm env s) (evalTerm env t)

/-- Bounded formulas (`Σ_0^b` / `Δ_0`) in `ℒ'` with a `k`-ary relation symbol `R`. -/
inductive BForm (k : Nat) : Type where
  | eq : Term → Term → BForm k
  | lt : Term → Term → BForm k
  | rel : (Fin k → Term) → BForm k
  | and : BForm k → BForm k → BForm k
  | or : BForm k → BForm k → BForm k
  | imp : BForm k → BForm k → BForm k
  | ball : Nat → Term → BForm k → BForm k
  | bex : Nat → Term → BForm k → BForm k

/-- Environment update `env[x ↦ v]`. -/
def updateEnv (env : Nat → Nat) (x v : Nat) : Nat → Nat :=
  fun y => if y = x then v else env y

/-- Bounded universal check over `0, 1, ..., n - 1`. -/
def boolAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => boolAll n f && f n

/-- Bounded existential check over `0, 1, ..., n - 1`. -/
def boolAny : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => boolAny n f || f n

/-- Standard satisfaction of bounded `ℒ'`-formulas in `(ℕ, R)`. -/
def evalBForm {k : Nat} (R : (Fin k → Nat) → Bool) (env : Nat → Nat) : BForm k → Bool
  | .eq s t => decide (evalTerm env s = evalTerm env t)
  | .lt s t => decide (evalTerm env s < evalTerm env t)
  | .rel args => R (fun i => evalTerm env (args i))
  | .and φ ψ => evalBForm R env φ && evalBForm R env ψ
  | .or φ ψ => evalBForm R env φ || evalBForm R env ψ
  | .imp φ ψ => (!evalBForm R env φ) || evalBForm R env ψ
  | .ball x b body => boolAll (evalTerm env b) (fun i => evalBForm R (updateEnv env x i) body)
  | .bex x b body => boolAny (evalTerm env b) (fun i => evalBForm R (updateEnv env x i) body)

/-- Predicate asserting a bounded formula does not mention the oracle relation `R`. -/
def IsRFree {k : Nat} : BForm k → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .rel _ => False
  | .and φ ψ => IsRFree φ ∧ IsRFree ψ
  | .or φ ψ => IsRFree φ ∧ IsRFree ψ
  | .imp φ ψ => IsRFree φ ∧ IsRFree ψ
  | .ball _ _ body => IsRFree body
  | .bex _ _ body => IsRFree body

/-- Propositional formulas over atomic variables `p_{n₁,...,n_k}`. -/
inductive PropForm (k : Nat) : Type where
  | top : PropForm k
  | bot : PropForm k
  | atom : (Fin k → Nat) → PropForm k
  | and : PropForm k → PropForm k → PropForm k
  | or : PropForm k → PropForm k → PropForm k
  | imp : PropForm k → PropForm k → PropForm k

/-- Truth evaluation of a propositional formula under assignment `R`. -/
def evalProp {k : Nat} (R : (Fin k → Nat) → Bool) : PropForm k → Bool
  | .top => true
  | .bot => false
  | .atom args => R args
  | .and φ ψ => evalProp R φ && evalProp R ψ
  | .or φ ψ => evalProp R φ || evalProp R ψ
  | .imp φ ψ => (!evalProp R φ) || evalProp R ψ

/-- Structural size of a propositional formula. -/
def propSize {k : Nat} : PropForm k → Nat
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .and φ ψ => propSize φ + propSize ψ + 1
  | .or φ ψ => propSize φ + propSize ψ + 1
  | .imp φ ψ => propSize φ + propSize ψ + 1

/-- Finite conjunction `⋀_{i < n} f(i)`. -/
def bigAnd {k : Nat} : Nat → (Nat → PropForm k) → PropForm k
  | 0, _ => .top
  | n + 1, f => .and (bigAnd n f) (f n)

/-- Finite disjunction `⋁_{i < n} f(i)`. -/
def bigOr {k : Nat} : Nat → (Nat → PropForm k) → PropForm k
  | 0, _ => .bot
  | n + 1, f => .or (bigOr n f) (f n)

/-- Exact Paris-Wilkie propositional translation `⟨φ(n̄)⟩`. -/
def pwTrans {k : Nat} (env : Nat → Nat) : BForm k → PropForm k
  | .eq s t => if evalTerm env s = evalTerm env t then .top else .bot
  | .lt s t => if evalTerm env s < evalTerm env t then .top else .bot
  | .rel args => .atom (fun i => evalTerm env (args i))
  | .and φ ψ => .and (pwTrans env φ) (pwTrans env ψ)
  | .or φ ψ => .or (pwTrans env φ) (pwTrans env ψ)
  | .imp φ ψ => .imp (pwTrans env φ) (pwTrans env ψ)
  | .ball x b body => bigAnd (evalTerm env b) (fun i => pwTrans (updateEnv env x i) body)
  | .bex x b body => bigOr (evalTerm env b) (fun i => pwTrans (updateEnv env x i) body)

/-- Standard Hilbert-style propositional proof system. -/
inductive HilbertProof {k : Nat} : PropForm k → Type where
  | axK (A B : PropForm k) : HilbertProof (.imp A (.imp B A))
  | axS (A B C : PropForm k) :
      HilbertProof (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | axTop : HilbertProof .top
  | axBot (A : PropForm k) : HilbertProof (.imp .bot A)
  | axAndI (A B : PropForm k) : HilbertProof (.imp A (.imp B (.and A B)))
  | axAndEL (A B : PropForm k) : HilbertProof (.imp (.and A B) A)
  | axAndER (A B : PropForm k) : HilbertProof (.imp (.and A B) B)
  | axOrIL (A B : PropForm k) : HilbertProof (.imp A (.or A B))
  | axOrIR (A B : PropForm k) : HilbertProof (.imp B (.or A B))
  | axOrE (A B C : PropForm k) :
      HilbertProof (.imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))
  | axDNE (A : PropForm k) :
      HilbertProof (.imp (.imp (.imp A .bot) .bot) A)
  | mp {A B : PropForm k} : HilbertProof (.imp A B) → HilbertProof A → HilbertProof B

/-- Size (number of inference nodes) of a Hilbert proof. -/
def proofSize {k : Nat} : {φ : PropForm k} → HilbertProof φ → Nat
  | _, .axK _ _ => 1
  | _, .axS _ _ _ => 1
  | _, .axTop => 1
  | _, .axBot _ => 1
  | _, .axAndI _ _ => 1
  | _, .axAndEL _ _ => 1
  | _, .axAndER _ _ => 1
  | _, .axOrIL _ _ => 1
  | _, .axOrIR _ _ => 1
  | _, .axOrE _ _ _ => 1
  | _, .axDNE _ => 1
  | _, .mp π1 π2 => proofSize π1 + proofSize π2 + 1

/-- Bounded Hilbert provability: existence of a Hilbert proof of size at most `B`. -/
def ProvableIn {k : Nat} (B : Nat) (φ : PropForm k) : Prop :=
  ∃ π : HilbertProof φ, proofSize π ≤ B

/-- Main theorem (mo-259449): Paris-Wilkie propositional translation semantics,
    Hilbert proof soundness, short-proof completeness for `R`-free bounded formulas,
    and oracle separation for `R`-formulas. -/
theorem main :
    -- (1) Exact semantic preservation of the Paris-Wilkie translation
    (∀ (k : Nat) (R : (Fin k → Nat) → Bool) (env : Nat → Nat) (φ : BForm k),
      evalProp R (pwTrans env φ) = evalBForm R env φ) ∧
    -- (2) Soundness of Hilbert proofs and reflection for Paris-Wilkie translations
    (∀ (k : Nat) (φ : PropForm k),
      (∃ B : Nat, ProvableIn B φ) → ∀ R : (Fin k → Nat) → Bool, evalProp R φ = true) ∧
    (∀ (k : Nat) (env : Nat → Nat) (φ : BForm k),
      (∃ B : Nat, ProvableIn B (pwTrans env φ)) →
      ∀ R : (Fin k → Nat) → Bool, evalBForm R env φ = true) ∧
    -- (3) Equivalence of truth and bounded Hilbert provability for R-free bounded formulas
    (∀ (k : Nat) (R : (Fin k → Nat) → Bool) (env : Nat → Nat) (φ : BForm k),
      IsRFree φ →
      (evalBForm R env φ = true ↔
        ProvableIn (16 * propSize (pwTrans env φ) + 1) (pwTrans env φ))) ∧
    -- (4) Oracle separation: linear-size proofs for `∀ x < n, R(x) → R(x)` vs unprovability
    --     of `∀ x < n, R(x)` for all `n ≥ 1`
    (∀ (env : Nat → Nat),
      let φTaut : BForm 1 :=
        .ball 0 (.var 1) (.imp (.rel (fun _ => .var 0)) (.rel (fun _ => .var 0)))
      let φNon : BForm 1 :=
        .ball 0 (.var 1) (.rel (fun _ => .var 0))
      ProvableIn (8 * env 1 + 1) (pwTrans env φTaut) ∧
      (1 ≤ env 1 → ¬ ∃ B : Nat, ProvableIn B (pwTrans env φNon))) := by
  sorry

end OMA.S_mo_259449
