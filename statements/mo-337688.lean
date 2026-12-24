import Mathlib.Init

/-!
# Higher-Order Arithmetic Consistency via Truth Definitions (mo-337688)

Formalizes the finite-order arithmetic hierarchy `Z_i` (`i = 0` first-order arithmetic PA,
`i = 1` second-order arithmetic `Z_1`, `i = 2` third-order arithmetic `Z_2`, and generally
`(i + 1)`-st order arithmetic `Z_i`) in a full classical Hilbert calculus with Peano axioms,
the full induction schema, and full comprehension at every higher order `1 ≤ k ≤ i`, together
with proof length `proofLen` and Buss's bounded consistency predicate `Con i x`:

1. **Reflection / soundness of `Z_i` via the `(i + 1)`-st order truth definition `SatNeg`**:
   using a double-negation Tarskian satisfaction predicate `SatNeg` living at order `i + 1`
   (quantifying over `Obj k` for `k ≤ i`), every theorem derivable in classical `Z_i` is true
   in the standard higher-order model `Obj`.
2. **Buss's consistency theorem for every `Z_i`, and in particular `Z_2 ⊢ ∀ x, Con_{Z_1}(x)`**:
   for every order `i` and every proof-length bound `x`, no `Z_i`-proof of `⊥` has length `≤ x`
   (`Con i x`), and `Z_i` is globally consistent (`Proof i .bot → False`). In particular, for
   second-order arithmetic `Z_1` (`i = 1`), the third-order truth definition yields both
   `∀ x, Con 1 x` and full consistency of `Z_1`.
3. **Cantor domain separation across orders**: for every `i`, there is no surjection from
   `Obj i` onto `Obj (i + 1) = (Obj i → Prop)` (in particular, no surjection from `ℕ` onto
   `𝒫(ℕ)` or from `𝒫(ℕ)` onto `𝒫(𝒫(ℕ))`), explaining why fixing the first-order domain to `ℕ`
   prevents `Z_1` from absorbing `Z_2`'s higher-order quantification.
4. **Tarski undefinability of truth**: no truth predicate `T : α → Prop` can satisfy the
   diagonal fixed-point schema for all predicates `P : α → Prop`, reconciling `Z_{i+1} ⊢ Con(Z_i)`
   (via an external truth definition for `Z_i`) with Gödel's second incompleteness theorem
   `¬(Z_i ⊢ Con(Z_i))`.
-/

namespace OMA.S_mo_337688

/-- First-order arithmetic terms with de Bruijn variable indices. -/
inductive Term : Type where
  | zero : Term
  | var : Nat → Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Evaluate a first-order arithmetic term under a 0-th order assignment `ρ0 : Nat → Nat`. -/
def evalTerm (ρ0 : Nat → Nat) : Term → Nat
  | .zero => 0
  | .var n => ρ0 n
  | .succ t => evalTerm ρ0 t + 1
  | .add t₁ t₂ => evalTerm ρ0 t₁ + evalTerm ρ0 t₂
  | .mul t₁ t₂ => evalTerm ρ0 t₁ * evalTerm ρ0 t₂

/-- Lift all 0-th order de Bruijn variable indices `≥ c` in a term by `1`. -/
def liftTerm (c : Nat) : Term → Term
  | .zero => .zero
  | .var n => if n < c then .var n else .var (n + 1)
  | .succ t => .succ (liftTerm c t)
  | .add t₁ t₂ => .add (liftTerm c t₁) (liftTerm c t₂)
  | .mul t₁ t₂ => .mul (liftTerm c t₁) (liftTerm c t₂)

/-- Substitute term `u` for 0-th order variable `c`, shifting indices `> c` down by `1`. -/
def substTerm (c : Nat) (u : Term) : Term → Term
  | .zero => .zero
  | .var n =>
      if n < c then .var n
      else if n = c then u
      else .var (n - 1)
  | .succ t => .succ (substTerm c u t)
  | .add t₁ t₂ => .add (substTerm c u t₁) (substTerm c u t₂)
  | .mul t₁ t₂ => .mul (substTerm c u t₁) (substTerm c u t₂)

/-- Formulas of `(i + 1)`-st order arithmetic `Z_i` (variables and quantifiers of orders `0..i`). -/
inductive Form (i : Nat) : Type where
  | bot : Form i
  | eq0 : Term → Term → Form i
  | mem0 : Term → 1 ≤ i → Nat → Form i
  | memHi : (k : Nat) → k + 2 ≤ i → Nat → Nat → Form i
  | imp : Form i → Form i → Form i
  | all : (k : Nat) → k ≤ i → Form i → Form i

/-- Classical negation `¬φ := φ → ⊥`. -/
def fNot {i : Nat} (φ : Form i) : Form i :=
  .imp φ .bot

/-- Classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def fAnd {i : Nat} (φ ψ : Form i) : Form i :=
  fNot (.imp φ (fNot ψ))

/-- Classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def fIff {i : Nat} (φ ψ : Form i) : Form i :=
  fAnd (.imp φ ψ) (.imp ψ φ)

/-- Classical existential quantifier `∃_k φ := ¬∀_k ¬φ`. -/
def fEx {i : Nat} (k : Nat) (hk : k ≤ i) (φ : Form i) : Form i :=
  fNot (.all k hk (fNot φ))

/-- Lift variable index `n` if `n ≥ c`. -/
def liftIdx (c n : Nat) : Nat :=
  if n < c then n else n + 1

/-- Substitute index `v` for index `c`, shifting indices `> c` down by `1`. -/
def substIdx (c v n : Nat) : Nat :=
  if n < c then n else if n = c then v else n - 1

/-- Lift all `k`-th order variable indices `≥ c` in a `Z_i`-formula by `1`. -/
def liftForm {i : Nat} (k c : Nat) : Form i → Form i
  | .bot => .bot
  | .eq0 t₁ t₂ =>
      if k = 0 then .eq0 (liftTerm c t₁) (liftTerm c t₂)
      else .eq0 t₁ t₂
  | .mem0 t h X =>
      let t' := if k = 0 then liftTerm c t else t
      let X' := if k = 1 then liftIdx c X else X
      .mem0 t' h X'
  | .memHi m h x X =>
      let x' := if k = m + 1 then liftIdx c x else x
      let X' := if k = m + 2 then liftIdx c X else X
      .memHi m h x' X'
  | .imp φ ψ => .imp (liftForm k c φ) (liftForm k c ψ)
  | .all m hm φ =>
      let c' := if k = m then c + 1 else c
      .all m hm (liftForm k c' φ)

/-- Substitute first-order term `u` for 0-th order variable `c` in a `Z_i`-formula. -/
def substForm0 {i : Nat} (c : Nat) (u : Term) : Form i → Form i
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 (substTerm c u t₁) (substTerm c u t₂)
  | .mem0 t h X => .mem0 (substTerm c u t) h X
  | .memHi m h x X => .memHi m h x X
  | .imp φ ψ => .imp (substForm0 c u φ) (substForm0 c u ψ)
  | .all m hm φ =>
      if m = 0 then .all m hm (substForm0 (c + 1) (liftTerm 0 u) φ)
      else .all m hm (substForm0 c u φ)

/-- Substitute variable index `v` for higher-order (`k ≥ 1`) variable `c` in a `Z_i`-formula. -/
def substFormHi {i : Nat} (k c v : Nat) : Form i → Form i
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .mem0 t h X =>
      let X' := if k = 1 then substIdx c v X else X
      .mem0 t h X'
  | .memHi m h x X =>
      let x' := if k = m + 1 then substIdx c v x else x
      let X' := if k = m + 2 then substIdx c v X else X
      .memHi m h x' X'
  | .imp φ ψ => .imp (substFormHi k c v φ) (substFormHi k c v ψ)
  | .all m hm φ =>
      if k = m then .all m hm (substFormHi k (c + 1) (v + 1) φ)
      else .all m hm (substFormHi k c v φ)

/-- Standard higher-order hierarchy of objects: `Obj 0 = ℕ`, `Obj (k + 1) = (Obj k → Prop)`. -/
def Obj : Nat → Type
  | 0 => Nat
  | k + 1 => Obj k → Prop

/-- Multi-sorted environment assigning a value in `Obj k` to each `k`-th order variable index. -/
abbrev Env : Type := (k : Nat) → Nat → Obj k

/-- Insert `x` at de Bruijn position `c` in a single-order assignment `f`. -/
def shiftObj {k : Nat} (f : Nat → Obj k) (c : Nat) (x : Obj k) (n : Nat) : Obj k :=
  if n < c then f n else if n = c then x else f (n - 1)

/-- Insert `x : Obj k` at position `c` for order `k` in environment `ρ`. -/
def envInsert (ρ : Env) (k c : Nat) (x : Obj k) : Env :=
  fun j => if h : j = k then h ▸ shiftObj (ρ k) c x else ρ j

/-- Double-negation Tarskian satisfaction relation for `Z_i`-formulas (an `(i + 1)`-st order
    truth definition living in `Z_{i+1}`). -/
def SatNeg {i : Nat} : Env → Form i → Prop
  | _, .bot => False
  | ρ, .eq0 t₁ t₂ => evalTerm (ρ 0) t₁ = evalTerm (ρ 0) t₂
  | ρ, .mem0 t _ X => ¬¬ (ρ 1 X (evalTerm (ρ 0) t))
  | ρ, .memHi m _ x X => ¬¬ (ρ (m + 2) X (ρ (m + 1) x))
  | ρ, .imp φ ψ => SatNeg ρ φ → SatNeg ρ ψ
  | ρ, .all k _ φ => ∀ x : Obj k, SatNeg (envInsert ρ k 0 x) φ

/-- Classical Hilbert proof system for `(i + 1)`-st order arithmetic `Z_i`:
    classical propositional logic (K, S, DNE), higher-order quantifier axioms and generalization,
    equality and Peano arithmetic axioms, full induction schema, and full higher-order
    comprehension at every order `1 ≤ k ≤ i`. -/
inductive Proof (i : Nat) : Form i → Type where
  | axK (φ ψ : Form i) : Proof i (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : Form i) :
      Proof i (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axDNE (φ : Form i) : Proof i (.imp (fNot (fNot φ)) φ)
  | axAllDist (k : Nat) (hk : k ≤ i) (φ ψ : Form i) :
      Proof i (.imp (.all k hk (.imp φ ψ)) (.imp (.all k hk φ) (.all k hk ψ)))
  | axAllVac (k : Nat) (hk : k ≤ i) (φ : Form i) :
      Proof i (.imp φ (.all k hk (liftForm k 0 φ)))
  | axAllInst0 (φ : Form i) (t : Term) :
      Proof i (.imp (.all 0 (Nat.zero_le i) φ) (substForm0 0 t φ))
  | axAllInstHi (k : Nat) (hk : k + 1 ≤ i) (φ : Form i) (v : Nat) :
      Proof i (.imp (.all (k + 1) hk φ) (substFormHi (k + 1) 0 v φ))
  | axEqRefl (t : Term) : Proof i (.eq0 t t)
  | axEqSymm (t₁ t₂ : Term) : Proof i (.imp (.eq0 t₁ t₂) (.eq0 t₂ t₁))
  | axEqTrans (t₁ t₂ t₃ : Term) :
      Proof i (.imp (.eq0 t₁ t₂) (.imp (.eq0 t₂ t₃) (.eq0 t₁ t₃)))
  | axEqCongSucc (t₁ t₂ : Term) :
      Proof i (.imp (.eq0 t₁ t₂) (.eq0 (.succ t₁) (.succ t₂)))
  | axEqCongAdd (t₁ t₂ u₁ u₂ : Term) :
      Proof i (.imp (.eq0 t₁ t₂) (.imp (.eq0 u₁ u₂) (.eq0 (.add t₁ u₁) (.add t₂ u₂))))
  | axEqCongMul (t₁ t₂ u₁ u₂ : Term) :
      Proof i (.imp (.eq0 t₁ t₂) (.imp (.eq0 u₁ u₂) (.eq0 (.mul t₁ u₁) (.mul t₂ u₂))))
  | axEqCongMem0 (t₁ t₂ : Term) (h : 1 ≤ i) (X : Nat) :
      Proof i (.imp (.eq0 t₁ t₂) (.imp (.mem0 t₁ h X) (.mem0 t₂ h X)))
  | axZeroNeSucc (t : Term) : Proof i (.imp (.eq0 .zero (.succ t)) .bot)
  | axSuccInj (t₁ t₂ : Term) : Proof i (.imp (.eq0 (.succ t₁) (.succ t₂)) (.eq0 t₁ t₂))
  | axAddZero (t : Term) : Proof i (.eq0 (.add t .zero) t)
  | axAddSucc (t₁ t₂ : Term) :
      Proof i (.eq0 (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | axMulZero (t : Term) : Proof i (.eq0 (.mul t .zero) .zero)
  | axMulSucc (t₁ t₂ : Term) :
      Proof i (.eq0 (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | axInd (φ : Form i) :
      Proof i
        (.imp (substForm0 0 .zero φ)
          (.imp (.all 0 (Nat.zero_le i)
              (.imp φ (substForm0 0 (.succ (.var 0)) (liftForm 0 1 φ))))
            (.all 0 (Nat.zero_le i) φ)))
  | axComp0 (h : 1 ≤ i) (φ : Form i) :
      Proof i
        (fEx 1 h
          (.all 0 (Nat.zero_le i)
            (fIff (.mem0 (.var 0) h 0) (liftForm 1 0 φ))))
  | axCompHi (k : Nat) (h : k + 2 ≤ i) (φ : Form i) :
      Proof i
        (fEx (k + 2) h
          (.all (k + 1) (Nat.le_of_succ_le h)
            (fIff (.memHi k h 0 0) (liftForm (k + 2) 0 φ))))
  | mp {φ ψ : Form i} : Proof i (.imp φ ψ) → Proof i φ → Proof i ψ
  | gen (k : Nat) (hk : k ≤ i) {φ : Form i} : Proof i φ → Proof i (.all k hk φ)

/-- Length (number of inference nodes) of a `Z_i`-proof. -/
def proofLen {i : Nat} {φ : Form i} : Proof i φ → Nat
  | .mp π₁ π₂ => 1 + proofLen π₁ + proofLen π₂
  | .gen _ _ π => 1 + proofLen π
  | _ => 1

/-- Buss's bounded consistency predicate `Con_{Z_i}(x)`: no `Z_i`-proof of `⊥` has length `≤ x`. -/
def Con (i x : Nat) : Prop :=
  ∀ (π : Proof i .bot), proofLen π ≤ x → False

theorem main :
    -- (1) Reflection / soundness of Z_i via the (i + 1)-st order truth predicate SatNeg
    (∀ (i : Nat) (φ : Form i) (_ : Proof i φ) (ρ : Env), SatNeg ρ φ) ∧
    -- (2) Buss's consistency theorem for all orders i ≥ 0 (bounded and unbounded),
    --     and in particular Z_2 proves (∀ x) Con_{Z_1}(x) and full consistency of Z_1
    (∀ (i x : Nat), Con i x) ∧
    (∀ (i : Nat) (_ : Proof i .bot), False) ∧
    ((∀ x : Nat, Con 1 x) ∧ (∀ _ : Proof 1 .bot, False)) ∧
    -- (3) Strict Cantor separation across higher-order domains Obj i → Obj (i + 1)
    (∀ (i : Nat), ¬ ∃ f : Obj i → Obj (i + 1), ∀ P : Obj (i + 1), ∃ a : Obj i, f a = P) ∧
    -- (4) Tarski undefinability of truth (diagonalization), reconciling Z_{i+1} ⊢ Con(Z_i)
    --     with Gödel's second incompleteness theorem ¬(Z_i ⊢ Con(Z_i))
    (∀ (α : Type) (T : α → Prop),
      (∀ P : α → Prop, ∃ d : α, T d ↔ P d) → False) := by
  sorry

end OMA.S_mo_337688
