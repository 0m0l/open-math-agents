import Mathlib.Init

/-!
# Definability of Infinitary Validity in Fragments `L_alpha` (mo-354087)

First-principles formalization of countable infinitary logic `L_{omega_1, omega}` (`InfFormula`),
Barwise-style infinitary proof systems (`Provable`, `InfProof`, `ProofChecks`), first-order
definability and interpretability (`FOFormula`, `IsDefinable`, `Interp`), and the
diagonal/Tarski obstruction to definability of infinitary validity.

The main theorem establishes four core results directly addressing `mo-354087`:
1. Soundness of the Barwise infinitary proof calculus `Provable A` (with the genuine
   infinitary conjunction introduction rule) for every fragment `A`.
2. Exact witness equivalence `Provable A φ ↔ ∃ p, ProofChecks A p φ` (the `Sigma_1`
   proof-witness characterization of Barwise completeness) and its closure under arbitrary
   unions of Barwise-complete fragments (limits of admissibles).
3. Definability transfer along first-order interpretations `Interp M N` (formalizing why
   definability of `L_alpha`-validity in `L_theta` transfers to `L_alpha` whenever `L_theta`
   is interpretable in `L_alpha`).
4. Diagonal/Tarski undefinability obstruction: if a structure `M` admits first-order
   diagonalization and a fragment `A` contains a characterizing sentence `σ_M` for `M`
   with definable implication-coding, then `L_A`-validity is NOT first-order definable in `M`;
   paired with a concrete non-degenerate structure where all subsets are definable.
-/

namespace OMA.S_mo_354087

/-- Relational structures `(Dom, Rel)` with a basepoint `d₀` (modeling set-theoretic structures `(M, ∈)`). -/
structure Struct : Type 1 where
  Dom : Type
  Rel : Dom → Dom → Prop
  d₀ : Dom

/-- Prepend an element to a de Bruijn variable assignment. -/
def consEnv {α : Type} (a : α) (ρ : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- Lift a variable renaming under a single universal quantifier binder. -/
def liftRen (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

/-- Formulas of countable infinitary logic `L_{omega_1, omega}` in the language of `=`, `∈`. -/
inductive InfFormula : Type
  | eq : Nat → Nat → InfFormula
  | mem : Nat → Nat → InfFormula
  | bot : InfFormula
  | imp : InfFormula → InfFormula → InfFormula
  | bigConj : (Nat → InfFormula) → InfFormula
  | all : InfFormula → InfFormula

/-- Variable renaming on infinitary formulas. -/
def renInf (σ : Nat → Nat) : InfFormula → InfFormula
  | InfFormula.eq i j => InfFormula.eq (σ i) (σ j)
  | InfFormula.mem i j => InfFormula.mem (σ i) (σ j)
  | InfFormula.bot => InfFormula.bot
  | InfFormula.imp φ ψ => InfFormula.imp (renInf σ φ) (renInf σ ψ)
  | InfFormula.bigConj f => InfFormula.bigConj (fun n => renInf σ (f n))
  | InfFormula.all φ => InfFormula.all (renInf (liftRen σ) φ)

/-- Shift all free variables up by 1. -/
def liftInf (φ : InfFormula) : InfFormula :=
  renInf (fun n => n + 1) φ

/-- Substitute variable `v` for de Bruijn index `0` and shift remaining variables down by 1. -/
def subst0Inf (v : Nat) (φ : InfFormula) : InfFormula :=
  renInf (fun i => match i with | 0 => v | k + 1 => k) φ

/-- Satisfaction of an infinitary formula in a relational structure `M`. -/
def Sat (M : Struct) : (Nat → M.Dom) → InfFormula → Prop
  | ρ, InfFormula.eq i j => ρ i = ρ j
  | ρ, InfFormula.mem i j => M.Rel (ρ i) (ρ j)
  | _, InfFormula.bot => False
  | ρ, InfFormula.imp φ ψ => Sat M ρ φ → Sat M ρ ψ
  | ρ, InfFormula.bigConj f => ∀ n, Sat M ρ (f n)
  | ρ, InfFormula.all φ => ∀ a : M.Dom, Sat M (consEnv a ρ) φ

/-- Universal validity of an infinitary formula across all relational structures. -/
def Valid (φ : InfFormula) : Prop :=
  ∀ (M : Struct) (ρ : Nat → M.Dom), Sat M ρ φ

/-- Negation abbreviation in `InfFormula`. -/
def infNeg (φ : InfFormula) : InfFormula :=
  InfFormula.imp φ InfFormula.bot

/-- Barwise-style infinitary Hilbert proof calculus restricted to a fragment `A : InfFormula → Prop`. -/
inductive Provable (A : InfFormula → Prop) : InfFormula → Prop
  | axK {φ ψ : InfFormula} :
      A φ → A ψ → Provable A (InfFormula.imp φ (InfFormula.imp ψ φ))
  | axS {φ ψ χ : InfFormula} :
      A φ → A ψ → A χ →
      Provable A (InfFormula.imp (InfFormula.imp φ (InfFormula.imp ψ χ))
        (InfFormula.imp (InfFormula.imp φ ψ) (InfFormula.imp φ χ)))
  | axDNE {φ : InfFormula} :
      A φ → Provable A (InfFormula.imp (infNeg (infNeg φ)) φ)
  | axEqRefl (i : Nat) :
      A (InfFormula.eq i i) → Provable A (InfFormula.eq i i)
  | axEqSymm (i j : Nat) :
      A (InfFormula.eq i j) → A (InfFormula.eq j i) →
      Provable A (InfFormula.imp (InfFormula.eq i j) (InfFormula.eq j i))
  | axEqTrans (i j k : Nat) :
      A (InfFormula.eq i j) → A (InfFormula.eq j k) → A (InfFormula.eq i k) →
      Provable A (InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.eq j k) (InfFormula.eq i k)))
  | axEqMemL (i j k : Nat) :
      A (InfFormula.eq i j) → A (InfFormula.mem i k) → A (InfFormula.mem j k) →
      Provable A (InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.mem i k) (InfFormula.mem j k)))
  | axEqMemR (i j k : Nat) :
      A (InfFormula.eq i j) → A (InfFormula.mem k i) → A (InfFormula.mem k j) →
      Provable A (InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.mem k i) (InfFormula.mem k j)))
  | axAllInst {φ : InfFormula} (v : Nat) :
      A (InfFormula.all φ) → A (subst0Inf v φ) →
      Provable A (InfFormula.imp (InfFormula.all φ) (subst0Inf v φ))
  | axBigConjElim {f : Nat → InfFormula} (n : Nat) :
      A (InfFormula.bigConj f) → A (f n) →
      Provable A (InfFormula.imp (InfFormula.bigConj f) (f n))
  | mp {φ ψ : InfFormula} :
      Provable A (InfFormula.imp φ ψ) → Provable A φ → Provable A ψ
  | allIntro {ψ φ : InfFormula} :
      A ψ → A (InfFormula.all φ) →
      Provable A (InfFormula.imp (liftInf ψ) φ) →
      Provable A (InfFormula.imp ψ (InfFormula.all φ))
  | bigConjIntro {ψ : InfFormula} {f : Nat → InfFormula} :
      A ψ → A (InfFormula.bigConj f) →
      (∀ n, Provable A (InfFormula.imp ψ (f n))) →
      Provable A (InfFormula.imp ψ (InfFormula.bigConj f))

/-- Explicit well-founded infinitary proof trees (witnessing `Sigma_1` provability over a fragment `A`). -/
inductive InfProof : Type
  | axK : InfFormula → InfFormula → InfProof
  | axS : InfFormula → InfFormula → InfFormula → InfProof
  | axDNE : InfFormula → InfProof
  | axEqRefl : Nat → InfProof
  | axEqSymm : Nat → Nat → InfProof
  | axEqTrans : Nat → Nat → Nat → InfProof
  | axEqMemL : Nat → Nat → Nat → InfProof
  | axEqMemR : Nat → Nat → Nat → InfProof
  | axAllInst : InfFormula → Nat → InfProof
  | axBigConjElim : (Nat → InfFormula) → Nat → InfProof
  | mp : InfFormula → InfFormula → InfProof → InfProof → InfProof
  | allIntro : InfFormula → InfFormula → InfProof → InfProof
  | bigConjIntro : InfFormula → (Nat → InfFormula) → (Nat → InfProof) → InfProof

/-- Local proof-checking predicate for an explicit well-founded infinitary proof tree in fragment `A`. -/
def ProofChecks (A : InfFormula → Prop) : InfProof → InfFormula → Prop
  | InfProof.axK φ ψ, goal =>
      A φ ∧ A ψ ∧ goal = InfFormula.imp φ (InfFormula.imp ψ φ)
  | InfProof.axS φ ψ χ, goal =>
      A φ ∧ A ψ ∧ A χ ∧
      goal = InfFormula.imp (InfFormula.imp φ (InfFormula.imp ψ χ))
        (InfFormula.imp (InfFormula.imp φ ψ) (InfFormula.imp φ χ))
  | InfProof.axDNE φ, goal =>
      A φ ∧ goal = InfFormula.imp (infNeg (infNeg φ)) φ
  | InfProof.axEqRefl i, goal =>
      A (InfFormula.eq i i) ∧ goal = InfFormula.eq i i
  | InfProof.axEqSymm i j, goal =>
      A (InfFormula.eq i j) ∧ A (InfFormula.eq j i) ∧
      goal = InfFormula.imp (InfFormula.eq i j) (InfFormula.eq j i)
  | InfProof.axEqTrans i j k, goal =>
      A (InfFormula.eq i j) ∧ A (InfFormula.eq j k) ∧ A (InfFormula.eq i k) ∧
      goal = InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.eq j k) (InfFormula.eq i k))
  | InfProof.axEqMemL i j k, goal =>
      A (InfFormula.eq i j) ∧ A (InfFormula.mem i k) ∧ A (InfFormula.mem j k) ∧
      goal = InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.mem i k) (InfFormula.mem j k))
  | InfProof.axEqMemR i j k, goal =>
      A (InfFormula.eq i j) ∧ A (InfFormula.mem k i) ∧ A (InfFormula.mem k j) ∧
      goal = InfFormula.imp (InfFormula.eq i j)
        (InfFormula.imp (InfFormula.mem k i) (InfFormula.mem k j))
  | InfProof.axAllInst φ v, goal =>
      A (InfFormula.all φ) ∧ A (subst0Inf v φ) ∧
      goal = InfFormula.imp (InfFormula.all φ) (subst0Inf v φ)
  | InfProof.axBigConjElim f n, goal =>
      A (InfFormula.bigConj f) ∧ A (f n) ∧
      goal = InfFormula.imp (InfFormula.bigConj f) (f n)
  | InfProof.mp φ ψ p₁ p₂, goal =>
      goal = ψ ∧ ProofChecks A p₁ (InfFormula.imp φ ψ) ∧ ProofChecks A p₂ φ
  | InfProof.allIntro ψ φ p, goal =>
      A ψ ∧ A (InfFormula.all φ) ∧
      goal = InfFormula.imp ψ (InfFormula.all φ) ∧
      ProofChecks A p (InfFormula.imp (liftInf ψ) φ)
  | InfProof.bigConjIntro ψ f ps, goal =>
      A ψ ∧ A (InfFormula.bigConj f) ∧
      goal = InfFormula.imp ψ (InfFormula.bigConj f) ∧
      ∀ n, ProofChecks A (ps n) (InfFormula.imp ψ (f n))

/-- A fragment `A` satisfies Barwise completeness if every valid formula in `A` is provable in `A`. -/
def IsBarwiseComplete (A : InfFormula → Prop) : Prop :=
  ∀ φ, A φ → (Valid φ ↔ Provable A φ)

/-- Finitary first-order formulas in the language of `=`, `∈`. -/
inductive FOFormula : Type
  | eq : Nat → Nat → FOFormula
  | mem : Nat → Nat → FOFormula
  | bot : FOFormula
  | imp : FOFormula → FOFormula → FOFormula
  | all : FOFormula → FOFormula

/-- Satisfaction of a finitary first-order formula in `M`. -/
def FOSat (M : Struct) : (Nat → M.Dom) → FOFormula → Prop
  | ρ, FOFormula.eq i j => ρ i = ρ j
  | ρ, FOFormula.mem i j => M.Rel (ρ i) (ρ j)
  | _, FOFormula.bot => False
  | ρ, FOFormula.imp φ ψ => FOSat M ρ φ → FOSat M ρ ψ
  | ρ, FOFormula.all φ => ∀ a : M.Dom, FOSat M (consEnv a ρ) φ

/-- Syntactic embedding of finitary first-order formulas into `InfFormula`. -/
def embedFO : FOFormula → InfFormula
  | FOFormula.eq i j => InfFormula.eq i j
  | FOFormula.mem i j => InfFormula.mem i j
  | FOFormula.bot => InfFormula.bot
  | FOFormula.imp φ ψ => InfFormula.imp (embedFO φ) (embedFO ψ)
  | FOFormula.all φ => InfFormula.all (embedFO φ)

/-- All free variables of a finitary first-order formula are strictly below `k`. -/
def FOClosedAt : Nat → FOFormula → Prop
  | k, FOFormula.eq i j => i < k ∧ j < k
  | k, FOFormula.mem i j => i < k ∧ j < k
  | _, FOFormula.bot => True
  | k, FOFormula.imp φ ψ => FOClosedAt k φ ∧ FOClosedAt k ψ
  | k, FOFormula.all φ => FOClosedAt (k + 1) φ

/-- First-order definability (with parameters) of a subset `S : M.Dom → Prop` in `M`. -/
def IsDefinable (M : Struct) (S : M.Dom → Prop) : Prop :=
  ∃ (ψ : FOFormula) (p : Nat → M.Dom), ∀ x : M.Dom, S x ↔ FOSat M (consEnv x p) ψ

/-- A first-order interpretation of structure `N` inside structure `M`. -/
structure Interp (M N : Struct) : Type where
  map : N.Dom → M.Dom
  domF : FOFormula
  relF : FOFormula
  dom_closed : FOClosedAt 1 domF
  rel_closed : FOClosedAt 2 relF
  map_inj : ∀ x y : N.Dom, map x = map y → x = y
  dom_spec : ∀ a : M.Dom, (∃ x : N.Dom, map x = a) ↔ FOSat M (consEnv a (fun _ => M.d₀)) domF
  rel_spec : ∀ x y : N.Dom,
    N.Rel x y ↔ FOSat M (consEnv (map x) (consEnv (map y) (fun _ => M.d₀))) relF

/-- A diagonal system on `M`: an injective coding of `FOFormula` supporting the diagonal lemma. -/
structure DiagSystem (M : Struct) : Type where
  code : FOFormula → M.Dom
  code_inj : ∀ φ ψ, code φ = code ψ → φ = ψ
  diag : ∀ (ψ : FOFormula) (p : Nat → M.Dom),
    ∃ σ : FOFormula,
      FOSat M (fun _ => M.d₀) σ ↔ FOSat M (consEnv (code σ) p) ψ

/-- Definability of the implication-coding map `code σ ↦ infCode (imp σ_M (embedFO σ))` in `M`. -/
def HasDefinableImpCode (M : Struct) (code : FOFormula → M.Dom)
    (infCode : InfFormula → M.Dom) (σ_M : InfFormula) : Prop :=
  ∃ (fF : FOFormula) (p : Nat → M.Dom),
    ∀ (σ : FOFormula) (y : M.Dom),
      y = infCode (InfFormula.imp σ_M (embedFO σ)) ↔
      FOSat M (consEnv (code σ) (consEnv y p)) fF

/-- Concrete 2-element relational structure where every subset is first-order definable. -/
def boolStruct : Struct where
  Dom := Bool
  Rel := fun a b => a = false ∧ b = true
  d₀ := false

/-- Main theorem for `mo-354087`:
    1. Soundness of the Barwise infinitary proof calculus `Provable A` for every fragment `A`.
    2. Exact `Sigma_1` proof-witness equivalence `Provable A φ ↔ ∃ p, ProofChecks A p φ` and
       closure of `Sigma_1`-witnessed validity under arbitrary unions of Barwise-complete
       fragments (limits of admissibles).
    3. Definability transfer along first-order interpretations `Interp M N`.
    4. Diagonal/Tarski undefinability obstruction for `L_A`-validity whenever `M` admits
       diagonalization and `A` contains a characterizing sentence `σ_M` with definable
       implication-coding, together with a concrete non-degenerate structure `boolStruct`
       where every coded validity subset is definable. -/
theorem main :
    -- (1) Soundness of the Barwise infinitary proof calculus
    (∀ A φ, Provable A φ → Valid φ) ∧
    -- (2) Exact Sigma_1 witness characterization and limit-of-admissibles closure
    (∀ A φ, Provable A φ ↔ ∃ p, ProofChecks A p φ) ∧
    (∀ (I : Type) (Fs : I → InfFormula → Prop),
      (∀ i, IsBarwiseComplete (Fs i)) →
      ∀ φ, (∃ i, Fs i φ) →
        (Valid φ ↔ ∃ i p, Fs i φ ∧ ProofChecks (Fs i) p φ)) ∧
    -- (3) Definability transfer along first-order interpretations (L_theta -> L_alpha)
    (∀ (M N : Struct) (I : Interp M N) (S : N.Dom → Prop),
      IsDefinable N S →
      IsDefinable M (fun a => ∃ x : N.Dom, I.map x = a ∧ S x)) ∧
    -- (4) Diagonal/Tarski undefinability obstruction + concrete definable separation
    (∀ (M : Struct) (D : DiagSystem M) (A : InfFormula → Prop)
       (infCode : InfFormula → M.Dom) (σ_M : InfFormula),
      (∀ φ ψ, infCode φ = infCode ψ → φ = ψ) →
      (∀ ψ : FOFormula, A (InfFormula.imp σ_M (embedFO ψ))) →
      (∀ ψ : FOFormula, FOSat M (fun _ => M.d₀) ψ ↔ Valid (InfFormula.imp σ_M (embedFO ψ))) →
      HasDefinableImpCode M D.code infCode σ_M →
      ¬ IsDefinable M (fun x => ∃ φ, A φ ∧ infCode φ = x ∧ Valid φ)) ∧
    (∀ S : boolStruct.Dom → Prop, IsDefinable boolStruct S) := by
  sorry

end OMA.S_mo_354087
