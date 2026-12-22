import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 258761: When Must One Strengthen One's Induction Hypothesis?

Formalization of MathOverflow question 258761 (When must one strengthen one's induction
hypothesis?), addressing how to formally state and prove/disprove that a universal property
`∀ x, φ(x)` cannot be proved by direct induction on `φ` itself yet can be proved via a
stronger induction hypothesis `ψ`.

We formalize four core components constructively (zero `Classical.choice`):
1. **Semantic Characterization on Peano / Transition Models (`PeanoModel`)**:
   - A predicate `φ` is provable by some strengthened induction hypothesis `ψ`
     (`∃ ψ, StrengthenedInductive M φ ψ`) if and only if `φ` holds on all standard/reachable
     elements (`∀ n, φ (M.iter n M.zero)`), with the reachability predicate `Reach M` serving
     as the universal strengthening.
   - `φ` strictly requires strengthening (`RequiresStrengthening M φ`) if and only if `φ` holds
     on all reachable elements yet fails to be closed under `M.succ`
     (`¬ ∀ x, φ x → φ (M.succ x)`).
   - Any explicit non-standard counterexample step `∃ x, φ x ∧ ¬ φ (M.succ x)` together with
     reachability soundness yields `RequiresStrengthening M φ`.
2. **Deductive Strengthening & Model-Theoretic Obstruction (`IndTheory`)**:
   - In an abstract inductive theory `T` with induction rule and modus ponens, any
     strengthened induction proof `StrengthenedInductiveTh T φ ψ` yields `T.ProvAll φ`.
   - Strengthening is monotone under provable implication from a directly inductive formula.
   - Model-theoretic obstruction: if `T` is step-sound for a model `M` in which `φ` has a
     step-counterexample `x` (`eval M φ x ∧ ¬ eval M φ (M.succ x)`), then
     `¬ DirectlyInductiveTh T φ`.
3. **Concrete Non-Degenerate Semantic Witnesses (`stdPlusLoop`)**:
   On `stdPlusLoop` (`Nat ⊕ Fin 2`, standard `Nat` plus a non-standard 2-cycle):
   - `φ_req` strictly requires strengthening (`RequiresStrengthening stdPlusLoop φ_req`,
     witnessed by `ψ_std`);
   - `ψ_std` is directly inductive (`DirectlyInductive stdPlusLoop ψ_std ∧ ¬ RequiresStrengthening stdPlusLoop ψ_std`);
   - `φ_fail` is unprovable by any strengthening (`¬ ∃ ψ, StrengthenedInductive stdPlusLoop φ_fail ψ`).
4. **Concrete Non-Degenerate Syntactic Theory Witness (`toyIndTheory`)**:
   A concrete 3-predicate theory (`Fin 3`) sound for `stdPlusLoop` exhibiting all three
   regimes simultaneously: directly inductive (`0`), strictly requiring strengthening (`1`
   via `0`), and unprovable by any strengthening (`2`).
-/

namespace OMA.S_mo_258761

/-- A Peano / transition structure `(U, zero, succ)`. -/
structure PeanoModel where
  U : Type
  zero : U
  succ : U → U

/-- `n`-fold iteration of `M.succ` starting from `x`. -/
def PeanoModel.iter (M : PeanoModel) : Nat → M.U → M.U
  | 0, x => x
  | n + 1, x => M.succ (M.iter n x)

/-- The standard / reachable part of a `PeanoModel`. -/
def Reach (M : PeanoModel) (x : M.U) : Prop :=
  ∃ n : Nat, M.iter n M.zero = x

/-- Direct inductivity of a semantic predicate `φ` on `M`: `φ` holds at `zero` and is
closed under `succ`. -/
def DirectlyInductive (M : PeanoModel) (φ : M.U → Prop) : Prop :=
  φ M.zero ∧ ∀ x : M.U, φ x → φ (M.succ x)

/-- `ψ` is a valid strengthened induction hypothesis for `φ` on `M`. -/
def StrengthenedInductive (M : PeanoModel) (φ ψ : M.U → Prop) : Prop :=
  DirectlyInductive M ψ ∧ ∀ x : M.U, ψ x → φ x

/-- `φ` strictly requires strengthening the induction hypothesis on `M`. -/
def RequiresStrengthening (M : PeanoModel) (φ : M.U → Prop) : Prop :=
  (∃ ψ : M.U → Prop, StrengthenedInductive M φ ψ) ∧ ¬ DirectlyInductive M φ

/-- An abstract deductive theory for reasoning about direct vs. strengthened induction. -/
structure IndTheory where
  Pred : Type
  ProvBase : Pred → Prop
  ProvStep : Pred → Prop
  ProvAll : Pred → Prop
  ProvImp : Pred → Pred → Prop

/-- Direct inductivity of a formula `φ` inside `T`. -/
def DirectlyInductiveTh (T : IndTheory) (φ : T.Pred) : Prop :=
  T.ProvBase φ ∧ T.ProvStep φ

/-- `ψ` is a valid strengthened induction hypothesis for `φ` inside `T`. -/
def StrengthenedInductiveTh (T : IndTheory) (φ ψ : T.Pred) : Prop :=
  DirectlyInductiveTh T ψ ∧ T.ProvImp ψ φ

/-- `φ` strictly requires strengthening inside `T`. -/
def RequiresStrengtheningTh (T : IndTheory) (φ : T.Pred) : Prop :=
  (∃ ψ : T.Pred, StrengthenedInductiveTh T φ ψ) ∧ ¬ DirectlyInductiveTh T φ

/-- Induction rule in `T`: direct inductivity yields universal provability. -/
def HasIndRule (T : IndTheory) : Prop :=
  ∀ ψ : T.Pred, DirectlyInductiveTh T ψ → T.ProvAll ψ

/-- Universal modus ponens in `T`. -/
def HasUniversalMP (T : IndTheory) : Prop :=
  ∀ ψ φ : T.Pred, T.ProvAll ψ → T.ProvImp ψ φ → T.ProvAll φ

/-- Transitivity of provable implication in `T`. -/
def HasImpTrans (T : IndTheory) : Prop :=
  ∀ α β γ : T.Pred, T.ProvImp α β → T.ProvImp β γ → T.ProvImp α γ

/-- Step-soundness of `T` with respect to an interpretation `eval` in a model `M`. -/
def StepSound (T : IndTheory) (M : PeanoModel) (eval : T.Pred → M.U → Prop) : Prop :=
  ∀ φ : T.Pred, T.ProvStep φ → ∀ x : M.U, eval φ x → eval φ (M.succ x)

/-- Concrete non-standard Peano model `Nat ⊕ Fin 2` (standard `Nat` plus a 2-cycle). -/
def stdPlusLoop : PeanoModel where
  U := Nat ⊕ Fin 2
  zero := Sum.inl 0
  succ x := match x with
    | Sum.inl n => Sum.inl (n + 1)
    | Sum.inr b => Sum.inr ⟨(b.val + 1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Predicate `ψ_std`: true precisely on the standard part `Nat`. -/
def ψ_std : stdPlusLoop.U → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

/-- Predicate `φ_req`: true on all of `Nat` and at `inr 0`, false at `inr 1`. -/
def φ_req : stdPlusLoop.U → Prop
  | Sum.inl _ => True
  | Sum.inr b => b.val = 0

/-- Predicate `φ_fail`: true only at `inl 0`. -/
def φ_fail : stdPlusLoop.U → Prop
  | Sum.inl 0 => True
  | _ => False

/-- Semantic interpretation of the 3 predicates of `toyIndTheory` in `stdPlusLoop`:
`0 ↦ ψ_std`, `1 ↦ φ_req`, `2 ↦ φ_fail`. -/
def toyEval : Fin 3 → stdPlusLoop.U → Prop
  | ⟨0, _⟩ => ψ_std
  | ⟨1, _⟩ => φ_req
  | ⟨2, _⟩ => φ_fail

/-- Concrete 3-predicate inductive theory sound for `stdPlusLoop`. -/
def toyIndTheory : IndTheory where
  Pred := Fin 3
  ProvBase p := toyEval p stdPlusLoop.zero
  ProvStep p := ∀ x : stdPlusLoop.U, toyEval p x → toyEval p (stdPlusLoop.succ x)
  ProvAll p := ∀ n : Nat, toyEval p (stdPlusLoop.iter n stdPlusLoop.zero)
  ProvImp p q := ∀ x : stdPlusLoop.U, toyEval p x → toyEval q x

/-- Main theorem for MO-258761:
1. Exact semantic characterization of strengthened inductivity (with `Reach M` as universal
   strengthening) and of strictly requiring strengthening on any `PeanoModel`.
2. Deductive soundness, monotonicity, and model-theoretic obstruction for `IndTheory`.
3. Concrete non-degenerate semantic witnesses on `stdPlusLoop` covering all three regimes
   (`φ_req`, `ψ_std`, `φ_fail`).
4. Concrete non-degenerate syntactic theory `toyIndTheory` sound for `stdPlusLoop` covering
   all three regimes simultaneously. -/
theorem main :
    ((∀ (M : PeanoModel) (φ : M.U → Prop),
        (∃ ψ : M.U → Prop, StrengthenedInductive M φ ψ) ↔
          ∀ n : Nat, φ (M.iter n M.zero)) ∧
      (∀ (M : PeanoModel) (φ : M.U → Prop),
        (∀ n : Nat, φ (M.iter n M.zero)) → StrengthenedInductive M φ (Reach M)) ∧
      (∀ (M : PeanoModel) (φ : M.U → Prop),
        RequiresStrengthening M φ ↔
          (∀ n : Nat, φ (M.iter n M.zero)) ∧ ¬ (∀ x : M.U, φ x → φ (M.succ x))) ∧
      (∀ (M : PeanoModel) (φ : M.U → Prop),
        (∀ n : Nat, φ (M.iter n M.zero)) →
        (∃ x : M.U, φ x ∧ ¬ φ (M.succ x)) →
        RequiresStrengthening M φ)) ∧
    ((∀ (T : IndTheory) (φ ψ : T.Pred),
        HasIndRule T → HasUniversalMP T → StrengthenedInductiveTh T φ ψ → T.ProvAll φ) ∧
      (∀ (T : IndTheory) (φ ψ ψ' : T.Pred),
        HasImpTrans T → DirectlyInductiveTh T ψ' → T.ProvImp ψ' ψ →
        StrengthenedInductiveTh T φ ψ → StrengthenedInductiveTh T φ ψ') ∧
      (∀ (T : IndTheory) (M : PeanoModel) (eval : T.Pred → M.U → Prop) (φ : T.Pred),
        StepSound T M eval →
        (∃ x : M.U, eval φ x ∧ ¬ eval φ (M.succ x)) →
        ¬ DirectlyInductiveTh T φ)) ∧
    ((RequiresStrengthening stdPlusLoop φ_req ∧
        StrengthenedInductive stdPlusLoop φ_req ψ_std) ∧
      (DirectlyInductive stdPlusLoop ψ_std ∧
        ¬ RequiresStrengthening stdPlusLoop ψ_std) ∧
      (¬ ∃ ψ : stdPlusLoop.U → Prop, StrengthenedInductive stdPlusLoop φ_fail ψ)) ∧
    (HasIndRule toyIndTheory ∧ HasUniversalMP toyIndTheory ∧
      HasImpTrans toyIndTheory ∧ StepSound toyIndTheory stdPlusLoop toyEval ∧
      DirectlyInductiveTh toyIndTheory ⟨0, by decide⟩ ∧
      RequiresStrengtheningTh toyIndTheory ⟨1, by decide⟩ ∧
      StrengthenedInductiveTh toyIndTheory ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
      toyIndTheory.ProvAll ⟨1, by decide⟩ ∧
      ¬ ∃ ψ : Fin 3, StrengthenedInductiveTh toyIndTheory ⟨2, by decide⟩ ψ) := by
  sorry

end OMA.S_mo_258761
