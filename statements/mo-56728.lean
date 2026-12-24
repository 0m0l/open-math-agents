import Mathlib

/-!
# Three-variable logic without equality over a single binary relation

Source: https://mathoverflow.net/questions/56728

Credit: @pankajarm

The asker recalls that `FO³` (first-order logic with three variables, without equality) is
undecidable over the vocabulary with one binary symbol and countably many unary symbols
(Börger–Grädel–Gurevich), and asks whether `FO³` without equality stays undecidable when the
vocabulary is a single binary symbol `R`.

It does. We prove that the unary symbols can be eliminated inside `FO³` without equality: an
explicit syntactic translation `toPure` sends each `{E, P₀, P₁, …}`-formula `φ` to an
`{R}`-formula that is satisfiable iff `φ` is, finitely satisfiable iff `φ` is, and (in the
negated form `toPureValid`) valid iff `φ` is. The obvious inclusion `liftPure` goes the other
way. So the satisfiability, finite satisfiability and validity problems of the two fragments
are many-one equivalent, and the undecidability of the larger fragment transfers to `FO³({R})`.

The encoding: elements of the old domain are the `R`-reflexive points; `E(x, y)` becomes
"some irreflexive `w` has `R x w` and `R w y`"; `P_k(x)` becomes "an `R`-path of length `k + 2`
through irreflexive points leads from `x` to an irreflexive point with no `R`-successor"; all
quantifiers are relativized to reflexive points. Every formula used needs only three variables.

Reading choices.
* Formulas use exactly the variables `x₀, x₁, x₂` (`Fin 3`), with negation, conjunction and
  existential quantification as primitives; there is no equality symbol.
* Structures are nonempty types (any universe-`0` type) with relations given as predicates.
  Satisfiability, finite satisfiability and validity are taken for formulas together with an
  assignment of the three variables (free variables are read existentially for satisfiability
  and universally for validity).
* Undecidability itself is not restated here: the formal content is the exact many-one
  equivalence, via translations that are plain structural recursions on the syntax.
-/

namespace OMA.S_mo_56728

/-- `FO³` formulas without equality over one binary relation symbol `R`. -/
inductive PureFml : Type
  | atomR (i j : Fin 3)
  | neg (φ : PureFml)
  | conj (φ ψ : PureFml)
  | exi (i : Fin 3) (φ : PureFml)

/-- `FO³` formulas without equality over one binary symbol `E` and unary symbols `P k`, `k : ℕ`. -/
inductive MixFml : Type
  | atomE (i j : Fin 3)
  | atomP (k : ℕ) (i : Fin 3)
  | neg (φ : MixFml)
  | conj (φ ψ : MixFml)
  | exi (i : Fin 3) (φ : MixFml)

/-- Truth of a `PureFml` in the structure `(M, R)` under the assignment `s`. -/
def PureFml.holds {M : Type} (R : M → M → Prop) : (Fin 3 → M) → PureFml → Prop
  | s, .atomR i j => R (s i) (s j)
  | s, .neg φ => ¬ PureFml.holds R s φ
  | s, .conj φ ψ => PureFml.holds R s φ ∧ PureFml.holds R s ψ
  | s, .exi i φ => ∃ m : M, PureFml.holds R (Function.update s i m) φ

/-- Truth of a `MixFml` in the structure `(M, E, P)` under the assignment `s`. -/
def MixFml.holds {M : Type} (E : M → M → Prop) (P : ℕ → M → Prop) :
    (Fin 3 → M) → MixFml → Prop
  | s, .atomE i j => E (s i) (s j)
  | s, .atomP k i => P k (s i)
  | s, .neg φ => ¬ MixFml.holds E P s φ
  | s, .conj φ ψ => MixFml.holds E P s φ ∧ MixFml.holds E P s ψ
  | s, .exi i φ => ∃ m : M, MixFml.holds E P (Function.update s i m) φ

/-- `φ` holds somewhere in some nonempty `{R}`-structure. -/
def PureFml.Satisfiable (φ : PureFml) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (R : M → M → Prop) (s : Fin 3 → M), φ.holds R s

/-- `φ` holds somewhere in some nonempty finite `{R}`-structure. -/
def PureFml.FinSatisfiable (φ : PureFml) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (R : M → M → Prop) (s : Fin 3 → M),
    φ.holds R s

/-- `φ` holds everywhere in every nonempty `{R}`-structure. -/
def PureFml.Valid (φ : PureFml) : Prop :=
  ∀ (M : Type) [Nonempty M] (R : M → M → Prop) (s : Fin 3 → M), φ.holds R s

/-- `φ` holds somewhere in some nonempty `{E, P₀, P₁, …}`-structure. -/
def MixFml.Satisfiable (φ : MixFml) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop) (P : ℕ → M → Prop) (s : Fin 3 → M),
    φ.holds E P s

/-- `φ` holds somewhere in some nonempty finite `{E, P₀, P₁, …}`-structure. -/
def MixFml.FinSatisfiable (φ : MixFml) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (E : M → M → Prop) (P : ℕ → M → Prop)
    (s : Fin 3 → M), φ.holds E P s

/-- `φ` holds everywhere in every nonempty `{E, P₀, P₁, …}`-structure. -/
def MixFml.Valid (φ : MixFml) : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop) (P : ℕ → M → Prop) (s : Fin 3 → M),
    φ.holds E P s

/-- The variable after `i`, cyclically; it differs from `i`. -/
def nextVar (i : Fin 3) : Fin 3 := i + 1

/-- A variable different from both `i` and `j`. -/
def spareVar (i j : Fin 3) : Fin 3 :=
  if i = 0 ∨ j = 0 then (if i = 1 ∨ j = 1 then 2 else 1) else 0

/-- `chainTo n i j` (using the two variables `i`, `j`): an `R`-path of `n` steps through
irreflexive points leads from `xᵢ` to an irreflexive point without `R`-successors. -/
def chainTo : ℕ → Fin 3 → Fin 3 → PureFml
  | 0, i, j => .conj (.neg (.atomR i i)) (.neg (.exi j (.atomR i j)))
  | n + 1, i, j => .exi j (.conj (.neg (.atomR j j)) (.conj (.atomR i j) (chainTo n j i)))

/-- `viaWitness i j`: some irreflexive point `w` has `R xᵢ w` and `R w xⱼ`. -/
def viaWitness (i j : Fin 3) : PureFml :=
  .exi (spareVar i j)
    (.conj (.neg (.atomR (spareVar i j) (spareVar i j)))
      (.conj (.atomR i (spareVar i j)) (.atomR (spareVar i j) j)))

/-- Translation of a `MixFml`, with quantifiers relativized to `R`-reflexive points. -/
def relativize : MixFml → PureFml
  | .atomE i j => viaWitness i j
  | .atomP k i => chainTo (k + 2) i (nextVar i)
  | .neg φ => .neg (relativize φ)
  | .conj φ ψ => .conj (relativize φ) (relativize ψ)
  | .exi i φ => .exi i (.conj (.atomR i i) (relativize φ))

/-- The satisfiability translation: the three variables denote reflexive points and the
relativized formula holds. -/
def toPure (φ : MixFml) : PureFml :=
  .conj (.atomR 0 0) (.conj (.atomR 1 1) (.conj (.atomR 2 2) (relativize φ)))

/-- The validity translation, by duality. -/
def toPureValid (φ : MixFml) : PureFml :=
  .neg (toPure (.neg φ))

/-- Reading `R` as `E`: the inclusion of `{R}`-formulas into `{E, P₀, P₁, …}`-formulas. -/
def liftPure : PureFml → MixFml
  | .atomR i j => .atomE i j
  | .neg φ => .neg (liftPure φ)
  | .conj φ ψ => .conj (liftPure φ) (liftPure ψ)
  | .exi i φ => .exi i (liftPure φ)

theorem main :
    (∀ φ : MixFml, φ.Satisfiable ↔ (toPure φ).Satisfiable) ∧
    (∀ φ : MixFml, φ.FinSatisfiable ↔ (toPure φ).FinSatisfiable) ∧
    (∀ φ : MixFml, φ.Valid ↔ (toPureValid φ).Valid) ∧
    (∀ ψ : PureFml,
      (ψ.Satisfiable ↔ (liftPure ψ).Satisfiable) ∧
      (ψ.FinSatisfiable ↔ (liftPure ψ).FinSatisfiable) ∧
      (ψ.Valid ↔ (liftPure ψ).Valid)) := by
  sorry

end OMA.S_mo_56728
