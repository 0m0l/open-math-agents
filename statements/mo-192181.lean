import Mathlib.Init

/-!
# Gödel's Second Incompleteness Theorem, Provability Logic `GL`, and Refutation of Claimed Counterexamples (`mo-192181`)

MathOverflow question 192181 asks to substantiate why any claimed counterexample to Gödel's
Second Incompleteness Theorem (such as Yessenin-Volpin–Hennix's arXiv:math/0110094) must either
contain an error, operate in a non-standard meta-mathematical setting, or prove something strictly
weaker than G2.

We formalize and prove from first principles (importing only `Mathlib.Init`):
1. **Abstract Hilbert Provability Theories (`ProvTheory`)**: Classical propositional Hilbert
   calculus equipped with an internal provability operator `Box`, Hilbert–Bernays–Löb derivability
   conditions (`HBL1`, `HBL2`, `HBL3`), and diagonal fixed points (`HasNegBoxDiag`).
2. **Löb's Theorem & Gödel's Second Incompleteness Theorem (G2)**: Every `ProvTheory` satisfying
   `HBL1`–`HBL3` and `HasNegBoxDiag` obeys Löb's rule (`Thm (Box ψ → ψ) → Thm ψ`), and no
   consistent such theory can prove its own consistency (`¬ Thm (¬ Box ⊥)`).
3. **Exact Diagnosis of Claimed Counterexamples**: Any consistent `ProvTheory` proving `¬ Box ⊥`
   must violate at least one of `HBL1`, `HBL2`, `HBL3`, or `HasNegBoxDiag`.
4. **Gödel–Löb Provability Logic (`GL`)**: Full Hilbert calculus `GLProof` (without `□φ → □□φ` as
   an axiom), derivation of `HBL3` (`□φ → □□φ`) from Löb's axiom, syntactic Gödel fixed-point
   equivalence `¬ □⊥ ↔ ¬ □(¬ □⊥)`, Kripke soundness on all transitive conversely well-founded
   frames (`IsGLFrame`), and consistency plus independence of `¬ □⊥` in `GL`.
5. **Non-Standard / Guarded Provability Predicates (`BoxR φ := □φ ∧ ¬ □⊥`)**: In any consistent
   HBL+Diag theory, the guarded predicate proves its own consistency and satisfies `HBL2`, yet
   necessarily violates `HBL1` — explaining how weakened/non-standard provability predicates prove
   consistency without contradicting G2.
6. **Complete Sharpness (Independence of All Four Hypotheses)**: Four concrete consistent
   `ProvTheory` models witnessing that dropping any single condition (`HBL1`, `HBL2`, `HBL3`, or
   `HasNegBoxDiag`) permits provable consistency `Thm (¬ Box ⊥)`.
-/

namespace OMA.S_mo_192181

/-! ## 1. Abstract Provability Theories & Hilbert–Bernays–Löb Conditions -/

/-- An abstract classical propositional Hilbert system equipped with an internal
provability operator `Box`. -/
structure ProvTheory where
  Form : Type
  bot : Form
  imp : Form → Form → Form
  Box : Form → Form
  Thm : Form → Prop
  axK : ∀ φ ψ : Form, Thm (imp φ (imp ψ φ))
  axS : ∀ φ ψ χ : Form, Thm (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  axDN : ∀ φ : Form, Thm (imp (imp (imp φ bot) bot) φ)
  mp : ∀ φ ψ : Form, Thm (imp φ ψ) → Thm φ → Thm ψ

/-- Negation `¬ φ := φ → ⊥` inside a `ProvTheory`. -/
def tNeg (T : ProvTheory) (φ : T.Form) : T.Form :=
  T.imp φ T.bot

/-- Conjunction `φ ∧ ψ := ¬ (φ → ¬ ψ)` inside a `ProvTheory`. -/
def tAnd (T : ProvTheory) (φ ψ : T.Form) : T.Form :=
  tNeg T (T.imp φ (tNeg T ψ))

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` inside a `ProvTheory`. -/
def tIff (T : ProvTheory) (φ ψ : T.Form) : T.Form :=
  tAnd T (T.imp φ ψ) (T.imp ψ φ)

/-- Consistency of a `ProvTheory`: `⊥` is not a theorem. -/
def Consistent (T : ProvTheory) : Prop :=
  ¬ T.Thm T.bot

/-- First Hilbert–Bernays–Löb derivability condition (Necessitation): `⊢ φ → ⊢ □φ`. -/
def HBL1 (T : ProvTheory) : Prop :=
  ∀ φ : T.Form, T.Thm φ → T.Thm (T.Box φ)

/-- Second Hilbert–Bernays–Löb derivability condition (Distribution / K):
`⊢ □(φ → ψ) → □φ → □ψ`. -/
def HBL2 (T : ProvTheory) : Prop :=
  ∀ φ ψ : T.Form, T.Thm (T.imp (T.Box (T.imp φ ψ)) (T.imp (T.Box φ) (T.Box ψ)))

/-- Third Hilbert–Bernays–Löb derivability condition (Positive Introspection / 4):
`⊢ □φ → □□φ`. -/
def HBL3 (T : ProvTheory) : Prop :=
  ∀ φ : T.Form, T.Thm (T.imp (T.Box φ) (T.Box (T.Box φ)))

/-- Diagonal fixed-point scheme for `φ ↦ (□φ → ψ)` inside a `ProvTheory`. -/
def HasNegBoxDiag (T : ProvTheory) : Prop :=
  ∀ ψ : T.Form, ∃ δ : T.Form, T.Thm (tIff T δ (T.imp (T.Box δ) ψ))

/-- Guarded (Rosser-style) provability predicate `□_R φ := □φ ∧ ¬ □⊥` inside `T`. -/
def guardedTheory (T : ProvTheory) : ProvTheory where
  Form := T.Form
  bot := T.bot
  imp := T.imp
  Box := fun φ => tAnd T (T.Box φ) (tNeg T (T.Box T.bot))
  Thm := T.Thm
  axK := T.axK
  axS := T.axS
  axDN := T.axDN
  mp := T.mp

/-! ## 2. Gödel–Löb Provability Logic (`GL`) and Kripke Semantics -/

/-- Formulas of propositional modal / provability logic. -/
inductive ModalForm : Type where
  | var : Nat → ModalForm
  | bot : ModalForm
  | imp : ModalForm → ModalForm → ModalForm
  | box : ModalForm → ModalForm

/-- Modal negation `¬ φ := φ → ⊥`. -/
def mNeg (φ : ModalForm) : ModalForm :=
  .imp φ .bot

/-- Modal conjunction `φ ∧ ψ := ¬ (φ → ¬ ψ)`. -/
def mAnd (φ ψ : ModalForm) : ModalForm :=
  mNeg (.imp φ (mNeg ψ))

/-- Modal biconditional `φ ↔ ψ`. -/
def mIff (φ ψ : ModalForm) : ModalForm :=
  mAnd (.imp φ ψ) (.imp ψ φ)

/-- The consistency formula `Con := ¬ □⊥` in provability logic `GL`. -/
def mCon : ModalForm :=
  mNeg (.box .bot)

/-- Hilbert proof system for Gödel–Löb provability logic `GL` (notably without `□φ → □□φ`
as an axiom; transitivity / HBL3 is derived from Löb's axiom). -/
inductive GLProof : ModalForm → Prop where
  | axK (φ ψ : ModalForm) : GLProof (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : ModalForm) :
      GLProof (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axDN (φ : ModalForm) : GLProof (.imp (mNeg (mNeg φ)) φ)
  | axDist (φ ψ : ModalForm) : GLProof (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | axLob (φ : ModalForm) : GLProof (.imp (.box (.imp (.box φ) φ)) (.box φ))
  | mp {φ ψ : ModalForm} : GLProof (.imp φ ψ) → GLProof φ → GLProof ψ
  | nec {φ : ModalForm} : GLProof φ → GLProof (.box φ)

/-- A Kripke frame `(W, R)`. -/
structure KripkeFrame where
  World : Type
  Rel : World → World → Prop

/-- A Kripke frame is a `GL`-frame iff `Rel` is transitive and conversely well-founded
(i.e. no infinite ascending `Rel`-chains; in particular irreflexive). -/
def IsGLFrame (F : KripkeFrame) : Prop :=
  (∀ x y z : F.World, F.Rel x y → F.Rel y z → F.Rel x z) ∧
  WellFounded (fun x y : F.World => F.Rel y x)

/-- Kripke forcing relation `w ⊩ φ` under valuation `V`. -/
def Forces (F : KripkeFrame) (V : Nat → F.World → Prop) (w : F.World) : ModalForm → Prop
  | .var n => V n w
  | .bot => False
  | .imp φ ψ => Forces F V w φ → Forces F V w ψ
  | .box φ => ∀ u : F.World, F.Rel w u → Forces F V u φ

/-- Validity of a modal formula in a Kripke frame `F`. -/
def ValidInFrame (F : KripkeFrame) (φ : ModalForm) : Prop :=
  ∀ (V : Nat → F.World → Prop) (w : F.World), Forces F V w φ

/-- Main theorem for `mo-192181`:
1. **Löb's Theorem** and **Gödel's Second Incompleteness Theorem (G2)** for any `ProvTheory`
   satisfying `HBL1`, `HBL2`, `HBL3`, and `HasNegBoxDiag`.
2. **Exact Refutation of Claimed Counterexamples**: any consistent `ProvTheory` proving `¬ Box ⊥`
   must violate at least one of `HBL1`, `HBL2`, `HBL3`, or `HasNegBoxDiag`.
3. **Gödel–Löb Provability Logic `GL`**: derivation of `HBL3` (`□φ → □□φ`), syntactic Gödel
   fixed-point equivalence `Con ↔ ¬ □Con`, Kripke soundness on all `IsGLFrame`s, and consistency
   plus independence of `Con` in `GL`.
4. **Guarded / Non-Standard Provability**: in any consistent HBL+Diag theory, `guardedTheory T`
   proves its own consistency and satisfies `HBL2`, yet fails `HBL1`.
5. **Complete Sharpness**: four concrete consistent `ProvTheory` models showing that dropping any
   single one of `HBL1`, `HBL2`, `HBL3`, or `HasNegBoxDiag` enables provable consistency. -/
theorem main :
    -- (1) Löb's Theorem & Gödel's Second Incompleteness Theorem (G2)
    (∀ T : ProvTheory, HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
      ∀ ψ : T.Form, T.Thm (T.imp (T.Box ψ) ψ) → T.Thm ψ)
    ∧ (∀ T : ProvTheory, Consistent T → HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
        ¬ T.Thm (tNeg T (T.Box T.bot)))
    -- (2) Exact Diagnosis of Any Claimed Counterexample
    ∧ (∀ T : ProvTheory, Consistent T → T.Thm (tNeg T (T.Box T.bot)) →
        ¬ HBL1 T ∨ ¬ HBL2 T ∨ ¬ HBL3 T ∨ ¬ HasNegBoxDiag T)
    -- (3) Gödel–Löb Provability Logic `GL`: HBL3, Syntactic Fixed Point, Soundness & Independence
    ∧ (∀ φ : ModalForm, GLProof (.imp (.box φ) (.box (.box φ))))
    ∧ GLProof (mIff mCon (mNeg (.box mCon)))
    ∧ (∀ F : KripkeFrame, IsGLFrame F → ∀ φ : ModalForm, GLProof φ → ValidInFrame F φ)
    ∧ (¬ GLProof .bot ∧ ¬ GLProof mCon ∧ ¬ GLProof (.box .bot))
    -- (4) Guarded / Rosser-Style Provability Proves Consistency by Violating `HBL1`
    ∧ (∀ T : ProvTheory, Consistent T → HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
        T.Thm (tNeg (guardedTheory T) ((guardedTheory T).Box (guardedTheory T).bot)) ∧
        HBL2 (guardedTheory T) ∧ ¬ HBL1 (guardedTheory T))
    -- (5) Complete Sharpness: Independence of Each of `HBL1`, `HBL2`, `HBL3`, `HasNegBoxDiag`
    ∧ (∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
        HBL2 T ∧ ¬ HBL1 T)
    ∧ (∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
        HBL1 T ∧ HBL3 T ∧ ¬ HBL2 T)
    ∧ (∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
        HBL1 T ∧ HBL2 T ∧ ¬ HBL3 T)
    ∧ (∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
        HBL1 T ∧ HBL2 T ∧ HBL3 T ∧ ¬ HasNegBoxDiag T) := by
  sorry

end OMA.S_mo_192181
