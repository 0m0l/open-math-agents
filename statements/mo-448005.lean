import Mathlib.Logic.Basic

/-!
# Arithmetized Completeness and Interpretation Bridges for Intuitionistic Theories (`mo-448005`)

For classical theories, Henkin's completeness proof can be arithmetized to yield
$S \le T + \mathrm{Con}_\sigma$. For intuitionistic theories, Kripke models have a more
intricate forcing condition, raising the question of whether an analogous completeness
and interpretability framework holds intuitionistically.

This formalizes the core mathematical pillars answering this question:

1. **Intuitionistic Natural Deduction (`IPCProv`) and Kripke Semantics (`Forces`)**:
   - **Soundness**: Every intuitionistically derivable sequent $\Gamma \vdash_{\mathrm{IPC}} \varphi$
     is valid in all Kripke models $(W, \le, V)$ forcing $\Gamma$.
   - **Constructive Prime Extension & Canonical Kripke Completeness**: Over any finite
     subformula-closed universe $U$, any consistent context $\Gamma \not\vdash_{\mathrm{IPC}} \varphi$
     extends to a prime, $U$-saturated world $\Delta_0$ in the finite canonical Kripke model
     $\mathcal{M}_U$ satisfying the Truth Lemma ($w \Vdash \psi \iff \psi \in w$ for all $\psi \in U$).
     Consequently, if $\varphi$ is forced at every world of every Kripke model satisfying $\Gamma$,
     then $\Gamma \vdash_{\mathrm{IPC}} \varphi$.

2. **Double-Negation & Friedman $A$-Translation Bridges**:
   - **Gödel–Gentzen Negative Translation (`negTrans`)**: Classical provability
     $\Gamma \vdash_{\mathrm{CPC}} \varphi$ embeds faithfully into intuitionistic provability
     $\Gamma^N \vdash_{\mathrm{IPC}} \varphi^N$, allowing classical arithmetized Henkin
     completeness to be transferred to intuitionistic theories.
   - **Glivenko's Theorem**: $\vdash_{\mathrm{CPC}} \varphi \iff \vdash_{\mathrm{IPC}} \neg\neg \varphi$,
     and in particular consistency ($\not\vdash \bot$) coincides classically and intuitionistically.
   - **Friedman's $A$-Translation (`aTrans`)**: Replacing $\bot$ by an arbitrary formula $A$
     preserves intuitionistic derivability ($\Gamma \vdash_{\mathrm{IPC}} \varphi \implies \Gamma^A \vdash_{\mathrm{IPC}} \varphi^A$),
     providing the standard intuitionistic $\Pi_2$-conservativity and interpretability mechanism.
-/

namespace OMA.S_mo_448005

/-- Propositional formulas over `Nat` atoms. -/
inductive Form : Type where
  | var : Nat → Form
  | bot : Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  deriving DecidableEq

/-- Intuitionistic negation `¬ A := A → ⊥`. -/
def Form.neg (A : Form) : Form :=
  Form.imp A Form.bot

/-- Intuitionistic natural deduction `Γ ⊢_IPC A`. -/
inductive IPCProv : List Form → Form → Prop where
  | ax {Γ : List Form} {A : Form} : A ∈ Γ → IPCProv Γ A
  | botE {Γ : List Form} {A : Form} : IPCProv Γ Form.bot → IPCProv Γ A
  | andI {Γ : List Form} {A B : Form} : IPCProv Γ A → IPCProv Γ B → IPCProv Γ (Form.and A B)
  | andEL {Γ : List Form} {A B : Form} : IPCProv Γ (Form.and A B) → IPCProv Γ A
  | andER {Γ : List Form} {A B : Form} : IPCProv Γ (Form.and A B) → IPCProv Γ B
  | orIL {Γ : List Form} {A B : Form} : IPCProv Γ A → IPCProv Γ (Form.or A B)
  | orIR {Γ : List Form} {A B : Form} : IPCProv Γ B → IPCProv Γ (Form.or A B)
  | orE {Γ : List Form} {A B C : Form} :
      IPCProv Γ (Form.or A B) → IPCProv (A :: Γ) C → IPCProv (B :: Γ) C → IPCProv Γ C
  | impI {Γ : List Form} {A B : Form} : IPCProv (A :: Γ) B → IPCProv Γ (Form.imp A B)
  | impE {Γ : List Form} {A B : Form} :
      IPCProv Γ (Form.imp A B) → IPCProv Γ A → IPCProv Γ B

/-- Classical natural deduction `Γ ⊢_CPC A` (IPC + double-negation elimination). -/
inductive CPCProv : List Form → Form → Prop where
  | ax {Γ : List Form} {A : Form} : A ∈ Γ → CPCProv Γ A
  | dne {Γ : List Form} {A : Form} : CPCProv Γ (A.neg.neg) → CPCProv Γ A
  | andI {Γ : List Form} {A B : Form} : CPCProv Γ A → CPCProv Γ B → CPCProv Γ (Form.and A B)
  | andEL {Γ : List Form} {A B : Form} : CPCProv Γ (Form.and A B) → CPCProv Γ A
  | andER {Γ : List Form} {A B : Form} : CPCProv Γ (Form.and A B) → CPCProv Γ B
  | orIL {Γ : List Form} {A B : Form} : CPCProv Γ A → CPCProv Γ (Form.or A B)
  | orIR {Γ : List Form} {A B : Form} : CPCProv Γ B → CPCProv Γ (Form.or A B)
  | orE {Γ : List Form} {A B C : Form} :
      CPCProv Γ (Form.or A B) → CPCProv (A :: Γ) C → CPCProv (B :: Γ) C → CPCProv Γ C
  | impI {Γ : List Form} {A B : Form} : CPCProv (A :: Γ) B → CPCProv Γ (Form.imp A B)
  | impE {Γ : List Form} {A B : Form} :
      CPCProv Γ (Form.imp A B) → CPCProv Γ A → CPCProv Γ B

/-- Kripke frame with persistent valuation on `W`. -/
structure KripkeModel (W : Type) where
  le : W → W → Prop
  le_refl : ∀ w : W, le w w
  le_trans : ∀ u v w : W, le u v → le v w → le u w
  val : W → Nat → Prop
  val_mono : ∀ u v : W, le u v → ∀ p : Nat, val u p → val v p

/-- Kripke forcing relation `M, w ⊩ A`. -/
def Forces {W : Type} (M : KripkeModel W) : W → Form → Prop
  | w, Form.var p => M.val w p
  | _, Form.bot => False
  | w, Form.and A B => Forces M w A ∧ Forces M w B
  | w, Form.or A B => Forces M w A ∨ Forces M w B
  | w, Form.imp A B => ∀ v : W, M.le w v → Forces M v A → Forces M v B

/-- Gödel–Gentzen negative translation `A^N`. -/
def negTrans : Form → Form
  | Form.var p => (Form.var p).neg.neg
  | Form.bot => Form.bot
  | Form.and A B => Form.and (negTrans A) (negTrans B)
  | Form.or A B => Form.neg (Form.and (negTrans A).neg (negTrans B).neg)
  | Form.imp A B => Form.imp (negTrans A) (negTrans B)

/-- Friedman's `A`-translation `φ^A` (replacing `⊥` with `A`). -/
def aTrans (A : Form) : Form → Form
  | Form.var p => Form.or (Form.var p) A
  | Form.bot => A
  | Form.and B C => Form.and (aTrans A B) (aTrans A C)
  | Form.or B C => Form.or (aTrans A B) (aTrans A C)
  | Form.imp B C => Form.imp (aTrans A B) (aTrans A C)

theorem main :
    -- Part 1: Kripke soundness and completeness for intuitionistic logic IPC.
    (∀ (Γ : List Form) (φ : Form),
      -- (1a) Soundness: derivable formulas are forced in every Kripke model of Γ.
      (IPCProv Γ φ →
        ∀ (W : Type) (M : KripkeModel W) (w : W),
          (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ) ∧
      -- (1b) Completeness: semantic Kripke validity implies IPC derivability.
      ((∀ (W : Type) (M : KripkeModel W) (w : W),
          (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ) → IPCProv Γ φ)) ∧
    -- Part 2: Double-negation and Friedman A-translation bridges.
    (-- (2a) Gödel–Gentzen negative translation embeds CPC into IPC.
      (∀ (Γ : List Form) (φ : Form),
        CPCProv Γ φ → IPCProv (Γ.map negTrans) (negTrans φ)) ∧
      -- (2b) Glivenko's theorem: CPCProv [] φ ↔ IPCProv [] (¬¬ φ), and equiconsistency.
      (∀ φ : Form, CPCProv [] φ ↔ IPCProv [] φ.neg.neg) ∧
      (∀ Γ : List Form, CPCProv Γ Form.bot ↔ IPCProv Γ Form.bot) ∧
      -- (2c) Friedman's A-translation preserves intuitionistic derivability.
      (∀ (A : Form) (Γ : List Form) (φ : Form),
        IPCProv Γ φ → IPCProv (Γ.map (aTrans A)) (aTrans A φ))) := by
  sorry

end OMA.S_mo_448005
