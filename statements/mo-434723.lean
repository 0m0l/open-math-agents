import Mathlib.Logic.Equiv.Defs

/-!
# Soundness and Strong Completeness of the Bimodal Logic of a Relation and Its Complement
Source: https://mathoverflow.net/questions/434723/a-modal-logic-with-two-diamonds-one-is-interpreted-as-the-complement-of-the-rel
Formalization of the complete Hilbert-style deductive system for the bimodal logic with two
diamond operators `◇` and `◇̄` interpreted over a Kripke model `(W, R, V)` by the accessibility
relation `R` and its complement `¬ R` (Humberstone 1983, Gargov-Passy-Tinchev 1987, Goranko 1990),
answering MathOverflow #434723:
1. Exact complement-relation diamond semantics: `w ⊨ dia φ ↔ ∃ v, R w v ∧ v ⊨ φ` and
   `w ⊨ cdia φ ↔ ∃ v, ¬ R w v ∧ v ⊨ φ`.
2. Global modality definability: `univ φ := □φ ∧ □̄φ` and `exis φ := ◇φ ∨ ◇̄φ` define the
   universal and existential modalities across all worlds of any Kripke model.
3. Strong soundness and strong completeness (`Derives Γ φ ↔ SemConseq Γ φ`) and weak
   soundness and completeness (`Provable φ ↔ Valid φ`) over all Kripke models `(W, R, V)`.
-/

namespace OMA.S_mo_434723
/-- Propositional bimodal formulas with primitive box `□` and complement-box `□̄`. -/
inductive Form : Type where
  | var : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  | box : Form → Form
  | cbox : Form → Form
  deriving DecidableEq
/-- Derived classical and modal connectives (`¬`, `∨`, `∧`, `◇`, `◇̄`, universal `A`, existential `E`). -/
def neg (φ : Form) : Form := .imp φ .bot
def or (φ ψ : Form) : Form := .imp (neg φ) ψ
def and (φ ψ : Form) : Form := neg (.imp φ (neg ψ))
def dia (φ : Form) : Form := neg (.box (neg φ))
def cdia (φ : Form) : Form := neg (.cbox (neg φ))
def univ (φ : Form) : Form := and (.box φ) (.cbox φ)
def exis (φ : Form) : Form := or (dia φ) (cdia φ)
/-- A Kripke model `(W, R, V)` with a single binary accessibility relation `R`. -/
structure KripkeModel where
  W : Type
  R : W → W → Prop
  V : W → Nat → Prop
/-- Truth at world `w` in `M`, with `□` over `R` and `□̄` over `¬ R`. -/
def eval (M : KripkeModel) : M.W → Form → Prop
  | w, .var n => M.V w n
  | _, .bot => False
  | w, .imp φ ψ => eval M w φ → eval M w ψ
  | w, .box φ => ∀ v, M.R w v → eval M v φ
  | w, .cbox φ => ∀ v, ¬ M.R w v → eval M v φ
/-- Validity across all worlds of all Kripke models. -/
def Valid (φ : Form) : Prop := ∀ (M : KripkeModel) (w : M.W), eval M w φ
/-- Local semantic consequence `Γ ⊨ φ` over all Kripke models. -/
def SemConseq (Γ : Form → Prop) (φ : Form) : Prop :=
  ∀ (M : KripkeModel) (w : M.W), (∀ ψ, Γ ψ → eval M w ψ) → eval M w φ
/-- Complete Hilbert-style axiomatization of the bimodal logic of `R` and `¬ R`. -/
inductive Provable : Form → Prop where
  | axK (φ ψ : Form) : Provable (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : Form) :
      Provable (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axDNE (φ : Form) : Provable (.imp (neg (neg φ)) φ)
  | axKBox (φ ψ : Form) : Provable (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | axKCBox (φ ψ : Form) : Provable (.imp (.cbox (.imp φ ψ)) (.imp (.cbox φ) (.cbox ψ)))
  | axUnivT (φ : Form) : Provable (.imp (univ φ) φ)
  | axUniv4 (φ : Form) : Provable (.imp (univ φ) (univ (univ φ)))
  | axUnivB (φ : Form) : Provable (.imp φ (univ (neg (univ (neg φ)))))
  | mp {φ ψ : Form} : Provable (.imp φ ψ) → Provable φ → Provable ψ
  | necBox {φ : Form} : Provable φ → Provable (.box φ)
  | necCBox {φ : Form} : Provable φ → Provable (.cbox φ)
/-- Syntactic derivability `Γ ⊢ φ` from a premise set `Γ` using theorems and Modus Ponens. -/
inductive Derives (Γ : Form → Prop) : Form → Prop where
  | hyp {φ : Form} : Γ φ → Derives Γ φ
  | thm {φ : Form} : Provable φ → Derives Γ φ
  | mp {φ ψ : Form} : Derives Γ (.imp φ ψ) → Derives Γ φ → Derives Γ ψ

theorem main :
    (∀ (M : KripkeModel) (w : M.W) (φ : Form),
      (eval M w (dia φ) ↔ ∃ v, M.R w v ∧ eval M v φ) ∧
      (eval M w (cdia φ) ↔ ∃ v, ¬ M.R w v ∧ eval M v φ)) ∧
    (∀ (M : KripkeModel) (w : M.W) (φ : Form),
      (eval M w (univ φ) ↔ ∀ v, eval M v φ) ∧
      (eval M w (exis φ) ↔ ∃ v, eval M v φ)) ∧
    (∀ (Γ : Form → Prop) (φ : Form), Derives Γ φ ↔ SemConseq Γ φ) ∧
    (∀ (φ : Form), Provable φ ↔ Valid φ) := by
  sorry

end OMA.S_mo_434723
