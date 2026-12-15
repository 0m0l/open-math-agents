import Mathlib.Logic.Equiv.Defs

/-!
# Constructive Heyting completeness for intuitionistic propositional logic

Source: https://mathoverflow.net/questions/509728

The question asks about the constructive status of completeness proofs across
the semantic hierarchy for intuitionistic propositional logic (Kripke, Beth,
topological, Dragalin, Heyting).

We formalize intuitionistic propositional logic together with Heyting algebra
semantics and state the constructive soundness and completeness theorem (every
formula is provable iff it evaluates to the top element in every Heyting
algebra), together with the unprovability of the law of excluded middle.
-/

namespace OMA.S_mo_509728

/-- Formulas of intuitionistic propositional logic with countably many atoms. -/
inductive Formula : Type where
  | var : Nat → Formula
  | bot : Formula
  | top : Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula

/-- Intuitionistic entailment `a ⊢ b` between formulas. -/
inductive Entails : Formula → Formula → Prop where
  | refl (a : Formula) : Entails a a
  | trans {a b c : Formula} : Entails a b → Entails b c → Entails a c
  | bot_elim (a : Formula) : Entails Formula.bot a
  | top_intro (a : Formula) : Entails a Formula.top
  | and_elim_l (a b : Formula) : Entails (Formula.and a b) a
  | and_elim_r (a b : Formula) : Entails (Formula.and a b) b
  | and_intro {c a b : Formula} : Entails c a → Entails c b → Entails c (Formula.and a b)
  | or_intro_l (a b : Formula) : Entails a (Formula.or a b)
  | or_intro_r (a b : Formula) : Entails b (Formula.or a b)
  | or_elim {a b c : Formula} : Entails a c → Entails b c → Entails (Formula.or a b) c
  | imp_intro {a b c : Formula} : Entails (Formula.and a b) c → Entails a (Formula.imp b c)
  | imp_elim {a b c : Formula} : Entails a (Formula.imp b c) → Entails (Formula.and a b) c

/-- A formula is provable in intuitionistic propositional logic if `⊤ ⊢ φ`. -/
def Provable (φ : Formula) : Prop :=
  Entails Formula.top φ

/-- A Heyting algebra. -/
structure HeytingAlg : Type 1 where
  Carrier : Type
  le : Carrier → Carrier → Prop
  bot : Carrier
  top : Carrier
  inf : Carrier → Carrier → Carrier
  sup : Carrier → Carrier → Carrier
  himp : Carrier → Carrier → Carrier
  le_refl : ∀ x : Carrier, le x x
  le_trans : ∀ {x y z : Carrier}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : Carrier}, le x y → le y x → x = y
  bot_le : ∀ x : Carrier, le bot x
  le_top : ∀ x : Carrier, le x top
  inf_le_left : ∀ x y : Carrier, le (inf x y) x
  inf_le_right : ∀ x y : Carrier, le (inf x y) y
  le_inf : ∀ {z x y : Carrier}, le z x → le z y → le z (inf x y)
  le_sup_left : ∀ x y : Carrier, le x (sup x y)
  le_sup_right : ∀ x y : Carrier, le y (sup x y)
  sup_le : ∀ {x y z : Carrier}, le x z → le y z → le (sup x y) z
  le_himp_iff : ∀ {x y z : Carrier}, le x (himp y z) ↔ le (inf x y) z

/-- Evaluate a formula in a Heyting algebra under a valuation of propositional atoms. -/
def eval (H : HeytingAlg) (val : Nat → H.Carrier) : Formula → H.Carrier
  | Formula.var n => val n
  | Formula.bot => H.bot
  | Formula.top => H.top
  | Formula.and a b => H.inf (eval H val a) (eval H val b)
  | Formula.or a b => H.sup (eval H val a) (eval H val b)
  | Formula.imp a b => H.himp (eval H val a) (eval H val b)

/-- Validity of a formula in all Heyting algebra models. -/
def ValidHeyting (φ : Formula) : Prop :=
  ∀ (H : HeytingAlg) (val : Nat → H.Carrier), eval H val φ = H.top

/-- Soundness and completeness of intuitionistic propositional logic with respect to
Heyting algebra semantics, together with unprovability of the law of excluded middle. -/
theorem main :
    (∀ φ : Formula, Provable φ ↔ ValidHeyting φ) ∧
    ¬ Provable (Formula.or (Formula.var 0) (Formula.imp (Formula.var 0) Formula.bot)) := by
  sorry

end OMA.S_mo_509728
