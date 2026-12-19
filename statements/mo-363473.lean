import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_363473

/-- A formal provability system with classical propositional logic,
    quantification over sentences, Hilbert-Bernays-Lob provability conditions,
    and the Godel diagonal fixed point for unprovability. -/
structure ProvabilitySystem where
  Form : Type
  bot : Form
  imp : Form → Form → Form
  box : Form → Form
  forallForm : (Form → Form) → Form
  Prov : Form → Prop
  mp : ∀ {A B}, Prov (imp A B) → Prov A → Prov B
  axK : ∀ A B, Prov (imp A (imp B A))
  axS : ∀ A B C, Prov (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  axDNE : ∀ A, Prov (imp (imp (imp A bot) bot) A)
  forall_intro : ∀ A (P : Form → Form),
    (∀ φ, Prov (imp A (P φ))) → Prov (imp A (forallForm P))
  forall_elim : ∀ (P : Form → Form) φ, Prov (imp (forallForm P) (P φ))
  hbl1 : ∀ {A}, Prov A → Prov (box A)
  hbl2 : ∀ A B, Prov (imp (box (imp A B)) (imp (box A) (box B)))
  hbl3 : ∀ A, Prov (imp (box A) (box (box A)))
  godel_fixed : ∃ G, Prov (imp G (imp (box G) bot)) ∧ Prov (imp (imp (box G) bot) G)

/-- Negation: neg A := A -> bot. -/
def fNeg (S : ProvabilitySystem) (A : S.Form) : S.Form :=
  S.imp A S.bot

/-- Disjunction: or A B := (neg A) -> B. -/
def fOr (S : ProvabilitySystem) (A B : S.Form) : S.Form :=
  S.imp (fNeg S A) B

/-- Consistency of S: bot is not provable. -/
def Consistent (S : ProvabilitySystem) : Prop :=
  ¬ S.Prov S.bot

/-- Internalized consistency sentence Con(S) := neg (box bot). -/
def Con (S : ProvabilitySystem) : S.Form :=
  fNeg S (S.box S.bot)

/-- Internalized completeness sentence: every proposition is provable or refutable. -/
def AllDecidable (S : ProvabilitySystem) : S.Form :=
  S.forallForm (fun φ => fOr S (S.box φ) (S.box (fNeg S φ)))

/-- The statement D of mo-363473: there exists a proposition undecidable in S,
    expressed as neg (forall phi, box phi or box (neg phi)). -/
def ExistsUndecidable (S : ProvabilitySystem) : S.Form :=
  fNeg S (AllDecidable S)

/-- Adding an axiom A to S (Prov' X := Prov (A -> X)). -/
def addAxiom (S : ProvabilitySystem) (A : S.Form) (X : S.Form) : Prop :=
  S.Prov (S.imp A X)

/-- Complete resolution of mo-363473 (Is the existence of undecidable propositions decidable?):
    1. In every ProvabilitySystem S, S proves (D -> Con(S)) and (neg Con(S) -> neg D).
    2. Godel's Second Incompleteness Theorem: if S is consistent, S cannot prove Con(S).
    3. Main negative answer to mo-363473: no consistent ProvabilitySystem S can prove
       D (the existence of an undecidable proposition in S).
    4. Consistent extension proving neg D: for any consistent S, the extension S + neg Con(S)
       remains consistent (does not prove bot) and proves AllDecidable (i.e. neg D).
    5. Concrete non-vacuousness & independence witness: there exists a consistent
       ProvabilitySystem S in which D is strictly undecidable (neither D nor AllDecidable
       is provable in S), while S + neg Con(S) is consistent and proves AllDecidable. -/
theorem main :
    (∀ S : ProvabilitySystem,
      S.Prov (S.imp (ExistsUndecidable S) (Con S)) ∧
      S.Prov (S.imp (fNeg S (Con S)) (AllDecidable S)) ∧
      (Consistent S → ¬ S.Prov (Con S)) ∧
      (Consistent S → ¬ S.Prov (ExistsUndecidable S)) ∧
      (Consistent S →
        ¬ addAxiom S (fNeg S (Con S)) S.bot ∧
        addAxiom S (fNeg S (Con S)) (AllDecidable S))) ∧
    (∃ S : ProvabilitySystem,
      Consistent S ∧
      ¬ S.Prov (ExistsUndecidable S) ∧
      ¬ S.Prov (AllDecidable S) ∧
      ¬ addAxiom S (fNeg S (Con S)) S.bot ∧
      addAxiom S (fNeg S (Con S)) (AllDecidable S)) := by
  sorry

end OMA.S_mo_363473
