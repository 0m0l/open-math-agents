import Mathlib

/-!
Source: https://mathoverflow.net/questions/251145

The question asks for an argument against requiring injectivity in the definition
of NP-completeness under Karp reductions. We formalize the obstruction in Andreas
Blass's answer (https://mathoverflow.net/a/251147). A singleton language and its
complement are in P, and the complement reduces to the singleton by an ordinary
Karp reduction. No injective map can give such a reduction. If P = NP, both
languages are ordinarily NP-complete. Thus the hypothesis that Karp reductions
between NP-complete languages can always be replaced by injective Karp reductions
implies P ≠ NP.

We use the one-bit word [true] as the fixed singleton word. Polynomial time uses
Mathlib's finite multitape Turing machines. A verifier reads the input and
certificate with a separator between them.
-/

namespace OMA.S_mo_251145

abbrev Word := List Bool
abbrev Language := Set Word

def InP (A : Language) : Prop :=
  ∃ d : Word → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool d) ∧
    ∀ x, x ∈ A ↔ d x = true

/-- Encode the input and certificate over a three-symbol alphabet with a separator. -/
def encodePair (p : Word × Word) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

def InNP (A : Language) : Prop :=
  ∃ (v : Word × Word → Bool) (p : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool v) ∧
    ∀ x, x ∈ A ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ v (x, w) = true

def Reduces (A B : Language) (f : Word → Word) : Prop :=
  ∀ x, x ∈ A ↔ f x ∈ B

def Karp (A B : Language) : Prop :=
  ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Reduces A B f

def InjectiveKarp (A B : Language) : Prop :=
  ∃ f : Word → Word,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Reduces A B f ∧ Function.Injective f

def NPComplete (B : Language) : Prop :=
  InNP B ∧ ∀ A : Language, InNP A → Karp A B

/-- Since P is contained in NP, equality is equivalent to this inclusion. -/
def Collapse : Prop := ∀ A : Language, InNP A → InP A

def oneWord : Language := {[true]}

theorem main :
    InP oneWord ∧ InP oneWordᶜ ∧
    Karp oneWordᶜ oneWord ∧
    (¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f) ∧
    (Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ) ∧
    ((∀ A B : Language, NPComplete A → NPComplete B → Karp A B → InjectiveKarp A B) →
      ¬ Collapse) := by
  sorry

end OMA.S_mo_251145
