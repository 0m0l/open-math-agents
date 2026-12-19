import Mathlib

/-!
Source: https://mathoverflow.net/questions/218156

We formalize the question's length-increasing injection case. If a single language
W in P has a polynomial-time, polynomially honest, strictly length-increasing
injection onto each NP-complete language, then some coNP language has no efficient
sampler. A sampler here is a polynomial-time, polynomially honest map from a
language in P onto the target language, with no requirement on output probabilities.

We use binary words, including the empty word. We define NP by polynomial-time
many-one reducibility to CNF satisfiability, the equivalent definition given by the
Cook–Levin theorem. The encoding uses unary variable indices, which have polynomial
size after renumbering the distinct variables. In this encoding the empty word
represents the empty conjunction. This gives an NP-complete language containing the
empty word, so the strict length-increase requirement itself rules out the premise.
-/

namespace OMA.S_mo_218156

abbrev Word := List Bool
abbrev Language := Set Word
abbrev Literal := ℕ × Bool
abbrev CNF := List (List Literal)

/-- A literal starts with a marker bit, then has its sign and a unary index. -/
def encodeLiteral (l : Literal) : Word :=
  true :: l.2 :: (List.replicate l.1 true ++ [false])

/-- Encode literals in order and end each clause with a zero bit. -/
def encodeCNF (F : CNF) : Word :=
  F.flatMap fun clause => clause.flatMap encodeLiteral ++ [false]

def cnfSAT : Language :=
  {x | ∃ F : CNF, encodeCNF F = x ∧
    ∃ assignment : ℕ → Bool, ∀ clause ∈ F, ∃ l ∈ clause, assignment l.1 = l.2}

def PolyTime (f : Word → Word) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

def InP (A : Language) : Prop :=
  ∃ d : Word → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool d) ∧
    ∀ x, x ∈ A ↔ d x = true

def Karp (A B : Language) : Prop :=
  ∃ f : Word → Word, PolyTime f ∧ ∀ x, x ∈ A ↔ f x ∈ B

def InNP (A : Language) : Prop :=
  Karp A cnfSAT

def InCoNP (A : Language) : Prop :=
  InNP Aᶜ

def NPComplete (A : Language) : Prop :=
  InNP A ∧ ∀ B : Language, InNP B → Karp B A

def HonestOn (W : Language) (f : Word → Word) : Prop :=
  ∃ p : Polynomial ℕ, ∀ w ∈ W,
    w.length ≤ p.eval (f w).length ∧ (f w).length ≤ p.eval w.length

def SamplerOn (W A : Language) (f : Word → Word) : Prop :=
  PolyTime f ∧ HonestOn W f ∧ f '' W = A

def EfficientlySamplable (A : Language) : Prop :=
  ∃ (W : Language) (f : Word → Word), InP W ∧ SamplerOn W A f

def UniversalIncreasingWitness : Prop :=
  ∃ W : Language, InP W ∧ ∀ A : Language, NPComplete A →
    ∃ f : Word → Word, SamplerOn W A f ∧ Set.InjOn f W ∧
      ∀ w ∈ W, w.length < (f w).length

theorem main :
    UniversalIncreasingWitness → ∃ A : Language, InCoNP A ∧ ¬ EfficientlySamplable A := by
  sorry

end OMA.S_mo_218156
