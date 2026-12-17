import Mathlib

/-!
# Is the lowenheim-skolem number of nth order logic larger than the corresponding number for 2nd order logic

Source: https://mathoverflow.net/questions/206153 (Andy, 9 May 2015)
Credit: @sobrien032

Question (MathOverflow 206153, Andy, 9 May 2015). According to Väänänen, the LS number for
second-order logic is given by "the supremum of Π₂-definable ordinals", where "The Lowenheim-Skolem
number LS(L) of L is the smallest cardinal κ such that if a theory T ⊆ L has a model, it has a
model of cardinality < max(κ, |T|)." So I'm wondering if the LS number is larger for higher-order
logics (compared to 2nd order logic)?

`main` states the affirmative answer: there exists an order `n : ℕ∞` strictly greater than `2`
(covering every finite `n`-th order logic for `n ≥ 3` as well as `ω`-order logic at `n = ⊤`)
whose Löwenheim-Skolem number is strictly larger than that of second-order logic.

Definitions and conventions:
* `HType` defines the finite relational types of higher-order logic: `HType.ind` represents the base
  domain of individuals (order `1`), and `HType.rel k ts` represents `k`-ary relations on the
  product of the interpretations of `ts : Fin k → HType`
  (order `1 + max(1, max_{i : Fin k} order (ts i))`). Thus order `≤ 1` consists of individuals
  alone, order `≤ 2` adds all `k`-ary relations on individuals (full polyadic second-order logic),
  order `≤ n` for finite `n` gives full polyadic `n`-th order logic, and `n = ⊤` gives `ω`-order
  logic (simple relational type theory).
* `HType.Denote M t` gives the standard (full) semantics of type `t` over a domain `M : Type u`:
  `HType.ind` denotes `M`, and `HType.rel k ts` denotes all predicates
  `((i : Fin k) → HType.Denote M (ts i)) → Prop`.
* Vocabularies are Mathlib's `FirstOrder.Language.{u, u}`, with standard nonempty structures
  `[Nonempty M] [L.Structure M]`. Terms of individual type are Mathlib's `L.Term`; variables are
  typed de Bruijn indices `Var Γ t` in a context `Γ : List HType`.
* `Formula n L Γ` is the syntax of `n`-th order logic over `L` with connectives `⊥` and `→`,
  equality at all types, vocabulary relation application, higher-order relation application, and
  universal quantification over all types `t` with `(t.order : ℕ∞) ≤ n`. `Sentence n L` is
  `Formula n L []`.
* `lowenheimNumber n` is defined in a fixed arbitrary universe `u` as the standard Löwenheim
  number of `n`-th order logic for sentences (equivalently finite theories): the least cardinal
  `κ : Cardinal.{u}` such that every satisfiable sentence `φ : Sentence n L` over any vocabulary
  `L : FirstOrder.Language.{u, u}` has a nonempty model `M : Type u` of cardinality `< κ`.
  We use the sentence-level Löwenheim number rather than the literal quoted bound `< max(κ, |T|)`
  for theories `T` of unbounded cardinality because the latter admits no cardinal `κ` at all:
  even for first-order logic, a theory of size `λ = max(κ, ℵ₀)` asserting `λ` constants are
  distinct has no model of size `< λ = max(κ, |T|)`; and even with `≤ max(κ, |T|)`, a second-order
  theory of size `λ` asserting `λ` distinct constants in `U` together with a single second-order
  axiom surjecting the domain onto `P(U)` has only models of size `≥ 2^λ > λ = max(κ, |T|)`.
  The sentence-level Löwenheim number is the standard invariant in abstract model theory and the
  one characterized via parameter-free definable ordinals; the same comparison (`LS(L^n) = LS(L^2)`)
  also holds for countable theories and for theories of cardinality `< κ`.
* Not stated: the background quotation characterizing `LS(L^2)` as "the supremum of Π₂-definable
  ordinals" is context rather than part of the question asked, so it is not included in `main`.
-/

namespace OMA.S_mo_206153

universe u v w

/-- Finite relational types of higher-order logic. -/
inductive HType : Type
  | ind : HType
  | rel (k : ℕ) (ts : Fin k → HType) : HType

/-- Maximum of a finite family of natural numbers, floored at `1`. -/
def finMax : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, f => max (f 0) (finMax (fun i => f i.succ))

/-- The order of a finite relational type: individuals have order `1`, and a relation type
`HType.rel k ts` has order `1 + max(1, max_{i : Fin k} order (ts i))`. -/
def HType.order : HType → ℕ
  | .ind => 1
  | .rel _ ts => 1 + finMax (fun i => HType.order (ts i))

/-- Full (standard) set-theoretic denotation of a finite relational type over a domain `M`. -/
def HType.Denote (M : Type u) : HType → Type u
  | .ind => M
  | .rel k ts => ((i : Fin k) → HType.Denote M (ts i)) → Prop

/-- Typed de Bruijn variable indices in a context `Γ : List HType`. -/
inductive Var : List HType → HType → Type
  | here {t : HType} {Γ : List HType} : Var (t :: Γ) t
  | there {s t : HType} {Γ : List HType} : Var Γ t → Var (s :: Γ) t

/-- Typed variable environments assigning a semantic value in `HType.Denote M t` to each variable
of type `t` in `Γ`. -/
def Env (M : Type u) (Γ : List HType) : Type u :=
  ∀ {t : HType}, Var Γ t → HType.Denote M t

/-- The empty variable environment. -/
def Env.nil {M : Type u} : Env M [] :=
  fun v => nomatch v

/-- Extend a variable environment with a value for the newly bound variable. -/
def Env.cons {M : Type u} {Γ : List HType} {t : HType}
    (a : HType.Denote M t) (ρ : Env M Γ) : Env M (t :: Γ) :=
  fun v =>
    match v with
    | .here => a
    | .there v' => ρ v'

/-- Terms of type `t`: arbitrary first-order `L`-terms at type `HType.ind`, and variables at
relation types. -/
inductive HTerm (L : FirstOrder.Language.{u, v}) (Γ : List HType) : HType → Type u
  | ind : L.Term (Var Γ .ind) → HTerm L Γ .ind
  | rel {k : ℕ} {ts : Fin k → HType} : Var Γ (.rel k ts) → HTerm L Γ (.rel k ts)

/-- Semantic evaluation of a higher-order term in an `L`-structure `M` under environment `ρ`. -/
def HTerm.realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {Γ : List HType} (ρ : Env M Γ) : {t : HType} → HTerm L Γ t → HType.Denote M t
  | .ind, .ind tm => (tm.realize (M := M) (fun v : Var Γ .ind => ρ v) : M)
  | .rel _ _, .rel v => ρ v

/-- Formulas of `n`-th order logic (`n : ℕ∞`, with `n = ⊤` for `ω`-order logic) over a
first-order vocabulary `L` in variable context `Γ`. -/
inductive Formula (n : ℕ∞) (L : FirstOrder.Language.{u, v}) : List HType → Type (max u v)
  | falsum {Γ : List HType} : Formula n L Γ
  | imp {Γ : List HType} : Formula n L Γ → Formula n L Γ → Formula n L Γ
  | equal {Γ : List HType} {t : HType} : HTerm L Γ t → HTerm L Γ t → Formula n L Γ
  | rel {Γ : List HType} {k : ℕ} :
      L.Relations k → (Fin k → L.Term (Var Γ .ind)) → Formula n L Γ
  | app {Γ : List HType} {k : ℕ} {ts : Fin k → HType} :
      Var Γ (.rel k ts) → ((i : Fin k) → HTerm L Γ (ts i)) → Formula n L Γ
  | all {Γ : List HType} (t : HType) :
      (t.order : ℕ∞) ≤ n → Formula n L (t :: Γ) → Formula n L Γ

/-- Standard full-semantics satisfaction of a higher-order formula. -/
def Formula.Realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] :
    ∀ {Γ : List HType}, Env M Γ → Formula n L Γ → Prop
  | _, _, .falsum => False
  | _, ρ, .imp φ ψ => φ.Realize ρ → ψ.Realize ρ
  | _, ρ, .equal t₁ t₂ => t₁.realize ρ = t₂.realize ρ
  | _, ρ, .rel r args =>
      FirstOrder.Language.Structure.RelMap r
        (fun i => (args i).realize (M := M) (fun v : Var _ .ind => ρ v))
  | _, ρ, .app r args => ρ r (fun i => (args i).realize ρ)
  | _, ρ, .all t _ φ => ∀ a : HType.Denote M t, φ.Realize (Env.cons a ρ)

/-- Closed formulas (sentences) of `n`-th order logic over `L`. -/
abbrev Sentence (n : ℕ∞) (L : FirstOrder.Language.{u, v}) : Type (max u v) :=
  Formula n L []

/-- `κ` is a Löwenheim-Skolem bound for `n`-th order logic (in universe `u`) if every satisfiable
sentence of `n`-th order logic over any vocabulary `L : FirstOrder.Language.{u, u}` has a nonempty
model of cardinality strictly less than `κ`. -/
def HasLowenheimBound (n : ℕ∞) (κ : Cardinal.{u}) : Prop :=
  ∀ (L : FirstOrder.Language.{u, u}) (φ : Sentence n L),
    (∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), φ.Realize (M := M) Env.nil) →
    ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M),
      φ.Realize (M := M) Env.nil ∧ Cardinal.mk M < κ

/-- The Löwenheim-Skolem number of `n`-th order logic (in universe `u`). -/
noncomputable def lowenheimNumber (n : ℕ∞) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | HasLowenheimBound.{u} n κ}

/-- Affirmative answer to MathOverflow 206153: some higher-order logic of order `n > 2` has a
strictly larger Löwenheim-Skolem number than second-order logic. -/
theorem main :
    ∃ n : ℕ∞, 2 < n ∧ lowenheimNumber.{u} 2 < lowenheimNumber.{u} n := by
  sorry

end OMA.S_mo_206153
