import Mathlib

/-!
# How much "finitary combinatorics" can be emulated by an infinite Dedekind-finite set?

Source: https://mathoverflow.net/questions/424229 (posed by Noah Schweber)

Working in `ZF` (without the Axiom of Choice), let `[n] = {1, ..., n}` and, for any set `X`
and first-order sentence `φ`, let `M_X(φ)` denote the set of isomorphism types of models of `φ`
with underlying set `X`. All filters on `ω` are required to contain the Fréchet (cofinite) filter.
An infinite set `X` is `Γ`-species-reflecting to a filter `F` on `ω` if, for all `φ, ψ ∈ Γ`,
`|M_X(φ)| ≤ |M_X(ψ)|` (in the choiceless sense of an injection) if and only if
`{n ∈ ω : |M_{[n]}(φ)| ≤ |M_{[n]}(ψ)|} ∈ F`, and `Γ`-species-reflecting if it is
`Γ`-species-reflecting to some such filter `F` (strongly so if `F` is an ultrafilter).

Let `Γ_{er}` be the set of first-order sentences `φ` in a language consisting solely of binary
relation symbols such that for every binary relation symbol `E` occurring in `φ`, `φ` proves
that `E` is an equivalence relation (each sentence is represented in its finite signature of `r`
occurring binary relation symbols, including `r = 0` for `⊥`).

Question 1 asks whether it is consistent with `ZF` that there exists an infinite
`Γ_{er}`-species-reflecting set (and whether there can exist a strongly `Γ_{er}`-species-reflecting
set). To avoid any influence from Lean's ambient Axiom of Choice, we state consistency semantically
as the existence of a model `(V, mem)` of full first-order `ZF` containing an infinite
`Γ_{er}`-species-reflecting set.
-/

namespace OMA.S_mo_424229

/-- First-order formulas in the language `{∈, =}` of set theory, with `k` free de Bruijn
variables. -/
inductive SetFormula : ℕ → Type
  | mem {k : ℕ} : Fin k → Fin k → SetFormula k
  | eq {k : ℕ} : Fin k → Fin k → SetFormula k
  | bot {k : ℕ} : SetFormula k
  | imp {k : ℕ} : SetFormula k → SetFormula k → SetFormula k
  | all {k : ℕ} : SetFormula (k + 1) → SetFormula k

/-- Tarski satisfaction for a set-theoretic formula in a structure `(V, mem)`. -/
def SetFormula.Eval {V : Type} (mem : V → V → Prop) :
    ∀ {k : ℕ}, (Fin k → V) → SetFormula k → Prop
  | _, env, .mem i j => mem (env i) (env j)
  | _, env, .eq i j => env i = env j
  | _, _, .bot => False
  | _, env, .imp p q => p.Eval mem env → q.Eval mem env
  | _, env, .all p => ∀ x : V, p.Eval mem (Fin.cases x env)

/-- `e` is empty in `(V, mem)`. -/
def IsEmpty {V : Type} (mem : V → V → Prop) (e : V) : Prop :=
  ∀ z, ¬ mem z e

/-- `p` is the unordered pair `{a, b}` in `(V, mem)`. -/
def IsUPair {V : Type} (mem : V → V → Prop) (a b p : V) : Prop :=
  ∀ z, mem z p ↔ z = a ∨ z = b

/-- `p` is the Kuratowski ordered pair `{{a}, {a, b}}` in `(V, mem)`. -/
def IsOPair {V : Type} (mem : V → V → Prop) (a b p : V) : Prop :=
  ∃ s d, IsUPair mem a a s ∧ IsUPair mem a b d ∧ IsUPair mem s d p

/-- `s` is the von Neumann successor `x ∪ {x}` in `(V, mem)`. -/
def IsSucc {V : Type} (mem : V → V → Prop) (x s : V) : Prop :=
  ∀ z, mem z s ↔ mem z x ∨ z = x

/-- `w` is an inductive set in `(V, mem)`. -/
def IsInductive {V : Type} (mem : V → V → Prop) (w : V) : Prop :=
  (∃ e, mem e w ∧ IsEmpty mem e) ∧
  ∀ x, mem x w → ∃ s, mem s w ∧ IsSucc mem x s

/-- `ω` is the set of finite von Neumann ordinals (minimal inductive set) in `(V, mem)`. -/
def IsOmega {V : Type} (mem : V → V → Prop) (ω : V) : Prop :=
  ∀ n, mem n ω ↔ ∀ w, IsInductive mem w → mem n w

/-- `(V, mem)` is a model of full first-order Zermelo-Fraenkel set theory `ZF` (without the
Axiom of Choice), including the unrestricted Separation and Replacement axiom schemas. -/
def ModelsZF {V : Type} (mem : V → V → Prop) : Prop :=
  (∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) ∧
  (∃ e, IsEmpty mem e) ∧
  (∀ a b, ∃ p, IsUPair mem a b p) ∧
  (∀ x, ∃ u, ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y) ∧
  (∀ x, ∃ p, ∀ z, mem z p ↔ ∀ w, mem w z → mem w x) ∧
  (∃ w, IsInductive mem w) ∧
  (∀ x, (∃ y, mem y x) → ∃ y, mem y x ∧ ∀ z, mem z y → ¬ mem z x) ∧
  (∀ (k : ℕ) (φ : SetFormula (k + 1)) (env : Fin k → V) (a : V),
    ∃ s, ∀ z, mem z s ↔ mem z a ∧ φ.Eval mem (Fin.cases z env)) ∧
  (∀ (k : ℕ) (φ : SetFormula (k + 2)) (env : Fin k → V) (a : V),
    (∀ u, mem u a → ∀ v₁ v₂,
      φ.Eval mem (Fin.cases v₁ (Fin.cases u env)) →
      φ.Eval mem (Fin.cases v₂ (Fin.cases u env)) → v₁ = v₂) →
    ∃ b, ∀ v, mem v b ↔ ∃ u, mem u a ∧ φ.Eval mem (Fin.cases v (Fin.cases u env)))

/-- Internal graph membership `(a, b) ∈ f` in `(V, mem)`. -/
def MapsTo {V : Type} (mem : V → V → Prop) (f a b : V) : Prop :=
  ∃ p, mem p f ∧ IsOPair mem a b p

/-- `f` is an internal function from `A` to `B` in `(V, mem)`. -/
def IsFunc {V : Type} (mem : V → V → Prop) (f A B : V) : Prop :=
  (∀ p, mem p f → ∃ a b, mem a A ∧ mem b B ∧ IsOPair mem a b p) ∧
  ∀ a, mem a A → ∃ b, mem b B ∧ MapsTo mem f a b ∧ ∀ b', MapsTo mem f a b' → b' = b

/-- `f` is an internal injective function from `A` to `B` in `(V, mem)`. -/
def IsInjFunc {V : Type} (mem : V → V → Prop) (f A B : V) : Prop :=
  IsFunc mem f A B ∧
  ∀ a₁ a₂ b, mem a₁ A → mem a₂ A → MapsTo mem f a₁ b → MapsTo mem f a₂ b → a₁ = a₂

/-- `f` is an internal bijective function from `A` to `B` in `(V, mem)`. -/
def IsBijFunc {V : Type} (mem : V → V → Prop) (f A B : V) : Prop :=
  IsInjFunc mem f A B ∧ ∀ b, mem b B → ∃ a, mem a A ∧ MapsTo mem f a b

/-- Choiceless internal cardinality comparison `|A| ≤ |B|` in `(V, mem)`. -/
def CardLE {V : Type} (mem : V → V → Prop) (A B : V) : Prop :=
  ∃ f, IsInjFunc mem f A B

/-- `X` is infinite in `(V, mem)`: `X` is in internal bijection with no `n ∈ ω`. -/
def IsInfiniteSet {V : Type} (mem : V → V → Prop) (ω X : V) : Prop :=
  ¬ ∃ n f, mem n ω ∧ IsBijFunc mem f n X

/-- `I` is the finite interval `[n] = {1, ..., n}` of nonzero finite ordinals `≤ n`. -/
def IsFinInterval {V : Type} (mem : V → V → Prop) (n I : V) : Prop :=
  ∀ x, mem x I ↔ (mem x n ∨ x = n) ∧ ¬ IsEmpty mem x

/-- `F` is a proper filter on `ω` containing the Fréchet (cofinite) filter, in `(V, mem)`. -/
def IsFrechetFilter {V : Type} (mem : V → V → Prop) (ω F : V) : Prop :=
  (∀ S, mem S F → ∀ n, mem n S → mem n ω) ∧
  (∀ e, IsEmpty mem e → ¬ mem e F) ∧
  (∀ S T, mem S F → (∀ n, mem n T → mem n ω) → (∀ n, mem n S → mem n T) → mem T F) ∧
  (∀ S T I, mem S F → mem T F → (∀ n, mem n I ↔ mem n S ∧ mem n T) → mem I F) ∧
  (∀ m S, mem m ω → (∀ n, mem n S ↔ mem n ω ∧ (mem m n ∨ n = m)) → mem S F)

/-- First-order formulas with equality in a signature of `r` binary relation symbols and `k`
free de Bruijn variables. -/
inductive RelFormula (r : ℕ) : ℕ → Type
  | rel {k : ℕ} : Fin r → Fin k → Fin k → RelFormula r k
  | eq {k : ℕ} : Fin k → Fin k → RelFormula r k
  | bot {k : ℕ} : RelFormula r k
  | imp {k : ℕ} : RelFormula r k → RelFormula r k → RelFormula r k
  | all {k : ℕ} : RelFormula r (k + 1) → RelFormula r k

/-- First-order sentences over `r` binary relation symbols. -/
abbrev RelSentence (r : ℕ) : Type := RelFormula r 0

/-- Variable renaming on `RelFormula`. -/
def RelFormula.rename {r : ℕ} : ∀ {k l : ℕ}, (Fin k → Fin l) → RelFormula r k → RelFormula r l
  | _, _, σ, .rel i x y => .rel i (σ x) (σ y)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, _, .bot => .bot
  | _, _, σ, .imp p q => .imp (p.rename σ) (q.rename σ)
  | _, _, σ, .all p => .all (p.rename (Fin.cases 0 (fun j => (σ j).succ)))

/-- Weakening a `RelFormula` by one unused bound variable at index `0`. -/
def RelFormula.wk {r k : ℕ} (p : RelFormula r k) : RelFormula r (k + 1) :=
  p.rename Fin.succ

/-- Standard Hilbert deduction for classical first-order logic with equality over `r` binary
relation symbols. -/
inductive RelDerives {r : ℕ} : ∀ {k : ℕ}, Set (RelFormula r k) → RelFormula r k → Prop
  | ax {k} {Γ : Set (RelFormula r k)} {p} : p ∈ Γ → RelDerives Γ p
  | mp {k} {Γ : Set (RelFormula r k)} {p q} :
      RelDerives Γ (.imp p q) → RelDerives Γ p → RelDerives Γ q
  | gen {k} {Γ : Set (RelFormula r k)} {p : RelFormula r (k + 1)} :
      RelDerives (RelFormula.wk '' Γ) p → RelDerives Γ (.all p)
  | axK {k} {Γ : Set (RelFormula r k)} (p q : RelFormula r k) :
      RelDerives Γ (.imp p (.imp q p))
  | axS {k} {Γ : Set (RelFormula r k)} (p q s : RelFormula r k) :
      RelDerives Γ (.imp (.imp p (.imp q s)) (.imp (.imp p q) (.imp p s)))
  | dne {k} {Γ : Set (RelFormula r k)} (p : RelFormula r k) :
      RelDerives Γ (.imp (.imp (.imp p .bot) .bot) p)
  | allImp {k} {Γ : Set (RelFormula r k)} (p q : RelFormula r (k + 1)) :
      RelDerives Γ (.imp (.all (.imp p q)) (.imp (.all p) (.all q)))
  | allElim {k} {Γ : Set (RelFormula r k)} (p : RelFormula r (k + 1)) (t : Fin k) :
      RelDerives Γ (.imp (.all p) (p.rename (Fin.cases t id)))
  | allIntro {k} {Γ : Set (RelFormula r k)} (p : RelFormula r k) :
      RelDerives Γ (.imp p (.all p.wk))
  | eqRefl {k} {Γ : Set (RelFormula r k)} (x : Fin k) :
      RelDerives Γ (.eq x x)
  | eqSubst {k} {Γ : Set (RelFormula r k)} (p : RelFormula r (k + 1)) (x y : Fin k) :
      RelDerives Γ (.imp (.eq x y)
        (.imp (p.rename (Fin.cases x id)) (p.rename (Fin.cases y id))))
  | nonemp {k} {Γ : Set (RelFormula r k)} :
      RelDerives Γ (.imp (.all .bot) .bot)

/-- Conjunction abbreviation `¬ (p → ¬ q)` on `RelFormula`. -/
def RelFormula.conj {r k : ℕ} (p q : RelFormula r k) : RelFormula r k :=
  .imp (.imp p (.imp q .bot)) .bot

/-- The first-order sentence asserting that binary relation symbol `i` is an equivalence
relation (reflexive, symmetric, and transitive). -/
def eqRelSentence {r : ℕ} (i : Fin r) : RelSentence r :=
  RelFormula.conj (.all (.rel i 0 0))
    (RelFormula.conj
      (.all (.all (.imp (.rel i 1 0) (.rel i 0 1))))
      (.all (.all (.all (.imp (.rel i 2 1) (.imp (.rel i 1 0) (.rel i 2 0)))))))

/-- Membership in `Γ_{er}`: for every binary relation symbol `i` in the signature of `φ`, `φ`
syntactically proves that `i` is an equivalence relation. -/
def InGammaEr {r : ℕ} (φ : RelSentence r) : Prop :=
  ∀ i : Fin r, RelDerives {φ} (eqRelSentence i)

/-- `R` is an internal binary relation on `A` in `(V, mem)`, i.e. `R ⊆ A × A`. -/
def IsBinRelOn {V : Type} (mem : V → V → Prop) (A R : V) : Prop :=
  ∀ p, mem p R → ∃ x y, mem x A ∧ mem y A ∧ IsOPair mem x y p

/-- `u` internally encodes an `r`-tuple `E` of binary relations on `A` as a nested Kuratowski
pair in `(V, mem)`. -/
def EncodesRelTuple {V : Type} (mem : V → V → Prop) (A : V) :
    ∀ {r : ℕ}, (Fin r → V) → V → Prop
  | 0, _, u => IsEmpty mem u
  | _ + 1, E, u =>
      IsBinRelOn mem A (E 0) ∧
      ∃ t, EncodesRelTuple mem A (fun j => E j.succ) t ∧ IsOPair mem (E 0) t u

/-- Tarski satisfaction of `φ : RelFormula r k` on underlying set `A` with internal binary
relations `E : Fin r → V` in `(V, mem)`. -/
def RelFormula.EvalOn {V : Type} (mem : V → V → Prop) (A : V) {r : ℕ} (E : Fin r → V) :
    ∀ {k : ℕ}, (Fin k → V) → RelFormula r k → Prop
  | _, env, .rel i x y => MapsTo mem (E i) (env x) (env y)
  | _, env, .eq x y => env x = env y
  | _, _, .bot => False
  | _, env, .imp p q => p.EvalOn mem A E env → q.EvalOn mem A E env
  | _, env, .all p => ∀ x, mem x A → p.EvalOn mem A E (Fin.cases x env)

/-- `u` is an internal model of `φ : RelSentence r` with underlying set `A` in `(V, mem)`. -/
def IsModelOn {V : Type} (mem : V → V → Prop) (A : V) {r : ℕ} (φ : RelSentence r) (u : V) :
    Prop :=
  ∃ E : Fin r → V, EncodesRelTuple mem A E u ∧ φ.EvalOn mem A E Fin.elim0

/-- Internal isomorphism of two structures `(A, E₁)` and `(A, E₂)` with underlying set `A` in
`(V, mem)`. -/
def AreIsoOn {V : Type} (mem : V → V → Prop) (A : V) {r : ℕ} (u₁ u₂ : V) : Prop :=
  ∃ (E₁ E₂ : Fin r → V) (g : V),
    EncodesRelTuple mem A E₁ u₁ ∧
    EncodesRelTuple mem A E₂ u₂ ∧
    IsBijFunc mem g A A ∧
    ∀ (i : Fin r) (x y x' y' : V),
      mem x A → mem y A → MapsTo mem g x x' → MapsTo mem g y y' →
      (MapsTo mem (E₁ i) x y ↔ MapsTo mem (E₂ i) x' y')

/-- `M` is the internal set `M_A(φ)` of isomorphism types of models of `φ` with underlying set
`A` in `(V, mem)`. -/
def IsIsoTypeSet {V : Type} (mem : V → V → Prop) (A : V) {r : ℕ} (φ : RelSentence r) (M : V) :
    Prop :=
  ∀ c, mem c M ↔
    ∃ u, IsModelOn mem A φ u ∧
      ∀ u', mem u' c ↔ IsModelOn mem A φ u' ∧ AreIsoOn (r := r) mem A u u'

/-- `X` is `Γ_{er}`-species-reflecting to `F` in `(V, mem)`: for all `φ, ψ ∈ Γ_{er}`,
`|M_X(φ)| ≤ |M_X(ψ)|` holds iff `{n ∈ ω : |M_{[n]}(φ)| ≤ |M_{[n]}(ψ)|} ∈ F`. -/
def IsGammaErSpeciesReflecting {V : Type} (mem : V → V → Prop) (ω X F : V) : Prop :=
  ∀ (r₁ : ℕ) (φ : RelSentence r₁) (r₂ : ℕ) (ψ : RelSentence r₂),
    InGammaEr φ → InGammaEr ψ →
    ((∃ M₁ M₂, IsIsoTypeSet mem X φ M₁ ∧ IsIsoTypeSet mem X ψ M₂ ∧ CardLE mem M₁ M₂) ↔
     (∃ S, (∀ n, mem n S ↔ mem n ω ∧
        ∃ I M₁ M₂, IsFinInterval mem n I ∧ IsIsoTypeSet mem I φ M₁ ∧
          IsIsoTypeSet mem I ψ M₂ ∧ CardLE mem M₁ M₂) ∧ mem S F))

/-- Question 1 of MathOverflow 424229: there exists a model of `ZF` containing an infinite
`Γ_{er}`-species-reflecting set. -/
theorem main :
    ∃ (V : Type) (mem : V → V → Prop),
      ModelsZF mem ∧
      ∃ ω X F : V,
        IsOmega mem ω ∧
        IsInfiniteSet mem ω X ∧
        IsFrechetFilter mem ω F ∧
        IsGammaErSpeciesReflecting mem ω X F := by
  sorry

end OMA.S_mo_424229
