import Mathlib.ModelTheory.Semantics

/-!
# Can we have such a sequence of external automorphisms?

Source: https://mathoverflow.net/questions/386467

Working in a suitable extension of `ZF` — and more strongly, an extension of `ZF` with Global
Choice — can there be an external sequence of automorphisms `(j_n)_{n ∈ ω}` (not appearing in
instances of Separation or Replacement) moving ranks downward so that for some limit stage `V_α`
with `α = β + γ` for some countable limit ordinal `γ`, every `n ∈ ℕ` satisfies `j_n(α) < α`,
`V_{j_n(α)} ⊊ V_α`, and `V_{j_n(α)+1} ⊊ V_{j_{n+1}(α)+1}`, with
`⋃_{n ∈ ℕ} V_{j_n(α)+1} = V_α`?

We formalize `ZF` with Global Choice (including the full Separation and Replacement schemas with
parameters) in the first-order language `{∈, σ}` of binary membership and a unary global choice
operation `σ`. Note that every `{∈, σ}`-automorphism `j_n` with `j_n(α) ∈ α` is automatically
nontrivial and external, and restricting to `{∈}` simultaneously satisfies the plain `ZF`
version.
-/

namespace OMA.S_mo_386467

open FirstOrder

/-- The sole function symbol is a unary global choice operation `σ`. -/
inductive ChoiceSymbol : ℕ → Type
  | choice : ChoiceSymbol 1

/-- The sole relation symbol is binary membership `∈`. -/
inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The first-order language `{∈, σ}` of set theory with a global choice function. -/
def globalChoiceLanguage : Language where
  Functions := ChoiceSymbol
  Relations := MembershipSymbol

/-- Interpretation of membership `x ∈ y` in a `globalChoiceLanguage`-structure `M`. -/
def IsMem (M : Type*) [globalChoiceLanguage.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := globalChoiceLanguage) MembershipSymbol.mem ![x, y]

/-- Interpretation of the global choice function `σ(x)` in `M`. -/
def choiceFn (M : Type*) [globalChoiceLanguage.Structure M] (x : M) : M :=
  Language.Structure.funMap (L := globalChoiceLanguage) ChoiceSymbol.choice ![x]

/-- `e` has no elements in `M`. -/
def IsEmptySet (M : Type*) [globalChoiceLanguage.Structure M] (e : M) : Prop :=
  ∀ z : M, ¬ IsMem M z e

/-- Inclusion `x ⊆ y` in `M`. -/
def IsSubsetSet (M : Type*) [globalChoiceLanguage.Structure M] (x y : M) : Prop :=
  ∀ z : M, IsMem M z x → IsMem M z y

/-- Strict inclusion `x ⊊ y` in `M`. -/
def IsProperSubsetSet (M : Type*) [globalChoiceLanguage.Structure M] (x y : M) : Prop :=
  IsSubsetSet M x y ∧ ∃ z : M, IsMem M z y ∧ ¬ IsMem M z x

/-- `p` is the unordered pair `{a, b}` in `M`. -/
def IsUnorderedPair (M : Type*) [globalChoiceLanguage.Structure M] (p a b : M) : Prop :=
  ∀ z : M, IsMem M z p ↔ z = a ∨ z = b

/-- `q` is the Kuratowski ordered pair `{{a}, {a, b}}` in `M`. -/
def IsOrderedPair (M : Type*) [globalChoiceLanguage.Structure M] (q a b : M) : Prop :=
  ∃ s p : M, IsUnorderedPair M s a a ∧ IsUnorderedPair M p a b ∧ IsUnorderedPair M q s p

/-- `f` contains the Kuratowski ordered pair `(a, b)` in `M`. -/
def HasOrderedPair (M : Type*) [globalChoiceLanguage.Structure M] (f a b : M) : Prop :=
  ∃ q : M, IsMem M q f ∧ IsOrderedPair M q a b

/-- `f` is the graph of a function with domain `x` in `M`. -/
def IsFunctionOn (M : Type*) [globalChoiceLanguage.Structure M] (f x : M) : Prop :=
  (∀ q : M, IsMem M q f → ∃ a b : M, IsMem M a x ∧ IsOrderedPair M q a b) ∧
  (∀ a : M, IsMem M a x → ∃ b : M, HasOrderedPair M f a b ∧
    ∀ b' : M, HasOrderedPair M f a b' → b' = b)

/-- `f` is the graph of a bijection from `x` onto `y` in `M`. -/
def IsBijectionSet (M : Type*) [globalChoiceLanguage.Structure M] (f x y : M) : Prop :=
  IsFunctionOn M f x ∧
  (∀ a b : M, HasOrderedPair M f a b → IsMem M b y) ∧
  (∀ a₁ a₂ b : M, HasOrderedPair M f a₁ b → HasOrderedPair M f a₂ b → a₁ = a₂) ∧
  (∀ b : M, IsMem M b y → ∃ a : M, IsMem M a x ∧ HasOrderedPair M f a b)

/-- `x` is a transitive set in `M`. -/
def IsTransitiveSet (M : Type*) [globalChoiceLanguage.Structure M] (x : M) : Prop :=
  ∀ y z : M, IsMem M y x → IsMem M z y → IsMem M z x

/-- `α` is a von Neumann ordinal in `M`: a transitive set of transitive sets. -/
def IsVonNeumannOrdinal (M : Type*) [globalChoiceLanguage.Structure M] (α : M) : Prop :=
  IsTransitiveSet M α ∧ ∀ y : M, IsMem M y α → IsTransitiveSet M y

/-- `s` is the ordinal successor `α ∪ {α}` of `α` in `M`. -/
def IsSuccessorSet (M : Type*) [globalChoiceLanguage.Structure M] (s α : M) : Prop :=
  ∀ z : M, IsMem M z s ↔ IsMem M z α ∨ z = α

/-- `α` is a (nonzero) limit ordinal in `M`. -/
def IsLimitOrdinal (M : Type*) [globalChoiceLanguage.Structure M] (α : M) : Prop :=
  IsVonNeumannOrdinal M α ∧ (∃ y : M, IsMem M y α) ∧
    ¬ ∃ k : M, IsVonNeumannOrdinal M k ∧ IsSuccessorSet M α k

/-- `w` is the first infinite ordinal `ω` in `M`. -/
def IsOmegaSet (M : Type*) [globalChoiceLanguage.Structure M] (w : M) : Prop :=
  IsLimitOrdinal M w ∧
    ∀ m : M, IsMem M m w → (∃ y : M, IsMem M y m) →
      ∃ k : M, IsVonNeumannOrdinal M k ∧ IsSuccessorSet M m k

/-- `γ` is a countable limit ordinal in `M`: a limit ordinal in bijection with `ω` in `M`. -/
def IsCountableLimitOrdinal (M : Type*) [globalChoiceLanguage.Structure M] (γ : M) : Prop :=
  IsLimitOrdinal M γ ∧ ∃ w f : M, IsOmegaSet M w ∧ IsBijectionSet M f w γ

/-- Ordinal addition `α = β + γ` in `M`: `β ≤ α` and `γ` is order-isomorphic (in `M`) to the
half-open ordinal interval `[β, α) = {δ ∈ α | β ≤ δ}`. -/
def IsOrdinalSum (M : Type*) [globalChoiceLanguage.Structure M] (α β γ : M) : Prop :=
  IsVonNeumannOrdinal M α ∧ IsVonNeumannOrdinal M β ∧ IsVonNeumannOrdinal M γ ∧
  (IsMem M β α ∨ β = α) ∧
  ∃ d f : M,
    (∀ δ : M, IsMem M δ d ↔ IsMem M δ α ∧ (IsMem M β δ ∨ β = δ)) ∧
    IsBijectionSet M f γ d ∧
    (∀ ξ₁ ξ₂ δ₁ δ₂ : M, IsMem M ξ₁ γ → IsMem M ξ₂ γ →
      HasOrderedPair M f ξ₁ δ₁ → HasOrderedPair M f ξ₂ δ₂ →
      (IsMem M ξ₁ ξ₂ ↔ IsMem M δ₁ δ₂))

/-- `v` is the von Neumann hierarchy stage `V_α` in `M`, witnessed by the transfinite recursion
`V_∅ = ∅`, `V_{η+1} = 𝒫(V_η)`, and `V_λ = ⋃_{η < λ} V_η` for limit `λ` along `dom = α ∪ {α}`. -/
def IsVonNeumannStage (M : Type*) [globalChoiceLanguage.Structure M] (α v : M) : Prop :=
  IsVonNeumannOrdinal M α ∧
  ∃ dom h : M,
    IsSuccessorSet M dom α ∧
    IsFunctionOn M h dom ∧
    HasOrderedPair M h α v ∧
    (∀ ξ w : M, IsMem M ξ dom → HasOrderedPair M h ξ w →
      (IsEmptySet M ξ → IsEmptySet M w) ∧
      (∀ η u : M, IsVonNeumannOrdinal M η → IsSuccessorSet M ξ η →
        HasOrderedPair M h η u → ∀ z : M, IsMem M z w ↔ IsSubsetSet M z u) ∧
      (IsLimitOrdinal M ξ →
        ∀ z : M, IsMem M z w ↔
          ∃ η u : M, IsMem M η ξ ∧ HasOrderedPair M h η u ∧ IsMem M z u))

/-- The axioms of first-order `ZF` with Global Choice (`ZFCσ`), including full Separation and
Replacement schemas (with parameters) over `globalChoiceLanguage`. -/
def ModelsZFGlobalChoice (M : Type*) [globalChoiceLanguage.Structure M] : Prop :=
  (∀ x y : M, (∀ z : M, IsMem M z x ↔ IsMem M z y) → x = y) ∧
  (∃ e : M, IsEmptySet M e) ∧
  (∀ a b : M, ∃ p : M, IsUnorderedPair M p a b) ∧
  (∀ a : M, ∃ u : M, ∀ z : M, IsMem M z u ↔ ∃ b : M, IsMem M b a ∧ IsMem M z b) ∧
  (∀ a : M, ∃ p : M, ∀ z : M, IsMem M z p ↔ IsSubsetSet M z a) ∧
  (∃ w : M, (∃ e : M, IsEmptySet M e ∧ IsMem M e w) ∧
    ∀ x : M, IsMem M x w → ∃ s : M, IsSuccessorSet M s x ∧ IsMem M s w) ∧
  (∀ a : M, (∃ y : M, IsMem M y a) →
    ∃ y : M, IsMem M y a ∧ ∀ z : M, ¬ (IsMem M z y ∧ IsMem M z a)) ∧
  (∀ (k : ℕ) (φ : globalChoiceLanguage.BoundedFormula Empty (k + 1)) (p : Fin k → M) (a : M),
    ∃ b : M, ∀ x : M, IsMem M x b ↔
      IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc p x)) ∧
  (∀ (k : ℕ) (φ : globalChoiceLanguage.BoundedFormula Empty (k + 2)) (p : Fin k → M) (a : M),
    (∀ x : M, IsMem M x a → ∀ y₁ y₂ : M,
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₁) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₂) → y₁ = y₂) →
    ∃ b : M, ∀ y : M, IsMem M y b ↔
      ∃ x : M, IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)) ∧
  (∀ x : M, (∃ y : M, IsMem M y x) → IsMem M (choiceFn M x) x)

theorem main :
  ∃ (M : Type) (_ : Nonempty M) (inst : globalChoiceLanguage.Structure M),
    let _ : globalChoiceLanguage.Structure M := inst
    ModelsZFGlobalChoice M ∧
    ∃ (j : ℕ → (M ≃[globalChoiceLanguage] M))
      (α β γ vα : M) (vj vjSucc : ℕ → M),
      IsLimitOrdinal M α ∧
      IsVonNeumannOrdinal M β ∧
      IsCountableLimitOrdinal M γ ∧
      IsOrdinalSum M α β γ ∧
      IsVonNeumannStage M α vα ∧
      (∀ n : ℕ,
        IsMem M (j n α) α ∧
        IsVonNeumannStage M (j n α) (vj n) ∧
        IsProperSubsetSet M (vj n) vα ∧
        (∃ s : M, IsSuccessorSet M s (j n α) ∧ IsVonNeumannStage M s (vjSucc n)) ∧
        IsProperSubsetSet M (vjSucc n) (vjSucc (n + 1))) ∧
      (∀ x : M, IsMem M x vα ↔ ∃ n : ℕ, IsMem M x (vjSucc n)) := by
  sorry

end OMA.S_mo_386467
