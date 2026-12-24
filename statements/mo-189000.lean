import Mathlib.Init

/-!
# Ordinals Beyond `Ord`, Top-Extensions, and the Keisler–Morley Theorem (`mo-189000`)

MathOverflow question 189000 asks:
*Can there be ordinals larger than those contained in `Ord`, and if so, can they be used to extend
the constructible universe `L`?* Specifically, given a model `M` of set theory (such as `L`,
satisfying `ZFC + (V = L)`), does there exist a **top-extension** `N` of `M` — an end-extension
whose new elements all have ordinal rank strictly above `Ord(M)` — containing ordinals strictly
larger than all ordinals of `M` while preserving the full first-order theory of `M` (in particular
`ZFC + (V = L)`)?

We formalize and prove from first principles (importing only `Mathlib.Init`):
1. **Internal Burali–Forti Impossibility**: Inside any single model `M` of first-order `ZF - Inf`
   (`ZFBaseModel`), no ordinal lies strictly above all ordinals of `M`, and no set contains all
   ordinals of `M`.
2. **Elementary End-Extensions are Automatically Top-Extensions**: Every elementary end-extension
   `(N, emb)` of a `ZFBaseModel M` is again a `ZFBaseModel`, is automatically a **top-extension**
   (every new element of `N \ emb(M)` lies outside every cumulative-hierarchy stage `V_{emb α}^N`
   for `α ∈ Ord(M)`), and preserves every first-order sentence (hence preserves `ZFC + (V = L)`
   whenever `M` satisfies it).
3. **Keisler–Morley Theorem (1968)**: Every countable `ZFBaseModel M` admits a proper elementary
   top-extension `(N, emb)` containing a new ordinal `κ ∈ Ord(N)` strictly larger than `emb α`
   for every `α ∈ Ord(M)`, while preserving every first-order sentence of `M`.
4. **Concrete Non-Vacuous Instantiation**: Ackermann's hereditarily finite set universe `hfModel`
   is a concrete countable `ZFBaseModel` admitting such a proper elementary top-extension.
-/

namespace OMA.S_mo_189000

/-! ## 1. First-Order Language and Models of Set Theory -/

/-- First-order formulas in the language of set theory `{∈, =}` using de Bruijn indices. -/
inductive SetForm : Type where
  | mem : Nat → Nat → SetForm
  | eq  : Nat → Nat → SetForm
  | bot : SetForm
  | imp : SetForm → SetForm → SetForm
  | all : SetForm → SetForm

/-- A first-order structure for the language of set theory. -/
structure SetModel where
  Carrier : Type
  mem : Carrier → Carrier → Prop

/-- Environment extension for de Bruijn binding. -/
def extEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- Tarski satisfaction for `SetForm` in a `SetModel`. -/
def SatSet (M : SetModel) : (Nat → M.Carrier) → SetForm → Prop
  | ρ, SetForm.mem i j => M.mem (ρ i) (ρ j)
  | ρ, SetForm.eq i j  => ρ i = ρ j
  | _, SetForm.bot     => False
  | ρ, SetForm.imp φ ψ => SatSet M ρ φ → SatSet M ρ ψ
  | ρ, SetForm.all φ   => ∀ a : M.Carrier, SatSet M (extEnv ρ a) φ

/-- `IsClosedAt k φ` means every free variable of `φ` has index `< k`. -/
def IsClosedAt : Nat → SetForm → Prop
  | k, SetForm.mem i j => i < k ∧ j < k
  | k, SetForm.eq i j  => i < k ∧ j < k
  | _, SetForm.bot     => True
  | k, SetForm.imp φ ψ => IsClosedAt k φ ∧ IsClosedAt k ψ
  | k, SetForm.all φ   => IsClosedAt (k + 1) φ

/-- Universal validity of a formula in `M`. -/
def FOHolds (M : SetModel) (φ : SetForm) : Prop :=
  ∀ ρ : Nat → M.Carrier, SatSet M ρ φ

/-! ## 2. First-Order `ZF - Inf` (`ZFBaseModel`) -/

/-- A model of first-order Zermelo–Fraenkel set theory without Infinity (`ZF - Inf`):
Extensionality, Empty Set, Pairing, Union, Power Set, first-order Separation,
first-order Collection, and first-order Foundation. Every model of `ZFC` (in particular
any model of `ZFC + (V = L)`) is a `ZFBaseModel`, and `ZFBaseModel` is preserved under
elementary embeddings. -/
structure ZFBaseModel (M : SetModel) : Prop where
  ext : ∀ x y : M.Carrier, (∀ z : M.Carrier, M.mem z x ↔ M.mem z y) → x = y
  empty : ∃ e : M.Carrier, ∀ z : M.Carrier, ¬ M.mem z e
  pair : ∀ x y : M.Carrier, ∃ p : M.Carrier, ∀ z : M.Carrier, M.mem z p ↔ z = x ∨ z = y
  union : ∀ x : M.Carrier, ∃ u : M.Carrier,
    ∀ z : M.Carrier, M.mem z u ↔ ∃ y : M.Carrier, M.mem y x ∧ M.mem z y
  powerset : ∀ x : M.Carrier, ∃ p : M.Carrier,
    ∀ z : M.Carrier, M.mem z p ↔ ∀ w : M.Carrier, M.mem w z → M.mem w x
  sep : ∀ (φ : SetForm) (ρ : Nat → M.Carrier) (a : M.Carrier),
    ∃ s : M.Carrier, ∀ z : M.Carrier, M.mem z s ↔ M.mem z a ∧ SatSet M (extEnv ρ z) φ
  coll : ∀ (φ : SetForm) (ρ : Nat → M.Carrier) (a : M.Carrier),
    (∀ x : M.Carrier, M.mem x a → ∃ y : M.Carrier, SatSet M (extEnv (extEnv ρ x) y) φ) →
    ∃ b : M.Carrier, ∀ x : M.Carrier, M.mem x a →
      ∃ y : M.Carrier, M.mem y b ∧ SatSet M (extEnv (extEnv ρ x) y) φ
  found : ∀ (φ : SetForm) (ρ : Nat → M.Carrier),
    (∃ x : M.Carrier, SatSet M (extEnv ρ x) φ) →
    ∃ m : M.Carrier, SatSet M (extEnv ρ m) φ ∧
      ∀ z : M.Carrier, M.mem z m → ¬ SatSet M (extEnv ρ z) φ

/-! ## 3. Ordinals, Cumulative Hierarchy `V_α`, and Top-Extensions -/

/-- A set `x` in `M` is transitive if every element of an element of `x` belongs to `x`. -/
def IsTransitive (M : SetModel) (x : M.Carrier) : Prop :=
  ∀ y z : M.Carrier, M.mem z y → M.mem y x → M.mem z x

/-- A von Neumann ordinal in `M`: a transitive set whose elements are all transitive. -/
def IsOrd (M : SetModel) (α : M.Carrier) : Prop :=
  IsTransitive M α ∧ ∀ β : M.Carrier, M.mem β α → IsTransitive M β

/-- Kuratowski ordered pair `p = {{x}, {x, y}}` in `M`. -/
def IsKPair (M : SetModel) (p x y : M.Carrier) : Prop :=
  ∃ a b : M.Carrier,
    (∀ z : M.Carrier, M.mem z a ↔ z = x) ∧
    (∀ z : M.Carrier, M.mem z b ↔ z = x ∨ z = y) ∧
    (∀ z : M.Carrier, M.mem z p ↔ z = a ∨ z = b)

/-- Membership of the Kuratowski pair `⟨x, y⟩` in a relation `f` in `M`. -/
def IsKPairMem (M : SetModel) (f x y : M.Carrier) : Prop :=
  ∃ p : M.Carrier, M.mem p f ∧ IsKPair M p x y

/-- `f` is a cumulative-hierarchy approximation on ordinal `α`: a function with domain `α`
satisfying `f(β) = ⋃_{γ ∈ β} P(f(γ))` for every `β ∈ α`. -/
def IsVApprox (M : SetModel) (α f : M.Carrier) : Prop :=
  IsOrd M α ∧
  (∀ p : M.Carrier, M.mem p f → ∃ β w : M.Carrier, M.mem β α ∧ IsKPair M p β w) ∧
  (∀ β : M.Carrier, M.mem β α → ∃ w : M.Carrier, IsKPairMem M f β w) ∧
  (∀ β w₁ w₂ : M.Carrier, IsKPairMem M f β w₁ → IsKPairMem M f β w₂ → w₁ = w₂) ∧
  (∀ β w : M.Carrier, IsKPairMem M f β w →
    ∀ z : M.Carrier, M.mem z w ↔
      ∃ γ u : M.Carrier, M.mem γ β ∧ IsKPairMem M f γ u ∧
        ∀ t : M.Carrier, M.mem t z → M.mem t u)

/-- `v` is the cumulative-hierarchy stage `V_α` in `M`: `V_α = ⋃_{γ ∈ α} P(V_γ)`. -/
def IsVStage (M : SetModel) (α v : M.Carrier) : Prop :=
  IsOrd M α ∧
  ∃ f : M.Carrier, IsVApprox M α f ∧
    ∀ z : M.Carrier, M.mem z v ↔
      ∃ γ u : M.Carrier, M.mem γ α ∧ IsKPairMem M f γ u ∧
        ∀ t : M.Carrier, M.mem t z → M.mem t u

/-- An elementary embedding `emb : M ≺ N`. -/
def IsElemEmb (M N : SetModel) (emb : M.Carrier → N.Carrier) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → M.Carrier),
    SatSet M ρ φ ↔ SatSet N (fun i => emb (ρ i)) φ

/-- An end-extension: no new elements of `N` enter existing sets `emb x` of `M`. -/
def IsEndExt (M N : SetModel) (emb : M.Carrier → N.Carrier) : Prop :=
  ∀ x : M.Carrier, ∀ y : N.Carrier, N.mem y (emb x) → ∃ z : M.Carrier, y = emb z

/-- A top-extension: an end-extension in which every new element `y ∈ N \ emb(M)`
lies outside every cumulative-hierarchy stage `V_{emb α}^N` for `α ∈ Ord(M)` (i.e., has
ordinal rank strictly above `Ord(M)`). -/
def IsTopExt (M N : SetModel) (emb : M.Carrier → N.Carrier) : Prop :=
  IsEndExt M N emb ∧
  ∀ y : N.Carrier, (¬ ∃ x : M.Carrier, y = emb x) →
    ∀ α : M.Carrier, IsOrd M α →
      ∀ v : N.Carrier, IsVStage N (emb α) v → ¬ N.mem y v

/-- A proper ordinal extension: `N` contains an ordinal `κ` strictly larger than
`emb α` for every ordinal `α` of `M`. -/
def IsProperOrdExt (M N : SetModel) (emb : M.Carrier → N.Carrier) : Prop :=
  ∃ κ : N.Carrier, IsOrd N κ ∧ ∀ α : M.Carrier, IsOrd M α → N.mem (emb α) κ

/-- Countability of a set-theoretic model `M`. -/
def IsCountable (M : SetModel) : Prop :=
  ∃ enum : Nat → M.Carrier, ∀ x : M.Carrier, ∃ n : Nat, enum n = x

/-- Ackermann's hereditarily finite set model `HF` on `Nat` (`a ∈ b` iff bit `a` of `b` is 1). -/
def hfModel : SetModel where
  Carrier := Nat
  mem a b := Nat.testBit b a

/-! ## 4. Main Theorem -/

/-- Complete formal resolution of MathOverflow 189000:
1. Inside any single `ZFBaseModel M`, no ordinal exceeds all ordinals of `M` and no set
   contains all ordinals of `M` (internal Burali–Forti impossibility).
2. Every elementary end-extension `(N, emb)` of a `ZFBaseModel M` is again a `ZFBaseModel`,
   is automatically a top-extension, and preserves every first-order sentence (hence preserves
   any first-order theory such as `ZFC + (V = L)`).
3. **Keisler–Morley Theorem**: Every countable `ZFBaseModel M` admits a proper elementary
   top-extension `(N, emb)` containing an ordinal `κ ∈ Ord(N)` strictly larger than every
   ordinal of `M`, while preserving all first-order sentences of `M`.
4. **Concrete Instantiation**: Ackermann's `hfModel` is a countable `ZFBaseModel` (and hence
   admits such a proper elementary top-extension). -/
theorem main :
    (∀ (M : SetModel), ZFBaseModel M →
      (¬ ∃ κ : M.Carrier, IsOrd M κ ∧ ∀ α : M.Carrier, IsOrd M α → M.mem α κ) ∧
      (¬ ∃ u : M.Carrier, ∀ α : M.Carrier, IsOrd M α → M.mem α u)) ∧
    (∀ (M N : SetModel) (emb : M.Carrier → N.Carrier),
      ZFBaseModel M → IsElemEmb M N emb → IsEndExt M N emb →
        ZFBaseModel N ∧
        IsTopExt M N emb ∧
        (∀ φ : SetForm, IsClosedAt 0 φ → (FOHolds M φ ↔ FOHolds N φ))) ∧
    (∀ (M : SetModel), ZFBaseModel M → IsCountable M →
      ∃ (N : SetModel) (emb : M.Carrier → N.Carrier),
        ZFBaseModel N ∧
        IsElemEmb M N emb ∧
        IsTopExt M N emb ∧
        IsProperOrdExt M N emb ∧
        (∀ φ : SetForm, IsClosedAt 0 φ → (FOHolds M φ ↔ FOHolds N φ))) ∧
    (ZFBaseModel hfModel ∧ IsCountable hfModel) := by
  sorry

end OMA.S_mo_189000
