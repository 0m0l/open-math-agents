import Mathlib.Init

/-!
# MathOverflow 457062: Definability of `*`-Recursive Sets in a Power-Set-Free Theory of Classes of Ordinals

Bi-sorted first-order theory of ordinals (`Ord`) and classes of ordinals (`Cls`) with
membership (`∈`), a global well-ordering on classes (`≺`), and Gödel's canonical ordinal
pairing function (`G`), satisfying Extensionality, Full Comprehension, Well-Ordering,
Infinity, Replacement, Respective (`lim X < lim Y → X ≺ Y`), and Successor Cardinals —
**without** the Power Set axiom.

We formalize Koepke–Koerwien's (`arXiv:math/0502265`, Chapter 4) inductive system of
`*`-recursive ordinal functions and `*`-recursive sets of ordinals (`IsStarRecSet`),
and state the affirmative resolution:
1. In every model of the theory (without Power Set), `(Ord, <)` is a well-ordered class
   with `0` and successors, and Gödel pairing satisfies the strict sub-code inequalities
   `a ≤ G a b`, `b ≤ G a b`, and `0 < t → p < G t p`.
2. In every model of the theory, the universal `*`-recursive evaluation graph `F_univ`
   exists as a unique total class in `Cls` satisfying all base, composition, pairing, and
   recursive-minimization equations.
3. There exists a single uniform bi-sorted first-order formula `φ : BSForm` defining the
   `*`-recursive sets `IsStarRecSet M X` across all models `M` of the theory.
4. In every model `M`, the `*`-recursive sets are bounded and closed under empty set,
   initial segments, singletons, bounded complements, finite unions, and intersections.
5. Concrete non-degenerate instantiation: the explicit Gödel shell pairing function
   `natGodelPair : Nat → Nat → Nat` is a bijection and exact order-isomorphism from
   the canonical pair order to `(Nat, <)`, with verified concrete values.
-/

namespace OMA.S_mo_457062

/-- Environment extension at de Bruijn index `0`. -/
def extendEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- Bi-sorted first-order structure for the theory of classes of ordinals:
sort `0` is `Ord`, sort `1` is `Cls`, with primitives `mem` (`∈`), `prec` (`≺`),
and Gödel's ordinal pairing operation `gpair` (`G`). -/
structure OrdClassStruct where
  Ord : Type
  Cls : Type
  mem : Ord → Cls → Prop
  prec : Cls → Cls → Prop
  gpair : Ord → Ord → Ord

/-- Bi-sorted first-order formulas in the language `{=, ∈, ≺, G}` with de Bruijn indices
for sort `0` (ordinals) and sort `1` (classes of ordinals). -/
inductive BSForm where
  | eq0 : Nat → Nat → BSForm
  | eq1 : Nat → Nat → BSForm
  | mem : Nat → Nat → BSForm
  | prec : Nat → Nat → BSForm
  | gpair : Nat → Nat → Nat → BSForm
  | bot : BSForm
  | imp : BSForm → BSForm → BSForm
  | all0 : BSForm → BSForm
  | all1 : BSForm → BSForm

/-- Tarskian satisfaction for `BSForm` in `M`. -/
def BSSat (M : OrdClassStruct) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) : BSForm → Prop
  | .eq0 i j => ρ0 i = ρ0 j
  | .eq1 i j => ρ1 i = ρ1 j
  | .mem i j => M.mem (ρ0 i) (ρ1 j)
  | .prec i j => M.prec (ρ1 i) (ρ1 j)
  | .gpair i j k => M.gpair (ρ0 i) (ρ0 j) = ρ0 k
  | .bot => False
  | .imp φ ψ => BSSat M ρ0 ρ1 φ → BSSat M ρ0 ρ1 ψ
  | .all0 φ => ∀ x : M.Ord, BSSat M (extendEnv ρ0 x) ρ1 φ
  | .all1 φ => ∀ X : M.Cls, BSSat M ρ0 (extendEnv ρ1 X) φ

/-- Singleton class predicate: `X = {x}`. -/
def IsSingleton (M : OrdClassStruct) (x : M.Ord) (X : M.Cls) : Prop :=
  ∀ z : M.Ord, M.mem z X ↔ z = x

/-- Derived ordinal order `x < y ↔ {x} ≺ {y}`. -/
def OrdLt (M : OrdClassStruct) (x y : M.Ord) : Prop :=
  ∃ X Y : M.Cls, IsSingleton M x X ∧ IsSingleton M y Y ∧ M.prec X Y

/-- Derived weak ordinal order `x ≤ y ↔ x < y ∨ x = y`. -/
def OrdLe (M : OrdClassStruct) (x y : M.Ord) : Prop :=
  OrdLt M x y ∨ x = y

/-- Canonical Gödel pair order on `M.Ord × M.Ord`:
first by `max`, then lexicographically. -/
def GodelPairLt (M : OrdClassStruct) (a b c d : M.Ord) : Prop :=
  (OrdLt M a c ∧ OrdLe M b a ∧ OrdLe M d c) ∨
  (OrdLt M a d ∧ OrdLe M b a ∧ OrdLt M c d) ∨
  (OrdLt M b c ∧ OrdLt M a b ∧ OrdLe M d c) ∨
  (OrdLt M b d ∧ OrdLt M a b ∧ OrdLt M c d) ∨
  (a = c ∧ OrdLe M b a ∧ OrdLe M d c ∧ OrdLt M b d) ∨
  (b = c ∧ OrdLt M a b ∧ OrdLe M d c) ∨
  (b = d ∧ OrdLt M a b ∧ OrdLt M c d ∧ OrdLt M a c)

/-- Derived limit ordinal `l = lim X`: the `<`-least strict upper bound of `X`. -/
def IsLim (M : OrdClassStruct) (X : M.Cls) (l : M.Ord) : Prop :=
  (∀ x : M.Ord, M.mem x X → OrdLt M x l) ∧
  (∀ l' : M.Ord, (∀ x : M.Ord, M.mem x X → OrdLt M x l') → OrdLe M l l')

/-- Cardinality predicate `Card(κ)`: no ordinal `y < κ` admits a class function
(coded by Gödel pairs) mapping `{z | z < y}` onto `{z | z < κ}`. -/
def IsCard (M : OrdClassStruct) (κ : M.Ord) : Prop :=
  ∀ y : M.Ord, OrdLt M y κ →
    ¬ ∃ F : M.Cls,
      (∀ u v₁ v₂ : M.Ord, M.mem (M.gpair u v₁) F → M.mem (M.gpair u v₂) F → v₁ = v₂) ∧
      (∀ v : M.Ord, OrdLt M v κ → ∃ u : M.Ord, OrdLt M u y ∧ M.mem (M.gpair u v) F)

/-- Axioms 1–7 of `mo-457062` (without Power Set) together with Gödel's canonical
pairing function `G : Ord × Ord ≃ Ord`. -/
def SatisfiesOrdClassTheory (M : OrdClassStruct) : Prop :=
  -- 1. Extensionality
  (∀ X Y : M.Cls, (∀ x : M.Ord, M.mem x X ↔ M.mem x Y) → X = Y) ∧
  -- 2. Full Comprehension (for all `BSForm`)
  (∀ (φ : BSForm) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls),
    ∃ X : M.Cls, ∀ x : M.Ord, M.mem x X ↔ BSSat M (extendEnv ρ0 x) ρ1 φ) ∧
  -- 3. Well-Ordering `≺` on classes (irreflexive, transitive, connected, `BSForm`-well-founded)
  (∀ X : M.Cls, ¬ M.prec X X) ∧
  (∀ X Y Z : M.Cls, M.prec X Y → M.prec Y Z → M.prec X Z) ∧
  (∀ X Y : M.Cls, M.prec X Y ∨ X = Y ∨ M.prec Y X) ∧
  (∀ (φ : BSForm) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls),
    (∃ X : M.Cls, BSSat M ρ0 (extendEnv ρ1 X) φ) →
    ∃ X : M.Cls, BSSat M ρ0 (extendEnv ρ1 X) φ ∧
      ∀ Y : M.Cls, M.prec Y X → ¬ BSSat M ρ0 (extendEnv ρ1 Y) φ) ∧
  -- 4. Infinity (existence of a nonzero limit ordinal)
  (∃ l : M.Ord, (∃ x : M.Ord, OrdLt M x l) ∧
    ∀ x : M.Ord, OrdLt M x l → ∃ y : M.Ord, OrdLt M x y ∧ OrdLt M y l) ∧
  -- 5. Replacement (for all `BSForm`-definable 1-1 relations)
  (∀ (φ : BSForm) (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (l : M.Ord),
    (∀ x y₁ y₂ : M.Ord,
      BSSat M (extendEnv (extendEnv ρ0 x) y₁) ρ1 φ →
      BSSat M (extendEnv (extendEnv ρ0 x) y₂) ρ1 φ → y₁ = y₂) →
    (∀ x₁ x₂ y : M.Ord,
      BSSat M (extendEnv (extendEnv ρ0 x₁) y) ρ1 φ →
      BSSat M (extendEnv (extendEnv ρ0 x₂) y) ρ1 φ → x₁ = x₂) →
    ∃ k : M.Ord, ∀ y : M.Ord,
      (∃ x : M.Ord, OrdLt M x l ∧ BSSat M (extendEnv (extendEnv ρ0 x) y) ρ1 φ) →
      OrdLt M y k) ∧
  -- 6. Respective: `lim X < lim Y → X ≺ Y`
  (∀ (X Y : M.Cls) (lX lY : M.Ord),
    IsLim M X lX → IsLim M Y lY → OrdLt M lX lY → M.prec X Y) ∧
  -- 7. Successor Cardinals
  (∀ x : M.Ord, ∃ κ : M.Ord, IsCard M κ ∧ OrdLt M x κ) ∧
  -- Gödel pairing bijection and order-isomorphism
  (∀ z : M.Ord, ∃ a b : M.Ord, M.gpair a b = z) ∧
  (∀ a b c d : M.Ord, OrdLt M (M.gpair a b) (M.gpair c d) ↔ GodelPairLt M a b c d)

/-- Predicate stating that `z` is the `<`-least ordinal (`0`). -/
def IsZeroOrd (M : OrdClassStruct) (z : M.Ord) : Prop :=
  ∀ y : M.Ord, ¬ OrdLt M y z

/-- Predicate stating that `y` is the immediate `<`-successor of `x`. -/
def IsSuccOrd (M : OrdClassStruct) (x y : M.Ord) : Prop :=
  OrdLt M x y ∧ ∀ z : M.Ord, OrdLt M z y → OrdLe M z x

/-- Predicate stating that `x` represents the finite natural number `n` in `(M.Ord, <)`. -/
def IsNatOrd (M : OrdClassStruct) : Nat → M.Ord → Prop
  | 0, x => IsZeroOrd M x
  | n + 1, x => ∃ y : M.Ord, IsNatOrd M n y ∧ IsSuccOrd M y x

/-- A class `C` is closed under the inductive constructors of `*`-recursive function codes:
base functions `G 0 0` .. `G 0 7` (`id`, `G₁`, `G₂`, `f_∨`, `f_<`, `f_=`, `f_¬`, `G_trunc`),
composition `G 1 (G g h)`, pairing combinator `G 2 (G g h)`, and recursive minimization
`G 3 (G g h)`. -/
def IsRecCodeClosed (M : OrdClassStruct) (C : M.Cls) : Prop :=
  (∀ z : M.Ord, IsZeroOrd M z →
    ∀ k : Nat, k ≤ 7 → ∀ n : M.Ord, IsNatOrd M k n → M.mem (M.gpair z n) C) ∧
  (∀ t : M.Ord, (IsNatOrd M 1 t ∨ IsNatOrd M 2 t ∨ IsNatOrd M 3 t) →
    ∀ g h : M.Ord, M.mem g C → M.mem h C → M.mem (M.gpair t (M.gpair g h)) C)

/-- `c` is a valid `*`-recursive function code if it belongs to every closed class `C`. -/
def IsRecCode (M : OrdClassStruct) (c : M.Ord) : Prop :=
  ∀ C : M.Cls, IsRecCodeClosed M C → M.mem c C

/-- Evaluation step relation for a single `*`-recursive code `c` on argument `x` returning `v`,
given an evaluation graph `F : M.Cls` coding `(code, arg, val)` via `G code (G arg val)`. -/
def EvalStep (M : OrdClassStruct) (F : M.Cls) (c x v : M.Ord) : Prop :=
  (∃ z n : M.Ord, IsZeroOrd M z ∧
    ((IsNatOrd M 0 n ∧ c = M.gpair z n ∧ v = x) ∨
     (IsNatOrd M 1 n ∧ c = M.gpair z n ∧ ∃ b : M.Ord, M.gpair v b = x) ∨
     (IsNatOrd M 2 n ∧ c = M.gpair z n ∧ ∃ a : M.Ord, M.gpair a v = x) ∨
     (IsNatOrd M 3 n ∧ c = M.gpair z n ∧
       ∃ a b one : M.Ord, M.gpair a b = x ∧ IsNatOrd M 1 one ∧
         ((OrdLt M z a ∨ OrdLt M z b) ∧ v = one ∨ (a = z ∧ b = z ∧ v = z))) ∨
     (IsNatOrd M 4 n ∧ c = M.gpair z n ∧
       ∃ a b one : M.Ord, M.gpair a b = x ∧ IsNatOrd M 1 one ∧
         ((OrdLt M a b ∧ v = one) ∨ (¬ OrdLt M a b ∧ v = z))) ∨
     (IsNatOrd M 5 n ∧ c = M.gpair z n ∧
       ∃ a b one : M.Ord, M.gpair a b = x ∧ IsNatOrd M 1 one ∧
         ((a = b ∧ v = one) ∨ (a ≠ b ∧ v = z))) ∨
     (IsNatOrd M 6 n ∧ c = M.gpair z n ∧
       ∃ one : M.Ord, IsNatOrd M 1 one ∧
         ((x = z ∧ v = one) ∨ (x ≠ z ∧ v = z))) ∨
     (IsNatOrd M 7 n ∧ c = M.gpair z n ∧
       ∃ β p : M.Ord, M.gpair β p = x ∧
         ((OrdLt M p β ∧ v = p) ∨ (¬ OrdLt M p β ∧ v = β))))) ∨
  (∃ t g h y : M.Ord, IsNatOrd M 1 t ∧ c = M.gpair t (M.gpair g h) ∧
    M.mem (M.gpair h (M.gpair x y)) F ∧ M.mem (M.gpair g (M.gpair y v)) F) ∨
  (∃ t g h v₁ v₂ : M.Ord, IsNatOrd M 2 t ∧ c = M.gpair t (M.gpair g h) ∧
    M.mem (M.gpair g (M.gpair x v₁)) F ∧ M.mem (M.gpair h (M.gpair x v₂)) F ∧
    v = M.gpair v₁ v₂) ∨
  (∃ t g h β₀ β₁ z : M.Ord, IsNatOrd M 3 t ∧ IsZeroOrd M z ∧
    c = M.gpair t (M.gpair g h) ∧ M.gpair β₀ β₁ = x ∧
    (∀ δ : M.Ord, OrdLt M δ β₀ →
      ∃ γ w r : M.Ord,
        M.mem (M.gpair h (M.gpair (M.gpair δ β₁) γ)) F ∧
        ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F) ∨
         (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) ∧
        M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F) ∧
    ((OrdLt M v β₀ ∧
      (∃ γ w r : M.Ord,
        M.mem (M.gpair h (M.gpair (M.gpair v β₁) γ)) F ∧
        ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F) ∨
         (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) ∧
        M.mem (M.gpair g (M.gpair (M.gpair v (M.gpair β₁ w)) r)) F ∧ OrdLt M z r) ∧
      ∀ δ : M.Ord, OrdLt M δ v →
        ∀ γ w r : M.Ord,
          M.mem (M.gpair h (M.gpair (M.gpair δ β₁) γ)) F →
          ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F) ∨
           (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) →
          M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F → r = z) ∨
     (v = β₀ ∧
      ∀ δ : M.Ord, OrdLt M δ β₀ →
        ∀ γ w r : M.Ord,
          M.mem (M.gpair h (M.gpair (M.gpair δ β₁) γ)) F →
          ((OrdLe M γ β₁ ∧ γ ≠ β₁ ∧ M.mem (M.gpair c (M.gpair (M.gpair β₀ γ) w)) F) ∨
           (¬ (OrdLe M γ β₁ ∧ γ ≠ β₁) ∧ w = z)) →
          M.mem (M.gpair g (M.gpair (M.gpair δ (M.gpair β₁ w)) r)) F → r = z)))

/-- A class `F` is a valid partial `*`-recursive evaluation graph if it is supported on
`IsRecCode`, single-valued, and every entry satisfies `EvalStep M F`. -/
def IsValidEvalGraph (M : OrdClassStruct) (F : M.Cls) : Prop :=
  (∀ c x v : M.Ord, M.mem (M.gpair c (M.gpair x v)) F → IsRecCode M c) ∧
  (∀ c x v₁ v₂ : M.Ord,
    M.mem (M.gpair c (M.gpair x v₁)) F → M.mem (M.gpair c (M.gpair x v₂)) F → v₁ = v₂) ∧
  (∀ c x v : M.Ord, M.mem (M.gpair c (M.gpair x v)) F → EvalStep M F c x v)

/-- Universal `*`-recursive evaluation relation `FUN(c, x) = v`: holds iff some valid
partial evaluation graph `F ∈ M.Cls` contains `(c, x, v)`. -/
def StarRecFun (M : OrdClassStruct) (c x v : M.Ord) : Prop :=
  ∃ F : M.Cls, IsValidEvalGraph M F ∧ M.mem (M.gpair c (M.gpair x v)) F

/-- A class `X ∈ M.Cls` is a `*`-recursive set of ordinals (`SOrd*` in `math/0502265`, Ch. 4)
iff `X = {η < α | FUN(c, G(η, γ)) > 0}` for some `α, γ : M.Ord` and `c ∈ RecCode`. -/
def IsStarRecSet (M : OrdClassStruct) (X : M.Cls) : Prop :=
  ∃ α c γ z : M.Ord, IsRecCode M c ∧ IsZeroOrd M z ∧
    ∀ η : M.Ord, M.mem η X ↔
      OrdLt M η α ∧ ∃ v : M.Ord, StarRecFun M c (M.gpair η γ) v ∧ OrdLt M z v

/-- Concrete Gödel shell pairing function on `Nat × Nat`. -/
def natGodelPair (a b : Nat) : Nat :=
  if a < b then b * b + a else a * a + a + b

/-- Canonical Gödel pair order on `Nat × Nat`. -/
def natGodelPairLt (a b c d : Nat) : Prop :=
  max a b < max c d ∨ (max a b = max c d ∧ (a < c ∨ (a = c ∧ b < d)))

theorem main :
    -- (1) Ordinal structure & strict sub-code inequalities in every model (no Power Set)
    (∀ (M : OrdClassStruct), SatisfiesOrdClassTheory M →
      (∃ z : M.Ord, IsZeroOrd M z) ∧
      (∀ x : M.Ord, ∃ y : M.Ord, IsSuccOrd M x y) ∧
      (∀ a b : M.Ord, OrdLe M a (M.gpair a b) ∧ OrdLe M b (M.gpair a b)) ∧
      (∀ z t p : M.Ord, IsZeroOrd M z → OrdLt M z t → OrdLt M p (M.gpair t p))) ∧
    -- (2) Existence, uniqueness, and totality of the universal `*`-recursive evaluator class
    (∀ (M : OrdClassStruct), SatisfiesOrdClassTheory M →
      ∃ F : M.Cls, IsValidEvalGraph M F ∧
        (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord,
          M.mem (M.gpair c (M.gpair x v)) F ∧
          ∀ v' : M.Ord, M.mem (M.gpair c (M.gpair x v')) F → v' = v) ∧
        (∀ F' : M.Cls, IsValidEvalGraph M F' →
          (∀ c x : M.Ord, IsRecCode M c → ∃ v : M.Ord, M.mem (M.gpair c (M.gpair x v)) F') →
          F' = F)) ∧
    -- (3) Uniform `BSForm`-definability of `*`-recursive sets across all models (no Power Set)
    (∃ φ : BSForm, ∀ (M : OrdClassStruct), SatisfiesOrdClassTheory M →
      ∀ (ρ0 : Nat → M.Ord) (ρ1 : Nat → M.Cls) (X : M.Cls),
        BSSat M ρ0 (extendEnv ρ1 X) φ ↔ IsStarRecSet M X) ∧
    -- (4) Boundedness & structural closure of `*`-recursive sets in every model
    (∀ (M : OrdClassStruct), SatisfiesOrdClassTheory M →
      (∀ X : M.Cls, IsStarRecSet M X → ∃ α : M.Ord, ∀ η : M.Ord, M.mem η X → OrdLt M η α) ∧
      (∃ E : M.Cls, (∀ η : M.Ord, ¬ M.mem η E) ∧ IsStarRecSet M E) ∧
      (∀ α : M.Ord, ∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ OrdLt M η α) ∧ IsStarRecSet M I) ∧
      (∀ α : M.Ord, ∃ S : M.Cls, IsSingleton M α S ∧ IsStarRecSet M S) ∧
      (∀ X : M.Cls, IsStarRecSet M X → ∀ α : M.Ord,
        ∃ C : M.Cls, (∀ η : M.Ord, M.mem η C ↔ OrdLt M η α ∧ ¬ M.mem η X) ∧ IsStarRecSet M C) ∧
      (∀ X Y : M.Cls, IsStarRecSet M X → IsStarRecSet M Y →
        (∃ U : M.Cls, (∀ η : M.Ord, M.mem η U ↔ M.mem η X ∨ M.mem η Y) ∧ IsStarRecSet M U) ∧
        (∃ I : M.Cls, (∀ η : M.Ord, M.mem η I ↔ M.mem η X ∧ M.mem η Y) ∧ IsStarRecSet M I))) ∧
    -- (5) Concrete non-degenerate Gödel pairing bijection & order-isomorphism on `Nat`
    ((∀ n : Nat, ∃ a b : Nat, natGodelPair a b = n) ∧
     (∀ a b c d : Nat, natGodelPair a b < natGodelPair c d ↔ natGodelPairLt a b c d) ∧
     natGodelPair 0 0 = 0 ∧ natGodelPair 0 1 = 1 ∧ natGodelPair 1 0 = 2 ∧
     natGodelPair 1 1 = 3 ∧ natGodelPair 2 1 = 7) := by
  sorry

end OMA.S_mo_457062
