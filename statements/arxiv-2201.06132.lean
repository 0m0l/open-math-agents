import Mathlib

/-!
# Depth, width, and closedness/perfectness of the depth zone (Lemma 2)

Source: https://arxiv.org/abs/2201.06132 (Section 2, `\begin{lemma}\label{depth}`,
`two-triang0720.tex` lines 407-445)
Credit: @yhay81

Claim: Let `f` be a Lipschitz function defined on a non-singular Hölder triangle `T`, and let `γ`
be an interior arc of `T` splitting `T = T' ∪ T''` with `T' ∩ T'' = {γ}`. Then either
`μ_{T'}(γ, f) = μ_{T''}(γ, f)` and `ν_T(γ, f) = μ_T(γ, f)`, or
`ν_T(γ, f) = max(μ_{T'}(γ, f), μ_{T''}(γ, f)) > μ_T(γ, f)`. In both cases, the depth zone
`D_T(γ, f)` is a closed perfect zone.

Conventions:
- We abstract the space of arcs `V(T)` of a non-singular Hölder triangle (Definitions 2, 7, 8, 9,
  10, 11 of the paper) as a linearly ordered type `V` equipped with a nonnegative tangency order
  `tord : V → V → EReal` (using `EReal` so `sInf` forms a complete lattice) satisfying:
  1. `0 ≤ tord a b`, `tord a a = ⊤`, `tord a b = ⊤ → a = b`, and `tord a b = tord b a`,
  2. the non-Archimedean (ultrametric) inequality `min (tord a b) (tord b c) ≤ tord a c`,
  3. interval monotonicity `a ≤ b → b ≤ c → tord a c = min (tord a b) (tord b c)`,
  4. the intermediate-value property of `tord` along sub-triangles: whenever `a < b` and
     `tord a b < r` with `r : ℝ`, there exist `c ∈ (a, b)` with `tord a c = r` and `d ∈ (a, b)`
     with `tord d b = r`, and
  5. the splitting property: whenever `a < b` and `tord a b < ⊤`, there exists `c ∈ (a, b)` with
     `tord a c = tord a b` and `tord c b = tord a b`.
- A sub-triangle `T(a, b)` (`a ≤ b`) corresponds to the closed order interval `Set.Icc a b`.
- A zone is a nonempty order-convex subset `Z ⊆ V`; its order is `zoneOrder tord Z = sInf {tord a b | a, b ∈ Z}`.
- `IsClosedZone tord Z` means `Z` is a singleton or attains `zoneOrder tord Z` at some pair in `Z`.
- `IsPerfectZone tord Z` means `Z` is a singleton or every pair in `Z` lies in the generic arcs
  `G(T(a, b))` of some sub-triangle `T(a, b)` with `Set.Icc a b ⊆ Z`.
- `ordF : V → EReal` assigns to each arc `λ` the order `ord_λ f`. The left, right, and full
  width zones `W_{T'}(γ, f)`, `W_{T''}(γ, f)`, `W_T(γ, f)` and the depth zone `D_T(γ, f)` are
  defined verbatim from Definition 11 (`\label{q-zone}`).
- Closedness of the one-sided width zones `W_{T'}(γ, f)` and `W_{T''}(γ, f)` (Lemma 1,
  `\label{width zone is closed}`, invoked in the proof of Lemma 2) is passed as an explicit
  hypothesis rather than re-deriving o-minimal definability.
- The conclusion states the exact dichotomy for `ν_T(γ, f)` against `μ_{T'}(γ, f)`,
  `μ_{T''}(γ, f)`, `μ_T(γ, f)`, together with `IsZone (depthZone ...)`,
  `IsClosedZone tord (depthZone ...)`, and `IsPerfectZone tord (depthZone ...)`.

Not stated here: Lemma 1 (`\label{width zone is closed}`), o-minimal definability of arcs, and
the pizza decomposition/classification theorems in Sections 3-5.
-/

namespace OMA.S_arxiv_2201_06132

/-- A subset of a linearly ordered arc space is a zone if it is nonempty and order-convex. -/
def IsZone {V : Type} [LinearOrder V] (Z : Set V) : Prop :=
  Z.Nonempty ∧ ∀ a ∈ Z, ∀ b ∈ Z, ∀ c : V, a ≤ c → c ≤ b → c ∈ Z

/-- The order `μ(Z) = inf_{a, b ∈ Z} tord(a, b)` of a set of arcs. -/
noncomputable def zoneOrder {V : Type} (tord : V → V → EReal) (Z : Set V) : EReal :=
  sInf {r : EReal | ∃ a ∈ Z, ∃ b ∈ Z, r = tord a b}

/-- A zone is closed if it is a singleton or attains its order at some pair of arcs in `Z`. -/
def IsClosedZone {V : Type} (tord : V → V → EReal) (Z : Set V) : Prop :=
  (∃ a : V, Z = {a}) ∨ ∃ a ∈ Z, ∃ b ∈ Z, tord a b = zoneOrder tord Z

/-- An arc `λ` is generic in the sub-triangle `T(a, b)` (`a < b`). -/
def IsGenericIn {V : Type} [LinearOrder V] (tord : V → V → EReal)
    (a b lam : V) : Prop :=
  a < b ∧ a ≤ lam ∧ lam ≤ b ∧ tord lam a = tord lam b

/-- A zone is perfect if it is a singleton or any two of its arcs are generic in a common
sub-triangle contained in the zone. -/
def IsPerfectZone {V : Type} [LinearOrder V] (tord : V → V → EReal) (Z : Set V) : Prop :=
  (∃ a : V, Z = {a}) ∨
    ∀ x ∈ Z, ∀ y ∈ Z, ∃ a b : V,
      Set.Icc a b ⊆ Z ∧ IsGenericIn tord a b x ∧ IsGenericIn tord a b y

/-- The width zone `W_S(γ, f)` inside an order-convex ambient triangle `S`. -/
def widthZone {V : Type} [LinearOrder V] (ordF : V → EReal) (S : Set V) (γ : V) : Set V :=
  {lam ∈ S | ∀ x ∈ Set.Icc (min γ lam) (max γ lam), ordF x = ordF γ}

/-- The depth zone `D_T(γ, f)` of `γ` with respect to `ordF`. -/
def depthZone {V : Type} [LinearOrder V] (tord : V → V → EReal)
    (ordF : V → EReal) (γ : V) : Set V :=
  {γ} ∪ {lam : V | ∃ a b : V,
    (∀ x ∈ Set.Icc a b, ordF x = ordF γ) ∧
    IsGenericIn tord a b γ ∧ IsGenericIn tord a b lam}

theorem main :
    ∀ (V : Type) [LinearOrder V]
      (tord : V → V → EReal) (ordF : V → EReal) (γ : V),
      (∀ a b : V, (0 : EReal) ≤ tord a b) →
      (∀ a : V, tord a a = ⊤) →
      (∀ a b : V, tord a b = ⊤ → a = b) →
      (∀ a b : V, tord a b = tord b a) →
      (∀ a b c : V, min (tord a b) (tord b c) ≤ tord a c) →
      (∀ a b c : V, a ≤ b → b ≤ c → tord a c = min (tord a b) (tord b c)) →
      (∀ a b : V, ∀ r : ℝ, a < b → tord a b < (r : EReal) →
        (∃ c : V, a < c ∧ c < b ∧ tord a c = (r : EReal)) ∧
        (∃ d : V, a < d ∧ d < b ∧ tord d b = (r : EReal))) →
      (∀ a b : V, a < b → tord a b < ⊤ →
        ∃ c : V, a < c ∧ c < b ∧ tord a c = tord a b ∧ tord c b = tord a b) →
      IsClosedZone tord (widthZone ordF {x | x ≤ γ} γ) →
      IsClosedZone tord (widthZone ordF {x | γ ≤ x} γ) →
      let muL := zoneOrder tord (widthZone ordF {x | x ≤ γ} γ)
      let muR := zoneOrder tord (widthZone ordF {x | γ ≤ x} γ)
      let muT := zoneOrder tord (widthZone ordF Set.univ γ)
      let nuT := zoneOrder tord (depthZone tord ordF γ)
      ((muL = muR ∧ nuT = muT) ∨ (nuT = max muL muR ∧ muT < nuT)) ∧
      IsZone (depthZone tord ordF γ) ∧
      IsClosedZone tord (depthZone tord ordF γ) ∧
      IsPerfectZone tord (depthZone tord ordF γ) := by
  sorry

end OMA.S_arxiv_2201_06132
