import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.ZFC.Basic

/-!
# Does Solovay's Sigma-construction preserve properness?

Source: MathOverflow question 271397 (Noah Schweber, 2017-06-04).

Let `M` be a countable transitive model of `ZFC`, let `P, Q ∈ M` be forcing notions, and let
`nu ∈ M` be a `Q`-name for a real (`r ⊆ ω`). Suppose `G` is `P`-generic over `M` and `r ∈ M[G]`
is a real such that `nu[H] = r` for some filter `H` which is `Q`-generic over `M`. Assuming `P`
is proper in `M` and `Q` is proper in `M[G]`, does there always exist a proper forcing extension
`M[G][J]` of `M[G]` containing some filter `J' ⊆ Q` which is `Q`-generic over `M` and satisfies
`nu[J'] = r`?
-/

namespace OMA.S_mo_271397

universe u

/-- First-order formulas in the language `{=, ∈}` with `n` free de Bruijn variables. -/
inductive SetFormula : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → SetFormula n
  | mem {n : ℕ} : Fin n → Fin n → SetFormula n
  | not {n : ℕ} : SetFormula n → SetFormula n
  | imp {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n + 1) → SetFormula n

/-- Relativized Tarski satisfaction of a `{=, ∈}`-formula in a structure `(M, ∈)`. -/
def SetFormula.Holds (M : Set ZFSet.{u}) :
    {n : ℕ} → SetFormula n → (Fin n → ZFSet.{u}) → Prop
  | _, .eq i j, env => env i = env j
  | _, .mem i j, env => env i ∈ env j
  | _, .not phi, env => ¬ phi.Holds M env
  | _, .imp phi psi, env => phi.Holds M env → psi.Holds M env
  | _, .all phi, env => ∀ x ∈ M, phi.Holds M (Fin.cons x env)

/-- A collection of sets `M` is transitive if every element of an element of `M` lies in `M`. -/
def IsTransitiveSet (M : Set ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ x, y ∈ M

/-- Full first-order `ZFC` axioms for a transitive collection `M` of sets (Extensionality and
Foundation hold automatically in `ZFSet` for every transitive `M`). -/
def IsZFCModel (M : Set ZFSet.{u}) : Prop :=
  (∅ : ZFSet.{u}) ∈ M ∧
  (∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M) ∧
  (∀ x ∈ M, ZFSet.sUnion x ∈ M) ∧
  (∀ x ∈ M, ∃ p ∈ M, ∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ x) ∧
  ZFSet.omega ∈ M ∧
  (∀ (k : ℕ) (phi : SetFormula (k + 1)) (params : Fin k → ZFSet.{u}),
    (∀ i, params i ∈ M) →
    ∀ a ∈ M, ∃ s ∈ M, ∀ x, x ∈ s ↔ x ∈ a ∧ phi.Holds M (Fin.cons x params)) ∧
  (∀ (k : ℕ) (phi : SetFormula (k + 2)) (params : Fin k → ZFSet.{u}),
    (∀ i, params i ∈ M) →
    ∀ a ∈ M,
      (∀ x ∈ a, ∀ y₁ ∈ M, ∀ y₂ ∈ M,
        phi.Holds M (Fin.cons x (Fin.cons y₁ params)) →
        phi.Holds M (Fin.cons x (Fin.cons y₂ params)) → y₁ = y₂) →
      ∃ b ∈ M, ∀ y, y ∈ b ↔ y ∈ M ∧
        ∃ x ∈ a, phi.Holds M (Fin.cons x (Fin.cons y params))) ∧
  (∀ a ∈ M,
    (∀ x ∈ a, x ≠ ∅) →
    (∀ x ∈ a, ∀ y ∈ a, x ≠ y → ∀ z, ¬ (z ∈ x ∧ z ∈ y)) →
    ∃ c ∈ M, ∀ x ∈ a, ∃! z, z ∈ x ∧ z ∈ c)

/-- `M` is a countable transitive model of `ZFC`. -/
def IsCTM (M : Set ZFSet.{u}) : Prop :=
  M.Countable ∧ IsTransitiveSet M ∧ IsZFCModel M

/-- A forcing notion `P = ⟨X, le⟩` is a partially ordered set with a greatest element `1`
(under the standard convention that `p ≤ q`, i.e. `⟨p, q⟩ ∈ le`, means `p` extends `q`). -/
def IsForcingPoset (P : ZFSet.{u}) : Prop :=
  ∃ X le : ZFSet.{u},
    P = X.pair le ∧
    (∀ z ∈ le, ∃ p ∈ X, ∃ q ∈ X, z = p.pair q) ∧
    (∀ p ∈ X, p.pair p ∈ le) ∧
    (∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p.pair q ∈ le → q.pair r ∈ le → p.pair r ∈ le) ∧
    (∀ p ∈ X, ∀ q ∈ X, p.pair q ∈ le → q.pair p ∈ le → p = q) ∧
    (∃ top ∈ X, ∀ p ∈ X, p.pair top ∈ le)

/-- Membership `p ∈ X` in the underlying set of a forcing notion `P = ⟨X, le⟩`. -/
def PosetMem (P p : ZFSet.{u}) : Prop :=
  ∃ X le : ZFSet.{u}, P = X.pair le ∧ p ∈ X

/-- Extension relation `p ≤ q` (`p` is at least as strong as `q`) in `P = ⟨X, le⟩`. -/
def PosetLe (P p q : ZFSet.{u}) : Prop :=
  ∃ X le : ZFSet.{u}, P = X.pair le ∧ p ∈ X ∧ q ∈ X ∧ p.pair q ∈ le

/-- `D` is dense in the forcing notion `P`. -/
def IsDense (P D : ZFSet.{u}) : Prop :=
  (∀ p ∈ D, PosetMem P p) ∧
  ∀ p, PosetMem P p → ∃ q ∈ D, PosetLe P q p

/-- `G` is a filter on the forcing notion `P` (nonempty, upward closed, downward directed). -/
def IsPosetFilter (P G : ZFSet.{u}) : Prop :=
  (∀ p ∈ G, PosetMem P p) ∧
  (∃ p, p ∈ G) ∧
  (∀ p ∈ G, ∀ q, PosetMem P q → PosetLe P p q → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, PosetLe P r p ∧ PosetLe P r q)

/-- `G` is `P`-generic over `M` if `G` is a filter on `P` meeting every dense `D ∈ M`. -/
def IsGeneric (M : Set ZFSet.{u}) (P G : ZFSet.{u}) : Prop :=
  IsPosetFilter P G ∧ ∀ D ∈ M, IsDense P D → ∃ p, p ∈ G ∧ p ∈ D

/-- `tau` is a `P`-name: every element of `tau` is an ordered pair `⟨sigma, p⟩` with `sigma` a
`P`-name and `p` a condition in `P`. -/
inductive IsPName (P : ZFSet.{u}) : ZFSet.{u} → Prop
  | intro (tau : ZFSet.{u})
      (hpair : ∀ z ∈ tau, ∃ sigma p : ZFSet.{u}, PosetMem P p ∧ z = sigma.pair p)
      (hrec : ∀ sigma p : ZFSet.{u}, sigma.pair p ∈ tau → IsPName P sigma) :
      IsPName P tau

/-- Valuation relation `tau[G] = val` of a name `tau` by a filter `G`, uniquely determined by
the recursive equation `tau[G] = { sigma[G] : ∃ p ∈ G, ⟨sigma, p⟩ ∈ tau }`. -/
def EvalNameRel (G tau val : ZFSet.{u}) : Prop :=
  ∃ R : ZFSet.{u} → ZFSet.{u} → Prop,
    R tau val ∧
    ∀ t v, R t v →
      (∀ sigma, ∀ p ∈ G, sigma.pair p ∈ t → ∃ w, R sigma w) ∧
      (∀ y, y ∈ v ↔ ∃ sigma, ∃ p ∈ G, sigma.pair p ∈ t ∧ R sigma y)

/-- The generic extension `M[G] = { tau[G] : tau ∈ M is a P-name }`. -/
def GenExt (M : Set ZFSet.{u}) (P G : ZFSet.{u}) : Set ZFSet.{u} :=
  { x | ∃ tau ∈ M, IsPName P tau ∧ EvalNameRel G tau x }

/-- A set-theoretic real, represented as a subset of `ω`. -/
def IsReal (r : ZFSet.{u}) : Prop :=
  r ⊆ ZFSet.omega

/-- `nu` is a `Q`-name for a real over `M`. -/
def IsRealName (M : Set ZFSet.{u}) (Q nu : ZFSet.{u}) : Prop :=
  IsPName Q nu ∧
  ∀ H : ZFSet.{u}, IsGeneric M Q H → ∀ r, EvalNameRel H nu r → IsReal r

/-- Set-theoretic function `f : A → B` as a functional graph of Kuratowski ordered pairs. -/
def IsFunc (f A B : ZFSet.{u}) : Prop :=
  (∀ z ∈ f, ∃ a ∈ A, ∃ b ∈ B, z = a.pair b) ∧
  ∀ a ∈ A, ∃! b, a.pair b ∈ f

/-- A set `a` is countable in `M` if `a = ∅` or `M` contains a surjection `f : ω → a`. -/
def IsCountableIn (M : Set ZFSet.{u}) (a : ZFSet.{u}) : Prop :=
  a = ∅ ∨ ∃ f ∈ M, IsFunc f ZFSet.omega a ∧ ∀ y ∈ a, ∃ n ∈ ZFSet.omega, n.pair y ∈ f

/-- `a ∈ ([X]^{≤ℵ₀})^M`: `a` is a subset of `X` in `M` that is countable in `M`. -/
def IsCountableSubsetIn (M : Set ZFSet.{u}) (X a : ZFSet.{u}) : Prop :=
  a ∈ M ∧ a ⊆ X ∧ IsCountableIn M a

/-- `C` is closed and unbounded (club) in `([X]^{≤ℵ₀})^M`: `C ⊆ ([X]^{≤ℵ₀})^M` is cofinal under
`⊆` and closed under unions of increasing `ω`-chains in `M`. -/
def IsClubIn (M : Set ZFSet.{u}) (X C : ZFSet.{u}) : Prop :=
  C ∈ M ∧
  (∀ b ∈ C, IsCountableSubsetIn M X b) ∧
  (∀ a, IsCountableSubsetIn M X a → ∃ b ∈ C, a ⊆ b) ∧
  (∀ seq ∈ M, IsFunc seq ZFSet.omega C →
    (∀ m ∈ ZFSet.omega, ∀ n ∈ ZFSet.omega, m ∈ n →
      ∀ bm bn, m.pair bm ∈ seq → n.pair bn ∈ seq → bm ⊆ bn) →
    ∃ u ∈ C, ∀ x, x ∈ u ↔
      ∃ n ∈ ZFSet.omega, ∃ bn, n.pair bn ∈ seq ∧ x ∈ bn)

/-- `S` is stationary in `([X]^{≤ℵ₀})^M` if `S ⊆ ([X]^{≤ℵ₀})^M` meets every club in
`([X]^{≤ℵ₀})^M`. -/
def IsStationaryIn (M : Set ZFSet.{u}) (X S : ZFSet.{u}) : Prop :=
  S ∈ M ∧
  (∀ a ∈ S, IsCountableSubsetIn M X a) ∧
  ∀ C, IsClubIn M X C → ∃ a, a ∈ S ∧ a ∈ C

/-- Shelah properness (Jech, Definition 31.1): `P` is proper in `M` if for every uncountable set
`X ∈ M`, forcing with `P` over `M` preserves every stationary subset of `([X]^{≤ℵ₀})^M`. -/
def IsProperIn (M : Set ZFSet.{u}) (P : ZFSet.{u}) : Prop :=
  ∀ X ∈ M, ¬ IsCountableIn M X →
  ∀ S, IsStationaryIn M X S →
  ∀ G : ZFSet.{u}, IsGeneric M P G →
    IsStationaryIn (GenExt M P G) X S

/-- Does properness of `P` in `M` and of `Q` in `M[G]` always allow a real `r ∈ M[G]` realized
as `nu[H]` for some `Q`-generic `H` over `M` to be recovered as `nu[J'] = r` for some
`Q`-generic `J'` over `M` inside a proper forcing extension `M[G][J]` of `M[G]`? -/
theorem main :
    ∀ (M : Set ZFSet.{u}), IsCTM M →
    ∀ P ∈ M, IsForcingPoset P → IsProperIn M P →
    ∀ Q ∈ M, IsForcingPoset Q →
    ∀ nu ∈ M, IsRealName M Q nu →
    ∀ (G : ZFSet.{u}), IsGeneric M P G →
    IsProperIn (GenExt M P G) Q →
    ∀ r ∈ GenExt M P G, IsReal r →
    (∃ H : ZFSet.{u}, IsGeneric M Q H ∧ EvalNameRel H nu r) →
    ∃ R ∈ GenExt M P G, IsForcingPoset R ∧
      IsProperIn (GenExt M P G) R ∧
      ∃ J : ZFSet.{u}, IsGeneric (GenExt M P G) R J ∧
        ∃ J' ∈ GenExt (GenExt M P G) R J,
          IsGeneric M Q J' ∧ EvalNameRel J' nu r := by
  sorry

end OMA.S_mo_271397
