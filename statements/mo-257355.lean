import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose

/-!
# First disagreement can occur at noncardinals
Source: https://mathoverflow.net/questions/257355/what-large-cardinal-axioms-does-the-point-of-first-difference-between-elementary
Credit: @Cameron-Lyons

The cut is precisely the largest limit ordinal below the height at
which the two truncated membership tables coincide. In particular it
does NOT refer to a first differing ordinal value of the embeddings.

We give a general lower bound, with equality for unequal critical
points, and a realization theorem for the equally critical case.
All limits between the critical point and its image occur under the
local lifting conditions below, even with a fixed action on all
ordinals. This includes the noncardinal kappa + omega.

The external relative-consistency argument in the proof header obtains
these local hypotheses from I3 by a reverse Easton iteration of Cohen
forcing. A node at level n is a partial elementary map on a rank
segment, obtained from an initial target generic. No full embeddings or
agreements between distinct maps are required in the hypotheses. A
node must admit one further lift, and at the first step one can vary
the target Cohen predicate on any bounded band above the fixed part.
The proof assembles the maps and produces the exact cuts.

We use Mathlib's cumulative hierarchy. Maps are total functions with
only their values below the indicated height used. Formula is ordinary
finite first-order syntax with de Bruijn variables. Its quantifiers
range over the full V at height L.
-/

namespace OMA.S_mo_257355

open Set Function Order
open scoped Classical ZFSet

noncomputable section

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}

inductive Formula where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (p : Formula)

def truth (L : O) : Formula → List Z → Prop
  | .eq i j, v => ∃ x, v[i]? = some x ∧ v[j]? = some x
  | .mem i j, v => ∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ x ∈ y
  | .neg p, v => ¬ truth L p v
  | .conj p q, v => truth L p v ∧ truth L q v
  | .ex p, v => ∃ x ∈ V_ L, truth L p (x :: v)

def elementaryOn (L δ : O) (j : Z → Z) :=
  (∀ x ∈ V_ δ, j x ∈ V_ L) ∧
  ∀ (p : Formula) (v : List Z), (∀ x ∈ v, x ∈ V_ δ) →
    (truth L p (v.map j) ↔ truth L p v)

def critical (j : Z → Z) (κ : O) :=
  (∀ x ∈ V_ κ, j x = x) ∧ κ.toZFSet ∈ j κ.toZFSet

def rankMap (L κ : O) (j : Z → Z) := κ < L ∧ elementaryOn L L j ∧ critical j κ

def agree (j k : Z → Z) (δ : O) :=
  ∀ x ∈ V_ δ, ∀ y ∈ V_ δ, (y ∈ j x ↔ y ∈ k x)

def cut (L : O) (j k : Z → Z) (θ : O) :=
  IsGreatest {δ | δ < L ∧ IsSuccLimit δ ∧ agree j k δ} θ

def realizes (L κ θ : O) :=
  ∃ j k, rankMap L κ j ∧ rankMap L κ k ∧
    (∀ α : O, α < L → j α.toZFSet = k α.toZFSet) ∧ cut L j k θ ∧
    ∃ x ∈ V_ (succ (succ θ)), ∃ y ∈ V_ (succ (succ θ)), ¬ (y ∈ j x ↔ y ∈ k x)

def liftingTree (L κ ρ : O) :=
  (Ordinal.omega0 : O) ≤ κ ∧ κ + Ordinal.omega0 < ρ ∧ ρ < L ∧ IsSuccLimit ρ ∧
  ∃ (δ : ℕ → O) (T : ℕ → Set (Z → Z)) (g : Z) (action : O → Z),
    δ 0 = ρ ∧ Monotone δ ∧ (∀ n, δ n < L) ∧ (∀ α < L, ∃ n, α < δ n) ∧
    g ⊆ V_ κ ∧ action κ = ρ.toZFSet ∧
    (∀ n, ∀ j ∈ T n, elementaryOn L (δ n) j ∧
      (∀ x ∈ V_ κ, j x = x) ∧ (∀ α < δ n, j α.toZFSet = action α)) ∧
    (∀ n, ∀ j ∈ T n, ∃ k ∈ T (n + 1), ∀ x ∈ V_ (δ n), k x = j x) ∧
    (∀ β < ρ, ∀ S : Set Z, ∃ j ∈ T 0,
      ∀ y ∈ V_ β, y ∉ V_ κ → (y ∈ j g ↔ y ∈ S))

theorem main :
    (∀ (L κ μ θ : O) (j k : Z → Z), rankMap L κ j → rankMap L μ k →
      IsSuccLimit κ → IsSuccLimit μ → cut L j k θ →
      min κ μ ≤ θ ∧ (κ ≠ μ → θ = min κ μ)) ∧
    (∀ L κ ρ, liftingTree L κ ρ →
      (∀ θ, IsSuccLimit θ → κ ≤ θ → θ < ρ → realizes L κ θ) ∧
      (¬ (κ + Ordinal.omega0).IsInitial ∧ realizes L κ (κ + Ordinal.omega0))) := by
  sorry

end

end OMA.S_mo_257355
