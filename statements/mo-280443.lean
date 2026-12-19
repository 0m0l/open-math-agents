import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
/-!
# Six exact counts for tuples and unions of edge-disjoint labeled trees and forests
Source: https://mathoverflow.net/questions/280443
Credit: @cryhartjp

The six questions ask for exact counts. The right-hand sides below are explicit
coefficient expressions in finite products on the complete labeled graph.
Only the statement is filed here: no solution lemma is included.
In Q6 both conventions are stated. Marking every component freely introduces
an extra factor n versus not marking the first (spanning-tree) layer; the
second convention matches the source's displayed G₁(n).
Fin n labels the vertices; the map from these to [n] just adds one.
-/




section






namespace EdgeDisjointUnion
variable {V : Type*} [DecidableEq V]
open Finset
def delta (g : Finset V → ℤ) (T : Finset V) : ℤ :=
  ∑ A ∈ T.powerset, (-1 : ℤ) ^ (T.card - A.card) * g A

end EdgeDisjointUnion




namespace EdgeDisjointUnion
open Finset
variable {V : Type*} [LinearOrder V]

def incident (E : Finset (V×V)) (S : Finset V) : Finset (V×V) :=
  E.filter fun e => e.1 ∈ S ∨ e.2 ∈ S

def link (v w : V) := if v<w then (v,w) else (w,v)

end EdgeDisjointUnion



namespace EdgeDisjointUnion
open Finset
open scoped BigOperators




end EdgeDisjointUnion

namespace EdgeDisjointUnion
open Finset Polynomial
open scoped BigOperators
variable {α J : Type*} [DecidableEq α] [DecidableEq J] [Fintype J]

def fiber (tag : α → J) (F : Finset α) (j : J) : Finset α := F.filter (fun e => tag e = j)

def locals (tag : α → J) (F : Finset α) (allow : J → ℕ → Prop) [DecidableRel allow] (j : J) :=
    (fiber tag F j).powerset.filter (fun R => allow j R.card)

def eligible (tag : α → J) (F : Finset α) (allow : J → ℕ → Prop) [DecidableRel allow] :=
    F.powerset.filter (fun S => ∀ j, allow j (fiber tag S j).card)

noncomputable def binomialBlock (m : ℕ) (ok : ℕ → Prop) [DecidablePred ok] : ℤ[X] :=
    ∑ b ∈ range (m+1), if ok b then C (m.choose b : ℤ) * X^b else 0

end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset Polynomial
open scoped BigOperators
variable {α J : Type*} [DecidableEq α] [DecidableEq J] [Fintype J]

end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset Polynomial
open scoped BigOperators
variable {α J Cfg : Type*} [DecidableEq α] [DecidableEq J] [Fintype J] [Fintype Cfg]
end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V]
def graphUniverse (V : Type*) [Fintype V] [LinearOrder V] : Finset (V × V) :=
    univ.filter (fun e => e.1 < e.2)

def inside (T : Finset V) : Finset (V × V) :=
    (graphUniverse V).filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)

def rowTag (T : Finset V) (e : V × V) : Option T :=
    if h : e.1 ∈ T then some ⟨e.1,h⟩
    else if h : e.2 ∈ T then some ⟨e.2,h⟩
    else none

def graphLink (v w : V) : V × V := if v<w then (v,w) else (w,v)

def present (U : Finset (V × V)) := graphUniverse V \ U

end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V]
def internalEdges (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

abbrev Kind (d : ℕ) := Option (Fin (d-2))

instance kindFintype (d : ℕ) : Fintype (Kind d) := inferInstanceAs (Fintype (Option (Fin (d-2))))
instance kindDecEq (d : ℕ) : DecidableEq (Kind d) := inferInstanceAs (DecidableEq (Option (Fin (d-2))))

def kindMatches (k d : ℕ) (c : Kind d) (degree : ℕ) : Prop :=
  match c with
  | none => degree < k
  | some t => degree = k+t.val

instance matchDec (k d : ℕ) (c : Kind d) (degree : ℕ) : Decidable (kindMatches k d c degree) :=
  match c with
  | none => inferInstanceAs (Decidable (degree < k))
  | some t => inferInstanceAs (Decidable (degree = k+t.val))

def surplus {d : ℕ} (c : Kind d) : ℕ :=
  match c with
  | none => 0
  | some t => t.val

def mark (k d : ℕ) (U : Finset (V × V)) : Finset V :=
    univ.filter (fun v => (incident (present U) {v}).card + 3 ≤ k+d)

def passRestricted (k d : ℕ) (U : Finset (V × V)) (A : Finset V) : Prop :=
    ∀ S ∈ A.powerset, 0 < S.card → S.card ≤ d-1 → k*S.card ≤ (incident (present U) S).card

instance passDec (k d : ℕ) (U : Finset (V × V)) (A : Finset V) :
    Decidable (passRestricted k d U A) := by unfold passRestricted; infer_instance

noncomputable def localPass (d : ℕ) (T : Finset V) (F : Finset (V × V)) (c : T → Kind d)
    (A : Finset V) : Prop :=
  (∀ v : T, v.val ∈ A → c v ≠ none) ∧
  (∀ S ∈ A.powerset, 0 < S.card → S.card ≤ d-1 →
    (inside S \ F).card ≤ ∑ v : T, if v.val ∈ S then surplus (c v) else 0)

end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V]
def arboricityTest (k : ℕ) (U : Finset (V × V)) : Prop :=
  ∀ R ∈ (univ : Finset V).powerset, 0 < R.card →
    (internalEdges (present U) R).card ≤ k*(R.card-1)

instance arboricityTestDecidable (k : ℕ) (U : Finset (V×V)) : Decidable (arboricityTest k U) := by
  unfold arboricityTest
  infer_instance



end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset Polynomial
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V]
def rowAllow (k d : ℕ) (T : Finset V) (F : Finset (V × V))
    (c : T → Kind d) (j : Option T) (b : ℕ) : Prop :=
  match j with
  | none => True
  | some v => kindMatches k d (c v) (Fintype.card V - 1 - ((incident F {v.val}).card + b))

instance rowAllowDec (k d : ℕ) (T : Finset V) (F : Finset (V × V))
    (c : T → Kind d) (j : Option T) (b : ℕ) : Decidable (rowAllow k d T F c j b) :=
  match j with
  | none => isTrue trivial
  | some v => matchDec k d (c v) _

noncomputable def localWeight (d : ℕ) (T : Finset V) (F : Finset (V × V))
    (c : T → Kind d) : ℤ := by
  classical
  exact delta (fun A => if localPass d T F c A then 1 else 0) T

noncomputable def markedCoeffSum (V : Type*) [Fintype V] [LinearOrder V] (k d D : ℕ) : ℤ := by
  classical
  exact ∑ T ∈ (univ : Finset V).powerset,
    ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
      localWeight d T F c *
       ((X : ℤ[X])^F.card *
          ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
            (rowAllow k d T F c j)).coeff D




end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset Polynomial
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V]
def deficiency (V : Type*) [Fintype V] (d : ℕ) : ℕ := d*(Fintype.card V-1)/2

noncomputable def explicitTruncatedSum (V : Type*) [Fintype V] [LinearOrder V] (k d : ℕ) : ℤ := by
  classical
  exact ∑ T ∈ ((univ : Finset V).powerset.filter (fun T => T.card < 3*d)),
      ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d, localWeight d T F c *
        ((X : ℤ[X])^F.card *
          ((1+X) ^ (Fintype.card V - T.card).choose 2 *
            ∏ v : T, binomialBlock (Fintype.card V - T.card)
              (rowAllow k d T F c (some v)))).coeff (deficiency V d)

end EdgeDisjointUnion
namespace EdgeDisjointUnion
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]



end EdgeDisjointUnion



















open Finset Fintype SimpleGraph Function

namespace NashWilliamsTutte

variable {V : Type*}


section Exchange

variable (G : SimpleGraph V) {k : ℕ}


def ValidForests (F : Fin k → SimpleGraph V) : Prop :=
  (∀ i, F i ≤ G ∧ (F i).IsAcyclic) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)


noncomputable def totalEdges (F : Fin k → SimpleGraph V) : ℕ := ∑ i, (F i).edgeSet.ncard


def Uncovered (F : Fin k → SimpleGraph V) (u v : V) : Prop := G.Adj u v ∧ ∀ j, ¬ (F j).Adj u v



def ExchangeStep (F F' : Fin k → SimpleGraph V) : Prop :=
  ∃ i u v x y, Uncovered G F u v ∧ (F i).Adj x y ∧
    ((F i).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic ∧
    F' = update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)

variable {G}

end Exchange

section Core

variable {G : SimpleGraph V} {k : ℕ}



def exchangeGraph (G : SimpleGraph V) (F₀ : Fin k → SimpleGraph V) : SimpleGraph V where
  Adj a b := ∃ F, Relation.ReflTransGen (ExchangeStep G) F₀ F ∧ Uncovered G F a b
  symm := ⟨fun _ _ ⟨F, h, hu⟩ ↦ ⟨F, h, hu.1.symm, fun j h' ↦ hu.2 j h'.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu⟩ ↦ hu.1.ne rfl⟩

variable [Finite V] {F₀ : Fin k → SimpleGraph V} (hF₀ : ValidForests G F₀)
  (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G F → totalEdges F ≤ totalEdges F₀)
end Core




end NashWilliamsTutte































open Finset Fintype SimpleGraph

namespace NashWilliamsTutte





end NashWilliamsTutte



namespace EdgeDisjointUnion
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]
def pairGraph (F : Finset (V × V)) (hF : F ⊆ graphUniverse V) : SimpleGraph V where
  Adj x y := (x,y) ∈ F ∨ (y,x) ∈ F
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (lt_irrefl x) ((mem_filter.mp (hF (h.elim id id))).2)⟩

end EdgeDisjointUnion



namespace EdgeDisjointUnion
open Finset SimpleGraph NashWilliamsTutte
variable {V : Type*} [Fintype V] [LinearOrder V]
def HasKTrees (k : ℕ) (F : Finset (V × V)) : Prop :=
  ∃ hF : F ⊆ graphUniverse V, ∃ T : Fin k → SimpleGraph V,
    (∀ i, T i ≤ pairGraph F hF ∧ (T i).IsTree) ∧
    pairGraph F hF = ⨆ i, T i ∧ Pairwise (fun i j => Disjoint (T i) (T j))

noncomputable instance (k : ℕ) : DecidablePred (@HasKTrees V _ _ k) := Classical.decPred _

end EdgeDisjointUnion



namespace EdgeDisjointUnion
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]


noncomputable def sk (V : Type*) [Fintype V] [LinearOrder V] (k : ℕ) : ℕ :=
  (((graphUniverse V).powersetCard (k*(Fintype.card V-1))).filter
      (HasKTrees k)).card

end EdgeDisjointUnion








open Finset Fintype SimpleGraph Function NashWilliamsTutte

namespace ColorCappedForests
variable {V : Type*}

section Exchange

variable (G : SimpleGraph V) {k : ℕ} (C : Fin k → SimpleGraph V)


def ValidForests (F : Fin k → SimpleGraph V) : Prop :=
  (∀ i, F i ≤ G ⊓ C i ∧ (F i).IsAcyclic) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)


noncomputable def totalEdges (F : Fin k → SimpleGraph V) : ℕ := ∑ i, (F i).edgeSet.ncard


def Uncovered (F : Fin k → SimpleGraph V) (u v : V) : Prop := G.Adj u v ∧ ∀ j, ¬ (F j).Adj u v



def ExchangeStep (F F' : Fin k → SimpleGraph V) : Prop :=
  ∃ i u v x y, Uncovered G F u v ∧ (C i).Adj u v ∧ (F i).Adj x y ∧
    ((F i).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic ∧
    F' = update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)

variable {G C}

end Exchange

section Core

variable {G : SimpleGraph V} {k : ℕ} {C : Fin k → SimpleGraph V}



def exchangeGraph (G : SimpleGraph V) (C : Fin k → SimpleGraph V) (F₀ : Fin k → SimpleGraph V) : SimpleGraph V where
  Adj a b := ∃ F, Relation.ReflTransGen (ExchangeStep G C) F₀ F ∧ Uncovered G F a b
  symm := ⟨fun _ _ ⟨F, h, hu⟩ ↦ ⟨F, h, hu.1.symm, fun j h' ↦ hu.2 j h'.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu⟩ ↦ hu.1.ne rfl⟩

variable [Finite V] {F₀ : Fin k → SimpleGraph V} (hF₀ : ValidForests G C F₀)
  (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G C F → totalEdges F ≤ totalEdges F₀)
end Core



end ColorCappedForests



open Finset Fintype SimpleGraph Function NashWilliamsTutte

namespace ColorCappedForests
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}


noncomputable def budget (f : Fin k → V → V) : ℕ :=
  ∑ i, (Nat.card V - (univ.image (f i)).card)


def profiled (G : SimpleGraph V) (C : Fin k → SimpleGraph V) (f : Fin k → V → V) :
    SimpleGraph V where
  Adj a b := G.Adj a b ∧ ∀ i, (C i).Adj a b → f i a = f i b
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun i hi => (h.2 i hi.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩


end ColorCappedForests



namespace KalaiDistinct
open Finset SimpleGraph ColorCappedForests NashWilliamsTutte
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}

abbrev Plan (V : Type*) (k : ℕ) := Fin k → Finset V
abbrev Labeling (V : Type*) (k : ℕ) := Fin k → V → V


def permitted (S : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def EdgesNeeded (S : Plan V k) : ℕ := ∑ i, ((S i).card - 1)
def TotalEdges (V : Type*) [Fintype V] (k : ℕ) : ℕ := ∑ i : Fin k, (Fintype.card V - (i : ℕ) - 1)

def Combined (G : SimpleGraph V) (S : Plan V k) : Prop :=
  ∃ T : Fin k → SimpleGraph V,
    (∀ i, T i ≤ G ⊓ permitted (S i) ∧ ((T i).induce ((S i : Finset V) : Set V)).IsTree) ∧
    Pairwise (fun i j => Disjoint (T i) (T j)) ∧ (G = ⨆ i, T i)

noncomputable def plans (V : Type*) [Fintype V] [LinearOrder V] (k : ℕ) : Finset (Plan V k) := by
  classical
  exact univ.filter (fun S => ∀ i, (S i).card = Fintype.card V - (i : ℕ))


def profileMask (S : Plan V k) (f : Labeling V k) : Finset (V × V) :=
  (EdgeDisjointUnion.graphUniverse V).filter (fun e =>
    ∀ i, e.1 ∈ S i → e.2 ∈ S i → f i e.1 = f i e.2)

end KalaiDistinct



namespace KalaiDistinct
open Finset MvPolynomial
open scoped BigOperators

section Coeff
variable {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]



noncomputable def expVec (n : ℕ) (a : J → ℕ) : Option J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => j.elim n a

noncomputable def edgePoly (B : J → Finset E) (e : E) : MvPolynomial (Option J) ℤ :=
  monomial (expVec 1 (fun j => if e ∈ B j then 1 else 0)) 1

noncomputable def slackPoly (b : J → ℕ) : MvPolynomial (Option J) ℤ :=
  ∑ w : ∀ j, Fin (b j + 1), monomial (expVec 0 (fun j => (w j).val)) 1


noncomputable def capacityCoeff (edges : Finset E) (B : J → Finset E) (b : J → ℕ) (L : ℕ) : ℤ :=
  coeff (expVec L b) ((∏ e ∈ edges, (1 + edgePoly B e)) * slackPoly b)

end Coeff
end KalaiDistinct



namespace KalaiDistinct
open Finset SimpleGraph ColorCappedForests NashWilliamsTutte
open scoped BigOperators
variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}

def IsQ4Union (k : ℕ) (F : Finset (V × V)) : Prop :=
  ∃ (hF : F ⊆ EdgeDisjointUnion.graphUniverse V) (S : Plan V k),
    S ∈ plans V k ∧ Combined (EdgeDisjointUnion.pairGraph F hF) S

noncomputable instance : DecidablePred (@IsQ4Union V _ _ k) := Classical.decPred _



noncomputable def Q4Count (V : Type*) [Fintype V] [LinearOrder V] (k : ℕ) : ℕ :=
  ((EdgeDisjointUnion.graphUniverse V).powerset.filter (IsQ4Union k)).card

def ProfilePass (F : Finset (V × V)) (S : Plan V k) : Prop :=
  ∀ f : Labeling V k, (F ∩ profileMask S f).card ≤ budget f

noncomputable instance (F : Finset (V × V)) : DecidablePred (@ProfilePass V _ _ k F) := Classical.decPred _

noncomputable def goodPlans (F : Finset (V × V)) : Finset (Plan V k) := by
  classical
  exact (plans V k).filter (ProfilePass F)

abbrev Constraint (H : Finset (Plan V k)) := (↥H) × Labeling V k

noncomputable def intersectionCoeff (H : Finset (Plan V k)) : ℤ := by
  classical
  exact capacityCoeff (J:=Constraint H) (EdgeDisjointUnion.graphUniverse V)
       (fun j => profileMask j.1.val j.2) (fun j => budget j.2) (TotalEdges V k)

end KalaiDistinct
end


section

namespace TwoTreePacking
open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]



def Inside (ab : E → V × V) (X : Finset V) (e : E) : Prop :=
  (ab e).1 ∈ X ∧ (ab e).2 ∈ X

instance (ab : E → V × V) (X : Finset V) : DecidablePred (Inside ab X) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

def edgesInside (ab : E → V × V) (F : Finset E) (X : Finset V) : Finset E :=
  F.filter (Inside ab X)

def Sparse (k : ℕ) (ab : E → V × V) (F : Finset E) (U : Finset V) : Prop :=
  ∀ X ⊆ U, X.Nonempty → (edgesInside ab F X).card ≤ k * (X.card - 1)

def Tight (k : ℕ) (ab : E → V × V) (F : Finset E) (X : Finset V) : Prop :=
  (edgesInside ab F X).card = k * (X.card - 1)

def SafePair (k : ℕ) (ab : E → V × V) (F : Finset E) (U : Finset V) (a b : V) : Prop :=
  ¬ ∃ X ⊆ U, a ∈ X ∧ b ∈ X ∧ Tight k ab F X



def Meets (ab : E → V × V) (v : V) (e : E) : Prop :=
  (ab e).1 = v ∨ (ab e).2 = v

instance (ab : E → V × V) (v : V) : DecidablePred (Meets ab v) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

def AllEnds (ab : E → V × V) (F : Finset E) (U : Finset V) : Prop :=
  ∀ e ∈ F, Inside ab U e

def other (ab : E → V × V) (v : V) (e : E) : V :=
  if (ab e).1 = v then (ab e).2 else (ab e).1

def incident (ab : E → V × V) (F : Finset E) (v : V) : Finset E :=
  F.filter (Meets ab v)

def strip (ab : E → V × V) (F : Finset E) (v : V) : Finset E :=
  F.filter (fun e => ¬ Meets ab v e)

def TwoLayers (ab : E → V × V) (F : Finset E) (U : Finset V) : Prop :=
  ∃ A B : Finset E, A ∪ B = F ∧ Disjoint A B ∧
    Sparse 1 ab A U ∧ Sparse 1 ab B U ∧ A.card = U.card - 1 ∧ B.card = U.card - 1

end TwoTreePacking
end


section

namespace TwoTreePacking
open Finset
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def Joins (ab : E → V × V) (e : E) (x y : V) : Prop :=
  ab e = (x,y) ∨ ab e = (y,x)

inductive Reach (ab : E → V × V) (F : Finset E) (x : V) : V → Prop
  | nil : Reach ab F x x
  | tail {y z : V} {e : E} : Reach ab F x y → e ∈ F → Joins ab e y z → Reach ab F x z

def Connected (ab : E → V × V) (F : Finset E) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, Reach ab F x y



def CycleFree (ab : E → V × V) (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Reach ab (F.erase e) (ab e).1 (ab e).2

def SpanningTree (ab : E → V × V) (F : Finset E) (U : Finset V) : Prop :=
  AllEnds ab F U ∧ Connected ab F U ∧ CycleFree ab F

noncomputable def component (ab : E → V × V) (F : Finset E) (U : Finset V) (x : V) :
    Finset V := by
  classical
  exact U.filter (Reach ab F x)

end TwoTreePacking
end


section

namespace KalaiTuple
open Finset Polynomial EdgeDisjointUnion
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]
def numEdges {k : ℕ} (color : E → Option (Fin k)) (i : Fin k) : ℕ :=
  (univ.filter (fun e : E => color e = some i)).card

def digitExpr {k : ℕ} (B : ℕ) (m : Fin k → ℕ) : ℕ := ∑ i, m i * B^i.val

def edgeStep {k : ℕ} (B : ℕ) (c : Option (Fin k)) : ℕ :=
  match c with
  | none => 0
  | some i => B^i.val

def admissible {k : ℕ} (allow : E → Fin k → Prop) (color : E → Option (Fin k)) : Prop :=
    ∀ e i, color e = some i → allow e i

noncomputable instance admDec {k : ℕ} (allow : E → Fin k → Prop)
    (color : E → Option (Fin k)) : Decidable (admissible allow color) := Classical.propDecidable _

noncomputable def edgePolynomial {k : ℕ} (allow : E → Fin k → Prop) : ℤ[X] := by
  classical
  exact ∏ e : E, (1 + ∑ i : Fin k, if allow e i then X^((Fintype.card E+1)^i.val) else 0)

noncomputable def localFactor {k : ℕ} (allow : E → Fin k → Prop) (B : ℕ)
    (e : E) (c : Option (Fin k)) : ℤ[X] := by
  classical
  exact match c with
  | none => 1
  | some i => if allow e i then X^(B^i.val) else 0

end KalaiTuple
end


section

namespace KalaiTuple
open Finset Polynomial
open scoped BigOperators
variable {E C : Type*} [Fintype E] [DecidableEq E] [DecidableEq C]
def crossed {k : ℕ} (blocks : C → E → Fin k → Prop) (cut : C)
    (col : E → Option (Fin k)) : Prop :=
  ∃ e i, col e = some i ∧ blocks cut e i
noncomputable instance crossDec {k : ℕ} (blocks : C → E → Fin k → Prop)
    (cut : C) (col : E → Option (Fin k)) : Decidable (crossed blocks cut col) := Classical.propDecidable _

def afterCuts {k : ℕ} (base : E → Fin k → Prop) (blocks : C → E → Fin k → Prop)
    (cuts : Finset C) (e : E) (i : Fin k) : Prop := base e i ∧ ∀ cut ∈ cuts, ¬blocks cut e i

end KalaiTuple
end


section

namespace KalaiTuple
open Finset Polynomial TwoTreePacking
open scoped BigOperators
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
def selected {k : ℕ} (c : E → Option (Fin k)) (i : Fin k) : Finset E :=
  univ.filter (fun e => c e = some i)

def cutCross (ab : E → V×V) (S : Finset V) (e : E) : Prop :=
  ((ab e).1 ∈ S ∧ (ab e).2 ∉ S) ∨ ((ab e).2 ∈ S ∧ (ab e).1 ∉ S)

def treeBase {k : ℕ} (ab : E → V×V) (W : Fin k → Finset V) (e : E) (i : Fin k) : Prop :=
  Inside ab (W i) e

def treeBlock {k : ℕ} (ab : E → V×V) (cut : Fin k × Finset V) (e : E) (j : Fin k) : Prop :=
  j = cut.1 ∧ cutCross ab cut.2 e

noncomputable def treeCuts {k : ℕ} (W : Fin k → Finset V) : Finset (Fin k × Finset V) := by
  classical
  exact univ.filter (fun p => p.2 ⊆ W p.1 ∧ p.2.Nonempty ∧ p.2 ≠ W p.1)

noncomputable def treeColorCount {k : ℕ} (ab : E → V×V) (W : Fin k → Finset V) : ℕ := by
  classical
  exact (univ.filter (fun c : E → Option (Fin k) => ∀ i, SpanningTree ab (selected c i) (W i))).card

noncomputable def treeCoefficient {k : ℕ} (ab : E → V×V) (W : Fin k → Finset V) : ℤ := by
  classical
  let q : Fin k → ℕ := fun i => (W i).card - 1
  exact if (∀ i, (W i).Nonempty) ∧ (∀ i, q i ≤ Fintype.card E) then
    ∑ D ∈ (treeCuts W).powerset, (-1 : ℤ)^D.card *
      (edgePolynomial (afterCuts (treeBase ab W) (treeBlock ab) D)).coeff
        (digitExpr (Fintype.card E+1) q)
    else 0




end KalaiTuple
end


section

namespace KalaiTuple
open Finset TwoTreePacking
open scoped BigOperators
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
def disjointLayers {J : Type*} (F : J → Finset E) : Prop :=
    Pairwise (fun i j => Disjoint (F i) (F j))

noncomputable def paint {J : Type*} (F : J → Finset E) (e : E) : Option J := by
  classical
  exact if h : ∃ i, e ∈ F i then some (Classical.choose h) else none

noncomputable def orderedTreeTupleCount {k : ℕ} (ab : E → V×V) (W : Fin k → Finset V) : ℕ := by
  classical
  exact (univ.filter (fun F : Fin k → Finset E =>
    disjointLayers F ∧ ∀ i, SpanningTree ab (F i) (W i))).card

def Q3Sizes {k : ℕ} (W : Fin k → Finset V) : Prop :=
    ∀ i, i.val < Fintype.card V ∧ (W i).card = Fintype.card V - i.val

noncomputable instance q3SizeDec {k : ℕ} (W : Fin k → Finset V) : Decidable (Q3Sizes W) := Classical.propDecidable _

noncomputable def q3Count {k : ℕ} (ab : E → V×V) : ℕ := by
  classical
  exact (univ.filter (fun p : (Fin k → Finset V) × (Fin k → Finset E) =>
    Q3Sizes p.1 ∧ disjointLayers p.2 ∧ ∀ i, SpanningTree ab (p.2 i) (p.1 i))).card



end KalaiTuple
end


section

namespace KalaiTuple
open Finset TwoTreePacking
open scoped BigOperators
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
structure IsParts (P : Finset (Finset V)) (U : Finset V) : Prop where
  nonempty : ∀ B ∈ P, B.Nonempty
  disjoint : (↑P : Set (Finset V)).PairwiseDisjoint id
  cover : P.biUnion id = U

def Owns (ab : E → V×V) (P : Finset (Finset V)) (F : Finset E) : Prop :=
    ∀ e ∈ F, ∃ B ∈ P, Inside ab B e

noncomputable def partsOf (ab : E → V×V) (F : Finset E) (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.image (component ab F U)

end KalaiTuple
end


section

namespace KalaiTuple
open Finset TwoTreePacking
open scoped BigOperators
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
abbrev BlockIndex {k : ℕ} (P : Fin k → Finset (Finset V)) :=
  {p : Fin k × Finset V // p.2 ∈ P p.1}

noncomputable def blockIndex {k : ℕ} (P : Fin k → Finset (Finset V)) :
    BlockIndex P ≃ Fin (Fintype.card (BlockIndex P)) :=
  Fintype.equivFin _

noncomputable def flat {k : ℕ} (P : Fin k → Finset (Finset V)) (j : Fin (Fintype.card (BlockIndex P))) :
    Finset V := ((blockIndex P).symm j).val.2

noncomputable def blockAt {k : ℕ} (P : Fin k → Finset (Finset V)) (i : Fin k) (B : P i) :
    Fin (Fintype.card (BlockIndex P)) := blockIndex P ⟨(i,B.val),B.property⟩

noncomputable def splitLayers {k : ℕ} (ab : E → V×V) (P : Fin k → Finset (Finset V))
    (F : Fin k → Finset E) (j : Fin (Fintype.card (BlockIndex P))) : Finset E :=
  edgesInside ab (F ((blockIndex P).symm j).val.1) (flat P j)

noncomputable def joinLayers {k : ℕ} (P : Fin k → Finset (Finset V))
    (T : Fin (Fintype.card (BlockIndex P)) → Finset E) (i : Fin k) : Finset E :=
    (P i).attach.biUnion (fun B => T (blockAt P i B))

def validParts {k : ℕ} (P : Fin k → Finset (Finset V)) : Prop :=
    ∀ i, i.val < Fintype.card V ∧ (P i).card = i.val+1 ∧ IsParts (P i) (univ : Finset V)

noncomputable instance validPartsDec {k : ℕ} (P : Fin k → Finset (Finset V)) :
    Decidable (validParts P) := Classical.propDecidable _

def validForests {k : ℕ} (ab : E → V×V) (F : Fin k → Finset E) : Prop :=
    disjointLayers F ∧ ∀ i, i.val < Fintype.card V ∧ (F i).card = Fintype.card V - (i.val+1) ∧ CycleFree ab (F i)

noncomputable instance validForestsDec {k : ℕ} (ab : E → V×V) (F : Fin k → Finset E) :
    Decidable (validForests ab F) := Classical.propDecidable _

noncomputable def componentFamily {k : ℕ} (ab : E → V×V) (F : Fin k → Finset E) :
    Fin k → Finset (Finset V) := fun i => partsOf ab (F i) univ

noncomputable def forestFiber {k : ℕ} (ab : E → V×V) (P : Fin k → Finset (Finset V)) :
    Finset (Fin k → Finset E) := by
  classical
  exact univ.filter (fun F => validForests ab F ∧ componentFamily ab F = P)

end KalaiTuple
end


section

namespace KalaiTuple
open Finset TwoTreePacking
open scoped BigOperators
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
noncomputable def forestTuples {k : ℕ} (ab : E → V×V) : Finset (Fin k → Finset E) := by
  classical
  exact univ.filter (validForests ab)

noncomputable def partsTuples (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (Fin k → Finset (Finset V)) := by
  classical
  exact univ.filter validParts



abbrev RootAssignments {k : ℕ} (P : Fin k → Finset (Finset V)) :=
    (p : BlockIndex P) → ↥p.val.2

noncomputable abbrev rootedTuplesFree {k : ℕ} (ab : E → V×V) :=
    Σ F : forestTuples (k:=k) ab, RootAssignments (componentFamily ab F.val)

def FirstUnmarked {k : ℕ} {P : Fin k → Finset (Finset V)} (p : BlockIndex P) :=
    if p.val.1.val = 0 then PUnit else ↥p.val.2

noncomputable instance firstUnmarkedFintype {k : ℕ} {P : Fin k → Finset (Finset V)}
    (p : BlockIndex P) : Fintype (FirstUnmarked p) := by
  unfold FirstUnmarked
  split <;> infer_instance

abbrev FixedRootAssignments {k : ℕ} (P : Fin k → Finset (Finset V)) :=
    (p : BlockIndex P) → FirstUnmarked p

noncomputable abbrev rootedTuplesFixed {k : ℕ} (ab : E → V×V) :=
    Σ F : forestTuples (k:=k) ab, FixedRootAssignments (componentFamily ab F.val)

end KalaiTuple
end


section

namespace KalaiTuple
open Finset EdgeDisjointUnion TwoTreePacking
open scoped BigOperators

abbrev KEdge (n : ℕ) := ↥(graphUniverse (Fin n))
def ends {n : ℕ} (e : KEdge n) : Fin n × Fin n := e.val


noncomputable def T (n k : ℕ) : ℕ :=
  orderedTreeTupleCount (ends (n:=n)) (fun _ : Fin k => (univ : Finset (Fin n)))

noncomputable def R (n k : ℕ) : ℕ := q3Count (k:=k) (ends (n:=n))

noncomputable def F (n k : ℕ) : ℕ := (forestTuples (k:=k) (ends (n:=n))).card

noncomputable def Gfree (n k : ℕ) : ℕ := Fintype.card (rootedTuplesFree (k:=k) (ends (n:=n)))

noncomputable def GfirstUnmarked (n k : ℕ) : ℕ := Fintype.card (rootedTuplesFixed (k:=k) (ends (n:=n)))

end KalaiTuple
end


section

namespace KalaiTuple
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]



end KalaiTuple
end


namespace OMA.S_mo_280443
open Finset
open scoped BigOperators
theorem main :
    (∀ n k : ℕ, (KalaiTuple.T n k : ℤ) =
      KalaiTuple.treeCoefficient (KalaiTuple.ends (n:=n))
        (fun _ : Fin k => (univ : Finset (Fin n)))) ∧
    (∀ n k : ℕ, 2 ≤ n → (EdgeDisjointUnion.sk (Fin n) k : ℤ) =
      if n < 2*k then 0 else if n ≤ 2*k+1 then
        ((n.choose 2).choose (k*(n-1)) : ℤ)
      else EdgeDisjointUnion.explicitTruncatedSum (Fin n) k (n-2*k)) ∧
    (∀ n k : ℕ, (KalaiTuple.R n k : ℤ) =
      ∑ W ∈ (univ : Finset (Fin k → Finset (Fin n))).filter KalaiTuple.Q3Sizes,
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n:=n)) W) ∧
    (∀ n k : ℕ, (KalaiDistinct.Q4Count (Fin n) k : ℤ) =
      if k = 0 then 1 else if k ≤ n then
        ∑ H ∈ ((KalaiDistinct.plans (Fin n) k).powerset.filter Finset.Nonempty),
          -((-1 : ℤ)^H.card) * KalaiDistinct.intersectionCoeff H
      else 0) ∧
    (∀ n k : ℕ, (KalaiTuple.F n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n:=n)) (KalaiTuple.flat P)) ∧
    (∀ n k : ℕ, (KalaiTuple.Gfree n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        ((∏ p : KalaiTuple.BlockIndex P, p.val.2.card : ℕ) : ℤ) *
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n:=n)) (KalaiTuple.flat P)) ∧
    (∀ n k : ℕ, (KalaiTuple.GfirstUnmarked n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        ((∏ p : KalaiTuple.BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card : ℕ) : ℤ) *
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n:=n)) (KalaiTuple.flat P)) := by
  sorry
end OMA.S_mo_280443
