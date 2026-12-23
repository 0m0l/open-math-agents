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
# A parameter-free transcendental function for rank embeddings
Source: https://mathoverflow.net/questions/229809/is-there-a-transcendental-definable-function-between-algebras-of-elementary-embe
Credit: @Cameron-Lyons

An affirmative consistency answer. In fact the same unary function works
for every pair of embeddings with increasing critical points at this
height. Both the input and output embeddings can be nontrivial.

We give the internal theorem in a universe where V_L has a parameter-free
definable well-order, for example V_L satisfies V = HOD. The external
part in the proof header explains how to obtain this situation relative
to I3, including the higher-critical-point embedding. No definability of
the embeddings themselves is assumed.

Z is the Mathlib universe of sets. Ordinals below L index its ranks.
Maps use total representatives, observed only on V_L. Graphs are sets
of Kuratowski pairs. The truncation really intersects the individual
values with V_α. Application is Laver application, evaluated at x using
the image of a full restriction through rank(x). Indeed the image of
that domain contains x since an elementary map does not decrease ranks.

Pure is ordinary parameter-free first-order syntax for membership.
Formula is a definitional expansion, with the binary predicate given by
the pure formula p, elementary set operations, and quantification over
the V_α at nonzero limit ordinals α. All these are parameter-free
first-order abbreviations in V_L. In particular toggle A S is the graph
on A obtained by reversing the membership bits indexed by S. The
quantifier over levels binds a set variable, not a class variable.
Both syntaxes use de Bruijn indices with innermost variable first.
-/

namespace OMA.S_mo_229809

open Set Function Order
open scoped Classical ZFSet

noncomputable section

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}

def graph (A B : Z) (f : Z → Z) : Z :=
  ZFSet.pairSep (fun x y => y = f x) A B

def trunc (f : Z → Z) (α : O) : Z :=
  graph (V_ α) (V_ α).powerset (fun x => f x ∩ V_ α)

def toggle (A S : Z) : Z :=
  graph A A.powerset (fun x =>
    ZFSet.sep (fun y => ¬ (y ∈ x ↔ ZFSet.pair x y ∈ S)) A)

def application (L : O) (a b : Z → Z) (x : Z) : Z :=
  let g := a (graph (V_ (succ x.rank)) (V_ L) b)
  if h : ∃ y : Z, ZFSet.pair x y ∈ g then h.choose else ∅

inductive Term where
  | var
  | mul (l r : Term)

def evaluate (L : O) (f : Z → Z) : Term → (Z → Z)
  | .var => f
  | .mul l r => application L (evaluate L f l) (evaluate L f r)

inductive Pure where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Pure)
  | conj (p q : Pure)
  | ex (p : Pure)

def atVar (v : List Z) (i : ℕ) : Z := v[i]?.getD ∅

def basic (L : O) : Pure → List Z → Prop
  | .eq i j, v => atVar v i = atVar v j
  | .mem i j, v => atVar v i ∈ atVar v j
  | .neg p, v => ¬ basic L p v
  | .conj p q, v => basic L p v ∧ basic L q v
  | .ex p, v => ∃ x ∈ V_ L, basic L p (x :: v)

def prior (L : O) (p : Pure) (x y : Z) := basic L p [x,y]

def orders (L : O) (p : Pure) :=
  WellFounded (fun x y : Z => x ∈ V_ L ∧ y ∈ V_ L ∧ prior L p x y) ∧
  ∀ x ∈ V_ L, ∀ y ∈ V_ L, x ≠ y → prior L p x y ∨ prior L p y x

inductive Expr where
  | v (i : ℕ)
  | empty
  | cap (x y : Expr)
  | pair (x y : Expr)
  | flip (x y : Expr)

def val (v : List Z) : Expr → Z
  | .v i => atVar v i
  | .empty => ∅
  | .cap x y => val v x ∩ val v y
  | .pair x y => ZFSet.pair (val v x) (val v y)
  | .flip x y => toggle (val v x) (val v y)

inductive Formula where
  | eq (x y : Expr)
  | mem (x y : Expr)
  | sub (x y : Expr)
  | lt (x y : Expr)
  | neg (f : Formula)
  | conj (f g : Formula)
  | imp (f g : Formula)
  | iff (f g : Formula)
  | all (f : Formula)
  | ex (f : Formula)
  | levels (f : Formula)
  | someLevel (f : Formula)

def holds (L : O) (p : Pure) : Formula → List Z → Prop
  | .eq x y, v => val v x = val v y
  | .mem x y, v => val v x ∈ val v y
  | .sub x y, v => val v x ⊆ val v y
  | .lt x y, v => prior L p (val v x) (val v y)
  | .neg f, v => ¬ holds L p f v
  | .conj f g, v => holds L p f v ∧ holds L p g v
  | .imp f g, v => holds L p f v → holds L p g v
  | .iff f g, v => holds L p f v ↔ holds L p g v
  | .all f, v => ∀ x ∈ V_ L, holds L p f (x :: v)
  | .ex f, v => ∃ x ∈ V_ L, holds L p f (x :: v)
  | .levels f, v => ∀ α < L, IsSuccLimit α → holds L p f (V_ α :: v)
  | .someLevel f, v => ∃ α < L, IsSuccLimit α ∧ holds L p f (V_ α :: v)

def definable (L : O) (p : Pure) (T : Z → Z) :=
  (∀ x ∈ V_ L, T x ∈ V_ L) ∧
  ∃ f : Formula, ∀ x ∈ V_ L, ∀ y ∈ V_ L, holds L p f [x,y] ↔ T x = y

def elementary (L : O) (p : Pure) (j : Z → Z) :=
  (∀ x ∈ V_ L, j x ∈ V_ L) ∧
  ∀ f : Formula, ∀ v : List Z, (∀ x ∈ v, x ∈ V_ L) →
    (holds L p f (v.map j) ↔ holds L p f v)

def critical (j : Z → Z) (κ : O) :=
  (∀ x ∈ V_ κ, j x = x) ∧ κ.toZFSet ∈ j κ.toZFSet

def beyondTerms (L : O) (T e j : Z → Z) (γ : O) :=
  trunc e γ ∈ V_ L ∧ T (trunc e γ) = trunc j γ ∧
    ∀ t : Term, trunc (evaluate L e t) γ ≠ trunc j γ

theorem main : ∀ (L : O) (p : Pure), IsSuccLimit L → orders L p →
    ∃ T, definable L p T ∧
      ∀ (κ ρ σ : O) (j e : Z → Z), κ < ρ → ρ < σ → σ < L →
      IsSuccLimit ρ → IsSuccLimit σ →
      elementary L p j → critical j κ → elementary L p e → critical e ρ →
      e (V_ ρ) = V_ σ →
      ∃ γ, IsSuccLimit γ ∧ κ < γ ∧ γ < ρ ∧ beyondTerms L T e j γ ∧
        beyondTerms L T id j γ := by
  sorry

end

end OMA.S_mo_229809
