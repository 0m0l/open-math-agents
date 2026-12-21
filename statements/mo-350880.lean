import Mathlib

/-!
# No bound on the first master condition at a fixed height

Source: https://mathoverflow.net/questions/350880/how-bad-a-proper-forcing-of-size-aleph-1-can-be
Credit: @Cameron-Lyons

Negative relative consistency answer to the main Question, from a
measurable cardinal. This addresses the stated properness hypothesis.
The example need not have the additional approximation property in
the remarks.

We use ground-model dense-set semantics for the last step, adding
many Cohen reals. The two assertions below are stronger than needed.

* A countable trace of the poset and any sequence of dense subsets
  of the trace named over a countable forcing admit one old master.
  In the Cohen extension first decide the height of the countable
  model. Via the enumeration of P its trace is now fixed. All the
  dense traces together are coded by one real and hence depend on
  only countably many Cohen coordinates.
* For arbitrary extra Skolem functions there is a countable hull M
  with a master, and for each bound b a countable end extension N
  with no master of index at most b, even below the weakest condition.
  Use X = a sufficiently large H(θ), with ord and test the identity
  projections on ω₁ and on subsets of P, respectively, defaulted
  elsewhere. Closure under countably many binary functions suffices
  by using tuples. Include the enumeration and all desired parameters.
  The bad models lift through ccc forcing, preserving their heights
  and the obstructions from old dense sets. Each ordinal bound in
  the extension is a ground ordinal. Any new enumeration has just
  countably many old indices up to that bound, hence bounded indices.

Ground data for the relative consistency construction: start with
CH and a normal measure on κ and add κ Cohen subsets of ω₁ with
countable conditions. In that intermediate universe take P the
countably closed binary tree of height ω₁, R the remaining coordinates
of the tail in the ultrapower, I = κ. The induced ideal quotient has
dense presentation P × R, with the coordinate at κ singled out.
E p r consists of sets covering that condition modulo the ideal.
B i is the branch of the i-th Cohen subset. The hypotheses spell out
the filter properties used, including refinement for positive sets.
No elementary embedding or forcing-relation oracle is an input to
the Lean calculation. Increasing conditions are stronger throughout.
-/

namespace OMA.S_mo_350880

open Set Function Filter
open scoped Classical

noncomputable section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

def omegaOne (K : Type) [LinearOrder K] :=
  WellFounded ((· < ·) : K → K → Prop) ∧
  (∀ k : K, (Iic k).Countable) ∧ ¬(univ : Set K).Countable

def closedPoset (P : Type) [PartialOrder P] :=
  ∀ s : ℕ → P, (∀ n, s n ≤ s (n+1)) → ∃ p, ∀ n, s n ≤ p

def compat (p q : P) := ∃ r, p ≤ r ∧ q ≤ r

def dense (D : Set P) := ∀ p, ∃ q ∈ D, p ≤ q

/-- Dense positive decisions for named dense subsets of a fixed trace.
A decision is witnessed below every condition of the naming forcing. -/
def cohenProper (P : Type) [PartialOrder P] :=
  ∀ (C : Type) [Preorder C] [Nonempty C] [Countable C] (A : Set P)
    (D : ℕ → C → P → Prop),
    (∀ n c p, p ∈ A → ∃ d, c ≤ d ∧ ∃ q ∈ A, p ≤ q ∧ D n d q) →
    ∀ p ∈ A, ∃ q, p ≤ q ∧ ∀ n c, ∃ d, c ≤ d ∧ ∃ t ∈ A, t ≤ q ∧ D n d t

/-- Countably complete filters at quotient conditions. The third
clause gives ω₂-completeness, the fourth gives density in the quotient. -/
def presentation (K : Type) (E : P → R → Filter I) (B : I → Set P) :=
  (∀ p r, (E p r).NeBot ∧ CountableInterFilter (E p r)) ∧
  (∀ p q r s, p ≤ q → r ≤ s → E q s ≤ E p r) ∧
  (∀ p r (A : K → Set I), (∀ k, A k ∈ E p r) → (⋂ k, A k) ∈ E p r) ∧
  (∀ p r (A : Set I), Aᶜ ∉ E p r →
    ∃ q s, p ≤ q ∧ r ≤ s ∧ A ∈ E q s) ∧
  (∀ p r, {i | p ∈ B i} ∈ E p r) ∧ ∀ i, dense (B i)ᶜ

def stable (F : Set (X → X → X)) (M : Set X) :=
  ∀ f ∈ F, ∀ x ∈ M, ∀ y ∈ M, f x y ∈ M

/-- Predensity of the part of each dense set in the countable model. -/
def master (e : K ≃ P) (o : X → K) (d : X → Set P) (M : Set X) (p : P) :=
  ∀ x ∈ M, dense (d x) → ∀ t, p ≤ t →
    ∃ y ∈ M, e (o y) ∈ d x ∧ compat t (e (o y))

def unboundedAtOneHeight (I R : Type) (e : K ≃ P) :=
  ∀ (X : Type) (o : X → K) (d : X → Set P) (r : X → R)
    (v : X → I → X), Surjective o → Surjective d → Surjective r →
    Surjective v → ∀ F : Set (X → X → X), F.Countable →
    ∃ δ : K, ∃ M : Set X, M.Countable ∧ stable F M ∧ o '' M = Iio δ ∧
      (∃ p, master e o d M p) ∧
      ∀ b : K, ∃ N : Set X, M ⊆ N ∧ N.Countable ∧ stable F N ∧
        o '' N = Iio δ ∧ ∀ k ≤ b, ¬master e o d N (e k)

theorem main :
    ∀ (K P R I : Type) [LinearOrder K] [PartialOrder P] [PartialOrder R]
      [Nonempty R] (e : K ≃ P) (E : P → R → Filter I) (B : I → Set P),
    omegaOne K → closedPoset P → closedPoset R → presentation K E B →
    cohenProper P ∧ unboundedAtOneHeight I R e := by
  sorry

end

end OMA.S_mo_350880
