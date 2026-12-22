import Mathlib

/-!
# Sergii Voloshyn's signed enumeration of description trees of type (2,2)

A forest of s freely labeled planted vertices sits below a single forced maximal root.
The resulting plane tree has s edges. Leaves have label 2. Every other nonroot
vertex has label between 2 and 2 plus the sum of its children's labels, inclusive.
Its statistic ν counts the leaves and the maximal internal vertices. Thus, when
s≥1, a forest with n marked vertices corresponds to a tree with ν=n+1.

The independent analytic specification below is the published quartic for A336110.
In the notation of equations (3.55) and (3.56), C(q,z)=1+z∑_{s≥1} B_s(z)q^s,
with t=q(1−z)^3, x=−z, and g=−z/2+q(1−z)^2 C. The coefficient of z^n
in [q^s]C gives (−1)^(n−1) T(s,n) for s≥1 and 1≤n≤s.

The trees are due to Robert Cori and Gilles Schaeffer. The refinement and its GWW
quartic come from Voloshyn, arXiv:2611.11670, Section 3.7, and arXiv:2609.31189.
The sequence and its original coefficient formulas are recorded at https://oeis.org/A336110.
-/

namespace OMA.S_oeis_a336110

/-- An ordered forest, written as its first root (with its ordered children)
    followed by the remaining trees. Labels are carried by vertices. -/
inductive Forest where
  | empty
  | cons (label : ℕ) (children siblings : Forest)
  deriving DecidableEq

def Forest.nodes : Forest → ℕ
  | .empty => 0
  | .cons _ f g => f.nodes + g.nodes + 1

def Forest.rootLabels : Forest → ℕ
  | .empty => 0
  | .cons l _ g => l + g.rootLabels

/-- Every leaf is maximal, because its only legal label is 2. -/
def Forest.marked : Forest → ℕ
  | .empty => 0
  | .cons l f g => (if l = 2 + f.rootLabels then 1 else 0) + f.marked + g.marked

def Forest.Legal : Forest → Prop
  | .empty => True
  | .cons l f g => f.Legal ∧ g.Legal ∧ 2 ≤ l ∧ l ≤ 2 + f.rootLabels

/-- All choices for the free root of a planted tree. -/
def join (f g : Forest) : List Forest :=
  (List.range (f.rootLabels + 1)).map (fun i => Forest.cons (2+i) f g)

/-- Finite enumeration of ordered forests of n vertices. Adding a forced maximal root
    above exactly such a forest gives a full description tree with n edges. -/
def forests : (n : ℕ) → List Forest
  | 0 => [.empty]
  | n+1 => (List.finRange (n+1)).flatMap fun i =>
      (forests i.val).flatMap fun f =>
        (forests (n-i.val)).flatMap fun g => join f g
termination_by n => n
decreasing_by all_goals omega

abbrev LabelPoly := Polynomial ℚ

/-- Power of z records the marked vertices other than the forced root:
    for s≥1 it is ν−1. The empty forest gives coefficient 1 at s=0. -/
noncomputable def forestSeries : PowerSeries LabelPoly :=
  PowerSeries.mk fun n => ((forests n).map (fun f => (Polynomial.X : LabelPoly)^f.marked)).sum

/-- Sixty-four times the source quartic of the GWW series (OEIS A336110). -/
def sourceQuartic {R : Type*} [CommRing R] (x t g : R) : R :=
  64*g^4+32*(1+x^2-4*t)*g^3+
  4*((1-x^2)^2+8*(x^2-4)*t+16*t^2)*g^2+
  2*(-4*x^2*(1+x^2)+4*(x^2-1)*t+80*t^2)*g-
  x^2*(1+x^2)^2-4*x^2*(3*x^2-5)*t+4*(1-12*x^2)*t^2-64*t^3

/-- Substitute x=−z and t=q(1−z)^3 in the physicists' quartic.
    The unknown C has [q^s z^n] C = (−1)^(n−1) T(s,n) for 1≤n≤s. -/
noncomputable def IsSignedSeries (c : PowerSeries LabelPoly) : Prop :=
  let q : PowerSeries LabelPoly := PowerSeries.X
  let z := PowerSeries.C (Polynomial.X : LabelPoly)
  let g := -PowerSeries.C (Polynomial.C (1/2 : ℚ))*z + q*(1-z)^2*c
  sourceQuartic (-z) (q*(1-z)^3) g = 0

/-- Adjoin the single root required to attain its maximal label. -/
def forcedRoot (f : Forest) : Forest := .cons (2+f.rootLabels) f .empty

/-- Count the actual full trees with s edges and ν=n+1. -/
def treeCount (s n : ℕ) : ℕ :=
  ((forests s).map forcedRoot).countP (fun t => decide (t.marked=n+1))

/-- The global root contributes the remaining one to ν. -/
noncomputable def signedEntry (S : PowerSeries LabelPoly) (s n : ℕ) : ℚ :=
  (-1 : ℚ)^(n-1)*(PowerSeries.coeff s S).coeff n

/-- Every row of the analytic triangle counts the indicated statistic, with its
alternating sign. The enumeration exhausts the legal forests exactly once. -/
theorem main :
    (∀ s, (forests s).Nodup ∧ ∀ f, f ∈ forests s ↔ f.Legal ∧ f.nodes=s) ∧
    IsSignedSeries forestSeries ∧
    ∀ S, IsSignedSeries S → S=forestSeries ∧
      ∀ s n, 1 ≤ n → n ≤ s →
        signedEntry S s n = (-1:ℚ)^(n-1)*(treeCount s n:ℚ) := by
  sorry

end OMA.S_oeis_a336110
