import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.NNReal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card

open scoped NNReal

/-!
# Sparse weighted grid coverage by cell-disjoint rectangles
Source: https://mathoverflow.net/questions/141797 (CC BY-SA). Credit: @davidNbreslauer.

The input is a grid together with its sparse list of positive entries. Rectangle endpoints
are inclusive, so a unit cell has perimeter four. Positive cells must all be covered, and
rectangles share no cells, including zeros. Exactly J nonempty rectangles are used; an
individual rectangle may enclose only zeros. The finite endpoint search below returns
optimal covers for the general problem, including an empty result when there is no legal
cover. For two rectangles sweeping all horizontal and vertical cuts and tightening both
slabs attains the exact optimum. For three rectangles every feasible layout admits a first
guillotine cut. A separate bounded bisection procedure decides threshold feasibility for every prescribed
guillotine topology. The general endpoint algorithm has no near-linear running-time claim.
-/

namespace OMA.S_mo_141797

abbrev Cell := ℕ × ℕ
/-- Inclusive cell coordinates. The geometric side lengths include both endpoints. -/
structure Rect where
  x₀ : ℕ
  x₁ : ℕ
  y₀ : ℕ
  y₁ : ℕ
  deriving DecidableEq
def Rect.proper (r : Rect) := r.x₀ ≤ r.x₁ ∧ r.y₀ ≤ r.y₁
def Rect.inside (r : Rect) (n m : ℕ) := r.proper ∧ r.x₁ < n ∧ r.y₁ < m
def Rect.contains (r : Rect) (p : Cell) :=
  r.x₀ ≤ p.1 ∧ p.1 ≤ r.x₁ ∧ r.y₀ ≤ p.2 ∧ p.2 ≤ r.y₁
def Rect.apart (r s : Rect) := r.x₁ < s.x₀ ∨ s.x₁ < r.x₀ ∨ r.y₁ < s.y₀ ∨ s.y₁ < r.y₀
def Rect.subbox (s r : Rect) := r.x₀ ≤ s.x₀ ∧ s.x₁ ≤ r.x₁ ∧ r.y₀ ≤ s.y₀ ∧ s.y₁ ≤ r.y₁
def Rect.perimeter (r : Rect) : ℕ := 2*((r.x₁-r.x₀+1)+(r.y₁-r.y₀+1))
def Rect.points (r : Rect) (P : Finset Cell) := P.filter (fun p => decide (r.x₀ ≤ p.1 ∧ p.1 ≤ r.x₁ ∧ r.y₀ ≤ p.2 ∧ p.2 ≤ r.y₁))
noncomputable def Rect.cost (r : Rect) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) : ℝ≥0 :=
  a*r.perimeter+b*(∑ p ∈ r.points P, w p : ℕ)
def feasible {J : ℕ} (n m : ℕ) (P : Finset Cell) (f : Fin J → Rect) : Prop :=
  (∀ i, (f i).inside n m) ∧ (∀ i j, i ≠ j → (f i).apart (f j)) ∧
  ∀ p ∈ P, ∃ i, (f i).contains p
noncomputable def score {J : ℕ} (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (f : Fin J → Rect) : ℝ≥0 :=
  Finset.univ.sup (fun i => (f i).cost P w a b)
/-- Tight occupied rectangle; if the support is empty use the original lower-left cell. -/
def tight (P : Finset Cell) (r : Rect) : Rect :=
  let S := r.points P
  if h : S.Nonempty then ⟨S.inf' h Prod.fst,S.sup' h Prod.fst,S.inf' h Prod.snd,S.sup' h Prod.snd⟩
  else ⟨r.x₀,r.x₀,r.y₀,r.y₀⟩
def fromCoords (X Y : Finset ℕ) : Finset Rect :=
  ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).image fun c => ⟨c.1.1,c.1.2,c.2.1,c.2.2⟩
def candidates (P : Finset Cell) (n m : ℕ) : Finset Rect :=
  fromCoords (P.image Prod.fst) (P.image Prod.snd) ∪
  ((Finset.range n) ×ˢ (Finset.range m)).image (fun p => ⟨p.1,p.1,p.2,p.2⟩)
noncomputable def assignments (C : Finset Rect) (J : ℕ) : Finset (Fin J → Rect) := by
  classical
  exact Finset.univ.image (fun f : Fin J → {r // r ∈ C} => fun i => (f i).val)
noncomputable def layouts (P : Finset Cell) (n m J : ℕ) : Finset (Fin J → Rect) := by
  classical
  exact (assignments (candidates P n m) J).filter (feasible n m P)
noncomputable def answers (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (n m J : ℕ) :
    Finset (Fin J → Rect) := by
  classical
  let C := layouts P n m J
  exact C.filter (fun f => ∀ g ∈ C, score P w a b f ≤ score P w a b g)

def slabs (n m : ℕ) (x : Bool) (t : ℕ) : Rect × Rect :=
  if x then (⟨0,t-1,0,m-1⟩,⟨t,n-1,0,m-1⟩)
  else (⟨0,n-1,0,t-1⟩,⟨0,n-1,t,m-1⟩)
def cutAllowed (n m : ℕ) (x : Bool) (t : ℕ) : Prop := 0 < t ∧ t < (if x then n else m)
def sweep (P : Finset Cell) (n m : ℕ) (x : Bool) (t : ℕ) : Fin 2 → Rect :=
  ![tight P (slabs n m x t).1, tight P (slabs n m x t).2]

/-- A single cut between integer cells that leaves a nonempty family on each side. -/
def AxisGap {m : ℕ} (lo hi : Fin m → ℕ) : Prop :=
  ∃ T : ℕ, (∃ i, hi i < T) ∧ (∃ i, T ≤ lo i) ∧ ∀ i, hi i < T ∨ T ≤ lo i

namespace Guillotine

def leftCells (S : Finset Cell) (vertical : Bool) (t : ℕ) : Finset Cell :=
  S.filter fun p => (if vertical then p.1 else p.2) < t

def rightCells (S : Finset Cell) (vertical : Bool) (t : ℕ) : Finset Cell :=
  S.filter fun p => t ≤ (if vertical then p.1 else p.2)

inductive Shape
  | leaf
  | branch (vertical : Bool) (left right : Shape)
  deriving Inhabited

def Fits (ok : Finset Cell → Prop) (M : ℕ) : Shape → Finset Cell → Prop
  | .leaf, S => ok S
  | .branch d L R, S =>
      ∃ t ≤ M, Fits ok M L (leftCells S d t) ∧ Fits ok M R (rightCells S d t)

def bisect (test : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if stop : hi ≤ lo+1 then lo
  else if test ((lo+hi)/2) then bisect test ((lo+hi)/2) hi
  else bisect test lo ((lo+hi)/2)
termination_by hi-lo
decreasing_by all_goals omega

def check (single : Finset Cell → Bool) (M : ℕ) : Shape → Finset Cell → Bool
  | .leaf, S => single S
  | .branch d L R, S =>
    let test := fun t => decide (t ≤ M) && check single M L (leftCells S d t)
    let t := bisect test 0 (M+1)
    check single M R (rightCells S d t)

def hullBox (S : Finset Cell) (h : S.Nonempty) : Rect :=
  ⟨S.inf' h Prod.fst,S.sup' h Prod.fst,S.inf' h Prod.snd,S.sup' h Prod.snd⟩

def One (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (S : Finset Cell) : Prop :=
  S = ∅ ∨ ∃ r : Rect, r.proper ∧ (∀ p ∈ S, r.contains p) ∧ r.cost P w a b ≤ T

noncomputable def singleCheck (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0)
    (S : Finset Cell) : Bool :=
  if h : S.Nonempty then decide ((hullBox S h).cost P w a b ≤ T) else true

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .branch _ L R => L.leaves + R.leaves

def trees : ℕ → List Shape
  | 0 => [.leaf]
  | k+1 =>
    let ts := trees k
    .leaf :: ts.flatMap fun l => ts.flatMap fun r => [.branch false l r,.branch true l r]



def threeSearch (single : Finset Cell → Bool) (M : ℕ) (S : Finset Cell) : Bool :=
  (trees 2).any fun sh => decide (sh.leaves=3) && check single M sh S



end Guillotine

theorem main :
  ∀ (n m J : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0)
    (_support : ∀ p ∈ P, p.1 < n ∧ p.2 < m ∧ 0 < w p)
    (_weights : a ≤ 1 ∧ b ≤ 1 ∧ (a ≠ 0 ∨ b ≠ 0)),
    ((answers P w a b n m J).Nonempty ↔ ∃ g : Fin J → Rect, feasible n m P g) ∧
    (∀ f : Fin J → Rect, f ∈ answers P w a b n m J ↔
      f ∈ layouts P n m J ∧ ∀ g : Fin J → Rect, feasible n m P g →
        score P w a b f ≤ score P w a b g) ∧
    (∀ f : Fin 2 → Rect, feasible n m P f → ∃ x t, cutAllowed n m x t ∧
      feasible n m P (sweep P n m x t) ∧ score P w a b (sweep P n m x t) ≤ score P w a b f) ∧
    (∀ f : Fin 3 → Rect, feasible n m P f →
      AxisGap (fun i => (f i).x₀) (fun i => (f i).x₁) ∨
      AxisGap (fun i => (f i).y₀) (fun i => (f i).y₁)) ∧
    (∀ (T : ℝ≥0) (M : ℕ) (sh : Guillotine.Shape),
      Guillotine.check (Guillotine.singleCheck P w a b T) M sh P = true ↔
        Guillotine.Fits (Guillotine.One P w a b T) M sh P) ∧
    (∀ (T : ℝ≥0) (M : ℕ) (sh : Guillotine.Shape),
      Guillotine.check (Guillotine.singleCheck P w a b T) M sh P = true →
      ∃ rs : List Rect, rs.length ≤ sh.leaves ∧ rs.Pairwise Rect.apart ∧
        (∀ r ∈ rs, r.inside n m ∧ r.cost P w a b ≤ T) ∧
        ∀ p ∈ P, ∃ r ∈ rs, r.contains p) ∧
    (∀ (T : ℝ≥0) (f : Fin 3 → Rect), feasible n m P f → score P w a b f ≤ T →
      Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true) := by
  sorry

end OMA.S_mo_141797
