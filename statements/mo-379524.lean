import Mathlib

/-!
Source: https://mathoverflow.net/questions/379524

Scope: the explicit question asking for one rule that turns each of the nine
displayed arrays Pᵢ into its displayed semistandard Young tableau Tᵢ. The rule
uses the unique rotation with reflection-symmetric content, followed by row and
column sorting, and returns to the original alphabet phase by promotion.
-/

namespace OMA.S_mo_379524

abbrev Grid := Fin 4 → Fin 3 → ℕ

def diagram : YoungDiagram := YoungDiagram.ofRowLens (List.replicate 4 3) (by decide)

def display (T : SemistandardYoungTableau diagram) : Grid :=
  fun i j => T i.val j.val

def Ordered (p : Grid) : Prop :=
  (∀ (i : Fin 4) (j j' : Fin 3), j < j' → p i j ≤ p i j') ∧
  (∀ (i i' : Fin 4) (j : Fin 3), i < i' → p i j < p i' j)

def profile : Fin 9 → Grid :=
  ![![![9,1,2], ![2,3,4], ![4,5,7], ![6,8,9]],
    ![![1,2,3], ![3,4,5], ![5,6,8], ![7,9,1]],
    ![![2,3,4], ![4,5,6], ![6,7,9], ![8,1,2]],
    ![![3,4,5], ![5,6,7], ![7,8,1], ![9,2,3]],
    ![![4,5,6], ![6,7,8], ![8,9,2], ![1,3,4]],
    ![![5,6,7], ![7,8,9], ![9,1,3], ![2,4,5]],
    ![![6,7,8], ![8,9,1], ![1,2,4], ![3,5,6]],
    ![![7,8,9], ![9,1,2], ![2,3,5], ![4,6,7]],
    ![![8,9,1], ![1,2,3], ![3,4,6], ![5,7,8]]]

def target : Fin 9 → Grid :=
  ![![![1,2,4], ![2,3,7], ![4,5,8], ![6,9,9]],
    ![![1,1,3], ![2,4,5], ![3,6,8], ![5,7,9]],
    ![![1,2,4], ![2,3,6], ![4,5,7], ![6,8,9]],
    ![![1,3,5], ![2,4,7], ![3,6,8], ![5,7,9]],
    ![![1,2,4], ![3,5,6], ![4,7,8], ![6,8,9]],
    ![![1,3,5], ![2,4,7], ![5,6,8], ![7,9,9]],
    ![![1,1,4], ![2,5,6], ![3,7,8], ![6,8,9]],
    ![![1,2,5], ![2,3,7], ![4,6,8], ![7,9,9]],
    ![![1,1,3], ![2,4,6], ![3,7,8], ![5,8,9]]]

def rotate (k : Fin 9) (p : Grid) : Grid :=
  fun i j => (p i j - 1 + k.val) % 9 + 1

def contents (p : Grid) (x : ℕ) : ℕ :=
  ((List.ofFn fun i => List.ofFn (p i)).flatten).count x

def balanced (p : Grid) : Bool :=
  (List.ofFn fun k : Fin 9 => k).all fun k =>
    contents p (k.val + 1) == contents p (9 - k.val)

def balancedRotations (p : Grid) : List (Fin 9) :=
  (List.ofFn fun k : Fin 9 => k).filter fun k => balanced (rotate k p)

def insertAscending (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAscending x ys

def sortAscending : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertAscending x (sortAscending xs)

def sortedRows (p : Grid) : Grid :=
  fun i j => (sortAscending (List.ofFn (p i)))[j.val]?.getD 0

def sortedColumns (p : Grid) : Grid :=
  fun i j => (sortAscending (List.ofFn fun r => p r j))[i.val]?.getD 0

/-- Swap the unpaired copies of x and x+1, leaving columns that contain both
unchanged at this step, then put each row back in weak order. -/
def benderKnuth (x : ℕ) (p : Grid) : Grid :=
  sortedRows fun i j =>
    let col := List.ofFn fun r => p r j
    if col.contains x && col.contains (x + 1) then p i j
    else if p i j = x then x + 1 else if p i j = x + 1 then x else p i j

/-- Promotion that increases labels cyclically uses BK₈ first and BK₁ last. -/
def promote (p : Grid) : Grid :=
  [8,7,6,5,4,3,2,1].foldl (fun t x => benderKnuth x t) p

def repeatedPromotion : ℕ → Grid → Grid
  | 0, p => p
  | n + 1, p => promote (repeatedPromotion n p)

/-- This rule uses the input filling alone to choose the rotation and compute
the result. It is defined on the orbit in the question. -/
def transfer (p : Grid) : Option Grid :=
  match balancedRotations p with
  | [k] => some (repeatedPromotion ((9 - k.val) % 9) (sortedColumns (sortedRows (rotate k p))))
  | _ => none

theorem main :
    (∀ p : Grid, Ordered p ↔ ∃ T : SemistandardYoungTableau diagram, display T = p) ∧
    Function.Injective display ∧
    (∀ l : List ℕ, (sortAscending l).Pairwise (· ≤ ·) ∧ (sortAscending l).Perm l) ∧
    (∀ k : Fin 9, profile (k + 1) = rotate 1 (profile k)) ∧
    (∀ k : Fin 9, promote (target k) = target (k + 1)) ∧
    (∀ k : Fin 9, balancedRotations (profile k) = [3 - k]) ∧
    (∀ k : Fin 9, ∃ T : SemistandardYoungTableau diagram,
      transfer (profile k) = some (display T) ∧ display T = target k ∧
      (∀ (i : Fin 4) (j : Fin 3), 1 ≤ T i.val j.val ∧ T i.val j.val ≤ 9) ∧
      ∀ x : Fin 9, contents (display T) (x.val + 1) = contents (profile k) (x.val + 1)) := by
  sorry

end OMA.S_mo_379524
