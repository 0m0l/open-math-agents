import Mathlib
/-! # Filtrations and Koszul algebras
https://mathoverflow.net/questions/444289

Use augmented rational algebras with a basis of their augmentation ideal
whose products are basis elements or zero. `m` records those products; a
positive degree d gives the grading and f filters by the spans of the basis
elements with f ≤ i (adjoin the scalar unit in degree zero). The filtration
graded algebra retains just the products of full filtration degree.
-/
namespace OMA.S_mo_444289
abbrev MulTable (B : Type) := B → B → Option B

def gr {B} (m : MulTable B) (f : B → ℕ) : MulTable B := fun x y =>
  (m x y).bind fun z => if f z = f x + f y then some z else none

abbrev Chains (B : Type) := List B →₀ ℚ

noncomputable def push {B : Type} (x : B) (v : Chains B) : Chains B :=
  v.sum fun w c => Finsupp.single (x :: w) c

/-- Reduced bar differential on a basis word. -/
noncomputable def bdWord {B} (m : MulTable B) : List B → Chains B
  | [] => 0
  | [_] => 0
  | x :: y :: w => (match m x y with
      | none => 0
      | some z => Finsupp.single (z :: w) 1) - push x (bdWord m (y :: w))

noncomputable def bd {B} (m : MulTable B) (v : Chains B) : Chains B :=
  v.sum fun w c => c • bdWord m w

def pureDeg {B} (d : B → ℕ) (n j : ℕ) (v : Chains B) : Prop :=
  ∀ w ∈ v.support, w.length = n ∧ (w.map d).sum = j

/-- Diagonal Tor criterion via the normalized bar complex. -/
def Koszul {B} (m : MulTable B) (d : B → ℕ) : Prop :=
  ∀ n j, n ≠ j → ∀ v, pureDeg d n j v → bd m v = 0 →
    ∃ u, pureDeg d (n+1) j u ∧ bd m u = v

/-- Q[x]/(x³): false stands for x, true for x². -/
def cubic : MulTable Bool
  | false, false => some true
  | _, _ => none

def degree : Bool → ℕ | false => 1 | true => 2

/-- Negative in general, even for a homogeneous filtration of a standard
graded algebra; positive for the filtration by internal degree. -/
theorem main : (Koszul (gr cubic (fun _ => 1)) (fun _ => 1) ∧ ¬ Koszul cubic degree) ∧
  (∀ (B : Type) (m : MulTable B) (d : B → ℕ),
    (∀ x y z, m x y = some z → d z = d x + d y) →
    Koszul (gr m d) d → Koszul m d) := by sorry
end OMA.S_mo_444289
