import Mathlib

/-! # A Category of Knot Diagrams
Source: https://mathoverflow.net/questions/78405

We disprove the existence of the proposed category, rather than identify an
equivalent category: its required elementary arrows do not have knot targets.
Diagrams are encoded by a ribbon graph with ordered crossing disks, cyclically
ordered ports, outside arc pairing, orientation, and over/under information.
Resolved disks remain as harmless marks, enabling explicit target comparisons.
-/

namespace OMA.S_mo_78405

abbrev End (n : ℕ) := Fin n × Fin 4

def rotate {n : ℕ} (d : End n) : End n := (d.1, d.2 + 1)
def across {n : ℕ} (d : End n) : End n := (d.1, d.2 + 2)
def code {n : ℕ} (d : End n) : ℕ := 4 * d.1.val + d.2.val

/-- Count boundary cycles by their least numbered ends. -/
def faceCount {n : ℕ} (a : Equiv.Perm (End n)) : ℕ :=
  (Finset.univ.filter fun d : End n =>
    ∀ k : Fin (4*n), code d ≤ code ((rotate ∘ a)^[k.val] d)).card

structure Diagram where
  n : ℕ
  outside : Equiv.Perm (End n)
  incoming : End n → Bool
  overInfo : Fin n → Bool
  resolution : Fin n → Option Bool

/-- Opposite ports at a crossing, adjacent ports at either smoothing. -/
def Diagram.localPair (D : Diagram) (d : End D.n) : End D.n :=
  match D.resolution d.1 with
  | none => across d
  | some b =>
    (d.1, d.2 + (if (d.2.val % 2 = 0) = (b = true) then 1 else 3))

def Diagram.smooth (D : Diagram) (c : Fin D.n) (b : Bool) : Diagram :=
  {D with resolution := Function.update D.resolution c (some b)}

def Diagram.oriented (D : Diagram) : Prop :=
  (∀ d, D.outside (D.outside d) = d ∧ D.outside d ≠ d) ∧
  (∀ d, D.incoming (D.outside d) = !D.incoming d) ∧
  (∀ d, D.incoming (D.localPair d) = !D.incoming d)

/-- One orbit of the oriented strand successor means one link component. -/
def Diagram.knot (D : Diagram) : Prop :=
  ∀ i j : End D.n, D.incoming i = true → D.incoming j = true →
    ∃ k : Fin (4*D.n), (D.outside ∘ D.localPair)^[k.val] i = j

/-- Euler's formula tests planarity of the connected ribbon graph. -/
def Diagram.planarKnot (D : Diagram) : Prop :=
  (∀ c, D.resolution c = none) ∧ D.oriented ∧ D.knot ∧
    faceCount D.outside + D.n = 2 + 2*D.n

/-- Necessary object/arrow requirements for the proposed category are
inconsistent, even allowing arbitrary object names and arbitrary other arrows. -/
theorem main : ¬ ∃ (C : Type) (_ : CategoryTheory.Category C) (diagram : C → Diagram),
    (∀ X, (diagram X).knot) ∧
    (∀ D : Diagram, D.planarKnot → ∃ X, diagram X = D) ∧
    (∀ X (c : Fin (diagram X).n) (b : Bool),
      (diagram X).resolution c = none → ((diagram X).smooth c b).oriented →
      ∃ Y, diagram Y = (diagram X).smooth c b ∧ Nonempty (X ⟶ Y)) := by sorry

end OMA.S_mo_78405
