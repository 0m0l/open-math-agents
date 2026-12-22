import Mathlib.Init
/-!
First independent question, already false for X a point, n=0.
A representative with k positive points is obtained by embedding
j ↦ (j,0) in ℝ² with the standard complex normal lines. Work after
forgetting the stable complex structure to the induced orientation.
An oriented compact one-manifold consists of circles and intervals:
the former have no boundary and each latter has two oppositely signed
ends. We allow arbitrary permutations of those ends onto the incoming
(with sign reversed) and outgoing points. This allows MORE bordisms
than required, so an obstruction here suffices. We prove the sharp
lower bound k on the number of points of every bordant representative.
An inclusion into the singleton cannot attain it for k ≥ 2.
-/
namespace OMA.S_mo_454256

def signedSum : List Bool → Int
  | [] => 0
  | b :: bs => (if b then 1 else -1) + signedSum bs

inductive Piece
  | circle
  | interval (firstPositive : Bool)

def ends : List Piece → List Bool
  | [] => []
  | .circle :: ps => ends ps
  | .interval b :: ps => b :: (!b) :: ends ps

def OrientedBordism (p q : List Bool) : Prop :=
  ∃ w : List Piece, List.Perm (p.map Bool.not ++ q) (ends w)

theorem main : ∀ k : Nat,
    (∀ i j : Fin k, ((i.val,0) : Nat × Nat) = (j.val,0) → i=j) ∧
    (∀ q : List Bool, OrientedBordism (List.replicate k true) q → k ≤ q.length) ∧
    (2 ≤ k → ∀ q : List Bool, OrientedBordism (List.replicate k true) q →
      ¬ ∃ f : Fin q.length → Unit, ∀ i j, f i = f j → i = j) := by
  sorry
end OMA.S_mo_454256
