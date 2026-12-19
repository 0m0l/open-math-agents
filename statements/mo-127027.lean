import Mathlib
/-! # K-equivalence does not depend on the choice of the third variety?
https://mathoverflow.net/questions/127027

Counterexample family, in the standard blow-up presentation of rational surfaces.
A subset A of the three coordinate points records the smooth projective surface
Bl_A(P²). We consider the birational morphisms obtained by permuting coordinates
then blowing down some of the exceptional curves. In the basis of a line and the
exceptional curves, Picard classes are encoded by integer coefficients (padded
with zeros at the points not blown up). Thus equality below is isomorphism of
line bundles, not equality of chosen divisors.
-/
namespace OMA.S_mo_127027
abbrev Surface := Finset (Fin 3)
abbrev PicCoords := ℤ × (Fin 3 → ℤ)
structure Map (A B : Surface) where
  perm : Equiv.Perm (Fin 3)
  covers : ∀ i, perm i ∈ B → i ∈ A

def canonical (A : Surface) : PicCoords := (-3, fun i => if i ∈ A then 1 else 0)
def pull {A B : Surface} (f : Map A B) (D : PicCoords) : PicCoords :=
  (D.1, fun i => D.2 (f.perm i))

/-- The proposed independence, restricted to the blow-up family (a negative
answer in this family disproves the unrestricted assertion). -/
theorem main : ∀ X Y : Surface,
  (∃ (Z : Surface) (q : Map Z X) (p : Map Z Y), pull q (canonical X) = pull p (canonical Y)) →
  ∀ (W : Surface) (t : Map W X) (s : Map W Y), pull t (canonical X) = pull s (canonical Y) := by sorry
end OMA.S_mo_127027
