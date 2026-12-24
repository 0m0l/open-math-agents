import OMAReductions.R_oeis_a399970_R1
import Mathlib

/-!
# Sign restrictions and a size gap for the triple of roots

Write a = (x²-1)/d and c = (z²-1)/d. The geometric step bounds the
representatives of products of two roots. It excludes two missing
sign patterns in the cases needed for the two counting arguments.

The local predicates L and F express four nonvanishing products each.
The first tests two signs. The second fixes a coordinate and tests
the sum and difference of the other two. Only H4 is left open.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
Independent verification and discussion with Antigravity.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1

/-- All three projections separate the two other roots. For an irregular
triple, at least two pairs realize all sign choices and the size bound holds. -/
def H1 : Prop :=
  ∀ (d x y z : ℕ) [NeZero d],
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    ¬((x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    F X Y Z ∧ F Y X Z ∧ F Z X Y ∧
    (1-X*Y-X*Z+Y*Z≠0 ∧ 1-X*Y+X*Z-Y*Z≠0 ∧
      1+X*Y-X*Z-Y*Z≠0 ∧ 1+X*Y+X*Z+Y*Z≠0) ∧
    (¬4∣d → L X Y ∧ L X Z ∧ L Y Z) ∧
    ((L Z X ∧ L Z Y) ∨ (L Y X ∧ L Y Z) ∨ (L X Y ∧ L X Z)) ∧
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d

/-- When four does not divide the modulus, at least seven sign patterns
survive. Independent sign changes then give at least 128 distinct roots. -/
def H2 : Prop :=
  ∀ (d x y z : ℕ) [NeZero d], ¬4∣d → 1<x → 1<y → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L X Y → L X Z → L Y Z →
    F X Y Z → F Y X Z → F Z X Y →
    (1-X*Y-X*Z+Y*Z≠0 ∧ 1-X*Y+X*Z-Y*Z≠0 ∧
      1+X*Y-X*Z-Y*Z≠0 ∧ 1+X*Y+X*Z+Y*Z≠0) →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card

/-- For multiples of four, use a coordinate with two complete pairs.
The two projections give eight choices each, and every fiber contains at least two roots. -/
def H3 : Prop :=
  ∀ (d x y z : ℕ) [NeZero d], 4∣d → 1<x → x<y → x+y<d → 1<z →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    let X : ZMod d := x
    let Y : ZMod d := y
    let Z : ZMod d := z
    let L := fun i j : ZMod d =>
      (1+i)*(1+j)≠0 ∧ (1+i)*(1-j)≠0 ∧ (1-i)*(1+j)≠0 ∧ (1-i)*(1-j)≠0
    let F := fun i j k : ZMod d =>
      (1+i)*(j+k)≠0 ∧ (1+i)*(j-k)≠0 ∧ (1-i)*(j+k)≠0 ∧ (1-i)*(j-k)≠0
    L Z X → L Z Y → F Z X Y →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card

/-- It remains to exclude irregular triples for moduli with at least
128 roots of unity and satisfying the size bound. -/
def H4 : Prop :=
  ∀ (d x y z : ℕ) [NeZero d],
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card →
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d →
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1.H4 := by
  intro geom small large rest d x y z hd _ lo xy yz hi hx hy hz e1 e2 e3
  by_contra h
  obtain ⟨fx,fy,fz,o,lines,good,gap⟩ := geom d x y z lo xy yz hi hx hy hz e1 e2 e3 h
  apply h
  refine rest d x y z ?_ gap lo xy yz hi hx hy hz e1 e2 e3
  by_cases h4 : 4∣d
  · rcases good with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact large d x y z h4 lo xy (by omega) (by omega) hx hy hz u v fz
    · exact large d x z y h4 lo (by omega) (by omega) (by omega) hx hz hy u v fy
    exact large d y z x h4 (by omega) yz hi lo hy hz hx u v fx
  obtain ⟨u,v,w⟩ := lines h4
  exact small d x y z h4 lo (by omega) (by omega) hx hy hz u v w fx fy fz o

end OMA.R_oeis_a399970_R1_H4_R1
