import Mathlib

/-!
# Modeling bubble rafts

Source: https://mathoverflow.net/questions/197867

An infinite packing of unit disks with an explicit straight defect.
Use the usual triangular lattice with centers (2i+j, √3 j), leaving its
nonnegative rows unchanged. Translate its negative rows by (1/2,-2).
All disks are specified by their integer indices. The open disks are
disjoint, there is a genuine gap across the seam, and the six standard
contacts hold at each index whose whole neighbor star is on one side.
The center displacement from the translated ideal lattice is exactly
zero on either side, including arbitrarily far from the seam.
-/

namespace OMA.S_mo_197867

abbrev Site := ℤ × ℤ
abbrev Plane := ℝ × ℝ

noncomputable def triangular (p : Site) : Plane :=
  (2 * (p.1 : ℝ) + (p.2 : ℝ), Real.sqrt 3 * (p.2 : ℝ))

noncomputable def center (p : Site) : Plane :=
  if p.2 < 0 then ((triangular p).1 + 1/2, (triangular p).2 - 2)
  else triangular p

def sqDist (p q : Plane) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

noncomputable def diskInterior (p : Site) : Set Plane :=
  {x | sqDist x (center p) < 1}

def directions : List Site := [(1,0),(-1,0),(0,1),(-1,1),(0,-1),(1,-1)]

theorem main :
    Function.Injective center ∧
    (∀ p q : Site, p ≠ q → Disjoint (diskInterior p) (diskInterior q)) ∧
    (∀ p q : Site, p.2 < 0 → 0 ≤ q.2 → 4 < sqDist (center p) (center q)) ∧
    (∀ p : Site, 1 ≤ p.2 ∨ p.2 ≤ -2 → ∀ d ∈ directions,
      sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) = 4) := by
  sorry

end OMA.S_mo_197867
