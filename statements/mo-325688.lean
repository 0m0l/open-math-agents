import Mathlib

/-!
# An arithmetic real-root test for a non-hyperbolic Cartan matrix

Source: https://mathoverflow.net/questions/325688

Use the symmetric rank-three Cartan matrix with diagonal entries 2 and
off-diagonal entries -3. Its diagram is connected. The vector (1, 1, 0)
has negative squared length, already in the proper rank-two subdiagram,
so the matrix is indefinite and is not hyperbolic.

For a nonnegative integer triple of sum greater than one, take a largest
entry x and replace it by 3(y + z) - x, where y and z are the other entries.
Stop successfully at a nonnegative triple of sum one. Test both signs
of a candidate, using at most one plus the binary logarithm of the largest
entry in each test. The test needs no search over words in the Weyl group.
-/

namespace OMA.S_mo_325688

abbrev RootVector := Fin 3 → ℤ

def cartan (i j : Fin 3) : ℤ := if i = j then 2 else -3

def total (v : RootVector) : ℤ := v 0 + v 1 + v 2

def halfNorm (v : RootVector) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 3 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2)

def simple (i : Fin 3) : RootVector := fun j => if j = i then 1 else 0

def reflect (i : Fin 3) (v : RootVector) : RootVector :=
  fun j => if j = i then 3 * total v - 4 * v i else v j

/-- The union of the Weyl group orbits of the simple roots. -/
inductive IsRealRoot : RootVector → Prop where
  | simpleRoot (i : Fin 3) : IsRealRoot (simple i)
  | reflectRoot (i : Fin 3) (v : RootVector) : IsRealRoot v → IsRealRoot (reflect i v)

def largest (v : RootVector) : Fin 3 :=
  if v 1 ≤ v 0 then
    if v 2 ≤ v 0 then 0 else 2
  else
    if v 2 ≤ v 1 then 1 else 2

/-- Apply the indicated integer update to the largest entry. -/
def reduceLargest (v : RootVector) : RootVector :=
  let i := largest v
  fun j => if j = i then 3 * total v - 4 * v i else v j

def accepts : ℕ → RootVector → Bool
  | 0, _ => false
  | n + 1, v =>
    if 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 then
      if total v = 1 then true else accepts n (reduceLargest v)
    else false

def passes (v : RootVector) : Bool :=
  accepts (Nat.log2 (v (largest v)).toNat + 1) v

theorem main :
    (∀ i, cartan i i = 2) ∧
    (∀ i j, i ≠ j → cartan i j = -3 ∧ cartan j i = -3) ∧
    (∀ i v j, reflect i v j = v j - (if j = i then ∑ k, cartan i k * v k else 0)) ∧
    (∀ v, 2 * halfNorm v = ∑ i, ∑ j, v i * cartan i j * v j) ∧
    halfNorm ![1, 1, 0] < 0 ∧ 0 < halfNorm ![1, 0, 0] ∧
    (∀ v, IsRealRoot v ↔ halfNorm v = 1 ∧ (passes v = true ∨ passes (-v) = true)) := by sorry

end OMA.S_mo_325688
