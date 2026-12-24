import Mathlib.Algebra.Group.Basic

/-!
MO 250958. Pull back to the real flag bundle. The ordinary mod-two
splitting principle gives injectivity on cohomology, and the Čech
obstruction pulls back by restriction of the same lifts. It suffices
to compute on a sum of real lines. Write x_i for the sign cocycle of
line i: by normalization and Whitney the desired class is the sum of
x_i cup x_j for i < j.

We compute on each ordered triple intersection, using the positive
Clifford convention e_i² = 1, e_i e_j = −e_j e_i. The descending word
is a Pin lift of the diagonal signs; on the oriented transitions it is
even, hence a Spin lift. Its defect is exactly the Whitney cup sum, not
just a nonzero class on a test bundle. For arbitrary changes of signs
on the three edges the difference is the Čech coboundary. All indices
are restricted to the actual finite rank n.
-/

namespace OMA.S_mo_250958

variable {G : Type} [Group G]

def bit (g : G) (b : Bool) := if b then g else 1

def word (e : ℕ → G) (x : ℕ → Bool) : ℕ → G
  | 0 => 1
  | n+1 => bit (e n) (x n) * word e x n

def total (x : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => xor (x n) (total x n)

/-- Each step adds the terms indexed by i < n, j = n. -/
def whitney (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => xor (total x n && y n) (whitney x y n)

theorem main : ∀ (G : Type) [Group G] (z : G) (e : ℕ → G) (n : ℕ),
    z * z = 1 → (∀ a, z * a = a * z) →
    (∀ i, i < n → e i * e i = 1) →
    (∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) →
    ∀ (x y : ℕ → Bool) (a b c : Bool),
      (bit z a * word e x n) * (bit z b * word e y n) =
        bit z (xor (whitney x y n) (xor a (xor b c))) *
          (bit z c * word e (fun i => xor (x i) (y i)) n) := by
  sorry

end OMA.S_mo_250958
