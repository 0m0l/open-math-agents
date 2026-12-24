import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Indexing integer vectors modulo a permutation group
Source: https://mathoverflow.net/questions/459276 (CC BY-SA). Credit: @davidNbreslauer.

The number of boxes k and the coordinate group G are arbitrary. A single finite
table depends only on them and works for every ball total m. A table row is an
affine family with a unique nonnegative address for each orbit in its image.
Its directions each contribute k! balls, so a slice at fixed m has the displayed
stars-and-bars size. Concatenating rows gives rank and unrank using binomial
coefficients and bounded binary search. For fixed k and G query time is polynomial
in log(m+2); the potentially large table is independent of m. The theorem gives
the structural indexing certificate and exact block counts.
-/

namespace OMA.S_mo_459276

def orbitEq {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (x y : Fin k → ℕ) : Prop :=
  ∃ g ∈ G, ∀ i, y i = x (g i)

end OMA.S_mo_459276

namespace OMA.S_mo_459276

/-- A block of orbits, parametrized by nonnegative quotient coordinates. -/
structure OrbitBlock (k : ℕ) where
  dim : ℕ
  base : Fin k → ℕ
  direction : Fin dim → Fin k → ℕ

def OrbitBlock.decode {k : ℕ} (r : OrbitBlock k) (q : Fin r.dim → ℕ) (i : Fin k) : ℕ :=
  r.base i + ∑ j, q j * r.direction j i

/-- The number of addresses in one block at prescribed mass, including dimension zero. -/
def OrbitBlock.sizeAt {k : ℕ} (r : OrbitBlock k) (m : ℕ) : ℕ :=
  let b := ∑ i, r.base i
  if b ≤ m ∧ k.factorial ∣ m-b then r.dim.multichoose ((m-b)/k.factorial) else 0

end OMA.S_mo_459276

namespace OMA.S_mo_459276
theorem main : ∀ (k : ℕ) (G : Subgroup (Equiv.Perm (Fin k))),
    ∃ (s : ℕ) (rows : Fin s → OrbitBlock k),
      (∀ i, (rows i).dim ≤ k) ∧
      (∀ i j, ∑ t, (rows i).direction j t = k.factorial) ∧
      (∀ x : Fin k → ℕ, ∃! c : Σ i, Fin (rows i).dim → ℕ,
        orbitEq G x ((rows c.1).decode c.2)) ∧
      (∀ i m, Nat.card {q : Fin (rows i).dim → ℕ // ∑ t, (rows i).decode q t = m} =
        (rows i).sizeAt m) := by
  sorry

end OMA.S_mo_459276
