import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A generator in the regular representation for a Schur plethysm

Source: MathOverflow 209536, https://mathoverflow.net/questions/209536

We use the multilinear realization of s_λ ∘ s_μ. See Fulton and Harris,
Representation Theory, §§4.1, 6.1 (Young symmetrizers and the Schur
construction) and Macdonald, Symmetric Functions and Hall Polynomials,
I §§7–8 (Frobenius characteristic and plethysm). The standard correspondence
with symmetric functions is used to specify the representation, rather
than reproved here.

Number the boxes of λ and μ by Fin m and Fin n. Record each box's row and
column. Think of m blocks of n slots, with mn possible basis labels. A tensor
has one complex amplitude per word assigning labels to slots. Applying the
inner Young operator separately in every block gives S_μ(V) tensor-powered m
times. Then apply the outer Young operator to the blocks. The simultaneous
expansion of these two steps is actOnSlots, using the right place action
(word · p) = word ∘ p. Normalizing factors do not affect the image.

In the multilinear part every label occurs once. The theorem identifies it
with the span of left translates of ONE explicit vector in the regular
representation of the permutations of the mn slots. To construct that vector
start with the identity labeling and accumulate signed copies of each block
permutation in the two-stage symmetrization. The map reads off just the
bijective words. It is linear, respects label permutations and has a unique
preimage for each vector in the span. The result works even for arbitrary
row/column assignments, in particular for every pair of Young diagrams.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_209536

open Equiv
open scoped Classical

abbrev Layout (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ)
abbrev Pair (m : ℕ) := Perm (Fin m) × Perm (Fin m)
abbrev Slots (m n : ℕ) := Fin m × Fin n
abbrev Choices (m n : ℕ) := Pair m × (Fin m → Pair n)
abbrev Tensor (D : Type) := (D → D) → ℂ
abbrev Regular (D : Type) := Perm D → ℂ

variable {m n : ℕ} {D : Type}

noncomputable def signTerm (L : Layout m) (p : Pair m) : ℂ :=
  if (∀ i, L.1 (p.1 i) = L.1 i) ∧ (∀ i, L.2 (p.2 i) = L.2 i) then
    ((Perm.sign p.2).val : ℂ)
  else 0

noncomputable def amplitude (L : Layout m) (M : Layout n) (a : Choices m n) : ℂ :=
  signTerm L a.1 * ∏ i, signTerm M (a.2 i)

def place (a : Choices m n) : Perm (Slots m n) :=
  Equiv.prodCongrRight (fun i => (a.2 i).1 * (a.2 i).2) *
    Equiv.prodCongr (a.1.1 * a.1.2) (Equiv.refl (Fin n))

noncomputable def actOnSlots (L : Layout m) (M : Layout n)
    (z : Tensor (Slots m n)) : Tensor (Slots m n) :=
  fun v => ∑ a : Choices m n, amplitude L M a * z (v ∘ (place a).symm)

def Multilinear (z : Tensor D) : Prop := ∀ v, ¬ Function.Bijective v → z v = 0

def Plethysm (L : Layout m) (M : Layout n) (w : Tensor (Slots m n)) : Prop :=
  Multilinear w ∧ ∃ z, actOnSlots L M z = w

noncomputable def generator (L : Layout m) (M : Layout n) : Regular (Slots m n) :=
  fun h => ∑ a : Choices m n, if place a = h then amplitude L M a else 0

def read (w : Tensor D) : Regular D := fun h => w h

def relabel (g : Perm D) (w : Tensor D) : Tensor D := fun v => w (g.symm ∘ v)

def left (g : Perm D) (b : Regular D) : Regular D := fun h => b (g⁻¹ * h)

def Cyclic [Fintype D] [DecidableEq D] (b y : Regular D) : Prop :=
  ∃ c : Regular D, ∀ h, y h = ∑ g : Perm D, c g * left g b h

theorem main :
    ∀ (m n : ℕ) (L : Layout m) (M : Layout n),
    (∀ (w z : Tensor (Slots m n)) (c : ℂ), read (w + c • z) = read w + c • read z) ∧
    (∀ (g : Perm (Slots m n)) (w : Tensor (Slots m n)),
      read (relabel g w) = left g (read w) ∧
      (Plethysm L M w → Plethysm L M (relabel g w))) ∧
    (∀ y, Cyclic (generator L M) y ↔ ∃! w, Plethysm L M w ∧ read w = y) := by
  sorry

end OMA.S_mo_209536
