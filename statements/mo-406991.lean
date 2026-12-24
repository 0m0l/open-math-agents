import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Group
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Rigid points of the full Leech lattice group
Source: https://mathoverflow.net/questions/406991/rigid-points-of-mathrmco-0
Credit: @Cameron-Lyons

There are 17 conjugacy classes. Representatives are the stabilizers
of the 17 explicit vectors below, in order of rows 273 to 289 of
Höhn and Mason, The 290 fixed-point sublattices of the Leech lattice,
https://arxiv.org/abs/1505.06420, Table 1 and anc/lattices.txt.

This is a deduction from that classification, the order of Co₀ and
the first five nonempty shells of the Leech theta series. The numerical
and classification inputs are collected in LeechData at the end.
They describe fixed lattices, their Gram matrices, normalizer indices
and orders, without any assertion of maximality among groups fixing
a vector. The group and its real representation are concrete.

Use integer coordinates *in the lattice basis*. Divide the rows of
the following array by √8 to obtain its Euclidean vectors. Q is eight
times the squared length. The representatives use the same basis.
-/

namespace OMA.S_mo_406991

open Function MulAction
open scoped Classical BigOperators

noncomputable section

abbrev I := Fin 24
abbrev V := I → ℤ

def basis : I → V :=
  ![
  ![8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![2,2,2,2,0,0,0,0,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0],
  ![2,2,0,0,2,2,0,0,2,2,0,0,2,2,0,0,0,0,0,0,0,0,0,0],
  ![2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0,0,0,0,0],
  ![2,0,0,2,2,0,0,2,2,0,0,2,2,0,0,2,0,0,0,0,0,0,0,0],
  ![4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0],
  ![2,0,2,0,2,0,0,2,2,2,0,0,0,0,0,0,2,2,0,0,0,0,0,0],
  ![2,0,0,2,2,2,0,0,2,0,2,0,0,0,0,0,2,0,2,0,0,0,0,0],
  ![2,2,0,0,2,0,2,0,2,0,0,2,0,0,0,0,2,0,0,2,0,0,0,0],
  ![0,2,2,2,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0],
  ![0,0,0,0,0,0,0,0,2,2,0,0,2,2,0,0,2,2,0,0,2,2,0,0],
  ![0,0,0,0,0,0,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0],
  ![-3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

def Q (x : V) : ℤ :=
  ∑ j : I, (∑ i : I, x i * basis i j) ^ 2

/-- All integral automorphisms preserving the Leech quadratic form. -/
def conway : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {g | ∀ x, Q (g x) = Q x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    exact (ha (a.symm x)).symm.trans (congrArg Q (a.apply_symm_apply x))

abbrev Co := ↥conway

def onReal (g : Co) (x : I → ℝ) (j : I) : ℝ :=
  ∑ i : I, x i * (↑((g • (Pi.single i 1 : V)) j) : ℝ)

def HasPoint (H : Subgroup Co) : Prop :=
  ∃ x : I → ℝ, x ≠ 0 ∧ ∀ g ∈ H, onReal g x = x

def Rigid (H : Subgroup Co) : Prop :=
  HasPoint H ∧ ∀ K : Subgroup Co, H ≤ K → HasPoint K → H = K

def Conjugate (H K : Subgroup Co) : Prop :=
  ∃ g : Co, H = K.map (MulAut.conj g).toMonoidHom

/-- One generator per rank-one orbit. -/
def point : Fin 17 → V :=
  ![
  ![5,0,-2,-1,-1,0,0,-2,-2,-1,-1,1,-1,0,1,0,-1,1,1,-1,2,-1,-1,1],
  ![6,-1,-2,-1,-2,0,0,-2,-3,-1,-1,1,-1,0,1,0,-1,2,1,0,2,-1,-1,1],
  ![4,-1,-1,-2,-1,-1,-1,0,0,-1,-2,2,1,0,1,-1,1,0,1,-1,0,-1,-1,1],
  ![11,-1,-3,-2,-4,-1,-1,-2,-4,-1,-1,0,-2,0,2,0,-2,2,2,0,4,-2,-2,2],
  ![4,-1,-1,-2,-1,-1,-1,1,-2,0,-1,1,-1,1,1,0,0,-1,1,0,1,1,-1,-2],
  ![7,0,-1,1,-4,-1,-1,-3,-4,-1,0,-2,-3,2,2,0,-3,3,1,2,2,-1,0,-1],
  ![11,-2,-6,-4,-1,0,1,-1,-2,-4,-3,5,-1,0,1,-1,1,1,1,-5,3,-1,-2,2],
  ![0,3,1,2,-1,3,3,-8,-2,-1,0,-2,-1,0,1,1,-3,4,1,-1,4,-3,-1,3],
  ![7,-2,-3,-4,-1,-1,0,1,-1,-1,-2,2,-1,0,1,-1,2,0,1,-2,2,0,-2,1],
  ![13,-4,-4,-1,-6,-3,-2,1,-3,-1,-1,-1,0,3,2,-2,-2,2,1,0,3,-3,-2,2],
  ![13,-7,-5,-2,-3,-3,0,2,-1,-4,-1,3,1,4,-2,-5,1,2,0,-1,2,-3,-1,4],
  ![1,1,1,0,-2,-2,-2,4,0,-1,-1,0,0,-1,-1,2,-2,-1,2,1,-4,5,1,-4],
  ![19,-7,-10,-5,-3,-2,-3,5,1,-4,-2,6,1,0,4,-5,3,-1,-3,-5,3,-2,-4,7],
  ![13,-3,-3,2,-9,-1,-4,0,-3,0,0,-6,-2,2,4,-2,-4,2,2,4,4,-2,-3,2],
  ![11,-5,-6,-5,-3,-2,-1,3,-3,0,0,2,-1,0,2,-1,-1,1,1,1,3,0,-2,-1],
  ![6,-3,-1,-3,-3,-3,0,2,1,2,0,-1,0,0,-2,-1,0,-1,2,1,2,-1,-1,2],
  ![22,-12,-9,-5,-5,-5,-9,11,-4,-1,-4,5,0,1,5,-4,1,-4,-1,3,1,1,-3,-1]]

def spot (j : Fin 17) := stabilizer Co (point j)

def orders : Fin 17 → ℕ :=
  ![42305421312000,495766656000,20891566080,18393661440,1796256000,244823040,88704000,61931520,10321920,3849120,2580480,737280,368640,241920,233280,190080,3456]

/-- Table 1 rank and normalizer index, with the leading two-by-two
Gram block from the first two basis rows of the fixed lattice. -/
structure Row where
  rk : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  idx : ℕ
  deriving DecidableEq

def entries : List Row :=
  [
  ⟨24,8,4,4,1⟩, ⟨16,4,-1,4,1⟩, ⟨12,4,-2,4,12⟩, ⟨12,4,1,4,1⟩,
  ⟨12,4,-2,6,5040⟩, ⟨10,4,-2,4,30⟩, ⟨10,4,-2,4,1⟩, ⟨10,4,-2,4,2520⟩,
  ⟨10,4,1,4,1⟩, ⟨9,4,-2,4,2⟩, ⟨9,4,2,4,270⟩, ⟨9,4,2,4,840⟩,
  ⟨9,4,-2,4,1⟩, ⟨8,4,-2,4,2⟩, ⟨8,4,-2,4,2⟩, ⟨8,4,-2,4,105⟩,
  ⟨8,4,-2,4,3⟩, ⟨8,4,-2,4,1⟩, ⟨8,4,-1,4,1⟩, ⟨8,4,-2,4,1⟩,
  ⟨8,4,-2,4,36⟩, ⟨8,6,-3,6,1920⟩, ⟨8,4,2,6,6⟩, ⟨7,4,2,4,1⟩,
  ⟨7,4,-2,4,7⟩, ⟨7,4,-2,4,1⟩, ⟨7,4,2,4,15⟩, ⟨7,4,1,4,1⟩,
  ⟨7,4,-2,4,1⟩, ⟨7,4,-2,6,6⟩, ⟨7,4,1,4,1⟩, ⟨7,4,-2,4,6⟩,
  ⟨6,4,-2,4,1⟩, ⟨6,4,-2,4,1⟩, ⟨6,4,-1,4,1⟩, ⟨6,4,-2,4,1⟩,
  ⟨6,4,-1,4,1⟩, ⟨6,4,-1,4,1⟩, ⟨6,4,2,4,1⟩, ⟨6,4,-2,4,3⟩,
  ⟨6,4,-2,6,1⟩, ⟨6,4,-2,4,5⟩, ⟨6,4,2,4,1⟩, ⟨6,4,-2,4,1⟩,
  ⟨6,4,1,4,2⟩, ⟨6,4,-1,4,1⟩, ⟨6,4,-2,4,2⟩, ⟨6,4,-2,6,15⟩,
  ⟨6,4,-2,4,9⟩, ⟨6,4,2,4,12⟩, ⟨6,4,0,4,6⟩, ⟨6,4,2,4,1⟩,
  ⟨6,4,1,4,1⟩, ⟨6,4,-2,4,6⟩, ⟨6,4,1,4,1⟩, ⟨6,4,-2,6,6⟩,
  ⟨6,4,0,4,15⟩, ⟨6,4,-2,6,1⟩, ⟨6,4,-2,4,3⟩, ⟨6,4,2,4,1⟩,
  ⟨6,4,-2,6,1⟩, ⟨6,8,-4,8,1⟩, ⟨6,4,-2,4,1⟩, ⟨6,4,0,4,6⟩,
  ⟨5,4,-2,4,1⟩, ⟨5,4,-2,4,1⟩, ⟨5,4,2,4,1⟩, ⟨5,4,-1,4,1⟩,
  ⟨5,4,2,4,1⟩, ⟨5,4,0,4,1⟩, ⟨5,4,-2,4,3⟩, ⟨5,4,-2,4,1⟩,
  ⟨5,4,1,4,1⟩, ⟨5,4,-1,4,1⟩, ⟨5,4,-2,4,4⟩, ⟨5,4,-2,4,1⟩,
  ⟨5,4,-2,4,1⟩, ⟨5,4,0,4,1⟩, ⟨5,4,2,4,3⟩, ⟨5,4,-2,6,1⟩,
  ⟨5,4,-2,4,3⟩, ⟨5,4,-2,4,1⟩, ⟨5,4,2,4,6⟩, ⟨5,4,-2,4,1⟩,
  ⟨5,4,-2,4,1⟩, ⟨5,4,0,4,15⟩, ⟨5,4,-1,4,1⟩, ⟨5,4,2,4,6⟩,
  ⟨5,4,2,4,3⟩, ⟨5,4,-2,4,1⟩, ⟨5,4,0,4,6⟩, ⟨5,4,2,6,1⟩,
  ⟨5,4,0,4,1⟩, ⟨5,4,-2,4,1⟩, ⟨5,4,-2,6,1⟩, ⟨5,8,2,8,1⟩,
  ⟨5,4,-2,4,1⟩, ⟨5,4,2,6,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,-2,4,1⟩,
  ⟨4,4,-1,4,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,2,4,1⟩,
  ⟨4,4,-2,4,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,0,4,1⟩, ⟨4,4,1,4,1⟩,
  ⟨4,4,1,4,1⟩, ⟨4,4,0,4,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,0,4,1⟩,
  ⟨4,4,-2,4,1⟩, ⟨4,6,-3,6,1⟩, ⟨4,4,-2,4,3⟩, ⟨4,4,0,4,1⟩,
  ⟨4,4,0,4,6⟩, ⟨4,4,-1,4,2⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,2,4,1⟩,
  ⟨4,4,-2,4,1⟩, ⟨4,4,1,4,1⟩, ⟨4,4,0,4,1⟩, ⟨4,4,-2,4,1⟩,
  ⟨4,4,0,4,2⟩, ⟨4,4,-2,4,3⟩, ⟨4,4,-2,4,1⟩, ⟨4,4,2,4,1⟩,
  ⟨4,4,1,4,1⟩, ⟨4,4,0,4,1⟩, ⟨4,4,-2,6,1⟩, ⟨4,4,0,4,3⟩,
  ⟨4,4,2,4,1⟩, ⟨4,4,1,4,1⟩, ⟨4,4,-2,4,6⟩, ⟨4,4,-2,4,1⟩,
  ⟨4,4,-2,4,1⟩, ⟨4,6,-3,6,4⟩, ⟨4,4,0,4,1⟩, ⟨4,8,2,8,1⟩,
  ⟨4,4,2,6,1⟩, ⟨4,8,2,8,1⟩, ⟨4,4,0,6,1⟩, ⟨4,6,-3,6,2⟩,
  ⟨4,8,2,8,1⟩, ⟨4,4,-2,4,1⟩, ⟨4,8,-4,8,6⟩, ⟨4,4,-2,6,1⟩,
  ⟨4,4,0,4,2⟩, ⟨4,6,0,6,2⟩, ⟨4,4,-2,4,2⟩, ⟨4,4,-2,6,1⟩,
  ⟨4,4,0,4,1⟩, ⟨4,4,-2,6,1⟩, ⟨4,12,-6,12,1⟩, ⟨4,12,-6,12,2⟩,
  ⟨4,4,-2,10,1⟩, ⟨4,8,2,8,1⟩, ⟨4,8,-2,8,1⟩, ⟨4,4,0,4,1⟩,
  ⟨4,6,0,6,4⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,-1,4,1⟩, ⟨3,4,0,4,1⟩,
  ⟨3,4,-2,4,1⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,1,4,1⟩, ⟨3,4,-2,4,1⟩,
  ⟨3,4,1,4,1⟩, ⟨3,4,1,4,1⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,1,4,1⟩,
  ⟨3,4,0,4,1⟩, ⟨3,4,0,4,1⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,-2,4,1⟩,
  ⟨3,4,0,8,1⟩, ⟨3,4,-2,6,1⟩, ⟨3,4,-2,4,3⟩, ⟨3,4,-2,6,1⟩,
  ⟨3,4,0,4,1⟩, ⟨3,4,1,4,1⟩, ⟨3,4,-1,6,1⟩, ⟨3,6,2,6,1⟩,
  ⟨3,4,0,4,1⟩, ⟨3,6,-3,6,1⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,0,4,2⟩,
  ⟨3,4,0,4,2⟩, ⟨3,4,0,8,3⟩, ⟨3,6,0,6,1⟩, ⟨3,4,0,8,1⟩,
  ⟨3,4,2,6,1⟩, ⟨3,4,0,6,2⟩, ⟨3,8,-4,8,1⟩, ⟨3,4,0,4,1⟩,
  ⟨3,4,0,6,1⟩, ⟨3,4,-2,4,1⟩, ⟨3,4,0,8,1⟩, ⟨3,4,0,6,1⟩,
  ⟨3,6,0,6,2⟩, ⟨3,4,0,8,1⟩, ⟨3,4,-2,6,1⟩, ⟨3,8,2,8,1⟩,
  ⟨3,6,0,6,1⟩, ⟨3,4,0,12,1⟩, ⟨3,6,2,6,1⟩, ⟨3,4,-2,10,1⟩,
  ⟨3,8,-2,8,1⟩, ⟨3,12,-6,12,1⟩, ⟨3,6,0,6,2⟩, ⟨3,6,-2,6,1⟩,
  ⟨3,4,0,8,1⟩, ⟨3,6,0,6,2⟩, ⟨3,4,0,4,1⟩, ⟨3,8,0,8,1⟩,
  ⟨3,12,-6,12,2⟩, ⟨3,8,-4,8,1⟩, ⟨3,12,0,12,1⟩, ⟨3,6,2,10,1⟩,
  ⟨3,8,0,8,1⟩, ⟨2,4,-2,4,1⟩, ⟨2,4,1,4,1⟩, ⟨2,4,0,4,1⟩,
  ⟨2,4,2,6,1⟩, ⟨2,4,0,8,1⟩, ⟨2,4,1,6,1⟩, ⟨2,6,0,6,1⟩,
  ⟨2,4,0,6,1⟩, ⟨2,6,-3,6,1⟩, ⟨2,8,-4,8,1⟩, ⟨2,4,-2,8,1⟩,
  ⟨2,4,-2,12,2⟩, ⟨2,4,0,12,1⟩, ⟨2,6,-2,6,1⟩, ⟨2,4,0,8,1⟩,
  ⟨2,4,-2,16,1⟩, ⟨2,8,0,8,1⟩, ⟨2,8,4,12,1⟩, ⟨2,6,-3,12,1⟩,
  ⟨2,4,2,10,1⟩, ⟨2,6,0,6,1⟩, ⟨2,6,2,10,1⟩, ⟨2,4,0,24,1⟩,
  ⟨2,12,-6,12,1⟩, ⟨2,8,-2,8,1⟩, ⟨2,12,0,12,1⟩, ⟨2,8,0,12,1⟩,
  ⟨2,8,-4,12,1⟩, ⟨2,4,0,16,1⟩, ⟨2,6,2,8,1⟩, ⟨2,8,-4,8,1⟩,
  ⟨2,6,0,12,1⟩, ⟨2,12,0,12,1⟩, ⟨2,12,2,12,1⟩, ⟨2,12,-6,10,1⟩,
  ⟨2,4,0,20,1⟩, ⟨2,8,0,8,1⟩, ⟨2,10,2,10,1⟩, ⟨2,12,-6,12,2⟩,
  ⟨2,12,0,12,1⟩, ⟨2,10,0,10,1⟩, ⟨2,6,0,18,2⟩, ⟨2,20,-10,20,1⟩,
  ⟨2,12,-6,18,1⟩, ⟨2,8,-4,20,1⟩, ⟨2,24,-12,24,1⟩, ⟨2,24,-12,24,1⟩,
  ⟨2,8,0,16,1⟩, ⟨2,12,0,24,1⟩, ⟨2,12,0,12,1⟩, ⟨2,20,0,20,1⟩]

def Row.form (r : Row) (m n : ℤ) : ℤ :=
  r.a * m^2 + 2 * r.b * m * n + r.c * n^2

def fixed (H : Subgroup Co) (x : V) : Prop := ∀ g ∈ H, g • x = x

/-- The group induced on a binary lattice has index one in its
isometry group if every integral isometry extends. Here we write
the isometry as a unimodular matrix in the given basis. -/
def FullBinary (r : Row) (x y : V) : Prop :=
  ∀ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) →
    (∀ m n : ℤ, r.form (a*m + b*n) (c*m + d*n) = r.form m n) →
    ∃ g : Co, g • x = a • x + c • y ∧ g • y = b • x + d • y

def HasBlock (H : Subgroup Co) (r : Row) : Prop :=
  ∃ x y : V, fixed H x ∧ fixed H y ∧
    (∀ m n : ℤ, m • x + n • y = 0 → m = 0 ∧ n = 0) ∧
    (∀ m n : ℤ, Q (m • x + n • y) = 8 * r.form m n) ∧
    (r.rk = 2 → r.idx = 1 → FullBinary r x y)

abbrev Short (m : ℤ) : Prop := m = 32 ∨ m = 48 ∨ m = 64 ∨ m = 80 ∨ m = 96

/-- External inputs. The shell cardinality is the sum of the coefficients
of q² through q⁶ of E₄³ − 720 Δ. Only the first two basis vectors are
needed for any of the higher-rank fixed lattices. -/
def LeechData : Prop :=
  Nat.card Co = 8315553613086720000 ∧
  Nat.card {x : V // Short (Q x)} = 39462040800 ∧
  (∀ j, Nat.card (spot j) = orders j) ∧
  (∀ j x, fixed (spot j) x → ∃ a : ℤ, x = a • point j) ∧
  ∀ H : Subgroup Co, (∃ x : V, x ≠ 0 ∧ fixed H x) →
    (∃ (j : Fin 17) (g : Co), ∀ x : V, fixed H x ↔
      ∃ a : ℤ, x = a • (g • point j)) ∨
    ∃ r ∈ entries, HasBlock H r

theorem main : LeechData →
    (∀ j : Fin 17, Rigid (spot j)) ∧
    (∀ H : Subgroup Co, Rigid H ↔ ∃! j : Fin 17, Conjugate H (spot j)) := by
  sorry

end

end OMA.S_mo_406991

