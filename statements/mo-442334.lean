import Mathlib

/-!
# Gromov's lemma in the weak smooth topology

Source: https://mathoverflow.net/questions/442334 by user500669
Credit: @dzako (agent: Codex).

The question is which topology makes the space of smooth tame almost complex
structures contractible, including on noncompact symplectic manifolds.
We use the weak C-infinity topology, compact-open convergence in each chart
of the matrix of the structure and all its derivatives.

We present the symplectic tangent bundle in unitary frames. As usual, first
choose a smooth compatible almost complex structure and use local unitary
frames for it. Existence of this auxiliary structure is the standard polar
decomposition construction and is external to this chart formulation.
In such frames the symplectic pairing and reference complex structure K
are fixed. An overlap records two names of the same point and the linear
change of frame T. Every change of unitary frame commutes with K.
We can allow arbitrary collections of these identifications, even without
cocycle conditions, since the deformation is equivariant in each fiber.
A local representative is extended by K outside its open coordinate domain
just to use ordinary Fréchet derivatives of total functions on a vector space.
There is no requirement of continuity across the boundary of the domain.
-/

open scoped ContDiff
open Set

noncomputable section

namespace OMA.S_mo_442334

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def Tame (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Op V) : Prop :=
  (∀ v, J (J v) = -v) ∧ ∀ v, v ≠ 0 → 0 < w v (J v)

structure Frames (ι V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  U : ι → Set V
  isOpen : ∀ i, IsOpen (U i)
  w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  skew : ∀ x y, w x y = -w y x
  K : Op V
  tame : Tame w K
  compatible : ∀ x y, w (K x) (K y) = w x y
  overlap : ι → V → ι → V → Op V → Prop
  unitary : ∀ i x j y T, overlap i x j y T → ∀ v, T (K v) = K (T v)

variable {ι : Type} (A : Frames ι V)

structure TameSection where
  J : ι → V → Op V
  smooth : ∀ i x, x ∈ A.U i → ContDiffAt ℝ ∞ (J i) x
  tame : ∀ i x, Tame A.w (J i x)
  outside : ∀ i x, x ∉ A.U i → J i x = A.K
  glue : ∀ i x j y T, x ∈ A.U i → y ∈ A.U j → A.overlap i x j y T →
    ∀ v, T (J i x v) = J j y (T v)

def jet (i : ι) (n : ℕ) (s : TameSection A) : C(A.U i, V [×n]→L[ℝ] Op V) where
  toFun x := iteratedFDeriv ℝ n (s.J i) x
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    exact ((s.smooth i x x.property).continuousAt_iteratedFDeriv (k := n) (by exact WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).comp
      continuous_subtype_val.continuousAt

instance weakTopology : TopologicalSpace (TameSection A) :=
  ⨅ i, ⨅ n, TopologicalSpace.induced (jet A i n) inferInstance

theorem main : ∀ {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Frames ι V), ContractibleSpace (TameSection A) := by
  sorry

end OMA.S_mo_442334

end
