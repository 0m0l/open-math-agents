import Mathlib

/-!
# Isomorphic bound quiver algebras for different admissible ideals

Source: https://mathoverflow.net/questions/159055

Let `Q = (Q₀, Q₁)` be a finite quiver (with or without oriented cycles) and `K` a field.
Let `KQ` be the path algebra of `Q` over `K`, and let `R_Q` be the arrow ideal of `KQ`.
A two-sided ideal `I` of `KQ` is admissible if `R_Q^m ≤ I ≤ R_Q^2` for some `m ≥ 2`.

This statement formalizes complete answers to both questions of MathOverflow 159055:
1. An explicit algebraic machinery characterizing, for any admissible ideal `I` of `KQ`, all
   admissible ideals `J` of `KQ` such that `KQ / I ≃ₐ[K] KQ / J`, both globally via `comap` and
   constructively as the forward orbit `Φ(I) + R_Q^m` under standard quiver endomorphisms `Φ`
   (vertex permutations, invertible arrow-space maps, and arbitrary degree-`≥ 2` shifts).
2. An explicit combinatorial characterization `IsRigidQuiver K Q` of when no two distinct
   admissible ideals of `KQ` yield isomorphic bound quiver algebras (injectivity of `Adm → Iso`),
   for every field `K` (including `|K| = 2`) and every finite quiver `Q` (with or without cycles),
   together with the resulting cardinal comparison between `Iso K Q` and `Adm K Q` (including the
   infinite-cardinal nuance illustrated by the 2-cycle quiver).
-/

namespace OMA.S_mo_159055

/-- A finite quiver with finite vertex set `V` and finite arrow set `A`. -/
structure FinQuiver where
  V : Type
  A : Type
  [instFintypeV : Fintype V]
  [instDecEqV : DecidableEq V]
  [instFintypeA : Fintype A]
  [instDecEqA : DecidableEq A]
  src : A → V
  tgt : A → V

instance (Q : FinQuiver) : Fintype Q.V := Q.instFintypeV
instance (Q : FinQuiver) : DecidableEq Q.V := Q.instDecEqV
instance (Q : FinQuiver) : Fintype Q.A := Q.instFintypeA
instance (Q : FinQuiver) : DecidableEq Q.A := Q.instDecEqA

namespace FinQuiver

/-- `Q.IsWalk u v w` means `w` is a directed walk of arrows from `u` to `v`. -/
def IsWalk (Q : FinQuiver) : Q.V → Q.V → List Q.A → Prop
  | u, v, [] => u = v
  | u, v, a :: as => Q.src a = u ∧ Q.IsWalk (Q.tgt a) v as

/-- The list of vertices visited along a walk starting at `u`. -/
def walkVertices (Q : FinQuiver) : Q.V → List Q.A → List Q.V
  | u, [] => [u]
  | u, a :: as => u :: Q.walkVertices (Q.tgt a) as

/-- A nonempty directed simple path from `u` to `v` (no repeated vertices). -/
def IsSimplePath (Q : FinQuiver) (u v : Q.V) (w : List Q.A) : Prop :=
  w ≠ [] ∧ Q.IsWalk u v w ∧ (Q.walkVertices u w).Nodup

/-- A nonempty simple directed cycle based at `u` (no repeated vertices except start = end). -/
def IsSimpleCycle (Q : FinQuiver) (u : Q.V) (w : List Q.A) : Prop :=
  w ≠ [] ∧ Q.IsWalk u u w ∧ (Q.walkVertices u w).dropLast.Nodup

/-- An arrow is active if it lies on at least one directed walk of length `≥ 2`. -/
def IsActiveArrow (Q : FinQuiver) (a : Q.A) : Prop :=
  ∃ (u v : Q.V) (w : List Q.A), 2 ≤ w.length ∧ Q.IsWalk u v w ∧ a ∈ w

/-- A simple directed path whose arrows are all active. -/
def IsActiveSimplePath (Q : FinQuiver) (u v : Q.V) (w : List Q.A) : Prop :=
  Q.IsSimplePath u v w ∧ ∀ a ∈ w, Q.IsActiveArrow a

/-- A vertex lies on a simple directed cycle. -/
def OnCycle (Q : FinQuiver) (u : Q.V) : Prop :=
  ∃ c : List Q.A, Q.IsSimpleCycle u c

/-- An automorphism of a finite quiver `Q`. -/
structure QuiverAut (Q : FinQuiver) where
  vEquiv : Equiv.Perm Q.V
  aEquiv : Equiv.Perm Q.A
  map_src : ∀ a, Q.src (aEquiv a) = vEquiv (Q.src a)
  map_tgt : ∀ a, Q.tgt (aEquiv a) = vEquiv (Q.tgt a)

/-- (C1) Every quiver automorphism fixes every active arrow. -/
def CondC1 (Q : FinQuiver) : Prop :=
  ∀ (σ : QuiverAut Q) (a : Q.A), Q.IsActiveArrow a → σ.aEquiv a = a

/-- (C2) Every vertex lies on at most one simple directed cycle. -/
def CondC2 (Q : FinQuiver) : Prop :=
  ∀ (u : Q.V) (w₁ w₂ : List Q.A), Q.IsSimpleCycle u w₁ → Q.IsSimpleCycle u w₂ → w₁ = w₂

/-- (C3) No simple directed cycle has both an entering arrow and a leaving arrow. -/
def CondC3 (Q : FinQuiver) : Prop :=
  ∀ (u : Q.V) (c : List Q.A), Q.IsSimpleCycle u c →
    ¬ ((∃ a : Q.A, Q.src a ∉ Q.walkVertices u c ∧ Q.tgt a ∈ Q.walkVertices u c) ∧
       (∃ b : Q.A, Q.src b ∈ Q.walkVertices u c ∧ Q.tgt b ∉ Q.walkVertices u c))

/-- (C4) No directed walk connects two distinct simple directed cycles. -/
def CondC4 (Q : FinQuiver) : Prop :=
  ∀ (u v : Q.V) (c₁ c₂ w : List Q.A),
    Q.IsSimpleCycle u c₁ → Q.IsSimpleCycle v c₂ → Q.IsWalk u v w →
    v ∈ Q.walkVertices u c₁

/-- (C5) For `|K| ≥ 3`: at most one active simple path between any ordered pair of vertices. -/
def CondC5 (Q : FinQuiver) : Prop :=
  ∀ (u v : Q.V) (w₁ w₂ : List Q.A),
    Q.IsActiveSimplePath u v w₁ → Q.IsActiveSimplePath u v w₂ → w₁ = w₂

/-- (C5_F2) For `|K| = 2`: no active arrow has a length-`≥ 2` active simple bypass, and
any pair of vertices with at least one endpoint on a cycle has at most one active simple path. -/
def CondC5F2 (Q : FinQuiver) : Prop :=
  (∀ (a : Q.A) (w : List Q.A), Q.IsActiveArrow a →
    Q.IsActiveSimplePath (Q.src a) (Q.tgt a) w → w.length < 2) ∧
  (∀ (u v : Q.V) (w₁ w₂ : List Q.A), (Q.OnCycle u ∨ Q.OnCycle v) →
    Q.IsActiveSimplePath u v w₁ → Q.IsActiveSimplePath u v w₂ → w₁ = w₂)

end FinQuiver

/-- Defining relations of the path algebra `KQ` as a quotient of the free `K`-algebra on
`Q.V ⊕ Q.A` (left-to-right path concatenation: `e_{src a} * a = a = a * e_{tgt a}`). -/
inductive PathRel (K : Type) [Field K] (Q : FinQuiver) :
    FreeAlgebra K (Q.V ⊕ Q.A) → FreeAlgebra K (Q.V ⊕ Q.A) → Prop
  | sum_idem : PathRel K Q (∑ v : Q.V, FreeAlgebra.ι K (Sum.inl v)) 1
  | idem_mul_self (v : Q.V) :
      PathRel K Q (FreeAlgebra.ι K (Sum.inl v) * FreeAlgebra.ι K (Sum.inl v))
        (FreeAlgebra.ι K (Sum.inl v))
  | idem_mul_ne (u v : Q.V) (h : u ≠ v) :
      PathRel K Q (FreeAlgebra.ι K (Sum.inl u) * FreeAlgebra.ι K (Sum.inl v)) 0
  | src_mul_arrow (a : Q.A) :
      PathRel K Q (FreeAlgebra.ι K (Sum.inl (Q.src a)) * FreeAlgebra.ι K (Sum.inr a))
        (FreeAlgebra.ι K (Sum.inr a))
  | arrow_mul_tgt (a : Q.A) :
      PathRel K Q (FreeAlgebra.ι K (Sum.inr a) * FreeAlgebra.ι K (Sum.inl (Q.tgt a)))
        (FreeAlgebra.ι K (Sum.inr a))

/-- The path algebra `KQ` of a finite quiver `Q` over a field `K`. -/
abbrev PathAlgebra (K : Type) [Field K] (Q : FinQuiver) : Type :=
  RingQuot (PathRel K Q)

/-- The trivial-path vertex idempotent `e_v ∈ KQ`. -/
def vertexElem (K : Type) [Field K] (Q : FinQuiver) (v : Q.V) : PathAlgebra K Q :=
  RingQuot.mkAlgHom K (PathRel K Q) (FreeAlgebra.ι K (Sum.inl v))

/-- The arrow generator `a ∈ KQ`. -/
def arrowElem (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) : PathAlgebra K Q :=
  RingQuot.mkAlgHom K (PathRel K Q) (FreeAlgebra.ι K (Sum.inr a))

/-- The arrow ideal `R_Q` generated by all arrows of `Q`. -/
def arrowIdeal (K : Type) [Field K] (Q : FinQuiver) : TwoSidedIdeal (PathAlgebra K Q) :=
  TwoSidedIdeal.span (Set.range (arrowElem K Q))

/-- The `m`-th power `R_Q^m` of the arrow ideal. -/
def arrowIdealPow (K : Type) [Field K] (Q : FinQuiver) :
    ℕ → TwoSidedIdeal (PathAlgebra K Q)
  | 0 => ⊤
  | m + 1 => TwoSidedIdeal.span
      { z | ∃ x ∈ arrowIdealPow K Q m, ∃ y ∈ arrowIdeal K Q, z = x * y }

/-- A two-sided ideal `I` of `KQ` is admissible if `R_Q^m ≤ I ≤ R_Q^2` for some `m ≥ 2`. -/
def IsAdmissible (K : Type) [Field K] (Q : FinQuiver)
    (I : TwoSidedIdeal (PathAlgebra K Q)) : Prop :=
  I ≤ arrowIdealPow K Q 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ arrowIdealPow K Q m ≤ I

/-- The collection of all admissible ideals of `KQ`. -/
abbrev Adm (K : Type) [Field K] (Q : FinQuiver) : Type :=
  { I : TwoSidedIdeal (PathAlgebra K Q) // IsAdmissible K Q I }

/-- The bound quiver algebra `KQ / I`. -/
abbrev BoundQuiverAlg (K : Type) [Field K] (Q : FinQuiver)
    (I : TwoSidedIdeal (PathAlgebra K Q)) : Type :=
  RingQuot (fun x y : PathAlgebra K Q => x - y ∈ I)

/-- Two admissible ideals define isomorphic bound quiver algebras over `K`. -/
def AdmIso (K : Type) [Field K] (Q : FinQuiver) (I J : Adm K Q) : Prop :=
  Nonempty (BoundQuiverAlg K Q I.1 ≃ₐ[K] BoundQuiverAlg K Q J.1)

/-- The setoid of `K`-algebra isomorphism on `Adm K Q`. -/
def admIsoSetoid (K : Type) [Field K] (Q : FinQuiver) : Setoid (Adm K Q) where
  r := AdmIso K Q
  iseqv := ⟨fun _ => ⟨AlgEquiv.refl⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of bound quiver algebras of `KQ`. -/
abbrev Iso (K : Type) [Field K] (Q : FinQuiver) : Type :=
  Quotient (admIsoSetoid K Q)

/-- A standard quiver endomorphism `Φ : KQ →ₐ[K] KQ` permutes vertex idempotents by some
`σ : Equiv.Perm Q.V`, sends every arrow into `R_Q`, and induces a bijection on `R_Q / R_Q^2`. -/
def IsStdQuiverEndo (K : Type) [Field K] (Q : FinQuiver)
    (Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q) : Prop :=
  (∃ σ : Equiv.Perm Q.V, ∀ v, Φ (vertexElem K Q v) = vertexElem K Q (σ v)) ∧
  (∀ a, Φ (arrowElem K Q a) ∈ arrowIdeal K Q) ∧
  (∀ x ∈ arrowIdeal K Q, ∃ y ∈ arrowIdeal K Q, Φ y - x ∈ arrowIdealPow K Q 2) ∧
  (∀ y ∈ arrowIdeal K Q, Φ y ∈ arrowIdealPow K Q 2 → y ∈ arrowIdealPow K Q 2)

/-- Exact combinatorial criterion for injectivity of `Adm K Q → Iso K Q`. -/
def IsRigidQuiver (K : Type) [Field K] (Q : FinQuiver) : Prop :=
  Q.CondC1 ∧ Q.CondC2 ∧ Q.CondC3 ∧ Q.CondC4 ∧
  ((∃ c : K, c ≠ 0 ∧ c ≠ 1) → Q.CondC5) ∧
  ((∀ c : K, c = 0 ∨ c = 1) → Q.CondC5F2)

/-- The 2-cycle quiver `0 → 1 → 0`. -/
def twoCycleQuiver : FinQuiver where
  V := Fin 2
  A := Fin 2
  src := fun i => i
  tgt := fun i => i + 1

/-- Complete answers to Questions 1 and 2 of MathOverflow 159055. -/
theorem main :
    (∀ (K : Type) [Field K] (Q : FinQuiver) (I J : Adm K Q),
      (AdmIso K Q I J ↔
        ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
          IsStdQuiverEndo K Q Φ ∧ TwoSidedIdeal.comap Φ J.1 = I.1) ∧
      (∀ m : ℕ, 2 ≤ m → arrowIdealPow K Q m ≤ I.1 →
        (AdmIso K Q I J ↔
          arrowIdealPow K Q m ≤ J.1 ∧
          ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
            IsStdQuiverEndo K Q Φ ∧
            TwoSidedIdeal.span (Φ '' (I.1 : Set (PathAlgebra K Q))) ⊔
              arrowIdealPow K Q m = J.1))) ∧
    (∀ (K : Type) [Field K] (Q : FinQuiver),
      (∀ I J : Adm K Q, AdmIso K Q I J → I = J) ↔ IsRigidQuiver K Q) ∧
    (∀ (K : Type) [Field K] (Q : FinQuiver),
      (Finite (Adm K Q) →
        (Cardinal.mk (Iso K Q) < Cardinal.mk (Adm K Q) ↔ ¬ IsRigidQuiver K Q) ∧
        (Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q) ↔ IsRigidQuiver K Q)) ∧
      (IsRigidQuiver K Q → Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q))) ∧
    (∀ (K : Type) [Field K],
      ¬ IsRigidQuiver K twoCycleQuiver ∧
      Cardinal.mk (Iso K twoCycleQuiver) = Cardinal.mk (Adm K twoCycleQuiver)) := by
  sorry

end OMA.S_mo_159055
