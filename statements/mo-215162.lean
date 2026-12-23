import Mathlib

/-!
# A finite exceptional sequence cannot be full on a nonproper smooth variety

MO 215162, including the proposed variant with proper support. No assumption
on c₁ is needed. The order matters: we do not stipulate finite Ext between
earlier and later terms. We derive this finiteness successively.

Use the complex points of X in their ordinary topology. The formalization
uses the following general properties of bounded coherent complexes on a
smooth separated complex variety. They are independent of any collection.

* H is total Ext, the direct sum over all degrees, with the grading forgotten.
  Its triangle exact sequences, shift identifications and retract injections,
  and the corresponding support inclusions are recorded below. A proper
  source support gives finite total Ext by coherent proper finiteness:
  the complexes are perfect and the internal Hom has proper support.
* Every nonproper closed subvariety contains a closed affine integral curve.
  Indeed take a proper compactification, a boundary point in the closure of
  a nonproper component, and an integral curve through it meeting the open
  part (cut locally at that point, then take the closure). The resulting
  noncomplete curve in X is affine. Use a finite surjective coordinate t on
  this curve by Noether normalization. For C its structure sheaf, Z(a) the
  structure sheaf of its fiber and p(a) any point of that fiber, multiplication
  gives the triangle C --(t-a)--> C --> Z(a). The operator on H(C,E) is
  u-a, with u precomposition by t. The three exactness clauses are consecutive
  terms of this long exact sequence, summed over the grading.
* A finite length sheaf Z meeting supp(E) has nonzero total Ext to E.
  Indeed Z dualized and E are perfect with nonzero derived fibers at the
  common point by Nakayama. Their tensor still has nonzero fiber over this
  field and its cohomology, supported at finitely many points, is detected
  by global sections. In the compact-support variant each point is supported
  by a skyscraper sheaf.

We prove the curve test using the spectrum of u, derive proper support for
every term by induction and prove the obstruction to generation by thick
closure. No converse to proper finiteness or admissibility is assumed.
-/

namespace OMA.S_mo_215162

structure Operations (X T : Type) where
  supp : T → Set X
  shift : T → ℤ → T
  retract : T → T → Prop
  triangle : T → T → T → Prop
  shiftSupp : ∀ E i, supp (shift E i) ⊆ supp E
  retractSupp : ∀ E F, retract E F → supp E ⊆ supp F
  triangleSupp : ∀ A B C, triangle A B C → supp B ⊆ supp A ∪ supp C
  point : ∀ x, ∃ E, x ∈ supp E

variable {X T : Type}

def Full (D : Operations X T) {n : ℕ} (s : Fin n → T) : Prop :=
  ∀ P : T → Prop, (∀ i, P (s i)) →
    (∀ E i, P E → P (D.shift E i)) →
    (∀ E F, D.retract E F → P F → P E) →
    (∀ A B C, D.triangle A B C → P A → P C → P B) → ∀ E, P E

abbrev ExtSpace := ModuleCat.{0} ℂ

def FiberSequence (V W : ExtSpace) (f : Module.End ℂ V) : Prop :=
  ∃ (g : V →ₗ[ℂ] W) (h : W →ₗ[ℂ] V),
    Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f

structure ExtData [TopologicalSpace X] (D : Operations X T) where
  H : T → T → ExtSpace
  shift : ∀ A E i, Nonempty (H (D.shift A i) E ≃ₗ[ℂ] H A E)
  retract : ∀ A B E, D.retract A B → ∃ f : H A E →ₗ[ℂ] H B E, Function.Injective f
  triangle : ∀ A B C E, D.triangle A B C →
    ∃ (f : H C E →ₗ[ℂ] H B E) (g : H B E →ₗ[ℂ] H A E), Function.Exact f g
  proper : ∀ A E, IsCompact (D.supp A) → FiniteDimensional ℂ (H A E)
  overlap : ∀ Z E x, (D.supp Z).Finite → x ∈ D.supp Z → x ∈ D.supp E →
    Nontrivial (H Z E)
  curve : ∀ E, ¬ IsCompact (D.supp E) →
    ∃ (C : T) (Z : ℂ → T) (p : ℂ → X), D.supp C ⊆ D.supp E ∧
      (∀ a, p a ∈ D.supp C ∧ p a ∈ D.supp (Z a) ∧ (D.supp (Z a)).Finite) ∧
      (∀ F, ∃ u : Module.End ℂ (H C F),
        ∀ a : ℂ, FiberSequence (H C F) (H (Z a) F) (u - a • 1))

theorem main : ∀ (X T : Type) [TopologicalSpace X] (D : Operations X T)
    (n : ℕ) (s : Fin n → T),
    ((∀ i, IsCompact (D.supp (s i))) → Full D s → IsCompact (Set.univ : Set X)) ∧
    (∀ H : ExtData D,
      (∀ i, Nonempty (H.H (s i) (s i) ≃ₗ[ℂ] ℂ)) →
      (∀ i j, i < j → Subsingleton (H.H (s j) (s i))) →
      Full D s → (∀ i, IsCompact (D.supp (s i))) ∧ IsCompact (Set.univ : Set X)) := by
  sorry

end OMA.S_mo_215162
