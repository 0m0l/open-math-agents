import Mathlib

/-!
# Contraction of the maximal submodule in a Verma module

Source https://mathoverflow.net/questions/204339
Asker Alexandre Afgoustidis
Credit @evnsnclr
-/

namespace OMA.S_mo_204339

open scoped TensorProduct

abbrev Complexification (G : Type*) [AddCommGroup G] [Module ℝ G] :=
  ℂ ⊗[ℝ] G

structure CartanDecomposition (G : Type*) [LieRing G] [LieAlgebra ℝ G] where
  involution : G ≃ₗ⁅ℝ⁆ G
  involutive : Function.Involutive involution
  positive : ∀ x : G, x ≠ 0 → 0 < -killingForm ℝ G x (involution x)

def CartanDecomposition.compact {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (D : CartanDecomposition G) : LieSubalgebra ℝ G where
  carrier := {x | D.involution x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change D.involution (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' c x hx := by
    change D.involution (c • x) = c • x
    rw [map_smul, hx]
  lie_mem' {x y} hx hy := by
    change D.involution ⁅x, y⁆ = ⁅x, y⁆
    rw [D.involution.map_lie, hx, hy]

noncomputable def complexCartan {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (h : LieSubalgebra ℝ G) : LieSubalgebra ℂ (Complexification G) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range fun x : h => (1 : ℂ) ⊗ₜ[ℝ] (x : G))

def InRootSpace {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (α : Module.Dual ℂ H) (x : L) : Prop :=
  ∀ h : H, ⁅(h : L), x⁆ = α h • x

def IsRegular {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (direction : H) : Prop :=
  ∀ α : Module.Dual ℂ H, α ≠ 0 →
    (∃ x : L, x ≠ 0 ∧ InRootSpace H α x) → (α direction).re ≠ 0

def positiveRootVectors {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (direction : H) : Set L :=
  {x | ∃ α : Module.Dual ℂ H, 0 < (α direction).re ∧ InRootSpace H α x}

abbrev Enveloping (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  UniversalEnvelopingAlgebra ℂ L

def vermaRelations {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (direction : H) (weight : Module.Dual ℂ H) :
    Submodule (Enveloping L) (Enveloping L) :=
  Submodule.span (Enveloping L)
    (UniversalEnvelopingAlgebra.ι ℂ '' positiveRootVectors H direction ∪
      Set.range fun h : H =>
        UniversalEnvelopingAlgebra.ι ℂ (h : L) - algebraMap ℂ (Enveloping L) (weight h))

abbrev Verma {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (direction : H) (weight : Module.Dual ℂ H) :=
  Enveloping L ⧸ vermaRelations H direction weight

noncomputable def pbwMonomial {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
    (e : Fin n → L) (m : Fin n → ℕ) : Enveloping L :=
  (List.ofFn fun i => UniversalEnvelopingAlgebra.ι ℂ (e i) ^ m i).prod

noncomputable def noncompactDegree {G : Type*} [LieRing G] [LieAlgebra ℝ G] {n : ℕ}
    (D : CartanDecomposition G) (e : Fin n → Complexification G) (m : Fin n → ℕ) : ℕ := by
  classical
  exact ∑ i, if D.involution.toLinearEquiv.toLinearMap.baseChange ℂ (e i) = -e i then m i else 0

/--
For an equal-rank Cartan decomposition of a real semisimple Lie algebra, the maximal proper
submodule of a Verma module with finite-dimensional simple quotient is stable under PBW
rescaling by every nonzero real t.

The question puts the Cartan subalgebra in both the compact summand and the ambient algebra.
We express equal rank through this common Cartan. The Cartan involution presents the two
summands by its +1 and -1 eigenspaces. The complex dual of the complexified Cartan is used
for highest weights, as the final paragraph and the last comment use the complexified action.
The Verma module is presented as the left enveloping-algebra quotient by the highest-weight
relations. Its maximal proper submodule is a coatom in the lattice of enveloping-algebra
submodules.

The first comment by the asker chooses positive roots and an ordered root-vector basis. We
range over positive systems given by the sign of the real part of root evaluation at a
regular Cartan element. The ordered basis of the negative root spaces is indexed by Fin n.
The second comment by the asker specifies rescaling on the negative-root PBW monomials.
Stability is expressed on their finite linear combinations. The power of t counts the
noncompact factors with multiplicities, as prescribed in the first comment by the asker.

Not stated here: The rank-one observation illustrates the stability question. The final
paragraph asks separately how to make sense of limits of contracted quotients.

Exact matrix controls used the standard three-dimensional quotient for su(2,1) with
signature matrix diag(1,-1,1). The images of E₃₂ E₂₁ and E₃₁ on the highest vector
agree, and their images after rescaling at t = 2 differ by 3 e₃. With the reverse order,
the images of E₂₁ E₃₂ and E₃₁ on the highest vector of the dual representation are
opposites. Their sum has image 3 e₁* after rescaling at t = 2. The rank-one control
compared which lowering powers from 0 through 8 vanished before and after rescaling
at t ∈ {-2, -1, 1, 2, 3} in the simple quotients of highest weights 0 through 4.
-/
theorem main :
    ∀ {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
      [LieAlgebra.IsSemisimple ℝ G] (D : CartanDecomposition G)
      (h : LieSubalgebra ℝ D.compact) [h.IsCartanSubalgebra]
      [(h.map D.compact.incl).IsCartanSubalgebra]
      (direction : complexCartan (h.map D.compact.incl))
      (regular : IsRegular _ direction)
      (weight : Module.Dual ℂ (complexCartan (h.map D.compact.incl)))
      (N : Submodule (Enveloping (Complexification G)) (Verma _ direction weight))
      (maximal : IsCoatom N)
      (finiteQuotient : FiniteDimensional ℂ (Verma _ direction weight ⧸ N))
      (n : ℕ) (e : Fin n → Complexification G)
      (independent : LinearIndependent ℂ e)
      (span_eq : Submodule.span ℂ (Set.range e) =
        Submodule.span ℂ (positiveRootVectors _ (-direction)))
      (root_vectors : ∀ i, e i ∈ positiveRootVectors _ (-direction))
      (t : ℝ) (ht : t ≠ 0)
      (c : (Fin n → ℕ) →₀ ℂ),
      c.sum (fun m a => (a • Submodule.Quotient.mk (pbwMonomial e m) :
        Verma _ direction weight)) ∈ N →
      c.sum (fun m a => ((a * (t : ℂ) ^ noncompactDegree D e m) •
        Submodule.Quotient.mk (pbwMonomial e m) : Verma _ direction weight)) ∈ N := by
  sorry

end OMA.S_mo_204339
