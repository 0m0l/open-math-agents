import OMAStatements.S_mo_102930
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

open CategoryTheory

namespace Mo102930

variable (G : Type) [Group G]

abbrev CommonFixed {X : Type*} (s t : X → X) :=
  {x : X // s x = x ∧ t x = x}

theorem abelianizationSubsingleton (perfect : commutator G = ⊤) :
    Subsingleton (Abelianization G) := by
  unfold Abelianization
  rw [perfect]
  exact QuotientGroup.subsingleton_quotient_top

theorem characterGroupSubsingleton (perfect : commutator G = ⊤) :
    Subsingleton (Abelianization G →* ℂˣ) := by
  let := abelianizationSubsingleton G perfect
  refine ⟨fun f g => MonoidHom.ext fun x => ?_⟩
  rw [Subsingleton.elim x 1, map_one, map_one]

def trivialOrbitEquiv (A X : Type*) [Group A] [Subsingleton A] [MulAction A X] :
    MulAction.orbitRel.Quotient A X ≃ X where
  toFun := Quotient.lift id (by
    intro a b h
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply.mp h)
    change g • b = a at hg
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg.symm)
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := rfl

private def fixedPreimage {X Y : Type*} (e : X ≃ Y) {s t : X → X} {u v : Y → Y}
    (hs : ∀ x, e (s x) = u (e x)) (ht : ∀ x, e (t x) = v (e x))
    (y : CommonFixed u v) : CommonFixed s t :=
  ⟨e.symm y.val, e.injective (by rw [hs, e.apply_symm_apply, y.property.1]),
    e.injective (by rw [ht, e.apply_symm_apply, y.property.2])⟩

theorem noNaturalBijectionOfFixedBounds [Finite G] (s t : G ≃* G) (n : Nat)
    (hsmall : Nat.card (CommonFixed (transportClass G s) (transportClass G t)) ≤ n)
    (large : Fin (n + 1) → CommonFixed (twist G s) (twist G t))
    (hlarge : Function.Injective large) :
    ¬ ∃ e : ConjClasses G ≃ IrreducibleClass G,
      ∀ α : G ≃* G, ∀ c : ConjClasses G,
        e (transportClass G α c) = twist G α (e c) := by
  rintro ⟨e, he⟩
  have hpre : Function.Injective (fixedPreimage e (he s) (he t)) := by
    intro y z h
    exact Subtype.ext (e.symm.injective
      (congrArg (fun x : CommonFixed (transportClass G s) (transportClass G t) => x.val) h))
  have hcard := Nat.card_le_card_of_injective _ (hpre.comp hlarge)
  rw [Nat.card_fin] at hcard
  exact (Nat.not_succ_le_self n) (le_trans hcard hsmall)

end Mo102930

open CategoryTheory

namespace Mo102930

noncomputable section

section Induced

variable {N H : Type} [Group N] [Group H] (φ : H →* MulAut N)

/-- The weight on the coordinate indexed by an element of the complement. -/
def inducedWeight (χ : N →* ℂ) (i : H) : N →* ℂ :=
  χ.comp (φ i⁻¹).toMonoidHom

@[simp] theorem inducedWeight_one (χ : N →* ℂ) :
    inducedWeight φ χ 1 = χ := by
  apply MonoidHom.ext
  intro x
  simp [inducedWeight]

private theorem action_mul_apply (a b : H) (x : N) :
    φ (a * b) x = φ a (φ b x) :=
  DFunLike.congr_fun (map_mul φ a b) x

private def inducedOperator (χ : N →* ℂ) (g : N ⋊[φ] H) :
    Module.End ℂ (H → ℂ) where
  toFun f i := inducedWeight φ χ i g.left * f (g.right⁻¹ * i)
  map_add' f k := by
    funext i
    exact mul_add _ _ _
  map_smul' a f := by
    funext i
    change _ * (a * _) = a * (_ * _)
    exact mul_left_comm _ _ _

/-- The representation on the transversal of the normal subgroup. -/
def inducedRepresentation (χ : N →* ℂ) :
    Representation ℂ (N ⋊[φ] H) (H → ℂ) where
  toFun := inducedOperator φ χ
  map_one' := by
    apply LinearMap.ext
    intro f
    funext i
    change inducedWeight φ χ i 1 * f (1⁻¹ * i) = f i
    simp
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    funext i
    change
      χ (φ i⁻¹ (g.left * φ g.right k.left)) * f ((g.right * k.right)⁻¹ * i) =
        χ (φ i⁻¹ g.left) * (χ (φ (g.right⁻¹ * i)⁻¹ k.left) *
          f (k.right⁻¹ * (g.right⁻¹ * i)))
    have hindex : (g.right * k.right)⁻¹ * i = k.right⁻¹ * (g.right⁻¹ * i) := by
      simp only [mul_inv_rev, mul_assoc]
    have hweight : (g.right⁻¹ * i)⁻¹ = i⁻¹ * g.right := by
      rw [mul_inv_rev, inv_inv]
    rw [hindex, hweight, map_mul (φ i⁻¹), map_mul χ, action_mul_apply, mul_assoc]

@[simp] theorem inducedRepresentation_apply (χ : N →* ℂ) (g : N ⋊[φ] H)
    (f : H → ℂ) (i : H) :
    inducedRepresentation φ χ g f i =
      inducedWeight φ χ i g.left * f (g.right⁻¹ * i) := rfl

@[simp] theorem inducedRepresentation_inl (χ : N →* ℂ) (v : N)
    (f : H → ℂ) (i : H) :
    inducedRepresentation φ χ (SemidirectProduct.inl v) f i =
      inducedWeight φ χ i v * f i := by
  simp

@[simp] theorem inducedRepresentation_inr (χ : N →* ℂ) (k : H)
    (f : H → ℂ) (i : H) :
    inducedRepresentation φ χ (SemidirectProduct.inr k) f i =
      f (k⁻¹ * i) := by
  simp

variable [Finite H]

noncomputable def inducedFDRep (χ : N →* ℂ) : FDRep ℂ (N ⋊[φ] H) :=
  FDRep.of (inducedRepresentation φ χ)

private noncomputable def transversalBasis (i : H) : H → ℂ :=
  Pi.basisFun ℂ H i

omit [Group H] in
private theorem transversalBasis_self (i : H) : transversalBasis i i = 1 := by
  classical
  simp [transversalBasis]

omit [Group H] in
private theorem transversalBasis_other {i j : H} (h : j ≠ i) :
    transversalBasis i j = 0 := by
  classical
  simp [transversalBasis, h]

private theorem induced_inl_basis (χ : N →* ℂ) (v : N) (i : H) :
    inducedRepresentation φ χ (SemidirectProduct.inl v) (transversalBasis i) =
      inducedWeight φ χ i v • transversalBasis i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul, transversalBasis_other hj]

private theorem induced_inr_basis_one (χ : N →* ℂ) (k : H) :
    inducedRepresentation φ χ (SemidirectProduct.inr k) (transversalBasis 1) =
      transversalBasis k := by
  funext j
  simp only [inducedRepresentation_inr]
  by_cases hj : j = k
  · subst j
    simp [transversalBasis_self]
  · have hinv : k⁻¹ * j ≠ 1 := by
      intro e
      apply hj
      calc
        j = k * (k⁻¹ * j) := by simp
        _ = k := by rw [e, mul_one]
    rw [transversalBasis_other hinv, transversalBasis_other hj]

private theorem intertwining_weight {χ ψ : N →* ℂ}
    (T : (inducedRepresentation φ χ).IntertwiningMap (inducedRepresentation φ ψ))
    (v : N) (i j : H) :
    inducedWeight φ χ i v * T (transversalBasis i) j =
      inducedWeight φ ψ j v * T (transversalBasis i) j := by
  have ht := congrFun (T.isIntertwining
    (inducedRepresentation φ χ) (inducedRepresentation φ ψ)
    (SemidirectProduct.inl v) (transversalBasis i)) j
  simpa only [induced_inl_basis, map_smul, Pi.smul_apply, smul_eq_mul,
    inducedRepresentation_inl] using ht

private theorem scalar_intertwining (χ : N →* ℂ)
    (hχ : Function.Injective (inducedWeight φ χ))
    (T : (inducedRepresentation φ χ).IntertwiningMap (inducedRepresentation φ χ)) :
    ∃ a : ℂ, a • Representation.IntertwiningMap.id (inducedRepresentation φ χ) = T := by
  let a : ℂ := T (transversalBasis 1) 1
  have hfirst : T (transversalBasis 1) = a • transversalBasis 1 := by
    funext j
    by_cases hj : j = 1
    · subst j
      simp [a, Pi.smul_apply, smul_eq_mul, transversalBasis_self]
    · have hzero : T (transversalBasis 1) j = 0 := by
        by_contra hne
        apply hj
        symm
        apply hχ
        apply MonoidHom.ext
        intro v
        exact mul_right_cancel₀ hne (intertwining_weight φ T v 1 j)
      simp [hzero, Pi.smul_apply, smul_eq_mul, transversalBasis_other hj]
  have hall (j : H) : T (transversalBasis j) = a • transversalBasis j := by
    calc
      T (transversalBasis j) =
          inducedRepresentation φ χ (SemidirectProduct.inr j) (T (transversalBasis 1)) := by
        rw [← induced_inr_basis_one φ χ j]
        exact T.isIntertwining (inducedRepresentation φ χ) (inducedRepresentation φ χ)
          (SemidirectProduct.inr j) (transversalBasis 1)
      _ = a • transversalBasis j := by
        rw [hfirst, map_smul, induced_inr_basis_one]
  refine ⟨a, Representation.IntertwiningMap.ext ?_⟩
  apply (Pi.basisFun ℂ H).ext
  intro j
  change a • transversalBasis j = T (transversalBasis j)
  exact (hall j).symm

/-- Distinct weights make this actual finite-dimensional complex representation simple. -/
theorem simple_inducedFDRep [Finite N] (χ : N →* ℂ)
    (hχ : Function.Injective (inducedWeight φ χ)) :
    Simple (inducedFDRep φ χ) := by
  let _ : Finite (N ⋊[φ] H) := Finite.of_equiv (N × H)
    (SemidirectProduct.equivProd (φ := φ)).symm
  let _ : NeZero (Nat.card (N ⋊[φ] H) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := N ⋊[φ] H)).ne'⟩
  apply (FDRep.simple_iff_end_is_rank_one (inducedFDRep φ χ)).2
  let D := inducedFDRep φ χ
  let U := (forget₂ (FDRep ℂ (N ⋊[φ] H)) (Rep ℂ (N ⋊[φ] H))).obj D
  let e := (FDRep.forget₂HomLinearEquiv D D).symm.trans (Rep.homLinearEquiv U U)
  refine e.finrank_eq.trans ?_
  have hU : U.ρ = inducedRepresentation φ χ := FDRep.forget₂_ρ D
  rw [hU]
  let scalarMap := LinearMap.toSpanSingleton ℂ _
    (Representation.IntertwiningMap.id (inducedRepresentation φ χ))
  have hInjective : Function.Injective scalarMap := by
    intro a b hab
    have he := congrArg
      (fun T : (inducedRepresentation φ χ).IntertwiningMap
        (inducedRepresentation φ χ) => T (transversalBasis 1) 1) hab
    change (a • transversalBasis (1 : H)) 1 = (b • transversalBasis (1 : H)) 1 at he
    simpa [Pi.smul_apply, smul_eq_mul, transversalBasis_self] using he
  have hSurjective : Function.Surjective scalarMap := by
    intro T
    obtain ⟨a, ha⟩ := scalar_intertwining φ χ hχ T
    exact ⟨a, ha⟩
  let scalarEquiv := LinearEquiv.ofBijective scalarMap ⟨hInjective, hSurjective⟩
  exact scalarEquiv.finrank_eq.symm.trans (Module.finrank_self ℂ)

/-- An isomorphism of the actual representations forces the input characters to lie
in one orbit under the action of the complement. -/
theorem exists_weight_eq_of_induced_iso {χ ψ : N →* ℂ}
    (f : inducedFDRep φ χ ≅ inducedFDRep φ ψ) :
    ∃ j, χ = inducedWeight φ ψ j := by
  let E : (H → ℂ) ≃ₗ[ℂ] (H → ℂ) := FDRep.isoToLinearEquiv f
  let T : (inducedRepresentation φ χ).IntertwiningMap (inducedRepresentation φ ψ) :=
    E.toLinearMap.intertwiningMap_of_isIntertwiningMap
    (inducedRepresentation φ χ) (inducedRepresentation φ ψ) (fun g x => by
      have h := DFunLike.congr_fun (FDRep.Iso.conj_ρ f g) (E x)
      change inducedRepresentation φ ψ g (E x) =
        E (inducedRepresentation φ χ g (E.symm (E x))) at h
      have hx : E.symm (E x) = x := E.symm_apply_apply x
      rw [hx] at h
      exact h.symm)
  have hn : ∃ j, T (transversalBasis 1) j ≠ 0 := by
    by_contra hz
    have hE : E (transversalBasis 1) = E 0 := by
      rw [map_zero]
      funext j
      by_contra hne
      exact hz ⟨j, hne⟩
    have hzero := congrFun (E.injective hE) 1
    change transversalBasis (1 : H) 1 = (0 : ℂ) at hzero
    rw [transversalBasis_self] at hzero
    exact one_ne_zero hzero
  obtain ⟨j, hj⟩ := hn
  refine ⟨j, ?_⟩
  apply MonoidHom.ext
  intro v
  simpa only [inducedWeight_one] using
    mul_right_cancel₀ hj (intertwining_weight φ T v 1 j)

theorem no_induced_iso_of_separate_weights {χ ψ : N →* ℂ}
    (h : ∀ j, χ ≠ inducedWeight φ ψ j) :
    ¬ Nonempty (inducedFDRep φ χ ≅ inducedFDRep φ ψ) := by
  rintro ⟨f⟩
  obtain ⟨j, hj⟩ := exists_weight_eq_of_induced_iso φ f
  exact h j hj

omit [Finite H] in
/-- A compatible automorphism which preserves the inducing character fixes the
entire representation under pullback. -/
theorem inducedRepresentation_comp_eq (χ : N →* ℂ) (α : (N ⋊[φ] H) ≃* (N ⋊[φ] H))
    (β : MulAut N) (hleft : ∀ g, (α g).left = β g.left)
    (hright : ∀ g, (α g).right = g.right)
    (hcomm : ∀ (i : H) (x : N), φ i (β x) = β (φ i x))
    (hχ : ∀ v, χ (β v) = χ v) :
    (inducedRepresentation φ χ).comp α.toMonoidHom = inducedRepresentation φ χ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro f
  funext i
  change χ (φ i⁻¹ (α g).left) * f ((α g).right⁻¹ * i) =
    χ (φ i⁻¹ g.left) * f (g.right⁻¹ * i)
  rw [hleft, hright, hcomm, hχ]

theorem inducedFDRep_res_eq (χ : N →* ℂ) (α : (N ⋊[φ] H) ≃* (N ⋊[φ] H))
    (β : MulAut N) (hleft : ∀ g, (α g).left = β g.left)
    (hright : ∀ g, (α g).right = g.right)
    (hcomm : ∀ (i : H) (x : N), φ i (β x) = β (φ i x))
    (hχ : ∀ v, χ (β v) = χ v) :
    (Action.res (FGModuleCat ℂ) α.toMonoidHom).obj (inducedFDRep φ χ) =
      inducedFDRep φ χ := by
  change FDRep.of ((inducedRepresentation φ χ).comp α.toMonoidHom) =
    FDRep.of (inducedRepresentation φ χ)
  rw [inducedRepresentation_comp_eq φ χ α β hleft hright hcomm hχ]

end Induced

end

end Mo102930

namespace Mo102930

open scoped Matrix commutatorElement

private abbrev Field11 := ZMod 11
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev Raw := Field11 × Field11 × Field11 × Field11
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) Field11

private def rawOne : Raw := (1, 0, 0, 1)
private def rawX : Raw := (0, -1, 1, 0)
private def rawY : Raw := (0, 2, 5, 1)

private def rawMul : Raw → Raw → Raw
  | (a, b, c, d), (e, f, g, h) =>
      (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

private def rawInv : Raw → Raw
  | (a, b, c, d) => (d, -b, -c, a)

private def rawDet : Raw → Field11
  | (a, b, c, d) => a * d - b * c

private def rawComm (a b : Raw) : Raw :=
  rawMul (rawMul (rawMul a b) (rawInv a)) (rawInv b)

private def rawMatrix : Raw → Matrix (Fin 2) (Fin 2) Field11
  | (a, b, c, d) => !![a, b; c, d]

private theorem rawMatrix_det (a : Raw) : (rawMatrix a).det = rawDet a := by
  rcases a with ⟨a, b, c, d⟩
  exact Matrix.det_fin_two_of a b c d

private theorem rawMatrix_mul (lhs rhs : Raw) :
    rawMatrix (rawMul lhs rhs) = rawMatrix lhs * rawMatrix rhs := by
  rcases lhs with ⟨a, b, c, d⟩
  rcases rhs with ⟨e, f, g, h⟩
  exact (Matrix.mul_fin_two a b c d e f g h).symm

private theorem rawMatrix_one : rawMatrix rawOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix, rawOne]

private theorem rawMatrix_inv (a : Raw) :
    rawMatrix (rawInv a) = (rawMatrix a).adjugate := by
  rcases a with ⟨a, b, c, d⟩
  exact (Matrix.adjugate_fin_two_of a b c d).symm

/-- First columns are indexed by their positive base-11 code. -/
private def secondColumns : Array Nat := #[
  110, 56, 80, 96, 23, 109, 36, 52, 76, 11, 1, 25,
  14, 119, 65, 54, 99, 83, 98, 66, 42, 17, 6, 30,
  120, 86, 57, 68, 53, 108, 97, 43, 37, 19, 31, 4,
  88, 60, 84, 73, 44, 111, 100, 91, 62, 26, 50, 39,
  18, 85, 74, 3, 103, 116, 20, 9, 105, 51, 40, 94,
  69, 87, 61, 28, 117, 112, 15, 104, 71, 45, 63, 38,
  92, 81, 27, 2, 41, 16, 29, 8, 58, 47, 114, 93,
  82, 106, 70, 95, 32, 21, 77, 59, 48, 72, 33, 7,
  101, 113, 115, 89, 35, 24, 79, 64, 75, 46, 12, 102,
  5, 10, 90, 55, 34, 49, 22, 78, 67, 13, 118, 107
]

/-- A word for each matrix, written as a list of generator choices. -/
private def words : Array (List Bool) := #[
  [false], [false, true, true, false], [false, false, true, false, true],
  [true, false, true, false, true], [true], [false, false, true],
  [false, false, true, false, true, false, true], [true, false, true], [false, false, false, true, true, false],
  [false, false, false], [], [false, false, false, true, true, false, true, false, true, true, false],
  [false, false, true, false, true, true, false, true], [false, false, true, false, true, true, false, true, false], [true, false, true, false, true, true, false, true, true],
  [false, true, false, true, true, false, true, false, true], [false, false, true, true], [false, true, true, false, true, false, true, true, false, true],
  [true, false, true, true, false, true, false, true, true, false, true, false], [false, false, false, true, false], [false, false, true, true, false, true, false, true, true, false],
  [true, true, false], [true, false], [false, false, true, false, true, false, true, true, false, true],
  [false, true, true, false, true, false, true, true], [false, false, true, false, true, true], [false, false, false, true, false, true, true, false, true, false, true, true],
  [false, false, true, false, true, true, false, true, false, true, true, false], [false, false, false, true, false, true, true, false], [false, false, true, false, true, false, true, true, false, true, false],
  [false, true, false, true, false, true, true, false, true], [false, true, false, true, true, false, true], [false, true, false, true],
  [true, false, true, true, false, true, false, true, true, false, true], [true, true, false, true, true, false, true, false, true, false], [false, true, true, false, true, true],
  [false, true, false, true, false], [false, true, true, false, true], [false, false, true, false, true, false, true, true, false],
  [false, false, true, true, false, true, false, true], [true, true, false, true, true], [true, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, false], [true, true, false, true, true, false], [false, false, true, true, false, true, false, true, true, false, true],
  [true, false, true, true, false], [false, false, false, true, true, false, true, false, true], [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, false, true, true, false, true, false], [false, true, false, true, true, false, true, true], [false, true, false, true, false, true, true],
  [true, false, true, false], [false, true, false, true, true], [false, true, false, true, true, false, true, false, true, false],
  [false, false, false, true], [false, false, false, true, true], [false, false, false, true, false, true, true, false, true, false, true, true, false],
  [true, true, false, true, true, false, true, false], [true, true, false, true, false, true, false], [false, true, true, false, true, false],
  [true, true, false, true, false], [false, false, true, true, false, true, false, true, true, false, true, false], [true, true, false, true],
  [false, false, true, false, true, true, false, true, false, true, true], [true, false, true, true, false, true, false, true], [false, true],
  [false, false, true, false, true, true, false, true, false, true], [true, false, true, true, false, true, false, true, true], [false, false, true, true, false, true],
  [true, true, false, true, false, true, true, false, true, false], [false, false, true, true, false, true, false], [false, false, false, true, true, false, true, false],
  [true, false, true, true, false, true, true], [false, true, false, true, false, true, true, false], [false, true, false, true, true, false, true, false, true, true, false],
  [false, true, true], [false, true, false, true, false, true], [false, true, false, true, false, true, true, false, true, true],
  [false, false, false, true, false, true, true], [false, false, true, false, true, false], [true, true, false, true, true, false, true],
  [false, true, true, false, true, false, true, false], [false, true, true, false, true, false, true, true, false, true, false], [true, false, true, false, true, true],
  [false, true, true, false, true, false, true], [false, false, true, false, true, true, false], [true, true, false, true, false, true, true, false, true],
  [false, false, false, true, false, true], [false, false, false, true, false, true, true, false, true, false], [false, false, true, true, false, true, false, true, true],
  [false, false, true, true, false, true, true], [true, true, false, true, false, true], [true, false, true, false, true, true, false],
  [false, false, false, true, true, false, true], [false, false, false, true, false, true, false], [true, false, true, false, true, false],
  [false, true, false, true, false, true, true, false, true, false], [false, false, true, false, true, true, false, true, false, true, true, false, true], [false, false, true, true, false],
  [false, false, false, true, false, true, true, false, true], [true, true, false, true, true, false, true, false, true], [true, false, true, false, true, true, false, true, false],
  [false, true, false, true, true, false], [true, false, true, true, false, true, false, true, true, false], [false, true, false, true, true, false, true, false, true, true],
  [true, false, true, true], [false, false, false, true, true, false, true, false, true, true], [true, false, true, false, true, true, false, true],
  [false, false, true, false], [false, false], [true, true, false, true, false, true, true, false],
  [false, true, false], [false, true, false, true, true, false, true, false, true, true, false, true], [false, false, false, true, true, false, true, false, true, true, false, true],
  [true, true], [false, false, false, true, false, true, true, false, true, false, true], [true, false, true, true, false, true, false, true, false],
  [true, false, true, true, false, true, false], [true, false, true, true, false, true], [false, true, true, false, true, false, true, true, false]
]

private def rawAt (i : Fin 120) : Raw :=
  let first := i.val + 1
  let second := secondColumns[i.val]!
  (((first / 11 : Nat) : Field11), ((second / 11 : Nat) : Field11),
    ((first % 11 : Nat) : Field11), ((second % 11 : Nat) : Field11))

private def stateOf (g : Raw) : Fin 120 :=
  ⟨(11 * g.1.val + g.2.2.1.val + 119) % 120, Nat.mod_lt _ (by decide)⟩

private def step (g : Raw) (letter : Bool) :=
  rawMul g (if letter then rawY else rawX)

private theorem checkStates (p : Fin 120 → Prop) [∀ i, Decidable (p i)]
    (checked : (List.finRange 120).all (fun i => decide (p i)) = true)
    (i : Fin 120) : p i :=
  of_decide_eq_true ((List.all_eq_true.mp checked) i (List.mem_finRange i))

set_option maxRecDepth 4000 in
private theorem table_det : ∀ i : Fin 120, rawDet (rawAt i) = 1 :=
  checkStates _ (by decide +kernel)

private theorem table_one : rawAt (stateOf rawOne) = rawOne := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem table_step_x : ∀ i : Fin 120,
    rawAt (stateOf (step (rawAt i) false)) = step (rawAt i) false :=
  checkStates _ (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem table_step_y : ∀ i : Fin 120,
    rawAt (stateOf (step (rawAt i) true)) = step (rawAt i) true :=
  checkStates _ (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem table_inv : ∀ i : Fin 120,
    rawAt (stateOf (rawInv (rawAt i))) = rawInv (rawAt i) :=
  checkStates _ (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem table_words : ∀ i : Fin 120,
    words[i.val]!.foldl step rawOne = rawAt i :=
  checkStates _ (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem table_trace : ∀ i : Fin 120,
    (rawAt i).1 + (rawAt i).2.2.2 = 2 → rawAt i = rawOne :=
  checkStates _ (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem table_index : ∀ i : Fin 120,
    stateOf (rawAt i) = i :=
  checkStates _ (by decide +kernel)

private def slAt (i : Fin 120) : SL :=
  ⟨rawMatrix (rawAt i), (rawMatrix_det _).trans (table_det i)⟩

private def slX : SL := ⟨rawMatrix rawX, by rw [rawMatrix_det]; decide +kernel⟩
private def slY : SL := ⟨rawMatrix rawY, by rw [rawMatrix_det]; decide +kernel⟩

private def generator (b : Bool) : SL := if b then slY else slX

private theorem stepMatrix (i : Fin 120) (letter : Bool) :
    slAt i * generator letter = slAt (stateOf (step (rawAt i) letter)) := by
  apply Subtype.ext
  cases letter
  · change rawMatrix (rawAt i) * rawMatrix rawX =
      rawMatrix (rawAt (stateOf (step (rawAt i) false)))
    rw [table_step_x]
    exact (rawMatrix_mul _ _).symm
  · change rawMatrix (rawAt i) * rawMatrix rawY =
      rawMatrix (rawAt (stateOf (step (rawAt i) true)))
    rw [table_step_y]
    exact (rawMatrix_mul _ _).symm

private theorem wordMatrix (word : List Bool) (start : SL) (g : Raw)
    (hg : start.val = rawMatrix g) :
    (word.foldl (fun s l => s * generator l) start).val = rawMatrix (word.foldl step g) := by
  induction word generalizing start g with
  | nil => exact hg
  | cons letter word ih =>
      simp only [List.foldl_cons]
      apply ih
      cases letter
      · change start.val * rawMatrix rawX = rawMatrix (rawMul g rawX)
        rw [hg, rawMatrix_mul]
      · change start.val * rawMatrix rawY = rawMatrix (rawMul g rawY)
        rw [hg, rawMatrix_mul]

private theorem slAt_word (i : Fin 120) :
    words[i.val]!.foldl (fun s l => s * generator l) 1 = slAt i := by
  apply Subtype.ext
  rw [wordMatrix _ _ _ rawMatrix_one.symm, table_words]
  rfl

private theorem closedUnderWord (word : List Bool) (i : Fin 120) :
    ∃ j, word.foldl (fun s l => s * generator l) (slAt i) = slAt j := by
  induction word generalizing i with
  | nil => exact ⟨i, rfl⟩
  | cons letter word ih =>
      simp only [List.foldl_cons, stepMatrix]
      exact ih _

private theorem foldl_mul (word : List Bool) (a b : SL) :
    word.foldl (fun s l => s * generator l) (a * b) =
    a * word.foldl (fun s l => s * generator l) b := by
  induction word generalizing b with
  | nil => rfl
  | cons letter word ih =>
      simp only [List.foldl_cons, mul_assoc, ih]

/-- A proof in the original group of determinant-one matrices, with no unverified
closure claim about the coordinate table. -/
private def complement : Subgroup SL where
  carrier := Set.range slAt
  one_mem' := ⟨stateOf rawOne, Subtype.ext (by
    change rawMatrix (rawAt (stateOf rawOne)) = 1
    rw [table_one, rawMatrix_one])⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := closedUnderWord words[j.val]! i
    refine ⟨k, ?_⟩
    calc
      slAt k = words[j.val]!.foldl (fun s l => s * generator l) (slAt i) := hk.symm
      _ = slAt i * slAt j := by
        rw [← mul_one (slAt i), foldl_mul, slAt_word]
        simp
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨stateOf (rawInv (rawAt i)), ?_⟩
    apply Subtype.ext
    change rawMatrix (rawAt (stateOf (rawInv (rawAt i)))) = (slAt i).val.adjugate
    rw [table_inv, rawMatrix_inv]
    rfl

private abbrev Complement := ↥complement

private def element (i : Fin 120) : Complement := ⟨slAt i, ⟨i, rfl⟩⟩

private def rowMajor (g : SL) : Raw := (g 0 0, g 0 1, g 1 0, g 1 1)

private theorem rowMajor_slAt (i : Fin 120) : rowMajor (slAt i) = rawAt i := by
  change ((rawMatrix (rawAt i)) 0 0, (rawMatrix (rawAt i)) 0 1,
    (rawMatrix (rawAt i)) 1 0, (rawMatrix (rawAt i)) 1 1) = rawAt i
  generalize rawAt i = row
  rcases row with ⟨a, b, c, d⟩
  rfl

private theorem element_injective : Function.Injective element := by
  intro i j eq
  have h := congrArg (fun g : Complement => stateOf (rowMajor g.val)) eq
  simpa only [element, rowMajor_slAt, table_index] using h

private theorem complement_card : Nat.card Complement = 120 := by
  have s : Function.Surjective element := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective element ⟨element_injective, s⟩)).symm

private theorem complement_trace_eq_two (g : Complement)
    (h : g.val 0 0 + g.val 1 1 = 2) : g = 1 := by
  rcases g with ⟨_, ⟨i, rfl⟩⟩
  change slAt i 0 0 + slAt i 1 1 = 2 at h
  have ht : (rawAt i).1 + (rawAt i).2.2.2 = 2 := by
    rw [← rowMajor_slAt i]
    exact h
  apply Subtype.ext
  apply Subtype.ext
  change rawMatrix (rawAt i) = 1
  rw [table_trace i ht, rawMatrix_one]

private abbrev Plane := Fin 2 → Field11

private def planeAction : Complement →* (Plane ≃ₗ[Field11] Plane) :=
  Matrix.SpecialLinearGroup.toLin'.comp complement.subtype

private theorem det_sub_one (M : Matrix (Fin 2) (Fin 2) Field11) :
    (M - 1).det = M.det + 1 - (M 0 0 + M 1 1) := by
  simp [Matrix.det_fin_two, Matrix.sub_apply]
  ring

private theorem complement_free (g : Complement) (w : Plane)
    (hw : w ≠ 0) (hfix : planeAction g w = w) : g = 1 := by
  let M : Matrix (Fin 2) (Fin 2) Field11 := g.val
  change M *ᵥ w = w at hfix
  have hd : (M - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨w, hw, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]⟩
  have hm : M.det = 1 := g.val.property
  rw [det_sub_one, hm, sub_eq_zero] at hd
  apply complement_trace_eq_two
  exact hd.symm

private def firstBasis : Plane := ![1, 0]

private theorem complement_transitive (w : Plane) (hw : w ≠ 0) :
    ∃ g : Complement, planeAction g firstBasis = w := by
  let code := 11 * (w 0).val + (w 1).val
  have h0 := ZMod.val_lt (w 0)
  have h1 := ZMod.val_lt (w 1)
  have hcode : 0 < code := by
    by_contra! hn
    have v0 : (w 0).val = 0 := by dsimp [code] at hn; omega
    have v1 : (w 1).val = 0 := by dsimp [code] at hn; omega
    apply hw
    funext i
    fin_cases i
    · exact (ZMod.val_eq_zero _).mp v0
    · exact (ZMod.val_eq_zero _).mp v1
  have hbound : code ≤ 120 := by dsimp [code]; omega
  let i : Fin 120 := ⟨code - 1, by omega⟩
  have hc : i.val + 1 = code := by change code - 1 + 1 = code; omega
  have e0 : code / 11 = (w 0).val := by dsimp [code]; omega
  have e1 : code % 11 = (w 1).val := by dsimp [code]; omega
  refine ⟨element i, ?_⟩
  change (rawMatrix (rawAt i)) *ᵥ firstBasis = w
  have he : (rawMatrix (rawAt i)) *ᵥ firstBasis = ![(rawAt i).1, (rawAt i).2.2.1] := by
    cases rawAt i with
    | mk a rest =>
      rcases rest with ⟨b, c, d⟩
      funext j
      fin_cases j <;> simp [firstBasis, rawMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [he]
  funext j
  fin_cases j
  · change (((i.val + 1) / 11 : Nat) : Field11) = w 0
    rw [hc, e0, ZMod.natCast_zmod_val]
  · change (((i.val + 1) % 11 : Nat) : Field11) = w 1
    rw [hc, e1, ZMod.natCast_zmod_val]

private theorem element_x : (element (stateOf rawX)).val = slX := by
  apply Subtype.ext
  change rawMatrix (rawAt (stateOf rawX)) = rawMatrix rawX
  rw [show rawAt (stateOf rawX) = rawX by decide +kernel]

private theorem element_y : (element (stateOf rawY)).val = slY := by
  apply Subtype.ext
  change rawMatrix (rawAt (stateOf rawY)) = rawMatrix rawY
  rw [show rawAt (stateOf rawY) = rawY by decide +kernel]

private def generatorElement (letter : Bool) : Complement :=
  if letter then element (stateOf rawY) else element (stateOf rawX)

private theorem generatorElement_val (letter : Bool) :
    (generatorElement letter).val = generator letter := by
  cases letter
  · exact element_x
  · exact element_y

private theorem matrixCommutator (i j : Fin 120) :
    (⁅element i, element j⁆ : Complement).val.val = rawMatrix (rawComm (rawAt i) (rawAt j)) := by
  change (slAt i * slAt j * (slAt i)⁻¹ * (slAt j)⁻¹).val =
    rawMatrix (rawComm (rawAt i) (rawAt j))
  change rawMatrix (rawAt i) * rawMatrix (rawAt j) *
    (rawMatrix (rawAt i)).adjugate * (rawMatrix (rawAt j)).adjugate =
    rawMatrix (rawComm (rawAt i) (rawAt j))
  simp only [rawComm, rawMatrix_mul, rawMatrix_inv]

private theorem generator_mem_derived (b : Bool) :
    generatorElement b ∈ commutator Complement := by
  have hx : ⁅element 18, element 47⁆ = generatorElement false := by
    apply Subtype.ext
    apply Subtype.ext
    rw [matrixCommutator, generatorElement_val]
    exact congrArg rawMatrix (show rawComm (rawAt 18) (rawAt 47) = rawX by decide +kernel)
  have hy : ⁅element 7, element 11⁆ = generatorElement true := by
    apply Subtype.ext
    apply Subtype.ext
    rw [matrixCommutator, generatorElement_val]
    exact congrArg rawMatrix (show rawComm (rawAt 7) (rawAt 11) = rawY by decide +kernel)
  cases b
  · rw [← hx]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (element 18))
      (Subgroup.mem_top (element 47))
  · rw [← hy]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (element 7))
      (Subgroup.mem_top (element 11))

private theorem complement_perfect : commutator Complement = ⊤ := by
  have foldIn (word : List Bool) (start : Complement)
      (hs : start ∈ commutator Complement) :
      word.foldl (fun s b => s * generatorElement b) start ∈ commutator Complement := by
    induction word generalizing start with
    | nil => exact hs
    | cons b word ih =>
      exact ih (start * generatorElement b)
        (Subgroup.mul_mem _ hs (generator_mem_derived b))
  have foldVal (word : List Bool) (start : Complement) :
      (word.foldl (fun s b => s * generatorElement b) start).val =
        word.foldl (fun s b => s * generator b) start.val := by
    induction word generalizing start with
    | nil => rfl
    | cons b word ih =>
      simp only [List.foldl_cons, ih, Subgroup.coe_mul, generatorElement_val]
  apply top_unique
  rintro ⟨_, ⟨i, rfl⟩⟩ -
  have hword : words[i.val]!.foldl (fun s b => s * generatorElement b) 1 = element i := by
    apply Subtype.ext
    rw [foldVal]
    exact slAt_word i
  change element i ∈ commutator Complement
  rw [← hword]
  exact foldIn words[i.val]! 1 (Subgroup.one_mem _)

private instance : Finite Complement :=
  Finite.of_surjective element (by
    rintro ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩)

private abbrev VectorSpace := Plane × Plane × Plane

private def diagonal (h : Complement) : VectorSpace ≃ₗ[Field11] VectorSpace :=
  (planeAction h).prodCongr ((planeAction h).prodCongr (planeAction h))

private theorem diagonal_apply (h : Complement) (v : VectorSpace) :
    diagonal h v = (planeAction h v.1, planeAction h v.2.1, planeAction h v.2.2) := rfl

private def mulAction : Complement →* MulAut (Multiplicative VectorSpace) where
  toFun h := AddEquiv.toMultiplicative (diagonal h).toAddEquiv
  map_one' := DFunLike.ext _ _ (fun v => by
    change diagonal 1 v.toAdd = v.toAdd
    simp [diagonal_apply])
  map_mul' h k := DFunLike.ext _ _ (fun v => by
    change diagonal (h * k) v.toAdd = diagonal h (diagonal k v.toAdd)
    simp [diagonal_apply])

private abbrev Counterexample := (Multiplicative VectorSpace) ⋊[mulAction] Complement

private def offset (third : Bool) (v : VectorSpace) := if third then v.2.2 else v.2.1

private def vectorShear (third : Bool) : VectorSpace ≃+ VectorSpace where
  toFun v := (v.1 + offset third v, v.2)
  invFun v := (v.1 - offset third v, v.2)
  left_inv v := by
    apply Prod.ext
    · change v.1 + offset third v - offset third (v.1 + offset third v, v.2) = v.1
      cases third <;> simp [offset]
    · rfl
  right_inv v := by
    apply Prod.ext
    · change v.1 - offset third v + offset third (v.1 - offset third v, v.2) = v.1
      cases third <;> simp [offset]
    · rfl
  map_add' v w := by
    apply Prod.ext
    · cases third <;>
        simp [offset, Prod.fst_add, Prod.snd_add, add_left_comm, add_comm]
    · rfl

private def groupShear (third : Bool) : Counterexample ≃* Counterexample :=
  SemidirectProduct.congr (AddEquiv.toMultiplicative (vectorShear third)) (MulEquiv.refl _) (by
    intro h
    apply DFunLike.ext
    intro v
    change vectorShear third (diagonal h v.toAdd) = diagonal h (vectorShear third v.toAdd)
    rcases v.toAdd with ⟨a, b, c⟩
    cases third <;> simp [vectorShear, offset, diagonal_apply])

private def translation (v : VectorSpace) : Counterexample :=
  SemidirectProduct.inl (Multiplicative.ofAdd v)

private def complementInclusion : Complement →* Counterexample := SemidirectProduct.inr

private theorem translationConjugacy (v w : VectorSpace)
    (hc : IsConj (translation v) (translation w)) :
    ∃ h : Complement, diagonal h v = w := by
  obtain ⟨p, hp⟩ := isConj_iff.mp hc
  have hl := congrArg (fun q : Counterexample => q.left.toAdd)
    (mul_inv_eq_iff_eq_mul.mp hp)
  change p.left.toAdd + diagonal p.right v = w + diagonal 1 p.left.toAdd at hl
  have he : diagonal 1 p.left.toAdd = p.left.toAdd := by simp [diagonal_apply]
  rw [he, add_comm w] at hl
  exact ⟨p.right, add_left_cancel hl⟩

private theorem diagonal_free (h : Complement) (hne : h ≠ 1)
    (v : VectorSpace) (hfix : diagonal h v = v) : v = 0 := by
  rcases v with ⟨a, b, c⟩
  rw [diagonal_apply, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have unitFix (w : Plane) (hw : planeAction h w = w) : w = 0 :=
    by_contra (fun hnonzero => hne (complement_free h w hnonzero hw))
  exact Prod.ext (unitFix a hfix.1) (Prod.ext (unitFix b hfix.2.1) (unitFix c hfix.2.2))

private theorem exteriorClass (g : Counterexample) (h : g.right ≠ 1) :
    ConjClasses.mk g = ConjClasses.mk (complementInclusion g.right) := by
  let difference : VectorSpace →ₗ[Field11] VectorSpace :=
    (diagonal g.right).toLinearMap - LinearMap.id
  have hd : Function.Injective difference := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact diagonal_free _ h v (sub_eq_zero.mp hv)
  obtain ⟨v, hv⟩ := (Finite.surjective_of_injective hd) g.left.toAdd
  change diagonal g.right v - v = g.left.toAdd at hv
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  refine isConj_iff.mpr ⟨translation v, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply SemidirectProduct.ext
  · change v + diagonal 1 g.left.toAdd = 0 + diagonal g.right v
    rw [show diagonal 1 g.left.toAdd = g.left.toAdd by simp [diagonal_apply], zero_add, add_comm v]
    exact (sub_eq_iff_eq_add.mp hv).symm
  · change 1 * g.right = g.right * 1
    simp

private theorem fixedTranslationComponent (v : VectorSpace) (third : Bool)
    (hc : ConjClasses.map (groupShear third).toMonoidHom (ConjClasses.mk (translation v)) =
      ConjClasses.mk (translation v)) : offset third v = 0 := by
  have heq : ConjClasses.mk (translation v) =
      ConjClasses.mk (translation (vectorShear third v)) := hc.symm
  obtain ⟨h, hh⟩ := translationConjugacy v (vectorShear third v)
    (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
  have hoff : planeAction h (offset third v) = offset third v := by
    have hh' := congrArg (offset third) hh
    cases third <;> exact hh'
  by_contra hn
  have hunit := complement_free h _ hn hoff
  subst h
  have hh' := congrArg Prod.fst hh
  change planeAction 1 v.1 = v.1 + offset third v at hh'
  rw [map_one] at hh'
  change v.1 = v.1 + offset third v at hh'
  have he : v.1 + offset third v = v.1 + 0 := by rw [add_zero]; exact hh'.symm
  exact hn (add_left_cancel he)

private def fixedConjugacy :=
  {c : ConjClasses Counterexample //
    ConjClasses.map (groupShear false).toMonoidHom c = c ∧
    ConjClasses.map (groupShear true).toMonoidHom c = c}

private def classCover : Complement ⊕ Unit → ConjClasses Counterexample
  | .inl h => ConjClasses.mk (complementInclusion h)
  | .inr _ => ConjClasses.mk (translation (firstBasis, 0, 0))

private theorem fixedConjInCover (c : fixedConjugacy) : c.val ∈ Set.range classCover := by
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep c.val
  have hp := c.property
  rw [← hg] at hp ⊢
  by_cases hr : g.right = 1
  · have htrans : g = translation g.left.toAdd := by
      apply SemidirectProduct.ext
      · rfl
      · exact hr
    rw [htrans] at hp ⊢
    have h₂ := fixedTranslationComponent g.left.toAdd false hp.1
    have h₃ := fixedTranslationComponent g.left.toAdd true hp.2
    let w := g.left.toAdd.1
    have hv : g.left.toAdd = (w, 0, 0) := by
      exact Prod.ext rfl (Prod.ext h₂ h₃)
    rw [hv]
    by_cases hw : w = 0
    · rw [hw]
      exact ⟨.inl 1, rfl⟩
    · obtain ⟨h, hh⟩ := complement_transitive w hw
      refine ⟨.inr (), ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨complementInclusion h, mul_inv_eq_iff_eq_mul.mpr ?_⟩)⟩
      apply SemidirectProduct.ext
      · change 0 + diagonal h (firstBasis, 0, 0) = (w, 0, 0) + diagonal 1 0
        simp [diagonal_apply, hh]
      · change h * 1 = 1 * h
        simp
  · exact ⟨.inl g.right, (exteriorClass g hr).symm⟩

private theorem fixedConjugacy_card_le : Nat.card fixedConjugacy ≤ 121 := by
  let coverFromSum := Set.rangeFactorization classCover
  have hs : Function.Surjective coverFromSum := Set.rangeFactorization_surjective
  let : Finite (Set.range classCover) := Finite.of_surjective coverFromSum hs
  let i : fixedConjugacy → Set.range classCover := fun c => ⟨c.val, fixedConjInCover c⟩
  have hi : Function.Injective i := fun _ _ eq =>
    Subtype.ext (congrArg (fun x : Set.range classCover => x.val) eq)
  calc
    Nat.card fixedConjugacy ≤ Nat.card (Set.range classCover) :=
      Nat.card_le_card_of_injective i hi
    _ ≤ Nat.card (Complement ⊕ Unit) := Nat.card_le_card_of_surjective coverFromSum hs
    _ = 121 := by simp [Nat.card_sum, complement_card]

private def minusIdentity : Complement := generatorElement false * generatorElement false

private theorem plane_minusIdentity (w : Plane) : planeAction minusIdentity w = -w := by
  have hm : (minusIdentity.val : SL).val = -1 := by
    simp only [minusIdentity, Subgroup.coe_mul, generatorElement_val]
    change rawMatrix rawX * rawMatrix rawX = -1
    rw [← rawMatrix_mul, show rawMul rawX rawX = (-1, 0, 0, -1) by decide +kernel]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rawMatrix]
  change minusIdentity.val.val *ᵥ w = -w
  rw [hm, Matrix.neg_mulVec, Matrix.one_mulVec]

private theorem diagonal_minusIdentity (v : VectorSpace) :
    diagonal minusIdentity v = -v := by
  simp only [diagonal_apply, plane_minusIdentity]
  rfl

private theorem translation_commutator (v : VectorSpace) :
    translation v ∈ commutator Counterexample := by
  let u : VectorSpace := (-(2 : Field11))⁻¹ • v
  have hu : -u + -u = v := by
    have hscalar : (-(2 : Field11)) * (-(2 : Field11))⁻¹ = 1 :=
      mul_inv_cancel₀ (by decide)
    calc
      -u + -u = (-(2 : Field11)) • u := by rw [neg_smul, two_smul, neg_add]
      _ = v := by
        change (-(2 : Field11)) • ((-(2 : Field11))⁻¹ • v) = v
        rw [smul_smul, hscalar, one_smul]
  have hc : complementInclusion minusIdentity * translation u =
      translation (-u) * complementInclusion minusIdentity := by
    apply SemidirectProduct.ext
    · change 0 + diagonal minusIdentity u = -u + diagonal 1 0
      rw [diagonal_minusIdentity, map_zero, add_zero, zero_add]
    · change minusIdentity * 1 = 1 * minusIdentity
      simp
  have hcomm : ⁅complementInclusion minusIdentity, translation u⁆ = translation v := by
    rw [commutatorElement_def, hc, mul_assoc (translation (-u)), mul_inv_cancel, mul_one]
    rw [show (translation u)⁻¹ = translation (-u) from
      (map_inv (SemidirectProduct.inl : Multiplicative VectorSpace →* Counterexample)
        (Multiplicative.ofAdd u)).symm]
    change (SemidirectProduct.inl : Multiplicative VectorSpace →* Counterexample)
      (Multiplicative.ofAdd (-u)) *
      SemidirectProduct.inl (Multiplicative.ofAdd (-u)) = translation v
    rw [← map_mul]
    change translation (-u + -u) = translation v
    rw [hu]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private theorem counterexample_perfect : commutator Counterexample = ⊤ := by
  have hmap : Subgroup.map complementInclusion (commutator Complement) ≤
      commutator Counterexample := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  apply top_unique
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  apply Subgroup.mul_mem
  · exact translation_commutator g.left.toAdd
  · exact hmap (Subgroup.mem_map_of_mem complementInclusion (by
      rw [complement_perfect]
      exact Subgroup.mem_top g.right))

-- This fragment goes inside Mo102930, after the definitions of diagonal and vectorShear.

private def planePair (row : Plane) : Plane →ₗ[Field11] Field11 where
  toFun w := row ⬝ᵥ w
  map_add' v w := dotProduct_add row v w
  map_smul' c w := dotProduct_smul c row w

@[simp] private theorem planePair_zero_apply (w : Plane) : planePair 0 w = 0 :=
  zero_dotProduct w

private theorem planePair_injective : Function.Injective planePair := by
  intro a b hab
  funext i
  have hi := congrArg (fun l : Plane →ₗ[Field11] Field11 => l (Pi.single i 1)) hab
  change a ⬝ᵥ Pi.single i 1 = b ⬝ᵥ Pi.single i 1 at hi
  simpa only [dotProduct_single_one] using hi

private theorem planePair_separates {a b : Plane} (hab : a ≠ b) :
    ∃ w, planePair a w ≠ planePair b w := by
  classical
  apply not_forall.mp
  intro hall
  exact hab (planePair_injective (LinearMap.ext hall))

private def planeCovectorAction (h : Complement) (row : Plane) : Plane :=
  Matrix.vecMul row (h.val : Matrix (Fin 2) (Fin 2) Field11)

private theorem planePair_precompose (h : Complement) (row w : Plane) :
    planePair (planeCovectorAction h row) w = planePair row (planeAction h w) := by
  let M : Matrix (Fin 2) (Fin 2) Field11 := h.val
  change Matrix.vecMul row M ⬝ᵥ w = row ⬝ᵥ Matrix.mulVec M w
  exact (Matrix.dotProduct_mulVec row M w).symm

@[simp] private theorem planeCovectorAction_one (row : Plane) :
    planeCovectorAction 1 row = row := by
  change Matrix.vecMul row 1 = row
  exact Matrix.vecMul_one row

@[simp] private theorem planeCovectorAction_zero (h : Complement) :
    planeCovectorAction h 0 = 0 := Matrix.zero_vecMul _

private theorem planeCovectorAction_nonzero (h : Complement) {row : Plane} (hr : row ≠ 0) :
    planeCovectorAction h row ≠ 0 := by
  intro hzero
  apply hr
  apply planePair_injective
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (planeAction h).surjective w
  simp only [← planePair_precompose h row, hzero, planePair_zero_apply]

private theorem planeCovector_free (h : Complement) (row : Plane) (hr : row ≠ 0)
    (hfix : planeCovectorAction h row = row) : h = 1 := by
  by_contra hne
  let difference : Plane →ₗ[Field11] Plane := (planeAction h).toLinearMap - LinearMap.id
  have hinj : Function.Injective difference := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change planeAction h w - w = 0 at hw
    by_contra hnonzero
    exact hne (complement_free h w hnonzero (sub_eq_zero.mp hw))
  apply hr
  apply planePair_injective
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (Finite.surjective_of_injective hinj) w
  change planePair row (planeAction h v - v) = planePair 0 (planeAction h v - v)
  rw [planePair_zero_apply, map_sub, ← planePair_precompose h row, hfix, sub_self]

private def vectorPair (row : VectorSpace) : VectorSpace →ₗ[Field11] Field11 where
  toFun v := planePair row.1 v.1 + (planePair row.2.1 v.2.1 + planePair row.2.2 v.2.2)
  map_add' v w := by
    change
      planePair row.1 (v.1 + w.1) +
          (planePair row.2.1 (v.2.1 + w.2.1) + planePair row.2.2 (v.2.2 + w.2.2)) =
        (planePair row.1 v.1 + (planePair row.2.1 v.2.1 + planePair row.2.2 v.2.2)) +
          (planePair row.1 w.1 + (planePair row.2.1 w.2.1 + planePair row.2.2 w.2.2))
    simp only [map_add, add_left_comm, add_comm]
  map_smul' c v := by
    change
      planePair row.1 (c • v.1) +
          (planePair row.2.1 (c • v.2.1) + planePair row.2.2 (c • v.2.2)) =
        c • (planePair row.1 v.1 + (planePair row.2.1 v.2.1 + planePair row.2.2 v.2.2))
    simp only [map_smul, smul_add]

private theorem vectorPair_injective : Function.Injective vectorPair := by
  intro a b hab
  apply Prod.ext
  · apply planePair_injective
    apply LinearMap.ext
    intro w
    have hw := DFunLike.congr_fun hab ((w, 0, 0) : VectorSpace)
    simpa [vectorPair] using hw
  · apply Prod.ext
    · apply planePair_injective
      apply LinearMap.ext
      intro w
      have hw := DFunLike.congr_fun hab ((0, w, 0) : VectorSpace)
      simpa [vectorPair] using hw
    · apply planePair_injective
      apply LinearMap.ext
      intro w
      have hw := DFunLike.congr_fun hab ((0, 0, w) : VectorSpace)
      simpa [vectorPair] using hw

private theorem vectorPair_separates {a b : VectorSpace} (hab : a ≠ b) :
    ∃ v, vectorPair a v ≠ vectorPair b v := by
  classical
  apply not_forall.mp
  intro hall
  exact hab (vectorPair_injective (LinearMap.ext hall))

private def vectorCovectorAction (h : Complement) (row : VectorSpace) : VectorSpace :=
  (planeCovectorAction h row.1, planeCovectorAction h row.2.1, planeCovectorAction h row.2.2)

private theorem vectorPair_precompose (h : Complement) (row v : VectorSpace) :
    vectorPair (vectorCovectorAction h row) v = vectorPair row (diagonal h v) := by
  rw [diagonal_apply]
  change
    planePair (planeCovectorAction h row.1) v.1 +
        (planePair (planeCovectorAction h row.2.1) v.2.1 +
          planePair (planeCovectorAction h row.2.2) v.2.2) =
      planePair row.1 (planeAction h v.1) +
        (planePair row.2.1 (planeAction h v.2.1) + planePair row.2.2 (planeAction h v.2.2))
  simp only [planePair_precompose]

private theorem vectorCovector_free (h : Complement) (row : VectorSpace) (hr : row ≠ 0)
    (hfix : vectorCovectorAction h row = row) : h = 1 := by
  by_contra hne
  have unitFix (w : Plane) (hw : planeCovectorAction h w = w) : w = 0 := by
    by_contra hnonzero
    exact hne (planeCovector_free h w hnonzero hw)
  apply hr
  apply Prod.ext
  · exact unitFix _ (congrArg Prod.fst hfix)
  · apply Prod.ext
    · exact unitFix _ (congrArg (fun v : VectorSpace => v.2.1) hfix)
    · exact unitFix _ (congrArg (fun v : VectorSpace => v.2.2) hfix)

private theorem firstBasis_ne_zero : firstBasis ≠ 0 := by
  intro he
  have h0 := congrFun he (0 : Fin 2)
  simp [firstBasis] at h0

private def dualOrbitRep : Plane ⊕ Unit → VectorSpace
  | .inl t => (0, firstBasis, t)
  | .inr _ => (0, 0, firstBasis)

private theorem dualOrbitRep_card : Nat.card (Plane ⊕ Unit) = 122 := by
  simp [Plane, Field11]

private theorem dualOrbitRep_ne_zero (i : Plane ⊕ Unit) : dualOrbitRep i ≠ 0 := by
  intro h
  cases i with
  | inl t => exact firstBasis_ne_zero (congrArg (fun v : VectorSpace => v.2.1) h)
  | inr u => exact firstBasis_ne_zero (congrArg (fun v : VectorSpace => v.2.2) h)

private theorem diagonal_mul_covector_argument (h k : Complement) (v : VectorSpace) :
    diagonal (h * k) v = diagonal h (diagonal k v) := by
  rcases v with ⟨a, b, c⟩
  simp [diagonal_apply]

/-- The distinct linear weights on the translation subgroup for one representative. -/
private theorem dualOrbitRep_translates_separate (i : Plane ⊕ Unit)
    {h k : Complement} (hne : h ≠ k) :
    ∃ v, vectorPair (dualOrbitRep i) (diagonal h v) ≠
      vectorPair (dualOrbitRep i) (diagonal k v) := by
  classical
  apply not_forall.mp
  intro he
  have he' : vectorCovectorAction (h * k⁻¹) (dualOrbitRep i) = dualOrbitRep i := by
    apply vectorPair_injective
    apply LinearMap.ext
    intro v
    rw [vectorPair_precompose, diagonal_mul_covector_argument,
      he (diagonal k⁻¹ v), ← diagonal_mul_covector_argument, mul_inv_cancel]
    simp [diagonal_apply]
  exact hne (mul_inv_eq_one.mp (vectorCovector_free _ _ (dualOrbitRep_ne_zero i) he'))

private theorem dualOrbitRep_shear_fixed (i : Plane ⊕ Unit) (third : Bool) (v : VectorSpace) :
    vectorPair (dualOrbitRep i) (vectorShear third v) = vectorPair (dualOrbitRep i) v := by
  have hz : (dualOrbitRep i).1 = 0 := by cases i <;> rfl
  change
    planePair (dualOrbitRep i).1 (v.1 + offset third v) +
        (planePair (dualOrbitRep i).2.1 v.2.1 + planePair (dualOrbitRep i).2.2 v.2.2) =
      planePair (dualOrbitRep i).1 v.1 +
        (planePair (dualOrbitRep i).2.1 v.2.1 + planePair (dualOrbitRep i).2.2 v.2.2)
  simp only [hz, planePair_zero_apply]

/-- Separate representatives for 122 dual orbits. The equality uses precomposition
with the actual diagonal action on the translation subgroup. -/
private theorem dualOrbitRep_orbit_separates (i j : Plane ⊕ Unit) (h : Complement)
    (he : ∀ v, vectorPair (dualOrbitRep i) (diagonal h v) = vectorPair (dualOrbitRep j) v) :
    i = j := by
  have he' : vectorCovectorAction h (dualOrbitRep i) = dualOrbitRep j := by
    apply vectorPair_injective
    apply LinearMap.ext
    intro v
    rw [vectorPair_precompose]
    exact he v
  cases i with
  | inl t =>
      cases j with
      | inl u =>
          have hsecond : planeCovectorAction h firstBasis = firstBasis :=
            congrArg (fun v : VectorSpace => v.2.1) he'
          have hunit := planeCovector_free h firstBasis firstBasis_ne_zero hsecond
          have hthird : planeCovectorAction h t = u :=
            congrArg (fun v : VectorSpace => v.2.2) he'
          rw [hunit, planeCovectorAction_one] at hthird
          exact congrArg Sum.inl hthird
      | inr u =>
          have hsecond : planeCovectorAction h firstBasis = 0 :=
            congrArg (fun v : VectorSpace => v.2.1) he'
          exact False.elim (planeCovectorAction_nonzero h firstBasis_ne_zero hsecond)
  | inr t =>
      cases j with
      | inl u =>
          have hsecond : planeCovectorAction h 0 = firstBasis :=
            congrArg (fun v : VectorSpace => v.2.1) he'
          rw [planeCovectorAction_zero] at hsecond
          exact False.elim (firstBasis_ne_zero hsecond.symm)
      | inr u => exact congrArg Sum.inr (Subsingleton.elim t u)

private noncomputable def zeta11 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 11)

private theorem zeta11_primitive : IsPrimitiveRoot zeta11 11 :=
  Complex.isPrimitiveRoot_exp 11 (by decide)

private noncomputable def zetaPower (a : Field11) : ℂ := zeta11 ^ a.val

private theorem zetaPower_add (a b : Field11) :
    zetaPower (a + b) = zetaPower a * zetaPower b := by
  unfold zetaPower
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) zeta11_primitive.pow_eq_one

private theorem zetaPower_injective : Function.Injective zetaPower := by
  intro a b hab
  apply ZMod.val_injective 11
  have horder : orderOf zeta11 = 11 := zeta11_primitive.eq_orderOf.symm
  exact pow_injOn_Iio_orderOf
    (show a.val < orderOf zeta11 by rw [horder]; exact ZMod.val_lt a)
    (show b.val < orderOf zeta11 by rw [horder]; exact ZMod.val_lt b) hab

private noncomputable def inducingCharacter (row : VectorSpace) :
    Multiplicative VectorSpace →* ℂ where
  toFun v := zetaPower (vectorPair row v.toAdd)
  map_one' := by change zeta11 ^ (vectorPair row 0).val = 1; simp
  map_mul' v w := by
    change zetaPower (vectorPair row (v.toAdd + w.toAdd)) =
      zetaPower (vectorPair row v.toAdd) * zetaPower (vectorPair row w.toAdd)
    rw [map_add, zetaPower_add]

private theorem inducingCharacter_action (h : Complement) (row : VectorSpace)
    (v : Multiplicative VectorSpace) :
    inducingCharacter (vectorCovectorAction h row) v = inducingCharacter row (mulAction h v) := by
  change zetaPower (vectorPair (vectorCovectorAction h row) v.toAdd) =
    zetaPower (vectorPair row (diagonal h v.toAdd))
  rw [vectorPair_precompose]

private theorem inducingCharacter_injective : Function.Injective inducingCharacter := by
  intro a b hab
  apply vectorPair_injective
  apply LinearMap.ext
  intro v
  exact zetaPower_injective (DFunLike.congr_fun hab (Multiplicative.ofAdd v))

private theorem inducingWeights_injective {row : VectorSpace} (hrow : row ≠ 0) :
    Function.Injective (inducedWeight mulAction (inducingCharacter row)) := by
  intro a b hab
  have hf (v : Multiplicative VectorSpace) :
      inducingCharacter row (mulAction (a⁻¹ * b) v) = inducingCharacter row v := by
    have he := DFunLike.congr_fun hab (mulAction b v)
    change inducingCharacter row (mulAction a⁻¹ (mulAction b v)) =
      inducingCharacter row (mulAction b⁻¹ (mulAction b v)) at he
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply] at he
    exact he
  have hfixed : vectorCovectorAction (a⁻¹ * b) row = row := by
    apply inducingCharacter_injective
    apply MonoidHom.ext
    intro v
    rw [inducingCharacter_action, hf]
  exact inv_mul_eq_one.mp (vectorCovector_free _ row hrow hfixed)

private theorem characterRepresentatives_separate (i j : Plane ⊕ Unit) (h : Complement)
    (he : inducingCharacter (dualOrbitRep i) =
      inducedWeight mulAction (inducingCharacter (dualOrbitRep j)) h) : i = j := by
  symm
  apply dualOrbitRep_orbit_separates j i h⁻¹
  intro v
  apply zetaPower_injective
  exact (DFunLike.congr_fun he (Multiplicative.ofAdd v)).symm

private noncomputable def counterexampleSimple (i : Plane ⊕ Unit) :
    SimpleRep Counterexample :=
  ⟨inducedFDRep mulAction (inducingCharacter (dualOrbitRep i)),
    simple_inducedFDRep mulAction _ (inducingWeights_injective (dualOrbitRep_ne_zero i))⟩

private noncomputable def counterexampleRepClass (i : Plane ⊕ Unit) :
    IrreducibleClass Counterexample := Quotient.mk _ (counterexampleSimple i)

private theorem counterexampleRepClass_injective :
    Function.Injective counterexampleRepClass := by
  intro i j he
  obtain ⟨f⟩ := Quotient.exact he
  obtain ⟨h, hx⟩ := exists_weight_eq_of_induced_iso mulAction f
  exact characterRepresentatives_separate i j h hx

private theorem groupShear_imposes_fixed (i : Plane ⊕ Unit) (third : Bool) :
    twist Counterexample (groupShear third) (counterexampleRepClass i) =
      counterexampleRepClass i := by
  let β : MulAut (Multiplicative VectorSpace) :=
    (AddEquiv.toMultiplicative (vectorShear third)).symm
  have hc (h : Complement) (v : Multiplicative VectorSpace) :
      mulAction h (β v) = β (mulAction h v) := by
    change diagonal h (v.toAdd.1 - offset third v.toAdd, v.toAdd.2) =
      ((diagonal h v.toAdd).1 - offset third (diagonal h v.toAdd),
        (diagonal h v.toAdd).2)
    cases third <;> simp [diagonal_apply, offset]
  have hχ (v : Multiplicative VectorSpace) :
      inducingCharacter (dualOrbitRep i) (β v) = inducingCharacter (dualOrbitRep i) v := by
    change zetaPower (vectorPair (dualOrbitRep i) (v.toAdd.1 - offset third v.toAdd, v.toAdd.2)) =
      zetaPower (vectorPair (dualOrbitRep i) v.toAdd)
    have hz : (dualOrbitRep i).1 = 0 := by cases i <;> rfl
    simp [vectorPair, hz]
  apply Quotient.sound
  change Nonempty (((pullback Counterexample (groupShear third)).obj
    (counterexampleSimple i).val) ≅ (counterexampleSimple i).val)
  apply Nonempty.intro
  apply eqToIso
  exact inducedFDRep_res_eq mulAction _ (groupShear third).symm β
    (fun _ => rfl) (fun _ => rfl) hc hχ

private noncomputable def fixedRepresentation (i : Plane ⊕ Unit) :
    CommonFixed (twist Counterexample (groupShear false))
      (twist Counterexample (groupShear true)) :=
  ⟨counterexampleRepClass i, groupShear_imposes_fixed i false, groupShear_imposes_fixed i true⟩

private theorem hasPerfectCounterexample : HasPerfectCounterexample := by
  let : Finite Counterexample := Finite.of_equiv (Multiplicative VectorSpace × Complement)
    (SemidirectProduct.equivProd (φ := mulAction)).symm
  refine ⟨Counterexample, inferInstance, inferInstance, counterexample_perfect,
    abelianizationSubsingleton _ counterexample_perfect,
    characterGroupSubsingleton _ counterexample_perfect, ?_⟩
  let index : Fin 122 ≃ Plane ⊕ Unit :=
    Finite.equivFinOfCardEq dualOrbitRep_card |>.symm
  have hf : Function.Injective fixedRepresentation := by
    intro i j eq
    apply counterexampleRepClass_injective
    exact congrArg (fun x : CommonFixed (twist Counterexample (groupShear false))
      (twist Counterexample (groupShear true)) => x.val) eq
  exact noNaturalBijectionOfFixedBounds Counterexample (groupShear false) (groupShear true)
    121 fixedConjugacy_card_le (fixedRepresentation ∘ index)
    (hf.comp index.injective)

end Mo102930

theorem OMA.solution : type_of% @OMA.S_mo_102930.main :=
  Mo102930.hasPerfectCounterexample
