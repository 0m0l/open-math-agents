import OMAStatements.S_mo_157395
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Analysis.Convex.Combination
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Covering.Quotient
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.DiscreteSubset
import Mathlib.Logic.Small.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

namespace OMA.Mo157395

open CategoryTheory CategoryTheory.Limits
open scoped commutatorElement

private def commutatorLetter (i : ℕ) : FreeGroup ℕ :=
  ⁅FreeGroup.of (2 * i), FreeGroup.of (2 * i + 1)⁆

/-- Send each generator to a commutator on its own pair of free generators. -/
def commutatorEndomorphism : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift commutatorLetter

private def expandLetter : ℕ × Bool → List (ℕ × Bool)
  | (i, true) => [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]
  | (i, false) => [(2 * i + 1, true), (2 * i, true), (2 * i + 1, false), (2 * i, false)]

private theorem expandLetter_reduced (a : ℕ × Bool) :
    FreeGroup.IsReduced (expandLetter a) := by
  obtain ⟨i, b⟩ := a
  cases b <;> simp [expandLetter]

private theorem expandLetter_boundary (a b : ℕ × Bool) (h : a.1 = b.1 → a.2 = b.2) :
    ∀ x ∈ (expandLetter a).getLast?, ∀ y ∈ (expandLetter b).head?,
      x.1 = y.1 → x.2 = y.2 := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  cases s <;> cases t <;>
    simp [expandLetter] at h ⊢ <;> omega

private theorem expand_reduced {L : List (ℕ × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.flatMap expandLetter) := by
  change List.IsChain (fun a b : ℕ × Bool => a.1 = b.1 → a.2 = b.2)
    (L.flatMap expandLetter)
  rw [List.flatMap_def, List.isChain_flatten]
  · refine ⟨?_, List.isChain_map_of_isChain _ expandLetter_boundary h⟩
    intro W hW
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hW
    exact expandLetter_reduced a
  · intro hempty
    obtain ⟨⟨i, b⟩, _, hb⟩ := List.mem_map.mp hempty
    cases b <;> simp [expandLetter] at hb

private theorem commutatorEndomorphism_mk (L : List (ℕ × Bool)) :
    commutatorEndomorphism (FreeGroup.mk L) = FreeGroup.mk (L.flatMap expandLetter) := by
  induction L with
  | nil => exact commutatorEndomorphism.map_one
  | cons a L ih =>
    have ha : commutatorEndomorphism (FreeGroup.mk [a]) = FreeGroup.mk (expandLetter a) := by
      obtain ⟨i, b⟩ := a
      cases b
      · change commutatorEndomorphism (FreeGroup.of i)⁻¹ = _
        rw [map_inv]
        change (FreeGroup.lift commutatorLetter (FreeGroup.of i))⁻¹ = _
        rw [FreeGroup.lift_apply_of]
        rfl
      · change FreeGroup.lift commutatorLetter (FreeGroup.of i) = _
        rw [FreeGroup.lift_apply_of]
        rfl
    have hsplit : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := rfl
    rw [hsplit, map_mul, ha, ih, FreeGroup.mul_mk, List.flatMap_cons]

theorem commutatorEndomorphism_injective : Function.Injective commutatorEndomorphism := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have he : commutatorEndomorphism x = 1 := hx
  rw [← FreeGroup.mk_toWord (x := x), commutatorEndomorphism_mk] at he
  have hw := congrArg FreeGroup.toWord he
  simp only [FreeGroup.toWord_mk, FreeGroup.toWord_one,
    (expand_reduced FreeGroup.isReduced_toWord).reduce_eq] at hw
  apply FreeGroup.toWord_eq_nil_iff.mp
  cases hh : x.toWord with
  | nil => rfl
  | cons a tl =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [hh, expandLetter] at hw

theorem commutatorEndomorphism_range :
    commutatorEndomorphism.range ≤ commutator (FreeGroup ℕ) := by
  apply FreeGroup.range_lift_le
  rintro _ ⟨i, rfl⟩
  rw [commutator_eq_closure (FreeGroup ℕ)]
  exact Subgroup.subset_closure
    (commutator_mem_commutatorSet (g₁ := FreeGroup.of (2 * i)) (g₂ := FreeGroup.of (2 * i + 1)))

private def freeSequence : ℕ ⥤ GrpCat :=
  Functor.ofSequence (X := fun _ => GrpCat.of (FreeGroup ℕ))
    (fun _ => GrpCat.ofHom commutatorEndomorphism)

private theorem freeSequence_map_injective (i j : ℕ) (f : i ⟶ j) :
    Function.Injective (freeSequence.map f) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero (leOfHom f)
    subst i
    have hf : f = 𝟙 0 := Subsingleton.elim _ _
    simp [hf, Function.injective_id]
  | succ j ih =>
    by_cases h : i = j + 1
    · subst i
      have hf : f = 𝟙 (j + 1) := Subsingleton.elim _ _
      simp [hf, Function.injective_id]
    · have hij : i ≤ j := by have := leOfHom f; omega
      have hf : f = homOfLE hij ≫ homOfLE (Nat.le_succ j) := Subsingleton.elim _ _
      rw [hf, Functor.map_comp]
      have hs : freeSequence.map (homOfLE (Nat.le_succ j)) =
          GrpCat.ofHom commutatorEndomorphism := by
        simp [freeSequence]; rfl
      rw [hs]
      exact commutatorEndomorphism_injective.comp (ih (homOfLE hij))

/-- A nontrivial perfect locally free group obtained as an ascending direct limit. -/
noncomputable abbrev A : Type := GrpCat.FilteredColimits.colimit freeSequence

noncomputable instance : Group A :=
  inferInstanceAs (Group (GrpCat.FilteredColimits.colimit freeSequence))

private noncomputable def stage (i : ℕ) : FreeGroup ℕ →* A :=
  ((GrpCat.FilteredColimits.colimitCocone freeSequence).ι.app i).hom

private theorem stage_commutes {i j : ℕ} (f : i ⟶ j) (x : FreeGroup ℕ) :
    stage j (freeSequence.map f x) = stage i x := by
  exact congrArg (fun g : freeSequence.obj i ⟶
    (GrpCat.FilteredColimits.colimitCocone freeSequence).pt => g x)
    ((GrpCat.FilteredColimits.colimitCocone freeSequence).w f)

private theorem stage_covers (x : A) : ∃ i y, stage i y = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨i, y, rfl⟩

private theorem stage_injective (i : ℕ) : Function.Injective (stage i) := by
  intro x y hxy
  have hc := isColimitOfPreserves (forget GrpCat)
    (GrpCat.FilteredColimits.colimitCoconeIsColimit freeSequence)
  have he : _ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp hxy
  obtain ⟨j, f, hj⟩ := he
  exact freeSequence_map_injective i j f hj

theorem A_nontrivial : Nontrivial A :=
  ⟨⟨stage 0 (FreeGroup.of 0), stage 0 1, fun h => FreeGroup.of_ne_one 0 (stage_injective 0 h)⟩⟩

/-- The generator used for the cyclic amalgamation subgroup. -/
noncomputable def cyclicGenerator : A := stage 0 (FreeGroup.of 0)

theorem cyclicGenerator_zpow_injective : Function.Injective (fun n : ℤ => cyclicGenerator ^ n) := by
  intro m n h
  let f : FreeGroup ℕ →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hpow : (FreeGroup.of (0 : ℕ)) ^ m = FreeGroup.of 0 ^ n := stage_injective 0 (by
    simpa only [map_zpow, cyclicGenerator] using h)
  have hf := congrArg (fun x => (f x).toAdd) hpow
  simpa [f, Int.zsmul_eq_mul] using hf

noncomputable abbrev stageGenerator (n i : ℕ) : A := stage n (FreeGroup.of i)

theorem stageGenerator_relation (n i : ℕ) :
    stageGenerator n i = ⁅stageGenerator (n + 1) (2 * i), stageGenerator (n + 1) (2 * i + 1)⁆ := by
  have h := stage_commutes (homOfLE (Nat.le_succ n)) (FreeGroup.of i)
  have he : freeSequence.map (homOfLE (Nat.le_succ n)) = GrpCat.ofHom commutatorEndomorphism := by
    simp [freeSequence]
    rfl
  rw [he] at h
  change stage (n + 1) (commutatorEndomorphism (FreeGroup.of i)) = _ at h
  simpa [commutatorEndomorphism, commutatorLetter, map_commutatorElement] using h.symm

section GeneratorLift

variable {H : Type} [Group H] (g : ℕ → ℕ → H)
variable (h : ∀ n i, g n i = ⁅g (n + 1) (2 * i), g (n + 1) (2 * i + 1)⁆)

private def generatorCocone : Cocone freeSequence where
  pt := GrpCat.of H
  ι := NatTrans.ofSequence (fun n => GrpCat.ofHom (FreeGroup.lift (g n))) (by
    intro n
    rw [show freeSequence.map (homOfLE (n.le_add_right 1)) = GrpCat.ofHom commutatorEndomorphism by
      simp [freeSequence]; rfl]
    apply GrpCat.hom_ext
    apply FreeGroup.ext_hom
    intro i
    change FreeGroup.lift (g (n + 1)) (commutatorEndomorphism (FreeGroup.of i)) =
      FreeGroup.lift (g n) (FreeGroup.of i)
    simpa [commutatorEndomorphism, commutatorLetter, map_commutatorElement] using (h n i).symm)

noncomputable def liftStageGenerators : A →* H :=
  ((GrpCat.FilteredColimits.colimitCoconeIsColimit freeSequence).desc (generatorCocone g h)).hom

@[simp] theorem liftStageGenerators_apply (n i : ℕ) : liftStageGenerators g h (stageGenerator n i) = g n i := by
  have he := congrArg (fun f : freeSequence.obj n ⟶ GrpCat.of H => f (FreeGroup.of i))
    ((GrpCat.FilteredColimits.colimitCoconeIsColimit freeSequence).fac (generatorCocone g h) n)
  change liftStageGenerators g h (stageGenerator n i) = FreeGroup.lift (g n) (FreeGroup.of i) at he
  simpa using he

end GeneratorLift

theorem hom_ext_stageGenerators {H : Type*} [Group H] {f g : A →* H}
    (h : ∀ n i, f (stageGenerator n i) = g (stageGenerator n i)) : f = g := by
  ext x
  obtain ⟨n, y, rfl⟩ := stage_covers x
  have he : f.comp (stage n) = g.comp (stage n) := FreeGroup.ext_hom _ _ (h n)
  exact DFunLike.congr_fun he y

theorem A_isPerfect : Group.IsPerfect A := by
  constructor
  refine top_unique fun x _ => ?_
  obtain ⟨i, y, rfl⟩ := stage_covers x
  have hw := stage_commutes (homOfLE (Nat.le_succ i)) y
  have he : freeSequence.map (homOfLE (Nat.le_succ i)) =
      GrpCat.ofHom commutatorEndomorphism := by simp [freeSequence]; rfl
  rw [← hw, he]
  have hy : commutatorEndomorphism y ∈ commutator (FreeGroup ℕ) :=
    commutatorEndomorphism_range ⟨y, rfl⟩
  have hm : (stage (i + 1)) (commutatorEndomorphism y) ∈
      (commutator (FreeGroup ℕ)).map (stage (i + 1)) := ⟨_, hy, rfl⟩
  rw [map_commutator_eq] at hm
  exact Subgroup.commutator_mono le_top le_top hm

private theorem stage_range_mono {i j : ℕ} (hij : i ≤ j) :
    (stage i).range ≤ (stage j).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨freeSequence.map (homOfLE hij) x, stage_commutes (homOfLE hij) x⟩

private theorem finite_subset_in_stage (s : Finset A) :
    ∃ i, (s : Set A) ⊆ (stage i).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, y, hy⟩ := stage_covers x
    refine ⟨max i j, ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (stage_range_mono (Nat.le_max_right i j) ⟨y, hy⟩)
      (fun z hz => stage_range_mono (Nat.le_max_left i j) (hi hz))

theorem A_locally_free (H : Subgroup A) (hH : H.FG) : IsFreeGroup H := by
  obtain ⟨s, hs⟩ := hH
  obtain ⟨i, hi⟩ := finite_subset_in_stage s
  have hle : H ≤ (stage i).range := hs ▸ (Subgroup.closure_le (stage i).range).mpr hi
  have : IsFreeGroup (stage i).range :=
    IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (stage i).rangeRestrict
      ⟨fun _ _ h => stage_injective i (congrArg Subtype.val h), (stage i).rangeRestrict_surjective⟩)
  exact IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe hle)

private theorem perfect_free_subsingleton (G : Type*) [Group G] [IsFreeGroup G]
    [Group.IsPerfect G] : Subsingleton G := by
  let f : G →* Multiplicative ℤ := IsFreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Subsingleton f.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  have : IsEmpty (IsFreeGroup.Generators G) := ⟨fun i => by
    have he : (⟨f (IsFreeGroup.of i), ⟨_, rfl⟩⟩ : f.range) = 1 := Subsingleton.elim _ _
    have hv := congrArg Subtype.val he
    change f (IsFreeGroup.of i) = 1 at hv
    simp [f] at hv⟩
  exact (IsFreeGroup.toFreeGroup G).injective.subsingleton

theorem perfect_to_free_eq_one {P G : Type*} [Group P] [Group.IsPerfect P]
    [Group G] [IsFreeGroup G] (f : P →* G) : f = 1 := by
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Subsingleton f.range := perfect_free_subsingleton f.range
  ext p
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨f p, ⟨p, rfl⟩⟩ : f.range) 1)

end OMA.Mo157395

namespace OMA.Mo157395.Attachment

open Function Metric Set Topology

universe u v

noncomputable section

abbrev Disk (d : ℕ) := closedBall (0 : Fin d → ℝ) 1
abbrev Boundary (d : ℕ) := sphere (0 : Fin d → ℝ) 1
abbrev Interior (d : ℕ) := ball (0 : Fin d → ℝ) 1

variable {X : Type u} [TopologicalSpace X] {J : Type v} {d : ℕ}

/-- The underlying set of an attachment consists of the old space and the
new open cells. The attaching maps determine the topology. -/
def Space (_ : J → C(Boundary d, X)) := X ⊕ (Σ _ : J, Interior d)

section AttachmentTopology

variable (a : J → C(Boundary d, X))

def old (x : X) : Space a := Sum.inl x

def inside (p : Σ _ : J, Interior d) : Space a := Sum.inr p

def interiorIncl (p : Interior d) : Disk d := ⟨p, ball_subset_closedBall p.property⟩

def boundaryIncl (p : Boundary d) : Disk d := ⟨p, sphere_subset_closedBall p.property⟩

def characteristic (i : J) (p : Disk d) : Space a := by
  classical
  by_cases hp : p.val ∈ ball (0 : Fin d → ℝ) 1
  · exact inside a ⟨i, ⟨p.val, hp⟩⟩
  · have hp' := p.property
    rw [mem_ball, dist_zero_right] at hp
    rw [mem_closedBall, dist_zero_right] at hp'
    exact old a (a i ⟨p, by rw [mem_sphere, dist_zero_right]; exact le_antisymm hp' (le_of_not_gt hp)⟩)

@[simp] theorem characteristic_interior (i : J) (p : Interior d) :
    characteristic a i (interiorIncl p) = inside a ⟨i, p⟩ := by
  have hp : (interiorIncl p).val ∈ ball (0 : Fin d → ℝ) 1 := p.property
  rw [characteristic, dif_pos hp]
  rfl

@[simp] theorem characteristic_boundary (i : J) (p : Boundary d) :
    characteristic a i (boundaryIncl p) = old a (a i p) := by
  have hp : (boundaryIncl p).val ∉ ball (0 : Fin d → ℝ) 1 := by
    change p.val ∉ ball (0 : Fin d → ℝ) 1
    rw [mem_ball, mem_sphere.mp p.property]
    exact lt_irrefl _
  rw [characteristic, dif_neg hp]
  rfl

private def presentationMap : (X ⊕ (Σ _ : J, Disk d)) → Space a :=
  Sum.elim (old a) (fun p => characteristic a p.1 p.2)

instance : TopologicalSpace (Space a) :=
  TopologicalSpace.coinduced (presentationMap a) inferInstance

theorem isOpen_iff (s : Set (Space a)) : IsOpen s ↔
    IsOpen (old a ⁻¹' s) ∧ ∀ i, IsOpen (characteristic a i ⁻¹' s) := by
  change @IsOpen _ (TopologicalSpace.coinduced (presentationMap a) _) s ↔ _
  rw [isOpen_coinduced, isOpen_sum_iff, isOpen_sigma_iff]
  rfl

theorem isClosed_iff (s : Set (Space a)) : IsClosed s ↔
    IsClosed (old a ⁻¹' s) ∧ ∀ i, IsClosed (characteristic a i ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

theorem continuous_old : Continuous (old a) :=
  continuous_def.mpr fun s hs => ((isOpen_iff a s).mp hs).1

theorem continuous_characteristic (i : J) : Continuous (characteristic a i) :=
  continuous_def.mpr fun s hs => ((isOpen_iff a s).mp hs).2 i

theorem old_injective : Injective (old a) := Sum.inl_injective

theorem inside_injective : Injective (inside a) := Sum.inr_injective

theorem isOpenEmbedding_interiorIncl : IsOpenEmbedding (interiorIncl : Interior d → Disk d) := by
  let s : Set (Disk d) := Subtype.val ⁻¹' ball 0 1
  have hs : IsOpen s := isOpen_ball.preimage continuous_subtype_val
  let e : Interior d ≃ₜ s := {
    toFun := fun p => ⟨interiorIncl p, p.property⟩
    invFun := fun p => ⟨p.val.val, p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop [interiorIncl]
    continuous_invFun := by fun_prop }
  have he : (Subtype.val : s → Disk d) ∘ ⇑e = interiorIncl := by funext p; rfl
  rw [← he]
  exact hs.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private theorem preimage_inside_image (V : Set (Σ _ : J, Interior d)) (i : J) :
    characteristic a i ⁻¹' (inside a '' V) =
      interiorIncl '' ((fun p : Interior d => (⟨i, p⟩ : Σ _ : J, Interior d)) ⁻¹' V) := by
  ext p
  constructor
  · rintro ⟨q, hq, he⟩
    by_cases hp : p.val ∈ ball (0 : Fin d → ℝ) 1
    · let t : Interior d := ⟨p.val, hp⟩
      have h : interiorIncl t = p := rfl
      have hh := (congrArg (characteristic a i) h).symm.trans (characteristic_interior a i t)
      have eq : q = ⟨i, t⟩ := inside_injective a (he.trans hh)
      exact ⟨t, by change (⟨i, t⟩ : Σ _ : J, Interior d) ∈ V; rwa [← eq], h⟩
    · have h := he
      rw [characteristic, dif_neg hp] at h
      exact (Sum.inr_ne_inl h).elim
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨i, q⟩, hq, (characteristic_interior a i q).symm⟩

theorem isOpenEmbedding_inside : IsOpenEmbedding (inside a) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (inside_injective a) ?_
  · refine continuous_sigma_iff.mpr fun i => ?_
    change Continuous (inside a ∘ Sigma.mk i)
    have h : inside a ∘ Sigma.mk i = characteristic a i ∘ interiorIncl := by
      funext t
      exact (characteristic_interior a i t).symm
    rw [h]
    exact (continuous_characteristic a i).comp isOpenEmbedding_interiorIncl.continuous
  · intro V hV
    apply (isOpen_iff a _).mpr
    constructor
    · have h : old a ⁻¹' (inside a '' V) = ∅ := by
        ext p
        exact ⟨fun ⟨q, _, he⟩ => (Sum.inr_ne_inl he).elim, fun h => h.elim⟩
      rw [h]
      exact isOpen_empty
    · intro i
      rw [preimage_inside_image]
      exact isOpenEmbedding_interiorIncl.isOpenMap _ (hV.preimage continuous_sigmaMk)

private abbrev Collar (d : ℕ) (r : ℝ) := {p : Disk d // r < ‖p.val‖}

private def radial (r : ℝ) (hr : 0 ≤ r) : C(Collar d r, Boundary d) := by
  have hpos (p : Collar d r) : 0 < ‖p.val.val‖ := hr.trans_lt p.property
  have hv : Continuous (fun p : Collar d r => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hm (p : Collar d r) : ‖p.val.val‖⁻¹ • p.val.val ∈ Boundary d := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos p)),
      inv_mul_cancel₀ (hpos p).ne']
  exact ⟨fun p => ⟨_, hm p⟩, ((hv.norm.inv₀ fun p => (hpos p).ne').smul hv).subtype_mk hm⟩

private theorem radial_boundary {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (p : Boundary d) :
    radial r hr (⟨boundaryIncl p, by
      change r < ‖p.val‖
      simpa only [dist_zero_right] using
        (show r < dist p.val 0 by rwa [mem_sphere.mp p.property])⟩ : Collar d r) = p := by
  apply Subtype.ext
  change ‖p.val‖⁻¹ • p.val = p.val
  have h : ‖p.val‖ = 1 := by simpa only [dist_zero_right] using (mem_sphere.mp p.property)
  simp [h]

private def collarOpen (U : Set X) (r : ℝ) (hr : 0 ≤ r) (i : J) : Set (Disk d) :=
  Subtype.val '' ((a i).comp (radial r hr) ⁻¹' U)

private theorem isOpen_collarOpen (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0 ≤ r) (i : J) :
    IsOpen (collarOpen a U r hr i) := by
  have hcol : IsOpen {p : Disk d | r < ‖p.val‖} :=
    isOpen_lt continuous_const continuous_subtype_val.norm
  exact hcol.isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage ((a i).comp (radial r hr)).continuous)

private theorem boundary_mem_collarOpen (U : Set X) (r : ℝ) (hr : 0 ≤ r) (hlt : r < 1)
    (i : J) (p : Boundary d) : boundaryIncl p ∈ collarOpen a U r hr i ↔ a i p ∈ U := by
  have hn : r < ‖p.val‖ := by
    have h : ‖p.val‖ = 1 := by simpa only [dist_zero_right] using (mem_sphere.mp p.property)
    rwa [h]
  let q : Collar d r := ⟨boundaryIncl p, hn⟩
  have hq : radial r hr q = p := radial_boundary hr hlt p
  constructor
  · rintro ⟨z, hz, he⟩
    obtain rfl : z = q := Subtype.ext he
    change a i (radial r hr q) ∈ U at hz
    simpa only [hq] using hz
  · intro hp
    refine ⟨q, ?_, rfl⟩
    change a i (radial r hr q) ∈ U
    rwa [hq]

private def enlarged (U : Set X) (r : ℝ) (hr : 0 ≤ r) : Set (Space a)
  | .inl x => x ∈ U
  | .inr p => interiorIncl p.2 ∈ collarOpen a U r hr p.1

private theorem preimage_enlarged (U : Set X) (r : ℝ) (hr : 0 ≤ r) (hlt : r < 1) (i : J) :
    characteristic a i ⁻¹' enlarged a U r hr = collarOpen a U r hr i := by
  ext p
  by_cases hp : p.val ∈ ball (0 : Fin d → ℝ) 1
  · let q : Interior d := ⟨p.val, hp⟩
    change characteristic a i (interiorIncl q) ∈ enlarged a U r hr ↔ _
    rw [characteristic_interior]
    rfl
  · have hq : p.val ∈ sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_ball] at hp
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp p.property) (le_of_not_gt hp))
    let q : Boundary d := ⟨p.val, hq⟩
    change characteristic a i (boundaryIncl q) ∈ enlarged a U r hr ↔ _
    rw [characteristic_boundary]
    exact (boundary_mem_collarOpen a U r hr hlt i q).symm

private theorem isOpen_enlarged (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0 ≤ r) (hlt : r < 1) :
    IsOpen (enlarged a U r hr) := by
  refine (isOpen_iff a _).mpr ⟨hU, fun i => ?_⟩
  rw [preimage_enlarged a U r hr hlt i]
  exact isOpen_collarOpen a U hU r hr i

theorem isClosedEmbedding_old : IsClosedEmbedding (old a) := by
  have hind : IsInducing (old a) := ⟨by
    ext U
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      exact ⟨enlarged a U 0 le_rfl, isOpen_enlarged a U hU 0 le_rfl zero_lt_one, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      exact (hV.preimage (continuous_old a))⟩
  refine ⟨⟨hind, old_injective a⟩, ?_⟩
  have h : (range (old a))ᶜ = range (inside a) := by
    ext x
    cases x with
    | inl x =>
      constructor
      · intro hm; exact (hm ⟨x, rfl⟩).elim
      · rintro ⟨p, he⟩; exact (Sum.inr_ne_inl he).elim
    | inr p =>
      constructor
      · intro; exact ⟨p, rfl⟩
      · rintro _ ⟨x, he⟩; exact Sum.inl_ne_inr he
  rw [← isOpen_compl_iff, h]
  exact (isOpenEmbedding_inside a).isOpen_range

private theorem disjoint_enlarged (U V : Set X) (h : Disjoint U V) (r : ℝ) (hr : 0 ≤ r) :
    Disjoint (enlarged a U r hr) (enlarged a V r hr) := by
  rw [Set.disjoint_left]
  intro x hx hy
  cases x with
  | inl x => exact Set.disjoint_left.mp h hx hy
  | inr p =>
    obtain ⟨q, hq, he⟩ := hx
    obtain ⟨q', hq', he'⟩ := hy
    obtain rfl : q' = q := Subtype.ext (he'.trans he.symm)
    exact Set.disjoint_left.mp h hq hq'

private def lowerInterior (r : ℝ) : Set (Space a) :=
  inside a '' {p : Σ _ : J, Interior d | ‖p.2.val‖ < r}

private theorem isOpen_lowerInterior (r : ℝ) : IsOpen (lowerInterior a r) := by
  refine (isOpenEmbedding_inside a).isOpenMap _ (isOpen_sigma_iff.mpr fun i => ?_)
  change IsOpen {p : Interior d | ‖p.val‖ < r}
  exact isOpen_lt continuous_subtype_val.norm continuous_const

private theorem disjoint_enlarged_lowerInterior (U : Set X) (r : ℝ) (hr : 0 ≤ r) :
    Disjoint (enlarged a U r hr) (lowerInterior a r) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨q, hq, rfl⟩
  obtain ⟨t, _, he⟩ := h
  have hnorm : r < ‖q.2.val‖ := by
    change r < ‖(interiorIncl q.2).val‖
    rw [← he]
    exact t.property
  exact (not_lt_of_ge hnorm.le) hq

instance [T2Space X] : T2Space (Space a) where
  t2 := by
    intro p q hpq
    cases p with
    | inl x =>
      cases q with
      | inl y =>
        obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation (fun h => hpq (congrArg (old a) h))
        exact ⟨enlarged a U 0 le_rfl, enlarged a V 0 le_rfl,
          isOpen_enlarged a U hU _ _ zero_lt_one, isOpen_enlarged a V hV _ _ zero_lt_one,
          hx, hy, disjoint_enlarged a U V hUV _ _⟩
      | inr y =>
        have hy : ‖y.2.val‖ < 1 := by simpa only [mem_ball, dist_zero_right] using y.2.property
        obtain ⟨r, hyr, hlt⟩ := exists_between hy
        have hr : 0 ≤ r := (norm_nonneg _).trans hyr.le
        exact ⟨enlarged a univ r hr, lowerInterior a r, isOpen_enlarged a _ isOpen_univ r hr hlt,
          isOpen_lowerInterior a r, mem_univ x, ⟨y, hyr, rfl⟩, disjoint_enlarged_lowerInterior a _ r hr⟩
    | inr x =>
      cases q with
      | inl y =>
        have hx : ‖x.2.val‖ < 1 := by simpa only [mem_ball, dist_zero_right] using x.2.property
        obtain ⟨r, hxr, hlt⟩ := exists_between hx
        have hr : 0 ≤ r := (norm_nonneg _).trans hxr.le
        exact ⟨lowerInterior a r, enlarged a univ r hr, isOpen_lowerInterior a r,
          isOpen_enlarged a _ isOpen_univ r hr hlt, ⟨x, hxr, rfl⟩, mem_univ y,
          (disjoint_enlarged_lowerInterior a _ r hr).symm⟩
      | inr y =>
        obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation (fun h => hpq (congrArg (inside a) h))
        exact ⟨inside a '' U, inside a '' V, (isOpenEmbedding_inside a).isOpenMap _ hU,
          (isOpenEmbedding_inside a).isOpenMap _ hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
          disjoint_image_of_injective (inside_injective a) hUV⟩

private def fullCharacteristic (i : J) (p : Fin d → ℝ) : Space a := by
  classical
  exact if h : p ∈ Disk d then characteristic a i ⟨p, h⟩ else
    inside a ⟨i, ⟨0, by simp⟩⟩

private theorem fullCharacteristic_disk (i : J) (p : Disk d) :
    fullCharacteristic a i p = characteristic a i p := by
  rw [fullCharacteristic, dif_pos p.property]

private theorem fullCharacteristic_interior (i : J) (p : Interior d) :
    fullCharacteristic a i p = inside a ⟨i, p⟩ :=
  (fullCharacteristic_disk a i (interiorIncl p)).trans (characteristic_interior a i p)

private theorem fullCharacteristic_boundary (i : J) (p : Boundary d) :
    fullCharacteristic a i p = old a (a i p) :=
  (fullCharacteristic_disk a i (boundaryIncl p)).trans (characteristic_boundary a i p)

private theorem fullCharacteristic_injOn (i : J) : InjOn (fullCharacteristic a i) (Interior d) := by
  intro p hp q hq h
  have he := (fullCharacteristic_interior a i ⟨p, hp⟩).symm.trans
    (h.trans (fullCharacteristic_interior a i ⟨q, hq⟩))
  exact congrArg (fun p : Σ _ : J, Interior d => p.2.val) (inside_injective a he)

private def newChart (i : J) : PartialEquiv (Fin d → ℝ) (Space a) :=
  (fullCharacteristic_injOn a i).toPartialEquiv _ _

private theorem range_characteristic (i : J) :
    range (characteristic a i) = newChart a i '' Disk d := by
  ext x
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, p.property, (fullCharacteristic_disk a i p).trans hp⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨⟨p, hp⟩, (fullCharacteristic_disk a i ⟨p, hp⟩).symm.trans hpx⟩

private theorem continuousOn_newChart (i : J) : ContinuousOn (newChart a i) (Disk d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Disk d).domRestrict (newChart a i) = characteristic a i := by
    funext p
    exact fullCharacteristic_disk a i p
  rw [h]
  exact continuous_characteristic a i

private theorem continuousOn_symm_of_isEmbedding {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : PartialEquiv M N)
    (he : IsEmbedding (e.source.domRestrict e)) : ContinuousOn e.symm e.target := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : e.target → e.source := e.toEquiv.symm
  have h : e.source.domRestrict e ∘ f = Subtype.val := by
    funext x
    exact e.right_inv x.property
  exact continuous_subtype_val.comp (he.isInducing.continuous_iff.mpr (h ▸ continuous_subtype_val))

private theorem continuousOn_newChart_symm (i : J) :
    ContinuousOn (newChart a i).symm (newChart a i).target := by
  apply continuousOn_symm_of_isEmbedding
  have h : (Interior d).domRestrict (newChart a i) = inside a ∘ Sigma.mk i := by
    funext p
    exact fullCharacteristic_interior a i p
  change IsEmbedding ((Interior d).domRestrict (newChart a i))
  rw [h]
  exact (isOpenEmbedding_inside a).isEmbedding.comp IsEmbedding.sigmaMk

end AttachmentTopology

section RelativeCW

variable {J₀ : Type u} (f : J₀ → C(Boundary d, X))

private def attachedCell (n : ℕ) := Subtype (fun _ : J₀ => n = d)

private def attachedChart (n : ℕ) (i : attachedCell (J₀ := J₀) (d := d) n) :
    PartialEquiv (Fin n → ℝ) (Space f) :=
  i.property.symm ▸ newChart f i.val

/-- Attaching any family of disks along their boundaries gives a relative
CW complex over the old space. -/
abbrev relativeCW : RelCWComplex (univ : Set (Space f)) (range (old f)) where
  cell := attachedCell (J₀ := J₀) (d := d)
  map := attachedChart f
  source_eq n i := by obtain ⟨j, rfl⟩ := i; rfl
  continuousOn n i := by obtain ⟨j, rfl⟩ := i; exact continuousOn_newChart f j
  continuousOn_symm n i := by obtain ⟨j, rfl⟩ := i; exact continuousOn_newChart_symm f j
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨i, hi⟩⟩ _ ⟨m, ⟨j, hj⟩⟩ _ hne
    subst n
    subst m
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have h := (fullCharacteristic_interior f j ⟨q, hq⟩).symm.trans
      (he.trans (fullCharacteristic_interior f i ⟨p, hp⟩))
    have hij : j = i := congrArg Sigma.fst (inside_injective f h)
    exact hne (by subst j; rfl)
  disjointBase' n i := by
    obtain ⟨j, rfl⟩ := i
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨x, hx⟩
    exact Sum.inl_ne_inr (hx.trans (fullCharacteristic_interior f j ⟨p, hp⟩))
  mapsTo n i := by
    obtain ⟨j, rfl⟩ := i
    exact ⟨fun _ => ∅, fun p hp => Or.inl
      ⟨f j ⟨p, hp⟩, (fullCharacteristic_boundary f j ⟨p, hp⟩).symm⟩⟩
  closed' A _ h := by
    apply (isClosed_iff f A).mpr
    constructor
    · have he : old f ⁻¹' (A ∩ range (old f)) = old f ⁻¹' A := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, ⟨x, rfl⟩⟩⟩
      rw [← he]
      exact h.2.preimage (continuous_old f)
    · intro j
      have hj : IsClosed (A ∩ newChart f j '' Disk d) := h.1 d ⟨j, rfl⟩
      rw [← range_characteristic] at hj
      have he : characteristic f j ⁻¹' (A ∩ range (characteristic f j)) =
          characteristic f j ⁻¹' A := by
        ext p
        exact ⟨fun hp => hp.1, fun hp => ⟨hp, ⟨p, rfl⟩⟩⟩
      rw [← he]
      exact hj.preimage (continuous_characteristic f j)
  isClosedBase := (isClosedEmbedding_old f).isClosed_range
  union' := by
    apply eq_univ_iff_forall.mpr
    intro x
    cases x with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr p =>
      refine Or.inr (mem_iUnion₂.mpr ⟨d, ⟨p.1, rfl⟩, ?_⟩)
      exact ⟨p.2, ball_subset_closedBall p.2.property, fullCharacteristic_interior f p.1 p.2⟩

end RelativeCW

section AbsoluteCW

variable {J₀ : Type u} (f : J₀ → C(Boundary d, X))
  [T2Space X] [CWComplex (univ : Set X)]

private abbrev OldCell (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] (n : ℕ) :=
  RelCWComplex.cell (univ : Set X) n

private abbrev MixedCell (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)]
    (J₀ : Type u) (d n : ℕ) := OldCell X n ⊕ attachedCell (J₀ := J₀) (d := d) n

private def oldChart (n : ℕ) (i : OldCell X n) : PartialEquiv (Fin n → ℝ) (Space f) :=
  let e := RelCWComplex.map n i
  (show InjOn (old f ∘ e) e.source from fun _ hp _ hq he =>
    e.injOn hp hq (old_injective f he)).toPartialEquiv _ _

omit [T2Space X] in
private theorem oldChart_image (n : ℕ) (i : OldCell X n) (s : Set (Fin n → ℝ)) :
    oldChart f n i '' s = old f '' (RelCWComplex.map n i '' s) := by
  change (old f ∘ RelCWComplex.map n i) '' s = _
  exact image_comp _ _ _

omit [T2Space X] in
private theorem oldChart_symm_continuousOn (n : ℕ) (i : OldCell X n) :
    ContinuousOn (oldChart f n i).symm (oldChart f n i).target := by
  apply continuousOn_symm_of_isEmbedding
  let e := RelCWComplex.map n i
  change IsEmbedding (old f ∘ e.source.domRestrict e)
  have h₁ : ContinuousOn e e.source := by
    rw [RelCWComplex.source_eq]
    exact (RelCWComplex.continuousOn n i).mono ball_subset_closedBall
  let g : e.source ≃ₜ e.target :=
    { toEquiv := e.toEquiv
      continuous_toFun := h₁.domRestrict.subtype_mk _
      continuous_invFun := (RelCWComplex.continuousOn_symm n i).domRestrict.subtype_mk _ }
  have h : e.source.domRestrict e = Subtype.val ∘ ⇑g := rfl
  rw [h]
  exact (isClosedEmbedding_old f).isEmbedding.comp (IsEmbedding.subtypeVal.comp g.isEmbedding)

private def mixedChart (n : ℕ) : MixedCell X J₀ d n → PartialEquiv (Fin n → ℝ) (Space f)
  | .inl i => oldChart f n i
  | .inr i => attachedChart f n i

omit [T2Space X] [CWComplex (univ : Set X)] in
private theorem disjoint_old_inside : Disjoint (range (old f)) (range (inside f)) := by
  exact Set.disjoint_left.mpr (by rintro _ ⟨x, rfl⟩ ⟨y, he⟩; exact Sum.inr_ne_inl he)

omit [T2Space X] [CWComplex (univ : Set X)] in
private theorem attachedChart_open_subset {n : ℕ} (i : attachedCell (J₀ := J₀) (d := d) n) :
    attachedChart f n i '' ball 0 1 ⊆ range (inside f) := by
  obtain ⟨j, rfl⟩ := i
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨j, ⟨v, hv⟩⟩, (fullCharacteristic_interior f j ⟨v, hv⟩).symm⟩

/-- Attach cells to an existing Hausdorff CW complex. Each new attaching map
lands in a finite union of lower-dimensional closed cells. -/
abbrev absoluteCW
    (hf : ∀ j, ∃ I : ∀ n, Finset (OldCell X n), ∀ p : Boundary d,
      f j p ∈ ⋃ (m < d) (i ∈ I m), RelCWComplex.closedCell m i) :
    CWComplex (univ : Set (Space f)) where
  cell := MixedCell X J₀ d
  map := mixedChart f
  source_eq n i := by
    cases i with
    | inl i => exact RelCWComplex.source_eq n i
    | inr i => exact (relativeCW f).source_eq n i
  continuousOn n i := by
    cases i with
    | inl i => exact (continuous_old f).comp_continuousOn (RelCWComplex.continuousOn n i)
    | inr i => exact (relativeCW f).continuousOn n i
  continuousOn_symm n i := by
    cases i with
    | inl i => exact oldChart_symm_continuousOn f n i
    | inr i => exact (relativeCW f).continuousOn_symm n i
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change Disjoint (oldChart f n i '' ball 0 1) (oldChart f m j '' ball 0 1)
        rw [oldChart_image, oldChart_image]
        refine disjoint_image_of_injective (old_injective f) (RelCWComplex.disjoint_openCell_of_ne ?_)
        intro h
        exact hne (congrArg (fun k : Σ l : ℕ, OldCell X l =>
          (⟨k.1, Sum.inl k.2⟩ : Σ l : ℕ, MixedCell X J₀ d l)) h)
      | inr j =>
        change Disjoint (oldChart f n i '' ball 0 1) (attachedChart f m j '' ball 0 1)
        rw [oldChart_image]
        exact (disjoint_old_inside f).mono (image_subset_range _ _) (attachedChart_open_subset f j)
    | inr i =>
      cases j with
      | inl j =>
        change Disjoint (attachedChart f n i '' ball 0 1) (oldChart f m j '' ball 0 1)
        rw [oldChart_image]
        exact (disjoint_old_inside f).symm.mono (attachedChart_open_subset f i) (image_subset_range _ _)
      | inr j =>
        refine (relativeCW f).pairwiseDisjoint' (mem_univ ⟨n, i⟩) (mem_univ ⟨m, j⟩) ?_
        intro h
        exact hne (congrArg (fun k : Σ l : ℕ, attachedCell (J₀ := J₀) (d := d) l =>
          (⟨k.1, Sum.inr k.2⟩ : Σ l : ℕ, MixedCell X J₀ d l)) h)
  mapsTo' n i := by
    classical
    have liftMem (I : ∀ l, Finset (OldCell X l)) (z : X)
        (hz : z ∈ ⋃ (m < n) (i ∈ I m), RelCWComplex.closedCell m i) :
        old f z ∈ ⋃ (m < n) (i ∈ (I m).image (Sum.inl (β := attachedCell (J₀ := J₀) (d := d) m))),
          mixedChart f m i '' closedBall 0 1 := by
      simp only [mem_iUnion] at hz ⊢
      obtain ⟨m, hm, j, hj, hz⟩ := hz
      refine ⟨m, hm, Sum.inl j, Finset.mem_image_of_mem _ hj, ?_⟩
      change old f z ∈ oldChart f m j '' closedBall 0 1
      rw [oldChart_image]
      exact mem_image_of_mem _ hz
    cases i with
    | inl i =>
      obtain ⟨I, hI⟩ := CWComplex.mapsTo n i
      refine ⟨fun m => (I m).image Sum.inl, fun p hp => ?_⟩
      exact liftMem I _ (hI hp)
    | inr i =>
      obtain ⟨j, rfl⟩ := i
      obtain ⟨I, hI⟩ := hf j
      refine ⟨fun m => (I m).image Sum.inl, fun p hp => ?_⟩
      change fullCharacteristic f j p ∈ _
      rw [fullCharacteristic_boundary f j ⟨p, hp⟩]
      exact liftMem I _ (hI ⟨p, hp⟩)
  closed' A _ hA := by
    have hOld : IsClosed (old f ⁻¹' A) := by
      apply (CWComplex.closed univ _ (subset_univ _)).mpr
      intro n i
      have hi : IsClosed (A ∩ oldChart f n i '' closedBall 0 1) := hA n (Sum.inl i)
      rw [oldChart_image] at hi
      have h := hi.preimage (continuous_old f)
      rwa [preimage_inter, preimage_image_eq _ (old_injective f)] at h
    refine (relativeCW f).closed' A (subset_univ _) ⟨fun n i => hA n (Sum.inr i), ?_⟩
    rw [← image_preimage_eq_inter_range]
    exact (isClosedEmbedding_old f).isClosedMap _ hOld
  union' := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hu : (range (old f) ∪ ⋃ (n : ℕ) (i : attachedCell (J₀ := J₀) (d := d) n),
        attachedChart f n i '' closedBall 0 1) = (univ : Set (Space f)) := (relativeCW f).union'
    have hx := hu.symm ▸ mem_univ x
    rcases hx with ⟨y, rfl⟩ | hx
    · have hy : y ∈ ⋃ n, ⋃ i : OldCell X n, RelCWComplex.closedCell n i := by
        rw [CWComplex.union]
        exact mem_univ y
      obtain ⟨n, i, hy⟩ := mem_iUnion₂.mp hy
      refine mem_iUnion₂.mpr ⟨n, Sum.inl i, ?_⟩
      change old f y ∈ oldChart f n i '' closedBall 0 1
      rw [oldChart_image]
      exact mem_image_of_mem _ hy
    · obtain ⟨n, i, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨n, Sum.inr i, hx⟩

end AbsoluteCW

theorem pathConnectedSpace [PathConnectedSpace X] (a : J → C(Boundary d, X))
    (q : Boundary d) : PathConnectedSpace (Space a) := by
  obtain ⟨b⟩ : Nonempty X := inferInstance
  have joinedBase (x : Space a) : Joined (old a b) x := by
    cases x with
    | inl x =>
      exact (PathConnectedSpace.joined b x).map (continuous_old a)
    | inr p =>
      have : PathConnectedSpace (Disk d) :=
        isPathConnected_iff_pathConnectedSpace.mp
          ((convex_closedBall (0 : Fin d → ℝ) 1).isPathConnected ⟨0, by simp⟩)
      have h : Joined (old a (a p.1 q)) (inside a p) := by
        have hp := (PathConnectedSpace.joined (boundaryIncl q) (interiorIncl p.2)).map
          (continuous_characteristic a p.1)
        rwa [characteristic_boundary, characteristic_interior] at hp
      exact ((PathConnectedSpace.joined b (a p.1 q)).map (continuous_old a)).trans h
  exact ⟨⟨old a b⟩, fun x y => (joinedBase x).symm.trans (joinedBase y)⟩

end

end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Presentation

open Function Metric Set Topology Attachment
open scoped unitInterval

universe u

noncomputable section

private def roseAttaching (J : Type u) (_ : J) : C(Boundary 1, PUnit.{u+1}) :=
  ContinuousMap.const _ PUnit.unit

/-- The graph with one vertex and one loop for each element of `J`. -/
def Rose (J : Type u) := Space (roseAttaching J)

instance (J : Type u) : TopologicalSpace (Rose J) :=
  inferInstanceAs (TopologicalSpace (Space (roseAttaching J)))

instance (J : Type u) : T2Space (Rose J) := inferInstanceAs (T2Space (Space (roseAttaching J)))

private def endpoint (sgn : Bool) : Boundary 1 :=
  ⟨fun _ => if sgn then 1 else -1, by
    cases sgn <;> simp [mem_sphere_iff_norm, Pi.norm_def, Finset.univ_unique]⟩

instance (J : Type u) : PathConnectedSpace (Rose J) :=
  Attachment.pathConnectedSpace (roseAttaching J) (endpoint false)

private def vertexCell : RelCWComplex.cell (univ : Set PUnit.{u+1}) 0 := ⟨PUnit.unit, mem_univ _⟩

private def vertexSupport (n : ℕ) : Finset (RelCWComplex.cell (univ : Set PUnit.{u+1}) n) :=
  if h : n = 0 then {h.symm ▸ vertexCell} else ∅

private theorem vertexSupport_covers (x : PUnit.{u+1}) :
    x ∈ ⋃ (n < 1) (i ∈ vertexSupport n), RelCWComplex.closedCell n i := by
  have hmem : x ∈ RelCWComplex.closedCell 0 vertexCell.{u} :=
    ⟨0, by simp, Subsingleton.elim _ _⟩
  simp only [mem_iUnion]
  exact ⟨0, Nat.zero_lt_one, vertexCell, by simp [vertexSupport], hmem⟩

instance roseCW (J : Type u) : CWComplex (univ : Set (Rose J)) :=
  absoluteCW (roseAttaching J) (fun _ => ⟨vertexSupport, fun _ => vertexSupport_covers _⟩)

def base (J : Type u) : Rose J := old (roseAttaching J) PUnit.unit

private def intervalInDisk : C(I, Disk 1) := by
  have h (t : I) : (fun _ : Fin 1 => 2 * (t : ℝ) - 1) ∈ Disk 1 := by
    have h₀ := t.property.1
    have h₁ := t.property.2
    simpa [mem_closedBall, Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs] using
      (show |2 * (t : ℝ) - 1| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩)
  exact ⟨fun t => ⟨_, h t⟩, (by fun_prop : Continuous fun (t : I) (_ : Fin 1) => 2 * (t : ℝ) - 1).subtype_mk h⟩

/-- A path around an edge of the rose in the direction of increasing coordinate. -/
def generatorPath {J : Type u} (j : J) : Path (base J) (base J) where
  toContinuousMap := ⟨fun t => characteristic (roseAttaching J) j (intervalInDisk t),
    (continuous_characteristic (roseAttaching J) j).comp intervalInDisk.continuous⟩
  source' := by
    have h : intervalInDisk 0 = boundaryIncl (endpoint false) := by
      apply Subtype.ext
      funext k
      change 2 * (0 : ℝ) - 1 = -1
      ring
    change characteristic (roseAttaching J) j (intervalInDisk 0) = _
    rw [h, characteristic_boundary]
    rfl
  target' := by
    have h : intervalInDisk 1 = boundaryIncl (endpoint true) := by
      apply Subtype.ext
      funext k
      change 2 * (1 : ℝ) - 1 = 1
      ring
    change characteristic (roseAttaching J) j (intervalInDisk 1) = _
    rw [h, characteristic_boundary]
    rfl

private def readWord {J : Type u} : List (J × Bool) → Path (base J) (base J)
  | [] => Path.refl _
  | (j, sign) :: w =>
    (if sign then generatorPath j else (generatorPath j).symm).trans (readWord w)

-- The circle parameterization follows OpenAI Math's PresentationGeometry.lean
-- (Apache-2.0, https://github.com/openai/math/blob/main/lean/OAI/GroupTheory/FiniteType/PresentationGeometry.lean).
private def aroundCircle {Y : Type*} [TopologicalSpace Y] {y : Y} (p : Path y y) :
    C(AddCircle (1 : ℝ), Y) :=
  ⟨AddCircle.liftIco 1 0 p.extend,
    AddCircle.liftIco_zero_continuous
      (by rw [p.extend_zero, p.extend_one]) p.continuous_extend.continuousOn⟩

private theorem range_aroundCircle {Y : Type*} [TopologicalSpace Y] {y : Y} (p : Path y y) :
    range (aroundCircle p) ⊆ range p := by
  rintro _ ⟨z, rfl⟩
  let t := AddCircle.equivIco (1 : ℝ) 0 z
  have ht : t.val ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self (by simpa using t.property)
  refine ⟨⟨t.val, ht⟩, ?_⟩
  exact (p.extend_apply ht).symm

private def squareVector (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

private theorem squareVector_ne_zero (v : Boundary 2) : squareVector v.val ≠ 0 := by
  intro h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  simp [squareVector] at h₀ h₁
  have hz : v.val = 0 := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  have hs := v.property
  simp [hz] at hs

private def planeVector (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

@[simp] private theorem squareVector_planeVector (z : ℂ) : squareVector (planeVector z) = z := by
  simp [squareVector, planeVector, Complex.re_add_im]

@[simp] private theorem planeVector_squareVector (v : Fin 2 → ℝ) : planeVector (squareVector v) = v := by
  funext i
  fin_cases i <;> simp [planeVector, squareVector]

private theorem squareVector_smul (r : ℝ) (v : Fin 2 → ℝ) :
    squareVector (r • v) = r • squareVector v := by
  simp [squareVector, Complex.real_smul, mul_assoc]

private theorem planeVector_smul (r : ℝ) (z : ℂ) : planeVector (r • z) = r • planeVector z := by
  funext i
  fin_cases i <;> simp [planeVector, Complex.real_smul]

private theorem normalized_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {r : ℝ} (hr : 0 < r) : ‖r • v‖⁻¹ • (r • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  congr 1
  by_cases h : ‖v‖ = 0
  · simp [h]
  · field_simp [hr.ne', h]

private def squareToCircle (v : Boundary 2) : Circle :=
  ((homeomorphUnitSphereProd ℂ) ⟨squareVector v.val, by simpa using squareVector_ne_zero v⟩).1

private theorem planeVector_ne_zero (z : Circle) : planeVector z.val ≠ 0 := by
  intro h
  apply z.coe_ne_zero
  rw [← squareVector_planeVector z.val, h]
  simp [squareVector]

private def circleToSquare (z : Circle) : Boundary 2 :=
  ((homeomorphUnitSphereProd (Fin 2 → ℝ)) ⟨planeVector z.val, by
    simpa using planeVector_ne_zero z⟩).1

private theorem circleToSquare_squareToCircle (v : Boundary 2) : circleToSquare (squareToCircle v) = v := by
  apply Subtype.ext
  simp only [circleToSquare, squareToCircle, homeomorphUnitSphereProd_apply_fst_coe,
    planeVector_smul, planeVector_squareVector]
  rw [normalized_smul _ (inv_pos.mpr (norm_pos_iff.mpr (squareVector_ne_zero v))),
    mem_sphere_zero_iff_norm.mp v.property, inv_one, one_smul]

private theorem squareToCircle_circleToSquare (z : Circle) : squareToCircle (circleToSquare z) = z := by
  apply Subtype.ext
  simp only [circleToSquare, squareToCircle, homeomorphUnitSphereProd_apply_fst_coe,
    squareVector_smul, squareVector_planeVector]
  rw [normalized_smul _ (inv_pos.mpr (norm_pos_iff.mpr (planeVector_ne_zero z))),
    mem_sphere_zero_iff_norm.mp z.property, inv_one, one_smul]

private def squareCircleHomeomorph : Boundary 2 ≃ₜ Circle := by
  have : CompactSpace (Boundary 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let e : Boundary 2 ≃ Circle :=
    ⟨squareToCircle, circleToSquare, circleToSquare_squareToCircle, squareToCircle_circleToSquare⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  have h₀ : Continuous (fun w : Boundary 2 => w.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have h₁ : Continuous (fun w : Boundary 2 => w.val 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have h : Continuous (fun w : Boundary 2 => squareVector w.val) :=
    (Complex.continuous_ofReal.comp h₀).add ((Complex.continuous_ofReal.comp h₁).mul continuous_const)
  exact continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous |>.comp
    (h.subtype_mk fun w => by simpa using squareVector_ne_zero w)

/-- The boundary of the attaching disk is parametrized once around the circle. -/
def squareParameterHomeomorph : Boundary 2 ≃ₜ AddCircle (1 : ℝ) :=
  squareCircleHomeomorph.trans (AddCircle.homeomorphCircle one_ne_zero).symm

private def squareParameter : C(Boundary 2, AddCircle (1 : ℝ)) :=
  ⟨squareParameterHomeomorph, squareParameterHomeomorph.continuous⟩

private def relatorAttaching {J K : Type u} (words : K → List (J × Bool)) (k : K) :
    C(Boundary 2, Rose J) := (aroundCircle (readWord (words k))).comp squareParameter

/-- The presentation realization with one loop per generator and one disk
per defining word. -/
def PresentationSpace {J K : Type u} (words : K → List (J × Bool)) :=
  Space (relatorAttaching words)

instance {J K : Type u} (words : K → List (J × Bool)) : TopologicalSpace (PresentationSpace words) :=
  inferInstanceAs (TopologicalSpace (Space (relatorAttaching words)))

instance {J K : Type u} (words : K → List (J × Bool)) : T2Space (PresentationSpace words) :=
  inferInstanceAs (T2Space (Space (relatorAttaching words)))

private def squareBase : Boundary 2 := ⟨fun _ => 1, by
  rw [mem_sphere_iff_norm, sub_zero]
  simp⟩

instance {J K : Type u} (words : K → List (J × Bool)) : PathConnectedSpace (PresentationSpace words) :=
  Attachment.pathConnectedSpace (relatorAttaching words) squareBase

private def edgeCell {J : Type u} (j : J) : RelCWComplex.cell (univ : Set (Rose J)) 1 :=
  Sum.inr ⟨j, rfl⟩

private theorem generatorPath_mem_cell {J : Type u} (j : J) (t : I) :
    generatorPath j t ∈ RelCWComplex.closedCell 1 (edgeCell j) := by
  refine ⟨(intervalInDisk t).val, (intervalInDisk t).property, ?_⟩
  exact fullCharacteristic_disk (roseAttaching J) j (intervalInDisk t)

private theorem range_trans_subset {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (p : Path x y) (q : Path y z) {U : Set Y} (hp : range p ⊆ U) (hq : range q ⊆ U) :
    range (p.trans q) ⊆ U := by
  rintro _ ⟨t, rfl⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hp (mem_range_self _)
  · exact hq (mem_range_self _)

private theorem range_readWord_subset {J : Type u} (W : Finset J) {j₀ : J} (hj₀ : j₀ ∈ W)
    (word : List (J × Bool)) (hword : ∀ a ∈ word, a.1 ∈ W) :
    range (readWord word) ⊆ ⋃ (j ∈ W), RelCWComplex.closedCell 1 (edgeCell j) := by
  induction word with
  | nil =>
    rintro _ ⟨t, rfl⟩
    have h := generatorPath_mem_cell j₀ 0
    rw [Path.source] at h
    exact mem_iUnion₂.mpr ⟨j₀, hj₀, h⟩
  | cons gen word ih =>
    obtain ⟨j, sign⟩ := gen
    have hj : j ∈ W := hword _ (List.mem_cons_self)
    apply range_trans_subset _ _ _ (ih fun a ha => hword a (List.mem_cons_of_mem _ ha))
    rintro _ ⟨t, rfl⟩
    refine mem_iUnion₂.mpr ⟨j, hj, ?_⟩
    cases sign
    · exact generatorPath_mem_cell j (unitInterval.symm t)
    · exact generatorPath_mem_cell j t

private def edgeSupport {J : Type u} (W : Finset J) (n : ℕ) :
    Finset (RelCWComplex.cell (univ : Set (Rose J)) n) := by
  classical
  exact if h : n = 1 then W.image (fun j => h.symm ▸ edgeCell j) else ∅

instance presentationCW {J K : Type u} [Nonempty J] (words : K → List (J × Bool)) :
    CWComplex (univ : Set (PresentationSpace words)) := by
  classical
  apply absoluteCW (relatorAttaching words)
  intro k
  obtain ⟨j₀⟩ : Nonempty J := inferInstance
  let W := insert j₀ ((words k).map Prod.fst).toFinset
  have hW : j₀ ∈ W := Finset.mem_insert_self ..
  refine ⟨edgeSupport W, fun p => ?_⟩
  have hw : ∀ a ∈ words k, a.1 ∈ W := fun a ha =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hp := range_readWord_subset W hW (words k) hw
    (range_aroundCircle (readWord (words k)) (mem_range_self (squareParameter p)))
  obtain ⟨j, hj, hp⟩ := mem_iUnion₂.mp hp
  simp only [mem_iUnion]
  refine ⟨1, by decide, edgeCell j, ?_, hp⟩
  unfold edgeSupport
  rw [dif_pos rfl]
  exact Finset.mem_image_of_mem _ hj

/-- The side, stage, and generator number of a presentation edge. -/
abbrev Generator := Bool × ℕ × ℕ

/-- The two telescope relations in each stage and the relation identifying
the first generators in the two copies. -/
def relationWord : Generator ⊕ Unit → List (Generator × Bool)
  | .inl (side, n, i) =>
    [((side, n, i), false), ((side, n + 1, 2 * i), true), ((side, n + 1, 2 * i + 1), true),
      ((side, n + 1, 2 * i), false), ((side, n + 1, 2 * i + 1), false)]
  | .inr () => [((false, 0, 0), true), ((true, 0, 0), false)]

private def liftedRelationWord (k : ULift.{u} (Generator ⊕ Unit)) :
    List (ULift.{u} Generator × Bool) :=
  (relationWord k.down).map fun (g, s) => (ULift.up g, s)

/-- The presentation CW complex of the proposed counterexample. -/
abbrev CounterexampleSpace := PresentationSpace liftedRelationWord.{u}

theorem counterexample_is_cw : Nonempty (CWComplex (univ : Set CounterexampleSpace.{u})) :=
  ⟨inferInstance⟩

theorem counterexample_is_pathConnected : PathConnectedSpace CounterexampleSpace.{u} := inferInstance

theorem counterexample_is_hausdorff : T2Space CounterexampleSpace.{u} := inferInstance

theorem counterexample_no_high_cells {n : ℕ} (hn : 2 < n) :
    IsEmpty (RelCWComplex.cell (univ : Set CounterexampleSpace.{u}) n) := by
  constructor
  intro c
  change MixedCell (Rose (ULift.{u} Generator)) (ULift.{u} (Generator ⊕ Unit)) 2 n at c
  rcases c with c | c
  · change MixedCell PUnit.{u+1} (ULift.{u} Generator) 1 n at c
    rcases c with c | c
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact c.elim
    · exact (show n ≠ 1 by omega) c.property
  · exact (show n ≠ 2 by omega) c.property

/-- A relator disk is assigned the last stage of the edges in its boundary. -/
def presentationStageRank (c : Σ n : ℕ, RelCWComplex.cell (univ : Set CounterexampleSpace.{u}) n) : ℕ := by
  obtain ⟨n, c⟩ := c
  change MixedCell (Rose (ULift.{u} Generator)) (ULift.{u} (Generator ⊕ Unit)) 2 n at c
  cases c with
  | inl c =>
    change MixedCell PUnit.{u+1} (ULift.{u} Generator) 1 n at c
    exact match c with
      | .inl _ => 0
      | .inr g => g.val.down.2.1
  | inr c =>
    exact match c.val.down with
      | .inl g => g.2.1 + 1
      | .inr _ => 0

end

end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Attachment

open Function Metric Set Topology ContinuousMap
open scoped unitInterval

universe u v

noncomputable section

variable {X : Type u} [TopologicalSpace X] {J : Type v} {d : ℕ}
variable (a : J → C(Boundary d, X))

private theorem isQuotientMap_presentationMap : IsQuotientMap (presentationMap a) := by
  rw [isQuotientMap_iff]
  refine ⟨⟨rfl⟩, ?_⟩
  intro x
  cases x with
  | inl y => exact ⟨Sum.inl y, rfl⟩
  | inr p => exact ⟨Sum.inr ⟨p.1, interiorIncl p.2⟩, characteristic_interior a p.1 p.2⟩

/-- A neighborhood of the old space that contains an outer collar of each disk. -/
def outerCollars : Set (Space a) := enlarged a univ (1/2) (by norm_num)

/-- The open union of the newly attached cell interiors. -/
def openCells : Set (Space a) := range (inside a)

theorem isOpen_outerCollars : IsOpen (outerCollars a) :=
  isOpen_enlarged a _ isOpen_univ _ (by norm_num) (by norm_num)

theorem isOpen_openCells : IsOpen (openCells a) :=
  (isOpenEmbedding_inside a).isOpen_range

theorem outerCollars_union_openCells : outerCollars a ∪ openCells a = univ := by
  ext x
  change x ∈ outerCollars a ∪ openCells a ↔ True
  refine iff_true_intro ?_
  cases x with
  | inl x => exact Or.inl (mem_univ x)
  | inr p => exact Or.inr ⟨p, rfl⟩

@[simp] private theorem old_mem_outerCollars (x : X) : old a x ∈ outerCollars a :=
  mem_univ x

@[simp] private theorem disk_mem_outerCollars (i : J) (p : Disk d) :
    characteristic a i p ∈ outerCollars a ↔ (1/2 : ℝ) < ‖p.val‖ := by
  change p ∈ characteristic a i ⁻¹' enlarged a univ (1/2) (by norm_num) ↔ _
  rw [preimage_enlarged a _ _ _ (by norm_num)]
  exact ⟨fun ⟨q, _, h⟩ => h ▸ q.property, fun h => ⟨⟨p, h⟩, trivial, rfl⟩⟩

@[simp] private theorem inside_mem_outerCollars (i : J) (p : Interior d) :
    inside a ⟨i, p⟩ ∈ outerCollars a ↔ (1/2 : ℝ) < ‖p.val‖ := by
  rw [← characteristic_interior a i p, disk_mem_outerCollars]
  rfl

private def outerInclusion : C(X, outerCollars a) :=
  ⟨fun x => ⟨old a x, old_mem_outerCollars a x⟩,
    (continuous_old a).subtype_mk _⟩

private abbrev Shell := Collar d (1/2)

private def outerRetractionFun : outerCollars a → X
  | ⟨.inl x, _⟩ => x
  | ⟨.inr ⟨i, p⟩, hp⟩ =>
      a i (radial (1/2) (by norm_num)
        ⟨interiorIncl p, (inside_mem_outerCollars a i p).mp hp⟩)

private theorem outerRetractionFun_characteristic (i : J) (p : Shell (d := d)) :
    outerRetractionFun a ⟨characteristic a i p.val, (disk_mem_outerCollars a i p.val).mpr p.property⟩ =
      a i (radial (1/2) (by norm_num) p) := by
  by_cases hp : p.val.val ∈ Interior d
  · let q : Interior d := ⟨p.val.val, hp⟩
    have he : (⟨characteristic a i p.val,
        (disk_mem_outerCollars a i p.val).mpr p.property⟩ : outerCollars a) =
        ⟨inside a ⟨i, q⟩, (inside_mem_outerCollars a i q).mpr p.property⟩ :=
      Subtype.ext (characteristic_interior a i q)
    rw [he]
    rfl
  · have hn : ‖p.val.val‖ = 1 := by
      apply le_antisymm
      · simpa only [mem_closedBall, dist_zero_right] using p.val.property
      · exact le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hp)
    let q : Boundary d := ⟨p.val.val, by simpa only [mem_sphere, dist_zero_right] using hn⟩
    have he : (⟨characteristic a i p.val,
        (disk_mem_outerCollars a i p.val).mpr p.property⟩ : outerCollars a) =
        outerInclusion a (a i q) :=
      Subtype.ext (characteristic_boundary a i q)
    rw [he]
    change a i q = _
    congr 1
    have hp' : p = ⟨boundaryIncl q, p.property⟩ := Subtype.ext (Subtype.ext rfl)
    conv_rhs => rw [hp']
    exact (radial_boundary (r := 1/2) (by norm_num) (by norm_num) q).symm

private def restrictedPresentation :=
  (outerCollars a).restrictPreimage (presentationMap a)

private theorem isQuotientMap_restrictedPresentation :
    IsQuotientMap (restrictedPresentation a) :=
  (isQuotientMap_presentationMap a).restrictPreimage_isOpen (isOpen_outerCollars a)

private def shellPresentation : (X ⊕ (Σ _ : J, Shell (d := d))) → outerCollars a :=
  Sum.elim (outerInclusion a) fun p =>
    ⟨characteristic a p.1 p.2.val, (disk_mem_outerCollars a p.1 p.2.val).mpr p.2.property⟩

private def splitPresentation : ↥(presentationMap a ⁻¹' outerCollars a) →
    X ⊕ (Σ _ : J, Shell (d := d))
  | ⟨.inl x, _⟩ => Sum.inl x
  | ⟨.inr ⟨i, p⟩, hp⟩ => Sum.inr ⟨i, ⟨p, (disk_mem_outerCollars a i p).mp hp⟩⟩

private theorem splitPresentation_spec (x : presentationMap a ⁻¹' outerCollars a) :
    shellPresentation a (splitPresentation a x) = restrictedPresentation a x := by
  rcases x with ⟨x, hx⟩
  cases x <;> rfl

private def mergePresentation :
    (X ⊕ (Σ _ : J, Shell (d := d))) → (X ⊕ (Σ _ : J, Disk d)) :=
  Sum.map id (Sigma.map id (fun _ => Subtype.val))

private theorem isOpenEmbedding_mergePresentation :
    IsOpenEmbedding (mergePresentation (X := X) (J := J) (d := d)) := by
  have hc : IsOpen {p : Disk d | (1/2 : ℝ) < ‖p.val‖} :=
    isOpen_lt continuous_const continuous_subtype_val.norm
  let m : (Σ _ : J, Shell (d := d)) → (Σ _ : J, Disk d) :=
    Sigma.map id (fun _ => Subtype.val)
  have hs : IsOpenEmbedding m :=
    (@isOpenEmbedding_sigmaMap J J (fun _ => Shell (d := d)) (fun _ => Disk d)
      _ _ id (fun _ => Subtype.val) injective_id).mpr
      (fun _ => hc.isOpenEmbedding_subtypeVal)
  refine IsOpenEmbedding.sumElim IsOpenEmbedding.inl (IsOpenEmbedding.inr.comp hs) ?_
  exact Sum.map_injective.mpr ⟨injective_id, hs.injective⟩

private theorem continuous_splitPresentation : Continuous (splitPresentation a) := by
  apply (isOpenEmbedding_mergePresentation (X := X) (J := J) (d := d)).isInducing.continuous_iff.mpr
  convert (continuous_subtype_val :
    Continuous (Subtype.val : ↥(presentationMap a ⁻¹' outerCollars a) → _)) using 1
  ext ⟨x, hx⟩
  cases x <;> rfl

private def outerRetraction : C(outerCollars a, X) := by
  refine ⟨outerRetractionFun a, (isQuotientMap_restrictedPresentation a).continuous_iff.mpr ?_⟩
  rw [show outerRetractionFun a ∘ restrictedPresentation a =
      (outerRetractionFun a ∘ shellPresentation a) ∘ splitPresentation a from
    funext fun x => congrArg (outerRetractionFun a) (splitPresentation_spec a x).symm]
  apply Continuous.comp _ (continuous_splitPresentation a)
  apply continuous_sum_dom.mpr
  refine ⟨continuous_id, continuous_sigma_iff.mpr fun i => ?_⟩
  convert ((a i).comp (radial (1/2) (by norm_num))).continuous using 1
  exact funext fun p => outerRetractionFun_characteristic a i p

private def shellRadius (t : I) (p : Shell (d := d)) : ℝ :=
  (1 - (t : ℝ)) * ‖p.val.val‖ + (t : ℝ)

private theorem half_lt_shellRadius (t : I) (p : Shell (d := d)) :
    1/2 < shellRadius t p := by
  have hle : ‖p.val.val‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using p.val.property
  have ht := t.property.1
  have h := mul_nonneg ht (sub_nonneg.mpr hle)
  have hp := p.property
  unfold shellRadius
  linarith

private theorem shellRadius_le_one (t : I) (p : Shell (d := d)) :
    shellRadius t p ≤ 1 := by
  have hle : ‖p.val.val‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using p.val.property
  have h := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr t.property.2)
  unfold shellRadius
  linarith

private def shellVector (t : I) (p : Shell (d := d)) : Fin d → ℝ :=
  shellRadius t p • (radial (1/2) (by norm_num) p).val

@[simp] private theorem norm_shellVector (t : I) (p : Shell (d := d)) :
    ‖shellVector t p‖ = shellRadius t p := by
  have hp := (radial (1/2) (by norm_num) p).property
  rw [mem_sphere, dist_zero_right] at hp
  have ht := half_lt_shellRadius t p
  simp [shellVector, norm_smul, hp, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ shellRadius t p)]

private def shellHom : C(I × Shell (d := d), Shell (d := d)) := by
  have h : Continuous (fun x : I × Shell (d := d) => shellVector x.1 x.2) := by
    unfold shellVector shellRadius
    have hr : Continuous (Subtype.val ∘ radial (1/2) (by norm_num) :
        Shell (d := d) → Fin d → ℝ) :=
      continuous_subtype_val.comp (radial _ _).continuous
    have hv : Continuous (fun p : Shell (d := d) => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      hv.norm.snd').add (continuous_subtype_val.comp continuous_fst))).smul hr.snd'
  have hC (x : I × Shell (d := d)) : shellVector x.1 x.2 ∈ Disk d := by
    rw [mem_closedBall, dist_zero_right, norm_shellVector]
    exact shellRadius_le_one x.1 x.2
  have hS (x : I × Shell (d := d)) :
      (1/2 : ℝ) < ‖(⟨shellVector x.1 x.2, hC x⟩ : Disk d).val‖ := by
    rw [norm_shellVector]
    exact half_lt_shellRadius x.1 x.2
  exact ⟨fun x => ⟨⟨shellVector x.1 x.2, hC x⟩, hS x⟩, (h.subtype_mk hC).subtype_mk hS⟩

@[simp] private theorem shellHom_zero (p : Shell (d := d)) : shellHom (0, p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change shellVector 0 p = p.val.val
  have hp : ‖p.val.val‖ ≠ 0 := ne_of_gt (by linarith [p.property])
  change shellRadius 0 p • (‖p.val.val‖⁻¹ • p.val.val) = _
  simp [shellRadius, smul_smul, hp]

@[simp] private theorem shellHom_one (p : Shell (d := d)) :
    (shellHom (1, p)).val = boundaryIncl (radial (1/2) (by norm_num) p) := by
  apply Subtype.ext
  change shellVector 1 p = (radial (1/2) (by norm_num) p).val
  simp [shellVector, shellRadius]

private theorem shellHom_fixed (t : I) (p : Shell (d := d)) (hp : ‖p.val.val‖ = 1) :
    shellHom (t, p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change shellRadius t p • (‖p.val.val‖⁻¹ • p.val.val) = _
  have ht : shellRadius t p = 1 := by simp [shellRadius, hp]
  simp [ht, hp]

private def shellHomOn : (X ⊕ (Σ _ : J, Shell (d := d))) × I → outerCollars a
  | (.inl x, _) => outerInclusion a x
  | (.inr ⟨i, p⟩, t) => shellPresentation a (Sum.inr ⟨i, shellHom (t, p)⟩)

set_option maxHeartbeats 1000000 in
private theorem continuous_shellHomOn : Continuous (shellHomOn a) := by
  let F : (X × I) ⊕ ((Σ _ : J, Shell (d := d)) × I) → outerCollars a :=
    Sum.elim (fun x => outerInclusion a x.1)
      (fun z => shellPresentation a (Sum.inr ⟨z.1.1, shellHom (z.2, z.1.2)⟩))
  have h₁ : Continuous (fun z : X × I => outerInclusion a z.1) :=
    (outerInclusion a).continuous.fst'
  have h₂ : Continuous (fun z : (Σ _ : J, Shell (d := d)) × I =>
      shellPresentation a (Sum.inr ⟨z.1.1, shellHom (z.2, z.1.2)⟩)) := by
    let G : (Σ _ : J, Shell (d := d) × I) → outerCollars a :=
      fun ⟨i, z⟩ => ⟨characteristic a i (shellHom (z.2, z.1)).val,
        (disk_mem_outerCollars a i _).mpr (shellHom (z.2, z.1)).property⟩
    have hv : Continuous (fun z : Shell (d := d) × I => (shellHom (z.2, z.1)).val) :=
      continuous_subtype_val.comp (shellHom.continuous.comp continuous_swap)
    have hg : Continuous G := by
      apply continuous_sigma
      intro i
      exact ((continuous_characteristic a i).comp hv).subtype_mk _
    let e : (Σ _ : J, Shell (d := d)) × I ≃ₜ (Σ _ : J, Shell (d := d) × I) :=
      Homeomorph.sigmaProdDistrib
    refine (hg.comp e.continuous).congr (fun z => ?_)
    change G (Homeomorph.sigmaProdDistrib z) = _
    rw [Homeomorph.sigmaProdDistrib_apply]
    rfl
  refine (h₁.sumElim h₂ : Continuous F).comp Homeomorph.sumProdDistrib.continuous |>.congr ?_
  rintro ⟨x, t⟩
  cases x <;> rfl

private def outerHomFun : I × outerCollars a → outerCollars a
  | (t, ⟨.inl x, _⟩) => shellHomOn a (Sum.inl x, t)
  | (t, ⟨.inr ⟨i, p⟩, hp⟩) =>
      shellHomOn a (Sum.inr ⟨i, ⟨interiorIncl p, (inside_mem_outerCollars a i p).mp hp⟩⟩, t)

private theorem outerHomFun_shellPresentation (t : I) (q : X ⊕ (Σ _ : J, Shell (d := d))) :
    outerHomFun a (t, shellPresentation a q) = shellHomOn a (q, t) := by
  rcases q with x | ⟨i, p⟩
  · rfl
  · let y := shellPresentation a (Sum.inr ⟨i, p⟩)
    change outerHomFun a (t, y) = _
    by_cases hp : p.val.val ∈ Interior d
    · let s : Interior d := ⟨p.val.val, hp⟩
      have e : y = ⟨inside a ⟨i, s⟩, (inside_mem_outerCollars a i s).mpr p.property⟩ :=
        Subtype.ext (characteristic_interior a i s)
      rw [e]
      rfl
    · have hn : ‖p.val.val‖ = 1 := by
        apply le_antisymm
        · simpa only [mem_closedBall, dist_zero_right] using p.val.property
        · exact le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hp)
      let s : Boundary d := ⟨p.val.val, by simpa only [mem_sphere, dist_zero_right] using hn⟩
      have e : y = outerInclusion a (a i s) := Subtype.ext (characteristic_boundary a i s)
      change outerHomFun a (t, y) = shellPresentation a (Sum.inr ⟨i, shellHom (t, p)⟩)
      rw [shellHom_fixed t p hn]
      change outerHomFun a (t, y) = y
      rw [e]
      rfl

private theorem continuous_outerHomFun : Continuous (outerHomFun a) := by
  apply (isQuotientMap_restrictedPresentation a).continuous_lift_prod_right
  have he (z : I × ↥(presentationMap a ⁻¹' outerCollars a)) :
      outerHomFun a (z.1, restrictedPresentation a z.2) =
        shellHomOn a (splitPresentation a z.2, z.1) := by
    rw [← splitPresentation_spec]
    exact outerHomFun_shellPresentation a z.1 (splitPresentation a z.2)
  exact ((continuous_shellHomOn a).comp
    (((continuous_splitPresentation a).comp continuous_snd).prodMk continuous_fst)).congr
    (fun z => (he z).symm)

private theorem outerHomFun_zero (x : outerCollars a) : outerHomFun a (0, x) = x := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl x => rfl
  | inr p =>
    rcases p with ⟨i, p⟩
    let q : Shell (d := d) := ⟨interiorIncl p, (inside_mem_outerCollars a i p).mp hx⟩
    change shellPresentation a (Sum.inr ⟨i, shellHom (0, q)⟩) = _
    rw [shellHom_zero]
    exact Subtype.ext (characteristic_interior a i p)

private theorem outerHomFun_one (x : outerCollars a) :
    outerHomFun a (1, x) = outerInclusion a (outerRetraction a x) := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl x => rfl
  | inr p =>
    rcases p with ⟨i, p⟩
    let q : Shell (d := d) := ⟨interiorIncl p, (inside_mem_outerCollars a i p).mp hx⟩
    apply Subtype.ext
    change characteristic a i (shellHom (1, q)).val =
      old a (a i (radial (1/2) (by norm_num) q))
    rw [shellHom_one, characteristic_boundary]

/-- The neighborhood consisting of the old space and outer collars
deformation retracts onto the old space. -/
def outerCollarsHomotopyEquiv : outerCollars a ≃ₕ X where
  toFun := outerRetraction a
  invFun := outerInclusion a
  left_inv := by
    let H : (ContinuousMap.id (outerCollars a)).Homotopy
        ((outerInclusion a).comp (outerRetraction a)) := {
      toContinuousMap := ⟨outerHomFun a, continuous_outerHomFun a⟩
      map_zero_left := outerHomFun_zero a
      map_one_left := outerHomFun_one a }
    exact ⟨H.symm⟩
  right_inv := by
    convert Homotopic.refl (ContinuousMap.id X) using 1
    ext x
    rfl

/-- The interiors in an attachment retain the topology of a disjoint union. -/
def openCellsHomeomorph : (Σ _ : J, Interior d) ≃ₜ openCells a :=
  (isOpenEmbedding_inside a).isEmbedding.toHomeomorph

/-- The ordinary open annulus in a disk used by the open cover. -/
abbrev OpenAnnulus (d : ℕ) := {p : Interior d // (1/2 : ℝ) < ‖p.val‖}

private def annuliInclusion : (Σ _ : J, OpenAnnulus d) → Space a :=
  (inside a) ∘ Sigma.map id (fun _ => Subtype.val)

private theorem annuliInclusion_isEmbedding : IsEmbedding (annuliInclusion a) := by
  apply (isOpenEmbedding_inside a).isEmbedding.comp
  exact (@isEmbedding_sigmaMap J J (fun _ => OpenAnnulus d) (fun _ => Interior d)
    _ _ id (fun _ => Subtype.val) injective_id).mpr (fun _ => IsEmbedding.subtypeVal)

private theorem range_annuliInclusion :
    range (annuliInclusion a) = outerCollars a ∩ openCells a := by
  ext x
  constructor
  · rintro ⟨⟨i, p⟩, rfl⟩
    exact ⟨(inside_mem_outerCollars a i p.val).mpr p.property, ⟨⟨i, p.val⟩, rfl⟩⟩
  · rintro ⟨hx, ⟨⟨i, p⟩, rfl⟩⟩
    exact ⟨⟨i, ⟨p, (inside_mem_outerCollars a i p).mp hx⟩⟩, rfl⟩

/-- The intersection of the cover is the disjoint union of the annuli. -/
def coverIntersectionHomeomorph :
    (Σ _ : J, OpenAnnulus d) ≃ₜ ↥(outerCollars a ∩ openCells a) :=
  (annuliInclusion_isEmbedding a).toHomeomorph.trans
    (Homeomorph.setCongr (range_annuliInclusion a))

/-- The annulus is the product of the boundary and a radial interval. -/
def openAnnulusHomeomorph (d : ℕ) :
    OpenAnnulus d ≃ₜ Boundary d × Ioo (1/2 : ℝ) 1 := by
  let e := homeomorphUnitSphereProd (Fin d → ℝ)
  have hp (p : OpenAnnulus d) : p.val.val ∈ ({0}ᶜ : Set (Fin d → ℝ)) := by
    show p.val.val ≠ 0
    intro hz
    have h := p.property
    rw [hz, norm_zero] at h
    norm_num at h
  let g : C(OpenAnnulus d, ({0}ᶜ : Set (Fin d → ℝ))) :=
    ⟨fun p => ⟨p.val.val, hp p⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hp⟩
  let f : C(OpenAnnulus d, Boundary d × Ioi (0 : ℝ)) := ⟨fun p => e (g p), e.continuous.comp g.continuous⟩
  have hr (p : OpenAnnulus d) : (f p).2.val ∈ Ioo (1/2 : ℝ) 1 := by
    change (e (g p)).2.val ∈ _
    rw [homeomorphUnitSphereProd_apply_snd_coe]
    change ‖p.val.val‖ ∈ Ioo (1/2 : ℝ) 1
    exact ⟨p.property, by simpa only [mem_ball, dist_zero_right] using p.val.property⟩
  let f' : C(OpenAnnulus d, Boundary d × Ioo (1/2 : ℝ) 1) :=
    ⟨fun p => ((f p).1, ⟨(f p).2.val, hr p⟩), (continuous_fst.comp f.continuous).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp f.continuous)).subtype_mk hr)⟩
  let h : C(Boundary d × Ioo (1/2 : ℝ) 1, Boundary d × Ioi (0 : ℝ)) :=
    ⟨fun q => (q.1, ⟨q.2.val, lt_trans (by norm_num) q.2.property.1⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  let k : C(Boundary d × Ioo (1/2 : ℝ) 1, ({0}ᶜ : Set (Fin d → ℝ))) :=
    ⟨fun q => e.symm (h q), e.symm.continuous.comp h.continuous⟩
  have hn (q : Boundary d × Ioo (1/2 : ℝ) 1) : ‖(k q).val‖ = q.2.val := by
    have hs := q.1.property
    rw [mem_sphere, dist_zero_right] at hs
    change ‖(e.symm (h q)).val‖ = _
    rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul]
    change ‖q.2.val‖ * ‖q.1.val‖ = q.2.val
    rw [hs, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (lt_trans (by norm_num) q.2.property.1)
  have hb (q : Boundary d × Ioo (1/2 : ℝ) 1) : (k q).val ∈ Interior d := by
    rw [mem_ball, dist_zero_right, hn]
    exact q.2.property.2
  have hk (q : Boundary d × Ioo (1/2 : ℝ) 1) :
      (1/2 : ℝ) < ‖(⟨(k q).val, hb q⟩ : Interior d).val‖ := by
    change (1/2 : ℝ) < ‖(k q).val‖
    rw [hn]
    exact q.2.property.1
  let k' : C(Boundary d × Ioo (1/2 : ℝ) 1, OpenAnnulus d) :=
    ⟨fun q => ⟨⟨(k q).val, hb q⟩, hk q⟩,
      ((continuous_subtype_val.comp k.continuous).subtype_mk hb).subtype_mk hk⟩
  refine ⟨⟨f', k', ?_, ?_⟩, f'.continuous, k'.continuous⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    have h₁ : h (f' p) = e (g p) := rfl
    have h₂ : e.symm (h (f' p)) = g p := by rw [h₁, e.symm_apply_apply]
    exact congrArg (fun q : ({0}ᶜ : Set (Fin d → ℝ)) => q.val) h₂
  · intro q
    have h₁ : g (k' q) = e.symm (h q) := rfl
    have h₂ := e.apply_symm_apply (h q)
    apply Prod.ext
    · change (e (g (k' q))).1 = _
      rw [h₁, h₂]
      rfl
    · apply Subtype.ext
      change (e (g (k' q))).2.val = _
      rw [h₁, h₂]
      rfl

/-- On an interior point of a collar, the deformation retract is the
attaching map composed with radial normalization. -/
theorem outerCollarsHomotopyEquiv_apply_annulus (i : J) (p : OpenAnnulus d) :
    outerCollarsHomotopyEquiv a
      ⟨(coverIntersectionHomeomorph a ⟨i, p⟩).val,
        (coverIntersectionHomeomorph a ⟨i, p⟩).property.1⟩ =
      a i (openAnnulusHomeomorph d p).1 := by
  let q : Shell (d := d) := ⟨interiorIncl p.val, p.property⟩
  change a i (radial (1/2) (by norm_num) q) = _
  congr 1
  apply Subtype.ext
  have hp : p.val.val ∈ ({0}ᶜ : Set (Fin d → ℝ)) := by
    show p.val.val ≠ 0
    intro hz
    have h := p.property
    rw [hz, norm_zero] at h
    norm_num at h
  change ‖p.val.val‖⁻¹ • p.val.val =
    ((homeomorphUnitSphereProd (Fin d → ℝ)) ⟨p.val.val, hp⟩).1.val
  rw [homeomorphUnitSphereProd_apply_fst_coe]

end

end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Attachment

open Function Metric Set Topology

universe u v w z

noncomputable section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {J : Type w} {K : Type z} {d : ℕ}
variable (a : J → C(Boundary d, X)) (b : K → C(Boundary d, Y))
variable (f : C(X, Y)) (g : J → K)

private def attachmentMapFun : Space a → Space b
  | .inl x => old b (f x)
  | .inr ⟨j, p⟩ => inside b ⟨g j, p⟩

private theorem attachmentMapFun_characteristic
    (h : ∀ j, f.comp (a j) = b (g j)) (j : J) (p : Disk d) :
    attachmentMapFun a b f g (characteristic a j p) = characteristic b (g j) p := by
  by_cases hp : p.val ∈ Interior d
  · let q : Interior d := ⟨p.val, hp⟩
    change attachmentMapFun a b f g (characteristic a j (interiorIncl q)) =
      characteristic b (g j) (interiorIncl q)
    rw [characteristic_interior, characteristic_interior]
    rfl
  · have hq : p.val ∈ Boundary d := by
      rw [mem_ball] at hp
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp p.property) (le_of_not_gt hp))
    let q : Boundary d := ⟨p.val, hq⟩
    change attachmentMapFun a b f g (characteristic a j (boundaryIncl q)) =
      characteristic b (g j) (boundaryIncl q)
    rw [characteristic_boundary, characteristic_boundary]
    exact congrArg (old b) (DFunLike.congr_fun (h j) q)

/-- A map of the old spaces and a map of cell indices produce a continuous
map of attachments when the boundary maps commute. -/
def attachmentMap (h : ∀ j, f.comp (a j) = b (g j)) : C(Space a, Space b) := by
  refine ⟨attachmentMapFun a b f g, (isQuotientMap_presentationMap a).continuous_iff.mpr ?_⟩
  apply continuous_sum_dom.mpr
  refine ⟨(continuous_old b).comp f.continuous, continuous_sigma fun j => ?_⟩
  exact (continuous_characteristic b (g j)).congr fun p =>
    (attachmentMapFun_characteristic a b f g h j p).symm

@[simp] theorem attachmentMap_old (h : ∀ j, f.comp (a j) = b (g j)) (x : X) :
    attachmentMap a b f g h (old a x) = old b (f x) := rfl

@[simp] theorem attachmentMap_inside (h : ∀ j, f.comp (a j) = b (g j)) (j : J) (p : Interior d) :
    attachmentMap a b f g h (inside a ⟨j, p⟩) = inside b ⟨g j, p⟩ := rfl

@[simp] theorem attachmentMap_characteristic (h : ∀ j, f.comp (a j) = b (g j))
    (j : J) (p : Disk d) :
    attachmentMap a b f g h (characteristic a j p) = characteristic b (g j) p :=
  attachmentMapFun_characteristic a b f g h j p

theorem attachmentMap_mapsTo_outerCollars (h : ∀ j, f.comp (a j) = b (g j)) :
    MapsTo (attachmentMap a b f g h) (outerCollars a) (outerCollars b) := by
  intro x hx
  cases x with
  | inl x =>
    change attachmentMap a b f g h (old a x) ∈ outerCollars b
    rw [attachmentMap_old]
    exact old_mem_outerCollars b (f x)
  | inr p =>
    rcases p with ⟨j, q⟩
    change inside a ⟨j, q⟩ ∈ outerCollars a at hx
    change attachmentMap a b f g h (inside a ⟨j, q⟩) ∈ outerCollars b
    rw [attachmentMap_inside, inside_mem_outerCollars]
    exact (inside_mem_outerCollars a j q).mp hx

theorem attachmentMap_mapsTo_openCells (h : ∀ j, f.comp (a j) = b (g j)) :
    MapsTo (attachmentMap a b f g h) (openCells a) (openCells b) := by
  rintro _ ⟨⟨j, p⟩, rfl⟩
  exact ⟨⟨g j, p⟩, rfl⟩

end
end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Presentation

open Attachment Set Topology

universe u v

noncomputable section

/-- A map of edge labels induces the corresponding map of roses. -/
def roseMap {J : Type u} {K : Type v} (f : J → K) : C(Rose J, Rose K) :=
  attachmentMap (roseAttaching J) (roseAttaching K)
    (ContinuousMap.const _ PUnit.unit) f (fun _ => rfl)

@[simp] theorem roseMap_base {J : Type u} {K : Type v} (f : J → K) :
    roseMap f (base J) = base K := rfl

@[simp] theorem roseMap_generatorPath_apply {J : Type u} {K : Type v} (f : J → K) (j : J)
    (t : unitInterval) : roseMap f (generatorPath j t) = generatorPath (f j) t :=
  attachmentMap_characteristic _ _ _ f _ j (intervalInDisk t)

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open scoped commutatorElement

noncomputable section

private def exponentChain {J : Type*} (w : List (J × Bool)) : J →₀ ℤ :=
  (w.map fun (g, sign) => Finsupp.single g (if sign then 1 else -1)).sum

end

end OMA.Mo157395.Presentation

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial unitInterval

universe u

noncomputable section

private abbrev AbelianLoops (X : TopCat.{u}) (b : X) :=
  Additive (Abelianization (FundamentalGroup X b))

private def spoke {X : TopCat.{u}} [PathConnectedSpace X] (b x : X) : Path b x := by
  classical
  exact if h : x = b then (Path.refl b).cast rfl h else PathConnectedSpace.somePath b x

@[simp] private theorem spoke_base {X : TopCat.{u}} [PathConnectedSpace X] (b : X) :
    spoke b b = Path.refl b := by
  simp only [spoke, dite_true]
  exact Path.ext rfl

private def basedClass {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    {x y : X} (p : Path x y) : FundamentalGroup X b :=
  (Path.Homotopic.Quotient.mk (spoke b x)).trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (spoke b y)).symm)

private def pathLabel {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    {x y : X} (p : Path x y) : AbelianLoops X b :=
  Additive.ofMul (Abelianization.of (basedClass b p))

private theorem pathLabel_trans {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    {x y z : X} (p : Path x y) (q : Path y z) :
    pathLabel b (p.trans q) = pathLabel b q + pathLabel b p := by
  have hc : basedClass b (p.trans q) = basedClass b q * basedClass b p := by
    simp only [basedClass, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (spoke b y)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  change Additive.ofMul (Abelianization.of (basedClass b (p.trans q))) = _
  rw [hc, map_mul]
  rfl

private theorem pathLabel_homotopic {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    pathLabel b p = pathLabel b q := by
  unfold pathLabel basedClass
  rw [Path.Homotopic.Quotient.eq.mpr h]

private theorem pathLabel_eq_of_apply_eq {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    pathLabel b p = pathLabel b q := by
  have hx : x = x' := by simpa using h 0
  have hy : y = y' := by simpa using h 1
  subst x'
  subst y'
  exact congrArg (pathLabel b) (Path.ext (funext h))

private theorem pathLabel_loop {X : TopCat.{u}} [PathConnectedSpace X] (b : X) (p : Path b b) :
    pathLabel b p = Additive.ofMul (Abelianization.of (G := FundamentalGroup X b)
      (Path.Homotopic.Quotient.mk p)) := by
  dsimp only [pathLabel, basedClass]
  simp only [spoke_base, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  rw [show (Path.Homotopic.Quotient.refl b).symm = Path.Homotopic.Quotient.refl b from rfl,
    Path.Homotopic.Quotient.trans_refl]

private def simplexOnePath : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
    (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) where
  toContinuousMap := ⟨_, stdSimplexHomeomorphUnitInterval.symm.continuous⟩
  source' := stdSimplexHomeomorphUnitInterval.injective (by
    rw [Homeomorph.apply_symm_apply]
    exact stdSimplexHomeomorphUnitInterval_zero.symm)
  target' := stdSimplexHomeomorphUnitInterval.injective (by
    rw [Homeomorph.apply_symm_apply]
    exact stdSimplexHomeomorphUnitInterval_one.symm)

private abbrev Sing (X : TopCat.{u}) := TopCat.toSSet.obj X

private def singularEdgePath {X : TopCat.{u}} (e : Sing X _⦋1⦌) :
    Path (X.toSSetObjEquiv _ e (stdSimplex.vertex 0))
         (X.toSSetObjEquiv _ e (stdSimplex.vertex 1)) :=
  simplexOnePath.map (X.toSSetObjEquiv _ e).continuous

private def facePath (i : Fin 3) : Path
    (stdSimplex.vertex (S := ℝ) (i.succAbove 0))
    (stdSimplex.vertex (S := ℝ) (i.succAbove 1)) :=
  (simplexOnePath.map (stdSimplex.continuous_map i.succAbove)).cast
    (stdSimplex.map_vertex i.succAbove 0).symm (stdSimplex.map_vertex i.succAbove 1).symm

private theorem pathLabel_face {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    (s : Sing X _⦋2⦌) (i : Fin 3) :
    pathLabel b (singularEdgePath ((Sing X).δ i s)) =
      pathLabel b ((facePath i).map (X.toSSetObjEquiv _ s).continuous) := by
  apply pathLabel_eq_of_apply_eq
  intro t
  change X.toSSetObjEquiv _ ((Sing X).δ i s) (simplexOnePath t) =
    X.toSSetObjEquiv _ s (stdSimplex.map i.succAbove (simplexOnePath t))
  exact TopCat.toSSetObjEquiv_δ_apply s i _

private theorem pathLabel_triangle {X : TopCat.{u}} [PathConnectedSpace X] (b : X)
    (s : Sing X _⦋2⦌) :
    pathLabel b (singularEdgePath ((Sing X).δ (1 : Fin 3) s)) =
    pathLabel b (singularEdgePath ((Sing X).δ (0 : Fin 3) s)) +
      pathLabel b (singularEdgePath ((Sing X).δ (2 : Fin 3) s)) := by
  simp only [pathLabel_face]
  let f := X.toSSetObjEquiv _ s
  let p : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 3)) (stdSimplex.vertex 1) := facePath 2
  let q : Path (stdSimplex.vertex (S := ℝ) (1 : Fin 3)) (stdSimplex.vertex 2) := facePath 0
  let r : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 3)) (stdSimplex.vertex 2) := facePath 1
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace
      ⟨_, single_mem_stdSimplex ℝ (0 : Fin 3)⟩
  have h := (SimplyConnectedSpace.paths_homotopic r (p.trans q)).map f
  change pathLabel b (r.map f.continuous) =
    pathLabel b (q.map f.continuous) + pathLabel b (p.map f.continuous)
  rw [pathLabel_homotopic b h, Path.map_trans, pathLabel_trans]

private abbrev IntegralCoefficients := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev integralChains (X : TopCat.{u}) := (Sing X).chainComplex IntegralCoefficients

private def coefficientMorphism {M : Type u} [AddCommGroup M] (m : M) :
    IntegralCoefficients ⟶ ModuleCat.of ℤ M :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ M m).comp
    (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap)

private def labelChains {X : TopCat.{u}} [PathConnectedSpace X] (b : X) :
    (integralChains X).X 1 ⟶ ModuleCat.of ℤ (AbelianLoops X b) :=
  Sigma.desc (fun (e : Sing X _⦋1⦌) => coefficientMorphism (pathLabel b (singularEdgePath e)))

@[simp] private theorem ι_labelChains {X : TopCat.{u}} [PathConnectedSpace X]
    (b : X) (e : Sing X _⦋1⦌) :
    (Sing X).ιChainComplex e ≫ labelChains b =
      coefficientMorphism (pathLabel b (singularEdgePath e)) := by
  exact Sigma.ι_desc _ _

private theorem d_labelChains {X : TopCat.{u}} [PathConnectedSpace X] (b : X) :
    (integralChains X).d 2 1 ≫ labelChains b = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_labelChains, comp_zero]
  change (∑ i : Fin 3, (-1 : ℤ) ^ i.val •
    coefficientMorphism (pathLabel b (singularEdgePath ((Sing X).δ i s)))) = 0
  rw [Fin.sum_univ_three]
  rw [pathLabel_triangle]
  apply ModuleCat.hom_ext
  ext x
  simp [coefficientMorphism, smul_add]

private def singularLoop {X : TopCat.{u}} {b : X} (p : Path b b) : Sing X _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm (TopCat.pathEquiv.symm p).hom

private theorem singularLoop_isCycle {X : TopCat.{u}} {b : X} (p : Path b b) :
    (Sing X).ιChainComplex (singularLoop p) ≫ (integralChains X).d 1 0 = 0 := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, singularLoop]

private theorem pathLabel_singularLoop {X : TopCat.{u}} [PathConnectedSpace X]
    {b : X} (p : Path b b) : pathLabel b (singularEdgePath (singularLoop p)) = pathLabel b p := by
  apply pathLabel_eq_of_apply_eq
  intro t
  change X.toSSetObjEquiv _ (singularLoop p) (stdSimplexHomeomorphUnitInterval.symm t) = p t
  have he : X.toSSetObjEquiv _ (singularLoop p) =
      (TopCat.pathEquiv.symm p).hom.hom.comp (toContinuousMap TopCat.stdSimplexHomeomorphI) := by
    simp only [singularLoop, TopCat.toSSetObj₁Equiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [he]
  change p (stdSimplexHomeomorphUnitInterval
    (stdSimplexHomeomorphUnitInterval.symm t)) = p t
  rw [Homeomorph.apply_symm_apply]

/-- For a path-connected space with vanishing integral first homology, the
fundamental group at every basepoint is perfect. -/
theorem fundamentalGroup_isPerfect_of_integralHomologyOne_isZero
    (X : TopCat.{u}) [PathConnectedSpace X] (b : X)
    (h₁ : IsZero ((OMA.S_mo_157395.integralHomology 1).obj X)) :
    Group.IsPerfect (FundamentalGroup X b) := by
  let K := integralChains X
  let S := K.sc' 2 1 0
  let L : S.X₂ ⟶ ModuleCat.of ℤ (AbelianLoops X b) := labelChains b
  have hk : S.toCycles ≫ (S.iCycles ≫ L) = 0 := by
    rw [← Category.assoc, S.toCycles_i]
    exact d_labelChains b
  let f := S.descHomology (S.iCycles ≫ L) hk
  let e := K.isoSc' 2 1 0
    (ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
  have hz₁ : IsZero S.homology := h₁.of_iso (ShortComplex.homologyMapIso e).symm
  have hf : f = 0 := hz₁.eq_of_src _ _
  have h₀ : S.iCycles ≫ L = 0 := by
    rw [← S.π_descHomology _ hk]
    change S.homologyπ ≫ f = 0
    rw [hf, comp_zero]
  apply Group.isPerfect_def.mpr
  apply top_unique
  intro g _
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let j : IntegralCoefficients ⟶ S.X₂ := (Sing X).ιChainComplex (singularLoop p)
  have hp : j ≫ S.g = 0 := singularLoop_isCycle p
  have hLoop : j ≫ L = 0 := by
    rw [← S.liftCycles_i j hp, Category.assoc, h₀, comp_zero]
  change (Sing X).ιChainComplex (singularLoop p) ≫ labelChains b = 0 at hLoop
  rw [ι_labelChains, pathLabel_singularLoop, pathLabel_loop] at hLoop
  have h := congrArg (fun f : IntegralCoefficients ⟶ ModuleCat.of ℤ (AbelianLoops X b) =>
    f.hom (ULift.up 1)) hLoop
  rw [← Abelianization.ker_of]
  apply MonoidHom.mem_ker.mpr
  simpa [coefficientMorphism] using h

end

end OMA.Mo157395

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open scoped Simplicial unitInterval

universe u

noncomputable section

/-- The singular edge parameterized by a path. -/
def singularPath {X : TopCat.{u}} {x y : X} (p : Path x y) : Sing X _⦋1⦌ :=
  (X.toSSetObjEquiv (.op ⦋1⦌)).symm
    ⟨fun v => p (stdSimplexHomeomorphUnitInterval v),
      p.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩

@[simp] theorem singularPath_apply {X : TopCat.{u}} {x y : X} (p : Path x y)
    (v : stdSimplex ℝ (Fin 2)) :
    X.toSSetObjEquiv _ (singularPath p) v = p (stdSimplexHomeomorphUnitInterval v) := by
  simp only [singularPath, Equiv.apply_symm_apply]
  rfl

private def concatenationParameter (v : stdSimplex ℝ (Fin 3)) : I :=
  ⟨v.val 1 / 2 + v.val 2, by
    have h0 := v.property.1 0
    have h1 := v.property.1 1
    have h2 := v.property.1 2
    have hsum : v.val 0 + v.val 1 + v.val 2 = 1 := by
      simpa only [Fin.sum_univ_three] using v.property.2
    exact ⟨by linarith, by linarith⟩⟩

private theorem continuous_concatenationParameter : Continuous concatenationParameter := by
  apply Continuous.subtype_mk
  exact (((continuous_apply 1).comp continuous_subtype_val).div_const _).add
    ((continuous_apply 2).comp continuous_subtype_val)

/-- A singular triangle with edges the two paths and their concatenation. -/
def concatenationTriangle {X : TopCat.{u}} {x y z : X} (p : Path x y) (q : Path y z) :
    Sing X _⦋2⦌ :=
  (X.toSSetObjEquiv (.op ⦋2⦌)).symm
    ⟨fun v => (p.trans q) (concatenationParameter v),
      (p.trans q).continuous.comp continuous_concatenationParameter⟩

private theorem concatenationParameter_face_zero (v : stdSimplex ℝ (Fin 2)) :
    (concatenationParameter (stdSimplex.map (0 : Fin 3).succAbove v) : ℝ) =
      (1 + (stdSimplexHomeomorphUnitInterval v : ℝ)) / 2 := by
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin 3).succAbove v.val 1 / 2 +
    FunOnFinite.linearMap ℝ ℝ (0 : Fin 3).succAbove v.val 2 = _
  have e0 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have e1 : (0 : Fin 3).succAbove 1 = 2 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two, e0, e1]
  norm_num
  change (v.val 0 + 0) / 2 + (0 + v.val 1) = (1 + v.val 1) / 2
  have hv : v.val 0 + v.val 1 = 1 := by simpa only [Fin.sum_univ_two] using v.property.2
  linarith

private theorem concatenationParameter_face_one (v : stdSimplex ℝ (Fin 2)) :
    concatenationParameter (stdSimplex.map (1 : Fin 3).succAbove v) =
      stdSimplexHomeomorphUnitInterval v := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (1 : Fin 3).succAbove v.val 1 / 2 +
    FunOnFinite.linearMap ℝ ℝ (1 : Fin 3).succAbove v.val 2 = _
  have e0 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have e1 : (1 : Fin 3).succAbove 1 = 2 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two, e0, e1]
  norm_num [Fin.ext_iff]

private theorem concatenationParameter_face_two (v : stdSimplex ℝ (Fin 2)) :
    (concatenationParameter (stdSimplex.map (2 : Fin 3).succAbove v) : ℝ) =
      (stdSimplexHomeomorphUnitInterval v : ℝ) / 2 := by
  change FunOnFinite.linearMap ℝ ℝ (2 : Fin 3).succAbove v.val 1 / 2 +
    FunOnFinite.linearMap ℝ ℝ (2 : Fin 3).succAbove v.val 2 = _
  have e0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have e1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two, e0, e1]
  norm_num [Fin.ext_iff]

@[simp] theorem concatenationTriangle_face_zero {X : TopCat.{u}} {x y z : X}
    (p : Path x y) (q : Path y z) :
    (Sing X).δ (0 : Fin 3) (concatenationTriangle p q) = singularPath q := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [concatenationTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk, Path.trans_apply]
  split_ifs with h
  · have ht := concatenationParameter_face_zero v
    have hv := (stdSimplexHomeomorphUnitInterval v).property.1
    have h0 : stdSimplexHomeomorphUnitInterval v = 0 := by
      apply Subtype.ext
      change (_ : ℝ) = 0
      linarith
    calc
      _ = p 1 := by
        apply congrArg p
        apply Subtype.ext
        have h0' := congrArg (fun t : I => t.val) h0
        change 2 * (concatenationParameter (stdSimplex.map (0 : Fin 3).succAbove v) : ℝ) = 1
        linarith
      _ = _ := by rw [h0, Path.target, Path.source]
  · apply congrArg q
    apply Subtype.ext
    change 2 * (concatenationParameter (stdSimplex.map (0 : Fin 3).succAbove v) : ℝ) - 1 =
      (stdSimplexHomeomorphUnitInterval v : ℝ)
    rw [concatenationParameter_face_zero]
    ring

@[simp] theorem concatenationTriangle_face_one {X : TopCat.{u}} {x y z : X}
    (p : Path x y) (q : Path y z) :
    (Sing X).δ (1 : Fin 3) (concatenationTriangle p q) = singularPath (p.trans q) := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [concatenationTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
  exact congrArg (p.trans q) (concatenationParameter_face_one v)

@[simp] theorem concatenationTriangle_face_two {X : TopCat.{u}} {x y z : X}
    (p : Path x y) (q : Path y z) :
    (Sing X).δ (2 : Fin 3) (concatenationTriangle p q) = singularPath p := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [concatenationTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
  rw [Path.trans_apply, dif_pos (by
    rw [concatenationParameter_face_two]
    linarith [(stdSimplexHomeomorphUnitInterval v).property.2])]
  apply congrArg p
  apply Subtype.ext
  change 2 * (concatenationParameter (stdSimplex.map (2 : Fin 3).succAbove v) : ℝ) =
    (stdSimplexHomeomorphUnitInterval v : ℝ)
  rw [concatenationParameter_face_two]
  ring

private theorem singularPath_eq_singularLoop {X : TopCat.{u}} {b : X} (p : Path b b) :
    singularPath p = singularLoop p := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [singularPath_apply]
  change p (stdSimplexHomeomorphUnitInterval v) =
    X.toSSetObjEquiv _ (singularLoop p) v
  have he : X.toSSetObjEquiv _ (singularLoop p) =
      (TopCat.pathEquiv.symm p).hom.hom.comp (toContinuousMap TopCat.stdSimplexHomeomorphI) := by
    simp only [singularLoop, TopCat.toSSetObj₁Equiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [he]
  rfl

private def loopCycle {X : TopCat.{u}} {b : X} (p : Path b b) :
    IntegralCoefficients ⟶ (integralChains X).cycles 1 :=
  (integralChains X).liftCycles ((Sing X).ιChainComplex (singularPath p)) 0 (by simp)
    (by rw [singularPath_eq_singularLoop]; exact singularLoop_isCycle p)

/-- The integral homology class of a based loop, as a map from the coefficients. -/
def loopHomologyClass {X : TopCat.{u}} {b : X} (p : Path b b) :
    IntegralCoefficients ⟶ (OMA.S_mo_157395.integralHomology 1).obj X :=
  loopCycle p ≫ (integralChains X).homologyπ 1

theorem loopHomologyClass_triangle {X : TopCat.{u}} {b : X} (s : Sing X _⦋2⦌)
    (p q r : Path b b) (h₀ : (Sing X).δ (0 : Fin 3) s = singularPath q)
    (h₁ : (Sing X).δ (1 : Fin 3) s = singularPath r)
    (h₂ : (Sing X).δ (2 : Fin 3) s = singularPath p) :
    loopHomologyClass r = loopHomologyClass p + loopHomologyClass q := by
  let K := integralChains X
  have hb : (Sing X).ιChainComplex s ≫ K.toCycles 2 1 =
      loopCycle q - loopCycle r + loopCycle p := by
    apply (cancel_mono (K.iCycles 1)).mp
    rw [Category.assoc, HomologicalComplex.toCycles_i]
    simp only [Preadditive.add_comp, Preadditive.sub_comp]
    change (Sing X).ιChainComplex s ≫ K.d 2 1 = _
    rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp [loopCycle, K, h₀, h₁, h₂, sub_eq_add_neg]
  have h := congrArg (fun f => f ≫ K.homologyπ 1) hb
  have h' : 0 = loopHomologyClass q - loopHomologyClass r + loopHomologyClass p := by
    change (0 : IntegralCoefficients ⟶ K.homology 1) =
      loopCycle q ≫ K.homologyπ 1 - loopCycle r ≫ K.homologyπ 1 +
      loopCycle p ≫ K.homologyπ 1
    simpa only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero,
      Preadditive.add_comp, Preadditive.sub_comp] using h
  have h'' : loopHomologyClass p + loopHomologyClass q - loopHomologyClass r = 0 := by
    calc
      _ = loopHomologyClass q - loopHomologyClass r + loopHomologyClass p := by abel
      _ = 0 := h'.symm
  exact (sub_eq_zero.mp h'').symm

theorem loopHomologyClass_trans {X : TopCat.{u}} {b : X} (p q : Path b b) :
    loopHomologyClass (p.trans q) = loopHomologyClass p + loopHomologyClass q :=
  loopHomologyClass_triangle (concatenationTriangle p q) p q (p.trans q)
    (concatenationTriangle_face_zero p q) (concatenationTriangle_face_one p q)
    (concatenationTriangle_face_two p q)

@[simp] theorem singularPath_map {X Y : TopCat.{u}} (f : X ⟶ Y) {x y : X} (p : Path x y) :
    (TopCat.toSSet.map f).app (.op ⦋1⦌) (singularPath p) =
      singularPath (p.map f.hom.continuous) := by
  apply (Y.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  change f (X.toSSetObjEquiv _ (singularPath p) v) = _
  rw [singularPath_apply, singularPath_apply]
  rfl

theorem loopHomologyClass_map {X Y : TopCat.{u}} (f : X ⟶ Y) {b : X} (p : Path b b) :
    loopHomologyClass p ≫ (OMA.S_mo_157395.integralHomology 1).map f =
      loopHomologyClass (p.map f.hom.continuous) := by
  let K := integralChains X
  let L := integralChains Y
  let F := SSet.chainComplexMap (TopCat.toSSet.map f) IntegralCoefficients
  change (loopCycle p ≫ K.homologyπ 1) ≫ HomologicalComplex.homologyMap F 1 =
    loopCycle (p.map f.hom.continuous) ≫ L.homologyπ 1
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  congr 1
  apply (cancel_mono (L.iCycles 1)).mp
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
  change (loopCycle p ≫ K.iCycles 1) ≫ F.f 1 =
    loopCycle (p.map f.hom.continuous) ≫ L.iCycles 1
  simp only [K, L, loopCycle, HomologicalComplex.liftCycles_i, F,
    SSet.ι_chainComplexMap_f, singularPath_map]

private def reversalParameter (v : stdSimplex ℝ (Fin 3)) : I :=
  ⟨v.val 1, by
    have h0 := v.property.1 0
    have h1 := v.property.1 1
    have h2 := v.property.1 2
    have hsum : v.val 0 + v.val 1 + v.val 2 = 1 := by
      simpa only [Fin.sum_univ_three] using v.property.2
    exact ⟨h1, by linarith⟩⟩

private def reversalTriangle {X : TopCat.{u}} {b : X} (p : Path b b) : Sing X _⦋2⦌ :=
  (X.toSSetObjEquiv (.op ⦋2⦌)).symm
    ⟨fun v => p (reversalParameter v), p.continuous.comp
      (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩

private theorem reversalParameter_face_zero (v : stdSimplex ℝ (Fin 2)) :
    reversalParameter (stdSimplex.map (0 : Fin 3).succAbove v) =
      unitInterval.symm (stdSimplexHomeomorphUnitInterval v) := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin 3).succAbove v.val 1 = 1 - v.val 1
  have e0 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have e1 : (0 : Fin 3).succAbove 1 = 2 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two, e0, e1]
  norm_num [Fin.ext_iff]
  have hv : v.val 0 + v.val 1 = 1 := by simpa only [Fin.sum_univ_two] using v.property.2
  linarith

private theorem reversalParameter_face_one (v : stdSimplex ℝ (Fin 2)) :
    reversalParameter (stdSimplex.map (1 : Fin 3).succAbove v) = 0 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (1 : Fin 3).succAbove v.val 1 = 0
  have e0 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have e1 : (1 : Fin 3).succAbove 1 = 2 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two, e0, e1]
  norm_num [Fin.ext_iff]

private theorem reversalParameter_face_two (v : stdSimplex ℝ (Fin 2)) :
    reversalParameter (stdSimplex.map (2 : Fin 3).succAbove v) =
      stdSimplexHomeomorphUnitInterval v := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (2 : Fin 3).succAbove v.val 1 = v.val 1
  have e0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have e1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two, e0, e1]
  norm_num [Fin.ext_iff]

private theorem reversalTriangle_face_zero {X : TopCat.{u}} {b : X} (p : Path b b) :
    (Sing X).δ (0 : Fin 3) (reversalTriangle p) = singularPath p.symm := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [reversalTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk, Path.symm_apply]
  exact congrArg p (reversalParameter_face_zero v)

private theorem reversalTriangle_face_one {X : TopCat.{u}} {b : X} (p : Path b b) :
    (Sing X).δ (1 : Fin 3) (reversalTriangle p) = singularPath (Path.refl b) := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [reversalTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk, Path.refl_apply]
  exact (congrArg p (reversalParameter_face_one v)).trans p.source

private theorem reversalTriangle_face_two {X : TopCat.{u}} {b : X} (p : Path b b) :
    (Sing X).δ (2 : Fin 3) (reversalTriangle p) = singularPath p := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro v
  rw [TopCat.toSSetObjEquiv_δ_apply, singularPath_apply]
  simp only [reversalTriangle, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
  exact congrArg p (reversalParameter_face_two v)

private theorem loopHomologyClass_reversal {X : TopCat.{u}} {b : X} (p : Path b b) :
    loopHomologyClass (Path.refl b) = loopHomologyClass p + loopHomologyClass p.symm :=
  loopHomologyClass_triangle (reversalTriangle p) p p.symm (Path.refl b)
    (reversalTriangle_face_zero p) (reversalTriangle_face_one p) (reversalTriangle_face_two p)

@[simp] theorem loopHomologyClass_refl {X : TopCat.{u}} (b : X) :
    loopHomologyClass (Path.refl b) = 0 := by
  have h := loopHomologyClass_reversal (Path.refl b)
  have hs : (Path.refl b).symm = Path.refl b := Path.ext rfl
  rw [hs] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem loopHomologyClass_symm {X : TopCat.{u}} {b : X} (p : Path b b) :
    loopHomologyClass p.symm = -loopHomologyClass p := by
  have h := loopHomologyClass_reversal p
  rw [loopHomologyClass_refl] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem labelChains_boundary {X : TopCat.{u}} [PathConnectedSpace X]
    (b : X) :
    (integralChains X).toCycles 2 1 ≫
      ((integralChains X).iCycles 1 ≫ labelChains b) = 0 := by
  rw [← Category.assoc, HomologicalComplex.toCycles_i]
  exact d_labelChains b

/-- The path labels descend from singular cycles to first homology. -/
def homologyOneToAbelianLoops {X : TopCat.{u}} [PathConnectedSpace X] (b : X) :
    (OMA.S_mo_157395.integralHomology 1).obj X ⟶ ModuleCat.of ℤ (AbelianLoops X b) :=
  ((integralChains X).homologyIsCokernel (i := 2) (j := 1) (by simp)).desc
    (CokernelCofork.ofπ _ (labelChains_boundary b))

theorem loopHomologyClass_label {X : TopCat.{u}} [PathConnectedSpace X] {b : X} (p : Path b b) :
    loopHomologyClass p ≫ homologyOneToAbelianLoops b =
      coefficientMorphism (Additive.ofMul (Abelianization.of
        (G := FundamentalGroup X b) (Path.Homotopic.Quotient.mk p))) := by
  let K := integralChains X
  let q : K.homology 1 ⟶ ModuleCat.of ℤ (AbelianLoops X b) := homologyOneToAbelianLoops b
  let hK := K.homologyIsCokernel (i := 2) (j := 1) (by simp)
  have hq : K.homologyπ 1 ≫ q = K.iCycles 1 ≫ labelChains b :=
    hK.fac (CokernelCofork.ofπ _ (labelChains_boundary b)) WalkingParallelPair.one
  change (loopCycle p ≫ K.homologyπ 1) ≫ q = _
  rw [Category.assoc, hq, ← Category.assoc]
  change ((integralChains X).liftCycles _ 0 _ _) ≫ (integralChains X).iCycles 1 ≫ labelChains b = _
  rw [← Category.assoc, HomologicalComplex.liftCycles_i, singularPath_eq_singularLoop,
    ι_labelChains, pathLabel_singularLoop, pathLabel_loop]

end
end OMA.Mo157395

-- Adapted from OpenAI Math, licensed under Apache-2.0.
-- Sources and the original license are at https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6.
-- This port uses the finite standard simplex and category API of the
-- Mathlib revision pinned by Left to Solve.

open scoped BigOperators

namespace stdSimplex

@[simp] theorem weights_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x.val i := x.2.1 i

@[simp] theorem total_of_fintype {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) :
    ∑ i, x.val i = 1 := x.2.2

noncomputable abbrev single {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (x : X) : stdSimplex R X := vertex (S := R) x

@[simp] theorem weights_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (single (R := ℝ) x).val = Pi.single x 1 := rfl

theorem map_single {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (f : X → Y) : map f (single (R := ℝ) x) = single (R := ℝ) (f x) := map_vertex f x

@[simp] theorem weights_barycenter_apply {M : Type*} [Fintype M] [Nonempty M] (i : M) :
    (barycenter : stdSimplex ℝ M).val i = (Fintype.card M : ℝ)⁻¹ := rfl

end stdSimplex

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/Geometry/ComplexBundle/Sections.lean

namespace OAI

noncomputable section

/-! Gluing, homotopy, and operations on vector bundle sections. -/

section
open Bundle Topology
namespace Kaplansky

section
variable {B V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace V E)]
  [FiberBundle V E] [VectorBundle ℂ V E]

/-- Addition over a varying base, with the actual total-space topology. -/
theorem continuous_bundle_add_over {X : Type*} [TopologicalSpace X]
    (b : X → B) (hb : Continuous b) (v w : ∀ x, E (b x))
    (hv : Continuous (fun x => TotalSpace.mk' V (b x) (v x)))
    (hw : Continuous (fun x => TotalSpace.mk' V (b x) (w x))) :
    Continuous (fun x => TotalSpace.mk' V (b x) (v x + w x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, ?_⟩
  have hv' := (FiberBundle.continuousAt_totalSpace V _ (x₀ := x)).mp hv.continuousAt |>.2
  have hw' := (FiberBundle.continuousAt_totalSpace V _ (x₀ := x)).mp hw.continuousAt |>.2
  apply (hv'.add hw').congr_of_eventuallyEq
  let e := trivializationAt V E (b x)
  have hn := hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E (b x)))
  filter_upwards [hn] with y hy
  exact (e.linear ℂ hy).map_add (v y) (w y)

/-- Scalar multiplication over a varying base. -/
theorem continuous_bundle_smul_over {X : Type*} [TopologicalSpace X]
    (b : X → B) (hb : Continuous b) (c : X → ℂ) (hc : Continuous c)
    (v : ∀ x, E (b x))
    (hv : Continuous (fun x => TotalSpace.mk' V (b x) (v x))) :
    Continuous (fun x => TotalSpace.mk' V (b x) (c x • v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, ?_⟩
  have hv' := (FiberBundle.continuousAt_totalSpace V _ (x₀ := x)).mp hv.continuousAt |>.2
  apply (hc.continuousAt.smul hv').congr_of_eventuallyEq
  let e := trivializationAt V E (b x)
  have hn := hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E (b x)))
  filter_upwards [hn] with y hy
  exact (e.linear ℂ hy).map_smul (c y) (v y)

/-- The genuine global affine homotopy of two continuous bundle sections.
It permits intermediate degenerate zeros. -/
def bundleSectionHomotopy (s t : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' V b (t b))) :
    ContinuousMap.Homotopy ⟨_, hs⟩ ⟨_, ht⟩ where
  toFun z := ⟨z.2, (1 - (z.1.val : ℂ)) • s z.2 + (z.1.val : ℂ) • t z.2⟩
  continuous_toFun := by
    apply continuous_bundle_add_over Prod.snd continuous_snd
    · apply continuous_bundle_smul_over Prod.snd continuous_snd
      · exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
      · exact hs.comp continuous_snd
    · apply continuous_bundle_smul_over Prod.snd continuous_snd
      · exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      · exact ht.comp continuous_snd
  map_zero_left b := by simp
  map_one_left b := by simp

/-- The map of a section into the one-point compactification of its actual total space. -/
def compactifiedSection (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) :
    C(B, OnePoint (TotalSpace V E)) :=
  ⟨fun b => (TotalSpace.mk' V b (s b) : OnePoint (TotalSpace V E)),
    OnePoint.continuous_coe.comp hs⟩

/-- Global section independence at the level of homotopy, without a
regularity or finiteness assumption on any intermediate zero set. -/
def compactifiedSectionHomotopy (s t : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' V b (t b))) :
    ContinuousMap.Homotopy (compactifiedSection s hs) (compactifiedSection t ht) :=
  (ContinuousMap.Homotopy.refl ⟨_, OnePoint.continuous_coe⟩).comp
    (bundleSectionHomotopy s t hs ht)

end

variable {𝕜 Y F I : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Gluing compatible local coordinate functions produces a continuous
section of the ordinary, potentially nontrivial vector bundle. -/
theorem glue_core_section (H : VectorBundleCore 𝕜 Y F I)
    (L : I → Y → F) (hL : ∀ a, ContinuousOn (L a) (H.baseSet a))
    (hcompat : ∀ a b y, y ∈ H.baseSet a → y ∈ H.baseSet b →
      H.coordChange a b y (L a y) = L b y) :
    ∃ s : ∀ y, H.Fiber y,
      Continuous (fun y => TotalSpace.mk' F y (s y)) ∧
      ∀ a y, y ∈ H.baseSet a → (H.localTriv a ⟨y,s y⟩).2 = L a y := by
  let s : ∀ y, H.Fiber y := fun y => L (H.indexAt y) y
  have he (a : I) (y : Y) (hy : y ∈ H.baseSet a) :
      (H.localTriv a ⟨y,s y⟩).2 = L a y :=
    hcompat (H.indexAt y) a y (H.mem_baseSet_at y) hy
  refine ⟨s, ?_, he⟩
  rw [continuous_iff_continuousAt]
  intro y
  rw [FiberBundle.continuousAt_section]
  have hn := (H.isOpen_baseSet (H.indexAt y)).mem_nhds (H.mem_baseSet_at y)
  have hc := (hL (H.indexAt y) y (H.mem_baseSet_at y)).continuousAt hn
  apply hc.congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  exact he (H.indexAt y) z hz

end Kaplansky

end

open Bundle Topology
namespace Kaplansky
variable {𝕜 Y V : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace Y]
variable [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module 𝕜 (E y)]
variable [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace V E)]
variable [FiberBundle V E] [VectorBundle 𝕜 V E]

include 𝕜 in
/-- Finite sums of continuous local sections in an ordinary vector bundle. -/
theorem continuousOn_bundle_sum {ι : Type*} (u : Finset ι) (v : ι → ∀ y, E y) {s : Set Y}
    (hv : ∀ i ∈ u, ContinuousOn (fun y => TotalSpace.mk' V y (v i y)) s) :
    ContinuousOn (fun y => TotalSpace.mk' V y (∑ i ∈ u, v i y)) s := by
  intro y hy
  rw [FiberBundle.continuousWithinAt_section]
  have hc : ContinuousWithinAt
      (fun z => ∑ i ∈ u, ((trivializationAt V E y) ⟨z,v i z⟩).2) s y :=
    tendsto_finsetSum u (fun i hi =>
    ((FiberBundle.continuousWithinAt_section V).mp (hv i hi y hy)))
  apply hc.congr_of_eventuallyEq
  ·
    have hn := (trivializationAt V E y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt V E y)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hn] with z hz
    exact (map_sum (((trivializationAt V E y).linear 𝕜 hz).mk' _) (fun i => v i z) u)
  · exact map_sum (((trivializationAt V E y).linear 𝕜 (mem_baseSet_trivializationAt V E y)).mk' _) (fun i => v i y) u

/-- Scalar multiplication of continuous local sections. -/
theorem continuousOn_bundle_smul (f : Y → 𝕜) (v : ∀ y, E y) {s : Set Y}
    (hf : ContinuousOn f s) (hv : ContinuousOn (fun y => TotalSpace.mk' V y (v y)) s) :
    ContinuousOn (fun y => TotalSpace.mk' V y (f y • v y)) s := by
  intro y hy
  rw [FiberBundle.continuousWithinAt_section]
  have hc := (hf y hy).smul ((FiberBundle.continuousWithinAt_section V).mp (hv y hy))
  apply hc.congr_of_eventuallyEq
  ·
    have hn := (trivializationAt V E y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt V E y)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hn] with z hz
    exact (((trivializationAt V E y).linear 𝕜 hz).map_smul (f z) (v z))
  · exact ((trivializationAt V E y).linear 𝕜 (mem_baseSet_trivializationAt V E y)).map_smul (f y) (v y)

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Sections.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Section classes in one-point compactifications and their naturality. -/

section
open Bundle Topology Filter Set OnePoint

/-- A continuous real-valued measurement tending to infinity forces escape
from every closed compact set. Properness of the measurement is not needed. -/
theorem tendsto_onePoint_of_measure {X Z : Type*} [TopologicalSpace Z]
    {l : Filter X} {f : X → Z} (q : Z → ℝ) (hq : Continuous q)
    (h : Tendsto (fun x => q (f x)) l atTop) :
    Tendsto (fun x => (f x : OnePoint Z)) l (𝓝 ∞) := by
  apply OnePoint.tendsto_coe_infty.comp
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  intro S hS
  obtain ⟨r, hr⟩ := hS.2.bddAbove_image hq.continuousOn
  filter_upwards [h.eventually_gt_atTop r] with x hx
  exact fun hmem => (not_lt_of_ge (hr (mem_image_of_mem q hmem))) hx

variable {B V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℂ V E]

/-- Push a nowhere-zero section out along each fiber, ending at infinity. -/
def sectionToInfinity (s : ∀ b, E b) (z : unitInterval × B) :
    OnePoint (TotalSpace V E) :=
  if z.1 = 1 then ∞ else
    (TotalSpace.mk' V z.2 ((((1 - z.1.val)⁻¹ : ℝ) : ℂ) • s z.2) : OnePoint (TotalSpace V E))

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [FiberBundle V E] [VectorBundle ℂ V E] in
theorem sectionToInfinity_continuousAt_end (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (hnorm : Continuous (fun z : TotalSpace V E => ‖z.2‖))
    (hne : ∀ b, s b ≠ 0) (b : B) :
    ContinuousAt (sectionToInfinity (V := V) s) (1, b) := by
  classical
  have hsmall : Tendsto (fun z : unitInterval × B => 1 - z.1.val)
      (𝓝[{z | z.1 ≠ 1}] (1, b)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [ContinuousWithinAt] using (show Continuous (fun z : unitInterval × B => 1 - z.1.val) from continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt (x := (1,b)) |>.continuousWithinAt (s := {z : unitInterval × B | z.1 ≠ 1})
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : z.1.val < 1 := lt_of_le_of_ne z.1.property.2 (fun h => hz (Subtype.ext h))
      exact sub_pos.mpr hlt
  have hnorms : Tendsto (fun z : unitInterval × B => ‖s z.2‖)
      (𝓝[{z | z.1 ≠ 1}] (1, b)) (𝓝 ‖s b‖) :=
    ((hnorm.comp hs).comp continuous_snd).continuousAt.continuousWithinAt
  have hlarge := (tendsto_inv_nhdsGT_zero.comp hsmall).atTop_mul_pos
    (norm_pos_iff.mpr (hne b)) hnorms
  have hescape : Tendsto (fun z : unitInterval × B =>
      (TotalSpace.mk' V z.2 ((((1 - z.1.val)⁻¹ : ℝ) : ℂ) • s z.2) : OnePoint (TotalSpace V E)))
      (𝓝[{z | z.1 ≠ 1}] (1, b)) (𝓝 ∞) := by
    apply tendsto_onePoint_of_measure (fun z : TotalSpace V E => ‖z.2‖) hnorm
    convert hlarge using 1
    ext z
    simp only [Function.comp_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr z.1.property.2))]
  rw [ContinuousAt, show sectionToInfinity (V := V) s (1,b) = ∞ by simp [sectionToInfinity]]
  rw [← nhdsWithin_univ]
  apply Filter.Tendsto.piecewise_nhdsWithin (t := {z : unitInterval × B | z.1 = 1})
  · exact tendsto_const_nhds
  · rw [univ_inter, show {z : unitInterval × B | z.1 = 1}ᶜ = {z | z.1 ≠ 1} from rfl]
    exact hescape

theorem continuous_sectionToInfinity (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (hnorm : Continuous (fun z : TotalSpace V E => ‖z.2‖))
    (hne : ∀ b, s b ≠ 0) : Continuous (sectionToInfinity (V := V) s) := by
  classical
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,b⟩
  by_cases ht : t = 1
  · subst t
    exact sectionToInfinity_continuousAt_end s hs hnorm hne b
  · have hscalar : ContinuousAt (fun z : unitInterval × B => (((1 - z.1.val)⁻¹ : ℝ) : ℂ)) (t,b) := by
      apply Complex.continuous_ofReal.continuousAt.comp
      apply ContinuousAt.inv₀
      · exact continuous_const.continuousAt.sub (continuous_subtype_val.comp continuous_fst).continuousAt
      · exact sub_ne_zero.mpr (fun h => ht (Subtype.ext h.symm))
    have hv : ContinuousAt (fun z : unitInterval × B =>
        TotalSpace.mk' V z.2 ((((1 - z.1.val)⁻¹ : ℝ) : ℂ) • s z.2)) (t,b) := by
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuous_snd.continuousAt, ?_⟩
      have hc := (FiberBundle.continuousAt_totalSpace V _ (x₀ := (t,b))).mp
        (hs.comp continuous_snd).continuousAt |>.2
      apply (hscalar.smul hc).congr_of_eventuallyEq
      let e := trivializationAt V E b
      have hn := continuous_snd.continuousAt (x := (t,b)) (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E b))
      filter_upwards [hn] with z hz
      exact (e.linear ℂ hz).map_smul _ _
    apply (OnePoint.continuous_coe.continuousAt.comp hv).congr_of_eventuallyEq
    have hn : ∀ᶠ z : unitInterval × B in 𝓝 (t,b), z.1 ≠ 1 :=
      continuous_fst.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds ht)
    filter_upwards [hn] with z hz
    exact if_neg hz

/-- A nowhere-zero section is null-homotopic in the one-point total space.
Continuity at infinity is proved from the actual continuous fiber norm. -/
def compactifiedSectionNullHomotopy (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (hnorm : Continuous (fun z : TotalSpace V E => ‖z.2‖))
    (hne : ∀ b, s b ≠ 0) :
    ContinuousMap.Homotopy (compactifiedSection s hs) (ContinuousMap.const B ∞) where
  toFun := sectionToInfinity s
  continuous_toFun := continuous_sectionToInfinity s hs hnorm hne
  map_zero_left b := by simp [sectionToInfinity, compactifiedSection]
  map_one_left b := by simp [sectionToInfinity]

end

section
open Bundle Topology CategoryTheory AlgebraicTopology OnePoint

/-- Ordinary singular homology with integer coefficients. -/
def integralSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem integralSingularHomology_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (integralSingularHomology n).map f = (integralSingularHomology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

/-- A constant map induces zero in every positive homological degree. -/
theorem integralSingularHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    (integralSingularHomology n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : (integralSingularHomology n).map f = 0 := hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]

variable {B V : Type} [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : B → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℂ V E]

/-- The section-induced map into the homology of the one-point total space.
This is an actual singular homology morphism, not a postulated characteristic class. -/
def sectionHomologyMap (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of B) ⟶
      (integralSingularHomology n).obj (TopCat.of (OnePoint (TotalSpace V E))) :=
  (integralSingularHomology n).map (TopCat.ofHom (compactifiedSection s hs))

/-- Every pair of continuous sections induces the same integral homology map,
even if their zero sets have different dimensions or contain degenerate zeros. -/
theorem sectionHomologyMap_eq (s t : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' V b (t b))) (n : ℕ) :
    sectionHomologyMap s hs n = sectionHomologyMap t ht n :=
  integralSingularHomology_homotopy (compactifiedSectionHomotopy s t hs ht) n

/-- A nowhere-zero section makes its actual section-induced map vanish in
positive degree. This does not assert that the canonical map is nonzero. -/
theorem sectionHomologyMap_eq_zero (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (hnorm : Continuous (fun z : TotalSpace V E => ‖z.2‖))
    (hne : ∀ b, s b ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    sectionHomologyMap s hs n = 0 := by
  exact (integralSingularHomology_homotopy
    (compactifiedSectionNullHomotopy s hs hnorm hne) n).trans
      (integralSingularHomology_const ∞ hn)

/-- If any nowhere-zero section exists, all section-induced maps vanish in
positive degree. All geometric hypotheses are explicit. -/
theorem sectionHomologyMap_eq_zero_of_nonvanishing (s t : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' V b (t b)))
    (hnorm : Continuous (fun z : TotalSpace V E => ‖z.2‖))
    (hne : ∀ b, t b ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    sectionHomologyMap s hs n = 0 :=
  (sectionHomologyMap_eq s t hs ht n).trans (sectionHomologyMap_eq_zero t ht hnorm hne hn)

end

open Bundle Topology CategoryTheory OnePoint
section

/-- A genuine homeomorphism of total spaces gives an isomorphism on the
integral homology of their one-point compactifications. -/
def compactificationHomologyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of (OnePoint X)) ≅
      (integralSingularHomology n).obj (TopCat.of (OnePoint Y)) :=
  (integralSingularHomology n).mapIso (TopCat.isoOfHomeo e.onePointCongr)

variable {B V W : Type} [TopologicalSpace B]
  {E F : B → Type}
  [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace W F)]

/-- Naturality under an actual homeomorphism carrying one section to another.
The equality concerns constructed singular homology morphisms. -/
theorem sectionHomologyMap_naturality (e : TotalSpace V E ≃ₜ TotalSpace W F)
    (s : ∀ b, E b) (t : ∀ b, F b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' W b (t b)))
    (he : ∀ b, e (TotalSpace.mk' V b (s b)) = TotalSpace.mk' W b (t b)) (n : ℕ) :
    sectionHomologyMap s hs n ≫ (compactificationHomologyIso e n).hom =
      sectionHomologyMap t ht n := by
  change (integralSingularHomology n).map _ ≫ (integralSingularHomology n).map _ = _
  rw [← Functor.map_comp]
  apply congrArg ((integralSingularHomology n).map)
  ext b
  exact congrArg (fun z : TotalSpace W F => (z : OnePoint (TotalSpace W F))) (he b)

/-- Vanishing is preserved and reflected by genuine bundle isomorphisms
that carry the chosen sections to one another. -/
theorem sectionHomologyMap_naturality_zero_iff (e : TotalSpace V E ≃ₜ TotalSpace W F)
    (s : ∀ b, E b) (t : ∀ b, F b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b)))
    (ht : Continuous (fun b => TotalSpace.mk' W b (t b)))
    (he : ∀ b, e (TotalSpace.mk' V b (s b)) = TotalSpace.mk' W b (t b)) (n : ℕ) :
    sectionHomologyMap s hs n = 0 ↔ sectionHomologyMap t ht n = 0 := by
  have h := sectionHomologyMap_naturality e s t hs ht he n
  constructor
  · intro hz
    rw [← h, hz, Limits.zero_comp]
  · intro hz
    have hc := congrArg (fun f => f ≫ (compactificationHomologyIso e n).inv) h
    simpa [Category.assoc, hz] using hc

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Relative.lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
This file has been modified.
-/

namespace OAI

noncomputable section

namespace Kaplansky

/-! Integral relative singular chains, homology, and relative section maps. -/

section
open CategoryTheory Limits AlgebraicTopology

/-- The same integral singular chains underlying `integralSingularHomology`. -/
def integralSingularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- Relative chains are the actual cokernel of the subspace chain map. -/
def relativeSingularChains {A X : TopCat.{0}} (i : A ⟶ X) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ := cokernel (integralSingularChains.map i)

def relativeChainProjection {A X : TopCat.{0}} (i : A ⟶ X) :
    integralSingularChains.obj X ⟶ relativeSingularChains i :=
  cokernel.π (integralSingularChains.map i)

instance {A X : TopCat.{0}} (i : A ⟶ X) : Epi (relativeChainProjection i) := by
  exact coequalizer.π_epi (f := integralSingularChains.map i) (g := 0)

def relativeChainMap {A X B Y : TopCat.{0}} (i : A ⟶ X) (j : B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) :
    relativeSingularChains i ⟶ relativeSingularChains j :=
  cokernel.map _ _ (integralSingularChains.map a) (integralSingularChains.map f)
    (by rw [← Functor.map_comp, h, Functor.map_comp])

@[simp] theorem relativeChainProjection_map {A X B Y : TopCat.{0}} (i : A ⟶ X) (j : B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) :
    relativeChainProjection i ≫ relativeChainMap i j a f h =
      integralSingularChains.map f ≫ relativeChainProjection j := by
  exact cokernel.π_desc _ _ _

@[simp] theorem relativeChainProjection_map_assoc : type_of% (reassoc_of% @relativeChainProjection_map) :=
  @(reassoc_of% @relativeChainProjection_map)

theorem relativeChainMap_id {A X : TopCat.{0}} (i : A ⟶ X) :
    relativeChainMap i i (𝟙 A) (𝟙 X) (by simp) = 𝟙 _ := by
  apply (cancel_epi (relativeChainProjection i)).mp
  simp

theorem relativeChainMap_comp {A X B Y C Z : TopCat.{0}}
    (i : A ⟶ X) (j : B ⟶ Y) (k : C ⟶ Z)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j)
    (b : B ⟶ C) (g : Y ⟶ Z) (h' : j ≫ g = b ≫ k) :
    relativeChainMap i j a f h ≫ relativeChainMap j k b g h' =
      relativeChainMap i k (a ≫ b) (f ≫ g) (by rw [← Category.assoc, h,
        Category.assoc, h', Category.assoc]) := by
  apply (cancel_epi (relativeChainProjection i)).mp
  simp [Functor.map_comp, Category.assoc]

def relativeChainSequence {A X : TopCat.{0}} (i : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (integralSingularChains.map i) (relativeChainProjection i)
    (cokernel.condition _)

/-- Injectivity of the actual inclusion supplies short exactness; it is
not an assumed homological property of the pair. -/
theorem relativeChainSequence_shortExact {A X : TopCat.{0}} (i : A ⟶ X)
    [Mono i] : (relativeChainSequence i).ShortExact := by
  have : Mono (integralSingularChains.map i) := by
    unfold integralSingularChains
    infer_instance
  change (ShortComplex.mk (integralSingularChains.map i)
    (cokernel.π _) (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel _ }

/-- Inclusion of an arbitrary subspace with its inherited topology. -/
def subspaceInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance {X : Type} [TopologicalSpace X] (U : Set X) : Mono (subspaceInclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

end

section
open CategoryTheory Limits

def relativeSingularHomology {A X : TopCat.{0}} (i : A ⟶ X) (n : ℕ) : ModuleCat.{0} ℤ :=
  (relativeSingularChains i).homology n

def absoluteToRelative {A X : TopCat.{0}} (i : A ⟶ X) (n : ℕ) :
    (integralSingularHomology n).obj X ⟶ relativeSingularHomology i n :=
  HomologicalComplex.homologyMap (relativeChainProjection i) n

def relativeHomologyMap {A X B Y : TopCat.{0}} (i : A ⟶ X) (j : B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) (n : ℕ) :
    relativeSingularHomology i n ⟶ relativeSingularHomology j n :=
  HomologicalComplex.homologyMap (relativeChainMap i j a f h) n

theorem absoluteToRelative_naturality {A X B Y : TopCat.{0}} (i : A ⟶ X) (j : B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) (n : ℕ) :
    absoluteToRelative i n ≫ relativeHomologyMap i j a f h n =
      (integralSingularHomology n).map f ≫ absoluteToRelative j n := by
  change HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _ =
    HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _
  rw [← HomologicalComplex.homologyMap_comp, relativeChainProjection_map,
    HomologicalComplex.homologyMap_comp]
  rfl

theorem absoluteToRelative_naturality_assoc : type_of% (reassoc_of% @absoluteToRelative_naturality) :=
  @(reassoc_of% @absoluteToRelative_naturality)

theorem relativeHomologyMap_id {A X : TopCat.{0}} (i : A ⟶ X) (n : ℕ) :
    relativeHomologyMap i i (𝟙 _) (𝟙 _) (by simp) n = 𝟙 _ := by
  simp [relativeHomologyMap, relativeChainMap_id, relativeSingularHomology]

theorem relativeHomologyMap_comp {A X B Y C Z : TopCat.{0}}
    (i : A ⟶ X) (j : B ⟶ Y) (k : C ⟶ Z)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j)
    (b : B ⟶ C) (g : Y ⟶ Z) (h' : j ≫ g = b ≫ k) (n : ℕ) :
    relativeHomologyMap i j a f h n ≫ relativeHomologyMap j k b g h' n =
      relativeHomologyMap i k (a ≫ b) (f ≫ g) (by rw [← Category.assoc, h,
        Category.assoc, h', Category.assoc]) n := by
  exact (HomologicalComplex.homologyMap_comp (relativeChainMap i j a f h)
    (relativeChainMap j k b g h') n).symm.trans
      (congrArg (fun φ => HomologicalComplex.homologyMap φ n)
        (relativeChainMap_comp i j k a f h b g h'))

/-- The boundary homomorphism of an actual injective topological map. -/
def relativeHomologyBoundary {A X : TopCat.{0}} (i : A ⟶ X) [Mono i] (n : ℕ) :
    relativeSingularHomology i (n+1) ⟶ (integralSingularHomology n).obj A :=
  (relativeChainSequence_shortExact i).δ (n+1) n rfl

theorem absoluteToRelative_boundary {A X : TopCat.{0}} (i : A ⟶ X) [Mono i] (n : ℕ) :
    absoluteToRelative i (n+1) ≫ relativeHomologyBoundary i n = 0 :=
  (relativeChainSequence_shortExact i).comp_δ (n+1) n rfl

theorem relativeHomologyBoundary_inclusion {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    (n : ℕ) : relativeHomologyBoundary i n ≫ (integralSingularHomology n).map i = 0 :=
  (relativeChainSequence_shortExact i).δ_comp (n+1) n rfl

theorem inclusion_absoluteToRelative {A X : TopCat.{0}} (i : A ⟶ X) (n : ℕ) :
    (integralSingularHomology n).map i ≫ absoluteToRelative i n = 0 := by
  have hp : integralSingularChains.map i ≫ relativeChainProjection i = 0 :=
    cokernel.condition (integralSingularChains.map i)
  calc
    _ = HomologicalComplex.homologyMap
        (integralSingularChains.map i ≫ relativeChainProjection i) n :=
      (HomologicalComplex.homologyMap_comp (integralSingularChains.map i)
        (relativeChainProjection i) n).symm
    _ = 0 := by rw [hp]; exact HomologicalComplex.homologyMap_zero _ _ _

/-- All three positions in the relative singular homology long exact sequence. -/
theorem relativeHomology_exact_at_absolute {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    (n : ℕ) : (ShortComplex.mk _ _ (inclusion_absoluteToRelative i n)).Exact :=
  (relativeChainSequence_shortExact i).homology_exact₂ n

theorem relativeHomology_exact_at_relative {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    (n : ℕ) : (ShortComplex.mk _ _ (absoluteToRelative_boundary i n)).Exact :=
  (relativeChainSequence_shortExact i).homology_exact₃ (n+1) n rfl

theorem relativeHomology_exact_at_subspace {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    (n : ℕ) : (ShortComplex.mk _ _ (relativeHomologyBoundary_inclusion i n)).Exact :=
  (relativeChainSequence_shortExact i).homology_exact₁ (n+1) n rfl

def relativeChainSequenceMap {A X B Y : TopCat.{0}} (i : A ⟶ X) (j : B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) :
    relativeChainSequence i ⟶ relativeChainSequence j where
  τ₁ := integralSingularChains.map a
  τ₂ := integralSingularChains.map f
  τ₃ := relativeChainMap i j a f h
  comm₁₂ := by
    change integralSingularChains.map a ≫ integralSingularChains.map j =
      integralSingularChains.map i ≫ integralSingularChains.map f
    rw [← Functor.map_comp, ← h, Functor.map_comp]
  comm₂₃ := (relativeChainProjection_map i j a f h).symm

theorem relativeHomologyBoundary_naturality {A X B Y : TopCat.{0}}
    (i : A ⟶ X) (j : B ⟶ Y) [Mono i] [Mono j]
    (a : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = a ≫ j) (n : ℕ) :
    relativeHomologyBoundary i n ≫ (integralSingularHomology n).map a =
      relativeHomologyMap i j a f h (n+1) ≫ relativeHomologyBoundary j n :=
  HomologicalComplex.HomologySequence.δ_naturality (relativeChainSequenceMap i j a f h)
    (relativeChainSequence_shortExact i) (relativeChainSequence_shortExact j) (n+1) n rfl

end

open Bundle Topology CategoryTheory OnePoint
section

/-- Restriction of a continuous map that really carries one subspace into another. -/
def subspaceMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : C(X,Y)) (h : Set.MapsTo f U V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨f x, h x.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem subspaceMap_square {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : C(X,Y)) (h : Set.MapsTo f U V) :
    subspaceInclusion U ≫ TopCat.ofHom f = subspaceMap U V f h ≫ subspaceInclusion V := rfl

variable {B V : Type} {E : B → Type} [∀ b, NormedAddCommGroup (E b)]

/-- Complement of the actual zero section in the one-point total space.
It includes infinity; it is not just the punctured total space. -/
def compactifiedNonzeroBundle : Set (OnePoint (TotalSpace V E)) :=
  (Set.range (fun b => (TotalSpace.mk' V b (0 : E b) : OnePoint (TotalSpace V E))))ᶜ

theorem coe_mem_compactifiedNonzeroBundle (b : B) (v : E b) :
    (TotalSpace.mk' V b v : OnePoint (TotalSpace V E)) ∈ compactifiedNonzeroBundle ↔ v ≠ 0 := by
  change (¬ ∃ c, (TotalSpace.mk' V c (0 : E c) : OnePoint (TotalSpace V E)) =
    (TotalSpace.mk' V b v : OnePoint (TotalSpace V E))) ↔ v ≠ 0
  constructor
  · intro h hv
    exact h ⟨b, by rw [hv]⟩
  · intro hv ⟨c, hc⟩
    have hz := OnePoint.coe_injective hc
    have hb := congrArg (fun z : TotalSpace V E => z.proj) hz
    change c = b at hb
    subst c
    exact hv ((TotalSpace.mk_injective b) hz).symm

theorem infty_mem_compactifiedNonzeroBundle :
    (∞ : OnePoint (TotalSpace V E)) ∈ compactifiedNonzeroBundle := by
  rintro ⟨b, hb⟩
  exact OnePoint.coe_ne_infty _ hb

/-- Nonvanishing locus of this section, with the actual base topology. -/
def sectionNonzeroLocus (s : ∀ b, E b) : Set B := {b | s b ≠ 0}

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace V E)]

theorem compactifiedSection_mapsTo_nonzero (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) :
    Set.MapsTo (compactifiedSection s hs) (sectionNonzeroLocus s)
      (compactifiedNonzeroBundle (V := V) (E := E)) := by
  intro b hb
  exact (coe_mem_compactifiedNonzeroBundle b (s b)).mpr hb

/-- The actual map of pairs (B, B minus zeros) to (Thom, Thom minus zero section). -/
def sectionRelativeHomologyMap (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) (n : ℕ) :
    relativeSingularHomology (subspaceInclusion (sectionNonzeroLocus s)) n ⟶
      relativeSingularHomology
        (subspaceInclusion (compactifiedNonzeroBundle (V := V) (E := E))) n :=
  relativeHomologyMap _ _
    (subspaceMap _ _ (compactifiedSection s hs) (compactifiedSection_mapsTo_nonzero s hs))
    (TopCat.ofHom (compactifiedSection s hs)) (subspaceMap_square _ _ _ _) n

/-- Exact comparison with the preserved absolute section map. No local
degree, excision, or fundamental-class premise is used in this square. -/
theorem sectionRelativeHomology_comparison (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) (n : ℕ) :
    absoluteToRelative (subspaceInclusion (sectionNonzeroLocus s)) n ≫
        sectionRelativeHomologyMap s hs n =
      sectionHomologyMap s hs n ≫
        absoluteToRelative (subspaceInclusion (compactifiedNonzeroBundle (V := V) (E := E))) n :=
  absoluteToRelative_naturality _ _ _ _ _ n

/-- A class annihilated by the relative boundary lifts to absolute homology.
This is a consequence of the proved long exact sequence, not a lifting axiom. -/
theorem relativeClass_lifts_iff {A X : TopCat.{0}} (i : A ⟶ X) [Mono i] (n : ℕ)
    (c : relativeSingularHomology i (n+1)) :
    relativeHomologyBoundary i n c = 0 ↔
      ∃ b : (integralSingularHomology (n+1)).obj X, absoluteToRelative i (n+1) b = c := by
  have h := (relativeHomology_exact_at_relative i n).moduleCat_range_eq_ker
  change c ∈ LinearMap.ker (relativeHomologyBoundary i n).hom ↔
    c ∈ LinearMap.range (absoluteToRelative i (n+1)).hom
  rw [h]

/-- A precise witness criterion for a nonzero global section map. This
does not construct the required local class or compute its image. -/
theorem sectionHomologyMap_ne_zero_of_relativeClass (s : ∀ b, E b)
    (hs : Continuous (fun b => TotalSpace.mk' V b (s b))) (n : ℕ)
    (c : relativeSingularHomology (subspaceInclusion (sectionNonzeroLocus s)) (n+1))
    (hc : relativeHomologyBoundary (subspaceInclusion (sectionNonzeroLocus s)) n c = 0)
    (hne : sectionRelativeHomologyMap s hs (n+1) c ≠ 0) :
    sectionHomologyMap s hs (n+1) ≠ 0 := by
  obtain ⟨b, hb⟩ := (relativeClass_lifts_iff _ n c).mp hc
  intro hz
  have h := sectionRelativeHomology_comparison s hs (n+1)
  rw [hz, Limits.zero_comp] at h
  have he := congrArg (fun f => f b) h
  exact hne (by simpa [← hb] using he)

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Equivalence.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Contractible-pair homology, equivalences, and relative map extensionality. -/

section
open CategoryTheory Limits ContinuousMap

/-- An actual homotopy equivalence induces an integral homology isomorphism. -/
def integralHomologyHomotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of Y) where
  hom := (integralSingularHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralSingularHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.left_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.right_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)

theorem integralSingularHomology_isZero_contractible (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  rw [IsZero.iff_id_eq_zero]
  have h := integralSingularHomology_homotopy
    (f := TopCat.ofHom (ContinuousMap.id X))
    (g := TopCat.ofHom (ContinuousMap.const X x)) H n
  change (integralSingularHomology n).map (𝟙 (TopCat.of X)) = _ at h
  rw [CategoryTheory.Functor.map_id, integralSingularHomology_const x hn] at h
  exact h

/-- In degrees at least two, relative homology in a contractible ambient
space is the preceding homology of the subspace, via the actual boundary. -/
def contractibleRelativeBoundaryIso {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    relativeSingularHomology i (n+1) ≅ (integralSingularHomology n).obj A :=
  (relativeChainSequence_shortExact i).δIso (n+1) n rfl
    (integralSingularHomology_isZero_contractible X (n+1) (Nat.succ_ne_zero n))
    (integralSingularHomology_isZero_contractible X n hn)

theorem contractibleRelativeBoundaryIso_hom {A X : TopCat.{0}} (i : A ⟶ X) [Mono i]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    (contractibleRelativeBoundaryIso i n hn).hom = relativeHomologyBoundary i n := rfl

def puncturedVectorBoundaryIso (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (hn : n ≠ 0) :
    relativeSingularHomology (subspaceInclusion ({0}ᶜ : Set V)) (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ({0}ᶜ : Set V)) :=
  contractibleRelativeBoundaryIso _ n hn

end

section
open CategoryTheory Limits
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A genuine homeomorphism of pairs acts invertibly on relative singular chains. -/
def relativeChainsHomeomorphIso (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) :
    relativeSingularChains (subspaceInclusion U) ≅
      relativeSingularChains (subspaceInclusion V) :=
  cokernel.mapIso _ _
    (integralSingularChains.mapIso (TopCat.isoOfHomeo (e.subtype h)))
    (integralSingularChains.mapIso (TopCat.isoOfHomeo e)) (by
      change integralSingularChains.map _ ≫ integralSingularChains.map _ =
        integralSingularChains.map _ ≫ integralSingularChains.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg integralSingularChains.map
      rfl)

def relativeHomologyHomeomorphIso (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (n : ℕ) :
    relativeSingularHomology (subspaceInclusion U) n ≅
      relativeSingularHomology (subspaceInclusion V) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (relativeChainsHomeomorphIso e U V h)

/-- The isomorphism is the same map as that induced by the actual map of pairs. -/
theorem relativeHomologyHomeomorphIso_hom (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (n : ℕ) :
    (relativeHomologyHomeomorphIso e U V h n).hom =
      relativeHomologyMap (subspaceInclusion U) (subspaceInclusion V)
        (subspaceMap U V ⟨e, e.continuous⟩ (fun x hx => (h x).mp hx))
        (TopCat.ofHom ⟨e, e.continuous⟩) (subspaceMap_square _ _ _ _) n := rfl

def localHomologyHomeomorphIso (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    relativeSingularHomology (subspaceInclusion ({x}ᶜ : Set X)) n ≅
      relativeSingularHomology (subspaceInclusion ({e x}ᶜ : Set Y)) n :=
  relativeHomologyHomeomorphIso e _ _ (fun y => by simp only [Set.mem_compl_iff,
    Set.mem_singleton_iff, e.injective.eq_iff]) n

end

section
open CategoryTheory

/-- Into an embedded subspace, the ambient map uniquely determines the
map of relative chains and hence of relative homology. -/
theorem relativeHomologyMap_congr_ambient {A X B Y : TopCat.{0}}
    (i : A ⟶ X) (j : B ⟶ Y) [Mono j]
    (a b : A ⟶ B) (f g : X ⟶ Y)
    (h : i ≫ f = a ≫ j) (h' : i ≫ g = b ≫ j) (he : f = g) (n : ℕ) :
    relativeHomologyMap i j a f h n = relativeHomologyMap i j b g h' n := by
  subst g
  have ha : a = b := (cancel_mono j).mp (h.symm.trans h')
  subst b
  rfl

end

open CategoryTheory Limits HomologicalComplex ContinuousMap
section

/-- Singular chains of an actual homotopy equivalence form a quasi-isomorphism. -/
theorem integralChains_homotopyEquiv_quasiIso {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    QuasiIso (integralSingularChains.map (TopCat.ofHom e.toFun)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (integralHomologyHomotopyIso e n).hom
  infer_instance

/-- A map of genuine pairs whose ambient and subspace maps are homotopy
equivalences induces an isomorphism on relative homology in every degree. -/
theorem relativeHomologyMap_isIso_of_equivalences
    {A X B Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y]
    (i : TopCat.of A ⟶ TopCat.of X) (j : TopCat.of B ⟶ TopCat.of Y)
    [Mono i] [Mono j] (a : A ≃ₕ B) (f : X ≃ₕ Y)
    (h : i ≫ TopCat.ofHom f.toFun = TopCat.ofHom a.toFun ≫ j) (n : ℕ) :
    IsIso (relativeHomologyMap i j (TopCat.ofHom a.toFun) (TopCat.ofHom f.toFun) h n) := by
  have hq : QuasiIso (relativeChainMap i j (TopCat.ofHom a.toFun)
      (TopCat.ofHom f.toFun) h) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃
      (relativeChainSequenceMap i j _ _ h)
      (relativeChainSequence_shortExact i) (relativeChainSequence_shortExact j)
      (integralChains_homotopyEquiv_quasiIso a) (integralChains_homotopyEquiv_quasiIso f)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hq n)

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Quotient.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Short exact quotient complexes and biproduct cokernels. -/

section
open CategoryTheory Limits
variable {C : Type*} [Category* C] [Abelian C]
  {S T : ShortComplex C} (f : S ⟶ T)

/-- Componentwise cokernels, with the actual induced maps. -/
def quotientShortComplex : ShortComplex C where
  f := cokernel.map f.τ₁ f.τ₂ S.f T.f f.comm₁₂
  g := cokernel.map f.τ₂ f.τ₃ S.g T.g f.comm₂₃
  zero := by
    apply (cancel_epi (cokernel.π f.τ₁)).mp
    simp [Category.assoc]

def quotientShortComplexProjection : T ⟶ quotientShortComplex f where
  τ₁ := cokernel.π f.τ₁
  τ₂ := cokernel.π f.τ₂
  τ₃ := cokernel.π f.τ₃
  comm₁₂ := by simp [quotientShortComplex]
  comm₂₃ := by simp [quotientShortComplex]

def kernelShortComplex : ShortComplex C where
  f := kernel.map f.τ₁ f.τ₂ S.f T.f f.comm₁₂
  g := kernel.map f.τ₂ f.τ₃ S.g T.g f.comm₂₃
  zero := by
    apply (cancel_mono (kernel.ι f.τ₃)).mp
    simp [Category.assoc]

def kernelShortComplexInclusion : kernelShortComplex f ⟶ S where
  τ₁ := kernel.ι f.τ₁
  τ₂ := kernel.ι f.τ₂
  τ₃ := kernel.ι f.τ₃
  comm₁₂ := by simp [kernelShortComplex]
  comm₂₃ := by simp [kernelShortComplex]

def quotientSnakeInput (hS : S.ShortExact) (hT : T.ShortExact) :
    ShortComplex.SnakeInput C where
  L₀ := kernelShortComplex f
  L₁ := S
  L₂ := T
  L₃ := quotientShortComplex f
  v₀₁ := kernelShortComplexInclusion f
  v₁₂ := f
  v₂₃ := quotientShortComplexProjection f
  w₀₂ := by ext <;> exact kernel.condition _
  w₁₃ := by ext <;> exact cokernel.condition _
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ <;>
      apply (KernelFork.isLimitMapConeEquiv _ _).2 <;>
      exact kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ <;>
      apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2 <;>
      exact cokernelIsCokernel _
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := hT.exact
  mono_L₂_f := hT.mono_f

/-- Quotienting two short exact rows by an injective map on their right
terms gives a short exact row. This is the algebraic relative gluing step. -/
theorem quotientShortComplex_shortExact (hS : S.ShortExact) (hT : T.ShortExact)
    [Mono f.τ₃] : (quotientShortComplex f).ShortExact := by
  let D := quotientSnakeInput f hS hT
  have hzero : D.δ = 0 := (isZero_kernel_of_mono f.τ₃).eq_of_src _ _
  have hm : Mono (quotientShortComplex f).f :=
    (D.L₂'.exact_iff_mono hzero).mp D.L₂'_exact
  have he : Epi (quotientShortComplex f).g := by
    have hc : Epi (T.g ≫ cokernel.π f.τ₃) :=
      epi_comp' hT.epi_g (coequalizer.π_epi (f := f.τ₃) (g := 0))
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hc (show cokernel.π f.τ₂ ≫ (quotientShortComplex f).g =
      T.g ≫ cokernel.π f.τ₃ by simp [quotientShortComplex])
  exact { exact := D.L₃_exact }

end

open CategoryTheory Limits
section
variable {C : Type*} [Category* C] [Abelian C]
  {A B X Y : C} (f : A ⟶ X) (g : B ⟶ Y)

/-- The quotient of a direct sum is the direct sum of the actual quotients. -/
def cokernelBiprodIso : cokernel (biprod.map f g) ≅ cokernel f ⊞ cokernel g where
  hom := cokernel.desc _ (biprod.map (cokernel.π f) (cokernel.π g)) (by
    ext <;> simp)
  inv := biprod.desc
    (cokernel.desc f (biprod.inl ≫ cokernel.π (biprod.map f g)) (by
      rw [← biprod.inl_map_assoc, cokernel.condition]; simp))
    (cokernel.desc g (biprod.inr ≫ cokernel.π (biprod.map f g)) (by
      rw [← biprod.inr_map_assoc, cokernel.condition]; simp))
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (biprod.map f g))).mp
    ext <;> simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply (cancel_epi (cokernel.π f)).mp
      simp [Category.assoc]
    · apply (cancel_epi (cokernel.π g)).mp
      simp [Category.assoc]

@[simp] theorem cokernelBiprodIso_projection :
    cokernel.π (biprod.map f g) ≫ (cokernelBiprodIso f g).hom =
      biprod.map (cokernel.π f) (cokernel.π g) := by simp [cokernelBiprodIso]

@[simp] theorem cokernelBiprodIso_projection_assoc : type_of% (reassoc_of% @cokernelBiprodIso_projection) :=
  @(reassoc_of% @cokernelBiprodIso_projection)

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/SmallChains.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Simplicial gluing, small singular subcomplexes, and cover meshes. -/

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Integral simplicial chains, using the same free-chain construction as
the preserved integral singular chain complex. -/
def integralSimplicialChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChains_preservesColimitsOfShape
    (J : Type) [SmallCategory J] : PreservesColimitsOfShape J integralSimplicialChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    ((evaluation _ (Type 0)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (ModuleCat.of ℤ ℤ))
  infer_instance

instance integralSimplicialChains_preservesMonomorphisms :
    integralSimplicialChains.PreservesMonomorphisms where
  preserves f _ := by
    unfold integralSimplicialChains
    dsimp [SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    change ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) (ModuleCat ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))).PreservesMonomorphisms
    infer_instance

variable {X : SSet.{0}} (U V : X.Subcomplex)

/-- Chains in a union of subcomplexes form the actual pushout over their
intersection. No topological excision assertion is used. -/
theorem subcomplexChains_isPushout :
    IsPushout
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  apply integralSimplicialChains.map_isPushout
  exact SSet.Subcomplex.BicartSq.isPushout { sup_eq := rfl, inf_eq := rfl }

def subcomplexChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (subcomplexChains_isPushout U V).shortComplex

theorem subcomplexChainSequence_shortExact : (subcomplexChainSequence U V).ShortExact := by
  have hm : Mono (subcomplexChainSequence U V).f := by
    have hm₁ : Mono (integralSimplicialChains.map
        (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
      integralSimplicialChains.map_mono _
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (subcomplexChainSequence U V).g :=
    (subcomplexChains_isPushout U V).epi_shortComplex_g
  exact { exact := (subcomplexChains_isPushout U V).exact_shortComplex }

/-- The chain-level relative excision map for a union of simplicial
subcomplexes. The map is an isomorphism before taking homology. -/
def subcomplexRelativeChainIso :
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) ≅
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let sq := subcomplexChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)

end

variable {X : Type} [TopologicalSpace X]

def singularSimplexMap (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    C(SimplexCategory.toTop.obj n.unop, X) :=
  (show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of X from σ.down).hom

/-- Singular simplices whose entire image lies in the specified subspace. -/
def singularSubset (U : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subspaceInclusion U))

theorem mem_singularSubset_iff (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U).obj n ↔ ∀ p, singularSimplexMap n σ p ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ p
    exact (singularSimplexMap n τ p).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨fun p => ⟨singularSimplexMap n σ p, h p⟩,
      (singularSimplexMap n σ).continuous.subtype_mk _⟩), ?_⟩
    rfl

theorem singularSubset_mono {U V : Set X} (h : U ⊆ V) :
    singularSubset U ≤ singularSubset V := by
  intro n σ hσ
  rw [mem_singularSubset_iff] at hσ ⊢
  exact fun p => h (hσ p)

theorem singularSubset_inter (U V : Set X) :
    singularSubset (U ∩ V) = singularSubset U ⊓ singularSubset V := by
  ext n σ
  rw [mem_singularSubset_iff]
  change (∀ p, singularSimplexMap n σ p ∈ U ∩ V) ↔
    σ ∈ (singularSubset U).obj n ∧ σ ∈ (singularSubset V).obj n
  simp only [Set.mem_inter_iff, mem_singularSubset_iff]
  exact forall_and

theorem singularSubset_univ : singularSubset (Set.univ : Set X) = ⊤ := by
  ext n σ
  simp [mem_singularSubset_iff]

/-- Identification with singular simplices of the actual subspace,
including its inherited topology, rather than a replacement chain theory. -/
def singularSubsetIso (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset U).toSSet := by
  have : Mono (TopCat.toSSet.map (subspaceInclusion U)) :=
    TopCat.toSSet.map_mono _
  let e := asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subspaceInclusion U)))
  exact e

@[simp] theorem singularSubsetIso_hom_ι (U : Set X) :
    (singularSubsetIso U).hom ≫ (singularSubset U).ι =
      TopCat.toSSet.map (subspaceInclusion U) := rfl

@[simp] theorem singularSubsetIso_hom_ι_assoc : type_of% (reassoc_of% @singularSubsetIso_hom_ι) :=
  @(reassoc_of% @singularSubsetIso_hom_ι)

def singularSubsetChainsIso (U : Set X) :
    integralSingularChains.obj (TopCat.of U) ≅
      integralSimplicialChains.obj (singularSubset U).toSSet :=
  integralSimplicialChains.mapIso (singularSubsetIso U)

/-- The complex of simplices small for the two-set family. Its simplices
lie wholly in one member, which need not hold for an arbitrary singular simplex. -/
def smallSingularSet (U V : Set X) : SSet.{0} :=
  (singularSubset U ⊔ singularSubset V).toSSet

def smallSingularChains (U V : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChains.obj (smallSingularSet U V)

def smallSingularChainInclusion (U V : Set X) :
    smallSingularChains U V ⟶ integralSingularChains.obj (TopCat.of X) :=
  integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι

instance (U V : Set X) : Mono (smallSingularChainInclusion U V) := by
  exact integralSimplicialChains.map_mono (singularSubset U ⊔ singularSubset V).ι

theorem mem_smallSingularSet_iff (U V : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U ⊔ singularSubset V).obj n ↔
      (∀ p, singularSimplexMap n σ p ∈ U) ∨
      (∀ p, singularSimplexMap n σ p ∈ V) := by
  change (σ ∈ (singularSubset U).obj n ∨ σ ∈ (singularSubset V).obj n) ↔ _
  simp only [mem_singularSubset_iff]

/-- Proven gluing sequence for actual small singular chains. A quasi-isomorphism
from small to full chains is a separate subdivision theorem. -/
def smallSingularChainSequence (U V : Set X) :=
  subcomplexChainSequence (singularSubset U) (singularSubset V)

theorem smallSingularChainSequence_shortExact (U V : Set X) :
    (smallSingularChainSequence U V).ShortExact :=
  subcomplexChainSequence_shortExact _ _

end

open CategoryTheory Topology Filter
section
variable {P X : Type} [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace X]

/-- A sufficiently small subset of the domain of one singular simplex is
carried into one member of a two-set open cover. -/
theorem continuousMap_cover_mesh (σ : C(P, X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ a ∈ U) ∨ (∀ a ∈ s, σ a ∈ V) := by
  let c : Bool → Set P := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hc : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set P) ⊆ ⋃ b, c b := by
    intro p _
    have hp : σ p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hball a (Set.mem_univ _)
    have hin : ∀ p ∈ s, p ∈ c b := fun p hp => hb (hs p hp a ha)
    cases b
    · exact Or.inr hin
    · exact Or.inl hin
  · exact Or.inl (fun a ha => (he ⟨a, ha⟩).elim)

/-- A single positive mesh works simultaneously for a finite collection
of continuous simplices, as required for a finite singular chain. -/
theorem finite_continuousMaps_cover_mesh {ι : Type} (F : Finset ι) (σ : ι → C(P, X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ i ∈ F, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ, hδ, hsmall⟩ := continuousMap_cover_mesh (σ i) U V hU hV hUV
    obtain ⟨ε, hε, hF⟩ := ih
    refine ⟨min δ ε, lt_min hδ hε, fun j hj s hs => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hsmall s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_left _ _))
    · exact hF j hj s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_right _ _))

/-- Geometric decay of mesh supplies one subdivision depth for an entire
finite chain. This proves the compactness/limit step; construction of a
subdivision chain operator with this bound remains separate. -/
theorem finite_continuousMaps_eventually_small {ι : Type} (F : Finset ι)
    (σ : ι → C(P, X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (L c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i ∈ F, ∀ s : Set P,
      (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L * c ^ k) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  obtain ⟨δ, hδ, hmesh⟩ := finite_continuousMaps_cover_mesh F σ U V hU hV hUV
  have hlim : Tendsto (fun k : ℕ => L * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun k hk i hi s hs => hmesh i hi s
    (fun a ha b hb => (hs a ha b hb).trans_lt (hN k hk))⟩

open Simplicial
variable {X : Type} [TopologicalSpace X]

/-- The finite mesh estimate applies to the actual standard-simplex
coordinates of the library's singular simplices. -/
theorem singularSimplices_cover_mesh (n : ℕ)
    (F : Finset ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ σ ∈ F, ∀ s : Set (stdSimplex ℝ (Fin (n+1))),
      (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ U) ∨
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ V) :=
  finite_continuousMaps_cover_mesh F (TopCat.toSSetObjEquiv _ _) U V hU hV hUV

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/SmallExcision.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Small relative excision, Mayer-Vietoris, and naturality. -/

section
open CategoryTheory Limits AlgebraicTopology

section
variable {X : Type} [TopologicalSpace X]

/-- Inclusion between subspaces of the same ambient space. -/
def subspaceInclusionOfLE {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

instance {U V : Set X} (h : U ⊆ V) : Mono (subspaceInclusionOfLE h) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro a b he
  exact Subtype.ext (congrArg (fun z : V => z.val) he)

@[simp] theorem subspaceInclusionOfLE_comp {U V : Set X} (h : U ⊆ V) :
    subspaceInclusionOfLE h ≫ subspaceInclusion V = subspaceInclusion U := rfl

@[simp] theorem subspaceInclusionOfLE_comp_assoc : type_of% (reassoc_of% @subspaceInclusionOfLE_comp) :=
  @(reassoc_of% @subspaceInclusionOfLE_comp)

theorem singularSubsetIso_naturality {U V : Set X} (h : U ⊆ V) :
    (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE (singularSubset_mono h) =
      TopCat.toSSet.map (subspaceInclusionOfLE h) ≫ (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [← Functor.map_comp, Category.assoc]

def singularIntersectionIso (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ≅ (singularSubset U ⊓ singularSubset V).toSSet :=
  singularSubsetIso (U ∩ V) ≪≫ SSet.Subcomplex.eqToIso (singularSubset_inter U V)

theorem singularIntersectionIso_left (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        (singularSubsetIso U).hom := by
  apply (cancel_mono (singularSubset U).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

theorem singularIntersectionIso_right (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
        (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

def singularIntoSmallLeft (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ smallSingularSet U V :=
  (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def singularIntoSmallRight (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ smallSingularSet U V :=
  (singularSubsetIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem smallSingularSet_isPushout (U V : Set X) :
    IsPushout
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularIntoSmallLeft U V) (singularIntoSmallRight U V) := by
  have h := SSet.Subcomplex.BicartSq.isPushout
    (X := TopCat.toSSet.obj (TopCat.of X))
    (A₁ := singularSubset U ⊓ singularSubset V)
    (A₂ := singularSubset U) (A₃ := singularSubset V)
    (A₄ := singularSubset U ⊔ singularSubset V) { sup_eq := rfl, inf_eq := rfl }
  exact h.of_iso' (singularIntersectionIso U V) (singularSubsetIso U)
    (singularSubsetIso V) (Iso.refl _) (singularIntersectionIso_left U V)
    (singularIntersectionIso_right U V) (Category.comp_id (singularIntoSmallLeft U V)).symm
    (Category.comp_id (singularIntoSmallRight U V)).symm

def singularChainsIntoSmallLeft (U V : Set X) :
    integralSingularChains.obj (TopCat.of U) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallLeft U V)

def singularChainsIntoSmallRight (U V : Set X) :
    integralSingularChains.obj (TopCat.of V) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallRight U V)

@[simp] theorem singularChainsIntoSmallLeft_inclusion (U V : Set X) :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallLeft]
  rfl

@[simp] theorem singularChainsIntoSmallLeft_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_inclusion)

@[simp] theorem singularChainsIntoSmallRight_inclusion (U V : Set X) :
    singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallRight]
  rfl

@[simp] theorem singularChainsIntoSmallRight_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallRight_inclusion)

theorem smallSingularChains_isPushout (U V : Set X) :
    IsPushout
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
  integralSimplicialChains.map_isPushout (smallSingularSet_isPushout U V)

/-- Mayer–Vietoris chain sequence for genuine subspaces, with the complex
of small chains at the right. No open-cover comparison is assumed. -/
def smallMayerVietorisSequence (U V : Set X) :=
  (smallSingularChains_isPushout U V).shortComplex

theorem smallMayerVietorisSequence_shortExact (U V : Set X) :
    (smallMayerVietorisSequence U V).ShortExact := by
  have hm₁ : Mono (integralSingularChains.map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    unfold integralSingularChains
    infer_instance
  have hm : Mono (smallMayerVietorisSequence U V).f := by
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (smallMayerVietorisSequence U V).g :=
    (smallSingularChains_isPushout U V).epi_shortComplex_g
  exact { exact := (smallSingularChains_isPushout U V).exact_shortComplex }

def smallMayerVietorisBoundary (U V : Set X) (n : ℕ) :
    (smallSingularChains U V).homology (n+1) ⟶
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δ (n+1) n rfl

theorem smallMayerVietoris_exact (U V : Set X) (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).comp_δ (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₃ (n+1) n rfl

end

variable {X : Type} [TopologicalSpace X]
  {U₀ V₀ U V : Set X}

def smallSingularChainsMap (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) :
    smallSingularChains U₀ V₀ ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (SSet.Subcomplex.homOfLE
    (sup_le_sup (singularSubset_mono hU) (singularSubset_mono hV)))

instance (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) : Mono (smallSingularChainsMap hU hV) := by
  exact integralSimplicialChains.map_mono (SSet.Subcomplex.homOfLE
    (sup_le_sup (singularSubset_mono hU) (singularSubset_mono hV)))

@[simp] theorem smallSingularChainsMap_inclusion (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) :
    smallSingularChainsMap hU hV ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U₀ V₀ := by
  unfold smallSingularChainsMap smallSingularChainInclusion
  erw [← Functor.map_comp]
  rfl

@[simp] theorem smallSingularChainsMap_inclusion_assoc : type_of% (reassoc_of% @smallSingularChainsMap_inclusion) :=
  @(reassoc_of% @smallSingularChainsMap_inclusion)

@[simp] theorem singularChainsIntoSmallLeft_map (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) :
    singularChainsIntoSmallLeft U₀ V₀ ≫ smallSingularChainsMap hU hV =
      integralSingularChains.map (subspaceInclusionOfLE hU) ≫
        singularChainsIntoSmallLeft U V := by
  apply (cancel_mono (smallSingularChainInclusion U V)).mp
  simp [Category.assoc, ← Functor.map_comp]

@[simp] theorem singularChainsIntoSmallLeft_map_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_map) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_map)

@[simp] theorem singularChainsIntoSmallRight_map (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) :
    singularChainsIntoSmallRight U₀ V₀ ≫ smallSingularChainsMap hU hV =
      integralSingularChains.map (subspaceInclusionOfLE hV) ≫
        singularChainsIntoSmallRight U V := by
  apply (cancel_mono (smallSingularChainInclusion U V)).mp
  simp [Category.assoc, ← Functor.map_comp]

@[simp] theorem singularChainsIntoSmallRight_map_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_map) :=
  @(reassoc_of% @singularChainsIntoSmallRight_map)

/-- Naturality of the actual small-chain gluing sequence under inclusions
of both members of the cover. -/
def smallMayerVietorisSequenceMap (hU : U₀ ⊆ U) (hV : V₀ ⊆ V) :
    smallMayerVietorisSequence U₀ V₀ ⟶ smallMayerVietorisSequence U V where
  τ₁ := integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_inter hU hV))
  τ₂ := biprod.map (integralSingularChains.map (subspaceInclusionOfLE hU))
    (integralSingularChains.map (subspaceInclusionOfLE hV))
  τ₃ := smallSingularChainsMap hU hV
  comm₁₂ := by
    apply biprod.hom_ext <;>
      simp [smallMayerVietorisSequence, CommSq.shortComplex, Category.assoc,
        ← Functor.map_comp] <;> rfl
  comm₂₃ := by
    apply biprod.hom_ext' <;>
      simp [smallMayerVietorisSequence, CommSq.shortComplex]

/-- Relative Mayer–Vietoris at chain level. The removed set is restricted
to each chart and to their intersection; at the right it uses small chains
in the removed subspace. Comparison with full chains is a separate theorem. -/
def smallRelativeMayerVietorisSequence (U V A : Set X) :=
  quotientShortComplex (smallMayerVietorisSequenceMap
    (Set.inter_subset_left : U ∩ A ⊆ U) (Set.inter_subset_left : V ∩ A ⊆ V))

theorem smallRelativeMayerVietorisSequence_shortExact (U V A : Set X) :
    (smallRelativeMayerVietorisSequence U V A).ShortExact := by
  have : Mono (smallMayerVietorisSequenceMap
      (Set.inter_subset_left : U ∩ A ⊆ U)
      (Set.inter_subset_left : V ∩ A ⊆ V)).τ₃ := by
    change Mono (smallSingularChainsMap (Set.inter_subset_left : U ∩ A ⊆ U)
      (Set.inter_subset_left : V ∩ A ⊆ V))
    infer_instance
  exact quotientShortComplex_shortExact _
    (smallMayerVietorisSequence_shortExact _ _)
    (smallMayerVietorisSequence_shortExact _ _)

end

section
open CategoryTheory Limits
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Small relative chains modulo the full chains of the second subspace. -/
def smallRelativeChains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (singularChainsIntoSmallRight U V)

/-- Actual chain-level excision into small relative chains. This needs no
openness or covering hypothesis because the target only uses small simplices. -/
def smallRelativeExcisionIso :
    relativeSingularChains (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≅
      smallRelativeChains U V := by
  let sq := smallSingularChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  let e := asIso (cokernel.map _ _ _ _ sq.w)
  exact e

/-- Comparison with the full relative chains of (X,V). -/
def smallRelativeComparison : smallRelativeChains U V ⟶
    relativeSingularChains (subspaceInclusion V) :=
  cokernel.map _ _ (𝟙 _) (smallSingularChainInclusion U V)
    (by simp)

/-- The composition of small excision and comparison is exactly the map
induced by the inclusions of pairs (U,U∩V) → (X,V). -/
theorem smallRelativeExcision_comparison :
    (smallRelativeExcisionIso U V).hom ≫ smallRelativeComparison U V =
      relativeChainMap
        (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))
        (subspaceInclusion V)
        (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V))
        (subspaceInclusion U) (by rfl) := by
  apply (cancel_epi (cokernel.π (integralSingularChains.map
    (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))))).mp
  dsimp only [smallRelativeExcisionIso, smallRelativeComparison, relativeChainMap, asIso_hom]
  erw [cokernel.π_desc_assoc, cokernel.π_desc]
  erw [Category.assoc, cokernel.π_desc]
  erw [← Category.assoc, singularChainsIntoSmallLeft_inclusion]
  rfl

def smallRelativeHomologyIso (n : ℕ) :
    relativeSingularHomology
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) n ≅
      (smallRelativeChains U V).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (smallRelativeExcisionIso U V)

instance : Mono (singularChainsIntoSmallRight U V) := by
  have : Mono (integralSingularChains.map (subspaceInclusion V)) := by
    unfold integralSingularChains
    infer_instance
  exact mono_of_mono_fac (singularChainsIntoSmallRight_inclusion U V)

def smallRelativeSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (singularChainsIntoSmallRight U V)
    (cokernel.π _) (cokernel.condition _)

theorem smallRelativeSequence_shortExact : (smallRelativeSequence U V).ShortExact := by
  change (ShortComplex.mk (singularChainsIntoSmallRight U V)
    (cokernel.π _) (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel _ }

def smallRelativeSequenceComparison :
    smallRelativeSequence U V ⟶ relativeChainSequence (subspaceInclusion V) where
  τ₁ := 𝟙 _
  τ₂ := smallSingularChainInclusion U V
  τ₃ := smallRelativeComparison U V
  comm₁₂ := by simp [smallRelativeSequence, relativeChainSequence]
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- The purely homological step in singular excision. Its explicit premise
is the small-chain theorem, which still requires subdivision for open covers. -/
theorem smallRelativeComparison_quasiIso
    (h : QuasiIso (smallSingularChainInclusion U V)) :
    QuasiIso (smallRelativeComparison U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (smallRelativeSequenceComparison U V) (smallRelativeSequence_shortExact U V)
    (relativeChainSequence_shortExact (subspaceInclusion V)) (by
      exact inferInstanceAs (QuasiIso (𝟙 (integralSingularChains.obj (TopCat.of V))))) h

/-- The resulting isomorphism acts on the original relative singular map,
not a proposition introduced to stand for excision. -/
theorem relativeInclusion_isIso_of_smallChains
    (h : QuasiIso (smallSingularChainInclusion U V)) (n : ℕ) :
    IsIso (relativeHomologyMap
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))
      (subspaceInclusion V)
      (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V))
      (subspaceInclusion U) (by rfl) n) := by
  have hq := smallRelativeComparison_quasiIso U V h
  have hi : IsIso (HomologicalComplex.homologyMap (smallRelativeComparison U V) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp
      ((quasiIso_iff _).mp hq n)
  have he : IsIso (HomologicalComplex.homologyMap (smallRelativeExcisionIso U V).hom n) :=
    (smallRelativeHomologyIso U V n).isIso_hom
  unfold relativeHomologyMap
  rw [← smallRelativeExcision_comparison, HomologicalComplex.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ he hi

end

section
open CategoryTheory Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Exactness at the intersection term of the actual small-chain sequence. -/
theorem smallMayerVietoris_exact_at_intersection (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).δ_comp (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₁ (n+1) n rfl

/-- Exactness at the homology of the sum of the two subspace complexes. -/
theorem smallMayerVietoris_exact_at_sum (n : ℕ) :
    ((smallMayerVietorisSequence U V).map
      (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₂ n

theorem homology_biprod_isZero (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (hC : IsZero (C.homology n)) (hD : IsZero (D.homology n)) :
    IsZero ((C ⊞ D).homology n) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hfst : F.map (biprod.fst : C ⊞ D ⟶ C) = 0 := hC.eq_of_tgt _ _
  have hsnd : F.map (biprod.snd : C ⊞ D ⟶ D) = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (C ⊞ D)) = 0
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hfst, hsnd, zero_comp, zero_comp, add_zero]

theorem smallMayerVietoris_sum_isZero [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
  homology_biprod_isZero _ _ n
    (integralSingularHomology_isZero_contractible U n hn)
    (integralSingularHomology_isZero_contractible V n hn)

/-- For two contractible subspaces, the actual small-chain connecting map
is an isomorphism in degrees at least two. Full singular homology still
requires the small-to-full comparison theorem. -/
def smallMayerVietorisBoundaryIso [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallSingularChains U V).homology (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δIso (n+1) n rfl
    (smallMayerVietoris_sum_isZero U V (n+1) (Nat.succ_ne_zero n))
    (smallMayerVietoris_sum_isZero U V n hn)

theorem smallMayerVietorisBoundaryIso_hom [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallMayerVietorisBoundaryIso U V n hn).hom = smallMayerVietorisBoundary U V n := rfl

end

open CategoryTheory Limits
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (U V : Set X) (U' V' : Set Y) (f : C(X,Y))
  (hU : Set.MapsTo f U U') (hV : Set.MapsTo f V V')

/-- The induced map on small chains for a continuous map respecting covers.
The construction uses the proved pushout of actual singular-chain complexes. -/
def smallSingularChainsContinuousMap : smallSingularChains U V ⟶ smallSingularChains U' V' :=
  (smallSingularChains_isPushout U V).desc
    (integralSingularChains.map (subspaceMap U U' f hU) ≫ singularChainsIntoSmallLeft U' V')
    (integralSingularChains.map (subspaceMap V V' f hV) ≫ singularChainsIntoSmallRight U' V')
    (by
      apply (cancel_mono (smallSingularChainInclusion U' V')).mp
      simp only [Category.assoc, singularChainsIntoSmallLeft_inclusion,
        singularChainsIntoSmallRight_inclusion, ← Functor.map_comp]
      rfl)

@[simp] theorem smallSingularChainsContinuousMap_left :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainsContinuousMap U V U' V' f hU hV =
      integralSingularChains.map (subspaceMap U U' f hU) ≫ singularChainsIntoSmallLeft U' V' :=
  (smallSingularChains_isPushout U V).inl_desc _ _ _

@[simp] theorem smallSingularChainsContinuousMap_left_assoc : type_of% (reassoc_of% @smallSingularChainsContinuousMap_left) :=
  @(reassoc_of% @smallSingularChainsContinuousMap_left)

@[simp] theorem smallSingularChainsContinuousMap_right :
    singularChainsIntoSmallRight U V ≫ smallSingularChainsContinuousMap U V U' V' f hU hV =
      integralSingularChains.map (subspaceMap V V' f hV) ≫ singularChainsIntoSmallRight U' V' :=
  (smallSingularChains_isPushout U V).inr_desc _ _ _

@[simp] theorem smallSingularChainsContinuousMap_right_assoc : type_of% (reassoc_of% @smallSingularChainsContinuousMap_right) :=
  @(reassoc_of% @smallSingularChainsContinuousMap_right)

@[simp] theorem smallSingularChainsContinuousMap_inclusion :
    smallSingularChainsContinuousMap U V U' V' f hU hV ≫ smallSingularChainInclusion U' V' =
      smallSingularChainInclusion U V ≫ integralSingularChains.map (TopCat.ofHom f) := by
  apply (smallSingularChains_isPushout U V).hom_ext <;>
    simp [← Functor.map_comp] <;> rfl

@[simp] theorem smallSingularChainsContinuousMap_inclusion_assoc : type_of% (reassoc_of% @smallSingularChainsContinuousMap_inclusion) :=
  @(reassoc_of% @smallSingularChainsContinuousMap_inclusion)

theorem smallSingularChainsContinuousMap_mono (hf : Function.Injective f) :
    Mono (smallSingularChainsContinuousMap U V U' V' f hU hV) := by
  have : Mono (TopCat.ofHom f) := (TopCat.mono_iff_injective _).mpr hf
  have : Mono (integralSingularChains.map (TopCat.ofHom f)) := by
    unfold integralSingularChains
    infer_instance
  exact mono_of_mono_fac (smallSingularChainsContinuousMap_inclusion U V U' V' f hU hV)

/-- Naturality includes the intersection term and the signs of the
Mayer–Vietoris differential. -/
def smallMayerVietorisContinuousMap :
    smallMayerVietorisSequence U V ⟶ smallMayerVietorisSequence U' V' where
  τ₁ := integralSingularChains.map
    (subspaceMap (U ∩ V) (U' ∩ V') f (fun _ hx => ⟨hU hx.1, hV hx.2⟩))
  τ₂ := biprod.map (integralSingularChains.map (subspaceMap U U' f hU))
    (integralSingularChains.map (subspaceMap V V' f hV))
  τ₃ := smallSingularChainsContinuousMap U V U' V' f hU hV
  comm₁₂ := by
    apply biprod.hom_ext <;>
      simp [smallMayerVietorisSequence, CommSq.shortComplex, Category.assoc,
        ← Functor.map_comp] <;> rfl
  comm₂₃ := by
    apply biprod.hom_ext' <;>
      simp [smallMayerVietorisSequence, CommSq.shortComplex]

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/TupleChains.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Tuple chains, subdivision, chain maps, and support control. -/

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Ordered tuples, with deletion and repetition of vertices. -/
def tupleSSet (E : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → E
  map f := ↾fun v => v ∘ f.unop.toOrderHom

abbrev tupleChains (E : Type) := (tupleSSet E).chainComplex (ModuleCat.of ℤ ℤ)
abbrev tupleGen {E : Type} {n : ℕ} (v : Fin (n+1) → E) :
    ModuleCat.of ℤ ℤ ⟶ (tupleChains E).X n := (tupleSSet E).ιChainComplex v

/-- Maps from tuple chains are determined by their values on tuple generators. -/
theorem tupleChains_hom_ext {E : Type} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (tupleChains E).X n ⟶ T}
    (h : ∀ v : Fin (n+1) → E, tupleGen v ≫ f = tupleGen v ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem tupleGen_d {E : Type} {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ (tupleChains E).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • tupleGen (v ∘ i.succAbove) := by
  exact SSet.ιChainComplex_d (tupleSSet E) (ModuleCat.of ℤ ℤ) v

theorem tupleGen_d_assoc : type_of% (reassoc_of% @tupleGen_d) :=
  @(reassoc_of% @tupleGen_d)

/-- Prepending a fixed vertex, extended linearly on actual free chains. -/
def tupleCone {E : Type} (p : E) (n : ℕ) :
    (tupleChains E).X n ⟶ (tupleChains E).X (n+1) :=
  Sigma.desc (fun v => tupleGen (Fin.cons p v))

@[simp] theorem tupleGen_cone {E : Type} (p : E) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ tupleCone p n = tupleGen (Fin.cons p v) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_cone_assoc : type_of% (reassoc_of% @tupleGen_cone) :=
  @(reassoc_of% @tupleGen_cone)

/-- Augmentation of zero-chains. -/
def tupleAugmentation (E : Type) : (tupleChains E).X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Sigma.desc (fun _ => 𝟙 _)

@[simp] theorem tupleGen_augmentation {E : Type} (v : Fin 1 → E) :
    tupleGen v ≫ tupleAugmentation E = 𝟙 _ := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_augmentation_assoc : type_of% (reassoc_of% @tupleGen_augmentation) :=
  @(reassoc_of% @tupleGen_augmentation)

@[simp] theorem tuple_d_augmentation (E : Type) :
    (tupleChains E).d 1 0 ≫ tupleAugmentation E = 0 := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_d]
  simp [Fin.sum_univ_two]

@[simp] theorem tuple_d_augmentation_assoc : type_of% (reassoc_of% @tuple_d_augmentation) :=
  @(reassoc_of% @tuple_d_augmentation)

theorem tupleCone_d_zero {E : Type} (p : E) :
    tupleCone p 0 ≫ (tupleChains E).d 1 0 =
      𝟙 _ - tupleAugmentation E ≫ tupleGen (fun _ : Fin 1 => p) := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  have hzero : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by ext i; simp
  have hone : Fin.cons p v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => p) := by
    ext i
    fin_cases i
    rfl
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • tupleGen (Fin.cons p v ∘ i.succAbove)) = tupleGen v ≫ _
  simp only [Fin.sum_univ_two, hzero, hone, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, Category.comp_id,
    tupleGen_augmentation_assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

theorem tupleCone_d_zero_assoc : type_of% (reassoc_of% @tupleCone_d_zero) :=
  @(reassoc_of% @tupleCone_d_zero)

/-- The cone boundary identity in positive degree. -/
theorem tupleCone_d {E : Type} (p : E) (n : ℕ) :
    tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - (tupleChains E).d (n+1) n ≫ tupleCone p n := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tupleGen_d]
  rw [Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, tupleGen_cone,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  have hzero : Fin.cons p v ∘ (0 : Fin (n+3)).succAbove = v := by
    ext i
    simp
  have hsucc (i : Fin (n+2)) :
      Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp [Function.comp_def]
  simp only [hzero, hsucc, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tupleCone_d_assoc : type_of% (reassoc_of% @tupleCone_d) :=
  @(reassoc_of% @tupleCone_d)

variable {E : Type}

/-- A center is chosen for each positive-dimensional tuple. The chain
identity does not require a metric; barycenters will supply mesh control. -/
def tupleSubdivisionMap (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X n := fun n => match n with
  | 0 => 𝟙 _
  | n+1 => Sigma.desc (fun v => tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n)

@[simp]
theorem tupleSubdivisionMap_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionMap b 0 = 𝟙 _ := rfl

@[simp] theorem tupleGen_subdivision_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionMap b (n+1) =
      tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_subdivision_succ_assoc : type_of% (reassoc_of% @tupleGen_subdivision_succ) :=
  @(reassoc_of% @tupleGen_subdivision_succ)

/-- Subdivision commutes with the actual alternating boundary. -/
theorem tupleSubdivisionMap_d (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionMap b (n+1) ≫ (tupleChains E).d (n+1) n =
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionMap b n := by
  induction n with
  | zero =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [tupleSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [tupleCone_d_zero]
    simp [Preadditive.comp_sub, ← Category.assoc]
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_d, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionMap b (n+1)), ih]
    simp [← Category.assoc]

theorem tupleSubdivisionMap_d_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_d) :=
  @(reassoc_of% @tupleSubdivisionMap_d)

/-- A constructed chain endomorphism, for any supplied centers. -/
def tupleSubdivision (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleChains E ⟶ tupleChains E :=
  ChainComplex.ofHom (tupleSubdivisionMap b) (tupleSubdivisionMap_d b)

/-- The prism is filled by a cone after subtracting its prescribed boundary.
This recursion constructs the homotopy; it is not a homotopy premise. -/
def tupleSubdivisionPrism (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X (n+1) := fun n => match n with
  | 0 => 0
  | n+1 => Sigma.desc (fun v =>
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1))

@[simp]
theorem tupleSubdivisionPrism_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionPrism b 0 = 0 := rfl

@[simp] theorem tupleGen_prism_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionPrism b (n+1) =
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_prism_succ_assoc : type_of% (reassoc_of% @tupleGen_prism_succ) :=
  @(reassoc_of% @tupleGen_prism_succ)

/-- A cone fills every positive-dimensional cycle in tuple chains. -/
theorem tupleCone_cycle (p : E) (n : ℕ) {A : ModuleCat.{0} ℤ}
    (z : A ⟶ (tupleChains E).X (n+1))
    (hz : z ≫ (tupleChains E).d (n+1) n = 0) :
    z ≫ tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) = z := by
  rw [tupleCone_d, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz]
  simp only [zero_comp, sub_zero]

/-- The full positive-degree chain-homotopy equation. -/
theorem tupleSubdivisionPrism_equation (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionPrism b (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - tupleSubdivisionMap b (n+1) -
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n := by
  induction n with
  | zero =>
    have hcycle : (𝟙 _ - tupleSubdivisionMap b 1 -
        (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫
        (tupleChains E).d 1 0 = 0 := by
      rw [tupleSubdivisionPrism_zero, comp_zero, sub_zero, Preadditive.sub_comp,
        Category.id_comp, tupleSubdivisionMap_d, tupleSubdivisionMap_zero, Category.comp_id]
      exact sub_self _
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    change (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
      tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫ _ = _
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
        tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0 =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b 1 -
          (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ 0 _ (by rw [Category.assoc, hcycle, comp_zero])
  | succ n ih =>
    have hcycle :
        (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) ≫
          (tupleChains E).d (n+2) (n+1) = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        tupleSubdivisionMap_d, ih, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.d_comp_d_assoc, zero_comp]
      abel
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+2) -
        tupleGen v ≫ (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1) =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ (n+1) _ (by rw [Category.assoc, hcycle, comp_zero])

def chainHomotopyOfComponents {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n+1))
    (hzero : f.f 0 = h 0 ≫ Q.d 1 0 + g.f 0)
    (hsucc : ∀ n, f.f (n+1) = P.d (n+1) n ≫ h n +
      h (n+1) ≫ Q.d (n+2) (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1 = j then h i ≫ eqToHom (congrArg Q.X e) else 0
  zero i j h' := by simp_all [ComplexShape.down_Rel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id, zero_add] using hzero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id] using hsucc n

/-- Subdivision is chain homotopic to the identity. -/
def tupleSubdivisionHomotopy (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    Homotopy (𝟙 (tupleChains E)) (tupleSubdivision b) :=
  chainHomotopyOfComponents _ _ (tupleSubdivisionPrism b)
    (by simp [tupleSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + tupleSubdivisionMap b (n+1)
      rw [tupleSubdivisionPrism_equation]
      abel)

end

variable {E F : Type}

/-- Applying a function to each vertex defines a simplicial map. -/
def tupleSSetMap (f : E → F) : tupleSSet E ⟶ tupleSSet F where
  app _ := ↾fun v => f ∘ v

abbrev tupleChainMap (f : E → F) : tupleChains E ⟶ tupleChains F :=
  SSet.chainComplexMap (tupleSSetMap f) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_map (f : E → F) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ (tupleChainMap f).f n = tupleGen (f ∘ v) := by
  exact SSet.ι_chainComplexMap_f (X := tupleSSet E) (Y := tupleSSet F)
    (f := tupleSSetMap f) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_map_assoc : type_of% (reassoc_of% @tupleGen_map) :=
  @(reassoc_of% @tupleGen_map)

theorem tupleCone_map (f : E → F) (p : E) (n : ℕ) :
    tupleCone p n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleCone (f p) n := by
  apply tupleChains_hom_ext
  intro v
  simp only [← Category.assoc, tupleGen_cone, tupleGen_map, Fin.comp_cons]

theorem tupleCone_map_assoc : type_of% (reassoc_of% @tupleCone_map) :=
  @(reassoc_of% @tupleCone_map)

/-- Naturality of subdivision for center-preserving vertex maps. -/
theorem tupleSubdivisionMap_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionMap b n ≫ (tupleChainMap f).f n =
      (tupleChainMap f).f n ≫ tupleSubdivisionMap c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc (tupleSubdivisionMap b n), ih]
    simp only [Category.assoc, ← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ]

theorem tupleSubdivisionMap_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_naturality) :=
  @(reassoc_of% @tupleSubdivisionMap_naturality)

/-- The explicit subdivision homotopy has the same naturality. -/
theorem tupleSubdivisionPrism_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionPrism b n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleSubdivisionPrism c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc]
    simp only [Preadditive.sub_comp, Category.assoc,
      tupleSubdivisionMap_naturality b c f hb, ih]
    simp only [← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ, tupleGen_subdivision_succ_assoc, Category.assoc, tupleGen_prism_succ,
      Preadditive.sub_comp, Category.assoc]

theorem tupleSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionPrism_naturality) :=
  @(reassoc_of% @tupleSubdivisionPrism_naturality)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section
variable {E F : Type}

/-- Integral chains spanned by tuples satisfying a specified support condition. -/
def tupleChainSpan {n : ℕ} (P : (Fin (n+1) → E) → Prop) :
    Submodule ℤ ((tupleChains E).X n) :=
  Submodule.span ℤ {c | ∃ v, P v ∧ c = tupleGen v (1 : ℤ)}

theorem tupleGen_mem_span {n : ℕ} {P : (Fin (n+1) → E) → Prop}
    (v : Fin (n+1) → E) (hv : P v) : tupleGen v (1 : ℤ) ∈ tupleChainSpan P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- To control a linear operator on supported chains, it suffices to control
each supported generator. -/
theorem tupleChainSpan_map {n m : ℕ} {P : (Fin (n+1) → E) → Prop}
    {Q : (Fin (m+1) → F) → Prop}
    (L : (tupleChains E).X n ⟶ (tupleChains F).X m)
    (hL : ∀ v, P v → L (tupleGen v (1 : ℤ)) ∈ tupleChainSpan Q)
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) : L c ∈ tupleChainSpan Q := by
  have h : tupleChainSpan P ≤ (tupleChainSpan Q).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro c ⟨v, hv, rfl⟩
    exact hL v hv
  exact h hc

theorem tupleChainSpan_mono {n : ℕ} {P Q : (Fin (n+1) → E) → Prop}
    (h : ∀ v, P v → Q v) : tupleChainSpan P ≤ tupleChainSpan Q := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  exact tupleGen_mem_span v (h v hv)

/-- Coning preserves the support condition exactly when prepending its
vertex preserves the generator condition. -/
theorem tupleCone_mem_span {n : ℕ} (p : E)
    {P : (Fin (n+1) → E) → Prop} {Q : (Fin (n+2) → E) → Prop}
    (h : ∀ v, P v → Q (Fin.cons p v))
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) :
    tupleCone p n c ∈ tupleChainSpan Q := by
  apply tupleChainSpan_map (tupleCone p n) (fun v hv => ?_) hc
  change (tupleGen v ≫ tupleCone p n) (1 : ℤ) ∈ _
  rw [tupleGen_cone]
  exact tupleGen_mem_span _ (h v hv)

/-- The recursive subdivision formula evaluated as an actual chain. -/
theorem tupleSubdivision_gen_value (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleSubdivisionMap b (n+1) (tupleGen v (1 : ℤ)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        tupleCone (b n v) n (tupleSubdivisionMap b n (tupleGen (v ∘ i.succAbove) (1 : ℤ))) := by
  change (tupleGen v ≫ tupleSubdivisionMap b (n+1)) (1 : ℤ) = _
  rw [tupleGen_subdivision_succ, ← Category.assoc, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  change ((∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (tupleGen (v ∘ i.succAbove) ≫ tupleSubdivisionMap b n ≫ tupleCone (b n v) n)).hom) (1 : ℤ) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    ModuleCat.hom_comp]

  apply Finset.sum_congr rfl
  intro i hi
  rfl

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Simplex.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Affine simplex chains, mesh geometry, and universal subdivision. -/

section
open CategoryTheory Limits AlgebraicTopology Simplicial

/-- Affine interpolation of vertices in an actual standard simplex. -/
def simplexCombination {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) : stdSimplex ℝ κ :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ κ).sum_mem (fun i _ => t.2.1 i)
      t.2.2 (fun i _ => (v i).property)⟩

@[simp]
theorem simplexCombination_coe {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    (simplexCombination v t).val = ∑ index, t.val index • (v index).val := rfl

/-- Interpolation is continuous in the barycentric coordinates. -/
def simplexCombinationMap {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) : C(stdSimplex ℝ ι, stdSimplex ℝ κ) :=
  ⟨simplexCombination v, by
    apply (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff).mpr
    change Continuous (fun point => (simplexCombination v point).val)
    simp only [simplexCombination_coe]
    apply continuous_finsetSum
    intro index _
    exact ((continuous_apply index).comp continuous_subtype_val).smul continuous_const⟩

@[simp]
theorem simplexCombination_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → stdSimplex ℝ κ) (i : ι) :
    simplexCombination v (stdSimplex.single i) = v i := by
  apply Subtype.ext
  simp only [simplexCombination_coe, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp]
theorem simplexCombination_vertices {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : stdSimplex ℝ ι) : simplexCombination stdSimplex.single t = t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- Interpolation intertwines vertex reindexing with the genuine
standard-simplex map, including all cofaces. -/
theorem simplexCombination_reindex {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → stdSimplex ℝ μ) (f : ι → κ) (t : stdSimplex ℝ ι) :
    simplexCombination (v ∘ f) t = simplexCombination v (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  rw [simplexCombination_coe, simplexCombination_coe]
  change (∑ i, t.val i • (v (f i)).val) =
    ∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • (v j).val
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_smul]
  trans ∑ j, ∑ i ∈ Finset.univ.filter (fun i' => f i' = j), t.val i • (v (f i)).val
  · exact (Finset.sum_fiberwise Finset.univ f _).symm
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- Affine maps of the target simplex commute with interpolation. -/
theorem simplexCombination_map {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : ι → stdSimplex ℝ κ) (f : κ → μ) (t : stdSimplex ℝ ι) :
    stdSimplex.map f (simplexCombination v t) =
      simplexCombination (stdSimplex.map f ∘ v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (simplexCombination v t).val =
    (simplexCombination (stdSimplex.map f ∘ v) t).val
  rw [simplexCombination_coe, simplexCombination_coe, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (FunOnFinite.linearMap ℝ ℝ f) _ _

/-- Barycenter of a tuple in the ambient standard simplex. -/
def simplexTupleCenter {κ : Type} [Fintype κ] (n : ℕ)
    (v : Fin (n+2) → stdSimplex ℝ κ) : stdSimplex ℝ κ :=
  simplexCombination v stdSimplex.barycenter

@[simp]
theorem simplexTupleCenter_map {κ μ : Type} [Fintype κ] [Fintype μ]
    (f : κ → μ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) :
    stdSimplex.map f (simplexTupleCenter n v) =
      simplexTupleCenter n (stdSimplex.map f ∘ v) :=
  simplexCombination_map v f _

/-- A convex combination stays within any common distance bound from a point. -/
theorem simplexCombination_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) (p : stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i, dist (v i) p ≤ D) :
    dist (simplexCombination v t) p ≤ D := by
  have he : (simplexCombination v t).val - p.val =
      ∑ i, t.val i • ((v i).val - p.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul,
      simplexCombination_coe]
  change ‖(simplexCombination v t).val - p.val‖ ≤ D
  rw [he]
  calc
    ‖∑ i, t.val i • ((v i).val - p.val)‖ ≤
      ∑ i, ‖t.val i • ((v i).val - p.val)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (v i) p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 i)]
      rfl
    _ ≤ ∑ i, t.val i * D :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (t.2.1 i))
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Affine interpolation cannot increase a bound on pairwise vertex distances. -/
theorem simplexCombination_pair_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (s t : stdSimplex ℝ ι)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexCombination v s) (simplexCombination v t) ≤ D := by
  apply simplexCombination_dist_le
  intro i
  rw [dist_comm]
  exact simplexCombination_dist_le v t (v i) D (fun j => hv j i)

/-- Averaging N vertices has distance at most (N-1)/N times the original
mesh from every vertex. This includes repeated vertices. -/
theorem simplexTupleCenter_vertex_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (D : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (n+2)) :
    dist (simplexTupleCenter n v) (v j) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have he : (simplexTupleCenter n v).val - (v j).val =
      (n+2 : ℝ)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    simp only [simplexTupleCenter, simplexCombination_coe, stdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [ne_of_gt hn]
  change ‖(simplexTupleCenter n v).val - (v j).val‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+1 : ℝ) * D := by
    calc
      ‖∑ i, ((v i).val - (v j).val)‖ ≤
        ∑ i, ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n+2), if i = j then 0 else D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i; simp
        · have distance_bound : ‖(v i).val - (v j).val‖ ≤ D := hv i j
          simpa [h] using distance_bound
      _ = (n+1 : ℝ) * D := by
        have hh (i : Fin (n+2)) : (if i = j then 0 else D) = D - (if i = j then D else 0) := by
          split_ifs <;> simp
        simp_rw [hh]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
  calc
    (n+2 : ℝ)⁻¹ * ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+2 : ℝ)⁻¹ * ((n+1) * D) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by ring

/-- Every point of the old affine simplex is close to its barycenter with
the strict dimension-dependent contraction factor. -/
theorem simplexTupleCenter_combination_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (t : stdSimplex ℝ (Fin (n+2)))
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexTupleCenter n v) (simplexCombination v t) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  rw [dist_comm]
  exact simplexCombination_dist_le v t _ _ (fun i => by
    rw [dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i)

abbrev standardSimplexSpace (k : ℕ) : TopCat.{0} :=
  TopCat.of (stdSimplex ℝ (Fin (k+1)))

/-- A continuous simplex as an element of the library singular set. -/
def singularSimplexOfMap {X : TopCat.{0}} {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n+1)), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X _).symm f

abbrev singularGen {X : TopCat.{0}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularChains.obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ

/-- Maps from singular chains are determined by their values on singular simplices. -/
theorem singularChains_hom_ext {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularChains.obj X).X n ⟶ T}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ ≫ f = singularGen σ ≫ g) :
    f = g := SSet.chainComplex_hom_ext h

/-- Interpolation into actual singular simplices, in every degree. -/
def simplexAffineSSet (k : ℕ) :
    tupleSSet (stdSimplex ℝ (Fin (k+1))) ⟶ TopCat.toSSet.obj (standardSimplexSpace k) where
  app n := ↾fun v => singularSimplexOfMap (simplexCombinationMap v)
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (v ∘ f.unop.toOrderHom) t =
      simplexCombination v (stdSimplex.map f.unop.toOrderHom t)
    exact simplexCombination_reindex v f.unop.toOrderHom t

abbrev simplexAffineChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  SSet.chainComplexMap (simplexAffineSSet k) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_affine {k n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (k+1))) :
    tupleGen v ≫ (simplexAffineChains k).f n =
      singularGen (singularSimplexOfMap (simplexCombinationMap v)) :=
  SSet.ι_chainComplexMap_f (X := tupleSSet _) (Y := TopCat.toSSet.obj _)
    (f := simplexAffineSSet k) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_affine_assoc : type_of% (reassoc_of% @tupleGen_affine) :=
  @(reassoc_of% @tupleGen_affine)

def standardSimplexMap {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    standardSimplexSpace k ⟶ standardSimplexSpace l :=
  TopCat.ofHom ⟨stdSimplex.map f, stdSimplex.continuous_map (S := ℝ) f⟩

/-- Interpolation is natural in affine maps of ambient simplex coordinates. -/
theorem simplexAffineSSet_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleSSetMap (stdSimplex.map f) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (standardSimplexMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro t
  change simplexCombination (stdSimplex.map f ∘ v) t =
    stdSimplex.map f (simplexCombination v t)
  exact (simplexCombination_map v f t).symm

theorem simplexAffineChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexAffineSSet_naturality]

theorem simplexAffineChains_naturality_assoc : type_of% (reassoc_of% @simplexAffineChains_naturality) :=
  @(reassoc_of% @simplexAffineChains_naturality)

/-- The identity simplex is the interpolation of its actual vertices. -/
@[simp] theorem tupleGen_vertices_affine (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) ≫ (simplexAffineChains n).f n =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  rw [tupleGen_affine]
  congr 2
  apply ContinuousMap.ext
  intro t
  exact simplexCombination_vertices t

@[simp] theorem tupleGen_vertices_affine_assoc : type_of% (reassoc_of% @tupleGen_vertices_affine) :=
  @(reassoc_of% @tupleGen_vertices_affine)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Barycentric subdivision followed by actual affine singular interpolation. -/
def simplexSubdivisionChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k

/-- The corresponding interpolated chain homotopy components. -/
def simplexSubdivisionPrism (k n : ℕ) :
    (tupleChains (stdSimplex ℝ (Fin (k+1)))).X n ⟶
      (integralSingularChains.obj (standardSimplexSpace k)).X (n+1) :=
  tupleSubdivisionPrism simplexTupleCenter n ≫ (simplexAffineChains k).f (n+1)

theorem simplexSubdivisionChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexSubdivisionChains l =
      simplexSubdivisionChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (tupleChainMap (stdSimplex.map f)).f n ≫
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains l).f n =
    (tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n) ≫ _
  rw [← Category.assoc, ← tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f n) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionChains_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionChains_naturality) :=
  @(reassoc_of% @simplexSubdivisionChains_naturality)

theorem simplexSubdivisionPrism_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) (n : ℕ) :
    (tupleChainMap (stdSimplex.map f)).f n ≫ simplexSubdivisionPrism l n =
      simplexSubdivisionPrism k n ≫ (integralSingularChains.map (standardSimplexMap f)).f (n+1) := by
  unfold simplexSubdivisionPrism
  rw [← Category.assoc, ← tupleSubdivisionPrism_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f (n+1)) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionPrism_naturality) :=
  @(reassoc_of% @simplexSubdivisionPrism_naturality)

/-- The subdivided universal identity simplex, as a chain in that same simplex. -/
def universalSubdivision (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X n :=
  tupleGen stdSimplex.single ≫ (simplexSubdivisionChains n).f n

def universalSubdivisionPrism (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X (n+1) :=
  tupleGen stdSimplex.single ≫ simplexSubdivisionPrism n n

theorem universalSubdivision_boundary (n : ℕ) :
    universalSubdivision (n+1) ≫ (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivision n ≫ (integralSingularChains.map (standardSimplexMap i.succAbove)).f n) := by
  unfold universalSubdivision
  rw [Category.assoc, (simplexSubdivisionChains (n+1)).comm, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrArg (fun g => g.f n) (simplexSubdivisionChains_naturality i.succAbove)
  change _ ≫ _ = _ ≫ _ at h
  rw [← h, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

theorem universalSubdivision_boundary_assoc : type_of% (reassoc_of% @universalSubdivision_boundary) :=
  @(reassoc_of% @universalSubdivision_boundary)

@[simp]
theorem universalSubdivision_zero :
    universalSubdivision 0 = singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  change tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter 0 ≫ _ = _
  rw [tupleSubdivisionMap_zero, Category.id_comp, tupleGen_vertices_affine]

@[simp]
theorem universalSubdivisionPrism_zero : universalSubdivisionPrism 0 = 0 := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  rw [tupleSubdivisionPrism_zero, zero_comp, comp_zero]

/-- The boundary of the universal prism includes the lower-dimensional prisms
on every oriented face. -/
theorem universalSubdivisionPrism_boundary (n : ℕ) :
    universalSubdivisionPrism (n+1) ≫
      (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+2) (n+1) =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) - universalSubdivision (n+1) -
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivisionPrism n ≫
          (integralSingularChains.map (standardSimplexMap i.succAbove)).f (n+1)) := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  simp only [Category.assoc]
  rw [(simplexAffineChains (n+1)).comm, ← Category.assoc (tupleSubdivisionPrism _ _),
    tupleSubdivisionPrism_equation]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    tupleGen_vertices_affine]
  change _ - universalSubdivision (n+1) - _ = _
  congr 1
  rw [← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change tupleGen _ ≫ simplexSubdivisionPrism (n+1) n =
    tupleGen _ ≫ simplexSubdivisionPrism n n ≫ _
  rw [← simplexSubdivisionPrism_naturality, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Subdivision.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Singular subdivision, small-chain homotopies, and iterated mesh bounds. -/

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {κ : Type} [Fintype κ]

/-- The ambient convex hull of a tuple's vertices. -/
def simplexTupleHull {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) : Set (κ → ℝ) :=
  convexHull ℝ (Set.range (fun index => (v index).val))

theorem simplexTupleHull_vertex {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (i : Fin (n+1)) :
    (v i).val ∈ simplexTupleHull v := subset_convexHull ℝ _ (Set.mem_range_self i)

theorem simplexTupleHull_face {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) (i : Fin (n+2)) :
    simplexTupleHull (v ∘ i.succAbove) ⊆ simplexTupleHull v := by
  apply convexHull_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem simplexTupleCenter_mem_hull {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) :
    (simplexTupleCenter n v).val ∈ simplexTupleHull v := by
  simp only [simplexTupleCenter, simplexCombination_coe]
  apply (convex_convexHull ℝ _).sum_mem
  · intro index _
    exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.1 index)
  · exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.2)
  · intro index _
    exact simplexTupleHull_vertex v index

/-- The barycenter contraction estimate holds on the entire old convex hull. -/
theorem simplexTupleCenter_hull_dist_le {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x : stdSimplex ℝ κ) (hx : x.val ∈ simplexTupleHull v) :
    dist (simplexTupleCenter n v) x ≤ ((n+1 : ℝ)/(n+2))*D := by
  have hs : simplexTupleHull v ⊆
      Metric.closedBall (simplexTupleCenter n v).val (((n+1 : ℝ)/(n+2))*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i
  exact (dist_comm _ _).le.trans (hs hx)

/-- Support condition recording both the original hull and the new mesh. -/
def tupleHullMesh {n m : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (D : ℝ)
    (w : Fin (m+1) → stdSimplex ℝ κ) : Prop :=
  (∀ i, (w i).val ∈ simplexTupleHull v) ∧ ∀ i j, dist (w i) (w j) ≤ D

/-- Every simplex in one barycentric subdivision has mesh at most n/(n+1)
times the old vertex mesh. Support is expressed in the actual free chain group. -/
theorem tupleSubdivision_mesh (n : ℕ) (v : Fin (n+1) → stdSimplex ℝ κ)
    (D : ℝ) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    tupleSubdivisionMap simplexTupleCenter n (tupleGen v (1 : ℤ)) ∈
      tupleChainSpan (tupleHullMesh v (((n : ℝ)/(n+1))*D)) := by
  induction n with
  | zero =>
    rw [tupleSubdivisionMap_zero]
    apply tupleGen_mem_span
    constructor
    · exact simplexTupleHull_vertex v
    · intro i j
      have he : i = j := Fin.ext (by omega)
      simp [he]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [tupleSubdivision_gen_value]
    apply Submodule.sum_mem
    intro i hi
    refine (tupleChainSpan (tupleHullMesh v (((n+1 : ℝ)/(n+2))*D))).toAddSubgroup.zsmul_mem ?_ ((-1 : ℤ)^i.val)
    apply tupleCone_mem_span (simplexTupleCenter n v) (P := tupleHullMesh (v ∘ i.succAbove) (((n : ℝ)/(n+1))*D))
      (fun w hw => ?_) (ih (v ∘ i.succAbove) (fun a b => hv _ _))
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact simplexTupleCenter_mem_hull v
      | succ j => exact simplexTupleHull_face v i (hw.1 j)
    · have hfactor : ((n : ℝ)/(n+1))*D ≤ ((n+1 : ℝ)/(n+2))*D := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp only [dist_self]; positivity
        | succ b =>
          exact simplexTupleCenter_hull_dist_le v D hv (w b) (simplexTupleHull_face v i (hw.1 b))
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact simplexTupleCenter_hull_dist_le v D hv (w a) (simplexTupleHull_face v i (hw.1 a))
        | succ b => exact (hw.2 a b).trans hfactor

end

section

/-- The actual map represented by a singular simplex, with unlifted domain. -/
def singularSimplexTopMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : standardSimplexSpace n ⟶ X :=
  TopCat.ofHom (TopCat.toSSetObjEquiv X _ σ)

@[simp] theorem singularGen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ (integralSingularChains.map f).f n =
      singularGen ((TopCat.toSSet.map f).app _ σ) :=
  SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem singularGen_map_assoc : type_of% (reassoc_of% @singularGen_map) :=
  @(reassoc_of% @singularGen_map)

theorem singularGen_boundary {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    singularGen σ ≫ (integralSingularChains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • singularGen ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ) (x := σ)

theorem singularGen_boundary_assoc : type_of% (reassoc_of% @singularGen_boundary) :=
  @(reassoc_of% @singularGen_boundary)

@[simp]
theorem singularSimplexTopMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexTopMap ((TopCat.toSSet.obj X).δ i σ) =
      standardSimplexMap i.succAbove ≫ singularSimplexTopMap σ := rfl

@[simp]
theorem singularSimplexTopMap_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app _ σ) = singularSimplexTopMap σ ≫ f := rfl

@[simp] theorem singularGen_identity_map {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen (singularSimplexOfMap (ContinuousMap.id _)) ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ := by
  rw [singularGen_map]
  congr 1

@[simp] theorem singularGen_identity_map_assoc : type_of% (reassoc_of% @singularGen_identity_map) :=
  @(reassoc_of% @singularGen_identity_map)

/-- Barycentric subdivision on the existing integral singular chains. -/
def singularSubdivisionMap (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f n)

@[simp] theorem singularGen_subdivision {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionMap X n = universalSubdivision n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_subdivision_assoc : type_of% (reassoc_of% @singularGen_subdivision) :=
  @(reassoc_of% @singularGen_subdivision)

theorem singularSubdivisionMap_d (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionMap X (n+1) ≫ (integralSingularChains.obj X).d (n+1) n =
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionMap X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_subdivision, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivision_boundary]
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_subdivision,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem singularSubdivisionMap_d_assoc : type_of% (reassoc_of% @singularSubdivisionMap_d) :=
  @(reassoc_of% @singularSubdivisionMap_d)

/-- Constructed chain endomorphism, with no subdivision or excision hypothesis. -/
def singularSubdivision (X : TopCat.{0}) :
    integralSingularChains.obj X ⟶ integralSingularChains.obj X :=
  ChainComplex.ofHom (singularSubdivisionMap X) (singularSubdivisionMap_d X)

theorem singularSubdivision_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChains.map f ≫ singularSubdivision Y =
      singularSubdivision X ≫ integralSingularChains.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply singularChains_hom_ext
  intro σ
  change singularGen σ ≫ (integralSingularChains.map f).f n ≫ singularSubdivisionMap Y n =
    singularGen σ ≫ singularSubdivisionMap X n ≫ (integralSingularChains.map f).f n
  simp only [singularGen_map_assoc, singularGen_subdivision, singularGen_subdivision_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivision_naturality_assoc : type_of% (reassoc_of% @singularSubdivision_naturality) :=
  @(reassoc_of% @singularSubdivision_naturality)

/-- The universal prism transported along each actual singular simplex. -/
def singularSubdivisionPrism (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1))

@[simp] theorem singularGen_prism {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionPrism X n = universalSubdivisionPrism n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_prism_assoc : type_of% (reassoc_of% @singularGen_prism) :=
  @(reassoc_of% @singularGen_prism)

@[simp]
theorem singularSubdivisionPrism_zero (X : TopCat.{0}) : singularSubdivisionPrism X 0 = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_prism, universalSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

@[simp]
theorem singularSubdivisionMap_zero (X : TopCat.{0}) : singularSubdivisionMap X 0 = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_subdivision, universalSubdivision_zero, singularGen_identity_map]
  exact (Category.comp_id _).symm

/-- The chain homotopy equation on actual singular chains in all positive degrees. -/
theorem singularSubdivisionPrism_equation (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionPrism X (n+1) ≫ (integralSingularChains.obj X).d (n+2) (n+1) =
      𝟙 _ - singularSubdivisionMap X (n+1) -
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionPrism X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_prism, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivisionPrism_boundary]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    singularGen_identity_map, singularGen_subdivision]
  congr 1
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_prism,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

/-- An explicit homotopy between the identity and barycentric subdivision. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (integralSingularChains.obj X)) (singularSubdivision X) :=
  chainHomotopyOfComponents _ _ (singularSubdivisionPrism X)
    (by simp [singularSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + singularSubdivisionMap X (n+1)
      rw [singularSubdivisionPrism_equation]
      abel)

theorem singularSubdivisionPrism_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (integralSingularChains.map f).f n ≫ singularSubdivisionPrism Y n =
      singularSubdivisionPrism X n ≫ (integralSingularChains.map f).f (n+1) := by
  apply singularChains_hom_ext
  intro σ
  simp only [singularGen_map_assoc, singularGen_prism, singularGen_prism_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @singularSubdivisionPrism_naturality) :=
  @(reassoc_of% @singularSubdivisionPrism_naturality)

/-- Subdivision acts as the identity on actual integral singular homology. -/
theorem singularSubdivision_homologyMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivision X) n = 𝟙 _ := by
  rw [← (singularSubdivisionHomotopy X).homologyMap_eq, HomologicalComplex.homologyMap_id]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every singular simplex inside the image of a small simplex remains small.
The statement uses the entire simplex image, so it also controls the prism. -/
theorem smallSimplex_carrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    SSet.Subcomplex.range (TopCat.toSSet.map (singularSimplexTopMap σ.val)) ≤
      singularSubset U ⊔ singularSubset V := by
  intro m τ hτ
  obtain ⟨η, rfl⟩ := hτ
  have hσ := (mem_smallSingularSet_iff U V _ σ.val).mp σ.property
  rw [mem_smallSingularSet_iff]
  rcases hσ with hσ | hσ
  · left
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))
  · right
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))

def smallSimplexCarrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    TopCat.toSSet.obj (standardSimplexSpace n) ⟶ smallSingularSet U V :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexTopMap σ.val))
    (smallSimplex_carrier U V σ)

def smallSimplexChains {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    integralSingularChains.obj (standardSimplexSpace n) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (smallSimplexCarrier U V σ)

@[simp] theorem smallSimplexChains_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSimplexChains U V σ ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (singularSimplexTopMap σ.val) := by
  erw [smallSimplexChains, smallSingularChainInclusion, ← Functor.map_comp]
  rfl

@[simp] theorem smallSimplexChains_inclusion_assoc : type_of% (reassoc_of% @smallSimplexChains_inclusion) :=
  @(reassoc_of% @smallSimplexChains_inclusion)

abbrev smallSingularGen {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChains U V).X n :=
  (smallSingularSet U V).ιChainComplex σ

/-- Maps from small chains are determined by their values on small singular simplices. -/
theorem smallSingularChains_hom_ext {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (smallSingularChains U V).X n ⟶ T}
    (h : ∀ σ : (smallSingularSet U V) _⦋n⦌,
      smallSingularGen U V σ ≫ f = smallSingularGen U V σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

@[simp] theorem smallSingularGen_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ (smallSingularChainInclusion U V).f n = singularGen σ.val :=
  SSet.ι_chainComplexMap_f (X := smallSingularSet U V) (Y := TopCat.toSSet.obj _)
    (f := (singularSubset U ⊔ singularSubset V).ι) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem smallSingularGen_inclusion_assoc : type_of% (reassoc_of% @smallSingularGen_inclusion) :=
  @(reassoc_of% @smallSingularGen_inclusion)

/-- Subdivision restricted to the actual small chain groups. -/
def smallSubdivisionMap (n : ℕ) : (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫ (smallSimplexChains U V σ).f n)

/-- The prism restricted to the same small chain groups. -/
def smallSubdivisionPrism (n : ℕ) :
    (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1))

@[simp] theorem smallGen_subdivision {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionMap U V n =
      universalSubdivision n ≫ (smallSimplexChains U V σ).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_subdivision_assoc : type_of% (reassoc_of% @smallGen_subdivision) :=
  @(reassoc_of% @smallGen_subdivision)

@[simp] theorem smallGen_prism {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionPrism U V n =
      universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_prism_assoc : type_of% (reassoc_of% @smallGen_prism) :=
  @(reassoc_of% @smallGen_prism)

theorem smallSubdivisionMap_inclusion (n : ℕ) :
    smallSubdivisionMap U V n ≫ (smallSingularChainInclusion U V).f n =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionMap (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_subdivision, Category.assoc]
  have h := congrArg (fun f => f.f n) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_subdivision]

theorem smallSubdivisionMap_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionMap_inclusion) :=
  @(reassoc_of% @smallSubdivisionMap_inclusion)

theorem smallSubdivisionPrism_inclusion (n : ℕ) :
    smallSubdivisionPrism U V n ≫ (smallSingularChainInclusion U V).f (n+1) =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionPrism (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_prism, Category.assoc]
  have h := congrArg (fun f => f.f (n+1)) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_prism]

theorem smallSubdivisionPrism_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionPrism_inclusion) :=
  @(reassoc_of% @smallSubdivisionPrism_inclusion)

/-- The restriction remains a chain map, proved by injectivity of inclusion. -/
theorem smallSubdivisionMap_d (n : ℕ) :
    smallSubdivisionMap U V (n+1) ≫ (smallSingularChains U V).d (n+1) n =
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionMap U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f n)).mp
  simp only [Category.assoc, ← (smallSingularChainInclusion U V).comm_assoc,
    ← (smallSingularChainInclusion U V).comm, smallSubdivisionMap_inclusion,
    smallSubdivisionMap_inclusion_assoc, singularSubdivisionMap_d]

def smallSubdivision : smallSingularChains U V ⟶ smallSingularChains U V :=
  ChainComplex.ofHom (smallSubdivisionMap U V) (smallSubdivisionMap_d U V)

end

section

/-- Composition of affine interpolations is affine interpolation of the images. -/
theorem simplexCombination_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : κ → stdSimplex ℝ μ) (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    simplexCombination w (simplexCombination v t) =
      simplexCombination (simplexCombination w ∘ v) t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

@[simp]
theorem simplexTupleCenter_combination {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → stdSimplex ℝ κ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ ι) :
    simplexCombination w (simplexTupleCenter n v) =
      simplexTupleCenter n (simplexCombination w ∘ v) :=
  simplexCombination_assoc w v _

/-- Naturality of interpolation for all affine simplex maps, not only cofaces. -/
theorem simplexAffineChains_combination {k l : ℕ}
    (v : Fin (k+1) → stdSimplex ℝ (Fin (l+1))) :
    tupleChainMap (simplexCombination v) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v)) := by
  have hs : tupleSSetMap (simplexCombination v) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (TopCat.ofHom (simplexCombinationMap v)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro w
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (simplexCombination v ∘ w) t = simplexCombination v (simplexCombination w t)
    exact (simplexCombination_assoc v w t).symm
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, hs]

/-- Interpolation intertwines tuple subdivision with singular subdivision.
This is needed for iterating the geometric mesh estimate. -/
theorem simplexAffineChains_subdivision (k : ℕ) :
    simplexAffineChains k ≫ singularSubdivision (standardSimplexSpace k) =
      tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply tupleChains_hom_ext
  intro v
  change tupleGen v ≫ (simplexAffineChains k).f n ≫ singularSubdivisionMap _ n =
    tupleGen v ≫ tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n
  rw [tupleGen_affine_assoc, singularGen_subdivision]
  change universalSubdivision n ≫
    (integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v))).f n = _
  unfold universalSubdivision simplexSubdivisionChains
  change (tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter n ≫
    (simplexAffineChains n).f n) ≫ _ = _
  have ha := congrArg (fun f => f.f n) (simplexAffineChains_combination v)
  change _ ≫ _ = _ ≫ _ at ha
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc (tupleSubdivisionMap simplexTupleCenter n),
    tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_combination v)]
  simp only [Category.assoc, tupleGen_map_assoc]
  have hv : simplexCombination v ∘ stdSimplex.single = v := by
    funext i
    exact simplexCombination_vertex v i
  rw [hv]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

@[simp]
theorem smallSubdivisionMap_zero : smallSubdivisionMap U V 0 = 𝟙 _ := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 0)).mp
  rw [smallSubdivisionMap_inclusion, singularSubdivisionMap_zero]
  simp only [Category.comp_id, Category.id_comp]

@[simp]
theorem smallSubdivisionPrism_zero : smallSubdivisionPrism U V 0 = 0 := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 1)).mp
  rw [smallSubdivisionPrism_inclusion, singularSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

/-- The homotopy equation also holds before inclusion into full chains. -/
theorem smallSubdivisionPrism_equation (n : ℕ) :
    smallSubdivisionPrism U V (n+1) ≫ (smallSingularChains U V).d (n+2) (n+1) =
      𝟙 _ - smallSubdivisionMap U V (n+1) -
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionPrism U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f (n+1))).mp
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (smallSingularChainInclusion U V).comm,
    smallSubdivisionPrism_inclusion_assoc, smallSubdivisionMap_inclusion,
    smallSubdivisionPrism_inclusion, singularSubdivisionPrism_equation,
    Preadditive.comp_sub, Category.comp_id]
  rw [(smallSingularChainInclusion U V).comm_assoc]

def smallSubdivisionHomotopy : Homotopy (𝟙 (smallSingularChains U V)) (smallSubdivision U V) :=
  chainHomotopyOfComponents _ _ (smallSubdivisionPrism U V)
    (by simp [smallSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + smallSubdivisionMap U V (n+1)
      rw [smallSubdivisionPrism_equation]
      abel)

/-- Small-chain subdivision induces the identity on homology, without any
cover hypothesis. Comparison to full homology still needs eventual smallness. -/
theorem smallSubdivision_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallSubdivision U V) n = 𝟙 _ := by
  rw [← (smallSubdivisionHomotopy U V).homologyMap_eq, HomologicalComplex.homologyMap_id]

theorem smallSubdivision_inclusion :
    smallSubdivision U V ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ singularSubdivision (TopCat.of X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSubdivisionMap_inclusion U V n

theorem smallSubdivision_inclusion_assoc : type_of% (reassoc_of% @smallSubdivision_inclusion) :=
  @(reassoc_of% @smallSubdivision_inclusion)

end

variable {κ : Type} [Fintype κ]

def tupleMeshSpan (n : ℕ) (D : ℝ) :
    Submodule ℤ ((tupleChains (stdSimplex ℝ κ)).X n) :=
  tupleChainSpan (fun v => ∀ i j, dist (v i) (v j) ≤ D)

/-- Subdivision contracts the mesh of an arbitrary supported affine chain. -/
theorem tupleSubdivision_mem_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) :
    tupleSubdivisionMap simplexTupleCenter n c ∈ tupleMeshSpan n (((n : ℝ)/(n+1))*D) := by
  refine tupleChainSpan_map (tupleSubdivisionMap simplexTupleCenter n) (fun v hv => ?_) hc
  exact tupleChainSpan_mono (fun w hw => hw.2) (tupleSubdivision_mesh n v D hD hv)

/-- Actual geometric decay for every iterated barycentric subdivision,
including repeated or degenerate vertices and the degree-zero case. -/
theorem tupleSubdivision_iterate_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) (k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k] c ∈
      tupleMeshSpan n (D * ((n : ℝ)/(n+1))^k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tupleSubdivision_mem_mesh (D * ((n : ℝ)/(n+1))^k) (by positivity) ih
    convert h using 1
    ring_nf

/-- The universal vertex tuple starts with mesh at most one in the actual
sup metric of the library's standard simplex. -/
theorem simplexVertices_mem_mesh (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ) ∈
      tupleMeshSpan n 1 := by
  apply tupleGen_mem_span
  intro i j
  change dist ((stdSimplex.single (R := ℝ) i).val)
    ((stdSimplex.single (R := ℝ) j).val) ≤ 1
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro index
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- Geometric mesh estimate for the universal subdivided simplex. -/
theorem universalTupleSubdivision_mesh (n k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k]
      (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)) ∈
      tupleMeshSpan n (((n : ℝ)/(n+1))^k) := by
  simpa only [one_mul] using tupleSubdivision_iterate_mesh 1 (by norm_num) (simplexVertices_mem_mesh n) k

/-- The mesh factor is strictly less than one in every fixed degree. -/
theorem simplexMeshFactor_lt_one (n : ℕ) : (n : ℝ)/(n+1) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  linarith

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Iteration on an actual singular simplex agrees with the constructed
iterated affine subdivision inside its domain. -/
theorem singularSubdivision_iterate_gen {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionMap X n)^[k] (singularGen σ (1 : ℤ)) =
      (integralSingularChains.map (singularSimplexTopMap σ)).f n
        ((simplexAffineChains n).f n
          ((tupleSubdivisionMap simplexTupleCenter n)^[k]
            (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)))) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h := tupleGen_vertices_affine n
    have h' := singularGen_identity_map σ
    exact (ConcreteCategory.congr_hom (by
      rw [← Category.assoc, h]
      exact h' : tupleGen stdSimplex.single ≫ (simplexAffineChains n).f n ≫
        (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ) (1 : ℤ)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h := congrArg (fun f => f.f n) (simplexAffineChains_subdivision n)
    have h' := congrArg (fun f => f.f n) (singularSubdivision_naturality (singularSimplexTopMap σ))
    change (simplexAffineChains n).f n ≫ singularSubdivisionMap _ n =
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains n).f n at h
    change (integralSingularChains.map (singularSimplexTopMap σ)).f n ≫ singularSubdivisionMap X n =
      singularSubdivisionMap _ n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n at h'
    rw [← ModuleCat.comp_apply, h', ModuleCat.comp_apply,
      ← ModuleCat.comp_apply ((simplexAffineChains n).f n), h, ModuleCat.comp_apply]

/-- A singular generator that is small belongs to the actual image of the
small-chain inclusion. -/
theorem small_singularGen_mem_range {X : Type} [TopologicalSpace X] (U V : Set X)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : σ ∈ (singularSubset U ⊔ singularSubset V).obj (Opposite.op ⦋n⦌)) :
    singularGen σ (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  refine ⟨smallSingularGen U V ⟨σ, hσ⟩ (1 : ℤ), ?_⟩
  exact ConcreteCategory.congr_hom (smallSingularGen_inclusion U V ⟨σ, hσ⟩) (1 : ℤ)

end

end Kaplansky

end

end OAI

-- Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, OAI/AlgebraicTopology/IntegralHomology/Smallness.lean

namespace OAI

noncomputable section

namespace Kaplansky

/-! Eventual smallness of generators and chains and comparison on homology. -/

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every actual singular simplex becomes a chain of small simplices after
sufficiently many applications of the constructed subdivision operator. -/
theorem singularGen_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k]
      (singularGen σ (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  let c : ℝ := (n : ℝ)/(n+1)
  obtain ⟨N, hN⟩ := finite_continuousMaps_eventually_small ({()} : Finset Unit)
    (fun _ : Unit => TopCat.toSSetObjEquiv (TopCat.of X) _ σ)
    U V hU hV hUV 1 c (by positivity) (simplexMeshFactor_lt_one n)
  refine ⟨N, fun k hk => ?_⟩
  rw [singularSubdivision_iterate_gen]
  let L := (simplexAffineChains n).f n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n
  have hspan : tupleMeshSpan n (c^k) ≤
      (LinearMap.range ((smallSingularChainInclusion U V).f n).hom).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro a ⟨v, hv, rfl⟩
    change L.hom (tupleGen v (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    dsimp only [L]
    change (tupleGen v ≫ (simplexAffineChains n).f n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n) (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    rw [tupleGen_affine_assoc, singularGen_map]
    apply small_singularGen_mem_range
    rw [mem_smallSingularSet_iff]
    have hmesh : ∀ a ∈ Set.range (simplexCombination v), ∀ b ∈ Set.range (simplexCombination v),
        dist a b ≤ 1 * c^k := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      simpa only [one_mul] using simplexCombination_pair_dist_le v s t (c^k) hv
    have h := hN k hk () (Finset.mem_singleton_self ()) _ hmesh
    rcases h with h | h
    · left
      intro p
      exact h _ ⟨p.down, rfl⟩
    · right
      intro p
      exact h _ ⟨p.down, rfl⟩
  exact hspan (universalTupleSubdivision_mesh n k)

end

/-- Every singular chain is generated by finitely many integral simplex generators.
This uses the actual coproduct universal property, with no support premise. -/
theorem singularChain_submodule_eq_top {X : TopCat.{0}} (n : ℕ)
    (S : Submodule ℤ ((integralSingularChains.obj X).X n))
    (hS : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ (1 : ℤ) ∈ S) : S = ⊤ := by
  let : Module ℤ (((integralSingularChains.obj X).X n) ⧸ S) := Submodule.Quotient.module S
  let q : (integralSingularChains.obj X).X n ⟶ ModuleCat.of ℤ (((integralSingularChains.obj X).X n) ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change S.mkQ (singularGen σ (1 : ℤ)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hS σ)
  apply top_unique
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact ConcreteCategory.congr_hom hq a

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Chains whose iterated subdivisions eventually lie in the actual image
of the small-chain inclusion. -/
def eventuallySmallChains (n : ℕ) : Submodule ℤ ((integralSingularChains.obj (TopCat.of X)).X n) where
  carrier := {a | ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
    LinearMap.range ((smallSingularChainInclusion U V).f n).hom}
  zero_mem' := by
    refine ⟨0, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_add]
    simp only [Module.End.pow_apply]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk)) (hM k ((le_max_right N M).trans hk))
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [((singularSubdivisionMap (TopCat.of X) n).hom ^ k).map_smul]
    simp only [Module.End.pow_apply]
    exact Submodule.smul_mem _ r (hN k hk)

/-- The actual open-cover smallness theorem for every finite singular chain. -/
theorem singularChain_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ)
    (a : (integralSingularChains.obj (TopCat.of X)).X n) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
      LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  have h : eventuallySmallChains U V n = ⊤ :=
    singularChain_submodule_eq_top n _ (fun σ => singularGen_eventually_small U V hU hV hUV σ)
  change a ∈ eventuallySmallChains U V n
  rw [h]
  trivial

end

section
open CategoryTheory Limits HomologicalComplex

theorem chainNext_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n <;> simp only [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ, Nat.zero_sub, Nat.add_sub_cancel]

/-- An actual cycle represented by its underlying chain. -/
def chainCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

@[simp]
theorem chainCycle_i (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) :
    K.iCycles n (chainCycle K n a ha) = a := by
  exact (K.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

theorem chain_cycle_boundary_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.d n (n-1) (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) z

/-- A homology class is zero exactly when its representative cycle is a boundary. -/
theorem chain_homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

@[simp]
theorem chain_cyclesMap_i {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    Q.iCycles n (cyclesMap f n z) = f.f n (P.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

@[simp]
theorem chain_homologyMap_π {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    homologyMap f n (P.homologyπ n z) = Q.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

/-- Iterates of an actual chain endomorphism. -/
def chainIterate {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K) : ℕ → (K ⟶ K)
  | 0 => 𝟙 _
  | k+1 => chainIterate s k ≫ s

@[simp]
theorem chainIterate_f_apply {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (k n : ℕ) (a : K.X n) : (chainIterate s k).f n a = (s.f n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.f n ((chainIterate s k).f n a) = _
    rw [ih, Function.iterate_succ_apply']

theorem chainIterate_homologyMap {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (k n : ℕ) :
    homologyMap (chainIterate s k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id K n
  | succ k ih => rw [chainIterate, homologyMap_comp, ih, hs, Category.id_comp]

theorem chainIterate_commute {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : P ⟶ Q) (s : P ⟶ P) (t : Q ⟶ Q) (h : s ≫ f = f ≫ t) (k : ℕ) :
    chainIterate s k ≫ f = f ≫ chainIterate t k := by
  induction k with
  | zero => simp only [chainIterate, Category.id_comp, Category.comp_id]
  | succ k ih => rw [chainIterate, chainIterate, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

end

open CategoryTheory Limits HomologicalComplex
section

/-- A monomorphic chain comparison is a quasi-isomorphism if compatible
endomorphisms induce the identity on homology and eventually carry every
chain into its image. All premises are discharged by subdivision below. -/
theorem quasiIso_of_eventual_image
    {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q) [Mono f]
    (s : P ⟶ P) (t : Q ⟶ Q) (hcomm : s ≫ f = f ≫ t)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (ht : ∀ n, homologyMap t n = 𝟙 _)
    (hevent : ∀ n (a : Q.X n), ∃ k, (chainIterate t k).f n a ∈ LinearMap.range (f.f n).hom) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance y
    rw [chain_homologyMap_π] at hy
    obtain ⟨b, hb⟩ := (chain_homologyπ_eq_zero_iff Q n (cyclesMap f n z)).mp hy
    rw [chain_cyclesMap_i] at hb
    obtain ⟨k, w, hw⟩ := hevent (n+1) b
    have ha : P.d (n+1) n w = (chainIterate s k).f n (P.iCycles n z) := by
      apply (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance
      have hc := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
        (chainIterate_commute f s t hcomm k)) (P.iCycles n z)
      change f.f n ((chainIterate s k).f n (P.iCycles n z)) =
        (chainIterate t k).f n (f.f n (P.iCycles n z)) at hc
      rw [hc, ← hb]
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hw,
        ← ModuleCat.comp_apply, (chainIterate t k).comm, ModuleCat.comp_apply]
    have hz : P.homologyπ n (cyclesMap (chainIterate s k) n z) = 0 :=
      (chain_homologyπ_eq_zero_iff P n _).mpr ⟨w, by simpa using ha⟩
    rw [← chain_homologyMap_π, chainIterate_homologyMap s hs] at hz
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance y
    obtain ⟨k, a, ha⟩ := hevent n (Q.iCycles n z)
    have hda : P.d n (n-1) a = 0 := by
      apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
      rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, ha]
      rw [← chain_cyclesMap_i]
      exact chain_cycle_boundary_zero Q n _
    let w := chainCycle P n a hda
    have hw : cyclesMap f n w = cyclesMap (chainIterate t k) n z := by
      apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
      rw [chain_cyclesMap_i, chain_cyclesMap_i, chainCycle_i, ha]
    refine ⟨P.homologyπ n w, ?_⟩
    rw [chain_homologyMap_π, hw, ← chain_homologyMap_π, chainIterate_homologyMap t ht]
    rfl

/-- The two-set open-cover theorem for the actual integral singular chain
complex: the inclusion of small chains is a quasi-isomorphism. -/
theorem smallSingularChainInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallSingularChainInclusion U V) := by
  apply quasiIso_of_eventual_image (smallSingularChainInclusion U V)
    (smallSubdivision U V) (singularSubdivision (TopCat.of X))
    (smallSubdivision_inclusion U V) (smallSubdivision_homologyMap U V)
    (singularSubdivision_homologyMap (TopCat.of X))
  intro n a
  obtain ⟨N, hN⟩ := singularChain_eventually_small U V hU hV hUV n a
  refine ⟨N, ?_⟩
  rw [chainIterate_f_apply]
  exact hN N le_rfl

end

end Kaplansky

end

end OAI

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open OMA.S_mo_157395
open OAI.Kaplansky
open scoped Simplicial

noncomputable section

/-- The degreewise coefficient change from the statement to the unlifted
integral construction used in the small-chains proof. -/
def integralHomologyIsoPlain (n : ℕ) (X : TopCat.{0}) :
    (integralHomology n).obj X ≅ (integralSingularHomology n).obj X :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X

theorem integralHomologyIsoPlain_naturality (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (integralHomology n).map f ≫ (integralHomologyIsoPlain n Y).hom =
      (integralHomologyIsoPlain n X).hom ≫ (integralSingularHomology n).map f :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).hom.naturality f)

theorem integralHomologyIsoPlain_naturality_assoc : type_of% (reassoc_of% @integralHomologyIsoPlain_naturality) :=
  @(reassoc_of% @integralHomologyIsoPlain_naturality)

/-- If both members of a two-set open cover have zero homology in degrees
`n` and `n + 1`, the connecting map identifies the degree `n + 1` homology
of the space with the degree `n` homology of the intersection. -/
def openCover_higherHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    (hUn : IsZero ((integralHomology n).obj (TopCat.of U)))
    (hVn : IsZero ((integralHomology n).obj (TopCat.of V)))
    (hUn' : IsZero ((integralHomology (n + 1)).obj (TopCat.of U)))
    (hVn' : IsZero ((integralHomology (n + 1)).obj (TopCat.of V))) :
    (integralHomology (n + 1)).obj (TopCat.of X) ≅
      (integralHomology n).obj (TopCat.of ↥(U ∩ V)) := by
  have hQi : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  have hsum : IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
    homology_biprod_isZero _ _ n
      (hUn.of_iso (integralHomologyIsoPlain n (TopCat.of U)).symm)
      (hVn.of_iso (integralHomologyIsoPlain n (TopCat.of V)).symm)
  have hsum' : IsZero ((smallMayerVietorisSequence U V).X₂.homology (n + 1)) :=
    homology_biprod_isZero _ _ (n + 1)
      (hUn'.of_iso (integralHomologyIsoPlain (n + 1) (TopCat.of U)).symm)
      (hVn'.of_iso (integralHomologyIsoPlain (n + 1) (TopCat.of V)).symm)
  let e := asIso (homologyMap (smallSingularChainInclusion U V) (n + 1))
  let δ := (smallMayerVietorisSequence_shortExact U V).δIso (n + 1) n rfl hsum' hsum
  exact integralHomologyIsoPlain (n + 1) (TopCat.of X) ≪≫ e.symm ≪≫ δ ≪≫
    (integralHomologyIsoPlain n (TopCat.of ↥(U ∩ V))).symm

/-- A cover by spaces acyclic in degrees one and two has vanishing second
homology whenever its intersection has vanishing first homology. -/
theorem openCover_secondHomology_isZero {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU₁ : IsZero ((integralHomology 1).obj (TopCat.of U)))
    (hV₁ : IsZero ((integralHomology 1).obj (TopCat.of V)))
    (hU₂ : IsZero ((integralHomology 2).obj (TopCat.of U)))
    (hV₂ : IsZero ((integralHomology 2).obj (TopCat.of V)))
    (hI₁ : IsZero ((integralHomology 1).obj (TopCat.of ↥(U ∩ V)))) :
    IsZero ((integralHomology 2).obj (TopCat.of X)) :=
  hI₁.of_iso (openCover_higherHomologyIso U V hU hV hUV 1 hU₁ hV₁ hU₂ hV₂)

/-- Vanishing for a two-set cover only requires the two pieces in the
target degree and the intersection in the preceding degree. -/
theorem openCover_homology_isZero {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    (hUn : IsZero ((integralHomology (n + 1)).obj (TopCat.of U)))
    (hVn : IsZero ((integralHomology (n + 1)).obj (TopCat.of V)))
    (hIn : IsZero ((integralHomology n).obj (TopCat.of ↥(U ∩ V)))) :
    IsZero ((integralHomology (n + 1)).obj (TopCat.of X)) := by
  have hQi : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  let S := smallMayerVietorisSequence U V
  have hS : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  have hsum : IsZero (S.X₂.homology (n + 1)) :=
    homology_biprod_isZero _ _ (n + 1)
      (hUn.of_iso (integralHomologyIsoPlain (n + 1) (TopCat.of U)).symm)
      (hVn.of_iso (integralHomologyIsoPlain (n + 1) (TopCat.of V)).symm)
  have hinter : IsZero (S.X₁.homology n) :=
    hIn.of_iso (integralHomologyIsoPlain n (TopCat.of ↥(U ∩ V))).symm
  have hz : IsZero (S.X₃.homology (n + 1)) :=
    (hS.homology_exact₃ (n + 1) n rfl).isZero_X₂
      (hsum.eq_of_src _ _) (hinter.eq_of_tgt _ _)
  let e := asIso (homologyMap (smallSingularChainInclusion U V) (n + 1))
  exact hz.of_iso (integralHomologyIsoPlain (n + 1) (TopCat.of X) ≪≫ e.symm)

private def smallCoverHomologyIsoLeft {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (hV : IsZero ((integralSingularHomology n).obj (TopCat.of V))) :
    (smallMayerVietorisSequence U V).X₂.homology n ≅
      (integralSingularHomology n).obj (TopCat.of U) := by
  let A := integralSingularChains.obj (TopCat.of U)
  let B := integralSingularChains.obj (TopCat.of V)
  let F := homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  exact {
    hom := F.map (biprod.fst : A ⊞ B ⟶ A)
    inv := F.map (biprod.inl : A ⟶ A ⊞ B)
    hom_inv_id := by
      change F.map (biprod.fst : A ⊞ B ⟶ A) ≫ F.map (biprod.inl : A ⟶ A ⊞ B) =
        𝟙 (F.obj (A ⊞ B))
      have hs : F.map (biprod.snd : A ⊞ B ⟶ B) = 0 := hV.eq_of_tgt _ _
      rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp, hs, zero_comp, add_zero]
    inv_hom_id := by
      change F.map (biprod.inl : A ⟶ A ⊞ B) ≫ F.map (biprod.fst : A ⊞ B ⟶ A) =
        𝟙 (F.obj A)
      rw [← F.map_comp, biprod.inl_fst, F.map_id] }

private theorem smallCoverHomologyIsoLeft_f {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (hV : IsZero ((integralSingularHomology n).obj (TopCat.of V))) :
    homologyMap (smallMayerVietorisSequence U V).f n ≫ (smallCoverHomologyIsoLeft U V n hV).hom =
      (integralSingularHomology n).map
        (subspaceInclusionOfLE (inter_subset_left : U ∩ V ⊆ U)) := by
  let S := smallMayerVietorisSequence U V
  let A := integralSingularChains.obj (TopCat.of U)
  let B := integralSingularChains.obj (TopCat.of V)
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  have h : S.f ≫ (biprod.fst : A ⊞ B ⟶ A) = integralSingularChains.map f := by
    change biprod.lift (integralSingularChains.map f) _ ≫ biprod.fst = _
    simp
  calc
    _ = homologyMap (S.f ≫ (biprod.fst : A ⊞ B ⟶ A)) n :=
      (homologyMap_comp S.f (biprod.fst : A ⊞ B ⟶ A) n).symm
    _ = _ := congrArg (fun t : S.X₁ ⟶ A => homologyMap t n) h

/-- If both pieces have zero second homology and the right piece has zero
first homology, the second homology of the union is the kernel of the map
from the intersection to the left piece in degree one. -/
def openCover_secondHomologyIsoKernelLeft {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU₂ : IsZero ((integralHomology 2).obj (TopCat.of U)))
    (hV₂ : IsZero ((integralHomology 2).obj (TopCat.of V)))
    (hV₁ : IsZero ((integralHomology 1).obj (TopCat.of V))) :
    (integralHomology 2).obj (TopCat.of X) ≅
      kernel ((integralHomology 1).map
        (subspaceInclusionOfLE (inter_subset_left : U ∩ V ⊆ U))) := by
  have hQi : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  let S := smallMayerVietorisSequence U V
  have hS : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  have hsum : IsZero (S.X₂.homology 2) := homology_biprod_isZero _ _ 2
    (hU₂.of_iso (integralHomologyIsoPlain 2 (TopCat.of U)).symm)
    (hV₂.of_iso (integralHomologyIsoPlain 2 (TopCat.of V)).symm)
  let δ := hS.δ 2 1 rfl
  have hδ : Mono δ := (hS.homology_exact₃ 2 1 rfl).mono_g (hsum.eq_of_src _ _)
  let e₀ : S.X₃.homology 2 ≅ kernel (homologyMap S.f 1) :=
    (hS.homology_exact₁ 2 1 rfl).fIsKernel.conePointUniqueUpToIso
      (limit.isLimit (parallelPair (homologyMap S.f 1) 0))
  let e₁ := smallCoverHomologyIsoLeft U V 1
    (hV₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of V)).symm)
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  let eComp : kernel (homologyMap S.f 1) ≅ kernel ((integralSingularHomology 1).map f) :=
    kernel.mapIso _ _ (Iso.refl _) e₁ (by
      change homologyMap S.f 1 ≫ e₁.hom = 𝟙 _ ≫ (integralSingularHomology 1).map f
      rw [Category.id_comp]
      exact smallCoverHomologyIsoLeft_f U V 1
        (hV₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of V)).symm))
  let e := asIso (homologyMap (smallSingularChainInclusion U V) 2)
  exact integralHomologyIsoPlain 2 (TopCat.of X) ≪≫ e.symm ≪≫ e₀ ≪≫
    eComp ≪≫
    (kernel.mapIso ((integralHomology 1).map f) ((integralSingularHomology 1).map f)
      (integralHomologyIsoPlain 1 (TopCat.of ↥(U ∩ V)))
      (integralHomologyIsoPlain 1 (TopCat.of U)) (integralHomologyIsoPlain_naturality 1 f)).symm

/-- If the right-hand piece has vanishing first homology and the
inclusion from the overlap to this piece is injective in degree zero,
first homology of the union is the cokernel of the degree-one map to
the left-hand piece. -/
def openCover_firstHomologyIsoCokernelLeft {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hV₁ : IsZero ((integralHomology 1).obj (TopCat.of V)))
    (hV₀ : Mono ((integralSingularHomology 0).map
      (subspaceInclusionOfLE (inter_subset_right : U ∩ V ⊆ V)))) :
    (integralHomology 1).obj (TopCat.of X) ≅
      cokernel ((integralHomology 1).map
        (subspaceInclusionOfLE (inter_subset_left : U ∩ V ⊆ U))) := by
  have hQi : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  let S := smallMayerVietorisSequence U V
  have hS : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  let A := integralSingularChains.obj (TopCat.of U)
  let B := integralSingularChains.obj (TopCat.of V)
  let fV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of V := subspaceInclusionOfLE inter_subset_right
  have hp : S.f ≫ (biprod.snd : A ⊞ B ⟶ B) = -(integralSingularChains.map fV) := by
    change biprod.lift _ (-(integralSingularChains.map fV)) ≫ biprod.snd = _
    simp
  let F₀ := homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0
  have heq : homologyMap S.f 0 ≫ homologyMap (biprod.snd : A ⊞ B ⟶ B) 0 =
      -((integralSingularHomology 0).map fV) := by
    change F₀.map S.f ≫ F₀.map (biprod.snd : A ⊞ B ⟶ B) =
      -(F₀.map (integralSingularChains.map fV))
    exact (F₀.map_comp S.f (biprod.snd : A ⊞ B ⟶ B)).symm.trans
      ((congrArg (fun k : S.X₁ ⟶ B => F₀.map k) hp).trans
        F₀.map_neg)
  haveI : Mono ((integralSingularHomology 0).map fV) := hV₀
  have hNeg : Mono (-(integralSingularHomology 0).map fV) := inferInstance
  haveI : Mono (homologyMap S.f 0) :=
    @mono_of_mono_fac (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ hNeg heq
  have hδ : hS.δ 1 0 rfl = 0 := (cancel_mono (homologyMap S.f 0)).mp
    ((hS.δ_comp 1 0 rfl).trans (by simp))
  haveI : Epi (homologyMap S.g 1) := (hS.homology_exact₃ 1 0 rfl).epi_f hδ
  let e₀ : S.X₃.homology 1 ≅ cokernel (homologyMap S.f 1) :=
    (hS.homology_exact₂ 1).gIsCokernel.coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair (homologyMap S.f 1) 0))
  let e₁ := smallCoverHomologyIsoLeft U V 1
    (hV₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of V)).symm)
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  let eComp : cokernel (homologyMap S.f 1) ≅ cokernel ((integralSingularHomology 1).map f) :=
    cokernel.mapIso _ _ (Iso.refl _) e₁ (by
      change homologyMap S.f 1 ≫ e₁.hom = 𝟙 _ ≫ (integralSingularHomology 1).map f
      rw [Category.id_comp]
      exact smallCoverHomologyIsoLeft_f U V 1
        (hV₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of V)).symm))
  let e := asIso (homologyMap (smallSingularChainInclusion U V) 1)
  exact integralHomologyIsoPlain 1 (TopCat.of X) ≪≫ e.symm ≪≫ e₀ ≪≫ eComp ≪≫
    (cokernel.mapIso ((integralHomology 1).map f) ((integralSingularHomology 1).map f)
      (integralHomologyIsoPlain 1 (TopCat.of ↥(U ∩ V)))
      (integralHomologyIsoPlain 1 (TopCat.of U)) (integralHomologyIsoPlain_naturality 1 f)).symm

private abbrev plainCoefficients := ModuleCat.of ℤ ℤ

private abbrev singularSet (X : TopCat.{0}) := TopCat.toSSet.obj X

private def zeroClass (S : SSet.{0}) (s : S _⦋0⦌) :
    plainCoefficients ⟶ S.homology plainCoefficients 0 :=
  (S.chainComplex plainCoefficients).liftCycles (S.ιChainComplex s) 0 (by simp) (by simp) ≫
    (S.chainComplex plainCoefficients).homologyπ 0

private def zeroSimplexClass (X : TopCat.{0}) (s : singularSet X _⦋0⦌) :
    plainCoefficients ⟶ (integralSingularHomology 0).obj X :=
  zeroClass (singularSet X) s

private theorem zeroSimplexClass_isIso (X : TopCat.{0}) [PathConnectedSpace X]
    (s : singularSet X _⦋0⦌) : IsIso (zeroSimplexClass X s) := by
  let ε : (integralSingularHomology 0).obj X ⟶ plainCoefficients := X.singularHomology₀ε plainCoefficients
  have : IsIso ε := inferInstanceAs (IsIso (X.singularHomology₀ε plainCoefficients))
  apply isIso_of_comp_hom_eq_id ε
  exact (singularSet X).liftCycles_ιChainComplex_homologyπ_homology₀ε plainCoefficients s

private theorem zeroClass_map {S T : SSet.{0}} (f : S ⟶ T) (s : S _⦋0⦌) :
    zeroClass S s ≫ SSet.homologyMap f plainCoefficients 0 = zeroClass T (f.app _ s) := by
  unfold zeroClass SSet.homologyMap
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]
  simp only [SSet.ι_chainComplexMap_f]

private theorem zeroSimplexClass_map {X Y : TopCat.{0}} (f : X ⟶ Y)
    (s : singularSet X _⦋0⦌) :
    zeroSimplexClass X s ≫ (integralSingularHomology 0).map f =
      zeroSimplexClass Y ((TopCat.toSSet.map f).app _ s) :=
  zeroClass_map (TopCat.toSSet.map f) s

private theorem homologyZero_map_isIso {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso ((integralSingularHomology 0).map f) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let s : singularSet X _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
  have : IsIso (zeroSimplexClass X s) := zeroSimplexClass_isIso X s
  have : IsIso (zeroSimplexClass X s ≫ (integralSingularHomology 0).map f) := by
    rw [zeroSimplexClass_map]
    exact zeroSimplexClass_isIso Y _
  exact IsIso.of_isIso_comp_left (zeroSimplexClass X s) _

/-- When the indicated cover members have no first homology and the
intersection and one member are path-connected, first homology vanishes. -/
theorem openCover_firstHomology_isZero {X : Type} [TopologicalSpace X] (U V : Set X)
    [PathConnectedSpace U] [PathConnectedSpace ↥(U ∩ V)]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU₁ : IsZero ((integralHomology 1).obj (TopCat.of U)))
    (hV₁ : IsZero ((integralHomology 1).obj (TopCat.of V))) :
    IsZero ((integralHomology 1).obj (TopCat.of X)) := by
  let S := smallMayerVietorisSequence U V
  have hS : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  let p : S.X₂ ⟶ integralSingularChains.obj (TopCat.of U) := biprod.fst
  have hp : S.f ≫ p = integralSingularChains.map f := by
    change biprod.lift (integralSingularChains.map f) _ ≫ biprod.fst = _
    simp
  have hsum : IsZero (S.X₂.homology 1) := homology_biprod_isZero _ _ 1
    (hU₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of U)).symm)
    (hV₁.of_iso (integralHomologyIsoPlain 1 (TopCat.of V)).symm)
  have hMono : Mono (homologyMap S.f 0) := by
    have hh : Mono (homologyMap S.f 0 ≫ homologyMap p 0) := by
      rw [← homologyMap_comp, hp]
      change Mono ((integralSingularHomology 0).map f)
      have : IsIso ((integralSingularHomology 0).map f) := homologyZero_map_isIso f
      infer_instance
    exact mono_of_mono _ (homologyMap p 0)
  have hδ : hS.δ 1 0 rfl = 0 := (cancel_mono (homologyMap S.f 0)).mp (by
    rw [hS.δ_comp 1 0 rfl, zero_comp])
  have hz : IsZero (S.X₃.homology 1) :=
    (hS.homology_exact₃ 1 0 rfl).isZero_X₂ (hsum.eq_of_src _ _) hδ
  have hQi : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  exact hz.of_iso (integralHomologyIsoPlain 1 (TopCat.of X) ≪≫
    (asIso (homologyMap (smallSingularChainInclusion U V) 1)).symm)

end

end OMA.Mo157395

namespace OMA.Mo157395

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open OAI.Kaplansky

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def overlapToLeft (U V : Set X) : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U :=
  subspaceInclusionOfLE inter_subset_left

private def overlapToRight (U V : Set X) : TopCat.of ↥(U ∩ V) ⟶ TopCat.of V :=
  subspaceInclusionOfLE inter_subset_right

private theorem smallCover_firstDifferential_eq_zero_iff (U V : Set X)
    (v : (integralSingularHomology 0).obj (TopCat.of ↥(U ∩ V))) :
    homologyMap (smallMayerVietorisSequence U V).f 0 v = 0 ↔
      (integralSingularHomology 0).map (overlapToLeft U V) v = 0 ∧
        (integralSingularHomology 0).map (overlapToRight U V) v = 0 := by
  let S := smallMayerVietorisSequence U V
  let A := integralSingularChains.obj (TopCat.of U)
  let B := integralSingularChains.obj (TopCat.of V)
  let F := homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0
  let l := F.map (biprod.fst : A ⊞ B ⟶ A)
  let r := F.map (biprod.snd : A ⊞ B ⟶ B)
  let a := (integralSingularHomology 0).map (overlapToLeft U V)
  let b := (integralSingularHomology 0).map (overlapToRight U V)
  have hl : F.map S.f ≫ l = a := by
    have he : S.f ≫ (biprod.fst : A ⊞ B ⟶ A) = integralSingularChains.map (overlapToLeft U V) := by
      change biprod.lift (integralSingularChains.map (overlapToLeft U V)) _ ≫ biprod.fst = _
      simp
    exact (F.map_comp S.f (biprod.fst : A ⊞ B ⟶ A)).symm.trans
      (congrArg (fun k : S.X₁ ⟶ A => F.map k) he)
  have hr : F.map S.f ≫ r = -b := by
    have he : S.f ≫ (biprod.snd : A ⊞ B ⟶ B) = -integralSingularChains.map (overlapToRight U V) := by
      change biprod.lift _ (-integralSingularChains.map (overlapToRight U V)) ≫ biprod.snd = _
      simp
    exact (F.map_comp S.f (biprod.snd : A ⊞ B ⟶ B)).symm.trans
      ((congrArg (fun k : S.X₁ ⟶ B => F.map k) he).trans F.map_neg)
  have ha : l (F.map S.f v) = a v := ConcreteCategory.congr_hom hl v
  have hb : r (F.map S.f v) = -(b v) := ConcreteCategory.congr_hom hr v
  change F.map S.f v = 0 ↔ a v = 0 ∧ b v = 0
  constructor
  · intro hv
    erw [hv, map_zero] at ha hb
    exact ⟨ha.symm, neg_eq_zero.mp hb.symm⟩
  · rintro ⟨hau, hbv⟩
    rw [hau] at ha
    rw [hbv, neg_zero] at hb
    have htot : l ≫ F.map (biprod.inl : A ⟶ A ⊞ B) +
        r ≫ F.map (biprod.inr : B ⟶ A ⊞ B) = 𝟙 (F.obj (A ⊞ B)) := by
      dsimp only [l, r]
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
    have he := ConcreteCategory.congr_hom htot (F.map S.f v)
    change F.map (biprod.inl : A ⟶ A ⊞ B) (l (F.map S.f v)) +
      F.map (biprod.inr : B ⟶ A ⊞ B) (r (F.map S.f v)) = F.map S.f v at he
    erw [ha, hb, map_zero, map_zero, add_zero] at he
    exact he.symm

/-- A map between two open covers induces an isomorphism on first
homology if both members of each cover are acyclic in degree one, the
maps in degree zero on the overlap and right member are isomorphisms,
and the left inclusion in the source factors through the right inclusion
in degree zero. -/
theorem openCover_homologyOneMap_isIso (U V : Set X) (U' V' : Set Y) (f : C(X, Y))
    (hoU : IsOpen U) (hoV : IsOpen V) (hcov : U ∪ V = univ)
    (hoU' : IsOpen U') (hoV' : IsOpen V') (hcov' : U' ∪ V' = univ)
    (hU : MapsTo f U U') (hV : MapsTo f V V')
    (hU₁ : IsZero ((integralSingularHomology 1).obj (TopCat.of U)))
    (hV₁ : IsZero ((integralSingularHomology 1).obj (TopCat.of V)))
    (hU₁' : IsZero ((integralSingularHomology 1).obj (TopCat.of U')))
    (hV₁' : IsZero ((integralSingularHomology 1).obj (TopCat.of V')))
    (hI₀ : IsIso ((integralSingularHomology 0).map
      (subspaceMap (U ∩ V) (U' ∩ V') f (fun _ hx => ⟨hU hx.1, hV hx.2⟩))))
    (hV₀ : IsIso ((integralSingularHomology 0).map (subspaceMap V V' f hV)))
    (hfactor : ∃ m : (integralSingularHomology 0).obj (TopCat.of V) ⟶
        (integralSingularHomology 0).obj (TopCat.of U),
      (integralSingularHomology 0).map (overlapToRight U V) ≫ m =
        (integralSingularHomology 0).map (overlapToLeft U V)) :
    IsIso ((integralSingularHomology 1).map (TopCat.ofHom f)) := by
  let S := smallMayerVietorisSequence U V
  let T := smallMayerVietorisSequence U' V'
  have hS : S.ShortExact := smallMayerVietorisSequence_shortExact U V
  have hT : T.ShortExact := smallMayerVietorisSequence_shortExact U' V'
  let M := smallMayerVietorisContinuousMap U V U' V' f hU hV
  let F := homologyMap M.τ₃ 1
  let I := homologyMap M.τ₁ 0
  let R := (integralSingularHomology 0).map (subspaceMap V V' f hV)
  have hI : IsIso I := hI₀
  have hR : IsIso R := hV₀
  have hi : Function.Bijective I :=
    (ConcreteCategory.isIso_iff_bijective I).mp hI
  have hr : Function.Injective R :=
    ((ConcreteCategory.isIso_iff_bijective R).mp hR).1
  let δ := hS.δ 1 0 rfl
  let δ' := hT.δ 1 0 rfl
  have hd : Mono δ :=
    (hS.homology_exact₃ 1 0 rfl).mono_g
      ((homology_biprod_isZero _ _ 1 hU₁ hV₁).eq_of_src _ _)
  have hd' : Mono δ' :=
    (hT.homology_exact₃ 1 0 rfl).mono_g
      ((homology_biprod_isZero _ _ 1 hU₁' hV₁').eq_of_src _ _)
  have hδ : δ ≫ I = F ≫ δ' :=
    HomologicalComplex.HomologySequence.δ_naturality M hS hT 1 0 rfl
  have hδ_apply (x : S.X₃.homology 1) : I (δ x) = δ' (F x) :=
    ConcreteCategory.congr_hom hδ x
  let v := (integralSingularHomology 0).map (overlapToRight U V)
  let v' := (integralSingularHomology 0).map (overlapToRight U' V')
  have hev : v ≫ R = I ≫ v' := by
    change (integralSingularHomology 0).map _ ≫ (integralSingularHomology 0).map _ =
      (integralSingularHomology 0).map _ ≫ (integralSingularHomology 0).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hFinj : Function.Injective F := fun x y h =>
    (ModuleCat.mono_iff_injective δ).mp hd (hi.1 (by rw [hδ_apply, hδ_apply, h]))
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨z, hz⟩ := hi.2 (δ' y)
    have hTy : homologyMap T.f 0 (δ' y) = 0 := by
      exact ConcreteCategory.congr_hom (hT.δ_comp 1 0 rfl) y
    have hzv : v z = 0 := hr (by
      have h := ConcreteCategory.congr_hom hev z
      change R (v z) = v' (I z) at h
      rw [hz] at h
      exact h.trans (((smallCover_firstDifferential_eq_zero_iff U' V' (δ' y)).mp hTy).2.trans
        (map_zero R.hom).symm))
    obtain ⟨m, hm⟩ := hfactor
    have hzu : (integralSingularHomology 0).map (overlapToLeft U V) z = 0 := by
      rw [← hm]
      change m (v z) = 0
      rw [hzv, map_zero]
    have hzS : homologyMap S.f 0 z = 0 :=
      (smallCover_firstDifferential_eq_zero_iff U V z).mpr ⟨hzu, hzv⟩
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.homology_exact₁ 1 0 rfl)
    obtain ⟨x, hx⟩ := (hex z).mp hzS
    have hx' : δ x = z := hx
    have hxy : I (δ x) = δ' y := (congrArg I hx').trans hz
    exact ⟨x, (ModuleCat.mono_iff_injective δ').mp hd' ((hδ_apply x).symm.trans hxy)⟩
  have hF : IsIso F := (ConcreteCategory.isIso_iff_bijective F).mpr ⟨hFinj, hFsurj⟩
  have qi₁ : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hoU hoV hcov
  have qi₂ : QuasiIso (smallSingularChainInclusion U' V') :=
    smallSingularChainInclusion_quasiIso U' V' hoU' hoV' hcov'
  let e₁ := asIso (homologyMap (smallSingularChainInclusion U V) 1)
  let e₂ := asIso (homologyMap (smallSingularChainInclusion U' V') 1)
  let e := e₁.symm ≪≫ @asIso _ _ _ _ F hF ≪≫ e₂
  have hnat : F ≫ e₂.hom = e₁.hom ≫ (integralSingularHomology 1).map (TopCat.ofHom f) := by
    change homologyMap M.τ₃ 1 ≫ homologyMap _ 1 =
      homologyMap _ 1 ≫ homologyMap (integralSingularChains.map (TopCat.ofHom f)) 1
    exact (homologyMap_comp M.τ₃ (smallSingularChainInclusion U' V') 1).symm.trans
      ((congrArg (fun k => homologyMap k 1)
        (smallSingularChainsContinuousMap_inclusion U V U' V' f hU hV)).trans
        (homologyMap_comp (smallSingularChainInclusion U V)
          (integralSingularChains.map (TopCat.ofHom f)) 1))
  have he : e.hom = (integralSingularHomology 1).map (TopCat.ofHom f) := by
    change e₁.inv ≫ F ≫ e₂.hom = _
    erw [hnat, Iso.inv_hom_id_assoc]
  exact he ▸ e.isIso_hom

end
end OMA.Mo157395

-- Adapted from OpenAI Math under Apache-2.0, Connected.lean and Sphere.lean
-- at https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicTopology/IntegralHomology.
namespace OAI
noncomputable section
namespace Kaplansky

open CategoryTheory Set in
private def openCoverSmallHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (smallSingularChains U V).homology n ≅ (integralSingularHomology n).obj (TopCat.of X) := by
  letI : IsIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((smallSingularChainInclusion_quasiIso U V hU hV hUV).quasiIsoAt n)
  let e := asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n)
  exact e

open CategoryTheory Limits Set in
private def openCoverMayerVietorisBoundaryIso {X : Type} [TopologicalSpace X] (U V : Set X)
    [ContractibleSpace U] [ContractibleSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (hn : n ≠ 0) :
    (integralSingularHomology (n + 1)).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) := by
  have : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  exact (asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (n + 1))).symm ≪≫
    smallMayerVietorisBoundaryIso U V n hn

section
open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial

private abbrev pointComponentIso (X : TopCat.{0}) :
    (integralSingularHomology 0).obj X ≅
      ∐ fun _ : (TopCat.toSSet.obj X).π₀ => ModuleCat.of ℤ ℤ :=
  (TopCat.toSSet.obj X).homology₀Iso (ModuleCat.of ℤ ℤ)

private abbrev pointAugmentation (X : TopCat.{0}) :
    (integralSingularHomology 0).obj X ⟶ ModuleCat.of ℤ ℤ :=
  X.singularHomology₀ε (ModuleCat.of ℤ ℤ)

/-- The actual integral H₀ class of a point, expressed as a map out of ℤ. -/
def pointHomology (X : TopCat.{0}) (x : X) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularHomology 0).obj X :=
  ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).liftCycles
    ((TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x))
    0 (by simp) (by simp) ≫ ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 0

@[simp] theorem pointHomology_component (X : TopCat.{0}) (x : X) :
    pointHomology X x ≫ (pointComponentIso X).hom =
      Sigma.ι (fun _ : (TopCat.toSSet.obj X).π₀ => ModuleCat.of ℤ ℤ)
        (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)) :=
  by
    dsimp only [pointHomology, pointComponentIso]
    erw [Category.assoc]
    exact (SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom
      (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₀Equiv.symm x))

@[simp] theorem pointHomology_component_assoc : type_of% (reassoc_of% @pointHomology_component) :=
  @(reassoc_of% @pointHomology_component)

@[simp] theorem pointHomology_map {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    pointHomology X x ≫ (integralSingularHomology 0).map f = pointHomology Y (f x) := by
  unfold pointHomology
  change (_ ≫ _) ≫ homologyMap (integralSingularChains.map f) 0 = _
  erw [Category.assoc, homologyπ_naturality, ← Category.assoc,
    liftCycles_comp_cyclesMap]
  have h : (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
      (integralSingularChains.map f).f 0 =
      (TopCat.toSSet.obj Y).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (f x)) :=
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
      (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) _
  simp only [h]
  rfl

@[simp] theorem pointHomology_map_assoc : type_of% (reassoc_of% @pointHomology_map) :=
  @(reassoc_of% @pointHomology_map)

/-- Points in the same path component give equal integral H₀ classes. -/
theorem pointHomology_eq_of_joined (X : TopCat.{0}) {x y : X} (h : Joined x y) :
    pointHomology X x = pointHomology X y := by
  apply (cancel_mono (pointComponentIso X).hom).mp
  rw [pointHomology_component, pointHomology_component]
  have h' := congrArg TopCat.zerothHomotopyEquiv (ZerothHomotopy.sound h.somePath)
  exact congrArg (Sigma.ι _) h'

/-- Distinct path components are separated by the actual integral H₀ class. -/
theorem pointHomology_ne_of_not_joined (X : TopCat.{0}) {x y : X}
    (h : ¬ Joined x y) : pointHomology X x ≠ pointHomology X y := by
  classical
  intro he
  let a := SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)
  let b := SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm y)
  have hab : a ≠ b := by
    intro hab
    have hz : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
      TopCat.zerothHomotopyEquiv.injective hab
    exact h (Quotient.exact hz)
  let test : (∐ fun _ : (TopCat.toSSet.obj X).π₀ => ModuleCat.of ℤ ℤ) ⟶
      ModuleCat.of ℤ ℤ := Sigma.desc (fun c => if c = a then 𝟙 _ else 0)
  have he' := congrArg (fun k => k ≫
    (pointComponentIso X).hom ≫ test) he
  simp only [pointHomology_component_assoc] at he'
  have hi : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
    simpa [test, a, b, hab, Ne.symm hab] using he'
  have hn := ConcreteCategory.congr_hom hi (1 : ℤ)
  norm_num at hn

/-- All actual H₀ classes are determined by their values on point classes. -/
theorem pointHomology_hom_ext (X : TopCat.{0}) {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularHomology 0).obj X ⟶ T}
    (h : ∀ x, pointHomology X x ≫ f = pointHomology X x ≫ g) : f = g := by
  let e := pointComponentIso X
  apply (cancel_epi e.inv).mp
  apply Sigma.hom_ext
  intro c
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  have hp : Sigma.ι _ (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)) ≫ e.inv =
      pointHomology X x := by
    rw [← pointHomology_component, Category.assoc, e.hom_inv_id]
    exact Category.comp_id _
  simpa only [← Category.assoc, hp] using h x

/-- Maps that agree on path components induce the same map in degree zero. -/
theorem homologyZero_maps_eq_of_pointwise_joined {X Y : TopCat.{0}}
    {f g : X ⟶ Y} (h : ∀ x : X, Joined (f x) (g x)) :
    (integralSingularHomology 0).map f = (integralSingularHomology 0).map g := by
  apply pointHomology_hom_ext X
  intro x
  rw [pointHomology_map, pointHomology_map]
  exact pointHomology_eq_of_joined Y (h x)

/-- A continuous map that admits a left inverse on path components
induces a monomorphism on integral H₀. -/
theorem homologyZero_map_mono_of_component_retraction {X Y : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ X) (h : ∀ x : X, Joined (g (f x)) x) :
    Mono ((integralSingularHomology 0).map f) := by
  have he : (integralSingularHomology 0).map f ≫ (integralSingularHomology 0).map g = 𝟙 _ := by
    apply pointHomology_hom_ext X
    intro x
    rw [← Category.assoc, pointHomology_map, pointHomology_map, Category.comp_id]
    exact pointHomology_eq_of_joined X (h x)
  exact mono_of_mono_fac he

/-- The integral coefficient of one specified path component. -/
def componentCoefficient (X : TopCat.{0}) (a : X) :
    (integralSingularHomology 0).obj X ⟶ ModuleCat.of ℤ ℤ := by
  classical
  exact (pointComponentIso X).hom ≫
    Sigma.desc (fun c => if c = SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm a) then 𝟙 _ else 0)

@[simp] theorem pointHomology_coefficient_self (X : TopCat.{0}) (a : X) :
    pointHomology X a ≫ componentCoefficient X a = 𝟙 _ := by
  simp [componentCoefficient]

@[simp] theorem pointHomology_coefficient_self_assoc : type_of% (reassoc_of% @pointHomology_coefficient_self) :=
  @(reassoc_of% @pointHomology_coefficient_self)

@[simp] theorem pointHomology_coefficient_other (X : TopCat.{0}) (a b : X) (hab : ¬ Joined a b) :
    pointHomology X a ≫ componentCoefficient X b = 0 := by
  have h : SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm a) ≠
      SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm b) := by
    intro h
    exact hab (Quotient.exact (TopCat.zerothHomotopyEquiv.injective h))
  simp [componentCoefficient, h]

@[simp] theorem pointHomology_coefficient_other_assoc : type_of% (reassoc_of% @pointHomology_coefficient_other) :=
  @(reassoc_of% @pointHomology_coefficient_other)

/-- The augmentation takes each integral point class to one. -/
@[simp] theorem pointHomology_augmentation (X : TopCat.{0}) (a : X) :
    pointHomology X a ≫ pointAugmentation X = 𝟙 _ := by
  dsimp only [pointHomology, pointAugmentation, TopCat.singularHomology₀ε]
  erw [Category.assoc]
  exact (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε
      (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₀Equiv.symm a))

@[simp] theorem pointHomology_augmentation_assoc : type_of% (reassoc_of% @pointHomology_augmentation) :=
  @(reassoc_of% @pointHomology_augmentation)

/-- For a space with exactly these two path components, their two point
classes span all integral H₀, with canonical integral coefficients. -/
theorem twoComponent_decomposition (X : TopCat.{0}) (a b : X) (hab : ¬ Joined a b)
    (hcover : ∀ x : X, Joined x a ∨ Joined x b) :
    componentCoefficient X a ≫ pointHomology X a +
      componentCoefficient X b ≫ pointHomology X b = 𝟙 _ := by
  apply pointHomology_hom_ext X
  intro x
  rcases hcover x with hx | hx
  · rw [pointHomology_eq_of_joined X hx]
    simp [Preadditive.comp_add, pointHomology_coefficient_other_assoc X a b hab]
  · rw [pointHomology_eq_of_joined X hx]
    have hba : ¬ Joined b a := fun h => hab h.symm
    simp [Preadditive.comp_add, pointHomology_coefficient_other_assoc X b a hba]

theorem twoComponent_decomposition_apply (X : TopCat.{0}) (a b : X) (hab : ¬ Joined a b)
    (hcover : ∀ x : X, Joined x a ∨ Joined x b)
    (z : (integralSingularHomology 0).obj X) :
    pointHomology X a (componentCoefficient X a z) +
      pointHomology X b (componentCoefficient X b z) = z :=
  ConcreteCategory.congr_hom (twoComponent_decomposition X a b hab hcover) z

end

section
open CategoryTheory Limits HomologicalComplex

section

private theorem additiveFunctor_biprod_detect_zero
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X Y : C} [HasBinaryBiproduct X Y]
    {T : D} (f : T ⟶ F.obj (X ⊞ Y))
    (h₁ : f ≫ F.map biprod.fst = 0) (h₂ : f ≫ F.map biprod.snd = 0) : f = 0 := by
  have he := congrArg (fun g : X ⊞ Y ⟶ X ⊞ Y => f ≫ F.map g)
    (biprod.total (X := X) (Y := Y))
  simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add,
    ← Category.assoc] at he
  erw [F.map_id, Category.comp_id] at he
  rw [h₁, h₂, zero_comp, zero_comp, add_zero] at he
  exact he.symm

/-- Homology of a biproduct is jointly detected by its two projections. -/
theorem homology_biprod_detect_zero {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {T : ModuleCat.{0} ℤ} (n : ℕ) (f : T ⟶ (C ⊞ D).homology n)
    (h₁ : f ≫ homologyMap biprod.fst n = 0)
    (h₂ : f ≫ homologyMap biprod.snd n = 0) : f = 0 := by
  exact additiveFunctor_biprod_detect_zero
    (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n) f h₁ h₂

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- A difference of two point classes in the intersection is killed by
both inclusion maps when both cover members are path connected. -/
theorem pointDifference_mayerVietoris_zero [PathConnectedSpace U] [PathConnectedSpace V]
    (a b : ↥(U ∩ V)) :
    (pointHomology (TopCat.of ↥(U ∩ V)) a - pointHomology (TopCat.of ↥(U ∩ V)) b) ≫
      homologyMap (smallMayerVietorisSequence U V).f 0 = 0 := by
  let c := pointHomology (TopCat.of ↥(U ∩ V)) a - pointHomology (TopCat.of ↥(U ∩ V)) b
  apply homology_biprod_detect_zero 0
  · erw [Category.assoc, ← homologyMap_comp]
    have hf : (smallMayerVietorisSequence U V).f ≫ biprod.fst =
        integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) :=
      biprod.lift_fst _ _
    rw [hf]
    change c ≫ (integralSingularHomology 0).map _ = _
    simp only [c, Preadditive.sub_comp, pointHomology_map]
    exact sub_eq_zero.mpr (pointHomology_eq_of_joined _ (PathConnectedSpace.joined _ _))
  · erw [Category.assoc, ← homologyMap_comp]
    have hf : (smallMayerVietorisSequence U V).f ≫ biprod.snd =
        -integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) :=
      biprod.lift_snd _ _
    erw [hf, homologyMap_neg, Preadditive.comp_neg]
    change -(c ≫ (integralSingularHomology 0).map _) = _
    simp only [c, Preadditive.sub_comp, pointHomology_map]
    rw [pointHomology_eq_of_joined _ (PathConnectedSpace.joined _ _), sub_self, neg_zero]
    rfl

/-- Two distinct path components in the intersection of a path-connected
open cover produce a genuinely nonzero integral H₁ class. -/
theorem openCover_homologyOne_nonzero [PathConnectedSpace U] [PathConnectedSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (a b : ↥(U ∩ V)) (hab : ¬ Joined a b) :
    ∃ z : (integralSingularHomology 1).obj (TopCat.of X), z ≠ 0 := by
  let c := pointHomology (TopCat.of ↥(U ∩ V)) a - pointHomology (TopCat.of ↥(U ∩ V)) b
  have hc : c (1 : ℤ) ≠ 0 := by
    intro hz
    have hc0 : c = 0 := ModuleCat.hom_ext (LinearMap.ext_ring hz)
    exact pointHomology_ne_of_not_joined _ hab (sub_eq_zero.mp hc0)
  have hk : c (1 : ℤ) ∈ LinearMap.ker (homologyMap (smallMayerVietorisSequence U V).f 0).hom := by
    change homologyMap (smallMayerVietorisSequence U V).f 0 (c (1 : ℤ)) = 0
    exact ConcreteCategory.congr_hom (pointDifference_mayerVietoris_zero U V a b) (1 : ℤ)
  have hex := (smallMayerVietoris_exact_at_intersection U V 0).moduleCat_range_eq_ker
  rw [← hex] at hk
  obtain ⟨z, hz⟩ := hk
  have hz0 : z ≠ 0 := by
    intro he
    apply hc
    rw [← hz, he, map_zero]
    rfl
  let e := openCoverSmallHomologyIso U V hU hV hUV 1
  refine ⟨e.hom z, ?_⟩
  intro h
  apply hz0
  exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    (h.trans (e.hom.hom.map_zero).symm)

end

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- The two intersection coefficients sum to the augmentation after inclusion. -/
theorem twoComponent_inclusion_augmentation (a b : ↥(U ∩ V)) (hab : ¬ Joined a b)
    (hcover : ∀ x : ↥(U ∩ V), Joined x a ∨ Joined x b) :
    componentCoefficient (TopCat.of ↥(U ∩ V)) a + componentCoefficient (TopCat.of ↥(U ∩ V)) b =
      (integralSingularHomology 0).map
        (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        pointAugmentation (TopCat.of U) := by
  apply pointHomology_hom_ext
  intro x
  rcases hcover x with hx | hx
  · rw [pointHomology_eq_of_joined _ hx]
    simp [Preadditive.comp_add, pointHomology_coefficient_other (TopCat.of ↥(U ∩ V)) a b hab]
  · rw [pointHomology_eq_of_joined _ hx]
    have hba : ¬ Joined b a := fun h => hab h.symm
    simp [Preadditive.comp_add, pointHomology_coefficient_other (TopCat.of ↥(U ∩ V)) b a hba]

/-- Elements killed by the intersection-to-sum map have opposite coefficients. -/
theorem twoComponent_mayerVietoris_kernel (a b : ↥(U ∩ V)) (hab : ¬ Joined a b)
    (hcover : ∀ x : ↥(U ∩ V), Joined x a ∨ Joined x b)
    (z : (integralSingularHomology 0).obj (TopCat.of ↥(U ∩ V)))
    (hz : homologyMap (smallMayerVietorisSequence U V).f 0 z = 0) :
    componentCoefficient (TopCat.of ↥(U ∩ V)) a z +
      componentCoefficient (TopCat.of ↥(U ∩ V)) b z = 0 := by
  have hf : homologyMap (smallMayerVietorisSequence U V).f 0 ≫ homologyMap biprod.fst 0 =
      (integralSingularHomology 0).map
        (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) := by
    erw [← homologyMap_comp]
    congr 1
    exact biprod.lift_fst _ _
  have hz' : (integralSingularHomology 0).map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) z = 0 := by
    erw [← hf, ModuleCat.comp_apply]
    erw [hz]
    exact map_zero _
  have h := ConcreteCategory.congr_hom (twoComponent_inclusion_augmentation U V a b hab hcover) z
  change componentCoefficient (TopCat.of ↥(U ∩ V)) a z +
      componentCoefficient (TopCat.of ↥(U ∩ V)) b z =
      pointAugmentation (TopCat.of U)
        ((integralSingularHomology 0).map
          (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) z) at h
  erw [hz', map_zero] at h
  exact h

/-- The coefficient of the first intersection component after the actual
Mayer–Vietoris boundary. This fixes an integral sign convention. -/
def smallMayerVietorisOneCoordinate (a : ↥(U ∩ V)) :
    (smallSingularChains U V).homology 1 ⟶ ModuleCat.of ℤ ℤ :=
  smallMayerVietorisBoundary U V 0 ≫ componentCoefficient (TopCat.of ↥(U ∩ V)) a

/-- Exact integral H₁ calculation for two contractible sets whose intersection
has exactly two path components. No homology or normalization premise. -/
theorem smallMayerVietorisOneCoordinate_bijective [ContractibleSpace U] [ContractibleSpace V]
    (a b : ↥(U ∩ V)) (hab : ¬ Joined a b)
    (hcover : ∀ x : ↥(U ∩ V), Joined x a ∨ Joined x b) :
    Function.Bijective (smallMayerVietorisOneCoordinate U V a) := by
  let δ := smallMayerVietorisBoundary U V 0
  let : Mono δ := (smallMayerVietorisSequence_shortExact U V).mono_δ 1 0 rfl
    (smallMayerVietoris_sum_isZero U V 1 (by decide))
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change componentCoefficient (TopCat.of ↥(U ∩ V)) a (δ z) = 0 at hz
    have hk : homologyMap (smallMayerVietorisSequence U V).f 0 (δ z) = 0 :=
      ConcreteCategory.congr_hom
        ((smallMayerVietorisSequence_shortExact U V).δ_comp 1 0 rfl) z
    have hsum := twoComponent_mayerVietoris_kernel U V a b hab hcover (δ z) hk
    rw [hz, zero_add] at hsum
    have hd := twoComponent_decomposition_apply _ a b hab hcover (δ z)
    rw [hz, hsum, map_zero, map_zero, add_zero] at hd
    exact (ModuleCat.mono_iff_injective δ).mp inferInstance
      (hd.symm.trans δ.hom.map_zero.symm)
  · intro k
    let c := pointHomology (TopCat.of ↥(U ∩ V)) a - pointHomology (TopCat.of ↥(U ∩ V)) b
    have hk : c k ∈ LinearMap.ker (homologyMap (smallMayerVietorisSequence U V).f 0).hom := by
      change homologyMap (smallMayerVietorisSequence U V).f 0 (c k) = 0
      exact ConcreteCategory.congr_hom (pointDifference_mayerVietoris_zero U V a b) k
    rw [← (smallMayerVietoris_exact_at_intersection U V 0).moduleCat_range_eq_ker] at hk
    obtain ⟨z, hz⟩ := hk
    refine ⟨z, ?_⟩
    change componentCoefficient (TopCat.of ↥(U ∩ V)) a (δ z) = k
    change δ z = c k at hz
    rw [hz]
    have hba : ¬ Joined b a := fun h => hab h.symm
    have he : c ≫ componentCoefficient (TopCat.of ↥(U ∩ V)) a = 𝟙 _ := by
      simp [c, Preadditive.sub_comp, pointHomology_coefficient_other (TopCat.of ↥(U ∩ V)) b a hba]
    exact ConcreteCategory.congr_hom he k

def smallMayerVietorisOneIso [ContractibleSpace U] [ContractibleSpace V]
    (a b : ↥(U ∩ V)) (hab : ¬ Joined a b)
    (hcover : ∀ x : ↥(U ∩ V), Joined x a ∨ Joined x b) :
    (smallSingularChains U V).homology 1 ≅ ModuleCat.of ℤ ℤ := by
  haveI := (ConcreteCategory.isIso_iff_bijective (smallMayerVietorisOneCoordinate U V a)).mpr
    (smallMayerVietorisOneCoordinate_bijective U V a b hab hcover)
  exact asIso (smallMayerVietorisOneCoordinate U V a)

/-- Full integral H₁ with the sign fixed by the ordered two intersection components. -/
def openCoverMayerVietorisOneIso [ContractibleSpace U] [ContractibleSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (a b : ↥(U ∩ V)) (hab : ¬ Joined a b)
    (hcover : ∀ x : ↥(U ∩ V), Joined x a ∨ Joined x b) :
    (integralSingularHomology 1).obj (TopCat.of X) ≅ ModuleCat.of ℤ ℤ :=
  (openCoverSmallHomologyIso U V hU hV hUV 1).symm ≪≫
    smallMayerVietorisOneIso U V a b hab hcover

end

/-- An inclusion (indeed any map) from a path-connected space is injective
on integral H₀. The augmentation provides an explicit left inverse. -/
theorem integralHomologyZero_map_injective {A X : TopCat.{0}}
    [PathConnectedSpace A] (f : A ⟶ X) :
    Function.Injective ((integralSingularHomology 0).map f) := by
  let a : A := Classical.choice (inferInstance : Nonempty A)
  have hs : (integralSingularHomology 0).map f ≫
      pointAugmentation X ≫ pointHomology A a = 𝟙 _ := by
    apply pointHomology_hom_ext A
    intro x
    simp only [← Category.assoc, pointHomology_map, pointHomology_augmentation,
      Category.id_comp, Category.comp_id]
    exact pointHomology_eq_of_joined A (PathConnectedSpace.joined a x)
  intro x y h
  have hx := ConcreteCategory.congr_hom hs x
  have hy := ConcreteCategory.congr_hom hs y
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hx hy
  rw [h] at hx
  exact hx.symm.trans hy

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Two contractible open sets with path-connected intersection have zero
integral H₁. The connected-intersection hypothesis is essential. -/
theorem openCover_homologyOne_isZero [ContractibleSpace U] [ContractibleSpace V]
    [PathConnectedSpace ↥(U ∩ V)]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    IsZero ((integralSingularHomology 1).obj (TopCat.of X)) := by
  let δ := smallMayerVietorisBoundary U V 0
  let : Mono δ := (smallMayerVietorisSequence_shortExact U V).mono_δ 1 0 rfl
    (smallMayerVietoris_sum_isZero U V 1 (by decide))
  have hf : homologyMap (smallMayerVietorisSequence U V).f 0 ≫ homologyMap biprod.fst 0 =
      (integralSingularHomology 0).map
        (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) := by
    erw [← homologyMap_comp]
    congr 1
    exact biprod.lift_fst _ _
  have hz : IsZero ((smallSingularChains U V).homology 1) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply subsingleton_of_forall_eq 0
    intro z
    have hk : homologyMap (smallMayerVietorisSequence U V).f 0 (δ z) = 0 :=
      ConcreteCategory.congr_hom
        ((smallMayerVietorisSequence_shortExact U V).δ_comp 1 0 rfl) z
    have hi : (integralSingularHomology 0).map
        (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) (δ z) = 0 := by
      erw [← hf, ModuleCat.comp_apply]
      erw [hk]
      exact map_zero _
    have hd : δ z = 0 := integralHomologyZero_map_injective _ (hi.trans (map_zero _).symm)
    exact (ModuleCat.mono_iff_injective δ).mp inferInstance (hd.trans (map_zero _).symm)
  exact hz.of_iso (openCoverSmallHomologyIso U V hU hV hUV 1).symm

end

section
open CategoryTheory ContinuousMap

/-- Radial normalization gives a genuine homotopy equivalence of the
punctured vector space with its unit sphere. -/
def puncturedVectorSphereHomotopyEquiv (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ({0}ᶜ : Set V) ≃ₕ Metric.sphere (0 : V) 1 := by
  letI : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  let e := Classical.choice (ContractibleSpace.hequiv_unit (Set.Ioi (0 : ℝ)))
  exact (homeomorphUnitSphereProd V).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

end

section
open Metric ContinuousMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sphere with one pole removed is the actual orthogonal hyperplane. -/
def spherePoleHomeomorph (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

@[simp] theorem spherePoleHomeomorph_apply (v : sphere (0 : E) 1)
    (x : ({v}ᶜ : Set (sphere (0 : E) 1))) :
    spherePoleHomeomorph v x = stereographic (norm_eq_of_mem_sphere v) x.val := rfl

theorem sphere_pole_ne_neg (v : sphere (0 : E) 1) : v ≠ -v := by
  intro h
  have h' : (v : E) = -(v : E) := congrArg Subtype.val h
  have hz : (v : E) = 0 := by
    have : (2 : ℝ) • (v : E) = 0 := by rw [two_smul]; exact (congrArg (fun x : E => x + (v : E)) h').trans (neg_add_cancel _)
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have := norm_eq_of_mem_sphere v
  simp [hz] at this

theorem sphere_poles_open_cover (v : sphere (0 : E) 1) :
    IsOpen ({v}ᶜ : Set (sphere (0 : E) 1)) ∧
    IsOpen ({-v}ᶜ : Set (sphere (0 : E) 1)) ∧
    ({v}ᶜ : Set (sphere (0 : E) 1)) ∪ {-v}ᶜ = Set.univ := by
  refine ⟨isOpen_compl_singleton, isOpen_compl_singleton, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases h : x = v
  · exact Or.inr (h ▸ sphere_pole_ne_neg v)
  · exact Or.inl h

theorem spherePole_contractible (v : sphere (0 : E) 1) :
    ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (spherePoleHomeomorph v).contractibleSpace

/-- Stereographic projection identifies the overlap of the two pole charts
with the punctured orthogonal hyperplane. -/
def spherePoleOverlapHomeomorph (v : sphere (0 : E) 1) :
    ↥(({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ) ≃ₜ
      ({0}ᶜ : Set (ℝ ∙ (v : E))ᗮ) := by
  let e := spherePoleHomeomorph v
  let s : ({v}ᶜ : Set (sphere (0 : E) 1)) :=
    ⟨-v, by simpa using (sphere_pole_ne_neg v).symm⟩
  have hs : e s = 0 := stereographic_apply_neg v
  let e' : ({s}ᶜ : Set ({v}ᶜ : Set (sphere (0 : E) 1))) ≃ₜ
      ({0}ᶜ : Set (ℝ ∙ (v : E))ᗮ) := e.subtype (fun x => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [← hs, e.injective.eq_iff])
  refine Homeomorph.trans ?_ e'
  exact
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, by
        intro h
        exact x.property.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.val.val, x.val.property, by
        intro h
        exact x.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The overlap of opposite pole charts is homotopy equivalent to the equator. -/
def spherePoleOverlapHomotopyEquiv (v : sphere (0 : E) 1) :
    ↥(({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ) ≃ₕ
      sphere (0 : (ℝ ∙ (v : E))ᗮ) 1 :=
  (spherePoleOverlapHomeomorph v).toHomotopyEquiv.trans
    (puncturedVectorSphereHomotopyEquiv _)

end

section
open CategoryTheory Metric

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual integral homology suspension isomorphism for a unit sphere,
obtained from its pole cover and the actual equator. -/
def sphereEquatorHomologyIso (v : sphere (0 : E) 1) (n : ℕ) (hn : n ≠ 0) :
    (integralSingularHomology (n+1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (integralSingularHomology n).obj (TopCat.of (sphere (0 : (ℝ ∙ (v : E))ᗮ) 1)) := by
  letI := spherePole_contractible v
  letI := spherePole_contractible (-v)
  obtain ⟨hU, hV, hUV⟩ := sphere_poles_open_cover v
  exact openCoverMayerVietorisBoundaryIso _ _ hU hV hUV n hn ≪≫
    integralHomologyHomotopyIso (spherePoleOverlapHomotopyEquiv v) n

/-- Restriction of a real linear isometry equivalence to actual unit spheres. -/
def linearIsometrySphereHomeomorph {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  e.toHomeomorph.subtype (fun x => by simp)

/-- The equator has the expected Euclidean dimension. -/
def sphereEquatorEuclideanHomeomorph (d : ℕ) [Fact (Module.finrank ℝ E = d+1)]
    (v : sphere (0 : E) 1) :
    sphere (0 : (ℝ ∙ (v : E))ᗮ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  linearIsometrySphereHomeomorph
    (OrthonormalBasis.fromOrthogonalSpanSingleton d
      (show (v : E) ≠ 0 by
        intro h
        have := norm_eq_of_mem_sphere v
        simp [h] at this)).repr

/-- Degree recursion to a sphere in one less real dimension. The base H₁
calculation is not included in this statement. -/
def sphereEuclideanHomologyStep (d : ℕ) [Fact (Module.finrank ℝ E = d+1)]
    (v : sphere (0 : E) 1) (n : ℕ) (hn : n ≠ 0) :
    (integralSingularHomology (n+1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (integralSingularHomology n).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  sphereEquatorHomologyIso v n hn ≪≫
    (integralSingularHomology n).mapIso (TopCat.isoOfHomeo (sphereEquatorEuclideanHomeomorph d v))

end

/-- Nonzero vectors transport under an actual continuous linear equivalence. -/
def continuousLinearEquivPuncturedHomeomorph {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set F) :=
  e.toHomeomorph.subtype (fun x => by simp)

/-- In a real plane, the overlap of the two pole charts is the punctured real line. -/
def spherePlaneOverlapRealHomeomorph {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 1+1)]
    (v : sphere (0 : E) 1) :
    ↥(({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ) ≃ₜ ({0}ᶜ : Set ℝ) :=
  (spherePoleOverlapHomeomorph v).trans (continuousLinearEquivPuncturedHomeomorph
    ((OrthonormalBasis.fromOrthogonalSpanSingleton 1
      (show (v : E) ≠ 0 by
        intro h
        have := norm_eq_of_mem_sphere v
        simp [h] at this)).repr.toContinuousLinearEquiv.trans
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))))

/-- The signs lie in different path components of the actual punctured real line. -/
theorem puncturedReal_not_joined :
    ¬ Joined (⟨-1, by simp⟩ : ({0}ᶜ : Set ℝ)) ⟨1, by simp⟩ := by
  rintro ⟨p⟩
  have hc : Continuous (fun t => (p t : ℝ)) := continuous_subtype_val.comp p.continuous
  have hz : (0 : ℝ) ∈ Set.range (fun t => (p t : ℝ)) :=
    intermediate_value_univ 0 1 hc (by simp)
  obtain ⟨t, ht⟩ := hz
  exact (p t).property ht

/-- Nonzero integral H₁ of the actual unit sphere of any real plane. -/
theorem planeSphere_homologyOne_nonzero {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 1+1)]
    (v : sphere (0 : E) 1) :
    ∃ z : (integralSingularHomology 1).obj (TopCat.of (sphere (0 : E) 1)), z ≠ 0 := by
  let := spherePole_contractible v
  let := spherePole_contractible (-v)
  obtain ⟨hU, hV, hUV⟩ := sphere_poles_open_cover v
  let e := spherePlaneOverlapRealHomeomorph v
  let a : ({0}ᶜ : Set ℝ) := ⟨-1, by simp⟩
  let b : ({0}ᶜ : Set ℝ) := ⟨1, by simp⟩
  apply openCover_homologyOne_nonzero _ _ hU hV hUV (e.symm a) (e.symm b)
  intro h
  have hh := h.map e.continuous
  simp only [e.apply_symm_apply] at hh
  exact puncturedReal_not_joined hh

/-- The punctured real line has exactly its negative and positive path components. -/
theorem puncturedReal_two_components (x : ({0}ᶜ : Set ℝ)) :
    Joined x (⟨-1, by simp⟩ : ({0}ᶜ : Set ℝ)) ∨ Joined x ⟨1, by simp⟩ := by
  have hx : (x : ℝ) ≠ 0 := x.property
  rcases lt_or_gt_of_ne hx with hx | hx
  · left
    have h := ((convex_Iio (0 : ℝ)).isPathConnected ⟨-1, by norm_num⟩).joinedIn
      (x : ℝ) hx (-1) (by norm_num)
    exact (h.mono (by intro y hy; exact ne_of_lt hy)).joined_subtype
  · right
    have h := ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, by norm_num⟩).joinedIn
      (x : ℝ) hx 1 (by norm_num)
    exact (h.mono (by intro y hy; exact ne_of_gt hy)).joined_subtype

/-- Integral H₁ of a plane sphere, normalized by the ordered negative/positive
components of its chosen stereographic overlap. -/
def planeSphereHomologyOneIso {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 1+1)]
    (v : sphere (0 : E) 1) :
    (integralSingularHomology 1).obj (TopCat.of (sphere (0 : E) 1)) ≅ ModuleCat.of ℤ ℤ := by
  letI := spherePole_contractible v
  letI := spherePole_contractible (-v)
  obtain ⟨hU, hV, hUV⟩ := sphere_poles_open_cover v
  let e := spherePlaneOverlapRealHomeomorph v
  let a : ({0}ᶜ : Set ℝ) := ⟨-1, by simp⟩
  let b : ({0}ᶜ : Set ℝ) := ⟨1, by simp⟩
  apply openCoverMayerVietorisOneIso _ _ hU hV hUV (e.symm a) (e.symm b)
  · intro h
    have hh := h.map e.continuous
    simp only [e.apply_symm_apply] at hh
    exact puncturedReal_not_joined hh
  · intro x
    rcases puncturedReal_two_components (e x) with hx | hx
    · left
      simpa only [e.symm_apply_apply] using hx.map e.symm.continuous
    · right
      simpa only [e.symm_apply_apply] using hx.map e.symm.continuous

open CategoryTheory Limits Metric
section

/-- The actual real zero-sphere has no positive integral homology. -/
theorem realSphere_positiveHomology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of (sphere (0 : ℝ) 1))) := by
  have hf : (sphere (0 : ℝ) 1).Finite := by
    rw [Real.sphere_eq_pair 0 (by norm_num)]
    exact Set.toFinite _
  let := hf.fintype
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of (sphere (0 : ℝ) 1)) hn

end

section
open CategoryTheory ContinuousMap Metric

private def addCircleSphere : AddCircle (1 : ℝ) ≃ₜ sphere (0 : ℂ) 1 :=
  AddCircle.homeomorphCircle one_ne_zero

/-- The first integral homology of the circle with period one. -/
def addCircleHomologyOneIso :
    (integralSingularHomology 1).obj (TopCat.of (AddCircle (1 : ℝ))) ≅
      ModuleCat.of ℤ ℤ := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (integralSingularHomology 1).mapIso (TopCat.isoOfHomeo addCircleSphere) ≪≫
    planeSphereHomologyOneIso (1 : Circle)

/-- Higher integral homology of the circle vanishes. -/
theorem addCircle_higherHomology_isZero (n : ℕ) (hn : n ≠ 0) :
    Limits.IsZero ((integralSingularHomology (n + 1)).obj (TopCat.of (AddCircle (1 : ℝ)))) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let v : sphere (0 : ℂ) 1 := (1 : Circle)
  let := spherePole_contractible v
  let := spherePole_contractible (-v)
  obtain ⟨hU, hV, hUV⟩ := sphere_poles_open_cover v
  let e := (spherePlaneOverlapRealHomeomorph v).toHomotopyEquiv.trans
    (puncturedVectorSphereHomotopyEquiv ℝ)
  apply (realSphere_positiveHomology_isZero n hn).of_iso
  exact (integralSingularHomology (n + 1)).mapIso (TopCat.isoOfHomeo addCircleSphere) ≪≫
    openCoverMayerVietorisBoundaryIso _ _ hU hV hUV n hn ≪≫ integralHomologyHomotopyIso e n

end

end
end Kaplansky
end
end OAI

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open scoped unitInterval

noncomputable section

private abbrev PeriodOneCircle := AddCircle (1 : ℝ)

private def intervalPath : Path (0 : ℝ) 1 where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  source' := rfl
  target' := rfl

/-- The positive loop around the circle with period one, obtained
from the interval of length one by identifying its endpoints. -/
def positiveCircleLoop : Path (0 : PeriodOneCircle) 0 :=
  (intervalPath.map (AddCircle.continuous_mk' (1 : ℝ))).cast
    (by simp) (AddCircle.coe_period (1 : ℝ)).symm

@[simp] theorem positiveCircleLoop_apply (t : I) :
    positiveCircleLoop t = ((t : ℝ) : PeriodOneCircle) := rfl

private theorem circleCover : IsAddQuotientCoveringMap
    (fun x : ℝ => (x : PeriodOneCircle)) (AddSubgroup.zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)

private def circleFiberZero : ((↑) : ℝ → PeriodOneCircle) ⁻¹' {0} :=
  ⟨0, by simp⟩

private def circleFiberOne : ((↑) : ℝ → PeriodOneCircle) ⁻¹' {0} :=
  ⟨1, AddCircle.coe_period (1 : ℝ)⟩

private theorem positiveCircleLoop_monodromy :
    circleCover.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk positiveCircleLoop) circleFiberZero = circleFiberOne := by
  apply circleCover.isCoveringMap.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk intervalPath)
  change Path.Homotopic.Quotient.mk (intervalPath.map circleCover.isCoveringMap.continuous) =
    Path.Homotopic.Quotient.mk (positiveCircleLoop.cast circleFiberZero.property circleFiberOne.property)
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

private abbrev IntegerTranslations := AddSubgroup.zmultiples (1 : ℝ)

private def integerTranslationHom : ℤ →+ IntegerTranslations :=
  (Int.castAddHom ℝ).codRestrict _ fun z => AddSubgroup.intCast_mem_zmultiples_one z

private theorem integerTranslationHom_bijective : Function.Bijective integerTranslationHom := by
  refine ⟨fun z w h => Int.cast_injective (congrArg Subtype.val h), ?_⟩
  intro t
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp t.property
  refine ⟨k, Subtype.ext ?_⟩
  change (k : ℝ) = t.val
  simpa only [zsmul_eq_mul, mul_one] using hk

private def integerTranslationEquiv : IntegerTranslations ≃+ ℤ :=
  (AddEquiv.ofBijective integerTranslationHom integerTranslationHom_bijective).symm

private def translationToInteger :
    (Multiplicative IntegerTranslations)ᵐᵒᵖ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (integerTranslationEquiv (Multiplicative.toAdd x.unop))
  map_one' := by
    change Multiplicative.ofAdd (integerTranslationEquiv 0) = Multiplicative.ofAdd 0
    rw [map_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (integerTranslationEquiv
      (Multiplicative.toAdd y.unop + Multiplicative.toAdd x.unop)) =
      Multiplicative.ofAdd (integerTranslationEquiv (Multiplicative.toAdd x.unop) +
        integerTranslationEquiv (Multiplicative.toAdd y.unop))
    rw [map_add, add_comm]

/-- The additive integer winding homomorphism expressed on the
fundamental group, with the positive loop assigned the value one. -/
def circleWindingHom : FundamentalGroup PeriodOneCircle 0 →* Multiplicative ℤ :=
  translationToInteger.comp (circleCover.fundamentalGroupToMulOpposite circleFiberZero)

private theorem positiveCircleLoop_winding :
    circleWindingHom (Path.Homotopic.Quotient.mk positiveCircleLoop) = Multiplicative.ofAdd 1 := by
  let a : IntegerTranslations := integerTranslationHom 1
  have hg : circleCover.fundamentalGroupToMulOpposite circleFiberZero
      (Path.Homotopic.Quotient.mk positiveCircleLoop) =
        MulOpposite.op (Multiplicative.ofAdd a) := by
    apply (circleCover.fundamentalGroupToMulOpposite_apply_eq_Iff).mpr
    rw [positiveCircleLoop_monodromy]
    change (a : ℝ) + 0 = 1
    change ((1 : ℤ) : ℝ) + 0 = 1
    norm_num
  change translationToInteger (circleCover.fundamentalGroupToMulOpposite circleFiberZero
    (Path.Homotopic.Quotient.mk positiveCircleLoop)) = _
  rw [hg]
  change Multiplicative.ofAdd (integerTranslationEquiv (integerTranslationHom 1)) = _
  exact congrArg Multiplicative.ofAdd
    ((AddEquiv.ofBijective integerTranslationHom integerTranslationHom_bijective).symm_apply_apply 1)

private abbrev CircleTop := TopCat.of PeriodOneCircle

private def abelianWinding : AbelianLoops CircleTop 0 →+ ℤ :=
  (Abelianization.lift circleWindingHom).toAdditive

private def circleHomologyWinding :
    (OMA.S_mo_157395.integralHomology 1).obj CircleTop ⟶ IntegralCoefficients.{0} :=
  homologyOneToAbelianLoops (X := CircleTop) 0 ≫
    ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
      abelianWinding.toIntLinearMap)

private theorem positiveCircleLoop_class_winding :
    loopHomologyClass (X := CircleTop) positiveCircleLoop ≫ circleHomologyWinding = 𝟙 _ := by
  unfold circleHomologyWinding
  rw [← Category.assoc, loopHomologyClass_label]
  have h : abelianWinding (Additive.ofMul
      (Abelianization.of (G := FundamentalGroup PeriodOneCircle 0)
        (Path.Homotopic.Quotient.mk positiveCircleLoop))) = 1 := by
    change Multiplicative.toAdd (Abelianization.lift circleWindingHom
      (Abelianization.of (G := FundamentalGroup PeriodOneCircle 0)
        (Path.Homotopic.Quotient.mk positiveCircleLoop))) = _
    rw [Abelianization.lift_apply_of, positiveCircleLoop_winding]
    rfl
  apply ModuleCat.hom_ext
  ext x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply, coefficientMorphism, LinearMap.toSpanSingleton_apply]
  change abelianWinding (x.down • Additive.ofMul
    (Abelianization.of (G := FundamentalGroup PeriodOneCircle 0)
        (Path.Homotopic.Quotient.mk positiveCircleLoop))) = x.down
  rw [map_zsmul, h, zsmul_eq_mul, mul_one]
  simp

private theorem integralEnd_comp_comm (f g : IntegralCoefficients.{0} ⟶ IntegralCoefficients.{0}) :
    f ≫ g = g ≫ f := by
  have evaluation (h : IntegralCoefficients.{0} ⟶ IntegralCoefficients.{0}) (x : ULift.{0} ℤ) :
      (h.hom x).down = x.down * (h.hom (ULift.up 1)).down := by
    have hx : x = x.down • (ULift.up 1 : ULift.{0} ℤ) := by
      apply ULift.ext
      change x.down = x.down * 1
      rw [mul_one]
    nth_rw 1 [hx]
    rw [LinearMap.map_smul]
    rfl
  apply ModuleCat.hom_ext
  ext x
  change (g.hom (f.hom x)).down = (f.hom (g.hom x)).down
  rw [evaluation g (f.hom x), evaluation f (g.hom x), evaluation f x, evaluation g x]
  ring

/-- The positive loop is a generator of the integral first homology
of the period-one circle. -/
def positiveCircleHomologyIso :
    IntegralCoefficients.{0} ≅ (OMA.S_mo_157395.integralHomology 1).obj CircleTop := by
  let H := (OMA.S_mo_157395.integralHomology 1).obj CircleTop
  let f : IntegralCoefficients.{0} ⟶ H := loopHomologyClass positiveCircleLoop
  let g : H ⟶ IntegralCoefficients.{0} := circleHomologyWinding
  let e : H ≅ IntegralCoefficients.{0} :=
    integralHomologyIsoPlain 1 CircleTop ≪≫ OAI.Kaplansky.addCircleHomologyOneIso ≪≫
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.symm
  let a := f ≫ e.hom
  let b := e.inv ≫ g
  have h : a ≫ b = 𝟙 _ := by
    dsimp only [a, b]
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact positiveCircleLoop_class_winding
  let e' : IntegralCoefficients.{0} ≅ IntegralCoefficients.{0} :=
    ⟨a, b, h, (integralEnd_comp_comm b a).trans h⟩
  exact e' ≪≫ e.symm

theorem positiveCircleHomologyIso_hom :
    positiveCircleHomologyIso.hom = loopHomologyClass (X := CircleTop) positiveCircleLoop := by
  let e : (OMA.S_mo_157395.integralHomology 1).obj CircleTop ≅ IntegralCoefficients.{0} :=
    integralHomologyIsoPlain 1 CircleTop ≪≫ OAI.Kaplansky.addCircleHomologyOneIso ≪≫
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.symm
  change (loopHomologyClass (X := CircleTop) positiveCircleLoop ≫ e.hom) ≫ e.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end
end OMA.Mo157395

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open scoped Simplicial

universe u

noncomputable section

variable {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)]

private def sigmaTopInclusion (j : J) : TopCat.of (X j) ⟶ TopCat.of (Σ j, X j) :=
  TopCat.ofHom ⟨Sigma.mk j, continuous_sigmaMk⟩

/-- A simplex of a topological disjoint union lies in one uniquely determined summand. -/
theorem singularSigma_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun s : Σ j, (TopCat.toSSet.obj (TopCat.of (X j))).obj n =>
      (TopCat.toSSet.map (sigmaTopInclusion X s.1)).app n s.2) := by
  classical
  let Z := SimplexCategory.toTop.{u}.obj n.unop
  let z : Z := Classical.arbitrary Z
  constructor
  · rintro ⟨i, s⟩ ⟨j, t⟩ h
    let s' : Z ⟶ TopCat.of (X i) := s.down
    let t' : Z ⟶ TopCat.of (X j) := t.down
    have he (p : Z) : Sigma.mk i (s' p) = Sigma.mk j (t' p) := by
      let value (a : (TopCat.toSSet.obj (TopCat.of (Σ i, X i))).obj n) : Σ i, X i :=
        (show Z ⟶ TopCat.of (Σ i, X i) from a.down) p
      exact congrArg value h
    have hij : i = j := congrArg Sigma.fst (he z)
    subst j
    congr 1
    apply ULift.ext
    change s' = (show Z ⟶ TopCat.of (X i) from t.down)
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    exact (sigma_mk_injective (β := X)) (he p)
  · intro s
    let f : C(Z, Σ j, X j) := s.down.hom
    let j := (f z).1
    let : TopologicalSpace J := ⊥
    let : DiscreteTopology J := ⟨rfl⟩
    have hj : Continuous (fun p : Z => (f p).1) := by
      have hc : Continuous (Sigma.fst : (Σ j, X j) → J) :=
        continuous_sigma fun _ => continuous_const
      exact hc.comp f.continuous
    have hx (p : Z) : (f p).1 = j := PreconnectedSpace.constant inferInstance hj (x := p) (y := z)
    have hex (p : Z) : ∃ q : X j, Sigma.mk j q = f p := by
      rcases e : f p with ⟨i, q⟩
      have hij := hx p
      rw [e] at hij
      change i = j at hij
      subst i
      exact ⟨q, rfl⟩
    choose g hg using hex
    have hc : Continuous g := by
      apply (IsOpenEmbedding.sigmaMk (i := j) (σ := X)).isInducing.continuous_iff.mpr
      exact f.continuous.congr fun p => (hg p).symm
    refine ⟨⟨j, ULift.up (TopCat.ofHom ⟨g, hc⟩)⟩, ?_⟩
    apply ULift.ext
    change TopCat.ofHom ⟨g, hc⟩ ≫ sigmaTopInclusion X j =
      (show Z ⟶ TopCat.of (Σ i, X i) from s.down)
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact hg

private def singularSigmaCofan :
    Cofan (fun j => TopCat.toSSet.obj (TopCat.of (X j))) :=
  Cofan.mk (TopCat.toSSet.obj (TopCat.of (Σ j, X j)))
    (fun j => TopCat.toSSet.map (sigmaTopInclusion X j))

private def singularSigmaEvaluationIsColimit (n : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type u)).obj n).mapCocone
      (singularSigmaCofan X)) := by
  let e := Equiv.ofBijective _ (singularSigma_bijective X n)
  let c := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n).mapCocone (singularSigmaCofan X)
  change IsColimit c
  refine {
    desc := fun s => ↾fun x => s.ι.app ⟨(e.symm x).1⟩ (e.symm x).2
    fac := ?_
    uniq := ?_ }
  · rintro s ⟨j⟩
    ext x
    change s.ι.app ⟨(e.symm (e ⟨j, x⟩)).1⟩ (e.symm (e ⟨j, x⟩)).2 = s.ι.app ⟨j⟩ x
    rw [e.symm_apply_apply]
  · intro s f hf
    ext x
    obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective x
    change f (e ⟨j, y⟩) = s.ι.app ⟨(e.symm (e ⟨j, y⟩)).1⟩ (e.symm (e ⟨j, y⟩)).2
    rw [e.symm_apply_apply]
    exact congrFun (congrArg (fun g => g.hom) (hf ⟨j⟩)) y

/-- The singular simplicial set of a topological disjoint union is the
categorical coproduct of its singular simplicial sets. -/
def singularSigmaIsColimit : IsColimit (singularSigmaCofan X) :=
  evaluationJointlyReflectsColimits _ (singularSigmaEvaluationIsColimit X)

private abbrev SpaceChains (R : ModuleCat.{u} ℤ) :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj R

private def singularSigmaChainCofan (R : ModuleCat.{u} ℤ) :
    Cofan (fun j => (SpaceChains R).obj (TopCat.of (X j))) :=
  Cofan.mk ((SpaceChains R).obj (TopCat.of (Σ j, X j)))
    (fun j => (SpaceChains R).map (sigmaTopInclusion X j))

/-- Singular chains of the disjoint union are the coproduct of the
singular chain complexes of the summands. -/
def singularSigmaChainIsColimit (R : ModuleCat.{u} ℤ) :
    IsColimit (singularSigmaChainCofan X R) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  let A := sigmaConst.obj R
  letI : PreservesColimitsOfShape (Discrete J) A :=
    (sigmaConstAdj R).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (.op ⦋n⦌)
  let c := singularSigmaCofan X
  let hc := (Cofan.isColimitMapCoconeEquiv ev _ c)
    (singularSigmaEvaluationIsColimit X (.op ⦋n⦌))
  have hA := (Cofan.isColimitMapCoconeEquiv A _ _) (isColimitOfPreserves A hc)
  exact (Cofan.isColimitMapCoconeEquiv _ _ _).symm hA

/-- A natural chain isomorphism induced by the summand inclusions. -/
def singularSigmaChainIso (R : ModuleCat.{u} ℤ) :
    (∐ fun j => (SpaceChains R).obj (TopCat.of (X j))) ≅
      (SpaceChains R).obj (TopCat.of (Σ j, X j)) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (singularSigmaChainIsColimit X R)

section Homology

open HomologicalComplex

private abbrev Coeff := ModuleCat.{u} ℤ
private abbrev Ch := ChainComplex Coeff ℕ

variable (K : Discrete J ⥤ Ch.{u}) (n : ℕ)
variable [HasExactColimitsOfShape (Discrete J) Coeff.{u}]

private abbrev diagramShortComplex : ShortComplex (Discrete J ⥤ Coeff.{u}) :=
  (ShortComplex.functorEquivalence (Discrete J) Coeff).inverse.obj
    (K ⋙ shortComplexFunctor Coeff (.down ℕ) n)

private def discreteColimitHomologyIsoData :
    {e : (colimit K).homology n ≅ colimit (K ⋙ homologyFunctor Coeff (.down ℕ) n) //
      ∀ j, homologyMap (colimit.ι K j) n ≫ e.hom =
        colimit.ι (K ⋙ homologyFunctor Coeff (.down ℕ) n) j} := by
  let S := diagramShortComplex K n
  let F := colim (J := Discrete J) (C := Coeff)
  letI : PreservesFiniteLimits F :=
    HasExactColimitsOfShape.preservesFiniteLimits (J := Discrete J) (C := Coeff.{u})
  letI : PreservesColimitsOfSize.{0, 0} F := (colimConstAdj (J := Discrete J)
    (C := Coeff.{u})).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits F := inferInstance
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let h₁ : (colimit K).X ((ComplexShape.down ℕ).prev n) ≅ F.obj S.X₁ :=
    preservesColimitIso (eval Coeff (.down ℕ) _) K
  let h₂ : (colimit K).X n ≅ F.obj S.X₂ :=
    preservesColimitIso (eval Coeff (.down ℕ) _) K
  let h₃ : (colimit K).X ((ComplexShape.down ℕ).next n) ≅ F.obj S.X₃ :=
    preservesColimitIso (eval Coeff (.down ℕ) _) K
  let e : (colimit K).sc n ≅ F.mapShortComplex.obj S := ShortComplex.isoMk h₁ h₂ h₃
    (by
      apply (isColimitOfPreserves (eval Coeff (.down ℕ) _) (colimit.isColimit K)).hom_ext
      intro j
      have c₁ : (colimit.ι K j).prev n ≫ h₁.hom = colimit.ι S.X₁ j :=
        ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
      have c₂ : (colimit.ι K j).f n ≫ h₂.hom = colimit.ι S.X₂ j :=
        ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
      change (colimit.ι K j).prev n ≫ h₁.hom ≫ colimMap S.f =
        (colimit.ι K j).prev n ≫ (colimit K).dTo n ≫ h₂.hom
      calc
        _ = colimit.ι S.X₁ j ≫ colimMap S.f := by
          rw [← Category.assoc, c₁]
          rfl
        _ = S.f.app j ≫ colimit.ι S.X₂ j := ι_colimMap S.f j
        _ = _ := by
          change (K.obj j).dTo n ≫ colimit.ι S.X₂ j = _
          rw [HomologicalComplex.Hom.comm_to_assoc, c₂])
    (by
      apply (isColimitOfPreserves (eval Coeff (.down ℕ) _) (colimit.isColimit K)).hom_ext
      intro j
      have c₂ : (colimit.ι K j).f n ≫ h₂.hom = colimit.ι S.X₂ j :=
        ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
      have c₃ : (colimit.ι K j).next n ≫ h₃.hom = colimit.ι S.X₃ j :=
        ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
      change (colimit.ι K j).f n ≫ h₂.hom ≫ colimMap S.g =
        (colimit.ι K j).f n ≫ (colimit K).dFrom n ≫ h₃.hom
      calc
        _ = colimit.ι S.X₂ j ≫ colimMap S.g := by
          rw [← Category.assoc, c₂]
          rfl
        _ = S.g.app j ≫ colimit.ι S.X₃ j := ι_colimMap S.g j
        _ = _ := by
          change (K.obj j).dFrom n ≫ colimit.ι S.X₃ j = _
          rw [HomologicalComplex.Hom.comm_from_assoc, c₃])
  let e' : S.homology ≅ K ⋙ homologyFunctor Coeff (.down ℕ) n :=
    Discrete.natIso (fun j => (S.mapHomologyIso ((evaluation _ _).obj j)).symm)
  let H := ShortComplex.homologyFunctor Coeff
  refine ⟨H.mapIso e ≪≫ S.mapHomologyIso F ≪≫ F.mapIso e', ?_⟩
  intro j
  let E := (evaluation (Discrete J) Coeff).obj j
  let τ : E ⟶ F := colim.ι j
  let ι := (shortComplexFunctor Coeff (.down ℕ) n).map (colimit.ι K j)
  have hι : ι ≫ e.hom = S.mapNatTrans τ := by
    apply ShortComplex.hom_ext
    · exact ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
    · exact ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
    · exact ι_preservesColimitIso_hom (eval Coeff (.down ℕ) _) K j
  change H.map ι ≫ H.map e.hom ≫ (S.mapHomologyIso F).hom ≫ F.map e'.hom =
    colimit.ι (K ⋙ homologyFunctor Coeff (.down ℕ) n) j
  rw [← H.map_comp_assoc, hι]
  change ShortComplex.homologyMap (S.mapNatTrans τ) ≫
    (S.mapHomologyIso F).hom ≫ F.map e'.hom = _
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  change (S.mapHomologyIso E).hom ≫ colimit.ι S.homology j ≫ colim.map e'.hom = _
  rw [colimit.ι_map]
  change (S.mapHomologyIso E).hom ≫ (S.mapHomologyIso E).inv ≫ _ = _
  exact (S.mapHomologyIso E).hom_inv_id_assoc
    (colimit.ι (K ⋙ homologyFunctor Coeff (.down ℕ) n) j)

/-- For a discrete family, the homology of the colimit complex is the colimit
of the homology modules. The colimit functor on modules is exact. -/
def discreteColimitHomologyIso :
    (colimit K).homology n ≅ colimit (K ⋙ homologyFunctor Coeff (.down ℕ) n) :=
  (discreteColimitHomologyIsoData K n).val

theorem discreteColimitHomologyIso_ι (j : Discrete J) :
    homologyMap (colimit.ι K j) n ≫ (discreteColimitHomologyIso K n).hom =
      colimit.ι (K ⋙ homologyFunctor Coeff (.down ℕ) n) j :=
  (discreteColimitHomologyIsoData K n).property j

theorem discreteColimitHomologyIso_ι_assoc : type_of% (reassoc_of% @discreteColimitHomologyIso_ι) :=
  @(reassoc_of% @discreteColimitHomologyIso_ι)

/-- The singular homology of a topological disjoint union is the
direct sum of its summands' singular homology. -/
def singularSigmaHomologyIso (R : Coeff.{u}) (n : ℕ) :
    (∐ fun j => ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (X j))) ≅
      ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (Σ j, X j)) := by
  let K := Discrete.functor fun j => (SpaceChains R).obj (TopCat.of (X j))
  let H := homologyFunctor Coeff (.down ℕ) n
  let e : Discrete.functor (fun j =>
      ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (X j))) ≅ K ⋙ H :=
    Discrete.natIso (fun _ => Iso.refl _)
  exact colim.mapIso e ≪≫ (discreteColimitHomologyIso K n).symm ≪≫
    H.mapIso (singularSigmaChainIso X R)

theorem singularSigmaHomologyIso_ι (R : Coeff.{u}) (n : ℕ) (j : J) :
    Sigma.ι _ j ≫ (singularSigmaHomologyIso X R n).hom =
      ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).map (sigmaTopInclusion X j) := by
  let K := Discrete.functor fun j => (SpaceChains R).obj (TopCat.of (X j))
  let H := homologyFunctor Coeff (.down ℕ) n
  let D := Discrete.functor (fun j =>
      ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (X j)))
  let e : D ≅ K ⋙ H := Discrete.natIso (fun _ => Iso.refl _)
  let eH := discreteColimitHomologyIso K n
  let eC := singularSigmaChainIso X R
  change colimit.ι D ⟨j⟩ ≫ colim.map e.hom ≫ eH.inv ≫ H.map eC.hom = _
  rw [colimit.ι_map_assoc]
  change 𝟙 _ ≫ colimit.ι (K ⋙ H) ⟨j⟩ ≫ eH.inv ≫ H.map eC.hom = _
  rw [Category.id_comp]
  have hι : colimit.ι (K ⋙ H) ⟨j⟩ ≫ eH.inv = H.map (colimit.ι K ⟨j⟩) := by
    apply (cancel_mono eH.hom).mp
    rw [Category.assoc, eH.inv_hom_id, Category.comp_id]
    exact (discreteColimitHomologyIso_ι K n ⟨j⟩).symm
  calc
    _ = H.map (colimit.ι K ⟨j⟩) ≫ H.map eC.hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun g => g ≫ H.map eC.hom) hι)
    _ = H.map (colimit.ι K ⟨j⟩ ≫ eC.hom) := (H.map_comp _ _).symm
    _ = _ := congrArg (fun f => H.map f)
      ((coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom
        (singularSigmaChainIsColimit X R) ⟨j⟩)

theorem singularSigmaHomologyIso_ι_assoc : type_of% (reassoc_of% @singularSigmaHomologyIso_ι) :=
  @(reassoc_of% @singularSigmaHomologyIso_ι)

/-- If each component has zero homology in a given degree, so does the disjoint union. -/
theorem singularSigma_homology_isZero (R : Coeff.{u}) (n : ℕ)
    (h : ∀ j, IsZero (((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (X j)))) :
    IsZero (((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (Σ j, X j))) := by
  have hz : IsZero (∐ fun j =>
      ((singularHomologyFunctor.{u} Coeff.{u} n).obj R).obj (TopCat.of (X j))) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro j
    exact (h j).eq_of_src _ _
  exact hz.of_iso (singularSigmaHomologyIso X R n).symm

end Homology

end
end OMA.Mo157395

namespace OMA.Mo157395.Attachment

open AlgebraicTopology CategoryTheory CategoryTheory.Limits ContinuousMap Metric Set Topology
open OAI.Kaplansky OMA.S_mo_157395

noncomputable section

private abbrev Integral := ModuleCat.of ℤ (ULift.{0} ℤ)

private def integralHomologyHomotopyEquivIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralHomology n).obj (TopCat.of X) ≅ (integralHomology n).obj (TopCat.of Y) :=
  integralHomologyIsoPlain n (TopCat.of X) ≪≫ integralHomologyHomotopyIso e n ≪≫
    (integralHomologyIsoPlain n (TopCat.of Y)).symm

private theorem integralHomologyHomotopyEquivIso_hom {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    (integralHomologyHomotopyEquivIso e n).hom =
      (integralHomology n).map (TopCat.ofHom e.toFun) := by
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  change ((integralHomologyIsoPlain n (TopCat.of X)).hom ≫
    (integralSingularHomology n).map f) ≫ (integralHomologyIsoPlain n (TopCat.of Y)).inv = _
  rw [← integralHomologyIsoPlain_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem contractible_homology_isZero (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology n).obj (TopCat.of X)) :=
  (integralSingularHomology_isZero_contractible X n hn).of_iso
    (integralHomologyIsoPlain n (TopCat.of X))

private theorem disconnected_homology_isZero (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology n).obj (TopCat.of X)) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n Integral (TopCat.of X) hn

private def openAnnulusHomotopyEquiv (d : ℕ) : OpenAnnulus d ≃ₕ Boundary d := by
  letI : ContractibleSpace (Ioo (1/2 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace ⟨3/4, by norm_num⟩
  let e := Classical.choice (ContractibleSpace.hequiv_unit (Ioo (1/2 : ℝ) 1))
  exact (openAnnulusHomeomorph d).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

private theorem boundary_one_finite : Finite (Boundary 1) := by
  have hs : ({-1, 1} : Set ℝ).Finite := Set.toFinite _
  let f (v : Boundary 1) : ({-1, 1} : Set ℝ) := ⟨v.val 0, by
    have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hnorm : ‖v.val 0‖ = ‖v.val‖ := le_antisymm (norm_le_pi_norm _ _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (v.val 0))).mpr (fun i => by
        have : i = 0 := Subsingleton.elim _ _
        simp only [this, le_refl]))
    rw [hv, Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hnorm
    simpa only [mem_insert_iff, mem_singleton_iff, or_comm] using hnorm⟩
  let : Finite ({-1, 1} : Set ℝ) := hs
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact congrArg (fun q : ({-1, 1} : Set ℝ) => q.val) h

private theorem annulus_one_homology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology n).obj (TopCat.of (OpenAnnulus 1))) := by
  let : Fintype (Boundary 1) := @Fintype.ofFinite _ boundary_one_finite
  exact (disconnected_homology_isZero (Boundary 1) n hn).of_iso
    (integralHomologyHomotopyEquivIso (openAnnulusHomotopyEquiv 1) n)

private theorem annulus_two_higherHomology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology (n + 1)).obj (TopCat.of (OpenAnnulus 2))) := by
  apply (addCircle_higherHomology_isZero n hn).of_iso
  exact integralHomologyHomotopyEquivIso (openAnnulusHomotopyEquiv 2) (n + 1) ≪≫
    (integralHomology (n + 1)).mapIso (TopCat.isoOfHomeo Presentation.squareParameterHomeomorph) ≪≫
    integralHomologyIsoPlain (n + 1) (TopCat.of (AddCircle (1 : ℝ)))

variable {X : Type} [TopologicalSpace X] {J : Type} {d : ℕ}
variable (a : J → C(Boundary d, X))

/-- The continuous map from the overlap of the open cover to the old
space, obtained by radial projection along each attaching disk. -/
def coverIntersectionToOld :
    TopCat.of ↥(outerCollars a ∩ openCells a) ⟶ TopCat.of X :=
  subspaceInclusionOfLE inter_subset_left ≫ TopCat.ofHom (outerCollarsHomotopyEquiv a).toFun

/-- The union of the open cells has no positive homology. -/
theorem openCells_positiveHomology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology n).obj (TopCat.of (openCells a))) := by
  let : ContractibleSpace (Interior d) :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  have hz : IsZero ((integralHomology n).obj (TopCat.of (Σ _ : J, Interior d))) :=
    singularSigma_homology_isZero (fun _ : J => Interior d) Integral n
      (fun _ => contractible_homology_isZero (Interior d) n hn)
  exact hz.of_iso ((integralHomology n).mapIso (TopCat.isoOfHomeo (openCellsHomeomorph a))).symm

private theorem coverIntersection_homology_isZero (n : ℕ)
    (hn : IsZero ((integralHomology n).obj (TopCat.of (OpenAnnulus d)))) :
    IsZero ((integralHomology n).obj (TopCat.of ↥(outerCollars a ∩ openCells a))) := by
  have hz : IsZero ((integralHomology n).obj (TopCat.of (Σ _ : J, OpenAnnulus d))) :=
    singularSigma_homology_isZero (fun _ : J => OpenAnnulus d) Integral n (fun _ => hn)
  exact hz.of_iso ((integralHomology n).mapIso (TopCat.isoOfHomeo (coverIntersectionHomeomorph a))).symm

/-- Attaching one-cells to a discrete space gives zero homology in degree
at least two. This applies to the rose and to graphs with multiple vertices. -/
theorem graph_higherHomology_isZero [TotallyDisconnectedSpace X]
    (a : J → C(Boundary 1, X)) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralHomology (n + 1)).obj (TopCat.of (Space a))) :=
  openCover_homology_isZero _ _ (isOpen_outerCollars a) (isOpen_openCells a)
    (outerCollars_union_openCells a) n
    ((disconnected_homology_isZero X (n + 1) (Nat.succ_ne_zero _)).of_iso
      (integralHomologyHomotopyEquivIso (outerCollarsHomotopyEquiv a) (n + 1)))
    (openCells_positiveHomology_isZero a (n + 1) (Nat.succ_ne_zero _))
    (coverIntersection_homology_isZero a n (annulus_one_homology_isZero n hn))

/-- The second homology of a two-cell attachment over a space whose
second homology vanishes is the kernel of the actual attaching map on
first homology, parametrized by the open annuli. -/
def attachTwo_homologyTwoIsoKernel (a : J → C(Boundary 2, X))
    (hX : IsZero ((integralHomology 2).obj (TopCat.of X))) :
    (integralHomology 2).obj (TopCat.of (Space a)) ≅
      kernel ((integralHomology 1).map (coverIntersectionToOld a)) := by
  let U := outerCollars a
  let V := openCells a
  let g : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom (outerCollarsHomotopyEquiv a).toFun
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  let e := integralHomologyHomotopyEquivIso (outerCollarsHomotopyEquiv a) 1
  have hg : e.hom = (integralHomology 1).map g :=
    integralHomologyHomotopyEquivIso_hom (outerCollarsHomotopyEquiv a) 1
  letI : IsIso ((integralHomology 1).map g) := hg ▸ e.isIso_hom
  let e₂ := openCover_secondHomologyIsoKernelLeft U V (isOpen_outerCollars a) (isOpen_openCells a)
    (outerCollars_union_openCells a)
    (hX.of_iso (integralHomologyHomotopyEquivIso (outerCollarsHomotopyEquiv a) 2))
    (openCells_positiveHomology_isZero a 2 (by decide))
    (openCells_positiveHomology_isZero a 1 (by decide))
  have hfg : (integralHomology 1).map f ≫ (integralHomology 1).map g =
      (integralHomology 1).map (coverIntersectionToOld a) := (Functor.map_comp _ _ _).symm
  exact e₂ ≪≫ (kernelCompMono ((integralHomology 1).map f) ((integralHomology 1).map g)).symm ≪≫
    kernelIsoOfEq hfg

private theorem twoCellCover_overlap_homologyZero_mono (a : J → C(Boundary 2, X)) :
    Mono ((integralSingularHomology 0).map
      (subspaceInclusionOfLE (inter_subset_right :
        outerCollars a ∩ openCells a ⊆ openCells a))) := by
  let U := outerCollars a
  let V := openCells a
  let eI := coverIntersectionHomeomorph a
  let eV := openCellsHomeomorph a
  let r₀ : Ioo (1/2 : ℝ) 1 := ⟨3/4, by norm_num⟩
  let b := Presentation.squareParameterHomeomorph.symm (0 : AddCircle (1 : ℝ))
  let p₀ := (openAnnulusHomeomorph 2).symm (b, r₀)
  let q : (Σ _ : J, Interior 2) → (Σ _ : J, OpenAnnulus 2) :=
    fun z => ⟨z.1, p₀⟩
  have hq : Continuous q := by
    apply continuous_sigma
    intro i
    change Continuous (fun _ : Interior 2 => (⟨i, p₀⟩ : Σ _ : J, OpenAnnulus 2))
    exact continuous_const
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of V := subspaceInclusionOfLE inter_subset_right
  let g : TopCat.of V ⟶ TopCat.of ↥(U ∩ V) :=
    TopCat.ofHom ⟨fun v => eI (q (eV.symm v)), eI.continuous.comp (hq.comp eV.symm.continuous)⟩
  apply homologyZero_map_mono_of_component_retraction f g
  intro v
  obtain ⟨⟨i, p⟩, rfl⟩ := eI.surjective v
  have hf : f (eI ⟨i, p⟩) = eV ⟨i, p.val⟩ := by
    apply Subtype.ext
    rfl
  rw [hf]
  change Joined (eI (q (eV.symm (eV ⟨i, p.val⟩)))) (eI ⟨i, p⟩)
  rw [eV.symm_apply_apply]
  let : PathConnectedSpace (Boundary 2) :=
    Presentation.squareParameterHomeomorph.symm.surjective.pathConnectedSpace
      Presentation.squareParameterHomeomorph.symm.continuous
  let : ContractibleSpace (Ioo (1/2 : ℝ) 1) := (convex_Ioo _ _).contractibleSpace ⟨r₀.val, r₀.property⟩
  let : PathConnectedSpace (OpenAnnulus 2) :=
    (openAnnulusHomeomorph 2).symm.surjective.pathConnectedSpace
      (openAnnulusHomeomorph 2).symm.continuous
  exact ⟨(PathConnectedSpace.somePath p₀ p).map (eI.continuous.comp continuous_sigmaMk)⟩

/-- The first homology of a two-cell attachment is the cokernel of the
same geometric attaching map that computes its second homology. -/
def attachTwo_homologyOneIsoCokernel (a : J → C(Boundary 2, X)) :
    (integralHomology 1).obj (TopCat.of (Space a)) ≅
      cokernel ((integralHomology 1).map (coverIntersectionToOld a)) := by
  let U := outerCollars a
  let V := openCells a
  let g : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom (outerCollarsHomotopyEquiv a).toFun
  let f : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U := subspaceInclusionOfLE inter_subset_left
  let e := integralHomologyHomotopyEquivIso (outerCollarsHomotopyEquiv a) 1
  have hg : e.hom = (integralHomology 1).map g :=
    integralHomologyHomotopyEquivIso_hom (outerCollarsHomotopyEquiv a) 1
  let e₁ := openCover_firstHomologyIsoCokernelLeft U V (isOpen_outerCollars a) (isOpen_openCells a)
    (outerCollars_union_openCells a)
    (openCells_positiveHomology_isZero a 1 (by decide)) (twoCellCover_overlap_homologyZero_mono a)
  have hfg : (integralHomology 1).map f ≫ (integralHomology 1).map g =
      (integralHomology 1).map (coverIntersectionToOld a) := (Functor.map_comp _ _ _).symm
  exact e₁ ≪≫ cokernel.mapIso _ _ (Iso.refl _) e (by
    change (integralHomology 1).map f ≫ e.hom =
      𝟙 _ ≫ (integralHomology 1).map (coverIntersectionToOld a)
    rw [hg, Category.id_comp]
    exact hfg)

/-- Attaching two-cells preserves vanishing in degrees at least three. -/
theorem attachTwo_higherHomology_isZero (a : J → C(Boundary 2, X)) (n : ℕ) (hn : n ≠ 0)
    (hX : IsZero ((integralHomology (n + 1 + 1)).obj (TopCat.of X))) :
    IsZero ((integralHomology (n + 1 + 1)).obj (TopCat.of (Space a))) :=
  openCover_homology_isZero _ _ (isOpen_outerCollars a) (isOpen_openCells a)
    (outerCollars_union_openCells a) (n + 1)
    (hX.of_iso (integralHomologyHomotopyEquivIso (outerCollarsHomotopyEquiv a) (n + 1 + 1)))
    (openCells_positiveHomology_isZero a (n + 1 + 1) (Nat.succ_ne_zero _))
    (coverIntersection_homology_isZero a (n + 1) (annulus_two_higherHomology_isZero n hn))

end
end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Presentation

open CategoryTheory.Limits Attachment OMA.S_mo_157395

/-- The concrete presentation model has no homology above degree two. -/
theorem counterexample_higherHomology_isZero (n : ℕ) (hn : 2 < n) :
    IsZero ((integralHomology n).obj (TopCat.of CounterexampleSpace.{0})) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  apply attachTwo_higherHomology_isZero _ m (by omega)
  exact graph_higherHomology_isZero _ (m + 1) (Nat.succ_ne_zero _)

/-- For the concrete complex, the only remaining computation in degree
two is the kernel of the homomorphism induced by the relator attachments. -/
noncomputable def counterexample_homologyTwoIsoKernel :
    (integralHomology 2).obj (TopCat.of CounterexampleSpace.{0}) ≅
      CategoryTheory.Limits.kernel ((integralHomology 1).map
        (coverIntersectionToOld (relatorAttaching liftedRelationWord.{0}))) :=
  attachTwo_homologyTwoIsoKernel _ (graph_higherHomology_isZero _ 1 (by decide))

/-- The first homology of the concrete complex is the cokernel of
the morphism induced by the relator attachments. -/
noncomputable def counterexample_homologyOneIsoCokernel :
    (integralHomology 1).obj (TopCat.of CounterexampleSpace.{0}) ≅
      CategoryTheory.Limits.cokernel ((integralHomology 1).map
        (coverIntersectionToOld (relatorAttaching liftedRelationWord.{0}))) :=
  attachTwo_homologyOneIsoCokernel _

end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory ContinuousMap OMA.S_mo_157395 Set
open scoped unitInterval

universe u

noncomputable section

/-- The linear map sending edge basis elements to the actual loop classes
in the first singular homology of the rose. -/
def roseGeneratorHomologyClasses (J : Type u) :
    (J →₀ ℤ) →ₗ[ℤ] (IntegralCoefficients.{u} ⟶ (integralHomology 1).obj (TopCat.of (Rose J))) :=
  Finsupp.linearCombination ℤ (fun j : J => loopHomologyClass (X := TopCat.of (Rose J))
    (generatorPath j))

theorem loopHomologyClass_readWord {J : Type u} (w : List (J × Bool)) :
    loopHomologyClass (X := TopCat.of (Rose J)) (readWord w) =
      roseGeneratorHomologyClasses J (exponentChain w) := by
  induction w with
  | nil =>
    change loopHomologyClass (X := TopCat.of (Rose J)) (Path.refl (base J)) = _
    rw [loopHomologyClass_refl (X := TopCat.of (Rose J))]
    simp [exponentChain]
  | cons e w h =>
    rcases e with ⟨j, sign⟩
    let X := TopCat.of (Rose J)
    cases sign
    · change loopHomologyClass (X := X) ((generatorPath j).symm.trans (readWord w)) =
        roseGeneratorHomologyClasses J (Finsupp.single j (-1) + exponentChain w)
      rw [loopHomologyClass_trans (X := X), loopHomologyClass_symm (X := X), h]
      simp [roseGeneratorHomologyClasses]
    · change loopHomologyClass (X := X) ((generatorPath j).trans (readWord w)) =
        roseGeneratorHomologyClasses J (Finsupp.single j 1 + exponentChain w)
      rw [loopHomologyClass_trans (X := X), h]
      simp [roseGeneratorHomologyClasses]

private theorem aroundCircle_apply_interval {Y : Type*} [TopologicalSpace Y] {y : Y}
    (p : Path y y) (t : I) :
    aroundCircle p ((t : ℝ) : AddCircle (1 : ℝ)) = p t := by
  by_cases ht : (t : ℝ) = 1
  · obtain rfl : t = 1 := Subtype.ext ht
    change AddCircle.liftIco 1 0 p.extend ((1 : ℝ) : AddCircle (1 : ℝ)) = p 1
    rw [AddCircle.coe_period, ← AddCircle.coe_zero]
    rw [AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1)]
    rw [p.extend_zero, p.target]
  · change AddCircle.liftIco 1 0 p.extend ((t : ℝ) : AddCircle (1 : ℝ)) = p t
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, lt_of_le_of_ne t.property.2 ht⟩]
    exact p.extend_apply t.property

private theorem same_loop_class {X : TopCat.{u}} {a b : X} (p : Path a a) (q : Path b b)
    (h : ∀ t, p t = q t) : loopHomologyClass p = loopHomologyClass q := by
  have hab : a = b := by simpa using h 0
  subst b
  exact congrArg loopHomologyClass (Path.ext (funext h))

/-- The map from the period-one circle induced by a loop takes the
positive circle class to the class of that loop. -/
theorem aroundCircle_maps_positiveClass {X : TopCat.{0}} {b : X} (p : Path b b) :
    loopHomologyClass (X := TopCat.of (AddCircle (1 : ℝ))) positiveCircleLoop ≫
      (integralHomology 1).map (TopCat.ofHom (aroundCircle p)) = loopHomologyClass p := by
  rw [loopHomologyClass_map]
  apply same_loop_class
  intro t
  exact aroundCircle_apply_interval p t

private def annulusCircle : C(AddCircle (1 : ℝ), OpenAnnulus 2) :=
  ⟨fun x => (openAnnulusHomeomorph 2).symm
      (squareParameterHomeomorph.symm x, ⟨3/4, by norm_num⟩),
    (openAnnulusHomeomorph 2).symm.continuous.comp
      (squareParameterHomeomorph.symm.continuous.prodMk continuous_const)⟩

private def radialIntervalEquivPoint : Unit ≃ₕ Ioo (1/2 : ℝ) 1 := by
  let r₀ : Ioo (1/2 : ℝ) 1 := ⟨3/4, by norm_num⟩
  letI : ContractibleSpace (Ioo (1/2 : ℝ) 1) := (convex_Ioo _ _).contractibleSpace ⟨r₀.val, r₀.property⟩
  have hnull := id_nullhomotopic (Ioo (1/2 : ℝ) 1)
  let r := Classical.choose hnull
  have h := Classical.choose_spec hnull
  let q := PathConnectedSpace.somePath r r₀
  have hc : (ContinuousMap.const (Ioo (1/2 : ℝ) 1) r).Homotopic
      (ContinuousMap.const (Ioo (1/2 : ℝ) 1) r₀) :=
    ⟨{
      toContinuousMap := ⟨fun p => q p.1, q.continuous.comp continuous_fst⟩
      map_zero_left := fun _ => q.source
      map_one_left := fun _ => q.target }⟩
  exact {
    toFun := ContinuousMap.const _ r₀
    invFun := ContinuousMap.const _ ()
    left_inv := by
      convert Homotopic.refl (ContinuousMap.id Unit) using 1
      exact ContinuousMap.ext (fun x => by cases x; rfl)
    right_inv := (h.trans hc).symm }

private def annulusCircleHomotopyEquiv : AddCircle (1 : ℝ) ≃ₕ OpenAnnulus 2 :=
  (squareParameterHomeomorph.symm.toHomotopyEquiv.trans
    ((Homeomorph.prodUnique (Boundary 2) Unit).symm.toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr radialIntervalEquivPoint).trans
        (openAnnulusHomeomorph 2).symm.toHomotopyEquiv)))

private theorem annulusCircleHomotopyEquiv_toFun :
    annulusCircleHomotopyEquiv.toFun = annulusCircle := by
  apply ContinuousMap.ext
  intro x
  rfl

/-- A circle at fixed radius in the annulus belonging to one relator. -/
def relatorAnnulusInclusion {J K : Type} (words : K → List (J × Bool)) (k : K) :
    TopCat.of (AddCircle (1 : ℝ)) ⟶ TopCat.of ↥(outerCollars (relatorAttaching words) ∩
      openCells (relatorAttaching words)) :=
  TopCat.ofHom ⟨fun x => coverIntersectionHomeomorph (relatorAttaching words) ⟨k, annulusCircle x⟩,
    (coverIntersectionHomeomorph (relatorAttaching words)).continuous.comp
      (continuous_sigmaMk.comp annulusCircle.continuous)⟩

private theorem relatorAnnulusInclusion_retract {J K : Type} (words : K → List (J × Bool)) (k : K) :
    relatorAnnulusInclusion words k ≫ coverIntersectionToOld (relatorAttaching words) =
      TopCat.ofHom (aroundCircle (readWord (words k))) := by
  apply TopCat.ext
  intro t
  let a := relatorAttaching words
  let z := coverIntersectionHomeomorph a ⟨k, annulusCircle t⟩
  change outerCollarsHomotopyEquiv a ⟨z.val, z.property.1⟩ = _
  rw [outerCollarsHomotopyEquiv_apply_annulus]
  have h : openAnnulusHomeomorph 2 (annulusCircle t) =
      (squareParameterHomeomorph.symm t, ⟨3/4, by norm_num⟩) :=
    (openAnnulusHomeomorph 2).apply_symm_apply _
  rw [h]
  change aroundCircle (readWord (words k)) (squareParameterHomeomorph (squareParameterHomeomorph.symm t)) = _
  rw [squareParameterHomeomorph.apply_symm_apply]
  rfl

/-- On the circle corresponding to any relator, the actual homology map
of the attaching maps gives its exponent-sum linear combination. -/
theorem relatorAnnulus_column {J K : Type} (words : K → List (J × Bool)) (k : K) :
    loopHomologyClass (X := TopCat.of (AddCircle (1 : ℝ))) positiveCircleLoop ≫
      (integralHomology 1).map (relatorAnnulusInclusion words k) ≫
      (integralHomology 1).map (coverIntersectionToOld (relatorAttaching words)) =
        roseGeneratorHomologyClasses J (exponentChain (words k)) := by
  rw [← Functor.map_comp, relatorAnnulusInclusion_retract]
  exact (aroundCircle_maps_positiveClass (X := TopCat.of (Rose J)) (readWord (words k))).trans
    (loopHomologyClass_readWord (words k))

private def relatorSingleAnnulusHomologyIso :
    IntegralCoefficients.{0} ≅ (integralHomology 1).obj (TopCat.of (OpenAnnulus 2)) :=
  positiveCircleHomologyIso ≪≫
    Attachment.integralHomologyHomotopyEquivIso annulusCircleHomotopyEquiv 1

private theorem relatorSingleAnnulusHomologyIso_hom :
    relatorSingleAnnulusHomologyIso.hom = loopHomologyClass (X := TopCat.of (AddCircle (1 : ℝ)))
      positiveCircleLoop ≫ (integralHomology 1).map (TopCat.ofHom annulusCircle) := by
  change positiveCircleHomologyIso.hom ≫
    (Attachment.integralHomologyHomotopyEquivIso annulusCircleHomotopyEquiv 1).hom = _
  rw [positiveCircleHomologyIso_hom, Attachment.integralHomologyHomotopyEquivIso_hom,
    annulusCircleHomotopyEquiv_toFun]

open CategoryTheory.Limits in
/-- Each relator contributes one integral summand to H₁ of the overlap. -/
def relatorOverlapHomologyIso {J K : Type} (words : K → List (J × Bool)) :
    (∐ fun _ : K => IntegralCoefficients.{0}) ≅
      (integralHomology 1).obj (TopCat.of ↥(outerCollars (relatorAttaching words) ∩
        openCells (relatorAttaching words))) :=
  Sigma.mapIso (fun _ : K => relatorSingleAnnulusHomologyIso) ≪≫
    singularSigmaHomologyIso (fun _ : K => OpenAnnulus 2) IntegralCoefficients.{0} 1 ≪≫
    (integralHomology 1).mapIso (TopCat.isoOfHomeo (coverIntersectionHomeomorph (relatorAttaching words)))

open CategoryTheory.Limits in
theorem relatorOverlapHomologyIso_ι {J K : Type} (words : K → List (J × Bool)) (k : K) :
    Sigma.ι _ k ≫ (relatorOverlapHomologyIso words).hom =
      loopHomologyClass (X := TopCat.of (AddCircle (1 : ℝ))) positiveCircleLoop ≫
        (integralHomology 1).map (relatorAnnulusInclusion words k) := by
  let H := integralHomology 1
  let e₁ := Sigma.mapIso (fun _ : K => relatorSingleAnnulusHomologyIso)
  let e₂ : (∐ fun _ : K => H.obj (TopCat.of (OpenAnnulus 2))) ≅
      H.obj (TopCat.of (Σ _ : K, OpenAnnulus 2)) :=
    singularSigmaHomologyIso (fun _ : K => OpenAnnulus 2) IntegralCoefficients.{0} 1
  let f : TopCat.of (Σ _ : K, OpenAnnulus 2) ⟶
      TopCat.of ↥(outerCollars (relatorAttaching words) ∩ openCells (relatorAttaching words)) :=
    (TopCat.isoOfHomeo (coverIntersectionHomeomorph (relatorAttaching words))).hom
  let i := sigmaTopInclusion (fun _ : K => OpenAnnulus 2) k
  change Sigma.ι _ k ≫ e₁.hom ≫ e₂.hom ≫ H.map f = _
  rw [Sigma.ι_mapIso_hom_assoc]
  have he : Sigma.ι (fun _ : K => H.obj (TopCat.of (OpenAnnulus 2))) k ≫ e₂.hom = H.map i :=
    singularSigmaHomologyIso_ι (fun _ : K => OpenAnnulus 2) IntegralCoefficients.{0} 1 k
  rw [← Category.assoc (Sigma.ι _ k), he, relatorSingleAnnulusHomologyIso_hom]
  rw [← H.map_comp, Category.assoc, ← H.map_comp]
  rfl

theorem relatorOverlapHomologyIso_ι_assoc : type_of% (reassoc_of% @relatorOverlapHomologyIso_ι) :=
  @(reassoc_of% @relatorOverlapHomologyIso_ι)

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory CategoryTheory.Limits Function Metric Set Topology
open OAI.Kaplansky OMA.S_mo_157395
open scoped unitInterval

noncomputable section

private theorem intervalInDisk_interior (t : I) (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) :
    (intervalInDisk t).val ∈ Interior 1 := by
  have h : |2 * (t : ℝ) - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  change (fun _ : Fin 1 => 2 * (t : ℝ) - 1) ∈ ball (0 : Fin 1 → ℝ) 1
  simpa [mem_ball, Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs] using h

private def loopInterior (t : I) (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) : Interior 1 :=
  ⟨(intervalInDisk t).val, intervalInDisk_interior t h₀ h₁⟩

private theorem generatorPath_interior {J : Type} (j : J) (t : I)
    (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) :
    generatorPath j t = inside (roseAttaching J) ⟨j, loopInterior t h₀ h₁⟩ :=
  characteristic_interior (roseAttaching J) j (loopInterior t h₀ h₁)

private abbrev OneRose := Rose PUnit.{1}

private def singleRoseCircleMap : C(AddCircle (1 : ℝ), OneRose) :=
  aroundCircle (generatorPath PUnit.unit)

private theorem singleRoseCircleMap_injective : Injective singleRoseCircleMap := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro x y he
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
  let s' : I := ⟨s, Ico_subset_Icc_self hs⟩
  let t' : I := ⟨t, Ico_subset_Icc_self ht⟩
  have he' : generatorPath PUnit.unit s' = generatorPath PUnit.unit t' :=
    (aroundCircle_apply_interval _ s').symm.trans (he.trans (aroundCircle_apply_interval _ t'))
  rcases lt_or_eq_of_le hs.1 with hs₀ | hs₀
  · rcases lt_or_eq_of_le ht.1 with ht₀ | ht₀
    · rw [generatorPath_interior _ _ hs₀ hs.2, generatorPath_interior _ _ ht₀ ht.2] at he'
      have e := (inside_injective (roseAttaching PUnit)) he'
      have h := congrArg (fun p : Σ _ : PUnit.{1}, Interior 1 => p.2.val 0) e
      change 2 * s - 1 = 2 * t - 1 at h
      have hst : s = t := by linarith
      rw [hst]
    · have ht' : t' = 0 := Subtype.ext ht₀.symm
      rw [ht', Path.source, generatorPath_interior _ _ hs₀ hs.2] at he'
      exact (Sum.inr_ne_inl he').elim
  · rcases lt_or_eq_of_le ht.1 with ht₀ | ht₀
    · have hs' : s' = 0 := Subtype.ext hs₀.symm
      rw [hs', Path.source, generatorPath_interior _ _ ht₀ ht.2] at he'
      exact (Sum.inl_ne_inr he').elim
    · rw [← hs₀, ← ht₀]

private theorem singleRoseCircleMap_surjective : Surjective singleRoseCircleMap := by
  intro x
  cases x with
  | inl u =>
    have hu : u = PUnit.unit := Subsingleton.elim _ _
    subst u
    refine ⟨(0 : AddCircle (1 : ℝ)), ?_⟩
    change aroundCircle (generatorPath PUnit.unit) ((0 : ℝ) : AddCircle (1 : ℝ)) =
      base PUnit
    exact (aroundCircle_apply_interval _ 0).trans (Path.source _)
  | inr s =>
    obtain ⟨j, p⟩ := s
    have hj : j = PUnit.unit := Subsingleton.elim _ _
    subst j
    have hp : |p.val 0| < 1 := by
      have h₀ : ‖p.val 0‖ ≤ ‖p.val‖ := norm_le_pi_norm p.val 0
      have h₁ : ‖p.val‖ < 1 := by
        simpa only [mem_ball, dist_zero_right] using p.property
      simpa only [Real.norm_eq_abs] using h₀.trans_lt h₁
    have h := abs_lt.mp hp
    let t : I := ⟨(p.val 0 + 1)/2, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    refine ⟨((t : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change aroundCircle (generatorPath PUnit.unit) ((t : ℝ) : AddCircle (1 : ℝ)) =
      inside (roseAttaching PUnit) ⟨PUnit.unit, p⟩
    rw [aroundCircle_apply_interval, generatorPath_interior _ _ (by
      change 0 < (p.val 0 + 1)/2
      linarith [h.1]) (by
      change (p.val 0 + 1)/2 < 1
      linarith [h.2])]
    congr 2
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change 2 * ((p.val 0 + 1)/2) - 1 = p.val 0
    ring

/-- The rose with one edge is the period-one circle, with its orientation
given by the increasing coordinate on its defining interval. -/
def singleRoseHomeomorph : AddCircle (1 : ℝ) ≃ₜ OneRose := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective singleRoseCircleMap
      ⟨singleRoseCircleMap_injective, singleRoseCircleMap_surjective⟩)
    singleRoseCircleMap.continuous

private def separatedRoseAttaching (J : Type) (j : J) : C(Boundary 1, WithDiscreteTopology J) :=
  ContinuousMap.const _ (WithTopology.toTopology ⊥ j)

private abbrev SeparatedRose (J : Type) := Space (separatedRoseAttaching J)

private def separatedRoseEdge (J : Type) (j : J) : C(OneRose, SeparatedRose J) :=
  attachmentMap (roseAttaching PUnit) (separatedRoseAttaching J)
    (ContinuousMap.const _ (WithTopology.toTopology ⊥ j)) (fun _ => j) (fun _ => rfl)

private def separatedRoseEquiv (J : Type) : (Σ _ : J, OneRose) ≃ SeparatedRose J where
  toFun q := separatedRoseEdge J q.1 q.2
  invFun
    | .inl j => ⟨j.ofTopology, base PUnit⟩
    | .inr ⟨j, p⟩ => ⟨j, inside (roseAttaching PUnit) ⟨PUnit.unit, p⟩⟩
  left_inv := by
    rintro ⟨j, x⟩
    cases x with
    | inl x => cases x; rfl
    | inr q =>
      obtain ⟨i, p⟩ := q
      cases i
      rfl
  right_inv := by
    intro x
    cases x <;> rfl

/-- The graph with each loop attached to its own vertex is the topological
disjoint union of the one-edge roses. -/
def separatedRoseHomeomorph (J : Type) : (Σ _ : J, OneRose) ≃ₜ SeparatedRose J := by
  let f := separatedRoseEquiv J
  apply f.toHomeomorphOfContinuousOpen (continuous_sigma fun j => (separatedRoseEdge J j).continuous)
  intro U hU
  apply (Attachment.isOpen_iff _ _).mpr
  refine ⟨isOpen_discrete _, fun j => ?_⟩
  have hpre :
      characteristic (separatedRoseAttaching J) j ⁻¹' (f '' U) =
        characteristic (roseAttaching PUnit.{1}) PUnit.unit ⁻¹'
          ((fun x : OneRose => (⟨j, x⟩ : Σ _ : J, OneRose)) ⁻¹' U) := by
    ext p
    have he : characteristic (separatedRoseAttaching J) j p =
        f ⟨j, characteristic (roseAttaching PUnit) PUnit.unit p⟩ :=
      (attachmentMap_characteristic (roseAttaching PUnit.{1}) (separatedRoseAttaching J)
        (ContinuousMap.const _ (WithTopology.toTopology ⊥ j))
        (fun _ => j) (fun _ => rfl) PUnit.unit p).symm
    change characteristic (separatedRoseAttaching J) j p ∈ f '' U ↔
      ⟨j, characteristic (roseAttaching PUnit) PUnit.unit p⟩ ∈ U
    rw [he]
    constructor
    · rintro ⟨q, hq, hq'⟩
      obtain rfl := f.injective hq'
      exact hq
    · intro h
      exact ⟨_, h, rfl⟩
  rw [hpre]
  exact (hU.preimage continuous_sigmaMk).preimage (continuous_characteristic _ _)

/-- Identify all vertices of the disjoint loops while retaining each edge. -/
def separatedRoseCollapse (J : Type) : C(SeparatedRose J, Rose J) :=
  attachmentMap (separatedRoseAttaching J) (roseAttaching J)
    (ContinuousMap.const _ PUnit.unit) id (fun _ => rfl)

private theorem separatedRoseCollapse_mapsTo_outerCollars (J : Type) :
    MapsTo (separatedRoseCollapse J) (outerCollars (separatedRoseAttaching J))
        (outerCollars (roseAttaching J)) :=
  attachmentMap_mapsTo_outerCollars _ _ _ _ _

private theorem separatedRoseCollapse_mapsTo_openCells (J : Type) :
    MapsTo (separatedRoseCollapse J) (openCells (separatedRoseAttaching J))
        (openCells (roseAttaching J)) :=
  attachmentMap_mapsTo_openCells _ _ _ _ _

private abbrev separatedU (J : Type) := outerCollars (separatedRoseAttaching J)
private abbrev separatedV (J : Type) := openCells (separatedRoseAttaching J)
private abbrev roseU (J : Type) := outerCollars (roseAttaching J)
private abbrev roseV (J : Type) := openCells (roseAttaching J)

set_option maxHeartbeats 1000000 in
private theorem separatedRose_right_H₀_isIso (J : Type) :
    IsIso ((integralSingularHomology 0).map
      (subspaceMap (separatedV J) (roseV J) (separatedRoseCollapse J)
        (separatedRoseCollapse_mapsTo_openCells J))) := by
  let e₀ := openCellsHomeomorph (separatedRoseAttaching J)
  let e₁ := openCellsHomeomorph (roseAttaching J)
  let e := e₀.symm.trans e₁
  have h : subspaceMap (separatedV J) (roseV J) (separatedRoseCollapse J)
      (separatedRoseCollapse_mapsTo_openCells J) = (TopCat.isoOfHomeo e).hom := by
    apply TopCat.ext
    intro x
    obtain ⟨⟨i, p⟩, rfl⟩ := e₀.surjective x
    have he : e (e₀ ⟨i, p⟩) = e₁ ⟨i, p⟩ := by simp [e]
    apply Subtype.ext
    change separatedRoseCollapse J (e₀ ⟨i, p⟩).val = (e (e₀ ⟨i, p⟩)).val
    rw [he]
    rfl
  let E : TopCat.of (separatedV J) ≅ TopCat.of (roseV J) := TopCat.isoOfHomeo e
  exact h.symm ▸ ((integralSingularHomology 0).mapIso E).isIso_hom

set_option maxHeartbeats 1000000 in
private theorem separatedRose_overlap_H₀_isIso (J : Type) :
    IsIso ((integralSingularHomology 0).map
      (subspaceMap (separatedU J ∩ separatedV J) (roseU J ∩ roseV J) (separatedRoseCollapse J)
        (fun _ hx => ⟨separatedRoseCollapse_mapsTo_outerCollars J hx.1,
          separatedRoseCollapse_mapsTo_openCells J hx.2⟩))) := by
  let e₀ := coverIntersectionHomeomorph (separatedRoseAttaching J)
  let e₁ := coverIntersectionHomeomorph (roseAttaching J)
  let e := e₀.symm.trans e₁
  have h : subspaceMap (separatedU J ∩ separatedV J) (roseU J ∩ roseV J) (separatedRoseCollapse J)
      (fun _ hx => ⟨separatedRoseCollapse_mapsTo_outerCollars J hx.1,
        separatedRoseCollapse_mapsTo_openCells J hx.2⟩) = (TopCat.isoOfHomeo e).hom := by
    apply TopCat.ext
    intro x
    obtain ⟨⟨i, p⟩, rfl⟩ := e₀.surjective x
    have he : e (e₀ ⟨i, p⟩) = e₁ ⟨i, p⟩ := by simp [e]
    apply Subtype.ext
    change separatedRoseCollapse J (e₀ ⟨i, p⟩).val = (e (e₀ ⟨i, p⟩)).val
    rw [he]
    rfl
  let E : TopCat.of ↥(separatedU J ∩ separatedV J) ≅ TopCat.of ↥(roseU J ∩ roseV J) :=
    TopCat.isoOfHomeo e
  exact h.symm ▸ ((integralSingularHomology 0).mapIso E).isIso_hom

private theorem separatedRose_H₀_factors (J : Type) :
    ∃ m : (integralSingularHomology 0).obj (TopCat.of (separatedV J)) ⟶
        (integralSingularHomology 0).obj (TopCat.of (separatedU J)),
      (integralSingularHomology 0).map (overlapToRight (separatedU J) (separatedV J)) ≫ m =
        (integralSingularHomology 0).map (overlapToLeft (separatedU J) (separatedV J)) := by
  let a := separatedRoseAttaching J
  let e := outerCollarsHomotopyEquiv a
  let eV := openCellsHomeomorph a
  let eI := coverIntersectionHomeomorph a
  let q : C((Σ _ : J, Interior 1), separatedU J) :=
    ⟨fun x => e.invFun (WithTopology.toTopology ⊥ x.1), by
      apply continuous_sigma
      intro i
      change Continuous (fun _ : Interior 1 => e.invFun (WithTopology.toTopology ⊥ i))
      exact continuous_const⟩
  let g : TopCat.of (separatedV J) ⟶ TopCat.of (separatedU J) :=
    TopCat.ofHom ⟨fun x => q (eV.symm x), q.continuous.comp eV.symm.continuous⟩
  refine ⟨(integralSingularHomology 0).map g, ?_⟩
  rw [← Functor.map_comp]
  apply homologyZero_maps_eq_of_pointwise_joined
  intro x
  obtain ⟨⟨i, p⟩, rfl⟩ := eI.surjective x
  let xU := overlapToLeft (separatedU J) (separatedV J) (eI ⟨i, p⟩)
  have hx : overlapToRight (separatedU J) (separatedV J) (eI ⟨i, p⟩) = eV ⟨i, p.val⟩ :=
    Subtype.ext rfl
  change Joined (g (overlapToRight (separatedU J) (separatedV J) (eI ⟨i, p⟩))) xU
  rw [hx]
  change Joined (q (eV.symm (eV ⟨i, p.val⟩))) xU
  rw [eV.symm_apply_apply]
  have he : e.toFun xU = WithTopology.toTopology ⊥ i :=
    outerCollarsHomotopyEquiv_apply_annulus a i p
  change Joined (e.invFun (WithTopology.toTopology ⊥ i)) xU
  rw [← he]
  obtain ⟨H⟩ := e.left_inv
  exact ⟨H.evalAt xU⟩

private theorem graphCoverLeft_firstHomology_isZero {X J : Type} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (a : J → C(Boundary 1, X)) :
    IsZero ((integralSingularHomology 1).obj (TopCat.of (outerCollars a))) :=
  (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of X) (by decide)).of_iso
      (integralHomologyHomotopyIso (outerCollarsHomotopyEquiv a) 1)

private theorem graphCoverRight_firstHomology_isZero {X J : Type} [TopologicalSpace X]
    (a : J → C(Boundary 1, X)) :
    IsZero ((integralSingularHomology 1).obj (TopCat.of (openCells a))) :=
  (openCells_positiveHomology_isZero a 1 (by decide)).of_iso
    (integralHomologyIsoPlain 1 (TopCat.of (openCells a))).symm

/-- Identifying the vertices of disjoint loops preserves their first homology. -/
theorem separatedRoseCollapse_homologyOne_isIso (J : Type) :
    IsIso ((integralHomology 1).map (TopCat.ofHom (separatedRoseCollapse J))) := by
  let a := separatedRoseAttaching J
  let b := roseAttaching J
  let f := TopCat.ofHom (separatedRoseCollapse J)
  have h : IsIso ((integralSingularHomology 1).map f) :=
    openCover_homologyOneMap_isIso (outerCollars a) (openCells a) (outerCollars b) (openCells b)
      (separatedRoseCollapse J) (isOpen_outerCollars a) (isOpen_openCells a)
      (outerCollars_union_openCells a) (isOpen_outerCollars b) (isOpen_openCells b)
      (outerCollars_union_openCells b) (separatedRoseCollapse_mapsTo_outerCollars J)
      (separatedRoseCollapse_mapsTo_openCells J) (graphCoverLeft_firstHomology_isZero a)
      (graphCoverRight_firstHomology_isZero a) (graphCoverLeft_firstHomology_isZero b)
      (graphCoverRight_firstHomology_isZero b) (separatedRose_overlap_H₀_isIso J)
      (separatedRose_right_H₀_isIso J) (separatedRose_H₀_factors J)
  let e₁ := integralHomologyIsoPlain 1 (TopCat.of (SeparatedRose J))
  let e₂ := integralHomologyIsoPlain 1 (TopCat.of (Rose J))
  let e := e₁ ≪≫ @asIso _ _ _ _ _ h ≪≫ e₂.symm
  have he : e.hom = (integralHomology 1).map f := by
    change e₁.hom ≫ (integralSingularHomology 1).map f ≫ e₂.inv = _
    rw [← Category.assoc, ← integralHomologyIsoPlain_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  exact he ▸ e.isIso_hom

private abbrev SingleRoseH₁ :=
  (integralHomology 1).obj (TopCat.of OneRose)

private def singleRoseHomologyOneIso : IntegralCoefficients.{0} ≅ SingleRoseH₁ :=
  positiveCircleHomologyIso ≪≫ (integralHomology 1).mapIso (TopCat.isoOfHomeo singleRoseHomeomorph)

private theorem singleRoseHomologyOneIso_hom :
    singleRoseHomologyOneIso.hom =
      loopHomologyClass (X := TopCat.of OneRose) (generatorPath PUnit.unit) := by
  change positiveCircleHomologyIso.hom ≫ (integralHomology 1).map (TopCat.ofHom singleRoseCircleMap) = _
  rw [positiveCircleHomologyIso_hom]
  exact aroundCircle_maps_positiveClass (X := TopCat.of OneRose) (generatorPath PUnit.unit)

private abbrev RoseH₁ (J : Type) := (integralHomology 1).obj (TopCat.of (Rose J))

/-- First homology of the rose is the direct sum of one integral module per edge. -/
def roseHomologyOneIso (J : Type) :
    (∐ fun _ : J => IntegralCoefficients.{0}) ≅ RoseH₁ J := by
  let f := TopCat.ofHom (separatedRoseCollapse J)
  have hf : IsIso ((integralHomology 1).map f) := separatedRoseCollapse_homologyOne_isIso J
  exact Sigma.mapIso (fun _ : J => singleRoseHomologyOneIso) ≪≫
    singularSigmaHomologyIso (fun _ : J => OneRose) IntegralCoefficients.{0} 1 ≪≫
    (integralHomology 1).mapIso (TopCat.isoOfHomeo (separatedRoseHomeomorph J)) ≪≫
    @asIso _ _ _ _ ((integralHomology 1).map f) hf

private theorem separatedRose_edge_collapse (J : Type) (j : J) :
    sigmaTopInclusion (fun _ : J => OneRose) j ≫
      (TopCat.isoOfHomeo (separatedRoseHomeomorph J)).hom ≫ TopCat.ofHom (separatedRoseCollapse J) =
        TopCat.ofHom (roseMap (fun _ : PUnit.{1} => j)) := by
  apply TopCat.ext
  intro x
  cases x <;> rfl

theorem roseHomologyOneIso_ι (J : Type) (j : J) :
    Sigma.ι _ j ≫ (roseHomologyOneIso J).hom =
      loopHomologyClass (X := TopCat.of (Rose J)) (generatorPath j) := by
  let H := integralHomology 1
  let e₁ := Sigma.mapIso (fun _ : J => singleRoseHomologyOneIso)
  let e₂ : (∐ fun _ : J => SingleRoseH₁) ≅ H.obj (TopCat.of (Σ _ : J, OneRose)) :=
    singularSigmaHomologyIso (fun _ : J => OneRose) IntegralCoefficients.{0} 1
  let f : TopCat.of (Σ _ : J, OneRose) ⟶ TopCat.of (SeparatedRose J) :=
    (TopCat.isoOfHomeo (separatedRoseHomeomorph J)).hom
  let g := TopCat.ofHom (separatedRoseCollapse J)
  let i := sigmaTopInclusion (fun _ : J => OneRose) j
  change Sigma.ι _ j ≫ e₁.hom ≫ e₂.hom ≫ H.map f ≫ H.map g = _
  rw [Sigma.ι_mapIso_hom_assoc]
  have he : Sigma.ι (fun _ : J => SingleRoseH₁) j ≫ e₂.hom = H.map i :=
    singularSigmaHomologyIso_ι (fun _ : J => OneRose) IntegralCoefficients.{0} 1 j
  rw [← Category.assoc (Sigma.ι _ j), he, singleRoseHomologyOneIso_hom]
  rw [← H.map_comp, ← H.map_comp, separatedRose_edge_collapse]
  rw [loopHomologyClass_map]
  apply same_loop_class
  intro t
  exact roseMap_generatorPath_apply (fun _ : PUnit.{1} => j) PUnit.unit t

theorem roseHomologyOneIso_ι_assoc : type_of% (reassoc_of% @roseHomologyOneIso_ι) :=
  @(reassoc_of% @roseHomologyOneIso_ι)

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory CategoryTheory.Limits OMA.S_mo_157395 Set

noncomputable section

private abbrev EdgeIndex := ULift.{0} Generator
private abbrev Relator := ULift.{0} (Generator ⊕ Unit)
private abbrev IntModule := IntegralCoefficients.{0}
private abbrev edgeFamily (_ : EdgeIndex) := IntModule
private abbrev relatorFamily (_ : Relator) := IntModule
private abbrev Edges := ∐ edgeFamily
private abbrev Relators := ∐ relatorFamily

private def edgeRelatorIndex (j : EdgeIndex) : Relator := ULift.up (Sum.inl j.down)

private def joinRelatorIndex : Relator := ULift.up (Sum.inr ())

private def includeEdges : Edges ⟶ Relators :=
  Sigma.desc (fun j => Sigma.ι relatorFamily (edgeRelatorIndex j))

private def includeJoin : IntModule ⟶ Relators :=
  Sigma.ι relatorFamily joinRelatorIndex

private def projectEdges : Relators ⟶ Edges :=
  Sigma.desc (fun k : Relator => match k.down with
    | .inl j => Sigma.ι edgeFamily (ULift.up j)
    | .inr _ => 0)

private def projectJoin : Relators ⟶ IntModule :=
  Sigma.desc (fun k : Relator => match k.down with
    | .inl _ => 0
    | .inr _ => 𝟙 _)

private theorem includeEdges_projectJoin : includeEdges ≫ projectJoin = 0 := by
  apply Sigma.hom_ext
  intro j
  simp [includeEdges, projectJoin, edgeRelatorIndex]

private theorem includeJoin_projectJoin : includeJoin ≫ projectJoin = 𝟙 _ := by
  simp [includeJoin, projectJoin, joinRelatorIndex]

private theorem edge_join_total : projectEdges ≫ includeEdges + projectJoin ≫ includeJoin = 𝟙 _ := by
  apply Sigma.hom_ext
  rintro ⟨j | ⟨⟩⟩ <;> simp [Preadditive.comp_add, projectEdges, projectJoin,
    includeEdges, includeJoin, edgeRelatorIndex, joinRelatorIndex]

private abbrev actualAttachingMap :=
  (integralHomology 1).map (coverIntersectionToOld (relatorAttaching liftedRelationWord.{0}))

private def overlapIso := relatorOverlapHomologyIso liftedRelationWord.{0}
private def graphIso := roseHomologyOneIso EdgeIndex

/-- The first-homology map of the actual attaching maps, written in the
coproduct coordinates supplied by the two geometric homology calculations. -/
def attachingHomologyMatrix : Relators ⟶ Edges :=
  overlapIso.hom ≫ actualAttachingMap ≫ graphIso.inv

private theorem includeEdges_matrix :
    includeEdges ≫ attachingHomologyMatrix = -(𝟙 Edges) := by
  apply Sigma.hom_ext
  intro j
  rw [Preadditive.comp_neg, Category.comp_id]
  change (Sigma.ι edgeFamily j ≫ includeEdges) ≫
    overlapIso.hom ≫ actualAttachingMap ≫ graphIso.inv = _
  rw [includeEdges, Sigma.ι_desc]
  change Sigma.ι (fun _ : Relator => IntModule) (edgeRelatorIndex j) ≫
    (relatorOverlapHomologyIso liftedRelationWord.{0}).hom ≫ actualAttachingMap ≫ graphIso.inv = _
  rw [relatorOverlapHomologyIso_ι_assoc]
  have hColumn := congrArg (fun z => z ≫ graphIso.inv)
    (relatorAnnulus_column liftedRelationWord.{0} (edgeRelatorIndex j))
  simp only [Category.assoc] at hColumn
  rw [hColumn]
  have h : exponentChain (liftedRelationWord.{0} (edgeRelatorIndex j)) = Finsupp.single j (-1) := by
    rcases j with ⟨s, n, i⟩
    simp [edgeRelatorIndex, liftedRelationWord, relationWord, exponentChain, Finsupp.single_neg]
  rw [h]
  change (Finsupp.linearCombination ℤ
    (fun g : EdgeIndex => loopHomologyClass (X := TopCat.of (Rose EdgeIndex)) (generatorPath g))
      (Finsupp.single j (-1))) ≫ graphIso.inv = _
  rw [Finsupp.linearCombination_single, neg_one_smul, Preadditive.neg_comp]
  have hl : loopHomologyClass (X := TopCat.of (Rose EdgeIndex)) (generatorPath j) ≫ graphIso.inv =
      Sigma.ι edgeFamily j := by
    rw [← roseHomologyOneIso_ι EdgeIndex j]
    exact Category.assoc _ _ _ |>.trans
      (congrArg (fun f => Sigma.ι edgeFamily j ≫ f) graphIso.hom_inv_id) |>.trans
      (Category.comp_id _)
  rw [hl]

private theorem attachingHomologyMatrix_epi : Epi attachingHomologyMatrix := by
  apply epi_of_epi_fac (f := -includeEdges) (h := 𝟙 Edges)
  rw [Preadditive.neg_comp, includeEdges_matrix, neg_neg]

private def kernelMatrixIso :
    kernel attachingHomologyMatrix ≅ IntModule := by
  let d := attachingHomologyMatrix
  let k := kernel.ι d
  have hid : includeEdges ≫ d = -(𝟙 Edges) := includeEdges_matrix
  let m := includeJoin + (includeJoin ≫ d) ≫ includeEdges
  have hd : m ≫ d = 0 := by
    dsimp only [m]
    rw [Preadditive.add_comp, Category.assoc _ includeEdges d, hid,
      Preadditive.comp_neg, Category.comp_id, add_neg_cancel]
  have hproj : m ≫ projectJoin = 𝟙 _ := by
    dsimp only [m]
    rw [Preadditive.add_comp, Category.assoc _ includeEdges projectJoin,
      includeEdges_projectJoin, comp_zero, add_zero, includeJoin_projectJoin]
  have decomp : d = -projectEdges + projectJoin ≫ includeJoin ≫ d := by
    calc
      _ = (projectEdges ≫ includeEdges + projectJoin ≫ includeJoin) ≫ d := by
        rw [edge_join_total, Category.id_comp]
      _ = _ := by
        rw [Preadditive.add_comp, Category.assoc _ includeEdges d, hid, Preadditive.comp_neg,
          Category.comp_id, Category.assoc _ includeJoin d]
  have hcoord : k ≫ projectEdges = k ≫ projectJoin ≫ includeJoin ≫ d := by
    have h := kernel.condition d
    change k ≫ d = 0 at h
    have h' := (congrArg (fun z : Relators ⟶ Edges => k ≫ z) decomp).symm.trans h
    rw [Preadditive.comp_add, Preadditive.comp_neg, add_comm, ← sub_eq_add_neg,
      sub_eq_zero] at h'
    exact h'.symm
  refine {
    hom := k ≫ projectJoin
    inv := kernel.lift d m hd
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply (cancel_mono k).mp
    rw [Category.assoc, kernel.lift_ι, Category.id_comp]
    calc
      (k ≫ projectJoin) ≫ m =
          (k ≫ projectJoin) ≫ includeJoin + (k ≫ projectEdges) ≫ includeEdges := by
        dsimp only [m]
        rw [Preadditive.comp_add, ← Category.assoc _ _ includeEdges]
        congr 1
        exact congrArg (fun z => z ≫ includeEdges)
          ((Category.assoc k projectJoin (includeJoin ≫ d)).trans hcoord.symm)
      _ = k := by
        rw [add_comm, Category.assoc k, Category.assoc k, ← Preadditive.comp_add,
          edge_join_total, Category.comp_id]
  · rw [← Category.assoc, kernel.lift_ι, hproj]

private theorem attachingMatrix_square :
    actualAttachingMap ≫ graphIso.inv = overlapIso.inv ≫ attachingHomologyMatrix := by
  unfold attachingHomologyMatrix
  rw [Iso.inv_hom_id_assoc]

/-- The concrete counterexample has zero first integral homology. -/
theorem counterexample_homologyOne_isZero :
    IsZero ((integralHomology 1).obj (TopCat.of CounterexampleSpace.{0})) := by
  let : Epi attachingHomologyMatrix := attachingHomologyMatrix_epi
  let e := counterexample_homologyOneIsoCokernel ≪≫
    cokernel.mapIso _ _ overlapIso.symm graphIso.symm attachingMatrix_square
  exact (isZero_cokernel_of_epi attachingHomologyMatrix).of_iso e

/-- The second integral homology of the concrete counterexample is ℤ. -/
def counterexample_homologyTwoIso :
    (integralHomology 2).obj (TopCat.of CounterexampleSpace.{0}) ≅ IntModule :=
  counterexample_homologyTwoIsoKernel ≪≫
    kernel.mapIso _ _ overlapIso.symm graphIso.symm attachingMatrix_square ≪≫
    kernelMatrixIso

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.LiftedIncidence

open Finsupp Function

noncomputable section

/-- A matrix with coefficient −1 on a reindexed diagonal and with all
other entries in higher ranks is injective on finitely supported vectors. -/
theorem triangular_columns_injective {I : Type*} [DecidableEq I] (e : I ≃ I) (rank : I → ℕ)
    (column : I → I →₀ ℤ)
    (h : ∀ i j, rank i ≤ rank j → column j (e i) = (if i = j then -1 else 0 : ℤ)) :
    Injective (Finsupp.linearCombination ℤ column) := by
  classical
  let D := Finsupp.linearCombination ℤ column
  change Injective D
  have hinj (v : I →₀ ℤ) (hv : D v = 0) : v = 0 := by
    by_contra hne
    have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let T := v.support.image rank
    have hT : T.Nonempty := hs.image rank
    obtain ⟨i, hi, hir⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
    have hmin (j : I) (hj : j ∈ v.support) : rank i ≤ rank j := by
      rw [hir]
      exact Finset.min'_le T (rank j) (Finset.mem_image_of_mem _ hj)
    have hEval : D v (e i) = ∑ j ∈ v.support, v j * column j (e i) := by
      simp [D, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    have hEval' : D v (e i) = - v i := by
      rw [hEval, Finset.sum_eq_single_of_mem i hi]
      · rw [h i i le_rfl, if_pos rfl, mul_neg_one]
      · intro j hj hji
        rw [h i j (hmin j hj), if_neg hji.symm, mul_zero]
    have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    apply hvi
    rw [hv, Finsupp.zero_apply] at hEval'
    exact neg_eq_zero.mp hEval'.symm
  intro v w hvw
  apply sub_eq_zero.mp
  exact hinj (v - w) (by rw [map_sub, hvw, sub_self])

/-- A finitely supported vector fixed by translation by an element of
infinite order is zero. -/
theorem fixed_translation_vector_eq_zero {G : Type*} [Group G] (t : G)
    (ht : Injective (fun n : ℕ => t ^ n)) (v : G →₀ ℤ)
    (h : Finsupp.lmapDomain ℤ ℤ (fun a => a * t) v = v) : v = 0 := by
  classical
  have hs : Injective (fun a : G => a * t) := fun _ _ h => mul_right_cancel h
  have hstep (a : G) : v (a * t) = v a := by
    have he := Finsupp.mapDomain_apply hs v a
    change (Finsupp.lmapDomain ℤ ℤ (fun a => a * t) v) (a * t) = _ at he
    rw [h] at he
    exact he
  ext a
  by_contra hne
  have ha : v a ≠ 0 := hne
  have hpower (n : ℕ) : v (a * t ^ n) = v a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hstep, ih]
  let f : ℕ → v.support := fun n => ⟨a * t ^ n, Finsupp.mem_support_iff.mpr (by
    rw [hpower]
    exact ha)⟩
  have hf : Injective f := fun _ _ he =>
    ht (mul_left_cancel (congrArg Subtype.val he))
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

variable {G E : Type*} [Group G] (label : E → G)

/-- The vertex reached after following the signed edges of a word. -/
abbrev wordEndpoint (a : G) : List (E × Bool) → G
  | [] => a
  | (g, true) :: w => wordEndpoint (a * label g) w
  | (g, false) :: w => wordEndpoint (a * (label g)⁻¹) w

/-- The oriented finite edge chain along a lifted path. -/
def wordChain (a : G) : List (E × Bool) → (G × E →₀ ℤ)
  | [] => 0
  | (g, true) :: w =>
      Finsupp.single (a, g) 1 + wordChain (a * label g) w
  | (g, false) :: w =>
      -Finsupp.single (a * (label g)⁻¹, g) 1 + wordChain (a * (label g)⁻¹) w

/-- The incidence map takes an oriented edge to its terminal vertex minus its initial vertex. -/
def edgeIncidence : (G × E →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun p => Finsupp.single (p.1 * label p.2) 1 - Finsupp.single p.1 1)

@[simp]
theorem edgeIncidence_single (p : G × E) :
    edgeIncidence label (Finsupp.single p 1) =
      Finsupp.single (p.1 * label p.2) 1 - Finsupp.single p.1 1 := by
  simp [edgeIncidence]

theorem edgeIncidence_wordChain (a : G) (w : List (E × Bool)) :
    edgeIncidence label (wordChain label a w) =
      Finsupp.single (wordEndpoint label a w) 1 - Finsupp.single a 1 := by
  induction w generalizing a with
  | nil => simp [wordChain, wordEndpoint]
  | cons x w ih =>
    rcases x with ⟨g, s⟩
    cases s
    · simp [wordChain, wordEndpoint, ih]
    · simp [wordChain, wordEndpoint, ih]

theorem wordChain_apply_eq_zero_of_forall_ne (a : G) (w : List (E × Bool))
    (p : G × E) (h : ∀ x ∈ w, x.1 ≠ p.2) : wordChain label a w p = 0 := by
  classical
  induction w generalizing a with
  | nil => simp [wordChain]
  | cons x w ih =>
    rcases x with ⟨g, s⟩
    have hg : g ≠ p.2 := h _ (List.mem_cons_self)
    have ht : ∀ x ∈ w, x.1 ≠ p.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he (b : G) : (b, g) ≠ p := fun hgb => hg (congrArg Prod.snd hgb)
    cases s <;> simp [wordChain, he, ih _ ht]

end
end OMA.Mo157395.LiftedIncidence

namespace OMA.Mo157395.Presentation

open Finsupp Function LiftedIncidence
open scoped commutatorElement

noncomputable section

/-- Both copies of the telescope use the same label in the limit group. -/
def generatorLabel (g : Generator) : A := stageGenerator g.2.1 g.2.2

theorem relationWord_endpoint (r : Generator ⊕ Unit) (a : A) :
    wordEndpoint generatorLabel a (relationWord r) = a := by
  rcases r with ⟨s, n, i⟩ | ⟨⟩
  · simp only [relationWord, wordEndpoint, generatorLabel]
    rw [stageGenerator_relation n i]
    simp only [commutatorElement_def]
    group
  · simp [relationWord, wordEndpoint, generatorLabel]

private abbrev LiftedEdges := A × Generator →₀ ℤ

private def leadingEdge : (A × Generator) ≃ (A × Generator) where
  toFun p := (p.1 * (generatorLabel p.2)⁻¹, p.2)
  invFun p := (p.1 * generatorLabel p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def telescopeColumn (p : A × Generator) : LiftedEdges :=
  wordChain generatorLabel p.1 (relationWord (.inl p.2))

private def joiningColumn (a : A) : LiftedEdges :=
  wordChain generatorLabel a (relationWord (.inr ()))

private def telescopeMap : LiftedEdges →ₗ[ℤ] LiftedEdges :=
  Finsupp.linearCombination ℤ telescopeColumn

private def joiningMap : (A →₀ ℤ) →ₗ[ℤ] LiftedEdges :=
  Finsupp.linearCombination ℤ joiningColumn

private def edgeRank (p : A × Generator) : ℕ := p.2.2.1

private theorem telescopeMap_injective : Injective telescopeMap := by
  classical
  apply triangular_columns_injective leadingEdge edgeRank telescopeColumn
  intro p q hpq
  obtain ⟨a, s, n, i⟩ := q
  change edgeRank p ≤ n at hpq
  let tail : List (Generator × Bool) :=
    [((s, n + 1, 2 * i), true), ((s, n + 1, 2 * i + 1), true),
      ((s, n + 1, 2 * i), false), ((s, n + 1, 2 * i + 1), false)]
  change (-Finsupp.single (leadingEdge (a, s, n, i)) 1 +
    wordChain generatorLabel (a * (generatorLabel (s, n, i))⁻¹) tail : LiftedEdges) (leadingEdge p) = _
  have hTail : wordChain generatorLabel (a * (generatorLabel (s, n, i))⁻¹) tail
      (leadingEdge p) = 0 := by
    apply wordChain_apply_eq_zero_of_forall_ne
    intro x hx hxp
    have hxrank : x.1.2.1 = n + 1 := by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have heq : x.1.2.1 = edgeRank p := congrArg (fun g : Generator => g.2.1) hxp
    omega
  rw [Finsupp.add_apply, hTail, add_zero, Finsupp.neg_apply]
  by_cases h : p = (a, s, n, i)
  · simp [h]
  · simp [h]

private def leftIncidence : LiftedEdges →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p =>
    if p.2.1 = false then
      Finsupp.single (p.1 * generatorLabel p.2) 1 - Finsupp.single p.1 1
    else 0

@[simp] private theorem leftIncidence_single (p : A × Generator) :
    leftIncidence (Finsupp.single p 1) =
      if p.2.1 = false then
        Finsupp.single (p.1 * generatorLabel p.2) 1 - Finsupp.single p.1 1
      else 0 := by
  simp [leftIncidence]

private theorem leftIncidence_wordChain (s : Bool) (a : A) (w : List (Generator × Bool))
    (hs : ∀ x ∈ w, x.1.1 = s) :
    leftIncidence (wordChain generatorLabel a w) =
      if s = false then Finsupp.single (wordEndpoint generatorLabel a w) 1 - Finsupp.single a 1
      else 0 := by
  induction w generalizing a with
  | nil => simp [wordChain, wordEndpoint]
  | cons x w ih =>
    obtain ⟨g, t⟩ := x
    have hgt : g.1 = s := hs _ List.mem_cons_self
    have ht : ∀ y ∈ w, y.1.1 = s := fun y hy => hs _ (List.mem_cons_of_mem _ hy)
    cases s <;> cases t <;> simp [wordChain, wordEndpoint, ih _ ht, hgt]

private theorem leftIncidence_telescope :
    leftIncidence.comp telescopeMap = 0 := by
  apply Finsupp.lhom_ext
  intro p z
  rw [← Finsupp.smul_single_one p z, map_smul]
  suffices h : (leftIncidence.comp telescopeMap) (Finsupp.single p 1) = 0 by
    simp [h]
  obtain ⟨a, s, n, i⟩ := p
  change leftIncidence (Finsupp.linearCombination ℤ telescopeColumn
    (Finsupp.single (a, s, n, i) 1)) = 0
  rw [Finsupp.linearCombination_single, one_smul]
  unfold telescopeColumn
  rw [leftIncidence_wordChain s _ _ (by intro x hx; simp [relationWord] at hx; aesop),
    relationWord_endpoint, sub_self, ite_self]

private def translation : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun a : A => a * cyclicGenerator)

private theorem leftIncidence_joining :
    leftIncidence.comp joiningMap = translation - LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a z
  rw [← Finsupp.smul_single_one a z, map_smul, map_smul]
  congr 1
  simp [joiningMap, joiningColumn, wordChain, relationWord, translation,
    cyclicGenerator, generatorLabel]

/-- The incidence columns of the lifted attaching words are linearly independent.
The two inputs give the telescope and joining cells respectively. -/
theorem liftedRelatorMap_injective :
    Injective (fun p : LiftedEdges × (A →₀ ℤ) => telescopeMap p.1 + joiningMap p.2) := by
  have hkernel (v : LiftedEdges) (w : A →₀ ℤ)
      (h : telescopeMap v + joiningMap w = 0) : v = 0 ∧ w = 0 := by
    have hl := congrArg leftIncidence h
    rw [map_add, map_zero] at hl
    change (leftIncidence.comp telescopeMap) v + (leftIncidence.comp joiningMap) w = 0 at hl
    rw [leftIncidence_telescope, leftIncidence_joining] at hl
    have hw : translation w = w := by
      simpa [sub_eq_zero] using hl
    have ht : Injective (fun n : ℕ => cyclicGenerator ^ n) := by
      intro m n hmn
      exact Int.ofNat_inj.mp (cyclicGenerator_zpow_injective (by simpa using hmn))
    have hw' := fixed_translation_vector_eq_zero cyclicGenerator ht w hw
    rw [hw', map_zero, add_zero] at h
    exact ⟨telescopeMap_injective (h.trans (map_zero _).symm), hw'⟩
  rintro ⟨v, w⟩ ⟨v', w'⟩ h
  have hs : telescopeMap (v - v') + joiningMap (w - w') = 0 := by
    simp only [map_sub]
    rw [show telescopeMap v - telescopeMap v' + (joiningMap w - joiningMap w') =
      telescopeMap v + joiningMap w - (telescopeMap v' + joiningMap w') by abel]
    exact sub_eq_zero.mpr h
  obtain ⟨hv, hw⟩ := hkernel _ _ hs
  exact Prod.ext (sub_eq_zero.mp hv) (sub_eq_zero.mp hw)

/-- Every label of rank at most n belongs to the free stage n. -/
theorem generatorLabel_mem_stage (g : Generator) {n : ℕ} (h : g.2.1 ≤ n) :
    generatorLabel g ∈ (stage n).range :=
  stage_range_mono h ⟨FreeGroup.of g.2.2, rfl⟩

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Attachment

open Function Metric Set Topology

universe u v w z

noncomputable section

variable {G : Type w} [Group G] {X : Type u} {Y : Type v} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] {J : Type z} {d : ℕ}
variable (a : G × J → C(Boundary d, X)) (b : J → C(Boundary d, Y))

instance : MulAction G (Space a) where
  smul g
    | .inl x => old a (g • x)
    | .inr ⟨i, p⟩ => inside a ⟨(g * i.1, i.2), p⟩
  one_smul x := by
    cases x with
    | inl x => exact congrArg (old a) (one_smul G x)
    | inr p => rcases p with ⟨⟨i, j⟩, p⟩; change inside a ⟨(1 * i, j), p⟩ = inside a ⟨(i, j), p⟩; rw [one_mul]
  mul_smul g h x := by
    cases x with
    | inl x => exact congrArg (old a) (mul_smul g h x)
    | inr p => rcases p with ⟨⟨i, j⟩, p⟩; change inside a ⟨((g * h) * i, j), p⟩ = inside a ⟨(g * (h * i), j), p⟩; rw [mul_assoc]

@[simp] theorem smul_old (g : G) (x : X) : g • old a x = old a (g • x) := rfl

@[simp] theorem smul_inside (g : G) (i : G × J) (p : Interior d) :
    g • inside a ⟨i, p⟩ = inside a ⟨(g * i.1, i.2), p⟩ := rfl

variable (f : C(X, Y)) (h : ∀ i : G × J, f.comp (a i) = b i.2)
variable (heq : ∀ (g : G) (i : G × J) (p : Boundary d), a (g * i.1, i.2) p = g • a i p)

omit [MulAction G X] in
private theorem quotient_attachmentMap (hf : IsQuotientMap f) :
    IsQuotientMap (attachmentMap a b f Prod.snd h) := by
  rw [isQuotientMap_iff]
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, ?_⟩
  · intro s
    constructor
    · intro hs
      obtain ⟨hOld, hDisk⟩ := (isOpen_iff a _).mp hs
      apply (isOpen_iff b _).mpr
      refine ⟨hf.isOpen_preimage.mp hOld, fun j => ?_⟩
      convert hDisk (1, j) using 1
      ext p
      simp [attachmentMap_characteristic]
    · intro hs
      exact hs.preimage (attachmentMap a b f Prod.snd h).continuous
  · intro y
    cases y with
    | inl y =>
      obtain ⟨x, rfl⟩ := hf.surjective y
      exact ⟨old a x, rfl⟩
    | inr p =>
      obtain ⟨j, p⟩ := p
      exact ⟨inside a ⟨(1, j), p⟩, rfl⟩

include heq in
private theorem smul_mem_enlarged_iff (g : G) (U : Set X) (x : Space a) :
    g • x ∈ enlarged a U 0 le_rfl ↔ x ∈ enlarged a ((g • ·) ⁻¹' U) 0 le_rfl := by
  cases x with
  | inl x => rfl
  | inr p =>
    obtain ⟨i, p⟩ := p
    change interiorIncl p ∈ collarOpen a U 0 le_rfl (g * i.1, i.2) ↔
      interiorIncl p ∈ collarOpen a ((g • ·) ⁻¹' U) 0 le_rfl i
    simp only [collarOpen, mem_image, mem_preimage, ContinuousMap.comp_apply, heq]

/-- A regular cover extends to cell attachments if the attaching maps lift
equivariantly, with one lift of every disk per group element. -/
theorem isQuotientCoveringMap_attachmentMap
    (heq : ∀ (g : G) (i : G × J) (p : Boundary d), a (g * i.1, i.2) p = g • a i p) (hf : IsQuotientCoveringMap f G) :
    IsQuotientCoveringMap (attachmentMap a b f Prod.snd h) G where
  __ := quotient_attachmentMap a b f h hf.toIsQuotientMap
  continuous_const_smul g := by
    let lift : C(X, X) := ⟨(g • ·), hf.continuous_const_smul g⟩
    have hw (i : G × J) : lift.comp (a i) = a (g * i.1, i.2) :=
      ContinuousMap.ext fun p => (heq g i p).symm
    apply (attachmentMap a a lift (fun i => (g * i.1, i.2)) hw).continuous.congr
    intro x
    cases x <;> rfl
  apply_eq_iff_mem_orbit := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change Sum.inl (f x) = Sum.inl (f y) ↔ ∃ g : G, Sum.inl (g • y) = Sum.inl x
        simpa only [Sum.inl.injEq, MulAction.mem_orbit_iff] using hf.apply_eq_iff_mem_orbit (e₁ := x) (e₂ := y)
      | inr y =>
        obtain ⟨i, p⟩ := y
        change Sum.inl (f x) = Sum.inr (⟨i.2, p⟩ : Σ _ : J, Interior d) ↔
          ∃ g : G, Sum.inr (⟨(g * i.1, i.2), p⟩ : Σ _ : G × J, Interior d) = Sum.inl x
        simp
    | inr x =>
      obtain ⟨⟨k, i⟩, p⟩ := x
      cases y with
      | inl y =>
        change Sum.inr (⟨i, p⟩ : Σ _ : J, Interior d) = Sum.inl (f y) ↔
          ∃ g : G, Sum.inl (g • y) = Sum.inr (⟨(k, i), p⟩ : Σ _ : G × J, Interior d)
        simp
      | inr y =>
        obtain ⟨⟨l, j⟩, q⟩ := y
        change inside b ⟨i, p⟩ = inside b ⟨j, q⟩ ↔
          ∃ g : G, inside a ⟨(g * l, j), q⟩ = inside a ⟨(k, i), p⟩
        constructor
        · intro hh
          have h₁ := inside_injective b hh
          have hij : i = j := congrArg Sigma.fst h₁
          subst j
          have hpq : p = q := by simpa using h₁
          subst q
          exact ⟨k * l⁻¹, by simp⟩
        · rintro ⟨g, hg⟩
          have h₁ := inside_injective a hg
          exact congrArg (fun z : Σ _ : G × J, Interior d => inside b ⟨z.1.2, z.2⟩) h₁.symm
  disjoint x := by
    cases x with
    | inl x =>
      obtain ⟨V, hV, hG⟩ := hf.disjoint x
      obtain ⟨U, hUV, hu, hx⟩ := mem_nhds_iff.mp hV
      let W := enlarged a U 0 le_rfl
      refine ⟨W, (isOpen_enlarged a U hu 0 le_rfl zero_lt_one).mem_nhds hx, ?_⟩
      intro g hg
      obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := hg
      have ht := (smul_mem_enlarged_iff a heq g U y).mp hgy
      apply hG g
      cases y with
      | inl y => exact ⟨g • y, ⟨y, hUV hy, rfl⟩, hUV ht⟩
      | inr p =>
        obtain ⟨i, p⟩ := p
        change interiorIncl p ∈ collarOpen a U 0 le_rfl i at hy
        change interiorIncl p ∈ collarOpen a ((g • ·) ⁻¹' U) 0 le_rfl i at ht
        obtain ⟨r, hr, hrp⟩ := hy
        obtain ⟨s, hs, hsp⟩ := ht
        have he : r = s := Subtype.ext (hrp.trans hsp.symm)
        subst s
        exact ⟨g • a i (radial 0 le_rfl r), ⟨_, hUV hr, rfl⟩, hUV hs⟩
    | inr p =>
      obtain ⟨⟨k, j⟩, p⟩ := p
      let W := inside a '' {z : Σ _ : G × J, Interior d | z.1 = (k, j)}
      have hW : IsOpen W := (isOpenEmbedding_inside a).isOpenMap _
        (isOpen_sigma_iff.mpr fun i => by
          change IsOpen {p : Interior d | i = (k, j)}
          by_cases hi : i = (k, j) <;> simp [hi])
      refine ⟨W, hW.mem_nhds ⟨⟨(k, j), p⟩, rfl, rfl⟩, ?_⟩
      intro g hg
      obtain ⟨_, ⟨_, ⟨⟨⟨k', j'⟩, p'⟩, hk', rfl⟩, rfl⟩,
        ⟨⟨⟨l, i⟩, q⟩, hl, he⟩⟩ := hg
      change (k', j') = (k, j) at hk'
      change (l, i) = (k, j) at hl
      cases hk'
      cases hl
      have hh := inside_injective a (he.trans (smul_inside a g (k, j) p').symm)
      exact mul_right_cancel (show g * k = 1 * k by simpa using
        (congrArg (fun z : Σ _ : G × J, Interior d => z.1.1) hh).symm)

end
end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Presentation

open Attachment ContinuousMap Function LiftedIncidence Metric Set Topology
open scoped unitInterval

noncomputable section

private theorem endpoint_surjective : Surjective endpoint := by
  intro p
  have hp : |p.val 0| = 1 := by
    have hv : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hnorm : ‖p.val 0‖ = ‖p.val‖ := le_antisymm (norm_le_pi_norm _ _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (p.val 0))).mpr (fun i => by
        have : i = 0 := Subsingleton.elim _ _
        simp only [this, le_refl]))
    simpa only [hv, Real.norm_eq_abs] using hnorm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hp with h | h
  · exact ⟨true, Subtype.ext (funext fun k => by fin_cases k; simpa [endpoint] using h.symm)⟩
  · exact ⟨false, Subtype.ext (funext fun k => by fin_cases k; simpa [endpoint] using h.symm)⟩

private instance : DiscreteTopology (Boundary 1) := by
  let : Finite (Boundary 1) := Finite.of_surjective _ endpoint_surjective
  infer_instance

universe u v

variable {G : Type u} {J : Type v} [Group G]

private abbrev Vertex (G : Type*) := WithDiscreteTopology G

private def vertex (a : G) : Vertex G := WithTopology.toTopology ⊥ a

private def vertexLabel : Vertex G ≃ G := WithTopology.equiv G ⊥

private instance : MulAction G (Vertex G) where
  smul g v := vertex (g * vertexLabel v)
  one_smul v := by change vertex (1 * vertexLabel v) = v; rw [one_mul]; rfl
  mul_smul g h v := by
    change vertex ((g * h) * vertexLabel v) = vertex (g * (h * vertexLabel v))
    rw [mul_assoc]

private theorem vertexToPoint_cover :
    IsQuotientCoveringMap (ContinuousMap.const (Vertex G) (PUnit.unit : PUnit.{v+1})) G := by
  refine { toIsQuotientMap := ?_
           continuous_const_smul := fun _ => continuous_of_discreteTopology
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · apply isQuotientMap_iff_isClosed.mpr
    exact ⟨fun _ => ⟨vertex (1 : G), Subsingleton.elim _ _⟩, fun _ => by
      exact ⟨fun _ => isClosed_discrete _, fun _ => isClosed_discrete _⟩⟩
  · intro x y
    constructor
    · intro _
      refine ⟨vertexLabel x * (vertexLabel y)⁻¹, ?_⟩
      change vertex ((vertexLabel x * (vertexLabel y)⁻¹) * vertexLabel y) = x
      rw [inv_mul_cancel_right]
      rfl
    · intro _
      rfl
  · intro x
    refine ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton _), ?_⟩
    intro g hg
    obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := hg
    have hy' : y = x := hy
    subst y
    have he : g * vertexLabel x = 1 * vertexLabel x := by
      rw [one_mul]
      exact congrArg vertexLabel (mem_singleton_iff.mp hx)
    exact mul_right_cancel he

variable (label : J → G)

/-- The graph with one vertex per group element and an oriented edge from
a to a times the label of j for every pair (a, j). -/
private def graphAttaching (i : G × J) : C(Boundary 1, Vertex G) :=
  ⟨fun p => vertex (if 0 < p.val 0 then i.1 * label i.2 else i.1),
    continuous_of_discreteTopology⟩

abbrev LabelledGraph := Space (graphAttaching label)

private theorem graphAttaching_equivariant (g : G) (i : G × J) (p : Boundary 1) :
    graphAttaching label (g * i.1, i.2) p = g • graphAttaching label i p := by
  change vertex (if 0 < p.val 0 then (g * i.1) * label i.2 else g * i.1) =
    vertex (g * (if 0 < p.val 0 then i.1 * label i.2 else i.1))
  split_ifs <;> simp [mul_assoc]

def graphProjection : C(LabelledGraph label, Rose J) :=
  attachmentMap (graphAttaching label) (roseAttaching J)
    (ContinuousMap.const _ PUnit.unit) Prod.snd (fun _ => rfl)

theorem graphProjection_cover : IsQuotientCoveringMap (graphProjection label) G :=
  isQuotientCoveringMap_attachmentMap _ _ _ _ (graphAttaching_equivariant label) vertexToPoint_cover

/-- Collapsing every vertex leaves the rose with the lifted edge labels. -/
def graphCollapse : C(LabelledGraph label, Rose (G × J)) :=
  attachmentMap (graphAttaching label) (roseAttaching (G × J))
    (ContinuousMap.const _ PUnit.unit) id (fun _ => rfl)

private def graphVertex (a : G) : LabelledGraph label := old (graphAttaching label) (vertex a)

private theorem intervalInDisk_zero : intervalInDisk 0 = boundaryIncl (endpoint false) := by
  apply Subtype.ext
  funext k
  change 2 * (0 : ℝ) - 1 = -1
  ring

private theorem intervalInDisk_one : intervalInDisk 1 = boundaryIncl (endpoint true) := by
  apply Subtype.ext
  funext k
  change 2 * (1 : ℝ) - 1 = 1
  ring

private def graphEdgePath (a : G) (j : J) : Path (graphVertex label a) (graphVertex label (a * label j)) where
  toContinuousMap := ⟨fun t => characteristic (graphAttaching label) (a, j) (intervalInDisk t),
    (continuous_characteristic _ _).comp intervalInDisk.continuous⟩
  source' := by
    change characteristic _ _ (intervalInDisk 0) = _
    rw [intervalInDisk_zero, characteristic_boundary]
    norm_num [graphAttaching, endpoint, graphVertex]
  target' := by
    change characteristic _ _ (intervalInDisk 1) = _
    rw [intervalInDisk_one, characteristic_boundary]
    norm_num [graphAttaching, endpoint, graphVertex]

@[simp] private theorem graphProjection_graphEdgePath (a : G) (j : J) (t : I) :
    graphProjection label (graphEdgePath label a j t) = generatorPath j t :=
  attachmentMap_characteristic _ _ _ _ _ (a, j) (intervalInDisk t)

@[simp] private theorem graphCollapse_graphEdgePath (a : G) (j : J) (t : I) :
    graphCollapse label (graphEdgePath label a j t) = generatorPath (a, j) t :=
  attachmentMap_characteristic _ _ _ _ _ (a, j) (intervalInDisk t)

private theorem smul_graphEdgePath (g a : G) (j : J) (t : I) :
    g • graphEdgePath label a j t = graphEdgePath label (g * a) j t := by
  let hh := graphProjection_cover label
  let lift : C(LabelledGraph label, LabelledGraph label) := ⟨(g • ·), hh.continuous_const_smul g⟩
  change lift (characteristic _ _ _) = _
  let f : C(Vertex G, Vertex G) := ⟨(g • ·), continuous_of_discreteTopology⟩
  have h (i : G × J) : f.comp (graphAttaching label i) = graphAttaching label (g * i.1, i.2) :=
    ContinuousMap.ext fun p => (graphAttaching_equivariant label g i p).symm
  have hmap (x : LabelledGraph label) :
      attachmentMap (graphAttaching label) (graphAttaching label) f
        (fun i => (g * i.1, i.2)) h x = lift x := by cases x <;> rfl
  rw [← hmap]
  exact attachmentMap_characteristic _ _ f _ h (a, j) (intervalInDisk t)

private def graphReadWord (a : G) (w : List (J × Bool)) :
    Path (graphVertex label a) (graphVertex label (wordEndpoint label a w)) :=
  match w with
  | [] => Path.refl _
  | (j, true) :: w => (graphEdgePath label a j).trans (graphReadWord (a * label j) w)
  | (j, false) :: w =>
    (graphEdgePath label (a * (label j)⁻¹) j).symm.cast
      (by rw [inv_mul_cancel_right]) rfl |>.trans (graphReadWord (a * (label j)⁻¹) w)

/-- Edge labels of the lifted path, including its starting vertex on each oriented edge. -/
def labelledWord (a : G) : List (J × Bool) → List ((G × J) × Bool)
  | [] => []
  | (j, true) :: w => ((a, j), true) :: labelledWord (a * label j) w
  | (j, false) :: w => ((a * (label j)⁻¹, j), false) :: labelledWord (a * (label j)⁻¹) w

private theorem graphProjection_graphReadWord (a : G) (w : List (J × Bool)) (t : I) :
    graphProjection label (graphReadWord label a w t) = readWord w t := by
  induction w generalizing a t with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    cases s <;> simp only [graphReadWord, readWord, Bool.false_eq_true, if_false, if_true]
    all_goals
      erw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp [Path.symm_apply, ih]

private theorem graphCollapse_graphReadWord (a : G) (w : List (J × Bool)) (t : I) :
    graphCollapse label (graphReadWord label a w t) = readWord (labelledWord label a w) t := by
  induction w generalizing a t with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    cases s <;> simp only [graphReadWord, labelledWord, readWord, Bool.false_eq_true,
      if_false, if_true]
    all_goals
      erw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp [Path.symm_apply, ih]

private theorem smul_graphReadWord (g a : G) (w : List (J × Bool)) (t : I) :
    g • graphReadWord label a w t = graphReadWord label (g * a) w t := by
  induction w generalizing a t with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    cases s <;> simp only [graphReadWord]
    all_goals
      erw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp [Path.symm_apply, smul_graphEdgePath, ih]
    all_goals
      first
      | exact congrArg (fun b => graphEdgePath label b j _) (mul_assoc _ _ _).symm
      | exact congrArg (fun b => graphReadWord label b w _) (mul_assoc _ _ _).symm

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment ContinuousMap Function LiftedIncidence Metric Set Topology
open scoped unitInterval

noncomputable section

private theorem aroundCircle_comp_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (p : Path x x) (q : Path y y) (f : C(X, Y))
    (h : ∀ t, f (p t) = q t) (z : AddCircle (1 : ℝ)) :
    f (aroundCircle p z) = aroundCircle q z := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨v, hv, rfl⟩ := AddCircle.eq_coe_Ico z
  let t : I := ⟨v, Ico_subset_Icc_self hv⟩
  exact (congrArg f (aroundCircle_apply_interval p t)).trans
    ((h t).trans (aroundCircle_apply_interval q t).symm)

universe u v

variable {G : Type u} {J K : Type (max u v)} [Group G] (label : J → G) (words : K → List (J × Bool))
  (closed : ∀ (a : G) (k : K), wordEndpoint label a (words k) = a)

private def liftedLoop (i : G × K) : Path (graphVertex label i.1) (graphVertex label i.1) :=
  (graphReadWord label i.1 (words i.2)).cast rfl (congrArg (graphVertex label) (closed i.1 i.2).symm)

private def labelledAttaching (i : G × K) : C(Boundary 2, LabelledGraph label) :=
  (aroundCircle (liftedLoop label words closed i)).comp squareParameter

private theorem labelledAttaching_projects (i : G × K) :
    (graphProjection label).comp (labelledAttaching label words closed i) = relatorAttaching words i.2 := by
  apply ContinuousMap.ext
  intro x
  exact aroundCircle_comp_apply (liftedLoop label words closed i) (readWord (words i.2))
    (graphProjection label) (graphProjection_graphReadWord label i.1 (words i.2)) (squareParameter x)

private theorem labelledAttaching_equivariant (g : G) (i : G × K) (p : Boundary 2) :
    labelledAttaching label words closed (g * i.1, i.2) p =
      g • labelledAttaching label words closed i p := by
  let f : C(LabelledGraph label, LabelledGraph label) := ⟨(g • ·),
    (graphProjection_cover label).continuous_const_smul g⟩
  exact (aroundCircle_comp_apply (liftedLoop label words closed i)
    (liftedLoop label words closed (g * i.1, i.2)) f
    (smul_graphReadWord label g i.1 (words i.2)) (squareParameter p)).symm

/-- The relator words in the rose obtained by collapsing the lifted graph's vertices. -/
def labelledWords (i : G × K) : List ((G × J) × Bool) :=
  labelledWord label i.1 (words i.2)

private theorem labelledAttaching_collapses (i : G × K) :
    (graphCollapse label).comp (labelledAttaching label words closed i) =
      relatorAttaching (labelledWords label words) i := by
  apply ContinuousMap.ext
  intro x
  exact aroundCircle_comp_apply (liftedLoop label words closed i) (readWord (labelledWords label words i))
    (graphCollapse label) (graphCollapse_graphReadWord label i.1 (words i.2)) (squareParameter x)

abbrev LabelledPresentation := Space (labelledAttaching label words closed)

/-- The map forgetting the group label of every vertex, edge, and relator. -/
def labelledProjection : C(LabelledPresentation label words closed, PresentationSpace words) :=
  attachmentMap (labelledAttaching label words closed) (relatorAttaching words)
    (graphProjection label) Prod.snd (labelledAttaching_projects label words closed)

/-- The labelled presentation is a regular cover of the original presentation. -/
theorem labelledProjection_cover : IsQuotientCoveringMap (labelledProjection label words closed) G :=
  isQuotientCoveringMap_attachmentMap _ _ _ _ (labelledAttaching_equivariant label words closed)
    (graphProjection_cover label)

/-- Collapsing all vertices in a labelled presentation keeps the edge and relator labels. -/
def labelledCollapse :
    C(LabelledPresentation label words closed, PresentationSpace (labelledWords label words)) :=
  attachmentMap (labelledAttaching label words closed) (relatorAttaching (labelledWords label words))
    (graphCollapse label) id (labelledAttaching_collapses label words closed)

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Finsupp Function LiftedIncidence

noncomputable section

universe u

private def coverLabel (g : ULift.{u} Generator) : A := generatorLabel g.down

private theorem coverWord_endpoint (a : A) (k : ULift.{u} (Generator ⊕ Unit)) :
    wordEndpoint coverLabel a (liftedRelationWord k) = a := by
  have h (w : List (Generator × Bool)) (a : A) :
      wordEndpoint (coverLabel.{u}) a (w.map (fun p => (ULift.up p.1, p.2))) =
        wordEndpoint generatorLabel a w := by
    induction w generalizing a with
    | nil => rfl
    | cons e w ih => rcases e with ⟨g, s⟩; cases s <;> simpa [wordEndpoint, coverLabel] using ih _
  exact (h _ _).trans (relationWord_endpoint _ _)

private def coverDiskIndex :
    A × ULift.{u} (Generator ⊕ Unit) ≃ (A × Generator) ⊕ A :=
  (Equiv.prodCongr (Equiv.refl _) Equiv.ulift).trans
    ((Equiv.prodSumDistrib A Generator Unit).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.prodUnique A Unit)))

private def coverEdgeIndex : A × ULift.{u} Generator ≃ A × Generator :=
  Equiv.prodCongr (Equiv.refl _) Equiv.ulift

private theorem coverChain_coordinate (a : A) (w : List (Generator × Bool)) :
    Finsupp.domLCongr (R := ℤ) coverEdgeIndex
      (wordChain coverLabel a (w.map (fun p => (ULift.up.{u} p.1, p.2)))) =
        wordChain generatorLabel a w := by
  induction w generalizing a with
  | nil => simp [wordChain]
  | cons e w ih =>
    rcases e with ⟨g, s⟩
    cases s <;> simp only [List.map_cons, wordChain, coverLabel, map_add, map_neg,
      Finsupp.domLCongr_single, ih] <;> rfl

private def coverDiskCoefficients :
    (A × ULift.{u} (Generator ⊕ Unit) →₀ ℤ) ≃ₗ[ℤ] LiftedEdges × (A →₀ ℤ) :=
  (Finsupp.domLCongr coverDiskIndex).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)

private theorem coverDiskCoefficients_single (a : A) (k : Generator ⊕ Unit) :
    coverDiskCoefficients (Finsupp.single (a, ULift.up.{u} k) 1) =
      match k with
      | .inl g => (Finsupp.single (a, g) 1, 0)
      | .inr _ => (0, Finsupp.single a 1) := by
  cases k with
  | inl g =>
    change Finsupp.sumFinsuppLEquivProdFinsupp ℤ
      (Finsupp.domLCongr (R := ℤ) coverDiskIndex (Finsupp.single (a, ULift.up (.inl g)) 1)) = _
    rw [Finsupp.domLCongr_single]
    change Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inl (a, g)) 1) = _
    apply Prod.ext
    · ext b; simp
    · ext b; simp
  | inr q =>
    change Finsupp.sumFinsuppLEquivProdFinsupp ℤ
      (Finsupp.domLCongr (R := ℤ) coverDiskIndex (Finsupp.single (a, ULift.up (.inr q)) 1)) = _
    rw [Finsupp.domLCongr_single]
    change Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inr a) 1) = _
    apply Prod.ext
    · ext b; simp
    · ext b; simp

theorem counterexampleCoverMatrix_injective :
    Injective (Finsupp.linearCombination ℤ (fun i : A × ULift.{u} (Generator ⊕ Unit) =>
      wordChain coverLabel i.1 (liftedRelationWord i.2))) := by
  let M := Finsupp.linearCombination ℤ (fun i : A × ULift.{u} (Generator ⊕ Unit) =>
    wordChain coverLabel i.1 (liftedRelationWord i.2))
  let F : (A × ULift.{u} Generator →₀ ℤ) →ₗ[ℤ] LiftedEdges :=
    (Finsupp.domLCongr coverEdgeIndex).toLinearMap
  let N : LiftedEdges × (A →₀ ℤ) →ₗ[ℤ] LiftedEdges :=
    telescopeMap.coprod joiningMap
  have hM : F.comp M = N.comp (coverDiskCoefficients.{u}).toLinearMap := by
    apply Finsupp.lhom_ext
    intro i z
    rw [← Finsupp.smul_single_one i z, map_smul, map_smul]
    congr 1
    obtain ⟨a, ⟨k⟩⟩ := i
    change (Finsupp.domLCongr (R := ℤ) coverEdgeIndex)
        (M (Finsupp.single (a, ULift.up k) 1)) =
          N (coverDiskCoefficients (Finsupp.single (a, ULift.up k) 1))
    rw [show M (Finsupp.single (a, ULift.up k) 1) =
      wordChain coverLabel a (liftedRelationWord (ULift.up k)) by
        simp [M]]
    rw [liftedRelationWord, coverChain_coordinate, coverDiskCoefficients_single]
    rcases k with g | ⟨⟩ <;> simp [N, telescopeMap, telescopeColumn, joiningMap, joiningColumn]
  intro a b h
  apply (coverDiskCoefficients.{u}).injective
  apply liftedRelatorMap_injective
  exact (LinearMap.congr_fun hM a).symm.trans
    ((congrArg F h).trans (LinearMap.congr_fun hM b))

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory CategoryTheory.Limits Function LiftedIncidence Metric OMA.S_mo_157395 Set

noncomputable section

variable {G J K : Type} [Group G] (label : J → G) (words : K → List (J × Bool))
  (closed : ∀ (a : G) (k : K), wordEndpoint label a (words k) = a)

private abbrev A2 := labelledAttaching label words closed

private def labelledAnnulusInclusion (i : G × K) :
    TopCat.of (AddCircle (1 : ℝ)) ⟶ TopCat.of ↥(outerCollars (A2 label words closed) ∩
      openCells (A2 label words closed)) :=
  TopCat.ofHom ⟨fun x => coverIntersectionHomeomorph (A2 label words closed) ⟨i, annulusCircle x⟩,
    (coverIntersectionHomeomorph (A2 label words closed)).continuous.comp
      (continuous_sigmaMk.comp annulusCircle.continuous)⟩

private theorem labelledAnnulusInclusion_retract (i : G × K) :
    labelledAnnulusInclusion label words closed i ≫ coverIntersectionToOld (A2 label words closed) ≫
        TopCat.ofHom (graphCollapse label) =
      TopCat.ofHom (aroundCircle (readWord (labelledWords label words i))) := by
  apply TopCat.ext
  intro t
  let a := A2 label words closed
  let z := coverIntersectionHomeomorph a ⟨i, annulusCircle t⟩
  change graphCollapse label (outerCollarsHomotopyEquiv a ⟨z.val, z.property.1⟩) = _
  rw [outerCollarsHomotopyEquiv_apply_annulus]
  have h : openAnnulusHomeomorph 2 (annulusCircle t) =
      (squareParameterHomeomorph.symm t, ⟨3/4, by norm_num⟩) :=
    (openAnnulusHomeomorph 2).apply_symm_apply _
  rw [h]
  have hh := DFunLike.congr_fun (labelledAttaching_collapses label words closed i)
    (squareParameterHomeomorph.symm t)
  exact hh.trans (congrArg (aroundCircle (readWord (labelledWords label words i)))
    (squareParameterHomeomorph.apply_symm_apply t))

private def labelledOverlapIso :
    (∐ fun _ : G × K => IntegralCoefficients.{0}) ≅
      (integralHomology 1).obj (TopCat.of ↥(outerCollars (A2 label words closed) ∩
        openCells (A2 label words closed))) :=
  Sigma.mapIso (fun _ : G × K => relatorSingleAnnulusHomologyIso) ≪≫
    singularSigmaHomologyIso (fun _ : G × K => OpenAnnulus 2) IntegralCoefficients.{0} 1 ≪≫
    (integralHomology 1).mapIso (TopCat.isoOfHomeo (coverIntersectionHomeomorph (A2 label words closed)))

private theorem labelledOverlapIso_ι (i : G × K) :
    Sigma.ι _ i ≫ (labelledOverlapIso label words closed).hom =
      loopHomologyClass (X := TopCat.of (AddCircle (1 : ℝ))) positiveCircleLoop ≫
        (integralHomology 1).map (labelledAnnulusInclusion label words closed i) := by
  let H := integralHomology 1
  let e₁ := Sigma.mapIso (fun _ : G × K => relatorSingleAnnulusHomologyIso)
  let e₂ : (∐ fun _ : G × K => H.obj (TopCat.of (OpenAnnulus 2))) ≅
      H.obj (TopCat.of (Σ _ : G × K, OpenAnnulus 2)) :=
    singularSigmaHomologyIso (fun _ : G × K => OpenAnnulus 2) IntegralCoefficients.{0} 1
  let f : TopCat.of (Σ _ : G × K, OpenAnnulus 2) ⟶ TopCat.of ↥(outerCollars (A2 label words closed) ∩
      openCells (A2 label words closed)) :=
    (TopCat.isoOfHomeo (coverIntersectionHomeomorph (A2 label words closed))).hom
  let j := sigmaTopInclusion (fun _ : G × K => OpenAnnulus 2) i
  change Sigma.ι _ i ≫ e₁.hom ≫ e₂.hom ≫ H.map f = _
  rw [Sigma.ι_mapIso_hom_assoc]
  have he : Sigma.ι (fun _ : G × K => H.obj (TopCat.of (OpenAnnulus 2))) i ≫ e₂.hom = H.map j :=
    singularSigmaHomologyIso_ι _ _ _ i
  rw [← Category.assoc (Sigma.ι _ i), he, relatorSingleAnnulusHomologyIso_hom]
  rw [← H.map_comp, Category.assoc, ← H.map_comp]
  rfl

private theorem labelledOverlapIso_ι_assoc : type_of% (reassoc_of% @labelledOverlapIso_ι) :=
  @(reassoc_of% @labelledOverlapIso_ι)

private def coproductFinsupp (B : Type) :
    (∐ fun _ : B => IntegralCoefficients.{0}) ≅ ModuleCat.of ℤ (B →₀ ℤ) :=
  Sigma.mapIso (fun _ : B => ULift.moduleEquiv.toModuleIso) ≪≫
    (coproductIsCoproduct (fun _ : B => ModuleCat.of ℤ ℤ)).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ ℤ B)

private theorem coproductFinsupp_ι (B : Type) (b : B) :
    Sigma.ι _ b ≫ (coproductFinsupp B).hom =
      ModuleCat.ofHom ((Finsupp.lsingle b).comp (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap) := by
  unfold coproductFinsupp
  erw [Iso.trans_hom, Sigma.ι_mapIso_hom_assoc]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) _ ⟨b⟩

private def graphFinsuppIso (B : Type) :
    ModuleCat.of ℤ (B →₀ ℤ) ≅ (integralHomology 1).obj (TopCat.of (Rose B)) :=
  (coproductFinsupp B).symm ≪≫ roseHomologyOneIso B

private theorem graphGenerator_coordinates (B : Type) (z : B →₀ ℤ) :
    ((roseGeneratorHomologyClasses B z) ≫ (graphFinsuppIso B).inv) (ULift.up 1) = z := by
  let T : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) :=
    { toFun := fun w => (roseGeneratorHomologyClasses B w ≫ (graphFinsuppIso B).inv) (ULift.up 1)
      map_add' := by
        intro w w'
        rw [map_add, Preadditive.add_comp]
        rfl
      map_smul' := by
        intro r w
        rw [map_smul, Linear.smul_comp]
        rfl }
  have hT : T = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro b r
    rw [← Finsupp.smul_single_one b r, map_smul, map_smul]
    congr 1
    change ((roseGeneratorHomologyClasses B (Finsupp.single b 1)) ≫
      (graphFinsuppIso B).inv) (ULift.up 1) = Finsupp.single b 1
    rw [roseGeneratorHomologyClasses, Finsupp.linearCombination_single, one_smul,
      ← roseHomologyOneIso_ι, graphFinsuppIso, Iso.trans_inv, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, coproductFinsupp_ι]
    rfl
  exact LinearMap.congr_fun hT z

private def labelledHomologyMatrix :
    ModuleCat.of ℤ (G × K →₀ ℤ) ⟶ ModuleCat.of ℤ (G × J →₀ ℤ) :=
  (coproductFinsupp (G × K)).inv ≫ (labelledOverlapIso label words closed).hom ≫
    (integralHomology 1).map (coverIntersectionToOld (A2 label words closed)) ≫
    (integralHomology 1).map (TopCat.ofHom (graphCollapse label)) ≫
    (graphFinsuppIso (G × J)).inv

private theorem labelledHomologyMatrix_single (i : G × K) :
    labelledHomologyMatrix label words closed (Finsupp.single i 1) =
      exponentChain (labelledWords label words i) := by
  have hh := coproductFinsupp_ι (G × K) i
  have he := congrArg (fun f => f ≫ labelledHomologyMatrix label words closed) hh
  unfold labelledHomologyMatrix at he
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at he
  rw [labelledOverlapIso_ι_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc (labelledAnnulusInclusion label words closed i),
    labelledAnnulusInclusion_retract, ← Category.assoc] at he
  erw [aroundCircle_maps_positiveClass (X := TopCat.of (Rose (G × J))),
    loopHomologyClass_readWord] at he
  have hs := congrArg (fun f => f (ULift.up 1)) he
  change ((roseGeneratorHomologyClasses (G × J) (exponentChain (labelledWords label words i))) ≫
      (graphFinsuppIso (G × J)).inv) (ULift.up 1) =
    labelledHomologyMatrix label words closed (Finsupp.single i 1) at hs
  rw [graphGenerator_coordinates] at hs
  exact hs.symm

private theorem exponentChain_labelledWord (a : G) (w : List (J × Bool)) :
    exponentChain (labelledWord label a w) = wordChain label a w := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    cases s
    · change Finsupp.single _ (-1) + exponentChain (labelledWord label (a * (label j)⁻¹) w) = _
      rw [ih]
      simp [wordChain, Finsupp.single_neg]
    · change Finsupp.single _ 1 + exponentChain (labelledWord label (a * label j) w) = _
      rw [ih]
      rfl

/-- A labelled cover has zero second homology if the lifted attaching
words give independent oriented edge chains. -/
theorem labelledPresentation_homologyTwo_isZero
    (h : Injective (Finsupp.linearCombination ℤ (fun i : G × K =>
      wordChain label i.1 (words i.2)))) :
    IsZero ((integralHomology 2).obj (TopCat.of (LabelledPresentation label words closed))) := by
  let M := labelledHomologyMatrix label words closed
  have hM : M.hom = Finsupp.linearCombination ℤ
      (fun i : G × K => wordChain label i.1 (words i.2)) := by
    apply Finsupp.lhom_ext
    intro i z
    rw [← Finsupp.smul_single_one i z, map_smul, map_smul]
    congr 1
    exact (labelledHomologyMatrix_single label words closed i).trans
      (by simp [labelledWords, exponentChain_labelledWord])
  let : Mono M := (ModuleCat.mono_iff_injective M).mpr (by
    change Injective M.hom
    rw [hM]
    exact h)
  let d := (integralHomology 1).map (coverIntersectionToOld (A2 label words closed))
  let e := (coproductFinsupp (G × K)).symm ≪≫ labelledOverlapIso label words closed
  let s := e.hom
  let t := (integralHomology 1).map (TopCat.ofHom (graphCollapse label)) ≫
    (graphFinsuppIso (G × J)).inv
  have hf : (s ≫ d) ≫ t = M := by
    dsimp only [s, e, d, t, M, labelledHomologyMatrix, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc]
  let : Mono (s ≫ d) := mono_of_mono_fac hf
  have hd : e.inv ≫ (s ≫ d) = d := e.inv_hom_id_assoc d
  let : Mono d := hd ▸ mono_comp e.inv (s ≫ d)
  exact (isZero_kernel_of_mono d).of_iso
    (attachTwo_homologyTwoIsoKernel (A2 label words closed)
      (graph_higherHomology_isZero (graphAttaching label) 1 (by decide)))

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Attachment

open Function Metric Set Topology

noncomputable section

variable {X J : Type*} [TopologicalSpace X] {d : ℕ} (a : J → C(Boundary d, X))

/-- The part of the old space in U and the selected open cells. -/
def selectedCells (U : Set X) (select : J → Prop) : Set (Space a)
  | .inl x => x ∈ U
  | .inr p => select p.1

private theorem isClosedMap_boundaryIncl : IsClosedMap (boundaryIncl : Boundary d → Disk d) := by
  let : CompactSpace (Boundary d) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Fin d → ℝ) 1)
  exact (continuous_subtype_val.subtype_mk _ :
    Continuous (boundaryIncl : Boundary d → Disk d)).isClosedMap

theorem characteristic_mem_selectedCells (U : Set X) (select : J → Prop)
    (j : J) (hj : select j) (h : range (a j) ⊆ U) (p : Disk d) :
    characteristic a j p ∈ selectedCells a U select := by
  by_cases hp : p.val ∈ Interior d
  · let q : Interior d := ⟨p.val, hp⟩
    change characteristic a j (interiorIncl q) ∈ selectedCells a U select
    rw [characteristic_interior]
    exact hj
  · have hp' : p.val ∈ Boundary d := by
      rw [mem_ball] at hp
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp p.property) (not_lt.mp hp))
    let q : Boundary d := ⟨p.val, hp'⟩
    change characteristic a j (boundaryIncl q) ∈ selectedCells a U select
    rw [characteristic_boundary]
    exact h (mem_range_self q)

/-- A selection of cells with all attaching images in a closed subset of
the old space has closed union with that subset. -/
theorem isClosed_selectedCells (U : Set X) (hu : IsClosed U) (select : J → Prop)
    (h : ∀ j, select j → range (a j) ⊆ U) :
    IsClosed (selectedCells a U select) := by
  classical
  apply (isClosed_iff a _).mpr
  refine ⟨hu, fun j => ?_⟩
  by_cases hj : select j
  · have he : characteristic a j ⁻¹' selectedCells a U select = univ := by
      apply eq_univ_of_forall
      exact characteristic_mem_selectedCells a U select j hj (h j hj)
    rw [he]
    exact isClosed_univ
  · have he : characteristic a j ⁻¹' selectedCells a U select =
        boundaryIncl '' ((a j) ⁻¹' U) := by
      ext p
      constructor
      · intro ha
        have hp : p.val ∉ Interior d := fun hp => by
          let q : Interior d := ⟨p.val, hp⟩
          change characteristic a j (interiorIncl q) ∈ selectedCells a U select at ha
          rw [characteristic_interior] at ha
          exact hj ha
        have hp' : p.val ∈ Boundary d := by
          rw [mem_ball] at hp
          exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp p.property) (not_lt.mp hp))
        let q : Boundary d := ⟨p.val, hp'⟩
        refine ⟨q, ?_, rfl⟩
        change characteristic a j (boundaryIncl q) ∈ selectedCells a U select at ha
        rwa [characteristic_boundary] at ha
      · rintro ⟨q, hq, rfl⟩
        change characteristic a j (boundaryIncl q) ∈ selectedCells a U select
        rw [characteristic_boundary]
        exact hq
    rw [he]
    exact isClosedMap_boundaryIncl _ (hu.preimage (a j).continuous)

end
end OMA.Mo157395.Attachment

namespace OMA.Mo157395.Presentation

open Attachment ContinuousMap Function LiftedIncidence Metric Set Topology
open scoped unitInterval

noncomputable section

universe u v w

variable {G : Type u} {J K : Type (max u v)} [Group G]
  (label : J → G) (words : K → List (J × Bool))
  (closed : ∀ (a : G) (k : K), wordEndpoint label a (words k) = a)

private def graphStage (U : Set G) (edges : J → Prop) : Set (LabelledGraph label) :=
  selectedCells (graphAttaching label) (vertexLabel ⁻¹' U) (fun i => i.1 ∈ U ∧ edges i.2)

private theorem graphAttaching_range_subset (U : Set G) (i : G × J)
    (ha : i.1 ∈ U) (hb : i.1 * label i.2 ∈ U) :
    range (graphAttaching label i) ⊆ vertexLabel ⁻¹' U := by
  rintro _ ⟨p, rfl⟩
  change (if 0 < p.val 0 then i.1 * label i.2 else i.1) ∈ U
  split_ifs <;> assumption

private theorem isClosed_graphStage (U : Set G) (edges : J → Prop)
    (h : ∀ a j, edges j → (a * label j ∈ U ↔ a ∈ U)) :
    IsClosed (graphStage label U edges) :=
  isClosed_selectedCells _ _ (isClosed_discrete _) _
    (fun i hi => graphAttaching_range_subset label U i hi.1 ((h _ _ hi.2).mpr hi.1))

private theorem graphEdgePath_range_stage (U : Set G) (edges : J → Prop)
    (a : G) (j : J) (h₁ : a ∈ U) (h₂ : a * label j ∈ U) (hj : edges j) :
    range (graphEdgePath label a j) ⊆ graphStage label U edges := by
  rintro _ ⟨t, rfl⟩
  exact characteristic_mem_selectedCells _ _ _ (a, j) ⟨h₁, hj⟩
    (graphAttaching_range_subset label U (a, j) h₁ h₂) (intervalInDisk t)

private theorem graphReadWord_range_stage (U : Set G) (edges : J → Prop)
    (h : ∀ a j, edges j → (a * label j ∈ U ↔ a ∈ U))
    (a : G) (ha : a ∈ U) (w : List (J × Bool)) (hw : ∀ e ∈ w, edges e.1) :
    range (graphReadWord label a w) ⊆ graphStage label U edges := by
  induction w generalizing a with
  | nil => rintro _ ⟨t, rfl⟩; exact ha
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    have hj := hw (j, s) List.mem_cons_self
    have ht : ∀ e ∈ w, edges e.1 := fun e he => hw e (List.mem_cons_of_mem _ he)
    cases s
    · have hb : a * (label j)⁻¹ ∈ U := (h _ j hj).mp (by rwa [inv_mul_cancel_right])
      simp only [graphReadWord]
      apply range_trans_subset _ _ _ (ih _ hb ht)
      rintro _ ⟨t, rfl⟩
      exact graphEdgePath_range_stage label U edges _ j hb
        (by rwa [inv_mul_cancel_right]) hj (mem_range_self (σ t))
    · have hb := (h a j hj).mpr ha
      simp only [graphReadWord]
      exact range_trans_subset _ _ (graphEdgePath_range_stage label U edges a j ha hb hj) (ih _ hb ht)

private def presentationStage (U : Set G) (edges : J → Prop) (disks : K → Prop) :
    Set (LabelledPresentation label words closed) :=
  selectedCells (labelledAttaching label words closed) (graphStage label U edges)
    (fun i => i.1 ∈ U ∧ disks i.2)

private theorem isClosed_presentationStage (U : Set G) (edges : J → Prop) (disks : K → Prop)
    (he : ∀ a j, edges j → (a * label j ∈ U ↔ a ∈ U))
    (hd : ∀ k, disks k → ∀ e ∈ words k, edges e.1) :
    IsClosed (presentationStage label words closed U edges disks) := by
  apply isClosed_selectedCells _ _ (isClosed_graphStage label U edges he)
  rintro i ⟨hi, hk⟩ _ ⟨t, rfl⟩
  have h := range_aroundCircle (liftedLoop label words closed i) (mem_range_self (squareParameter t))
  obtain ⟨s, hs⟩ := h
  exact graphReadWord_range_stage label U edges he i.1 hi (words i.2) (hd _ hk) ⟨s, hs⟩

/-- The group coordinate of the starting vertex of a labelled cell. -/
private def presentationCoordinate : LabelledPresentation label words closed → G
  | .inl (.inl v) => vertexLabel v
  | .inl (.inr p) => p.1.1
  | .inr p => p.1.1

private theorem presentationCoordinate_smul (g : G) (x : LabelledPresentation label words closed) :
    presentationCoordinate label words closed (g • x) = g * presentationCoordinate label words closed x := by
  rcases x with (v | ⟨⟨a, j⟩, p⟩) | ⟨⟨a, k⟩, p⟩ <;> rfl

private def presentationBody {J' K' : Type w} (words' : K' → List (J' × Bool))
    (edges : J' → Prop) (disks : K' → Prop) :
    Set (PresentationSpace words') :=
  selectedCells (relatorAttaching words') (selectedCells (roseAttaching J') univ edges) disks

private theorem presentationStage_eq (U : Set G) (edges : J → Prop) (disks : K → Prop) :
    presentationStage label words closed U edges disks =
      (presentationCoordinate label words closed ⁻¹' U) ∩
        (labelledProjection label words closed ⁻¹' presentationBody words edges disks) := by
  ext x
  rcases x with (v | ⟨⟨a, j⟩, p⟩) | ⟨⟨a, k⟩, p⟩
  · change vertexLabel v ∈ U ↔ vertexLabel v ∈ U ∧ True
    simp
  · rfl
  · rfl

private def presentationSection : PresentationSpace words → LabelledPresentation label words closed
  | .inl (.inl _) => .inl (.inl (vertex 1))
  | .inl (.inr ⟨j, p⟩) => .inl (.inr ⟨(1, j), p⟩)
  | .inr ⟨k, p⟩ => .inr ⟨(1, k), p⟩

private theorem labelledProjection_presentationSection (x : PresentationSpace words) :
    labelledProjection label words closed (presentationSection label words closed x) = x := by
  rcases x with (v | ⟨j, p⟩) | ⟨k, p⟩ <;> rfl

private theorem presentationCoordinate_presentationSection (x : PresentationSpace words) :
    presentationCoordinate label words closed (presentationSection label words closed x) = 1 := by
  rcases x with (v | ⟨j, p⟩) | ⟨k, p⟩ <;> rfl

/-- A map from a path-connected space with perfect fundamental group lifts
once its range lies in a stage whose edge labels belong to a free subgroup. -/
theorem labelledProjection_lift_of_range_body
    {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(Y, PresentationSpace words)) (y : Y) [Group.IsPerfect (FundamentalGroup Y y)]
    (H : Subgroup G) [IsFreeGroup H] (edges : J → Prop) (disks : K → Prop)
    (he : ∀ j, edges j → label j ∈ H)
    (hd : ∀ k, disks k → ∀ e ∈ words k, edges e.1)
    (hf : range f ⊆ presentationBody words edges disks) :
    ∃ F : C(Y, LabelledPresentation label words closed),
      (labelledProjection label words closed).comp F = f := by
  let p := labelledProjection label words closed
  let hc := labelledProjection_cover label words closed
  let cov := hc.isCoveringMap
  let e₀ := presentationSection label words closed (f y)
  have he₀ : p e₀ = f y := labelledProjection_presentationSection label words closed _
  let e : p ⁻¹' {f y} := ⟨e₀, he₀⟩
  let coord := presentationCoordinate label words closed
  have he1 : coord e₀ = 1 := presentationCoordinate_presentationSection label words closed _
  let U := presentationStage label words closed (H : Set G) edges disks
  let V := presentationStage label words closed (H : Set G)ᶜ edges disks
  have hpreserve (a : G) (j : J) (hj : edges j) : a * label j ∈ H ↔ a ∈ H := by
    constructor
    · intro h
      simpa using H.mul_mem h (H.inv_mem (he j hj))
    · exact fun h => H.mul_mem h (he j hj)
  have hU : IsClosed U := isClosed_presentationStage label words closed _ _ _ hpreserve hd
  have hV : IsClosed V := isClosed_presentationStage label words closed _ _ _
    (fun a j hj => not_congr (hpreserve a j hj)) hd
  have hU' : U = (coord ⁻¹' (H : Set G)) ∩ (p ⁻¹' presentationBody words edges disks) :=
    presentationStage_eq label words closed _ _ _
  have hV' : V = (coord ⁻¹' (H : Set G)ᶜ) ∩ (p ⁻¹' presentationBody words edges disks) :=
    presentationStage_eq label words closed _ _ _
  have hDisj : U ∩ V = ∅ := by
    rw [hU', hV']
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => hx.2.1 hx.1.1
  have hUnion : p ⁻¹' presentationBody words edges disks ⊆ U ∪ V := by
    intro x hx
    by_cases h : coord x ∈ H
    · exact Or.inl (hU'.symm ▸ ⟨h, hx⟩)
    · exact Or.inr (hV'.symm ▸ ⟨h, hx⟩)
  have hStart : e₀ ∈ U := hU'.symm ▸ ⟨by simp [he1], by
    rw [mem_preimage, he₀]; exact hf (mem_range_self y)⟩
  let m := hc.fundamentalGroupToMulOpposite e
  let g := FundamentalGroup.map f y
  let opInv := (MulEquiv.inv' G).symm
  let φ := opInv.toMonoidHom.comp (m.comp g)
  have hMon (q : FundamentalGroup Y y) : coord (cov.monodromy (g q) e).val ∈ H := by
    obtain ⟨q⟩ := q
    let c := q.map f.continuous
    let P := cov.liftPath c e₀ (c.source.trans he₀.symm)
    have hp : p ∘ P = c := cov.liftPath_lifts _ _ _
    have hP₀ : P 0 = e₀ := cov.liftPath_zero _ _ _
    have hR : range P ⊆ U ∪ V := by
      rintro _ ⟨t, rfl⟩
      apply hUnion
      change p (P t) ∈ presentationBody words edges disks
      rw [show p (P t) = c t from congr_fun hp t]
      exact hf ⟨q t, rfl⟩
    have hEmpty : range P ∩ (U ∩ V) = ∅ := by rw [hDisj, inter_empty]
    have hConn := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_range P.continuous) U V hU hV hR hEmpty
    have hAll : range P ⊆ U := hConn.resolve_right fun h => by
      have hEnd := h (mem_range_self (0 : I))
      rw [hP₀, hV'] at hEnd
      exact hEnd.1 (hU' ▸ hStart).1
    have hEnd : P 1 ∈ U := hAll (mem_range_self _)
    rw [hU'] at hEnd
    exact hEnd.1
  have hφ (q : FundamentalGroup Y y) : φ q ∈ H := by
    have hEq := congrArg coord (hc.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := g q))
    change coord ((m (g q)).unop • e₀) = coord (cov.monodromy (g q) e).val at hEq
    have hS : coord ((m (g q)).unop • e₀) = (m (g q)).unop * coord e₀ :=
      presentationCoordinate_smul label words closed _ _
    rw [hS, he1, mul_one] at hEq
    change ((m (g q)).unop)⁻¹ ∈ H
    rw [hEq]
    exact H.inv_mem (hMon q)
  let φ' := φ.codRestrict H hφ
  have hTrivial := perfect_to_free_eq_one φ'
  have hM (q : FundamentalGroup Y y) : m (g q) = 1 := by
    apply opInv.injective
    rw [map_one]
    exact congrArg Subtype.val (DFunLike.congr_fun hTrivial q)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le (f := f) he₀ (by
    rintro _ ⟨q, rfl⟩
    rw [← hc.ker_monodromyPerm e, ← hc.ker_fundamentalGroupToMulOpposite e]
    exact hM q)
  exact ⟨F, ContinuousMap.ext (congr_fun hF)⟩

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395

open Metric Set Topology

universe u v

noncomputable section

private abbrev CellIndex (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ n : ℕ, RelCWComplex.cell (univ : Set X) n

private abbrev CellDisk {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (i : CellIndex X) := closedBall (0 : Fin i.1 → ℝ) 1

private def characteristicMap (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :
    (Σ i : CellIndex X, CellDisk i) → X :=
  fun p => RelCWComplex.map p.1.1 p.1.2 p.2

private theorem continuous_characteristicMap (X : Type u) [TopologicalSpace X]
    [CWComplex (univ : Set X)] : Continuous (characteristicMap X) := by
  refine continuous_sigma_iff.mpr fun i => ?_
  exact (RelCWComplex.continuousOn i.1 i.2).domRestrict

private theorem surjective_characteristicMap (X : Type u) [TopologicalSpace X]
    [CWComplex (univ : Set X)] : Function.Surjective (characteristicMap X) := by
  intro x
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell (univ : Set X) n, CWComplex.closedCell n j := by
    rw [CWComplex.union]
    exact mem_univ x
  obtain ⟨n, j, t, ht, rfl⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨⟨n, j⟩, ⟨t, ht⟩⟩, rfl⟩

private theorem isQuotientMap_characteristicMap (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : IsQuotientMap (characteristicMap X) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨surjective_characteristicMap X, fun A => ⟨?_, ?_⟩⟩
  · exact fun h => h.preimage (continuous_characteristicMap X)
  · intro h
    apply (CWComplex.closed univ A (subset_univ _)).mpr
    intro n i
    let f : CellDisk (⟨n, i⟩ : CellIndex X) → X := fun t => RelCWComplex.map n i t
    have hf : Continuous f := (RelCWComplex.continuousOn n i).domRestrict
    have hpre : IsClosed (f ⁻¹' A) := (isClosed_sigma_iff.mp h) ⟨n, i⟩
    have hcompact : CompactSpace (CellDisk (⟨n, i⟩ : CellIndex X)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hEq : f '' (f ⁻¹' A) = A ∩ CWComplex.closedCell n i := by
      rw [image_preimage_eq_inter_range]
      congr 1
      ext x
      exact ⟨fun ⟨⟨t, ht⟩, htx⟩ => ⟨t, ht, htx⟩,
        fun ⟨t, ht, htx⟩ => ⟨⟨t, ht⟩, htx⟩⟩
    rw [← hEq]
    exact (hpre.isCompact.image hf).isClosed

/-- The characteristic disks present a Hausdorff CW complex as a quotient
of a disjoint union of locally path-connected spaces. -/
theorem locallyPathConnectedSpace_of_cw {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : LocallyPathConnectedSpace X := by
  have (i : CellIndex X) : LocallyPathConnectedSpace (CellDisk i) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  exact (isQuotientMap_characteristicMap X).locallyPathConnectedSpace

/-- A finite CW complex is compact. -/
theorem compactSpace_of_finite_cw {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (h : RelCWComplex.Finite (D := ∅) (univ : Set X)) : CompactSpace X := by
  have : Finite (CellIndex X) := (RelCWComplex.finite_iff_finite_cells (D := ∅)).mp h
  have hCover : (⋃ i : CellIndex X, CWComplex.closedCell i.1 i.2) = (univ : Set X) := by
    calc
      _ = ⋃ n, ⋃ i : RelCWComplex.cell (univ : Set X) n, CWComplex.closedCell n i := by
        ext x
        simp only [mem_iUnion, Sigma.exists]
      _ = _ := CWComplex.union
  refine ⟨hCover ▸ isCompact_iUnion fun i => ?_⟩
  exact CWComplex.isCompact_closedCell (n := i.1) (i := i.2)

/-- Finite CW complexes can be represented in the universe of their
characteristic disks, independently of the original carrier universe. -/
theorem small_of_finite_cw {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (h : RelCWComplex.Finite (D := ∅) (univ : Set X)) : Small.{0} X := by
  classical
  have : Finite (CellIndex X) := (RelCWComplex.finite_iff_finite_cells (D := ∅)).mp h
  let : Fintype (CellIndex X) := Fintype.ofFinite _
  have : Small.{0} (CellIndex X) :=
    small_of_injective (Fintype.equivFin (CellIndex X)).injective
  exact small_of_surjective (surjective_characteristicMap X)

private def OpenCell {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (i : CellIndex X) : Set X := CWComplex.openCell i.1 i.2

private theorem closedCell_subset_finite_openCells {X : Type u} [TopologicalSpace X]
    [CWComplex (univ : Set X)] (i : CellIndex X) :
    ∃ F : Finset (CellIndex X), CWComplex.closedCell i.1 i.2 ⊆ ⋃ j ∈ F, OpenCell j := by
  classical
  obtain ⟨n, i⟩ := i
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
  refine ⟨insert ⟨n, i⟩ ((Finset.range n).sigma I), ?_⟩
  rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell]
  intro x hx
  rcases hx with hx | hx
  · have h := hI hx
    simp only [mem_iUnion] at h
    obtain ⟨m, hm, j, hj, hxj⟩ := h
    exact mem_iUnion₂.mpr ⟨⟨m, j⟩,
      Finset.mem_insert_of_mem (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm, hj⟩), hxj⟩
  · exact mem_iUnion₂.mpr ⟨⟨n, i⟩, Finset.mem_insert_self .., hx⟩

/-- A compact subset of a Hausdorff CW complex meets finitely many open
cells. A selection of one point per cell is closed and discrete. -/
theorem finite_openCells_meeting_compact {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {K : Set X} (hK : IsCompact K) :
    {i : CellIndex X | (K ∩ OpenCell i).Nonempty}.Finite := by
  classical
  let J : Set (CellIndex X) := {i | (K ∩ OpenCell i).Nonempty}
  have hex (i : J) : ∃ x, x ∈ K ∧ x ∈ OpenCell i.val := i.property
  choose p hpK hpCell using hex
  have uniqueCell {i j : CellIndex X} {x : X} (hi : x ∈ OpenCell i) (hj : x ∈ OpenCell j) :
      i = j := by
    by_contra h
    exact Set.disjoint_left.mp
      (RelCWComplex.disjoint_openCell_of_ne h) hi hj
  have hp_inj : Function.Injective p := by
    intro i j he
    exact Subtype.ext (uniqueCell (hpCell i) (he ▸ hpCell j))
  have hClosed (T : Set X) (hT : T ⊆ range p) : IsClosed T := by
    apply (CWComplex.closed univ T (subset_univ _)).mpr
    intro n i
    obtain ⟨F, hF⟩ := closedCell_subset_finite_openCells (⟨n, i⟩ : CellIndex X)
    apply Set.Finite.isClosed
    have hfinite : ((Subtype.val : J → CellIndex X) ⁻¹' (↑F : Set (CellIndex X))).Finite :=
      F.finite_toSet.preimage Subtype.val_injective.injOn
    apply (hfinite.image p).subset
    rintro x ⟨hx, hxc⟩
    obtain ⟨j, rfl⟩ := hT hx
    obtain ⟨k, hk, hp⟩ := mem_iUnion₂.mp (hF hxc)
    have he := uniqueCell hp (hpCell j)
    exact ⟨j, by change j.val ∈ F; rwa [← he], rfl⟩
  have hDisc : IsDiscrete (range p) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro T hT
    exact ⟨T, hClosed T hT, inter_eq_left.mpr hT⟩
  have hCompact := hK.of_isClosed_subset (hClosed (range p) Subset.rfl) (by
    rintro _ ⟨j, rfl⟩
    exact hpK j)
  have : Finite (range p) := hCompact.finite hDisc
  have : Finite J := Finite.of_injective (fun j => (⟨p j, mem_range_self j⟩ : range p))
    (fun _ _ h => hp_inj (congrArg Subtype.val h))
  exact Set.toFinite J

/-- The union of the open cells whose assigned rank is at most `n`. -/
def rankedCells {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (rank : CellIndex X → ℕ) (n : ℕ) : Set X := ⋃ i, ⋃ _ : rank i ≤ n, OpenCell i

/-- Each compact subset is contained in a stage of any ranking of the cells. -/
theorem compact_subset_rankedCells {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {K : Set X} (hK : IsCompact K) (rank : CellIndex X → ℕ) :
    ∃ n, K ⊆ rankedCells rank n := by
  obtain ⟨n, hn⟩ := ((finite_openCells_meeting_compact hK).image rank).bddAbove
  refine ⟨n, fun x hx => ?_⟩
  have hCover : x ∈ ⋃ n, ⋃ i : RelCWComplex.cell (univ : Set X) n, CWComplex.openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨m, i, hi⟩ := mem_iUnion₂.mp hCover
  let c : CellIndex X := ⟨m, i⟩
  have hc : rank c ≤ n := hn ⟨c, ⟨x, hx, hi⟩, rfl⟩
  exact mem_iUnion₂.mpr ⟨c, hc, hi⟩

/-- Each map out of a compact space has image in a single stage of an
increasing open exhaustion of its target. -/
theorem range_subset_open_exhaustion {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {f : Y → X} (hf : Continuous f)
    (U : ℕ → Set X) (hopen : ∀ n, IsOpen (U n)) (hmono : Monotone U)
    (hcover : ⋃ n, U n = univ) : ∃ n, range f ⊆ U n := by
  have hsub : range f ⊆ ⋃ n, U n := by rw [hcover]; exact subset_univ _
  obtain ⟨s, hs⟩ := (isCompact_range hf).elim_finite_subcover U hopen hsub
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs hx)
  exact hmono (Finset.le_sup hi) hix

end

end OMA.Mo157395

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
open scoped DirectSum
open OMA.S_mo_157395

universe u

private noncomputable def coefficients : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} ℤ)

/-- A direct sum of finite modules is finite when all but finitely many
summands are zero. -/
private theorem moduleFinite_directSum_of_finite_support {ι R : Type*} [Ring R]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Finset ι)
    (hs : ∀ i ∈ s, Module.Finite R (M i)) (h : ∀ i ∉ s, Subsingleton (M i)) :
    Module.Finite R (⨁ i, M i) := by
  classical
  let N : s → Type _ := fun i => M i
  have (i : s) : Module.Finite R (N i) := hs i i.property
  have : Module.Finite R (⨁ i : s, N i) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype R s N).symm
  let f : (⨁ i : s, N i) →ₗ[R] (⨁ i, M i) :=
    DirectSum.toModule R s _ fun i => DirectSum.lof R ι M i
  apply Module.Finite.of_surjective f
  intro v
  refine DirectSum.induction_on v ⟨0, map_zero f⟩ ?_ ?_
  · intro i x
    by_cases hi : i ∈ s
    · refine ⟨DirectSum.lof R s N ⟨i, hi⟩ x, ?_⟩
      simpa only [f, DirectSum.toModule_lof] using DirectSum.lof_eq_of R ι M i x
    · have : x = 0 := (h i hi).elim x 0
      exact ⟨0, by simp [this]⟩
  · rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [map_add, ha, hb]⟩

/-- An isomorphism in integral degree-zero homology to a path-connected space
forces the domain to be path-connected as well. -/
theorem pathConnected_of_integralHomologyZero_iso {Y X : TopCat.{u}} [PathConnectedSpace X]
    (f : Y ⟶ X) [hf : IsIso ((integralHomology 0).map f)] : PathConnectedSpace Y := by
  classical
  let R : ModuleCat.{u} ℤ := coefficients
  let eF := @asIso (ModuleCat.{u} ℤ) _ _ _ ((integralHomology 0).map f) hf
  have hε : IsIso (X.singularHomology₀ε R) := by infer_instance
  let eX := @asIso (ModuleCat.{u} ℤ) _ _ _ (X.singularHomology₀ε R) hε
  let E : ModuleCat.of ℤ (⨁ i : ZerothHomotopy Y, R) ≅ R :=
    (Y.singularHomology₀Iso R ≪≫ ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy Y => R)).symm
      ≪≫ eF ≪≫ eX
  have hR : Module.rank ℤ R = 1 := by change Module.rank ℤ (ULift.{u} ℤ) = 1; simp
  have : Module.Free ℤ R := by
    change Module.Free ℤ (ULift.{u} ℤ)
    exact Module.Free.of_equiv (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm
  let : Module ℤ (⨁ i : ZerothHomotopy Y, R) := DirectSum.instModule
  let e : (⨁ i : ZerothHomotopy Y, R) ≃ₗ[ℤ] R :=
    E.toLinearEquiv.toAddEquiv.toIntLinearEquiv
  have hr := e.rank_eq
  have hcard : Cardinal.mk (ZerothHomotopy Y) = 1 := by
    rw [rank_directSum ℤ (fun _ : ZerothHomotopy Y => (R : Type u))] at hr
    simpa only [hR, Cardinal.sum_const', mul_one, Cardinal.lift_id] using hr
  have hu := Cardinal.eq_one_iff_unique.mp hcard
  exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨hu.2, hu.1⟩

/-- A candidate refutes the target if maps from the required finite domains
induce zero in degree two. -/
theorem disproof_of_homology_sphere_of_homologyMap_zero
    (X : TopCat.{u}) [T2Space X] [PathConnectedSpace X] [CWComplex (Set.univ : Set X)]
    (hfinite : Module.Finite ℤ (⨁ n : ℕ, (integralHomology n).obj X))
    (hzero₁ : IsZero ((integralHomology 1).obj X))
    (hnonzero₂ : ¬ IsZero ((integralHomology 2).obj X))
    (hMap : ∀ (Y : TopCat.{u}) [T2Space Y] [CWComplex (Set.univ : Set Y)]
      [PathConnectedSpace Y], RelCWComplex.Finite (D := ∅) (Set.univ : Set Y) →
        IsZero ((integralHomology 1).obj Y) →
          ∀ f : Y ⟶ X, (integralHomology 2).map f = 0) :
    ¬ (type_of% @OMA.S_mo_157395.main.{u}) := by
  intro h
  obtain ⟨Y, hT, cw, hfin, f, hiso⟩ := h X hfinite
  let : T2Space Y := hT
  let : CWComplex (Set.univ : Set Y) := cw
  have : IsIso ((integralHomology 0).map f) := hiso 0
  have : PathConnectedSpace Y := pathConnected_of_integralHomologyZero_iso f
  have : IsIso ((integralHomology 1).map f) := hiso 1
  have hz := hMap Y hfin (hzero₁.of_iso (asIso ((integralHomology 1).map f))) f
  have : IsIso ((integralHomology 2).map f) := hiso 2
  apply hnonzero₂
  apply (IsZero.iff_id_eq_zero _).mpr
  let g := inv ((integralHomology 2).map f)
  calc
    _ = g ≫ (integralHomology 2).map f := (IsIso.inv_hom_id _).symm
    _ = g ≫ 0 := congrArg (fun m => g ≫ m) hz
    _ = 0 := comp_zero

theorem disproof_of_integral_homology_sphere_of_homologyMap_zero
    (X : TopCat.{u}) [T2Space X] [PathConnectedSpace X] [CWComplex (Set.univ : Set X)]
    (h₂ : (integralHomology 2).obj X ≅ coefficients)
    (hzero : ∀ n : ℕ, n ≠ 0 → n ≠ 2 → IsZero ((integralHomology n).obj X))
    (hMap : ∀ (Y : TopCat.{u}) [T2Space Y] [CWComplex (Set.univ : Set Y)]
      [PathConnectedSpace Y], RelCWComplex.Finite (D := ∅) (Set.univ : Set Y) →
        IsZero ((integralHomology 1).obj Y) →
          ∀ f : Y ⟶ X, (integralHomology 2).map f = 0) :
    ¬ (type_of% @OMA.S_mo_157395.main.{u}) := by
  have hε : IsIso (X.singularHomology₀ε coefficients) := by infer_instance
  let h₀ : (integralHomology 0).obj X ≅ coefficients :=
    @asIso (ModuleCat.{u} ℤ) _ _ _ (X.singularHomology₀ε coefficients) hε
  have : Module.Finite ℤ coefficients := by
    change Module.Finite ℤ (ULift.{u} ℤ)
    exact Module.Finite.equiv (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm
  refine disproof_of_homology_sphere_of_homologyMap_zero X ?_ (hzero 1 (by decide) (by decide)) ?_ hMap
  · let M (n : ℕ) : Type u := (integralHomology n).obj X
    change Module.Finite ℤ (⨁ n, M n)
    let m : Module ℤ (⨁ n, M n) := DirectSum.instModule
    have hm : m = AddCommGroup.toIntModule (⨁ n, M n) := Subsingleton.elim _ _
    have hf : @Module.Finite ℤ (⨁ n, M n) _ _ m :=
      moduleFinite_directSum_of_finite_support (R := ℤ) M {0, 2} (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · exact Module.Finite.equiv h₀.toLinearEquiv.symm
        · exact Module.Finite.equiv h₂.toLinearEquiv.symm) (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact ModuleCat.isZero_iff_subsingleton.mp (hzero n hn.1 hn.2))
    exact Eq.mp (congrArg (fun i => @Module.Finite ℤ (⨁ n, M n) _ _ i) hm) hf
  · intro hz
    have hh : Subsingleton coefficients := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso h₂.symm)
    change Subsingleton (ULift.{u} ℤ) at hh
    have h : (0 : ULift.{u} ℤ) = 1 := hh.elim 0 1
    exact zero_ne_one (congrArg ULift.down h)

end OMA.Mo157395

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open OMA.S_mo_157395

universe u

/-- Every compact subset of the presentation model fits inside one telescope stage. -/
theorem presentation_compact_subset_stage {K : Set Presentation.CounterexampleSpace.{u}} (hK : IsCompact K) :
    ∃ n, K ⊆ rankedCells Presentation.presentationStageRank n :=
  compact_subset_rankedCells hK Presentation.presentationStageRank

end OMA.Mo157395

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory CategoryTheory.Limits ContinuousMap Function LiftedIncidence Metric OMA.S_mo_157395 Set Topology

noncomputable section

private abbrev CounterexampleCover :=
  LabelledPresentation coverLabel.{0} liftedRelationWord.{0} coverWord_endpoint

private def counterexampleProjection : C(CounterexampleCover, CounterexampleSpace.{0}) :=
  labelledProjection coverLabel liftedRelationWord coverWord_endpoint

private theorem counterexampleCover_homologyTwo_isZero :
    IsZero ((integralHomology 2).obj (TopCat.of CounterexampleCover)) :=
  labelledPresentation_homologyTwo_isZero _ _ _ counterexampleCoverMatrix_injective

private def edgeAtStage (n : ℕ) (j : ULift.{0} Generator) : Prop := j.down.2.1 ≤ n

private def diskAtStage (n : ℕ) (k : ULift.{0} (Generator ⊕ Unit)) : Prop :=
  match k.down with
  | .inl g => g.2.1 + 1 ≤ n
  | .inr _ => True

private theorem rankBody_subset (n : ℕ) :
    rankedCells presentationStageRank n ⊆
      presentationBody liftedRelationWord.{0} (edgeAtStage n) (diskAtStage n) := by
  intro x hx
  obtain ⟨⟨m, c⟩, hm, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨v, hv, rfl⟩ := hx
  change MixedCell (Rose (ULift.{0} Generator)) (ULift.{0} (Generator ⊕ Unit)) 2 m at c
  rcases c with c | ⟨k, rfl⟩
  · change MixedCell PUnit (ULift.{0} Generator) 1 m at c
    rcases c with c | ⟨j, rfl⟩
    · change True
      trivial
    · change old (relatorAttaching liftedRelationWord.{0})
        (fullCharacteristic (roseAttaching (ULift.{0} Generator)) j v) ∈ _
      rw [fullCharacteristic_interior _ _ ⟨v, hv⟩]
      exact hm
  · change fullCharacteristic (relatorAttaching liftedRelationWord.{0}) k v ∈ _
    rw [fullCharacteristic_interior _ _ ⟨v, hv⟩]
    rcases k with ⟨g | ⟨⟩⟩
    · exact hm
    · trivial

private theorem disk_edges_atStage (n : ℕ) (k : ULift.{0} (Generator ⊕ Unit))
    (hk : diskAtStage n k) (e : ULift.{0} Generator × Bool)
    (he : e ∈ liftedRelationWord.{0} k) : edgeAtStage n e.1 := by
  obtain ⟨g | ⟨⟩⟩ := k
  · rcases g with ⟨s, m, i⟩
    change m + 1 ≤ n at hk
    simp only [liftedRelationWord, relationWord, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_trans (by simp) hk
  · simp only [liftedRelationWord, relationWord, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact Nat.zero_le n

private theorem counterexample_lifts
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (f : C(Y, CounterexampleSpace.{0})) (y : Y)
    [Group.IsPerfect (FundamentalGroup Y y)] :
    ∃ F : C(Y, CounterexampleCover), counterexampleProjection.comp F = f := by
  obtain ⟨n, hn⟩ := presentation_compact_subset_stage (isCompact_range f.continuous)
  let H := (stage n).range
  have : IsFreeGroup H :=
    IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (stage n).rangeRestrict
      ⟨fun _ _ h => stage_injective n (congrArg Subtype.val h), (stage n).rangeRestrict_surjective⟩)
  exact labelledProjection_lift_of_range_body _ _ _ f y H (edgeAtStage n) (diskAtStage n)
    (fun g hg => generatorLabel_mem_stage g.down hg) (disk_edges_atStage n)
    (hn.trans (rankBody_subset n))

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395.Presentation

open Attachment ContinuousMap Function Topology
open scoped unitInterval

noncomputable section

universe u v

private theorem roseMap_readWord_apply {J : Type u} {L : Type v} (f : J → L)
    (w : List (J × Bool)) (t : I) :
    roseMap f (readWord w t) = readWord (w.map fun p => (f p.1, p.2)) t := by
  induction w generalizing t with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j, s⟩ := e
    cases s <;> simp only [List.map_cons, readWord, Bool.false_eq_true, if_false, if_true,
      Path.trans_apply]
    all_goals split_ifs <;> simp [Path.symm_apply, ih]

private def reindexPresentation {J K : Type u} {L M : Type v}
    (w : K → List (J × Bool)) (z : M → List (L × Bool))
    (f : J → L) (g : K → M) (h : ∀ k, (w k).map (fun e => (f e.1, e.2)) = z (g k)) :
    C(PresentationSpace w, PresentationSpace z) :=
  attachmentMap (relatorAttaching w) (relatorAttaching z) (roseMap f) g (fun k => by
    apply ContinuousMap.ext
    intro p
    change roseMap f (aroundCircle (readWord (w k)) (squareParameter p)) =
      aroundCircle (readWord (z (g k))) (squareParameter p)
    rw [← h k]
    exact aroundCircle_comp_apply (readWord (w k)) (readWord ((w k).map fun e => (f e.1, e.2)))
      (roseMap f) (roseMap_readWord_apply f (w k)) (squareParameter p))

/-- Reindexing the cells by equivalences preserves the presentation space. -/
private def presentationHomeomorph {J K : Type u} {L M : Type v}
    (w : K → List (J × Bool)) (z : M → List (L × Bool))
    (f : J ≃ L) (g : K ≃ M)
    (h : ∀ k, (w k).map (fun e => (f e.1, e.2)) = z (g k)) :
    PresentationSpace w ≃ₜ PresentationSpace z := by
  have hs (m : M) : (z m).map (fun e => (f.symm e.1, e.2)) = w (g.symm m) := by
    rw [← g.apply_symm_apply m, ← h, List.map_map]
    rw [show (fun e : L × Bool => (f.symm e.1, e.2)) ∘
      (fun e : J × Bool => (f e.1, e.2)) = id from by funext p; simp, List.map_id]
    simp
  let forward :=  reindexPresentation w z f g h
  let inv := reindexPresentation z w f.symm g.symm hs
  refine { toFun := forward
           invFun := inv
           left_inv := ?_
           right_inv := ?_
           continuous_toFun := forward.continuous
           continuous_invFun := inv.continuous }
  · intro x
    rcases x with (p | ⟨j, p⟩) | ⟨k, p⟩
    · exact congrArg (old (relatorAttaching w) ∘ old (roseAttaching J)) (Subsingleton.elim _ _)
    · change old (relatorAttaching w) (inside (roseAttaching J) ⟨f.symm (f j), p⟩) = _
      rw [f.symm_apply_apply]
      rfl
    · change inside (relatorAttaching w) ⟨g.symm (g k), p⟩ = _
      rw [g.symm_apply_apply]
      rfl
  · intro x
    rcases x with (p | ⟨j, p⟩) | ⟨k, p⟩
    · exact congrArg (old (relatorAttaching z) ∘ old (roseAttaching L)) (Subsingleton.elim _ _)
    · change old (relatorAttaching z) (inside (roseAttaching L) ⟨f (f.symm j), p⟩) = _
      rw [f.apply_symm_apply]
      rfl
    · change inside (relatorAttaching z) ⟨g (g.symm k), p⟩ = _
      rw [g.apply_symm_apply]
      rfl

/-- The presentation model is independent of the universe of its indices. -/
def counterexampleHomeomorphSmall : CounterexampleSpace.{u} ≃ₜ CounterexampleSpace.{0} :=
  presentationHomeomorph liftedRelationWord.{u} liftedRelationWord.{0}
    (Equiv.ulift.trans Equiv.ulift.symm) (Equiv.ulift.trans Equiv.ulift.symm)
    (fun k => by
      simp only [liftedRelationWord, List.map_map]
      rfl)

end
end OMA.Mo157395.Presentation

namespace OMA.Mo157395

open AlgebraicTopology CategoryTheory CategoryTheory.Limits OMA.S_mo_157395
open scoped Simplicial

universe u

noncomputable section

private abbrev ICoef := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev universeChains (X : TopCat.{u}) :=
  (TopCat.toSSet.obj X).chainComplex ICoef

private def integralChainCoordinates (X : TopCat.{u}) (n : ℕ) :
    (universeChains X).X n ≅
      ModuleCat.of ℤ ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ULift.{u} ℤ) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ICoef n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) ((TopCat.toSSet.obj X) _⦋n⦌))

private theorem integralChainCoordinates_ι (X : TopCat.{u}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (integralChainCoordinates X n).hom =
      ModuleCat.ofHom (Finsupp.lsingle s (R := ℤ) (M := ULift.{u} ℤ)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ICoef n) _ ⟨s⟩

private def simplexEquiv {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ) :
    (TopCat.toSSet.obj Y) _⦋n⦌ ≃ (TopCat.toSSet.obj X) _⦋n⦌ :=
  (Y.toSSetObjEquiv _).trans (((Homeomorph.refl _).continuousMapCongr e.symm).trans
    (X.toSSetObjEquiv _).symm)

private theorem simplexEquiv_face {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ)
    (i : Fin (n + 2)) (s : (TopCat.toSSet.obj Y) _⦋n+1⦌) :
    simplexEquiv e n ((TopCat.toSSet.obj Y).δ i s) =
      (TopCat.toSSet.obj X).δ i (simplexEquiv e (n + 1) s) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [TopCat.toSSetObjEquiv_δ_apply]
  have h (m : ℕ) (r : (TopCat.toSSet.obj Y) _⦋m⦌) (p) :
      X.toSSetObjEquiv _ (simplexEquiv e m r) p = e.symm (Y.toSSetObjEquiv _ r p) := by
    simp [simplexEquiv, Homeomorph.continuousMapCongr]
  rw [h, h, TopCat.toSSetObjEquiv_δ_apply]

private abbrev moduleLift := ModuleCat.uliftFunctor.{u, 0} ℤ

private def coefficientDown : ULift.{u} ℤ ≃ₗ[ℤ] ULift.{0} ℤ :=
  ULift.moduleEquiv.trans ULift.moduleEquiv.symm

private def coefficientIso : ICoef.{u} ≅ moduleLift.{u}.obj ICoef.{0} :=
  (coefficientDown.trans ULift.moduleEquiv.symm).toModuleIso

private def chainCoordinatesUniverseIso {X : TopCat.{0}} {Y : TopCat.{u}}
    (e : X ≃ₜ Y) (n : ℕ) :
    ModuleCat.of ℤ ((TopCat.toSSet.obj Y) _⦋n⦌ →₀ ULift.{u} ℤ) ≅
      moduleLift.{u}.obj (ModuleCat.of ℤ ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ULift.{0} ℤ)) :=
  ((Finsupp.domLCongr (simplexEquiv e n)).trans
    ((Finsupp.mapRange.linearEquiv coefficientDown).trans ULift.moduleEquiv.symm)).toModuleIso

private def chainDegreeUniverseIso {X : TopCat.{0}} {Y : TopCat.{u}}
    (e : X ≃ₜ Y) (n : ℕ) :
    (universeChains Y).X n ≅ moduleLift.{u}.obj ((universeChains X).X n) :=
  integralChainCoordinates Y n ≪≫ chainCoordinatesUniverseIso e n ≪≫
    (moduleLift.{u}.mapIso (integralChainCoordinates X n)).symm

private theorem chainDegreeUniverseIso_ι {X : TopCat.{0}} {Y : TopCat.{u}}
    (e : X ≃ₜ Y) (n : ℕ) (s : (TopCat.toSSet.obj Y) _⦋n⦌) :
    (TopCat.toSSet.obj Y).ιChainComplex s ≫ (chainDegreeUniverseIso e n).hom =
      coefficientIso.{u}.hom ≫ moduleLift.{u}.map ((TopCat.toSSet.obj X).ιChainComplex (simplexEquiv e n s)) := by
  apply (cancel_mono (moduleLift.{u}.map (integralChainCoordinates X n).hom)).mp
  simp only [chainDegreeUniverseIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  erw [moduleLift.{u}.map_id, Category.comp_id, integralChainCoordinates_ι X n (simplexEquiv e n s),
    ← Category.assoc, integralChainCoordinates_ι Y n s]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ULift.up (Finsupp.mapRange.linearEquiv coefficientDown
    (Finsupp.domLCongr (R := ℤ) (simplexEquiv e n) (Finsupp.single s z))) =
      ULift.up (Finsupp.single (simplexEquiv e n s) (coefficientDown z))
  rw [Finsupp.domLCongr_single, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]

private def universeChainsUniverseIso {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) :
    universeChains Y ≅
      (moduleLift.{u}.mapHomologicalComplex (ComplexShape.down ℕ)).obj (universeChains X) := by
  refine HomologicalComplex.Hom.isoOfComponents (chainDegreeUniverseIso e) ?_
  intro i j h
  change j + 1 = i at h
  subst i
  change (chainDegreeUniverseIso e (j + 1)).hom ≫ moduleLift.{u}.map
      ((universeChains X).d (j + 1) j) =
    (universeChains Y).d (j + 1) j ≫ (chainDegreeUniverseIso e j).hom
  apply SSet.chainComplex_hom_ext
  intro s
  erw [← Category.assoc, chainDegreeUniverseIso_ι e (j + 1) s, Category.assoc,
    ← Category.assoc ((TopCat.toSSet.obj Y).ιChainComplex s), SSet.ιChainComplex_d]
  change coefficientIso.{u}.hom ≫ moduleLift.{u}.map
      ((TopCat.toSSet.obj X).ιChainComplex (simplexEquiv e (j + 1) s)) ≫
        moduleLift.{u}.map ((universeChains X).d (j + 1) j) = _
  rw [← Functor.map_comp, SSet.ιChainComplex_d, Functor.map_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp, chainDegreeUniverseIso_ι, Functor.map_zsmul, Preadditive.comp_zsmul,
    simplexEquiv_face]

/-- Integral singular homology is compatible with a homeomorphism between
spaces in different universes, with the coefficient module lifted accordingly. -/
def integralHomologyUniverseIso {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ) :
    (integralHomology n).obj Y ≅ moduleLift.{u}.obj ((integralHomology n).obj X) := by
  change (universeChains Y).homology n ≅ moduleLift.{u}.obj ((universeChains X).homology n)
  let C := universeChains X
  let F := moduleLift.{u}
  refine (HomologicalComplex.homologyFunctor _ _ n).mapIso (universeChainsUniverseIso e) ≪≫ ?_
  exact ShortComplex.mapHomologyIso (C.sc n) F

theorem integralHomologyUniverse_isZero {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ)
    (h : IsZero ((integralHomology n).obj X)) : IsZero ((integralHomology n).obj Y) :=
  (moduleLift.{u}.map_isZero h).of_iso (integralHomologyUniverseIso e n)

end
end OMA.Mo157395

namespace OMA.Mo157395.Presentation

open Attachment CategoryTheory CategoryTheory.Limits ContinuousMap Function OMA.S_mo_157395 Set Topology

noncomputable section

universe u

/-- A double of the ascending commutator presentation refutes the homological
finiteness condition. The argument works in every universe of the statement. -/
theorem counterexample_disproof :
    ¬ (type_of% @OMA.S_mo_157395.main.{u}) := by
  let X₀ : TopCat.{0} := TopCat.of CounterexampleSpace.{0}
  let X : TopCat.{u} := TopCat.of CounterexampleSpace.{u}
  let e : X₀ ≃ₜ X := counterexampleHomeomorphSmall.symm
  have h₂ : (integralHomology 2).obj X ≅ ModuleCat.of ℤ (ULift.{u} ℤ) :=
    integralHomologyUniverseIso e 2 ≪≫
      moduleLift.{u}.mapIso counterexample_homologyTwoIso ≪≫ coefficientIso.{u}.symm
  have hzero (n : ℕ) (hn : n ≠ 0) (hTwo : n ≠ 2) :
      IsZero ((integralHomology n).obj X) := by
    apply integralHomologyUniverse_isZero e
    by_cases hOne : n = 1
    · subst n
      exact counterexample_homologyOne_isZero
    · exact counterexample_higherHomology_isZero n (by omega)
  apply disproof_of_integral_homology_sphere_of_homologyMap_zero X h₂ hzero
  intro Y hT hCW hPath hfin h₁ f
  let : T2Space Y := hT
  let : CWComplex (univ : Set Y) := hCW
  let : PathConnectedSpace Y := hPath
  have : CompactSpace Y := compactSpace_of_finite_cw hfin
  have : LocallyPathConnectedSpace Y := locallyPathConnectedSpace_of_cw
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : Group.IsPerfect (FundamentalGroup Y y) :=
    fundamentalGroup_isPerfect_of_integralHomologyOne_isZero Y y h₁
  let f₀ : C(Y, CounterexampleSpace.{0}) := (⟨e.symm, e.symm.continuous⟩ : C(X, X₀)).comp f.hom
  obtain ⟨L, hL⟩ := counterexample_lifts f₀ y
  let E₀ := TopCat.of CounterexampleCover
  let E : TopCat.{u} := TopCat.of (ULift.{u} CounterexampleCover)
  let eE : E₀ ≃ₜ E := Homeomorph.ulift.symm
  let F : Y ⟶ E := TopCat.ofHom ((⟨eE, eE.continuous⟩ : C(E₀, E)).comp L)
  let p : E ⟶ X := TopCat.ofHom
    ((⟨e, e.continuous⟩ : C(X₀, X)).comp
      (counterexampleProjection.comp (⟨eE.symm, eE.symm.continuous⟩ : C(E, E₀))))
  have hf : F ≫ p = f := by
    apply TopCat.ext
    intro z
    change e (counterexampleProjection (eE.symm (eE (L z)))) = f z
    have hz : counterexampleProjection (L z) = e.symm (f z) :=
      DFunLike.congr_fun hL z
    rw [eE.symm_apply_apply, hz]
    exact e.apply_symm_apply (f z)
  have hz : IsZero ((integralHomology 2).obj E) :=
    integralHomologyUniverse_isZero eE 2 counterexampleCover_homologyTwo_isZero
  rw [← hf, Functor.map_comp, hz.eq_of_tgt ((integralHomology 2).map F) 0, CategoryTheory.Limits.zero_comp]

end
end OMA.Mo157395.Presentation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157395.main) :=
  OMA.Mo157395.Presentation.counterexample_disproof
