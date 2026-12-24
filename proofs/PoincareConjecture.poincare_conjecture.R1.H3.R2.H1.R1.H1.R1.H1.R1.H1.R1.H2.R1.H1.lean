import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-!
Proof of the assembly step `H1` of the reduction above. The development below is derived from
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0,
Copyright (c) 2026 DifferentialGeometry contributors), cut to what the assembly theorem needs,
with the fact that a simplex is not PL homeomorphic to the next simplex's boundary taken as a hypothesis,
and with proofs shortened and names abbreviated. The bridge at the end restates the result in the form of `H1`.
-/
/- Compatibility shims backported from Mathlib (Apache 2.0). Topology part: Copyright (c) 2026 Joël Riou, Mathlib/Geometry/Convex/ConvexSpace/Topology.lean. -/
section

theorem ite_eq_left {α} {p : Prop} {_ : Decidable p} {a b : α} (h : p) : (if p then a else b) = a := if_pos h
theorem ite_eq_right {α} {p : Prop} {_ : Decidable p} {a b : α} (h : ¬p) : (if p then a else b) = b := if_neg h
theorem dite_eq_left {α} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    dite p a b = a h := dif_pos h
theorem dite_eq_right {α} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    dite p a b = b h := dif_neg h

theorem Finsupp.mapDomain_fintype {α β M : Type*} [AddCommMonoid M] [Fintype α] (f : α → β)
    (g : α →₀ M) : Finsupp.mapDomain f g = ∑ a, Finsupp.single (f a) (g a) :=
  Finsupp.sum_fintype _ _ (by simp)

lemma Finsupp.sum_finsetSum {ι α A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : ι → (α →₀ A)) (s : Finset ι) (g : α → A → B)
    (h₁ : ∀ a, g a 0 = 0)
    (h₂ : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g :=
  map_sum (Finsupp.liftAddHom (fun a ↦ { toFun := g a, map_zero' := h₁ a, map_add' := h₂ a })) f s

lemma Finset.sum_eq_of_subset {ι M : Type*} [AddCommMonoid M]
    {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) (f : ι → M) (hf : ∀ (i : ι), i ∈ s₂ → i ∉ s₁ → f i = 0) :
    ∑ i ∈ s₁, f i = ∑ i ∈ s₂, f i := by
  classical
  exact Finset.sum_subset h (fun i h2 h1 ↦ hf i h2 h1)

namespace Convexity.StdSimplex
open Finsupp
variable {R : Type*} [PartialOrder R] [Semiring R] {X Y Z : Type*}

@[simp]
lemma total_of_fintype [Fintype X] (w : StdSimplex R X) :
    ∑ i, w.weights i = 1 := by
  have := w.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma range_toFun_comp_weights [Fintype X] :
    Set.range (fun t ↦ t.weights : StdSimplex R X → (X → R)) =
    (⋂ (i : X), { s | 0 ≤ s i }) ∩ { s | ∑ i, s i = 1 } := by
  ext s
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.weights_nonneg, by simp⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{
      weights := Finsupp.equivFunOnFinite.symm s
      nonneg := fun m ↦ by simpa using h₁ m
      total := by simpa [Finsupp.sum_fintype] }, by simp⟩

variable [IsStrictOrderedRing R]
lemma map_id' : map (R := R) (id : X → X) = id := by funext f; exact map_id f

lemma map_comp' (g₁ : X → Y) (g₂ : Y → Z) :
    map (R := R) (g₂ ∘ g₁) = map g₂ ∘ map g₁ := by
  funext f; exact map_comp f g₁ g₂
lemma mem_range_map_iff
    (f : X → Y) (s : StdSimplex R Y) :
    s ∈ Set.range (map f) ↔ ∀ (x : Y), x ∉ Set.range f → s.weights x = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    intro x hx
    simpa using Finsupp.mapDomain_of_notMem_range s.weights x hx
  · have (i : s.weights.support) : ∃ (m : X), f m = i := by grind
    choose m hm using this
    refine ⟨{
      weights := ∑ (y : s.weights.support), .single (m y) (s.weights y)
      nonneg x := by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_nonneg fun y ↦ ?_
        obtain rfl | hy := eq_or_ne (m y) x <;> simp [*]
      total := by
        rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp), ← s.total]
        conv_rhs => dsimp [Finsupp.sum]; rw [← Finset.sum_attach]
        congr
        ext
        simp }, ?_⟩
    ext y
    by_cases hy : y ∈ s.weights.support
    · simp only [Finset.univ_eq_attach, weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
      rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp),
        Finset.sum_eq_single ⟨y, hy⟩ ?_ (by simp)]
      · simp [hm]
      · intro z hz hz'
        simp only [hm, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply,
          Finsupp.sum_single_index]
        aesop
    · rw [Finsupp.notMem_support_iff] at hy
      rw [hy]
      refine Finsupp.mapDomain_of_not_mem_image_support ?_
      simp only [Finset.univ_eq_attach, Set.mem_image, SetLike.mem_coe, Finsupp.mem_support_iff,
        Finsupp.coe_finsetSum, Finset.sum_apply, ne_eq, not_exists, not_and]
      intro x hx rfl
      refine hx (Finset.sum_eq_zero (fun z hz ↦ Finsupp.single_eq_of_ne ?_))
      intro rfl
      simp only [hm, ← Finsupp.notMem_support_iff] at hy
      exact hy z.prop
end Convexity.StdSimplex

theorem Homeomorph.locallyPathConnectedSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] (h : X ≃ₜ Y) : LocallyPathConnectedSpace Y :=
  h.symm.isOpenEmbedding.locallyPathConnectedSpace

theorem finiteDimensional_iff_finite (k : Type*) {V P ι : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {p : ι → P} (hi : AffineIndependent k p) :
    FiniteDimensional k (vectorSpan k (Set.range p)) ↔ Finite ι := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ finiteDimensional_vectorSpan_range _ _⟩
  nontriviality ι; inhabit ι
  rw [affineIndependent_iff_linearIndependent_vsub k p default] at hi
  refine (Set.finite_singleton default).finite_of_compl (Set.finite_coe_iff.mp ?_)
  exact (LinearIndependent.of_comp (vectorSpan k (Set.range p)).subtype
    (v := fun i : {x : ι // x ≠ default} => (⟨p i -ᵥ p default,
      vsub_mem_vectorSpan k (Set.mem_range_self _) (Set.mem_range_self _)⟩ : vectorSpan k (Set.range p))) hi).finite

theorem finiteDimensional_iff_setFinite (k : Type*) {V P ι : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {s : Set ι} {f : s → P}
    (hi : AffineIndependent k f) : FiniteDimensional k (vectorSpan k (Set.range f)) ↔ s.Finite := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact @s.toFinite _ (finiteDimensional_iff_finite k hi |>.mp inferInstance)
  · have := h.to_subtype
    exact finiteDimensional_vectorSpan_range k f

instance stdSimplex.contractibleSpace' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ContractibleSpace (stdSimplex ℝ ι) :=
  (convex_stdSimplex ℝ ι).contractibleSpace ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
end
namespace Convexity.StdSimplex
end Convexity.StdSimplex
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology Set
namespace aD.TopCat
universe u
variable {X:Type u} [TopologicalSpace X]
end aD.TopCat
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology
universe u
namespace aD.TopCat.Pushout
variable {A D X P:TopCat.{u}} {f:A ⟶ D} {g:A ⟶ X}
 {r:D ⟶ P} {b:X ⟶ P} (h:IsPushout f g r b)
include h
end aD.TopCat.Pushout
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace aD.TopCat.Pushout
universe u
variable {A D X P Z:TopCat.{u}} {f:A ⟶ D} {g:A ⟶ X}
 {r:D ⟶ P} {b:X ⟶ P} (h:IsPushout f g r b) (F:P ⟶ Z)
include h
end aD.TopCat.Pushout
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace aD.HomologicalComplex
variable {k:Type u} [Ring k]
 {A K:ChainComplex (ModuleCat.{v} k) ℕ} (i:A ⟶ K)
variable (a:A ⟶ A) (b:K ⟶ K) (hab:CategoryTheory.CategoryStruct.comp (i) (b)= CategoryTheory.CategoryStruct.comp (a) (i))
variable (H:Homotopy b (𝟙 K))
 (hA:∀ n:ℕ,A.X n ⟶ A.X (n+1))
 (Dk:∀ n,CategoryTheory.CategoryStruct.comp (i.f n) (H.hom n (n+1))= CategoryTheory.CategoryStruct.comp (hA n) (i.f (n+1)))
end aD.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace aD.HomologicalComplex
variable {C:Type*} [Category* C] [Abelian C] {ι:Type*} {c:ComplexShape ι}
 {A K B L:_root_.HomologicalComplex C c}
 (i:A ⟶ K) (j:B ⟶ L)
end aD.HomologicalComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace aD.ShortComplex
variable {k:Type u} [Field k] (S:CategoryTheory.ShortComplex (ModuleCat.{v} k))
end aD.ShortComplex
namespace aD.HomologicalComplex
variable {k:Type u} [Field k]
variable (K:ChainComplex (ModuleCat.{v} k) ℕ) [∀ n:ℕ,FiniteDimensional k (K.X n)]
end aD.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace aD.HomologicalComplex
variable {k:Type u} [Ring k] {ι:Type*} {c:ComplexShape ι}
 (K:_root_.HomologicalComplex (ModuleCat.{v} k) c) (B:End K)
end aD.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace aD.HomologicalComplex
variable {k:Type u} [Ring k]
 {A K:ChainComplex (ModuleCat.{v} k) ℕ} (i:A ⟶ K)
variable (a:A ⟶ A) (b:End K) (hab:CategoryTheory.CategoryStruct.comp (i) (b)= CategoryTheory.CategoryStruct.comp (a) (i))
end aD.HomologicalComplex
end
end
section
open CategoryTheory ComposableArrows Abelian
open _root_.HomologicalComplex _root_.HomologicalComplex.HomologySequence
noncomputable section
namespace aD.HomologicalComplex
variable {C ι:Type*} [Category* C] [Abelian C] {c:ComplexShape ι}
 {S₁ S₂:ShortComplex (_root_.HomologicalComplex C c)}
 (φ:S₁ ⟶ S₂) (hS₁:S₁.ShortExact) (hS₂:S₂.ShortExact)
include hS₁ hS₂
end aD.HomologicalComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ContinuousMap
universe u
namespace aD.Homology
variable (k:Type u) [Field k]
variable {X Y:TopCat.{u}}
end aD.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace aD.Homology
variable (X:TopCat.{u}) (s:Set X) {k:Type u} [Ring k] (R:ModuleCat.{u} k)
section Dl
variable {R':ModuleCat.{u} k} (φ:R ≅ R')
end Dl
section Field
variable (k:Type u) [Field k]
end Field
end aD.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace aD.Homology
variable {X Y Z:TopCat.{u}} {s:Set X} {t:Set Y} {v:Set Z}
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
section Field
variable (k:Type u) [Field k]
end Field
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
universe u v w
namespace aD.Homology
variable (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
variable {X U} {Y:TopCat.{u}} {κ:Type w} {V:κ→ Set Y}
variable (X U) {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {s:Set E} (hs:Convex ℝ s)
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E E':Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f:E →L[ℝ] E')
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial AlgebraicTopology
universe u
namespace aD.Homology
variable (X:TopCat.{u}) (s:Set X)
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {s:Set E} (hs:Convex ℝ s) {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable {E':Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
 {t:Set E'} (ht:Convex ℝ t) (f:E →L[ℝ] E') (hf:Set.MapsTo f s t)
end aD.Homology
end
end
section
noncomputable section
namespace Convexity.StdSimplex
variable {R I:Type*}
def aZ (R I:Type*) [Semiring R] [PartialOrder R] [Fintype I]:Set (I→ R):={x | (∀ i,0≤ x i)∧∑ i,x i=1}
def oN (R I:Type*) [Semiring R] [PartialOrder R] [Fintype I] :
  StdSimplex R I ≃ aZ R I where
 toFun x:=⟨x.weights,x.weights_nonneg,x.total_of_fintype⟩
 invFun x:=
  {weights:=Finsupp.equivFunOnFinite.symm x.val
   nonneg i:=by simpa using x.property.1 i
   total:=by simpa [Finsupp.sum_fintype] using x.property.2}
 left_inv x:=by ext i; simp
 right_inv x:=by apply Subtype.ext; simp
lemma AG (R I:Type*) [Semiring R] [PartialOrder R]
  [IsOrderedRing R] [Fintype I]:Convex R (aZ R I):=by
 intro x hx y hy a b ha hb hab;constructor
 ·intro i;exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
 ·simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,
   smul_eq_mul,←Finset.mul_sum,hx.2,hy.2,mul_one,hab]
lemma n5 (R:Type*) [Semiring R] [PartialOrder R] [ZeroLEOneClass R] [Fintype I] [DecidableEq I] (i:I) :
  Pi.single i 1∈ aZ R I:=by
 refine ⟨?_,by simp⟩
 intro j;by_cases h:j= i
 ·subst j; simp
 ·simp [Pi.single_eq_of_ne h]
lemma zj (R I:Type*) [Semiring R] [PartialOrder R] [TopologicalSpace R] [ContinuousAdd R] [OrderClosedTopology R] [CompactIccSpace R] [IsOrderedAddMonoid R] [Fintype I] :
  IsCompact (aZ R I):=by
 have hclosed:IsClosed (aZ R I):=by
  have heq:aZ R I =
    (⋂ i,{x:I→ R | 0≤ x i})∩{x | ∑ i,x i=1}:=by ext x;simp only [aZ,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [heq];apply IsClosed.inter
  ·exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
  ·exact isClosed_eq
    (continuous_finsetSum Finset.univ fun i _=>continuous_apply i) continuous_const
 apply IsCompact.of_isClosed_subset (s:=Set.Icc (0:I→ R) 1) isCompact_Icc hclosed;intro x hx;change (∀ i,0≤ x i)∧∀ i,x i≤1;refine ⟨hx.1,fun i=>?_⟩
 rw [←hx.2];exact Finset.single_le_sum (fun j _=>hx.1 j) (Finset.mem_univ i)
lemma s7 (R I:Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype I] [DecidableEq I] :
  _root_.convexHull R (Set.range fun i j:I=>if i= j then (1:R) else 0) =
   aZ R I:=by
 refine Set.Subset.antisymm (_root_.convexHull_min ?_ (AG R I)) ?_
 ·rintro _ ⟨i,rfl⟩;simpa only [@eq_comm _ i,←Pi.single_apply] using n5 R i
 ·rintro w ⟨hw,hsum⟩;rw [pi_eq_sum_univ w,←Finset.univ.centerMass_eq_of_sum_1 _ hsum]
  exact Finset.univ.centerMass_mem_convexHull (fun i _=>hw i)
   (hsum.symm▸ zero_lt_one) fun i _=>Set.mem_range_self i
section Dm
variable {S X Y Z:Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]
 [Fintype X] [Fintype Y] [Fintype Z]
end Dm
end Convexity.StdSimplex
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
noncomputable section
namespace aD.Homology
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
universe u
namespace aD.Homology
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k) (X:TopCat.{u})
variable {Y:TopCat.{u}} (f:X ⟶ Y)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace aD.Homology
variable (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open Finset
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace aD.Homology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u v
namespace aD.Homology
variable (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
 (hopen:∀ i,IsOpen (U i)) (hcover:∀ x:X,∃ i,x∈ U i)
include hopen hcover
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace aD.Homology
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
end aD.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace aD.Homology
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
 (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
end aD.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace aD.Homology
variable (X:TopCat.{u}) {ι:Type v} (U:ι→ Set X)
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
noncomputable section
universe u
namespace aD.SSet
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.SSet
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
noncomputable section
universe u
namespace aD.Homology
variable (X:TopCat.{u}) (s t:Set X)
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace aD.Homology
variable (X:TopCat.{u}) (s t:Set X) {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Homology
end
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
def fq (C:Set E):Prop:=
 IsCompact C∧∃ (ι:Type) (_:Finite ι) (l:ι→ E →ₗ[ℝ] ℝ) (c:ι→ℝ),
  C={x | ∀ i,l i x≤ c i}
namespace fq
variable {C D:Set E}
lemma isCompact (hC:fq C):IsCompact C:=hC.1
lemma isClosed (hC:fq C):IsClosed C:=hC.1.isClosed
lemma inter (hC:fq C) (hD:fq D):fq (C∩ D):=by obtain ⟨KR,ι,hι,l,c,rfl⟩:=hC;obtain ⟨KV,κ,hκ,m,d,rfl⟩:=hD;have:=hι;have:=hκ;refine ⟨KR.inter_right KV.isClosed,ι ⊕ κ,inferInstance,Sum.elim l m,Sum.elim c d,?_⟩;ext x;simp [Sum.forall]
lemma z4 [FiniteDimensional ℝ E] (hC:fq C) {D:Set F}
  (hD:fq D) (A:E →ᵃ[ℝ] F):fq (C∩ A ⁻¹' D):=by
 obtain ⟨KR,ι,hι,l,c,rfl⟩:=hC;obtain ⟨KV,κ,hκ,m,d,rfl⟩:=hD;have:=hι;have:=hκ;have hA:∀ y,A y= A.linear y+ A 0:=fun y=>by simpa using A.map_vadd 0 y
 refine ⟨KR.inter_right (KV.isClosed.preimage A.continuous_of_finiteDimensional),
  ι ⊕ κ,inferInstance,Sum.elim l fun j=>(m j).comp A.linear,
  Sum.elim c fun j=>d j - m j (A 0),?_⟩
 ext x;simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,Sum.forall,Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply];refine and_congr Iff.rfl (forall_congr' fun j=>?_)
 rw [hA x,map_add];constructor<;>intro h<;>linarith
end fq
lemma m8 [FiniteDimensional ℝ E] {x:E} {U:Set E}
  (hU:U∈𝓝 x):∃ C:Set E,fq C∧ C⊆ U∧ C∈𝓝 x:=by
 let L:=(Module.finBasis ℝ E).equivFunL;have hpre:L.symm ⁻¹' U∈𝓝 (L x):=L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
 obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hpre;refine ⟨L ⁻¹' Metric.closedBall (L x) (r / 2),⟨?_,?_⟩,?_,?_⟩
 ·rw [←L.image_symm_eq_preimage];exact (isCompact_closedBall _ _).image L.symm.continuous
 ·let Lℓ:E →ₗ[ℝ] (Fin (Module.finrank ℝ E)→ℝ):=L.toLinearEquiv
  refine ⟨Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E),inferInstance,
   Sum.elim (fun i=>(LinearMap.proj i).comp Lℓ) (fun i=>-((LinearMap.proj i).comp Lℓ)),
   Sum.elim (fun i=>L x i+ r / 2) (fun i=>r / 2 - L x i),?_⟩
  ext y;simp only [mem_preimage,Metric.mem_closedBall,mem_ofPred_eq,Sum.forall,Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.neg_apply,Lℓ,LinearEquiv.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv];rw [dist_pi_le_iff (by positivity)]
  simp only [Real.dist_eq,abs_le];constructor
  ·intro h;exact ⟨fun i=>by linarith [(h i).2],fun i=>by linarith [(h i).1]⟩
  ·rintro ⟨h1,h2⟩ i;exact ⟨by linarith [h2 i],by linarith [h1 i]⟩
 ·intro y hy;have hy':L y∈ Metric.ball (L x) r:=Metric.closedBall_subset_ball (by linarith) hy
  simpa using hball hy'
 ·exact L.continuous.continuousAt.preimage_mem_nhds
   (Metric.closedBall_mem_nhds _ (by positivity))
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
def dM (P:Set E):Prop:=∃ (ι:Type) (_:Finite ι) (C:ι→ Set E),(∀ i,fq (C i))∧ P=⋃ i,C i
lemma fq.jU {C:Set E} (hC:fq C):dM C:=⟨Unit,inferInstance,fun _=>C,fun _=>hC,(iUnion_const C).symm⟩
namespace dM
variable {P Q:Set E}
lemma isCompact (hP:dM P):IsCompact P:=by obtain ⟨ι,hι,C,hC,rfl⟩:=hP;have:=hι;exact isCompact_iUnion fun i=>(hC i).isCompact
lemma iUnion {ι:Type*} [Finite ι] {P:ι→ Set E} (hP:∀ i,dM (P i)) :
  dM (⋃ i,P i):=by
 obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin ι;choose κ hκ C hC hP using hP;have:∀ i,Finite (κ i):=hκ
 refine ⟨Σ k:Fin n,κ (e.symm k),inferInstance,fun p=>C (e.symm p.1) p.2,
  fun p=>hC _ _,?_⟩
 rw [iUnion_sigma];simp_rw [←hP];exact (e.symm.surjective.iUnion_comp P).symm
end dM
lemma rF {ι:Type*} [Finite ι] (b:AffineBasis ι ℝ E) (S:Finset ι) {x:E} :x∈ convexHull ℝ (b '' (S:Set ι)) ↔
   (∀ i,0≤ b.coord i x)∧∀ i,i∉ S→ b.coord i x=0:=by
 classical
 cases nonempty_fintype ι
 constructor
 ·intro hx
  rw [←Finset.coe_image,Finset.mem_convexHull] at hx
  obtain ⟨w,hw₀,hw₁,rfl⟩:=hx
  have hinj:Function.Injective b:=b.ind.injective
  have hsum:∑ i∈ S,(w∘ b) i=1:=by
   rw [←hw₁,Finset.sum_image fun x _ y _ h=>hinj h]
   rfl
  have hcm:(S.image b).centerMass w id= S.affineCombination ℝ b (w∘ b):=by
   rw [Finset.centerMass_eq_of_sum_1 (S.image b) id hw₁,Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.sum_image fun x _ y _ h=>hinj h]
   rfl
  rw [hcm]
  refine ⟨fun i=>?_,fun i hi=>b.coord_apply_combination_of_notMem hi hsum⟩
  by_cases hi:i∈ S
  ·rw [b.coord_apply_combination_of_mem hi hsum]
   exact hw₀ _ (Finset.mem_image_of_mem b hi)
  ·rw [b.coord_apply_combination_of_notMem hi hsum]
 ·rintro ⟨h0,hS⟩
  have hsum:∑ i∈ S,b.coord i x=1:=by
   rw [←b.sum_coord_apply_eq_one x]
   exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi=>hS i hi
  have hind:(S:Set ι).indicator (fun i=>b.coord i x)= fun i=>b.coord i x:=by
   funext i
   by_cases hi:i∈ S
   ·rw [indicator_of_mem (Finset.mem_coe.mpr hi)]
   ·rw [indicator_of_notMem (fun h=>hi (Finset.mem_coe.mp h)),hS i hi]
  have hx:S.affineCombination ℝ b (fun i=>b.coord i x)= x:=by
   rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ S),hind,b.affineCombination_coord_eq_self]
  have hmem:S.centerMass (fun i=>b.coord i x) b∈ convexHull ℝ (b '' (S:Set ι)):=
   Finset.centerMass_mem_convexHull S (fun i _=>h0 i) (by rw [hsum]; exact one_pos)
    fun i hi=>mem_image_of_mem b (Finset.mem_coe.mpr hi)
  rw [Finset.centerMass_eq_of_sum_1 S b hsum] at hmem
  rw [←hx,Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  exact hmem
lemma dY [FiniteDimensional ℝ E] (s:Finset E)
  (hs:AffineIndependent ℝ ((↑):s→ E)):fq (convexHull ℝ (s:Set E)):=by
 classical
 obtain ⟨t,hst,hti,htop⟩:=exists_subset_affineIndependent_affineSpan_eq_top hs
 have htf:t.Finite:=(finiteDimensional_iff_setFinite ℝ hti).mp inferInstance
 have:Finite t:=htf.to_subtype
 let:Fintype t:=Fintype.ofFinite t
 obtain ⟨m,⟨e⟩⟩:=Finite.exists_equiv_fin t
 let b:AffineBasis t ℝ E:=⟨((↑):t→ E),hti,by rw [Subtype.range_coe]; exact htop⟩
 let S:Finset t:=Finset.univ.filter fun i:t=>(i:E)∈ s
 have DX:∀ i:t,i∈ S↔(i:E)∈ s:=fun i=>by simp [S]
 have himage:b '' (S:Set t)=(s:Set E):=by
  ext y
  constructor
  ·rintro ⟨i,hi,rfl⟩
   exact (DX i).mp (Finset.mem_coe.mp hi)
  ·intro hy
   exact ⟨⟨y,hst hy⟩,Finset.mem_coe.mpr ((DX _).mpr hy),rfl⟩
 have yF:∀ (i:t) (y:E),b.coord i y=(b.coord i).linear y+ b.coord i 0:=
  fun i y=>by simpa using (b.coord i).map_vadd 0 y
 refine ⟨s.finite_toSet.isCompact_convexHull ℝ,Fin m ⊕ Fin m,inferInstance,
  Sum.elim (fun j=>-(b.coord (e.symm j)).linear)
   (fun j=>if ((e.symm j:t):E)∈ s then 0 else (b.coord (e.symm j)).linear),
  Sum.elim (fun j=>b.coord (e.symm j) 0)
   (fun j=>if ((e.symm j:t):E)∈ s then 0 else -(b.coord (e.symm j) 0)),?_⟩
 ext x
 rw [←himage,rF]
 simp only [mem_ofPred_eq,Sum.forall,Sum.elim_inl,Sum.elim_inr,LinearMap.neg_apply]
 constructor
 ·rintro ⟨h0,hS⟩
  refine ⟨fun j=>?_,fun j=>?_⟩
  ·have:=h0 (e.symm j)
   rw [yF] at this
   linarith
  ·by_cases hj:((e.symm j:t):E)∈ s
   ·rw [ite_eq_left hj,ite_eq_left hj]
    simp
   ·have:=hS (e.symm j) (fun h=>hj ((DX _).mp h))
    rw [yF] at this
    rw [ite_eq_right hj,ite_eq_right hj]
    linarith
 ·rintro ⟨h1,h2⟩
  refine ⟨fun i=>?_,fun i hi=>?_⟩
  ·have:=h1 (e i)
   rw [Equiv.symm_apply_apply] at this
   rw [yF]
   linarith
  ·have hi':(i:E)∉ s:=fun h=>hi ((DX i).mpr h)
   have h2i:=h2 (e i)
   rw [Equiv.symm_apply_apply,ite_eq_right hi',ite_eq_right hi'] at h2i
   have Qa:=h1 (e i)
   rw [Equiv.symm_apply_apply] at Qa
   rw [yF]
   linarith
lemma gJ [FiniteDimensional ℝ E] (s:Finset E) (hs:AffineIndependent ℝ ((↑):s→ E)):dM (convexHull ℝ (s:Set E)):=(dY s hs).jU
lemma kH [FiniteDimensional ℝ E] (K:Geometry.SimplicialComplex ℝ E)
  [Finite K.faces]:dM K.space:=by
 have h:K.space=⋃ s:K.faces,convexHull ℝ ((s:Finset E):Set E):=by rw [Geometry.SimplicialComplex.space,biUnion_eq_iUnion]
 rw [h];exact dM.iUnion fun s=>gJ _ (K.indep s.2)
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
lemma zK {a:ℝ} {s:SignType} :(SignType.sign a= s∨ SignType.sign a=0) ↔
   (s=0→ a=0)∧(s=1→0≤ a)∧(s=-1→ a≤0):=by
 rcases s with _ | _ | _
 ·simp [sign_eq_zero_iff]
 ·constructor
  ·rintro (h | h)
   ·exact ⟨fun h0=>by simp at h0,fun h1=>by simp at h1,fun _=>(sign_eq_neg_one_iff.mp
     h).le⟩
   ·exact ⟨fun h0=>by simp at h0,fun h1=>by simp at h1,fun _=>(sign_eq_zero_iff.mp
     h).le⟩
  ·rintro ⟨-,-,h⟩;rcases (h rfl).lt_or_eq with h' | h'
   ·exact Or.inl (sign_eq_neg_one_iff.mpr h')
   ·exact Or.inr (sign_eq_zero_iff.mpr h')
 ·constructor
  ·rintro (h | h)
   ·exact ⟨fun h0=>by simp at h0,fun _=>(sign_eq_one_iff.mp h).le,fun h1=>by simp at h1⟩
   ·exact ⟨fun h0=>by simp at h0,fun _=>(sign_eq_zero_iff.mp h).ge,
     fun h1=>by simp at h1⟩
  ·rintro ⟨-,h,-⟩;rcases (h rfl).lt_or_eq with h' | h'
   ·exact Or.inl (sign_eq_one_iff.mpr h')
   ·exact Or.inr (sign_eq_zero_iff.mpr h'.symm)
lemma rG {X:Type*} [TopologicalSpace X] (p:Prop) {q:X→ Prop}
  (hq:IsClosed {y | q y}):IsClosed {y | p→ q y}:=by
 by_cases hp:p
 ·have h:{y:X | p→ q y}={y | q y}:=by
   ext y
   simp [hp]
  rw [h]
  exact hq
 ·have h:{y:X | p→ q y}= univ:=by
   ext y
   simp [hp]
  rw [h]
  exact isClosed_univ
lemma yI {X:Type*} [TopologicalSpace X] (p:Prop) {q:X→ Prop}
  (hq:IsOpen {y | q y}):IsOpen {y | p→ q y}:=by
 by_cases hp:p
 ·have h:{y:X | p→ q y}={y | q y}:=by
   ext y
   simp [hp]
  rw [h]
  exact hq
 ·have h:{y:X | p→ q y}= univ:=by
   ext y
   simp [hp]
  rw [h]
  exact isOpen_univ
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Cells
variable {ι:Type*} (l:ι→ E →ᵃ[ℝ] ℝ)
def f4 (σ σ':ι→ SignType):Prop:=∀ k,σ k=σ' k∨σ k=0
lemma f4.refl (σ:ι→ SignType):f4 σ σ:=fun _=>Or.inl rfl
lemma f4.trans {σ σ' NY:ι→ SignType} (h:f4 σ σ') (h':f4 σ' NY) :
  f4 σ NY:=fun k=>by
 rcases h k with h1 | h1
 ·rw [h1];exact h' k
 ·exact Or.inr h1
noncomputable def signVec (x:E):ι→ SignType:=fun k=>SignType.sign (l k x)
def openCell (σ:ι→ SignType):Set E:={y | signVec l y=σ}
def closedCell (σ:ι→ SignType):Set E:={y | f4 (signVec l y) σ}
lemma Cn {σ:ι→ SignType} {y:E}:y∈ openCell l σ↔ signVec l y=σ:=Iff.rfl
lemma Bw {σ:ι→ SignType} {y:E} :y∈ closedCell l σ↔ f4 (signVec l y) σ:=Iff.rfl
lemma AH (x:E):x∈ openCell l (signVec l x):=rfl
lemma openCell_subset_closedCell (σ:ι→ SignType):openCell l σ⊆ closedCell l σ:=fun _ hy=>hy▸ f4.refl _
lemma CJ {σ σ':ι→ SignType} (h:f4 σ σ') :closedCell l σ⊆ closedCell l σ':=fun _ hy=>f4.trans hy h
lemma w8 {σ σ':ι→ SignType} (h:σ≠σ') :Disjoint (openCell l σ) (openCell l σ'):=Set.disjoint_left.mpr fun _ hy hy'=>h (hy.symm.trans hy')
lemma jP {σ:ι→ SignType} {y:E} :y∈ closedCell l σ ↔
   ∀ k,(σ k=0→ l k y=0)∧(σ k=1→0≤ l k y)∧(σ k=-1→ l k y≤0):=by simp only [Bw,f4,signVec,zK]
lemma kM {σ:ι→ SignType} {y:E} (hy:y∈ closedCell l σ) {k:ι} (hk:σ k=0):l k y=0:=((jP l).mp hy k).1 hk
lemma wC {σ:ι→ SignType} {p y:E} (hp:p∈ openCell l σ) (hy:y∈ closedCell l σ) {a b:ℝ} (ha:0 < a) (hb:0≤ b) (hab:a+ b=1) :
  a • p+ b • y∈ openCell l σ:=by
 funext k;have hpk:SignType.sign (l k p)=σ k:=congrFun hp k;have hyk:=(jP l).mp hy k;change SignType.sign (l k (a • p+ b • y))=σ k;rw [Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul];rcases hσ:σ k with _ | _ | _
 ·rw [hσ] at hpk hyk;rw [sign_eq_zero_iff.mp hpk,hyk.1 rfl];simp
 ·rw [hσ] at hpk hyk;have h1:=sign_eq_neg_one_iff.mp hpk;have h2:=hyk.2.2 rfl;exact sign_eq_neg_one_iff.mpr (by nlinarith)
 ·rw [hσ] at hpk hyk;have h1:=sign_eq_one_iff.mp hpk;have h2:=hyk.2.1 rfl;exact sign_eq_one_iff.mpr (by nlinarith)
lemma w9 (σ:ι→ SignType):Convex ℝ (closedCell l σ):=by
 intro y hy y' hy' a b ha hb hab;rw [jP] at hy hy' ⊢;intro k;rw [Convex.combo_affine_apply hab,smul_eq_mul,smul_eq_mul];obtain ⟨h0,h1,h2⟩:=hy k;obtain ⟨h0',h1',h2'⟩:=hy' k;refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
 ·rw [h0 h,h0' h];ring
 ·nlinarith [h1 h,h1' h]
 ·nlinarith [h2 h,h2' h]
lemma wD {σ:ι→ SignType} {p x:E} (hp:p∈ openCell l σ) {T T':ℝ} (hT:0 < T) (hlt:T < T') (hy':p+ T' • (x - p)∈ closedCell l σ) :
  p+ T • (x - p)∈ openCell l σ:=by
 have hT':0 < T':=hT.trans hlt
 have s8:p+ T • (x - p)=(1 - T / T') • p+(T / T') • (p+ T' • (x - p)):=by
  have KX:T / T'* T'= T:=div_mul_cancel₀ T hT'.ne'
  rw [smul_add,smul_smul,KX,sub_smul,one_smul]
  abel
 rw [s8]
 exact wC l hp hy' (by rw [sub_pos,div_lt_one hT']; exact hlt)
  (div_nonneg hT.le hT'.le) (by ring)
lemma ED {σ:ι→ SignType} {p x:E} (hp:p∈ openCell l σ) {T T':ℝ} (hT:0 < T) (hT':0 < T') (hy:p+ T • (x - p)∈ closedCell l σ) (hy':p+ T' • (x - p)∈ closedCell l σ) (hyo:p+ T • (x - p)∉ openCell l σ)
  (D4:p+ T' • (x - p)∉ openCell l σ):T= T':=by
 rcases lt_trichotomy T T' with hlt | heq | hgt
 ·exact absurd (wD l hp hT hlt hy') hyo
 ·exact heq
 ·exact absurd (wD l hp hT' hgt hy) D4
variable [FiniteDimensional ℝ E]
lemma isClosed_closedCell (σ:ι→ SignType):IsClosed (closedCell l σ):=by
 have h:closedCell l σ=⋂ k,({y | σ k=0→ l k y=0}∩{y | σ k=1→0≤ l k y} ∩
   {y | σ k=-1→ l k y≤0}):=by
  ext y;rw [jP,mem_iInter];refine forall_congr' fun k=>?_
  simp only [mem_inter_iff,mem_ofPred_eq,and_assoc]
 rw [h];refine isClosed_iInter fun k=>?_
 have hc:Continuous (l k):=(l k).continuous_of_finiteDimensional
 exact ((rG _ (isClosed_eq hc continuous_const)).inter (rG _ (isClosed_le continuous_const hc))).inter
  (rG _ (isClosed_le hc continuous_const))
lemma tA [Finite ι] {σ:ι→ SignType} {p y:E} (hp:p∈ closedCell l σ) (hy:y∈ openCell l σ) :
  ∃ δ > 0,∀ t∈ Icc (0:ℝ) δ,y+ t • (y - p)∈ openCell l σ:=by
 let g:ι→ℝ→ℝ:=fun k t=>l k (y+ t • (y - p))
 have hg:∀ k,Continuous (g k):=fun k=>
  (l k).continuous_of_finiteDimensional.comp
   (continuous_const.add (continuous_id.smul continuous_const))
 have hg0:∀ k,g k 0= l k y:=fun k=>by simp [g]
 let U:Set ℝ:=⋂ k,({t | σ k=1→0 < g k t}∩{t | σ k=-1→ g k t < 0})
 have hU:IsOpen U:=
  isOpen_iInter_of_finite fun k=>
   (yI _ (isOpen_lt continuous_const (hg k))).inter
    (yI _ (isOpen_lt (hg k) continuous_const))
 have h0U:(0:ℝ)∈ U:=by
  refine mem_iInter.mpr fun k=>?_
  have hyk:SignType.sign (l k y)=σ k:=congrFun hy k
  refine ⟨fun h1=>?_,fun h1=>?_⟩
  ·rw [hg0]
   exact sign_eq_one_iff.mp (hyk.trans h1)
  ·rw [hg0]
   exact sign_eq_neg_one_iff.mp (hyk.trans h1)
 obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
 refine ⟨ε / 2,by positivity,fun t ht=>?_⟩
 have htU:t∈ U:=by
  apply hball
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]
 have N4:=mem_iInter.mp htU
 funext k
 change SignType.sign (g k t)=σ k
 rcases hσ:σ k with _ | _ | _
 ·have hyk:l k y=0:=kM l (openCell_subset_closedCell l σ hy) hσ
  have hpk:l k p=0:=kM l hp hσ
  have hlin:(l k).linear (y - p)=0:=by
   rw [←vsub_eq_sub,(l k).linearMap_vsub,hyk,hpk,vsub_eq_sub,sub_zero]
  have hg:g k t=0:=by
   simp only [g]
   rw [add_comm,←vadd_eq_add,(l k).map_vadd,vadd_eq_add,map_smul,hlin,smul_zero,zero_add,hyk]
  rw [hg]
  exact sign_zero
 ·have h1:σ k=-1→ g k t < 0:=(N4 k).2
  exact sign_neg (h1 hσ)
 ·have h1:σ k=1→0 < g k t:=(N4 k).1
  exact sign_pos (h1 hσ)
lemma wI [Finite ι] {σ:ι→ SignType} (hc:IsCompact (closedCell l σ)) {p x:E} (hp:p∈ openCell l σ) (hx:x∈ closedCell l σ) (hne:x≠ p) :
  ∃ T:ℝ,1≤ T∧ p+ T • (x - p)∈ closedCell l σ∧ p+ T • (x - p)∉ openCell l σ:=by
 let S:Set ℝ:={t | p+ t • (x - p)∈ closedCell l σ}
 have hS_closed:IsClosed S:=
  (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
 have hxp:0 < ‖x - p‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne)
 have D5:BddAbove S:=by
  obtain ⟨R,hR⟩:=hc.isBounded.subset_closedBall p
  refine ⟨R / ‖x - p‖,fun t ht=>?_⟩
  have h:=hR ht
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
  rw [le_div_iff₀ hxp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
 have h0:(0:ℝ)∈ S:=by
  change p+(0:ℝ) • (x - p)∈ closedCell l σ
  rw [zero_smul,add_zero]
  exact openCell_subset_closedCell l σ hp
 have h1:(1:ℝ)∈ S:=by
  change p+(1:ℝ) • (x - p)∈ closedCell l σ
  rw [one_smul,add_sub_cancel]
  exact hx
 have hT:sSup S∈ S:=hS_closed.csSup_mem ⟨0,h0⟩ D5
 have hT1:1≤ sSup S:=le_csSup D5 h1
 refine ⟨sSup S,hT1,hT,fun hTo=>?_⟩
 obtain ⟨δ,hδ,hext⟩:=
  tA l (openCell_subset_closedCell l σ hp) hTo
 have hmem:sSup S*(1+δ)∈ S:=by
  have h:=hext δ ⟨hδ.le,le_rfl⟩
  have heq:p+ sSup S • (x - p)+δ • (p+ sSup S • (x - p) - p) =
    p+(sSup S*(1+δ)) • (x - p):=by
   rw [add_sub_cancel_left,smul_smul,mul_comm δ,mul_add,mul_one,add_smul,add_assoc]
  rw [heq] at h
  exact openCell_subset_closedCell l σ h
 have:=le_csSup D5 hmem
 nlinarith
end Cells
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
lemma aR {s:Finset E} {x:E} :x∈ convexHull ℝ (s:Set E) ↔
   ∃ w:E→ℝ,(∀ v∈ s,0≤ w v)∧∑ v∈ s,w v=1∧∑ v∈ s,w v • v= x:=by
 rw [Finset.mem_convexHull];refine exists_congr fun w=>and_congr_right fun _=>and_congr_right fun hw=>?_
 rw [Finset.centerMass_eq_of_sum_1 s id hw];exact Iff.rfl
lemma kV {s:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) {w w':E→ℝ} (hw:∑ v∈ s,w v=1) (hw':∑ v∈ s,w' v=1)
  (h:∑ v∈ s,w v • v=∑ v∈ s,w' v • v):∀ v∈ s,w v= w' v:=by
 have hw₁:∑ i:s,w i=1:=by
  rw [Finset.sum_coe_sort s w]
  exact hw
 have hw₂:∑ i:s,w' i=1:=by
  rw [Finset.sum_coe_sort s w']
  exact hw'
 have key:=(hs.affineCombination_eq_iff_eq (s:=Finset.univ) hw₁ hw₂).mp ?_
 ·intro v hv
  exact key ⟨v,hv⟩ (Finset.mem_univ _)
 ·rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
   Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
  change ∑ i:s,w i • (i:E)=∑ i:s,w' i • (i:E)
  rw [Finset.sum_coe_sort s (fun v=>w v • v),Finset.sum_coe_sort s (fun v=>w' v • v)]
  exact h
lemma jq {s t:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (ht:t⊆ s) {v:E} (hv:v∈ s)
  (h:v∈ convexHull ℝ (t:Set E)):v∈ t:=by
 classical
 obtain ⟨w,-,hw₁,hwx⟩:=aR.mp h
 let w':E→ℝ:=fun u=>if u∈ t then w u else 0
 have tB:∑ u∈ s,w' u=1:=by
  simp only [w']
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr ht]
  exact hw₁
 have D6:∑ u∈ s,w' u • u= v:=by
  simp only [w',ite_smul,zero_smul]
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr ht]
  exact hwx
 let δ:E→ℝ:=fun u=>if u= v then 1 else 0
 have hδ₁:∑ u∈ s,δ u=1:=by simp [δ,hv]
 have hδx:∑ u∈ s,δ u • u= v:=by simp [δ,ite_smul,hv]
 have Qb:=kV hs tB hδ₁ (D6.trans hδx.symm) v hv
 by_contra hvt
 simp [w',δ,hvt] at Qb
def bU (s:Finset E):Set E:={x | ∃ w:E→ℝ,(∀ v∈ s,0 < w v)∧∑ v∈ s,w v=1∧∑ v∈ s,w v • v= x}
lemma aW (s:Finset E) :
  bU s⊆ convexHull ℝ (s:Set E):=by rintro x ⟨w,hw₀,hw₁,hwx⟩;exact aR.mpr ⟨w,fun v hv=>(hw₀ v hv).le,hw₁,hwx⟩
lemma fF {s:Finset E} {x:E}
  (hx:x∈ convexHull ℝ (s:Set E)):∃ t⊆ s,t.Nonempty∧ x∈ bU t:=by
 classical
 obtain ⟨w,hw₀,hw₁,hwx⟩:=aR.mp hx
 refine ⟨s.filter fun v=>0 < w v,Finset.filter_subset _ _,?_,w,
  fun v hv=>(Finset.mem_filter.mp hv).2,?_,?_⟩
 ·by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty,Finset.filter_eq_empty_iff] at hne
  have h0:∑ v∈ s,w v=0:=
   Finset.sum_eq_zero fun v hv=>le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
  linarith
 ·rw [←hw₁]
  exact Finset.sum_filter_of_ne fun v hv hne=>lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
 ·rw [←hwx]
  refine Finset.sum_filter_of_ne fun v hv hne=>lt_of_le_of_ne (hw₀ v hv) fun h=>hne ?_
  rw [←h,zero_smul]
lemma lV {s t u:Finset E} (ht:AffineIndependent ℝ ((↑):t→ E)) (hu:u⊆ t) (hs:(s:Set E)⊆ convexHull ℝ (t:Set E)) {x:E} (hx:x∈ bU s)
  (hxu:x∈ convexHull ℝ (u:Set E)):(s:Set E)⊆ convexHull ℝ (u:Set E):=by
 classical
 obtain ⟨w,hw₀,hw₁,hwx⟩:=hx
 have hμ:∀ v∈ s,∃ μ:E→ℝ,(∀ q∈ t,0≤μ q)∧∑ q∈ t,μ q=1∧∑ q∈ t,μ q • q= v:=
  fun v hv=>aR.mp (hs hv)
 choose! μ hμ₀ hμ₁ hμv using hμ
 let ν:E→ℝ:=fun q=>∑ v∈ s,w v*μ v q
 have Q8:∀ q∈ t,0≤ν q:=fun q hq=>
  Finset.sum_nonneg fun v hv=>mul_nonneg (hw₀ v hv).le (hμ₀ v hv q hq)
 have hν₁:∑ q∈ t,ν q=1:=by
  simp only [ν]
  rw [Finset.sum_comm,←hw₁]
  refine Finset.sum_congr rfl fun v hv=>?_
  rw [←Finset.mul_sum,hμ₁ v hv,mul_one]
 have key:∀ v∈ s,∀ (a:ℝ) (y:E),∑ q∈ t,μ v q • q= y →
   a • y=∑ q∈ t,(a*μ v q) • q:=by
  rintro v _ a y rfl
  rw [Finset.smul_sum]
  simp_rw [mul_smul]
 have Qc:∑ q∈ t,ν q • q= x:=by
  simp only [ν,Finset.sum_smul]
  rw [Finset.sum_comm,←hwx]
  exact Finset.sum_congr rfl fun v hv=>(key v hv (w v) v (hμv v hv)).symm
 obtain ⟨ω,-,hω₁,Qd⟩:=aR.mp hxu
 let ω':E→ℝ:=fun q=>if q∈ u then ω q else 0
 have Od:∑ q∈ t,ω' q=1:=by
  simp only [ω']
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hu]
  exact hω₁
 have Oe:∑ q∈ t,ω' q • q= x:=by
  simp only [ω',ite_smul,zero_smul]
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hu]
  exact Qd
 have heq:=kV ht hν₁ Od (Qc.trans Oe.symm)
 have hμzero:∀ v∈ s,∀ q∈ t,q∉ u→μ v q=0:=by
  intro v hv q hq Ij
  have h0:∑ v'∈ s,w v'*μ v' q=0:=by
   have:=heq q hq
   simp only [ν,ω',Ij,ite_false] at this
   exact this
  have hall:=(Finset.sum_eq_zero_iff_of_nonneg fun v' hv'=>
   mul_nonneg (hw₀ v' hv').le (hμ₀ v' hv' q hq)).mp h0 v hv
  rcases mul_eq_zero.mp hall with h | h
  ·exact absurd h (hw₀ v hv).ne'
  ·exact h
 intro v hv
 refine aR.mpr
  ⟨μ v,fun q hq=>hμ₀ v hv q (hu hq),?_,?_⟩
 ·exact (Finset.sum_subset hu fun q hq Ij=>hμzero v hv q hq Ij).trans (hμ₁ v hv)
 ·exact (Finset.sum_subset hu fun q hq Ij=>by
   rw [hμzero v hv q hq Ij,zero_smul]).trans (hμv v hv)
lemma e9 {s t₁ t₂:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (ht₁:t₁⊆ s) (ht₂:t₂⊆ s) {x:E}
  (hx₁:x∈ bU t₁) (hx₂:x∈ convexHull ℝ (t₂:Set E)):t₁⊆ t₂:=by
 have h:=lV hs ht₂
  ((subset_convexHull ℝ _).trans (convexHull_mono (Finset.coe_subset.mpr ht₁))) hx₁ hx₂
 intro v hv;exact jq hs ht₂ (ht₁ hv) (h (Finset.mem_coe.mpr hv))
lemma qA {s t₁ t₂:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (ht₁:t₁⊆ s) (ht₂:t₂⊆ s) {x:E} (hx₁:x∈ bU t₁) (hx₂:x∈ bU t₂):t₁= t₂:=
 Finset.Subset.antisymm
  (e9 hs ht₁ ht₂ hx₁ (aW _ hx₂))
  (e9 hs ht₂ ht₁ hx₂ (aW _ hx₁))
lemma j9 (K:Geometry.SimplicialComplex ℝ E) {x:E}
  (hx:x∈ K.space):∃ t∈ K.faces,x∈ bU t:=by obtain ⟨s,hs,hxs⟩:=K.mem_space_iff.mp hx;obtain ⟨t,hts,htne,hxt⟩:=fF hxs;exact ⟨t,K.down_closed hs hts htne,hxt⟩
lemma bY (K:Geometry.SimplicialComplex ℝ E) {s t:Finset E} (ht:t∈ K.faces) (hs:s∈ K.faces) {x:E} (hx:x∈ bU t)
  (hxs:x∈ convexHull ℝ (s:Set E)):t⊆ s:=by
 classical
 have hx':x∈ convexHull ℝ ((t∩ s:Finset E):Set E):=by
  rw [Finset.coe_inter]
  exact K.inter_subset_convexHull ht hs ⟨aW t hx,hxs⟩
 exact (e9 (K.indep ht) (Finset.Subset.refl t) Finset.inter_subset_left hx hx').trans Finset.inter_subset_right
open Classical in
noncomputable def weights (s:Finset E) (x:E):E→ℝ:=
 if h:x∈ convexHull ℝ (s:Set E) then
  Classical.choose (aR.mp h)
 else 0
lemma yJ {s:Finset E} {x:E} (hx:x∈ convexHull ℝ (s:Set E)) :(∀ v∈ s,0≤ weights s x v)∧∑ v∈ s,weights s x v=1 ∧
   ∑ v∈ s,weights s x v • v= x:=by rw [weights,dite_eq_left hx];exact Classical.choose_spec (aR.mp hx)
lemma weights_nonneg {s:Finset E} {x:E} (hx:x∈ convexHull ℝ (s:Set E)) {v:E} (hv:v∈ s):0≤ weights s x v:=(yJ hx).1 v hv
lemma d7 {s:Finset E} {x:E} (hx:x∈ convexHull ℝ (s:Set E)) :∑ v∈ s,weights s x v=1:=(yJ hx).2.1
lemma c8 {s:Finset E} {x:E} (hx:x∈ convexHull ℝ (s:Set E)) :∑ v∈ s,weights s x v • v= x:=(yJ hx).2.2
lemma kW {s:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) {x:E} (hx:x∈ convexHull ℝ (s:Set E)) {w:E→ℝ} (hw:∑ v∈ s,w v=1) (hwx:∑ v∈ s,w v • v= x):∀ v∈ s,weights s x v= w v:=kV hs (d7 hx) hw ((c8 hx).trans hwx.symm)
lemma wX {s:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) {a b:E} (ha:a∈ convexHull ℝ (s:Set E)) (hb:b∈ convexHull ℝ (s:Set E)) {α β:ℝ} (hα:0≤α) (hβ:0≤β) (hab:α+β=1) :
  ∀ v∈ s,weights s (α • a+β • b) v=α* weights s a v+β* weights s b v:=by
 have hmem:α • a+β • b∈ convexHull ℝ (s:Set E):=(convex_convexHull ℝ _) ha hb hα hβ hab;refine kW hs hmem ?_ ?_
 ·rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,d7 ha,
   d7 hb,mul_one,mul_one,hab]
 ·simp_rw [add_smul,mul_smul];rw [Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,c8 ha,c8 hb]
lemma tZ {s t:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (ht:t⊆ s) {x:E} (hx:x∈ convexHull ℝ (s:Set E)) :
  x∈ bU t↔∀ v∈ s,0 < weights s x v↔ v∈ t:=by
 classical
 constructor
 ·rintro ⟨w,hw₀,hw₁,hwx⟩ v hv
  let w':E→ℝ:=fun u=>if u∈ t then w u else 0
  have tB:∑ u∈ s,w' u=1:=by
   simp only [w']
   rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr ht]
   exact hw₁
  have D6:∑ u∈ s,w' u • u= x:=by
   simp only [w',ite_smul,zero_smul]
   rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr ht]
   exact hwx
  rw [kW hs hx tB D6 v hv]
  by_cases hvt:v∈ t
  ·simp [w',hvt,hw₀ v hvt]
  ·simp [w',hvt]
 ·intro h
  refine ⟨weights s x,fun v hv=>(h v (ht hv)).mpr hv,?_,?_⟩
  ·rw [←d7 hx]
   exact Finset.sum_subset ht fun v hv hvt=>
    le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv)
  ·refine (Finset.sum_subset ht fun v hv hvt=>?_).trans (c8 hx)
   rw [le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv),zero_smul]
lemma jr {s:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) {x:E} (hx:x∈ convexHull ℝ (s:Set E)) :
  x∈ bU s↔∀ v∈ s,0 < weights s x v:=by rw [tZ hs (Finset.Subset.refl s) hx];exact forall₂_congr fun v hv=>⟨fun h=>h.mpr hv,fun h=>⟨fun _=>hv,fun _=>h⟩⟩
lemma kN [DecidableEq E] {ι:Type*} {S:Finset ι} {f:ι→ E} (hf:Set.InjOn f S) {x:E} :x∈ bU (S.image f) ↔
   ∃ l:ι→ℝ,(∀ i∈ S,0 < l i)∧∑ i∈ S,l i=1∧∑ i∈ S,l i • f i= x:=by
 classical
 constructor
 ·rintro ⟨w,hw₀,hw₁,hwx⟩
  refine ⟨w∘ f,fun i hi=>hw₀ _ (Finset.mem_image_of_mem f hi),?_,?_⟩
  ·rw [←hw₁,Finset.sum_image fun i hi j hj h=>hf hi hj h]
   rfl
  ·rw [←hwx,Finset.sum_image fun i hi j hj h=>hf hi hj h]
   rfl
 ·rintro ⟨l,hl₀,hl₁,hlx⟩
  let w:E→ℝ:=fun p=>∑ i∈ S.filter fun i=>f i= p,l i
  have hw:∀ i∈ S,w (f i)= l i:=by
   intro i hi
   have hfilter:(S.filter fun j=>f j= f i)={i}:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h=>hf h.1 hi h.2,fun h=>by subst h; exact ⟨hi,rfl⟩⟩
   simp only [w,hfilter,Finset.sum_singleton]
  refine ⟨w,?_,?_,?_⟩
  ·intro p hp
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
   rw [hw i hi]
   exact hl₀ i hi
  ·rw [Finset.sum_image fun i hi j hj h=>hf hi hj h,←hl₁]
   exact Finset.sum_congr rfl fun i hi=>hw i hi
  ·rw [Finset.sum_image fun i hi j hj h=>hf hi hj h,←hlx]
   exact Finset.sum_congr rfl fun i hi=>by rw [hw i hi]
end aD.Topology.aE
end
section
open Finset
namespace aD.Topology.SimplicialComplex
variable {ι:Type*}
def link [DecidableEq ι] (K:PreAbstractSimplicialComplex ι) (s:Finset ι) :
  PreAbstractSimplicialComplex ι where
 faces:={t | t.Nonempty∧ Disjoint s t∧ s∪ t∈ K}
 isRelLowerSet_faces:=by
  intro t ht;refine ⟨ht.1,?_⟩;intro u hut hu;refine ⟨hu,ht.2.1.mono_right hut,?_⟩
  exact (K.isRelLowerSet_faces ht.2.2).2 (union_subset_union_right hut)
   (hu.mono subset_union_right)
lemma z5 [DecidableEq ι] (K:PreAbstractSimplicialComplex ι) (s:Finset ι) :
  link K s≤ K:=by intro t ht;exact (K.isRelLowerSet_faces ht.2.2).2 subset_union_right ht.1
instance [DecidableEq ι] (K:PreAbstractSimplicialComplex ι) [Finite K.faces] (s:Finset ι):Finite (link K s).faces:=Set.Finite.to_subtype ((Set.toFinite K.faces).subset (z5 K s))
noncomputable section
variable (K:PreAbstractSimplicialComplex ι) [Finite K.faces]
end
end aD.Topology.SimplicialComplex
end
section
noncomputable section
namespace aD.Topology.SimplicialComplex
variable {ι:Type*} (K:PreAbstractSimplicialComplex ι) (s:Finset ι)
section Geometry
variable {𝕜 E:Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
 (K:Geometry.SimplicialComplex 𝕜 E) (s:Finset E)
end Geometry
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace aD.Topology.SimplicialComplex
variable {𝕜 E:Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
 [DecidableEq E] (K:Geometry.SimplicialComplex 𝕜 E) (s:Finset E)
def aO:Geometry.SimplicialComplex 𝕜 E where
 toPreAbstractSimplicialComplex:=link K.toPreAbstractSimplicialComplex s
 indep ht:=K.indep (z5 K.toPreAbstractSimplicialComplex s ht)
 inter_subset_convexHull ht hu:=K.inter_subset_convexHull
  (z5 K.toPreAbstractSimplicialComplex s ht)
  (z5 K.toPreAbstractSimplicialComplex s hu)
lemma yT:aO K s≤ K:=z5 K.toPreAbstractSimplicialComplex s
instance DJ [Finite K.faces]:Finite (aO K s).faces:=inferInstanceAs (Finite (link K.toPreAbstractSimplicialComplex s).faces)
lemma cw (p:E) (t:Finset E) :
  t∈(aO K {p}).faces↔ t.Nonempty∧ p∉ t∧ insert p t∈ K.faces:=by change (t.Nonempty∧ Disjoint {p} t∧{p}∪ t∈ K.faces)↔_;simp only [Finset.disjoint_singleton_left,Finset.singleton_union]
end aD.Topology.SimplicialComplex
end
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
 (K:Geometry.SimplicialComplex ℝ E)
lemma qo {s t:Finset E} :t∈(SimplicialComplex.aO K s).faces ↔ t.Nonempty∧ Disjoint s t∧ s∪ t∈ K.faces:=Iff.rfl
lemma qK (s:Finset E) :(SimplicialComplex.aO K s).faces⊆ K.faces:=SimplicialComplex.yT K s
lemma u9 {v:E} {s:Finset E} (hv:v∉ s) :SimplicialComplex.aO K (insert v s) =
   SimplicialComplex.aO (SimplicialComplex.aO K {v}) s:=by
 ext t;rw [qo,qo,SimplicialComplex.cw];constructor
 ·rintro ⟨hne,hdisj,hmem⟩;have hvt:v∉ t:=Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v s);refine ⟨hne,hdisj.mono_left (Finset.subset_insert v s),hne.mono Finset.subset_union_right,?_,?_⟩
  ·intro h;rcases Finset.mem_union.mp h with h | h
   ·exact hv h
   ·exact hvt h
  ·rwa [Finset.insert_union] at hmem
 ·rintro ⟨hne,hdisj,-,Oi,hmem⟩;refine ⟨hne,?_,?_⟩
  ·rw [Finset.disjoint_insert_left];exact ⟨fun h=>Oi (Finset.mem_union_right s h),hdisj⟩
  ·rwa [Finset.insert_union]
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
def bR (K' K:Geometry.SimplicialComplex ℝ E):Prop:=
 K'.space= K.space ∧
  ∀ s∈ K'.faces,∃ t∈ K.faces,convexHull ℝ (s:Set E)⊆ convexHull ℝ (t:Set E)
namespace bR
variable {K K' K'':Geometry.SimplicialComplex ℝ E}
lemma gI (h:bR K' K):K'.space= K.space:=h.1
lemma fG (h:bR K' K) {s:Finset E} (hs:s∈ K'.faces) :∃ t∈ K.faces,convexHull ℝ (s:Set E)⊆ convexHull ℝ (t:Set E):=h.2 s hs
lemma trans (h₁:bR K'' K') (h₂:bR K' K):bR K'' K:=by
 refine ⟨h₁.1.trans h₂.1,fun s hs=>?_⟩
 obtain ⟨t,ht,hst⟩:=h₁.fG hs;obtain ⟨u,hu,htu⟩:=h₂.fG ht;exact ⟨u,hu,hst.trans htu⟩
end bR
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
lemma oB {α β:Type*} [DecidableEq β] {f:α→β} {d:Finset α}
  {g:Finset β} (hg:g⊆ d.image f):(d.filter fun a=>f a∈ g).image f= g:=by
 ext p;constructor
 ·intro hp;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp;exact (Finset.mem_filter.mp ha).2
 ·intro hp;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp (hg hp);exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩,rfl⟩
variable {E:Type*} [AddCommGroup E] [Module ℝ E]

section Derived
variable (K:Geometry.SimplicialComplex ℝ E) {c:Finset E→ E}
 (hc:∀ s∈ K.faces,c s∈ bU s)
include hc
end Derived
lemma jV {s:Finset E} (hs:s.Nonempty) :
  s.centroid ℝ id∈ bU s:=by
 have hcard:(0:ℝ) < s.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr hs);refine ⟨fun _=>(s.card:ℝ)⁻¹,fun v _=>inv_pos.mpr hcard,?_,?_⟩
 ·rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hcard.ne']
 ·rw [Finset.centroid_def,Finset.affineCombination_eq_linear_combination _ _ _
   (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
  exact Finset.sum_congr rfl fun v _=>by rw [Finset.centroidWeights_apply]; rfl
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
lemma qu {ι:Type*} {σ τ:ι→ SignType} (h:f4 σ τ)
  (hne:σ≠τ):∃ k,τ k≠0∧σ k=0:=by
 by_contra hcon;push Not at hcon;apply hne;funext k;rcases h k with h1 | h1
 ·exact h1
 ·by_cases hτ:τ k=0
  ·rw [h1,hτ]
  ·exact absurd h1 (hcon k hτ)
section EH
variable {ι:Type*} [Fintype ι]
def jM (σ:ι→ SignType):Finset ι:=Finset.univ.filter fun k=>σ k≠0
lemma vh {σ:ι→ SignType} {k:ι}:k∈ jM σ↔σ k≠0:=by simp [jM]
lemma yW {σ τ:ι→ SignType} (h:f4 σ τ) :
  jM σ⊆ jM τ:=by
 intro k hk;rw [vh] at hk ⊢;rcases h k with h1 | h1
 ·rw [←h1];exact hk
 ·exact absurd h1 hk
lemma f4.rH {σ τ:ι→ SignType} (h:f4 σ τ)
  (hs:jM τ⊆ jM σ):σ=τ:=by
 funext k;rcases h k with h1 | h1
 ·exact h1
 ·by_cases hτ:τ k=0
  ·rw [h1,hτ]
  ·exact absurd h1 (vh.mp (hs (vh.mpr hτ)))
lemma n6 {σ τ:ι→ SignType} (h:f4 σ τ) (hne:σ≠τ) :jM σ ⊂ jM τ:=Finset.ssubset_iff_subset_ne.mpr ⟨yW h,fun heq=>hne (h.rH heq.ge)⟩
end EH
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma z6 {p y:E} {a:ℝ} (ha:a < 1)
  (h:p= a • p+(1 - a) • y):y= p:=by
 have h1:0 < 1 - a:=sub_pos.mpr ha
 have h2:(1 - a) • y=(1 - a) • p:=by
  have h3:p - a • p=(1 - a) • y:=(sub_eq_iff_eq_add').mpr h
  rw [←h3,sub_smul,one_smul]
 exact smul_right_injective E h1.ne' h2
variable {ι:Type*} (l:ι→ E →ᵃ[ℝ] ℝ) (P:Set E)
def jt:Prop:=∀ x∈ P,closedCell l (signVec l x)⊆ P
def oM:Set (ι→ SignType):={σ | ∃ x∈ P,signVec l x=σ}
lemma qQ {x:E} (hx:x∈ P):signVec l x∈ oM l P:=⟨x,hx,rfl⟩
open Classical in
noncomputable def Bz (σ:ι→ SignType):E:=if h:∃ x∈ P,signVec l x=σ then Classical.choose h else 0
lemma EI {σ:ι→ SignType} (hσ:σ∈ oM l P) :
  Bz l P σ∈ P∧ Bz l P σ∈ openCell l σ:=by have h:∃ x∈ P,signVec l x=σ:=hσ;rw [Bz,dite_eq_left h];exact Classical.choose_spec h
lemma kB (hP:jt l P) {σ:ι→ SignType}
  (hσ:σ∈ oM l P):closedCell l σ⊆ P:=by obtain ⟨x,hx,rfl⟩:=hσ;exact hP x hx
def eE (d:Finset (ι→ SignType)):Prop:=(∀ σ∈ d,σ∈ oM l P)∧∀ σ∈ d,∀ τ∈ d,f4 σ τ∨ f4 τ σ
namespace eE
variable {l P} {d:Finset (ι→ SignType)}
lemma mem_cells (h:eE l P d) {σ:ι→ SignType} (hσ:σ∈ d):σ∈ oM l P:=h.1 σ hσ
lemma le_or_le (h:eE l P d) {σ τ:ι→ SignType} (hσ:σ∈ d) (hτ:τ∈ d) :f4 σ τ∨ f4 τ σ:=h.2 σ hσ τ hτ
lemma mono (h:eE l P d) {d':Finset (ι→ SignType)} (hd':d'⊆ d) :eE l P d':=⟨fun σ hσ=>h.1 σ (hd' hσ),fun σ hσ τ hτ=>h.2 σ (hd' hσ) τ (hd' hτ)⟩
lemma singleton {σ:ι→ SignType} (hσ:σ∈ oM l P):eE l P {σ}:=
 ⟨fun τ hτ=>by
   rw [Finset.mem_singleton] at hτ;exact hτ▸ hσ,
  fun τ hτ τ' hτ'=>by
   rw [Finset.mem_singleton] at hτ hτ';exact Or.inl (hτ▸ hτ'▸ f4.refl _)⟩
lemma exists_top [Finite ι] (h:eE l P d) (hd:d.Nonempty) :
  ∃ u∈ d,∀ σ∈ d,f4 σ u:=by
 cases nonempty_fintype ι;obtain ⟨u,hu,hmax⟩:=d.exists_max_image (fun σ=>(jM σ).card) hd
 refine ⟨u,hu,fun σ hσ=>?_⟩
 rcases h.le_or_le hσ hu with h1 | h1
 ·exact h1
 ·have heq:jM σ⊆ jM u:=(Finset.eq_of_subset_of_card_le (yW h1) (hmax σ hσ)).ge;rw [h1.rH heq];exact f4.refl _
end eE
lemma oH {σ τ:ι→ SignType} (h:f4 σ τ)
  (hne:σ≠τ) {y:E} (hy:y∈ closedCell l σ):y∉ openCell l τ:=by obtain ⟨k,Qe,Qg⟩:=qu h hne;intro Io;have h1:l k y=0:=kM l hy Qg;have h2:SignType.sign (l k y)=τ k:=congrFun Io k;rw [h1,sign_zero] at h2;exact Qe h2.symm
lemma eJ [DecidableEq (ι→ SignType)] {d:Finset (ι→ SignType)}
  {u:ι→ SignType} (hu:u∈ d)
  (h:d.erase u=∅):d={u}:=
 Finset.eq_singleton_iff_unique_mem.mpr ⟨hu,fun σ hσ=>by
  by_contra hne;exact Finset.notMem_empty σ (h▸ Finset.mem_erase.mpr ⟨hne,hσ⟩)⟩
lemma Bn {p x z:E} {a:ℝ} (ha:a < 1) (hz:x= a • p+(1 - a) • z) :
  z= p+(1 - a)⁻¹ • (x - p):=by
 have h1:0 < 1 - a:=sub_pos.mpr ha
 rw [hz]
 have h2:a • p+(1 - a) • z - p=(1 - a) • (z - p):=by
  simp only [smul_sub,sub_smul,one_smul]
  abel
 rw [h2,smul_smul,inv_mul_cancel₀ h1.ne',one_smul,add_sub_cancel]
section
variable [FiniteDimensional ℝ E]
lemma rV (hP:jt l P) (hPc:IsCompact P) {σ:ι→ SignType} (hσ:σ∈ oM l P):IsCompact (closedCell l σ):=hPc.of_isClosed_subset (isClosed_closedCell l σ) (kB l P hP hσ)
end
structure kS where
 point:(ι→ SignType)→ E
 Dx:∀ σ∈ oM l P,point σ∈ P∧ point σ∈ openCell l σ
noncomputable def jX:kS l P where
 point:=Bz l P
 Dx:=fun _ hσ=>EI l P hσ
namespace kS
variable {l P} (c:kS l P)
lemma lW {σ:ι→ SignType} (hσ:σ∈ oM l P) :c.point σ∈ openCell l σ:=(c.Dx σ hσ).2
lemma vZ {σ τ:ι→ SignType} (hσ:σ∈ oM l P) (h:f4 σ τ) :c.point σ∈ closedCell l τ:=CJ l h (openCell_subset_closedCell l σ (c.lW hσ))
lemma injOn:Set.InjOn c.point (oM l P):=by
 intro σ hσ τ hτ h;by_contra hne
 exact Set.disjoint_left.mp (w8 l hne) (c.lW hσ)
  (h▸ c.lW hτ)
lemma xg {d:Finset (ι→ SignType)} (hd:eE l P d) :Set.InjOn c.point (d:Set (ι→ SignType)):=c.injOn.mono fun _ hσ=>hd.mem_cells (Finset.mem_coe.mp hσ)
variable (l P)
lemma m9 [DecidableEq E] {d:Finset (ι→ SignType)} (hd:eE l P d) {u:ι→ SignType} (htop:∀ σ∈ d,f4 σ u) :
  convexHull ℝ ((d.image c.point:Finset E):Set E)⊆ closedCell l u:=by
 refine convexHull_min (fun p hp=>?_) (w9 l u)
 obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hp);exact c.vZ (hd.mem_cells hσ) (htop σ hσ)
section AO
variable [Finite ι]
lemma wJ {d:Finset (ι→ SignType)} (hd:eE l P d) {m:(ι→ SignType)→ℝ} (hm₀:∑ σ∈ d,m σ=0)
  (hmx:∑ σ∈ d,m σ • c.point σ=0):∀ σ∈ d,m σ=0:=by
 classical
 by_contra hcon
 push Not at hcon
 obtain ⟨σ₀,hσ₀,Oj⟩:=hcon
 set S:=d.filter fun σ=>m σ≠0 with QW
 have hSne:S.Nonempty:=⟨σ₀,Finset.mem_filter.mpr ⟨hσ₀,Oj⟩⟩
 have hS:eE l P S:=hd.mono (Finset.filter_subset _ _)
 obtain ⟨s₀,hs₀,MW⟩:=hS.exists_top hSne
 have KY:m s₀≠0:=(Finset.mem_filter.mp hs₀).2
 have Fo:∑ σ∈ S,m σ=0:=by
  rw [←hm₀]
  exact Finset.sum_filter_of_ne fun σ _ h=>h
 have K3:∑ σ∈ S,m σ • c.point σ=0:=by
  rw [←hmx]
  exact Finset.sum_filter_of_ne fun σ _ h h0=>h (by rw [h0,zero_smul])
 by_cases hrest:(S.erase s₀).Nonempty
 ·obtain ⟨s₁,hs₁,AQ⟩:=(hS.mono (Finset.erase_subset s₀ S)).exists_top hrest
  obtain ⟨k,hk₀,hk₁⟩:=qu (MW s₁ (Finset.mem_of_mem_erase hs₁))
   (Finset.ne_of_mem_erase hs₁)
  have hl:∀ q:E,(l k).linear q= l k q - l k 0:=fun q=>by
   have h:=(l k).linearMap_vsub q 0
   rwa [vsub_eq_sub,sub_zero,vsub_eq_sub] at h
  have hlin:∑ σ∈ S,m σ* l k (c.point σ)=0:=by
   have h:=congrArg (l k).linear K3
   rw [map_sum,map_zero] at h
   simp_rw [map_smul,hl,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,Fo,zero_mul,sub_zero] at h
   exact h
  have hzero:∀ σ∈ S.erase s₀,l k (c.point σ)=0:=fun σ hσ=>
   kM l (c.vZ (hS.mem_cells (Finset.mem_of_mem_erase hσ)) (AQ σ hσ)) hk₁
  rw [←Finset.add_sum_erase S _ hs₀,
   Finset.sum_eq_zero fun σ hσ=>by rw [hzero σ hσ,mul_zero],add_zero] at hlin
  have hlk:l k (c.point s₀)≠0:=by
   intro h0
   have h:=congrFun (c.lW (hS.mem_cells hs₀)) k
   change SignType.sign (l k (c.point s₀))= s₀ k at h
   rw [h0,sign_zero] at h
   exact hk₀ h.symm
  exact KY ((mul_eq_zero.mp hlin).resolve_right hlk)
 ·rw [Finset.not_nonempty_iff_eq_empty] at hrest
  rw [eJ hs₀ hrest,Finset.sum_singleton] at Fo
  exact KY Fo
variable [DecidableEq E]
lemma mL [DecidableEq (ι→ SignType)] {d:Finset (ι→ SignType)} (hd:eE l P d) {u:ι→ SignType} (hu:u∈ d) (htop:∀ σ∈ d,f4 σ u) {w:(ι→ SignType)→ℝ} (hw₀:∀ σ∈ d,0 < w σ) (hw₁:∑ σ∈ d,w σ=1) (hrest:(d.erase u).Nonempty) :∃ y:E,w u < 1∧∑ σ∈ d,w σ • c.point σ= w u • c.point u+(1 - w u) • y ∧
   y∈ closedCell l u∧ y∉ openCell l u∧ y∈ bU ((d.erase u).image c.point):=by
 have hpos:0 < ∑ σ∈ d.erase u,w σ:=Finset.sum_pos (fun σ hσ=>hw₀ σ (Finset.mem_of_mem_erase hσ)) hrest
 have hsum:∑ σ∈ d.erase u,w σ=1 - w u:=by rw [Finset.sum_erase_eq_sub hu,hw₁]
 have hlt:w u < 1:=by linarith
 have h1:0 < 1 - w u:=sub_pos.mpr hlt
 have hy:(1 - w u)⁻¹ • ∑ σ∈ d.erase u,w σ • c.point σ =
   ∑ σ∈ d.erase u,(w σ / (1 - w u)) • c.point σ:=by simp_rw [div_eq_inv_mul,mul_smul];rw [Finset.smul_sum]
 have hw':∑ σ∈ d.erase u,w σ / (1 - w u)=1:=by simp_rw [div_eq_mul_inv];rw [←Finset.sum_mul,hsum,mul_inv_cancel₀ h1.ne']
 have hmem:∀ s:ι→ SignType,(∀ σ∈ d.erase u,f4 σ s) →
   (1 - w u)⁻¹ • ∑ σ∈ d.erase u,w σ • c.point σ∈ closedCell l s:=by
  intro s hs;rw [hy]
  exact (w9 l s).sum_mem (fun σ hσ=>div_nonneg (hw₀ σ (Finset.mem_of_mem_erase hσ)).le h1.le) hw'
   fun σ hσ=>c.vZ (hd.mem_cells (Finset.mem_of_mem_erase hσ)) (hs σ hσ)
 obtain ⟨s₁,hs₁,AQ⟩:=(hd.mono (Finset.erase_subset u d)).exists_top hrest
 refine ⟨(1 - w u)⁻¹ • ∑ σ∈ d.erase u,w σ • c.point σ,hlt,?_,
  hmem u fun σ hσ=>htop σ (Finset.mem_of_mem_erase hσ),?_,?_⟩
 ·rw [←Finset.add_sum_erase d _ hu,smul_smul,mul_inv_cancel₀ h1.ne',one_smul]
 ·exact oH l
   (htop s₁ (Finset.mem_of_mem_erase hs₁)) (Finset.ne_of_mem_erase hs₁) (hmem s₁ AQ)
 ·rw [kN (c.xg (hd.mono (Finset.erase_subset u d)))]
  exact ⟨fun σ=>w σ / (1 - w u),
   fun σ hσ=>div_pos (hw₀ σ (Finset.mem_of_mem_erase hσ)) h1,hw',hy.symm⟩
lemma yZ {d:Finset (ι→ SignType)} (hd:eE l P d) {u:ι→ SignType} (hu:u∈ d) (htop:∀ σ∈ d,f4 σ u) {x:E}
  (hx:x∈ bU (d.image c.point)):x∈ openCell l u:=by
 classical
 obtain ⟨w,hw₀,hw₁,hwx⟩:=(kN (c.xg hd)).mp hx
 by_cases hrest:(d.erase u).Nonempty
 ·obtain ⟨y,hlt,hdecomp,hyc,-,-⟩:=mL l P c hd hu htop hw₀ hw₁ hrest
  rw [←hwx,hdecomp]
  exact wC l (c.lW (hd.mem_cells hu)) hyc (hw₀ u hu)
   (sub_pos.mpr hlt).le (by ring)
 ·rw [Finset.not_nonempty_iff_eq_empty] at hrest
  rw [eJ hu hrest,Finset.sum_singleton] at hwx hw₁
  rw [←hwx,hw₁,one_smul]
  exact c.lW (hd.mem_cells hu)
omit [DecidableEq E] in
lemma D7 {d d':Finset (ι→ SignType)} (hd:eE l P d) (hd':eE l P d') {u:ι→ SignType} (hu:u∈ d) (htop:∀ σ∈ d,f4 σ u) (hu':u∈ d') (B6:∀ σ∈ d',f4 σ u) {w w':(ι→ SignType)→ℝ} (hw₀:∀ σ∈ d,0 < w σ) (hw₁:∑ σ∈ d,w σ=1) (Dp:∀ σ∈ d',0 < w' σ) (tB:∑ σ∈ d',w' σ=1)
  (heq:∑ σ∈ d,w σ • c.point σ=∑ σ∈ d',w' σ • c.point σ):w u= w' u:=by
 classical
 have hp:c.point u∈ openCell l u:=c.lW (hd.mem_cells hu)
 by_cases hrest:(d.erase u).Nonempty
 ·by_cases s9:(d'.erase u).Nonempty
  ·obtain ⟨y,hlt,Dq,hyc,hyo,-⟩:=mL l P c hd hu htop hw₀ hw₁ hrest
   obtain ⟨y',hlt',B7,Ol,D4,-⟩:=
    mL l P c hd' hu' B6 Dp tB s9
   have hy:=Bn hlt Dq
   have hy':=Bn hlt' (heq.trans B7)
   have hT:=ED l hp (inv_pos.mpr (sub_pos.mpr hlt)) (inv_pos.mpr (sub_pos.mpr hlt'))
    (by rw [←hy]; exact hyc) (by rw [←hy']; exact Ol) (by rw [←hy]; exact hyo)
    (by rw [←hy']; exact D4)
   have:=inv_inj.mp hT
   linarith
  ·exfalso
   rw [Finset.not_nonempty_iff_eq_empty] at s9
   rw [eJ hu' s9,Finset.sum_singleton] at heq tB
   rw [tB,one_smul] at heq
   obtain ⟨y,hlt,Dq,-,hyo,-⟩:=mL l P c hd hu htop hw₀ hw₁ hrest
   rw [heq] at Dq
   apply hyo
   rw [z6 hlt Dq]
   exact hp
 ·rw [Finset.not_nonempty_iff_eq_empty] at hrest
  rw [eJ hu hrest,Finset.sum_singleton] at heq hw₁
  rw [hw₁,one_smul] at heq
  by_cases s9:(d'.erase u).Nonempty
  ·exfalso
   obtain ⟨y',hlt',B7,-,D4,-⟩:=
    mL l P c hd' hu' B6 Dp tB s9
   rw [←heq] at B7
   apply D4
   rw [z6 hlt' B7]
   exact hp
  ·rw [Finset.not_nonempty_iff_eq_empty] at s9
   rw [eJ hu' s9,Finset.sum_singleton] at tB
   rw [hw₁,tB]
lemma uj :∀ (n:ℕ) {d d':Finset (ι→ SignType)},d.card≤ n→ eE l P d → eE l P d'→ d.Nonempty→ d'.Nonempty→∀ {x:E},x∈ bU (d.image c.point)→ x∈ bU (d'.image c.point) →
     d= d':=by
 classical
 intro n
 induction n with
 | zero=>
  intro d d' hcard _ _ hne _ _ _ _
  exact absurd (Finset.card_pos.mpr hne) (by omega)
 | succ n ih=>
  intro d d' hcard hd hd' hne hne' x hx hx'
  obtain ⟨u,hu,htop⟩:=hd.exists_top hne
  obtain ⟨u',hu',B6⟩:=hd'.exists_top hne'
  have huu':u= u':=by
   by_contra Fp
   exact Set.disjoint_left.mp (w8 l Fp)
    (yZ l P c hd hu htop hx) (yZ l P c hd' hu' B6 hx')
  subst huu'
  obtain ⟨w,hw₀,hw₁,hwx⟩:=(kN (c.xg hd)).mp hx
  obtain ⟨w',Dp,tB,D6⟩:=(kN (c.xg hd')).mp hx'
  have heq:=hwx.trans D6.symm
  have hwu:=D7 l P c hd hd' hu htop hu' B6 hw₀ hw₁ Dp tB heq
  by_cases hrest:(d.erase u).Nonempty
  ·obtain ⟨y,hlt,Dq,-,-,hy⟩:=mL l P c hd hu htop hw₀ hw₁ hrest
   have s9:(d'.erase u).Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [eJ hu' h,Finset.sum_singleton] at tB
    linarith
   obtain ⟨y',-,B7,-,-,hy'⟩:=mL l P c hd' hu' B6 Dp tB s9
   have hyy':y= y':=by
    have h:=Dq.symm.trans (heq.trans B7)
    rw [←hwu] at h
    exact smul_right_injective E (sub_pos.mpr hlt).ne' (add_left_cancel h)
   have hcard':(d.erase u).card≤ n:=by
    rw [Finset.card_erase_of_mem hu]
    omega
   have:=ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
    hrest s9 hy (hyy'▸ hy')
   rw [←Finset.insert_erase hu,←Finset.insert_erase hu',this]
  ·rw [Finset.not_nonempty_iff_eq_empty] at hrest
   have hd1:=eJ hu hrest
   have hw1:w u=1:=by
    rw [hd1,Finset.sum_singleton] at hw₁
    exact hw₁
   have hemp:d'.erase u=∅:=by
    by_contra Fp
    have h0:∑ σ∈ d'.erase u,w' σ=0:=by
     rw [Finset.sum_erase_eq_sub hu',tB,←hwu,hw1,sub_self]
    exact absurd h0 (Finset.sum_pos (fun σ hσ=>Dp σ (Finset.mem_of_mem_erase hσ))
     (Finset.nonempty_iff_ne_empty.mpr Fp)).ne'
   rw [hd1,eJ hu' hemp]
lemma wL {d d':Finset (ι→ SignType)} (hd:eE l P d) (hd':eE l P d') (hne:d.Nonempty) (hne':d'.Nonempty) {x:E} (hx:x∈ bU (d.image c.point)) (hx':x∈ bU (d'.image c.point)):d= d':=uj l P c d.card le_rfl hd hd' hne hne' hx hx'
lemma zo {d:Finset (ι→ SignType)} (hd:eE l P d) :
  AffineIndependent ℝ ((↑):((d.image c.point:Finset E):Set E)→ E):=by
 classical
 have hind:AffineIndependent ℝ fun σ:d=>c.point σ:=by
  rw [affineIndependent_iff_of_fintype];intro w hw hvs;rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs;let m:(ι→ SignType)→ℝ:=fun σ=>if h:σ∈ d then w ⟨σ,h⟩ else 0
  have hm:∀ i:d,m i= w i:=fun i=>by simp [m,i.2]
  have hm₀:∑ σ∈ d,m σ=0:=by rw [←Finset.sum_coe_sort d m];simp_rw [hm];exact hw
  have hmx:∑ σ∈ d,m σ • c.point σ=0:=by
   rw [←Finset.sum_coe_sort d (fun σ=>m σ • c.point σ)]
   simp_rw [hm];exact hvs
  intro i;rw [←hm i];exact wJ l P c hd hm₀ hmx i i.2
 have hrange:Set.range (fun σ:d=>c.point σ) =
   ((d.image c.point:Finset E):Set E):=by ext y;simp [Finset.coe_image]
 have h:=hind.range;rwa [hrange] at h
def rJ:Set (Finset E):={f | ∃ d:Finset (ι→ SignType),eE l P d∧ d.Nonempty∧ f= d.image c.point}
omit [Finite ι] in
lemma qL :
  IsRelLowerSet (rJ l P c) Finset.Nonempty:=by
 rintro f ⟨d,hd,hne,rfl⟩;refine ⟨hne.image _,fun g hgf hg=>?_⟩
 refine ⟨d.filter fun σ=>c.point σ∈ g,hd.mono (Finset.filter_subset _ _),?_,
  (oB hgf).symm⟩
 obtain ⟨p,hp⟩:=hg;obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp (hgf hp);exact ⟨σ,Finset.mem_filter.mpr ⟨hσ,hp⟩⟩
lemma wM {f:Finset E} (hf:f∈ rJ l P c) :
  AffineIndependent ℝ ((↑):f→ E):=by obtain ⟨d,hd,-,rfl⟩:=hf;exact zo l P c hd
lemma wN {f g:Finset E} (hf:f∈ rJ l P c) (hg:g∈ rJ l P c) :
  convexHull ℝ (f:Set E)∩ convexHull ℝ (g:Set E)⊆ convexHull ℝ ((f:Set E)∩ g):=by
 obtain ⟨d,hd,hne,rfl⟩:=hf
 obtain ⟨d',hd',hne',rfl⟩:=hg
 rintro x ⟨hxf,hxg⟩
 obtain ⟨T,hTf,Om,hxT⟩:=fF hxf
 obtain ⟨T',N5,MY,hxT'⟩:=fF hxg
 rw [←oB hTf] at hxT
 rw [←oB N5] at hxT'
 have Qj:(d.filter fun σ=>c.point σ∈ T).Nonempty:=by
  obtain ⟨p,hp⟩:=Om
  obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp (hTf hp)
  exact ⟨σ,Finset.mem_filter.mpr ⟨hσ,hp⟩⟩
 have Oo:(d'.filter fun σ=>c.point σ∈ T').Nonempty:=by
  obtain ⟨p,hp⟩:=MY
  obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp (N5 hp)
  exact ⟨σ,Finset.mem_filter.mpr ⟨hσ,hp⟩⟩
 have heq:=wL l P c (hd.mono (Finset.filter_subset _ _))
  (hd'.mono (Finset.filter_subset _ _)) Qj Oo hxT hxT'
 refine convexHull_mono ?_ (aW _ hxT)
 intro p hp
 obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hp)
 refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ)),?_⟩
 rw [heq] at hσ
 exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ))
def derived:Geometry.SimplicialComplex ℝ E where
 faces:=rJ l P c
 isRelLowerSet_faces:=qL l P c
 indep hf:=wM l P c hf
 inter_subset_convexHull hf hg:=wN l P c hf hg
lemma AS:(derived l P c).faces.Finite:=by
 classical
 cases nonempty_fintype ι
 refine Set.Finite.subset (Set.Finite.image (fun d:Finset (ι→ SignType)=>d.image c.point)
  (Set.toFinite (univ:Set (Finset (ι→ SignType))))) ?_
 rintro f ⟨d,-,-,rfl⟩
 exact ⟨d,mem_univ d,rfl⟩
variable [FiniteDimensional ℝ E]
omit [DecidableEq E] in
lemma Ck (hP:jt l P) (hPc:IsCompact P) {x:E} (hx:x∈ P) :x= c.point (signVec l x) ∨ ∃ (a b:ℝ) (y:E),0≤ a∧0 < b∧ a+ b=1∧ y∈ P ∧ f4 (signVec l y) (signVec l x)∧ signVec l y≠ signVec l x ∧
    x= a • c.point (signVec l x)+ b • y:=by
 have hσ:signVec l x∈ oM l P:=qQ l P hx;have hp:c.point (signVec l x)∈ openCell l (signVec l x):=c.lW hσ;by_cases hxp:x= c.point (signVec l x)
 ·exact Or.inl hxp
 ·right;have hxc:x∈ closedCell l (signVec l x):=openCell_subset_closedCell l _ (AH l x)
  obtain ⟨T,hT1,hyc,hyo⟩:=wI l
   (rV l P hP hPc hσ) hp hxc hxp
  have hT:0 < T:=by linarith
  refine ⟨1 - T⁻¹,T⁻¹,c.point (signVec l x)+ T • (x - c.point (signVec l x)),
   ?_,inv_pos.mpr hT,by ring,kB l P hP hσ hyc,hyc,?_,?_⟩
  ·rw [sub_nonneg];exact inv_le_one_of_one_le₀ hT1
  ·intro heq;exact hyo ((Cn l).mpr heq)
  ·rw [smul_add,smul_smul,inv_mul_cancel₀ hT.ne',one_smul,sub_smul,one_smul];abel
section zL
variable [Fintype ι]
lemma Bq (hP:jt l P) (hPc:IsCompact P) :∀ (n:ℕ) {x:E},x∈ P→(jM (signVec l x)).card≤ n → ∃ d:Finset (ι→ SignType),eE l P d∧ d.Nonempty ∧ (∀ σ∈ d,f4 σ (signVec l x)) ∧
    x∈ convexHull ℝ ((d.image c.point:Finset E):Set E):=by
 have z7:∀ {x:E},x∈ P→ x= c.point (signVec l x) →
   ∃ d:Finset (ι→ SignType),eE l P d∧ d.Nonempty ∧
    (∀ σ∈ d,f4 σ (signVec l x)) ∧
    x∈ convexHull ℝ ((d.image c.point:Finset E):Set E):=by
  intro x hx hxp
  refine ⟨{signVec l x},eE.singleton (qQ l P hx),
   Finset.singleton_nonempty _,fun σ hσ=>?_,?_⟩
  ·rw [Finset.mem_singleton] at hσ
   exact hσ▸ f4.refl _
  ·rw [Finset.image_singleton,Finset.coe_singleton]
   exact subset_convexHull ℝ _ (Set.mem_singleton_iff.mpr hxp)
 intro n
 induction n with
 | zero=>
  intro x hx hcard
  rcases Ck l P c hP hPc hx with h | ⟨a,b,y,-,-,-,-,hle,hne,-⟩
  ·exact z7 hx h
  ·exfalso
   have:=Finset.card_lt_card (n6 hle hne)
   omega
 | succ n ih=>
  intro x hx hcard
  rcases Ck l P c hP hPc hx with h | ⟨a,b,y,ha,hb,hab,hy,hle,hne,hxy⟩
  ·exact z7 hx h
  ·have hcard':(jM (signVec l y)).card≤ n:=by
    have:=Finset.card_lt_card (n6 hle hne)
    omega
   obtain ⟨d₁,hd₁,hne₁,AQ,Oq⟩:=ih hy hcard'
   refine ⟨insert (signVec l x) d₁,⟨fun σ hσ=>?_,fun σ hσ τ hτ=>?_⟩,
    Finset.insert_nonempty _ _,fun σ hσ=>?_,?_⟩
   ·rcases Finset.mem_insert.mp hσ with EZ | hσ
    ·rw [EZ]
     exact qQ l P hx
    ·exact hd₁.mem_cells hσ
   ·rcases Finset.mem_insert.mp hσ with EZ | hσ<;>
     rcases Finset.mem_insert.mp hτ with N6 | hτ
    ·rw [EZ,N6]
     exact Or.inl (f4.refl _)
    ·rw [EZ]
     exact Or.inr ((AQ τ hτ).trans hle)
    ·rw [N6]
     exact Or.inl ((AQ σ hσ).trans hle)
    ·exact hd₁.le_or_le hσ hτ
   ·rcases Finset.mem_insert.mp hσ with EZ | hσ
    ·rw [EZ]
     exact f4.refl _
    ·exact (AQ σ hσ).trans hle
   ·have hmem:a • c.point (signVec l x)+ b • y ∈
      convexHull ℝ (((insert (signVec l x) d₁).image c.point:Finset E):Set E):=by
     refine (convex_convexHull ℝ _) ?_ ?_ ha hb.le hab
     ·exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
       (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
     ·exact convexHull_mono (Finset.coe_subset.mpr
       (Finset.image_subset_image (Finset.subset_insert _ _))) Oq
    rw [←hxy] at hmem
    exact hmem
end zL
lemma zF (hP:jt l P) (hPc:IsCompact P) {x:E} (hx:x∈ P) :∃ d:Finset (ι→ SignType),eE l P d∧ d.Nonempty ∧ (∀ σ∈ d,f4 σ (signVec l x)) ∧
   x∈ convexHull ℝ ((d.image c.point:Finset E):Set E):=by cases nonempty_fintype ι;exact Bq l P c hP hPc _ hx le_rfl
lemma DK (hP:jt l P) (hPc:IsCompact P) :
  (derived l P c).space= P:=by
 apply Subset.antisymm
 ·intro x hx;obtain ⟨f,⟨d,hd,hne,rfl⟩,hxf⟩:=(derived l P c).mem_space_iff.mp hx;obtain ⟨u,hu,htop⟩:=hd.exists_top hne
  exact kB l P hP (hd.mem_cells hu)
   (m9 l P c hd htop hxf)
 ·intro x hx;obtain ⟨d,hd,hne,-,hxd⟩:=zF l P c hP hPc hx;exact (derived l P c).convexHull_subset_space ⟨d,hd,hne,rfl⟩ hxd
lemma y3 (hP:jt l P) (hPc:IsCompact P) {C:Set E} (hC:jt l C) (K4:C⊆ P) :
  C=⋃ s∈{s∈(derived l P c).faces | convexHull ℝ (s:Set E)⊆ C},
   convexHull ℝ (s:Set E):=by
 apply Subset.antisymm
 ·intro x hx;obtain ⟨d,hd,hne,htop,hxd⟩:=zF l P c hP hPc (K4 hx)
  refine mem_biUnion (s:={s∈(derived l P c).faces | convexHull ℝ (s:Set E)⊆ C})
   (t:=fun s:Finset E=>convexHull ℝ (s:Set E)) ⟨⟨d,hd,hne,rfl⟩,?_⟩ hxd
  exact (m9 l P c hd htop).trans (hC x hx)
 ·exact iUnion₂_subset fun s hs=>hs.2
end AO
end kS
section AO
variable [Finite ι]
variable [DecidableEq E]
def n7:Set (Finset E):={f | ∃ d:Finset (ι→ SignType),eE l P d∧ d.Nonempty∧ f= d.image (Bz l P)}
omit [Finite ι] in
lemma vk :IsRelLowerSet (n7 l P) Finset.Nonempty:=kS.qL l P (jX l P)
lemma zO {f:Finset E} (hf:f∈ n7 l P) :AffineIndependent ℝ ((↑):f→ E):=kS.wM l P (jX l P) hf
lemma zP {f g:Finset E} (hf:f∈ n7 l P) (hg:g∈ n7 l P) :convexHull ℝ (f:Set E)∩ convexHull ℝ (g:Set E)⊆ convexHull ℝ ((f:Set E)∩ g):=kS.wN l P (jX l P) hf hg
def wA:Geometry.SimplicialComplex ℝ E where
 faces:=n7 l P
 isRelLowerSet_faces:=vk l P
 indep hf:=zO l P hf
 inter_subset_convexHull hf hg:=zP l P hf hg
lemma y4:(wA l P).faces.Finite:=kS.AS l P (jX l P)
variable [FiniteDimensional ℝ E]
section zL
variable [Fintype ι]
end zL
lemma Cc (hP:jt l P) (hPc:IsCompact P) :(wA l P).space= P:=kS.DK l P (jX l P) hP hPc
lemma v5 (hP:jt l P) (hPc:IsCompact P) {C:Set E} (hC:jt l C) (K4:C⊆ P) :
  C=⋃ s∈{s∈(wA l P).faces | convexHull ℝ (s:Set E)⊆ C},
   convexHull ℝ (s:Set E):=kS.y3 l P (jX l P) hP hPc hC K4
end AO
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma oO (K' K:Geometry.SimplicialComplex ℝ E) (kC:K'.space= K.space) (h:∀ t∈ K.faces,convexHull ℝ (t:Set E) =
   ⋃ s∈{s∈ K'.faces | convexHull ℝ (s:Set E)⊆ convexHull ℝ (t:Set E)},
    convexHull ℝ (s:Set E)):bR K' K:=by
 refine ⟨kC,fun f hf=>?_⟩
 have hx:(f.centroid ℝ id)∈ bU f:=jV (K'.nonempty_of_mem_faces hf);have hxK:f.centroid ℝ id∈ K.space:=kC▸ K'.convexHull_subset_space hf (aW f hx);obtain ⟨t,ht,hxt⟩:=K.mem_space_iff.mp hxK;rw [h t ht] at hxt;obtain ⟨f',⟨hf',hf't⟩,hxf'⟩:=mem_iUnion₂.mp hxt;refine ⟨t,ht,?_⟩;exact (convexHull_mono (Finset.coe_subset.mpr (bY K' hf hf' hx hxf'))).trans hf't
variable [FiniteDimensional ℝ E]
lemma j5 {J:Type*} [Finite J] (C:J→ Set E) (hC:∀ j,fq (C j)) :∃ K:Geometry.SimplicialComplex ℝ E,K.faces.Finite∧ K.space=⋃ j,C j ∧
   ∀ j,C j=⋃ s∈{s∈ K.faces | convexHull ℝ (s:Set E)⊆ C j},
    convexHull ℝ (s:Set E):=by
 classical
 choose κ hκ L c Ot using fun j=>(hC j).2
 have:=hκ
 let l:(Σ j,κ j)→ E →ᵃ[ℝ] ℝ:=fun p=>
  (L p.1 p.2).toAffineMap - AffineMap.const ℝ E (c p.1 p.2)
 have hl:∀ (p:Σ j,κ j) (x:E),l p x= L p.1 p.2 x - c p.1 p.2:=fun p x=>by
  simp [l]
 have hcell:∀ j,jt l (C j):=by
  intro j x hx y hy
  rw [Ot j] at hx ⊢
  intro k
  have hxk:l ⟨j,k⟩ x≤0:=by
   rw [hl]
   linarith [hx k]
  have hyk:=(jP l).mp hy ⟨j,k⟩
  have hsign:SignType.sign (l ⟨j,k⟩ x)=0∨ SignType.sign (l ⟨j,k⟩ x)=-1:=by
   rcases hxk.lt_or_eq with h | h
   ·exact Or.inr (sign_eq_neg_one_iff.mpr h)
   ·exact Or.inl (sign_eq_zero_iff.mpr h)
  have Ou:l ⟨j,k⟩ y≤0:=by
   rcases hsign with h | h
   ·exact (hyk.1 h).le
   ·exact hyk.2.2 h
  rw [hl] at Ou
  linarith
 have hP:jt l (⋃ j,C j):=by
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp hx
  exact (hcell j x hj).trans (subset_iUnion C j)
 have hPc:IsCompact (⋃ j,C j):=isCompact_iUnion fun j=>(hC j).1
 refine ⟨wA l (⋃ j,C j),y4 l _,Cc l _ hP hPc,
  fun j=>v5 l _ hP hPc (hcell j) (subset_iUnion C j)⟩
lemma dM.n8 {P:Set E} (hP:dM P) :
  ∃ K:Geometry.SimplicialComplex ℝ E,K.faces.Finite∧ K.space= P:=by
 classical
 obtain ⟨ι,hι,C,hC,rfl⟩:=hP
 have:=hι
 obtain ⟨K,hfin,kC,-⟩:=j5 C hC
 exact ⟨K,hfin,kC⟩
lemma jA (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {J:Type*} [Finite J] (Q:J→ Set E) (hQ:∀ j,dM (Q j)) (Ip:∀ j,Q j⊆ K.space) :∃ K':Geometry.SimplicialComplex ℝ E,bR K' K∧ K'.faces.Finite ∧
   ∀ j,Q j=⋃ s∈{s∈ K'.faces | convexHull ℝ (s:Set E)⊆ Q j},
    convexHull ℝ (s:Set E):=by
 classical
 choose κ hκ C hC Jh using hQ
 have:=hκ
 let C':K.faces ⊕ (Σ j,κ j)→ Set E:=fun p=>
  match p with
  | Sum.inl t=>convexHull ℝ ((t:Finset E):Set E)
  | Sum.inr ⟨j,i⟩=>C j i
 have hC':∀ p,fq (C' p):=by
  rintro (t | ⟨j,i⟩)
  ·exact dY _ (K.indep t.2)
  ·exact hC j i
 obtain ⟨K',hfin,kC,hunion⟩:=j5 C' hC'
 have z8:K'.space= K.space:=by
  rw [kC]
  apply Subset.antisymm
  ·refine iUnion_subset fun p=>?_
   rcases p with t | ⟨j,i⟩
   ·exact K.convexHull_subset_space t.2
   ·exact (subset_iUnion (C j) i).trans ((Jh j).symm.subset.trans (Ip j))
  ·intro x hx
   obtain ⟨t,ht,hxt⟩:=K.mem_space_iff.mp hx
   exact mem_iUnion.mpr ⟨Sum.inl ⟨t,ht⟩,hxt⟩
 refine ⟨K',oO K' K z8
  fun t ht=>hunion (Sum.inl ⟨t,ht⟩),hfin,fun j=>?_⟩
 apply Subset.antisymm
 ·intro x hx
  have hx':x∈⋃ i,C j i:=(Jh j).subset hx
  obtain ⟨i,hxi⟩:=mem_iUnion.mp hx'
  have hxi':x∈ C' (Sum.inr ⟨j,i⟩):=hxi
  rw [hunion (Sum.inr ⟨j,i⟩)] at hxi'
  obtain ⟨s,⟨hs,hsC⟩,hxs⟩:=mem_iUnion₂.mp hxi'
  exact mem_biUnion (s:={s∈ K'.faces | convexHull ℝ (s:Set E)⊆ Q j})
   (t:=fun s:Finset E=>convexHull ℝ (s:Set E))
   ⟨hs,hsC.trans ((subset_iUnion (C j) i).trans (Jh j).symm.subset)⟩ hxs
 ·exact iUnion₂_subset fun s hs=>hs.2
end aD.Topology.aE
end
section
open Set Topology Filter
namespace aD.Topology.aE
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def aY (f:E→ F) (s:Set E) (x:E):Prop:=
 ∃ (ι:Type) (_:Finite ι) (C:ι→ Set E) (A:ι→ E →ᵃ[ℝ] F),
  (∀ i,fq (C i)∧ C i⊆ s∧ EqOn f (A i) (C i))∧(⋃ i,C i)∈𝓝[s] x
def bC (f:E→ F) (s:Set E):Prop:=∀ x∈ s,aY f s x
namespace aY
variable {f:E→ F} {s t:Set E} {x:E}
lemma congr (hf:aY f s x) {g:E→ F} (hfg:EqOn g f s) :
  aY g s x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf
 exact ⟨ι,hι,C,A,fun i=>⟨(hC i).1,(hC i).2.1,
  fun y hy=>(hfg ((hC i).2.1 hy)).trans ((hC i).2.2 hy)⟩,hCx⟩
lemma Cd [FiniteDimensional ℝ E] (hf:aY f s x)
  (ht:t∈𝓝 x):aY f (s∩ t) x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf;have:=hι;obtain ⟨Q,hQ,Qk,hQx⟩:=m8 ht
 refine ⟨ι,inferInstance,fun i=>C i∩ Q,A,fun i=>⟨(hC i).1.inter hQ,
  inter_subset_inter (hC i).2.1 Qk,(hC i).2.2.mono inter_subset_left⟩,?_⟩
 rw [←iUnion_inter];exact inter_mem (nhdsWithin_mono x inter_subset_left hCx) (mem_nhdsWithin_of_mem_nhds hQx)
lemma qB (hf:aY f (s∩ t) x) (ht:t∈𝓝 x) :
  aY f s x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf;refine ⟨ι,hι,C,A,fun i=>⟨(hC i).1,(hC i).2.1.trans inter_subset_left,(hC i).2.2⟩,?_⟩
 rwa [nhdsWithin_restrict' s ht]
lemma continuousWithinAt [FiniteDimensional ℝ E] (hf:aY f s x) :
  ContinuousWithinAt f s x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf;have:=hι;have hsub:(⋃ i,C i)⊆ s:=iUnion_subset fun i=>(hC i).2.1
 have heq:𝓝[s] x=𝓝[⋃ i,C i] x:=by rw [←nhdsWithin_inter_of_mem' hCx,inter_eq_right.mpr hsub]
 have hi:∀ i,ContinuousWithinAt f (C i) x:=by
  intro i;by_cases hxi:x∈ C i
  ·exact ((A i).continuous_of_finiteDimensional.continuousWithinAt).congr
    (fun y hy=>(hC i).2.2 hy) ((hC i).2.2 hxi)
  ·exact continuousWithinAt_of_notMem_closure (by rwa [(hC i).1.isClosed.closure_eq])
 change Tendsto f (𝓝[s] x) (𝓝 (f x));rw [heq,nhdsWithin_iUnion,tendsto_iSup];exact hi
lemma comp [FiniteDimensional ℝ E] {g:F→ G} {t:Set F} (hg:aY g t (f x)) (hf:aY f s x) :
  aY (g∘ f) (s∩ f ⁻¹' t) x:=by
 have hcont:ContinuousWithinAt f (s∩ f ⁻¹' t) x:=hf.continuousWithinAt.mono inter_subset_left;obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf;obtain ⟨κ,hκ,D,B,hD,K5⟩:=hg;have:=hι;have:=hκ
 refine ⟨ι×κ,inferInstance,fun p=>C p.1∩ A p.1 ⁻¹' D p.2,
  fun p=>(B p.2).comp (A p.1),fun p=>⟨(hC p.1).1.z4 (hD p.2).1 (A p.1),?_,?_⟩,
  ?_⟩
 ·intro y hy;refine ⟨(hC p.1).2.1 hy.1,?_⟩;change f y∈ t;rw [(hC p.1).2.2 hy.1];exact (hD p.2).2.1 hy.2
 ·intro y hy;have hfy:f y= A p.1 y:=(hC p.1).2.2 hy.1;simp only [Function.comp_apply,AffineMap.comp_apply];rw [hfy];exact (hD p.2).2.2 hy.2
 ·have himg:f '' (s∩ f ⁻¹' t)⊆ t:=(image_mono inter_subset_right).trans (image_preimage_subset f t);have hpre:f ⁻¹' (⋃ j,D j)∈𝓝[s∩ f ⁻¹' t] x:=hcont.preimage_mem_nhdsWithin' (nhdsWithin_mono _ himg K5);have hC':(⋃ i,C i)∈𝓝[s∩ f ⁻¹' t] x:=nhdsWithin_mono _ inter_subset_left hCx;filter_upwards [hC',hpre] with y hy hy';obtain ⟨i,hi⟩:=mem_iUnion.mp hy;obtain ⟨j,hj⟩:=mem_iUnion.mp hy';refine mem_iUnion.mpr ⟨(i,j),hi,?_⟩;rw [mem_preimage,←(hC i).2.2 hi];exact hj
end aY
lemma gN (A:E →ᵃ[ℝ] F) {P:Set E}
  (hP:fq P):bC A P:=by
 intro x _
 exact ⟨Unit,inferInstance,fun _=>P,fun _=>A,fun _=>⟨hP,subset_rfl,fun _ _=>rfl⟩,by
  rw [iUnion_const];exact self_mem_nhdsWithin⟩
lemma vO [FiniteDimensional ℝ E] (A:E →ᵃ[ℝ] F) {u:Set E}
  (hu:IsOpen u):bC A u:=by
 intro x hx;obtain ⟨C,hC,hCu,hCx⟩:=m8 (hu.mem_nhds hx)
 exact ⟨Unit,inferInstance,fun _=>C,fun _=>A,fun _=>⟨hC,hCu,fun _ _=>rfl⟩,by
  rw [iUnion_const];exact mem_nhdsWithin_of_mem_nhds hCx⟩
lemma zQ [FiniteDimensional ℝ E] {u:Set E} (hu:IsOpen u) :bC (id:E→ E) u:=vO (AffineMap.id ℝ E) hu
lemma vq {f:E→ F} {u:Set E} (h:∀ x∈ u,∃ v,IsOpen v∧ x∈ v∧ bC f (u∩ v)) :
  bC f u:=by intro x hx;obtain ⟨v,hv,hxv,hfv⟩:=h x hx;exact (hfv x ⟨hx,hxv⟩).qB (hv.mem_nhds hxv)
namespace bC
variable {f:E→ F} {u:Set E}
lemma congr {g:E→ F} (hf:bC f u) (hfg:EqOn g f u) :bC g u:=fun x hx=>(hf x hx).congr hfg
lemma continuousOn [FiniteDimensional ℝ E] (hf:bC f u) :ContinuousOn f u:=fun x hx=>(hf x hx).continuousWithinAt
lemma comp [FiniteDimensional ℝ E] {g:F→ G} {v:Set F} (hg:bC g v) (hf:bC f u):bC (g∘ f) (u∩ f ⁻¹' v):=fun x hx=>(hg (f x) hx.2).comp (hf x hx.1)
end bC
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
def kF (K:Geometry.SimplicialComplex ℝ E) (x:E):Set E:=⋃ s∈{s∈ K.faces | x∈ convexHull ℝ (s:Set E)},convexHull ℝ (s:Set E)
lemma qW (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (x:E) :
  kF K x∈𝓝[K.space] x:=by
 set B:Set E:=⋃ s∈{s∈ K.faces | x∉ convexHull ℝ (s:Set E)},convexHull ℝ (s:Set E)
  with hBdef
 have hB:IsClosed B:=
  ((Set.toFinite K.faces).subset (Set.sep_subset _ _)).isClosed_biUnion fun s _=>
   (s.finite_toSet.isCompact_convexHull ℝ).isClosed
 have hxB:x∉ B:=by
  intro h
  rw [hBdef,mem_iUnion₂] at h
  obtain ⟨s,⟨_,hxs⟩,hx'⟩:=h
  exact hxs hx'
 have hBc:Bᶜ∈𝓝 x:=hB.isOpen_compl.mem_nhds hxB
 refine Filter.mem_of_superset (inter_mem_nhdsWithin K.space hBc) ?_
 rintro y ⟨hyK,hyB⟩
 obtain ⟨s,hs,hys⟩:=K.mem_space_iff.mp hyK
 by_cases hxs:x∈ convexHull ℝ (s:Set E)
 ·exact mem_biUnion (s:={s∈ K.faces | x∈ convexHull ℝ (s:Set E)})
   (t:=fun s=>convexHull ℝ (s:Set E)) ⟨hs,hxs⟩ hys
 ·exact absurd (mem_biUnion (s:={s∈ K.faces | x∉ convexHull ℝ (s:Set E)})
   (t:=fun s=>convexHull ℝ (s:Set E)) ⟨hs,hxs⟩ hys) hyB
lemma qC [FiniteDimensional ℝ E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:E→ F} (hf:∀ s∈ K.faces,∃ A:E →ᵃ[ℝ] F,EqOn f A (convexHull ℝ (s:Set E))) :
  bC f K.space:=by
 intro x _;unfold aY;let S:Set (Finset E):={s∈ K.faces | x∈ convexHull ℝ (s:Set E)};have hS:S.Finite:=(Set.toFinite K.faces).subset (Set.sep_subset _ _);have:=hS.to_subtype;obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin S;choose A hA using hf
 refine ⟨Fin n,inferInstance,fun i=>convexHull ℝ ((e.symm i:Finset E):Set E),
  fun i=>A _ (e.symm i).2.1,fun i=>?_,?_⟩
 ·exact ⟨dY _ (K.indep (e.symm i).2.1),
   K.convexHull_subset_space (e.symm i).2.1,hA _ _⟩
 have hunion:(⋃ i:Fin n,convexHull ℝ ((e.symm i:Finset E):Set E))= kF K x:=by rw [kF,biUnion_eq_iUnion];exact e.symm.surjective.iUnion_comp fun s:S=>convexHull ℝ ((s:Finset E):Set E)
 rw [hunion];exact qW K x
lemma pL [FiniteDimensional ℝ E] {s:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (q:E→ F) :
  ∃ A:E →ᵃ[ℝ] F,∀ v∈ s,A v= q v:=by
 classical
 obtain ⟨t,hst,hti,htop⟩:=exists_subset_affineIndependent_affineSpan_eq_top hs
 have htf:t.Finite:=(finiteDimensional_iff_setFinite ℝ hti).mp inferInstance
 have:Finite t:=htf.to_subtype
 let:Fintype t:=Fintype.ofFinite t
 let b:AffineBasis t ℝ E:=⟨((↑):t→ E),hti,by rw [Subtype.range_coe]; exact htop⟩
 refine ⟨(Finset.univ.affineCombination ℝ fun i:t=>q i).comp b.coords,fun v hv=>?_⟩
 have hvb:v= b ⟨v,hst hv⟩:=rfl
 rw [AffineMap.comp_apply]
 conv_lhs=>rw [hvb]
 refine Finset.affineCombination_of_eq_one_of_eq_zero _ _ _
  (Finset.mem_univ (⟨v,hst hv⟩:t)) ?_ ?_
 ·rw [b.coords_apply,b.coord_apply_eq]
 ·intro j _ hj
  rw [b.coords_apply,b.coord_apply_ne hj]
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma bC.jc (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:E→ F} (hf:bC f K.space) :∃ K':Geometry.SimplicialComplex ℝ E,bR K' K∧ K'.faces.Finite ∧
   ∀ s∈ K'.faces,∃ A:E →ᵃ[ℝ] F,EqOn f A (convexHull ℝ (s:Set E)):=by
 classical
 choose! ι hι C A hCA hnhds using hf
 choose! u hu using fun x (hx:x∈ K.space)=>mem_nhdsWithin.mp (hnhds x hx)
 have hcomp:IsCompact K.space:=(kH K).isCompact
 obtain ⟨t,ht,hcover⟩:=hcomp.elim_nhds_subcover u
  fun x hx=>(hu x hx).1.mem_nhds (hu x hx).2.1
 have hfin:∀ x:t,Finite (ι x):=fun x=>hι x (ht x x.2)
 let Q:(Σ x:t,ι x)→ Set E:=fun p=>C p.1 p.2
 have hQ:∀ p,dM (Q p):=fun p=>(hCA p.1 (ht p.1 p.1.2) p.2).1.jU
 have Ip:∀ p,Q p⊆ K.space:=fun p=>(hCA p.1 (ht p.1 p.1.2) p.2).2.1
 obtain ⟨K',hK',rW,hunion⟩:=jA K Q hQ Ip
 refine ⟨K',hK',rW,fun s hs=>?_⟩
 have hx₀:s.centroid ℝ id∈ bU s:=
  jV (K'.nonempty_of_mem_faces hs)
 have K6:s.centroid ℝ id∈ K.space:=
  hK'.gI▸ K'.convexHull_subset_space hs (aW s hx₀)
 obtain ⟨x,hxt,hx₀u⟩:=mem_iUnion₂.mp (hcover K6)
 have hxK:x∈ K.space:=ht x hxt
 obtain ⟨i,Ov⟩:=mem_iUnion.mp ((hu x hxK).2.2 ⟨hx₀u,K6⟩)
 have K8:s.centroid ℝ id∈ Q ⟨⟨x,hxt⟩,i⟩:=Ov
 rw [hunion ⟨⟨x,hxt⟩,i⟩] at K8
 obtain ⟨s',⟨hs',Ow⟩,MZ⟩:=mem_iUnion₂.mp K8
 have hss':s⊆ s':=bY K' hs hs' hx₀ MZ
 refine ⟨A x i,fun y hy=>(hCA x hxK i).2.2 ?_⟩
 exact Ow (convexHull_mono (Finset.coe_subset.mpr hss') hy)
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable (n:ℕ)
def DM:Pregroupoid (EuclideanSpace ℝ (Fin n)) where
 property f u:=bC f u
 comp hf hg _ _ _:=hg.comp hf
 id_mem:=zQ isOpen_univ
 locality _ h:=vq h
 congr _ hfg hf:=hf.congr fun x hx=>hfg x hx
def lP:StructureGroupoid (EuclideanSpace ℝ (Fin n)):=(DM n).groupoid
variable {n}
lemma wO {e:OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} :e∈ lP n↔ bC e e.source∧ bC e.symm e.target:=mem_groupoid_of_pregroupoid
end aD.Topology.aE
end
section
open Set Topology
open scoped Manifold
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
def aF (f:E→ F) (P:Set E) (Q:Set F):Prop:=BijOn f P Q∧ bC f P∧ bC (Function.invFunOn f P) Q
lemma o8 (ι:Type) [Fintype ι]:fq (Convexity.StdSimplex.aZ ℝ ι):=by
 refine ⟨Convexity.StdSimplex.zj ℝ ι,ι ⊕ Bool,inferInstance,
  Sum.elim (fun i=>-(LinearMap.proj i:(ι→ℝ) →ₗ[ℝ] ℝ))
   (fun b=>if b then ∑ i,(LinearMap.proj i:(ι→ℝ) →ₗ[ℝ] ℝ)
    else -∑ i,(LinearMap.proj i:(ι→ℝ) →ₗ[ℝ] ℝ)),
  Sum.elim (fun _=>0) (fun b=>if b then 1 else -1),?_⟩
 ext x;simp only [Convexity.StdSimplex.aZ,mem_ofPred_eq,Sum.forall,Sum.elim_inl,Sum.elim_inr,LinearMap.neg_apply,LinearMap.proj_apply,Bool.forall_bool,Bool.false_eq_true,ite_false,ite_true,LinearMap.sum_apply,neg_le_neg_iff];constructor
 ·rintro ⟨h0,h1⟩;exact ⟨fun i=>by linarith [h0 i],h1.ge,h1.le⟩
 ·rintro ⟨h0,h1,h2⟩;exact ⟨fun i=>by linarith [h0 i],le_antisymm h2 h1⟩
def bZ (n:ℕ):Set (Fin (n+1)→ℝ):={x | x∈ Convexity.StdSimplex.aZ ℝ (Fin (n+1))∧∃ i,x i=0}
def c9 (n:ℕ) (P:Set E):Prop:=∃ f:(Fin (n+1)→ℝ)→ E,aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+1))) P
def cO (n:ℕ) (P:Set E):Prop:=∃ f:(Fin (n+2)→ℝ)→ E,aF f (bZ (n+1)) P
lemma cO.nonempty {n:ℕ} {P:Set E} (hP:cO n P):P.Nonempty:=by obtain ⟨f,hf⟩:=hP;refine ⟨f (Pi.single (0:Fin (n+2)) 1),hf.1.mapsTo ⟨Convexity.StdSimplex.n5 ℝ _,1,?_⟩⟩;simp
universe u
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
open Classical in
noncomputable def i9 (K:Geometry.SimplicialComplex ℝ E) (x:E):Finset E:=if h:x∈ K.space then Classical.choose (j9 K h) else ∅
lemma y5 {K:Geometry.SimplicialComplex ℝ E} {x:E} (hx:x∈ K.space) :
  i9 K x∈ K.faces∧ x∈ bU (i9 K x):=by rw [i9,dite_eq_left hx];exact Classical.choose_spec (j9 K hx)
lemma jQ {K:Geometry.SimplicialComplex ℝ E} {x:E} (hx:x∈ K.space) :i9 K x∈ K.faces:=(y5 hx).1
lemma lX {K:Geometry.SimplicialComplex ℝ E} {x:E} (hx:x∈ K.space):x∈ bU (i9 K x):=(y5 hx).2
lemma iG {K:Geometry.SimplicialComplex ℝ E} {x:E} (hx:x∈ K.space):x∈ convexHull ℝ ((i9 K x:Finset E):Set E):=aW _ (lX hx)
lemma BG {K:Geometry.SimplicialComplex ℝ E} {x:E} (hx:x∈ K.space) {s:Finset E} (hs:s∈ K.faces) (hxs:x∈ convexHull ℝ (s:Set E)) :i9 K x⊆ s:=
 bY K (jQ hx) hs
  (lX hx) hxs
lemma vw [DecidableEq E] {s t:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (hts:t⊆ s) {x:E} (hxt:x∈ convexHull ℝ (t:Set E)) :
  ∀ v∈ s,weights s x v= if v∈ t then weights t x v else 0:=by
 have hxs:x∈ convexHull ℝ (s:Set E):=convexHull_mono (Finset.coe_subset.mpr hts) hxt;refine kW hs hxs ?_ ?_
 ·rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hts];exact d7 hxt
 ·simp_rw [ite_smul,zero_smul];rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hts];exact c8 hxt
lemma kd {s t:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (hts:t⊆ s) {x:E} (hxt:x∈ convexHull ℝ (t:Set E)) {v:E} (hv:v∈ t) :
  weights s x v= weights t x v:=by
 classical
 rw [vw hs hts hxt v (hts hv),ite_eq_left hv]
lemma bT {s t:Finset E} (hs:AffineIndependent ℝ ((↑):s→ E)) (hts:t⊆ s) {x:E} (hxt:x∈ convexHull ℝ (t:Set E)) {v:E} (hvs:v∈ s) (hvt:v∉ t) :
  weights s x v=0:=by
 classical
 rw [vw hs hts hxt v hvs,ite_eq_right hvt]
noncomputable def cE (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) (x:E):F:=∑ v∈ i9 K x,weights (i9 K x) x v • φ v
lemma fD (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) {s:Finset E} (hs:s∈ K.faces) {x:E} (hxs:x∈ convexHull ℝ (s:Set E)) :
  cE K φ x=∑ v∈ s,weights s x v • φ v:=by
 classical
 have hx:x∈ K.space:=K.convexHull_subset_space hs hxs
 have hts:=BG hx hs hxs
 have hxt:=iG hx
 unfold cE
 symm
 refine (Finset.sum_subset hts fun v hv hvt=>?_).symm.trans ?_
 ·rw [bT (K.indep hs) hts hxt hv hvt,zero_smul]
 ·exact Finset.sum_congr rfl fun v hv=>by
   rw [kd (K.indep hs) hts hxt hv]
lemma jF (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) {v:E}
  (hv:{v}∈ K.faces):cE K φ v=φ v:=by
 have hmem:v∈ convexHull ℝ (({v}:Finset E):Set E):=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))
 rw [fD K φ hv hmem]
 have h1:weights {v} v v=1:=by
  have:=d7 hmem
  rwa [Finset.sum_singleton] at this
 rw [Finset.sum_singleton,h1,one_smul]
lemma r3 [FiniteDimensional ℝ E] (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) {s:Finset E} (hs:s∈ K.faces) :
  ∃ A:E →ᵃ[ℝ] F,EqOn (cE K φ) A (convexHull ℝ (s:Set E)):=by
 obtain ⟨A,hA⟩:=pL (K.indep hs) φ;refine ⟨A,fun x hx=>?_⟩
 rw [fD K φ hs hx];have hw:=d7 hx;have h1:∑ v∈ s,weights s x v • v= s.affineCombination ℝ id (weights s x):=(Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm;have h2:∑ v∈ s,weights s x v • A v= s.affineCombination ℝ (A∘ id) (weights s x):=(Finset.affineCombination_eq_linear_combination s (A∘ id) (weights s x) hw).symm
 calc ∑ v∈ s,weights s x v • φ v
   = ∑ v∈ s,weights s x v • A v:=Finset.sum_congr rfl fun v hv=>by rw [hA v hv]
  _= A (∑ v∈ s,weights s x v • v):=by rw [h1,h2,Finset.map_affineCombination s id (weights s x) hw A]
  _= A x:=by rw [c8 hx]
lemma jB [FiniteDimensional ℝ E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (φ:E→ F) :bC (cE K φ) K.space:=qC K fun _ hs=>r3 K φ hs
lemma f8 [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) {s:Finset E} (hs:s∈ K.faces) {x:E} (hxs:x∈ convexHull ℝ (s:Set E)) :
  cE K φ x∈ convexHull ℝ ((s.image φ:Finset F):Set F):=by
 rw [fD K φ hs hxs]
 exact (convex_convexHull ℝ _).sum_mem (fun v hv=>weights_nonneg hxs hv) (d7 hxs)
  fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hv))
lemma qE [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (L:Geometry.SimplicialComplex ℝ F) (φ:E→ F) (hφ:∀ s∈ K.faces,s.image φ∈ L.faces) :
  MapsTo (cE K φ) K.space L.space:=fun _ hx=>
 L.convexHull_subset_space (hφ _ (jQ hx))
  (f8 K φ (jQ hx) (iG hx))
lemma qw [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (L:Geometry.SimplicialComplex ℝ F) (φ:E→ F) (ψ:F→ E) (hφ:∀ s∈ K.faces,s.image φ∈ L.faces) (hψφ:∀ s∈ K.faces,∀ v∈ s,ψ (φ v)= v)
  {x:E} (hx:x∈ K.space):cE L ψ (cE K φ x)= x:=by
 classical
 have hs:i9 K x∈ K.faces:=jQ hx
 have hxs:x∈ convexHull ℝ ((i9 K x:Finset E):Set E):=
  iG hx
 set s:=i9 K x with DY
 have hinj:∀ v∈ s,∀ w∈ s,φ v=φ w→ v= w:=fun v hv w hw h=>by
  rw [←hψφ s hs v hv,←hψφ s hs w hw,h]
 have ht:s.image φ∈ L.faces:=hφ s hs
 have hfx:cE K φ x=∑ v∈ s,weights s x v • φ v:=
  fD K φ hs hxs
 have Lb:cE K φ x∈ convexHull ℝ ((s.image φ:Finset F):Set F):=
  f8 K φ hs hxs
 have hwt:∀ u∈ s.image φ,weights (s.image φ) (cE K φ x) u= weights s x (ψ u):=by
  refine kW (L.indep ht) Lb ?_ ?_
  ·rw [Finset.sum_image hinj,←d7 hxs]
   exact Finset.sum_congr rfl fun v hv=>by rw [hψφ s hs v hv]
  ·rw [Finset.sum_image hinj,hfx]
   exact Finset.sum_congr rfl fun v hv=>by rw [hψφ s hs v hv]
 rw [fD L ψ ht Lb,Finset.sum_congr rfl fun u hu=>by rw [hwt u hu],
  Finset.sum_image hinj]
 conv_rhs=>rw [←c8 hxs]
 exact Finset.sum_congr rfl fun v hv=>by rw [hψφ s hs v hv]
lemma oP [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (L:Geometry.SimplicialComplex ℝ F) [Finite L.faces] (φ:E→ F) (ψ:F→ E) (hφ:∀ s∈ K.faces,s.image φ∈ L.faces) (hψ:∀ t∈ L.faces,t.image ψ∈ K.faces) (hψφ:∀ s∈ K.faces,∀ v∈ s,ψ (φ v)= v) (hφψ:∀ t∈ L.faces,∀ u∈ t,φ (ψ u)= u) :
  aF (cE K φ) K.space L.space:=by
 have hinv:InvOn (cE L ψ) (cE K φ) K.space L.space:=
  ⟨fun _ hx=>qw K L φ ψ hφ hψφ hx,
   fun _ hy=>qw L K ψ φ hψ hφψ hy⟩
 have hbij:BijOn (cE K φ) K.space L.space:=hinv.bijOn (qE K L φ hφ) (qE L K ψ hψ)
 refine ⟨hbij,jB K φ,
  (jB L ψ).congr fun y hy=>?_⟩
 have h1:=hbij.invOn_invFunOn
 exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (qE L K ψ hψ hy)
  ((h1.2 hy).trans (hinv.2 hy).symm)
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma jv (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) (hinj:InjOn (cE K φ) K.space) {σ:Finset E} (hσ:σ∈ K.faces) :
  InjOn φ (σ:Set E):=by
 intro v hv w hw hvw;have hv':{v}∈ K.faces:=K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v);have hw':{w}∈ K.faces:=K.down_closed hσ (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
 refine hinj (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hv))
  (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hw)) ?_
 rw [jF K φ hv',jF K φ hw',hvw]
lemma iO [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F) {σ:Finset E} (hσ:σ∈ K.faces) (hφ:InjOn φ (σ:Set E)) :cE K φ '' convexHull ℝ (σ:Set E) =
   convexHull ℝ ((σ.image φ:Finset F):Set F):=by
 apply Subset.antisymm
 ·rintro _ ⟨x,hx,rfl⟩;exact f8 K φ hσ hx
 ·intro y hy;obtain ⟨μ,hμ₀,hμ₁,N7⟩:=aR.mp hy;have hinj:∀ v∈σ,∀ w∈σ,φ v=φ w→ v= w:=fun v hv w hw h=>hφ hv hw h
  rw [Finset.sum_image hinj] at hμ₁ N7
  have hx:∑ v∈σ,μ (φ v) • v∈ convexHull ℝ (σ:Set E):=
   (convex_convexHull ℝ _).sum_mem (fun v hv=>hμ₀ _ (Finset.mem_image_of_mem φ hv)) hμ₁
    fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  refine ⟨_,hx,?_⟩;rw [fD K φ hσ hx,←N7];exact Finset.sum_congr rfl fun v hv=>by rw [kW (K.indep hσ) hx hμ₁ rfl v hv]
section Image
variable [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F)
def nO:Set (Finset F):={t | ∃ σ∈ K.faces,t=σ.image φ}
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma r8 :
  IsRelLowerSet (nO K φ) Finset.Nonempty:=by
 rintro t ⟨σ,hσ,rfl⟩;refine ⟨(K.nonempty_of_mem_faces hσ).image φ,fun g hgt hg=>?_⟩
 refine ⟨σ.filter fun v=>φ v∈ g,?_,(oB hgt).symm⟩
 refine K.down_closed hσ (Finset.filter_subset _ _) ?_;obtain ⟨u,hu⟩:=hg;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hgt hu);exact ⟨v,Finset.mem_filter.mpr ⟨hv,hu⟩⟩
lemma wY (hinj:InjOn (cE K φ) K.space) {t₁ t₂:Finset F} (h₁:t₁∈ nO K φ) (h₂:t₂∈ nO K φ) :convexHull ℝ (t₁:Set F)∩ convexHull ℝ (t₂:Set F) ⊆
   convexHull ℝ ((t₁:Set F)∩(t₂:Set F)):=by
 classical
 obtain ⟨σ₁,hσ₁,rfl⟩:=h₁
 obtain ⟨σ₂,hσ₂,rfl⟩:=h₂
 rintro y ⟨hy₁,hy₂⟩
 rw [←iO K φ hσ₁ (jv K φ hinj hσ₁)] at hy₁
 rw [←iO K φ hσ₂ (jv K φ hinj hσ₂)] at hy₂
 obtain ⟨x₁,hx₁,rfl⟩:=hy₁
 obtain ⟨x₂,hx₂,hx⟩:=hy₂
 have heq:x₂= x₁:=
  hinj (K.convexHull_subset_space hσ₂ hx₂) (K.convexHull_subset_space hσ₁ hx₁) hx
 rw [heq] at hx₂
 have hxν:x₁∈ convexHull ℝ ((σ₁∩σ₂:Finset E):Set E):=by
  rw [Finset.coe_inter]
  exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hx₁,hx₂⟩
 have hν:σ₁∩σ₂∈ K.faces:=by
  refine K.down_closed hσ₁ Finset.inter_subset_left ?_
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne,Finset.coe_empty,convexHull_empty] at hxν
  exact hxν
 rw [←Finset.coe_inter]
 exact convexHull_mono (Finset.coe_subset.mpr (Finset.image_inter_subset φ σ₁ σ₂))
  (f8 K φ hν hxν)
variable (hind:∀ σ∈ K.faces,AffineIndependent ℝ ((↑):{u // u∈σ.image φ}→ F))
 (hinj:InjOn (cE K φ) K.space)
def ko:Geometry.SimplicialComplex ℝ F where
 faces:=nO K φ
 isRelLowerSet_faces:=r8 K φ
 indep:=by rintro t ⟨σ,hσ,rfl⟩;exact hind σ hσ
 inter_subset_convexHull h₁ h₂:=wY K φ hinj h₁ h₂
lemma lG [Finite K.faces] :
  (ko K φ hind hinj).faces.Finite:=by
 refine ((Set.toFinite K.faces).image fun σ=>σ.image φ).subset ?_
 rintro t ⟨σ,hσ,rfl⟩;exact ⟨σ,hσ,rfl⟩
lemma pN :
  (ko K φ hind hinj).space= cE K φ '' K.space:=by
 apply Subset.antisymm
 ·intro y hy;obtain ⟨t,⟨σ,hσ,rfl⟩,hyt⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hy;rw [←iO K φ hσ (jv K φ hinj hσ)] at hyt;obtain ⟨x,hx,rfl⟩:=hyt;exact ⟨x,K.convexHull_subset_space hσ hx,rfl⟩
 ·rintro _ ⟨x,hx,rfl⟩;exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_,⟨_,jQ hx,rfl⟩,f8 K φ (jQ hx) (iG hx)⟩
lemma n9 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Finite K.faces] :
  aF (cE K φ) K.space (ko K φ hind hinj).space:=by
 classical
 have:Finite (ko K φ hind hinj).faces:=
  (lG K φ hind hinj).to_subtype
 let V:Set E:={v | {v}∈ K.faces}
 have hV:∀ v∈ V,v∈ K.space:=fun v hv=>
  K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
 have hφV:InjOn φ V:=by
  intro v hv w hw hvw
  refine hinj (hV v hv) (hV w hw) ?_
  rw [jF K φ hv,jF K φ hw,hvw]
 have Fv:∀ σ∈ K.faces,∀ v∈σ,v∈ V:=fun σ hσ v hv=>
  K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
 have hψφ:∀ σ∈ K.faces,∀ v∈σ,Function.invFunOn φ V (φ v)= v:=fun σ hσ v hv=>
  hφV.leftInvOn_invFunOn (Fv σ hσ v hv)
 refine oP K (ko K φ hind hinj) φ
  (Function.invFunOn φ V) (fun σ hσ=>⟨σ,hσ,rfl⟩) ?_ hψφ ?_
 ·rintro t ⟨σ,hσ,rfl⟩
  rw [Finset.image_image]
  have:σ.image (Function.invFunOn φ V∘φ)=σ.image id:=
   Finset.image_congr fun v hv=>hψφ σ hσ v hv
  rw [this,Finset.image_id]
  exact hσ
 ·rintro t ⟨σ,hσ,rfl⟩ u hu
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
  rw [hψφ σ hσ v hv]
end Image
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def iz (p:E) (S:Set E):Prop:=∀ x∈ S,∀ y∈ S,∀ t:ℝ,0 < t→ y= p+ t • (x - p)→ y= x
lemma dS (p x:E) (s:ℝ):p+ s • (x - p)=(1 - s) • p+ s • x:=by simp only [sub_smul,one_smul,smul_sub];abel
lemma g5 [DecidableEq E] {p:E} {τ:Finset E} {w:E} (hw:w∈ convexHull ℝ ((insert p τ:Finset E):Set E))
  (hwp:w≠ p):∃ s:ℝ,0 < s∧ p+ s • (w - p)∈ convexHull ℝ (τ:Set E):=by
 by_cases hpτ:p∈τ
 ·rw [Finset.insert_eq_of_mem hpτ] at hw;exact ⟨1,one_pos,by rwa [one_smul,add_sub_cancel]⟩
 obtain ⟨μ,hμ₀,hμ₁,Iq⟩:=aR.mp hw;rw [Finset.sum_insert hpτ] at hμ₁ Iq;have JG:0≤∑ v∈τ,μ v:=Finset.sum_nonneg fun v hv=>hμ₀ v (Finset.mem_insert_of_mem hv)
 have hlt:μ p < 1:=by
  refine lt_of_le_of_ne (by linarith) fun h1=>hwp ?_
  have hzero:∀ v∈τ,μ v=0:=by
   refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv=>hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
   linarith
  rw [←Iq,h1,one_smul,Finset.sum_eq_zero fun v hv=>by rw [hzero v hv,zero_smul],
   add_zero]
 set s:ℝ:=(1 - μ p)⁻¹ with hs;have Iv:0 < s:=inv_pos.mpr (by linarith)
 have hs1:s*(1 - μ p)=1:=inv_mul_cancel₀ (by linarith)
 refine ⟨s,Iv,aR.mpr ⟨fun v=>s*μ v,
  fun v hv=>mul_nonneg Iv.le (hμ₀ v (Finset.mem_insert_of_mem hv)),?_,?_⟩⟩
 ·rw [←Finset.mul_sum];have:∑ v∈τ,μ v=1 - μ p:=by linarith
  rw [this,hs1]
 ·have h1:s • (1 - μ p) • p= p:=by rw [smul_smul,hs1,one_smul]
  simp_rw [mul_smul];rw [←Finset.smul_sum,←Iq]
  calc s • ∑ v∈τ,μ v • v
    = p - s • (1 - μ p) • p+ s • ∑ v∈τ,μ v • v:=by rw [h1,sub_self,zero_add]
   _= p+ s • (μ p • p+∑ v∈τ,μ v • v - p):=by simp only [smul_sub,smul_add,sub_smul,one_smul];abel
open Classical in
noncomputable def dO (p:E) (S:Set E) (w:E):ℝ:=if h:∃ t:ℝ,0 < t∧ p+ t • (w - p)∈ S then Classical.choose h else 1
noncomputable def d5 (p:E) (S:Set E) (w:E):E:=p+ dO p S w • (w - p)
lemma oQ (p:E) (S:Set E) (w:E):0 < dO p S w:=by
 unfold dO;split_ifs with h
 ·exact (Classical.choose_spec h).1
 ·exact one_pos
lemma z9 {p:E} {S:Set E} {w:E}
  (h:∃ t:ℝ,0 < t∧ p+ t • (w - p)∈ S):d5 p S w∈ S:=by unfold d5 dO;rw [dite_eq_left h];exact (Classical.choose_spec h).2
lemma nZ (p:E) (S:Set E) (w:E) :
  d5 p S w - p= dO p S w • (w - p):=by rw [d5,add_sub_cancel_left]
lemma iz.Bp {p:E} {S:Set E} (hS:iz p S) {w:E} {t:ℝ} (ht:0 < t) (hmem:p+ t • (w - p)∈ S) :
  p+ t • (w - p)= d5 p S w:=by have hr:=z9 ⟨t,ht,hmem⟩;have hpos:=oQ p S w;refine hS _ hr _ hmem (t / dO p S w) (div_pos ht hpos) ?_;rw [nZ,smul_smul,div_mul_cancel₀ _ hpos.ne']
structure dD (p:E) (L:Geometry.SimplicialComplex ℝ E):Prop where
 g9:p∉ L.space
 indep:∀ σ∈ L.faces,AffineIndependent ℝ ((↑):(insert p (σ:Set E):Set E)→ E)
 radial:iz p L.space
lemma qX (p:E):p∈ bU ({p}:Finset E):=⟨fun _=>1,fun _ _=>one_pos,by simp,by simp⟩
lemma iE (K:Geometry.SimplicialComplex ℝ E) {p:E} (hp:{p}∈ K.faces) {t:Finset E} (ht:t∈ K.faces) (h:p∈ convexHull ℝ (t:Set E)):p∈ t:=
 Finset.singleton_subset_iff.mp
  (bY K hp ht (qX p) h)
lemma kq [DecidableEq E] {p:E} {σ:Finset E} (k7:p∉σ) (h:AffineIndependent ℝ ((↑):{x // x∈(insert p σ:Finset E)}→ E)) :
  p∉ convexHull ℝ (σ:Set E):=fun hmem=>k7 (jq h (Finset.subset_insert p σ) (Finset.mem_insert_self p σ) hmem)
section Link
variable [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) {p:E}
lemma qM :
  p∉(SimplicialComplex.aO K {p}).space:=by intro h;obtain ⟨σ,hσ,k7⟩:=Geometry.SimplicialComplex.mem_space_iff.mp h;obtain ⟨-,Jj,hins⟩:=(SimplicialComplex.cw K p σ).mp hσ;exact kq Jj (K.indep hins) k7
lemma oa {x:E} (hx:x∈(SimplicialComplex.aO K {p}).space) {t:ℝ} (ht0:0≤ t)
  (ht1:t≤1):p+ t • (x - p)∈ K.space:=by
 obtain ⟨σ,hσ,hxσ⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hx;obtain ⟨-,-,hins⟩:=(SimplicialComplex.cw K p σ).mp hσ;refine K.convexHull_subset_space hins ?_;rw [dS]
 refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
  (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ)
  (by linarith) ht0 (by ring)
 exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)
lemma oC {x y:E} (hx:x∈(SimplicialComplex.aO K {p}).space) (hy:y∈(SimplicialComplex.aO K {p}).space) {t:ℝ} (ht0:0 < t)
  (ht1:t < 1) (hyx:y= p+ t • (x - p)):False:=by
 obtain ⟨σ,hσ,hxσ⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hx;obtain ⟨σ',hσ',Ox⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hy;obtain ⟨-,k7,hins⟩:=(SimplicialComplex.cw K p σ).mp hσ;obtain ⟨-,Jj,Fw⟩:=(SimplicialComplex.cw K p σ').mp hσ';have M4:p∈ convexHull ℝ ((insert p σ:Finset E):Set E):=subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ));have M5:x∈ convexHull ℝ ((insert p σ:Finset E):Set E):=convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ;have Fy:y∈ convexHull ℝ ((insert p σ:Finset E):Set E):=by rw [hyx,dS];exact (convex_convexHull ℝ _) M4 M5 (by linarith) ht0.le (by ring)
 have hyK:y∈ K.space:=K.convexHull_subset_space hins Fy;obtain ⟨u,hu,hyu⟩:=j9 K hyK;have hu₁:u⊆ insert p σ:=bY K hu hins hyu Fy
 have hu₂:u⊆σ':=bY K hu
  (SimplicialComplex.yT K {p} hσ') hyu Ox
 have hpu:p∉ u:=fun h=>Jj (hu₂ h)
 have pC:u⊆σ:=fun v hv=>by
  rcases Finset.mem_insert.mp (hu₁ hv) with h | h
  ·exact absurd (h▸ hv) hpu
  ·exact h
 have E0:y∈ convexHull ℝ (σ:Set E):=convexHull_mono (Finset.coe_subset.mpr pC) (aW u hyu)
 have hzero:weights (insert p σ) y p=0:=
  bT (K.indep hins) (Finset.subset_insert p σ) E0
   (Finset.mem_insert_self p σ) k7
 let w:E→ℝ:=fun v=>if v= p then 1 - t else t* weights σ x v
 have hw:∀ v∈σ,w v= t* weights σ x v:=fun v hv=>by
  simp only [w,ite_eq_right (ne_of_mem_of_not_mem hv k7)]
 have hw₁:∑ v∈ insert p σ,w v=1:=by rw [Finset.sum_insert k7,Finset.sum_congr rfl hw,←Finset.mul_sum,d7 hxσ];simp [w]
 have hwy:∑ v∈ insert p σ,w v • v= y:=by
  rw [Finset.sum_insert k7,Finset.sum_congr rfl fun v hv=>by rw [hw v hv]]
  simp_rw [mul_smul];rw [←Finset.smul_sum,c8 hxσ,hyx,dS];simp [w]
 have:=kW (K.indep hins) Fy hw₁ hwy p (Finset.mem_insert_self p σ);rw [hzero] at this;simp only [w,ite_true] at this;linarith
lemma nV :
  iz p (SimplicialComplex.aO K {p}).space:=by
 intro x hx y hy t ht hyx;rcases lt_trichotomy t 1 with h | h | h
 ·exact (oC K hx hy ht h hyx).elim
 ·rw [hyx,h,one_smul,add_sub_cancel]
 ·have hxy:x= p+ t⁻¹ • (y - p):=by rw [hyx,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,add_sub_cancel]
  exact (oC K hy hx (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ h) hxy).elim
lemma kZ :
  dD p (SimplicialComplex.aO K {p}) where
 g9:=qM K
 indep σ hσ:=by obtain ⟨-,-,hins⟩:=(SimplicialComplex.cw K p σ).mp hσ;have h:AffineIndependent ℝ ((↑):((insert p σ:Finset E):Set E)→ E):=K.indep hins;rwa [Finset.coe_insert] at h
 radial:=nV K
lemma mO (hp:{p}∈ K.faces) {y:E} (hy:y∈ kF K p) (hyp:y≠ p) :
  ∃ s:ℝ,0 < s∧ p+ s • (y - p)∈(SimplicialComplex.aO K {p}).space:=by
 obtain ⟨t,⟨ht,hpt⟩,hyt⟩:=mem_iUnion₂.mp hy;have D8:p∈ t:=iE K hp ht hpt;rw [←Finset.insert_erase D8] at hyt;obtain ⟨s,hs,hmem⟩:=g5 hyt hyp;refine ⟨s,hs,Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p,?_,hmem⟩⟩
 refine (SimplicialComplex.cw K p _).mpr
  ⟨?_,Finset.notMem_erase p t,by rwa [Finset.insert_erase D8]⟩
 by_contra hne;rw [Finset.not_nonempty_iff_eq_empty] at hne;rw [hne,Finset.coe_empty,convexHull_empty] at hmem;exact hmem
lemma nC [Finite K.faces] (hp:{p}∈ K.faces) {x:E} (hxK:∀ t:ℝ,0 < t→ t≤1→ p+ t • (x - p)∈ K.space) (hxp:x≠ p) :
  ∃ s:ℝ,0 < s∧ p+ s • (x - p)∈(SimplicialComplex.aO K {p}).space:=by
 have Fz:=qW K p
 have htend:Filter.Tendsto (fun t:ℝ=>p+ t • (x - p)) (𝓝[>] 0) (𝓝[K.space] p):=by
  rw [tendsto_nhdsWithin_iff];refine ⟨?_,?_⟩
  ·have hc:Continuous fun t:ℝ=>p+ t • (x - p):=continuous_const.add (continuous_id.smul continuous_const)
   have:=hc.tendsto 0;simp only [zero_smul,add_zero] at this;exact this.mono_left nhdsWithin_le_nhds
  ·filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht;exact hxK t ht.1 ht.2.le
 obtain ⟨t,ht,hmem⟩:=(htend.eventually_mem Fz).and eventually_mem_nhdsWithin |>.exists
 have hyp:p+ t • (x - p)≠ p:=by
  intro h
  have h0:t • (x - p)=0:=by
   have h':=congrArg (fun z=>z - p) h
   simp only [sub_self,add_sub_cancel_left] at h';exact h'
  rcases smul_eq_zero.mp h0 with h | h
  ·exact (ne_of_gt hmem) h
  ·exact hxp (sub_eq_zero.mp h)
 obtain ⟨s,hs,hmem'⟩:=mO K hp ht hyp;refine ⟨s* t,mul_pos hs hmem,?_⟩;rw [add_sub_cancel_left,smul_smul] at hmem';exact hmem'
end Link
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma kP {ι:Type*} [Finite ι] (C:ι→ Set E) (hC:∀ i,fq (C i)) {f:E→ F}
  (hf:∀ i,∃ A:E →ᵃ[ℝ] F,EqOn f A (C i)):bC f (⋃ i,C i):=by
 intro x _;obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin ι;choose A hA using hf
 refine ⟨Fin n,inferInstance,fun j=>C (e.symm j),fun j=>A (e.symm j),
  fun j=>⟨hC _,subset_iUnion C _,hA _⟩,?_⟩
 rw [e.symm.surjective.iUnion_comp C];exact self_mem_nhdsWithin
lemma aY.f5 {f:E→ F} {u v:Set E} {x:E} (hf:aY f u x) (hv:dM v) (hvu:v⊆ u) :
  aY f v x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hf;obtain ⟨κ,hκ,D,hD,rfl⟩:=hv;have:=hι;have:=hκ
 refine ⟨ι×κ,inferInstance,fun q=>C q.1∩ D q.2,fun q=>A q.1,
  fun q=>⟨(hC q.1).1.inter (hD q.2),inter_subset_right.trans (subset_iUnion D q.2),
   (hC q.1).2.2.mono inter_subset_left⟩,?_⟩
 have hU:(⋃ q:ι×κ,C q.1∩ D q.2)=(⋃ i,C i)∩⋃ j,D j:=by ext y;simp only [mem_iUnion,mem_inter_iff,Prod.exists];exact ⟨fun ⟨i,j,hi,hj⟩=>⟨⟨i,hi⟩,⟨j,hj⟩⟩,fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩=>⟨i,j,hi,hj⟩⟩
 rw [hU];exact Filter.inter_mem (nhdsWithin_mono x hvu hCx) self_mem_nhdsWithin
lemma bC.f5 {f:E→ F} {u v:Set E} (hf:bC f u) (hv:dM v) (hvu:v⊆ u) :
  bC f v:=fun x hx=>(hf x (hvu hx)).f5 hv hvu
namespace aF
variable {f:E→ F} {g:F→ G} {P:Set E} {Q:Set F} {R:Set G}
lemma bijOn (h:aF f P Q):BijOn f P Q:=h.1
lemma jo (h:aF f P Q):bC f P:=h.2.1
lemma jY (h:aF f P Q) :bC (Function.invFunOn f P) Q:=h.2.2
lemma image_eq (h:aF f P Q):f '' P= Q:=h.1.image_eq
lemma symm (h:aF f P Q):aF (Function.invFunOn f P) Q P:=by
 have hinv:InvOn (Function.invFunOn f P) f P Q:=h.1.invOn_invFunOn;have hbij:BijOn (Function.invFunOn f P) Q P:=hinv.symm.bijOn h.1.surjOn.mapsTo_invFunOn h.1.mapsTo;refine ⟨hbij,h.2.2,h.2.1.congr fun x hx=>?_⟩
 have hy:Function.invFunOn (Function.invFunOn f P) Q x∈ Q:=hbij.surjOn.mapsTo_invFunOn hx;have hxy:Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x)= x:=hbij.invOn_invFunOn.2 hx
 calc Function.invFunOn (Function.invFunOn f P) Q x
   = f (Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x)):=(hinv.2 hy).symm
  _= f x:=by rw [hxy]
lemma trans [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] (hf:aF f P Q) (hg:aF g Q R) :
  aF (g∘ f) P R:=by
 have hgf:BijOn (g∘ f) P R:=hg.1.comp hf.1;refine ⟨hgf,?_,?_⟩
 ·have h:=hg.2.1.comp hf.2.1;have hsub:P⊆ f ⁻¹' Q:=fun x hx=>hf.1.mapsTo hx
  rwa [inter_eq_left.mpr hsub] at h
 ·have h:=hf.2.2.comp hg.2.2;have hsub:R⊆ Function.invFunOn g Q ⁻¹' Q:=fun y hy=>hg.1.surjOn.mapsTo_invFunOn hy
  rw [inter_eq_left.mpr hsub] at h;refine h.congr fun z hz=>?_
  have h1:Function.invFunOn (g∘ f) P z∈ P:=hgf.surjOn.mapsTo_invFunOn hz;have h2:(g∘ f) (Function.invFunOn (g∘ f) P z)= z:=hgf.invOn_invFunOn.2 hz;have h3:Function.invFunOn g Q z∈ Q:=hg.1.surjOn.mapsTo_invFunOn hz;have h4:g (Function.invFunOn g Q z)= z:=hg.1.invOn_invFunOn.2 hz;have h5:Function.invFunOn f P (Function.invFunOn g Q z)∈ P:=hf.1.surjOn.mapsTo_invFunOn h3;have h6:f (Function.invFunOn f P (Function.invFunOn g Q z))= Function.invFunOn g Q z:=hf.1.invOn_invFunOn.2 h3;refine hgf.injOn h1 h5 ?_;simp only [Function.comp_apply] at h2 ⊢;rw [h2,h6,h4]
end aF
lemma c9.dH [FiniteDimensional ℝ F] {n:ℕ} {P:Set E} (hP:c9 n P) {f:E→ F} {Q:Set F} (hf:aF f P Q) :
  c9 n Q:=by obtain ⟨g,hg⟩:=hP;exact ⟨f∘ g,hg.trans hf⟩
lemma cO.dH [FiniteDimensional ℝ F] {n:ℕ} {P:Set E} (hP:cO n P) {f:E→ F} {Q:Set F} (hf:aF f P Q) :
  cO n Q:=by obtain ⟨g,hg⟩:=hP;exact ⟨f∘ g,hg.trans hf⟩
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma eD {t:Finset E} (ht:AffineIndependent ℝ ((↑):t→ E)) {a:E→ℝ} (h₀:∑ v∈ t,a v=0)
  (h₁:∑ v∈ t,a v • v=0):∀ v∈ t,a v=0:=by
 have h:=affineIndependent_iff.mp ht Finset.univ (fun i:t=>a i) ?_ ?_
 ·intro v hv;exact h ⟨v,hv⟩ (Finset.mem_univ _)
 ·rw [Finset.sum_coe_sort t a];exact h₀
 ·rw [Finset.sum_coe_sort t fun v=>a v • v]
  exact h₁
lemma jd {t:Finset E} (h:∀ a:E→ℝ,∑ v∈ t,a v=0→∑ v∈ t,a v • v=0→∀ v∈ t,a v=0) :
  AffineIndependent ℝ ((↑):t→ E):=by
 classical
 rw [affineIndependent_iff_of_fintype]
 intro w hw hvs
 rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
 let m:E→ℝ:=fun v=>if hv:v∈ t then w ⟨v,hv⟩ else 0
 have hm:∀ i:t,m i= w i:=fun i=>by simp [m,i.2]
 have hm₀:∑ v∈ t,m v=0:=by
  rw [←Finset.sum_coe_sort t m]
  simp_rw [hm]
  exact hw
 have hm₁:∑ v∈ t,m v • v=0:=by
  rw [←Finset.sum_coe_sort t fun v=>m v • v]
  simp_rw [hm]
  exact hvs
 intro i
 rw [←hm i]
 exact h m hm₀ hm₁ i i.2
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma wP {σ:Finset E} {μ c:E→ℝ} (hμ₀:∀ v∈σ,0≤μ v)
  (hμ₁:∑ v∈σ,μ v=1) (hc:∀ v∈σ,0 < c v):0 < ∑ v∈σ,μ v* c v:=by
 by_contra h;have hnn:0≤∑ v∈σ,μ v* c v:=Finset.sum_nonneg fun v hv=>mul_nonneg (hμ₀ v hv) (hc v hv).le
 have h0:∑ v∈σ,μ v* c v=0:=le_antisymm (not_lt.mp h) hnn;have hall:=(Finset.sum_eq_zero_iff_of_nonneg fun v hv=>mul_nonneg (hμ₀ v hv) (hc v hv).le).mp h0
 have:∑ v∈σ,μ v=0:=Finset.sum_eq_zero fun v hv=>by
  rcases mul_eq_zero.mp (hall v hv) with h | h
  ·exact h
  ·exact absurd h (hc v hv).ne'
 linarith
lemma BH {σ:Finset E} {lam c:E→ℝ} (Oy:∑ v∈σ,lam v=1) (p:E) (hS:∑ v∈σ,lam v* c v≠0) :∑ v∈σ,lam v • (p+ c v • (v - p)) = p+(∑ v∈σ,lam v* c v) •
    ((∑ v∈σ,((∑ u∈σ,lam u* c u)⁻¹*(lam v* c v)) • v) - p):=by
 have h2:(∑ v∈σ,lam v* c v) • ∑ v∈σ,((∑ u∈σ,lam u* c u)⁻¹*(lam v* c v)) • v =
   ∑ v∈σ,(lam v* c v) • v:=by
  rw [Finset.smul_sum];refine Finset.sum_congr rfl fun v _=>?_
  rw [smul_smul,mul_inv_cancel_left₀ hS]
 rw [smul_sub,h2];simp_rw [smul_add,smul_sub,smul_smul];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib];simp only [←Finset.sum_smul];rw [Oy,one_smul]
lemma qy (L':Geometry.SimplicialComplex ℝ E) (p:E) (S:Set E) {σ:Finset E} (hσ:σ∈ L'.faces) {x:E} (hx:x∈ convexHull ℝ (σ:Set E)) :∃ (T:ℝ) (z:E),0 < T∧ z∈ convexHull ℝ (σ:Set E) ∧ cE L' (d5 p S) x= p+ T • (z - p) ∧
   ∀ v∈σ,weights σ x v* dO p S v= T* weights σ z v:=by
 have JH:∀ v∈σ,0≤ weights σ x v:=fun v hv=>weights_nonneg hx hv
 have JI:∑ v∈σ,weights σ x v=1:=d7 hx;have hc_pos:∀ v,0 < dO p S v:=oQ p S;have hT:0 < ∑ v∈σ,weights σ x v* dO p S v:=wP JH JI fun v _=>hc_pos v
 have hz₀:∀ v∈σ,0≤(∑ u∈σ,weights σ x u* dO p S u)⁻¹ *
   (weights σ x v* dO p S v):=fun v hv=>mul_nonneg (inv_pos.mpr hT).le (mul_nonneg (JH v hv) (hc_pos v).le)
 have hz₁:∑ v∈σ,(∑ u∈σ,weights σ x u* dO p S u)⁻¹ *
   (weights σ x v* dO p S v)=1:=by rw [←Finset.mul_sum,inv_mul_cancel₀ hT.ne']
 have hz:∑ v∈σ,((∑ u∈σ,weights σ x u* dO p S u)⁻¹ *
   (weights σ x v* dO p S v)) • v∈ convexHull ℝ (σ:Set E):=(convex_convexHull ℝ _).sum_mem hz₀ hz₁ fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
 refine ⟨_,_,hT,hz,?_,fun v hv=>?_⟩
 ·rw [fD L' _ hσ hx];exact BH JI p hT.ne'
 ·rw [kW (L'.indep hσ) hz hz₁ rfl v hv,mul_inv_cancel_left₀ hT.ne']
lemma oR (p:E) (L':Geometry.SimplicialComplex ℝ E) (hL':dD p L') (S:Set E) :
  InjOn (cE L' (d5 p S)) L'.space:=by
 classical
 intro x₁ hx₁ x₂ hx₂ hx
 obtain ⟨σ₁,hσ₁,Lc⟩:=L'.mem_space_iff.mp hx₁
 obtain ⟨σ₂,hσ₂,Ld⟩:=L'.mem_space_iff.mp hx₂
 obtain ⟨T₁,z₁,hT₁,hz₁,he₁,hw₁⟩:=qy L' p S hσ₁ Lc
 obtain ⟨T₂,z₂,hT₂,hz₂,he₂,hw₂⟩:=qy L' p S hσ₂ Ld
 have FH:z₁∈ L'.space:=L'.convexHull_subset_space hσ₁ hz₁
 have Jk:z₂∈ L'.space:=L'.convexHull_subset_space hσ₂ hz₂
 rw [he₁,he₂,add_right_inj] at hx
 have hzz:z₂= z₁:=by
  refine hL'.radial z₁ FH z₂ Jk (T₁ / T₂) (div_pos hT₁ hT₂) ?_
  rw [div_eq_inv_mul,mul_smul,hx,smul_smul,inv_mul_cancel₀ hT₂.ne',one_smul,add_sub_cancel]
 rw [hzz] at hz₂ hw₂ hx
 have KX:T₂= T₁:=by
  have hne:z₁ - p≠0:=sub_ne_zero.mpr (ne_of_mem_of_not_mem FH hL'.g9)
  have h0:(T₁ - T₂) • (z₁ - p)=0:=by rw [sub_smul,hx,sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  ·exact (sub_eq_zero.mp h).symm
  ·exact absurd h hne
 have E3:z₁∈ convexHull ℝ ((σ₁∩σ₂:Finset E):Set E):=by
  rw [Finset.coe_inter]
  exact L'.inter_subset_convexHull hσ₁ hσ₂ ⟨hz₁,hz₂⟩
 have hc_pos:∀ v,0 < dO p S v:=oQ p S
 have hx₁':∑ v∈σ₁∩σ₂,weights σ₁ x₁ v • v= x₁:=by
  refine (Finset.sum_subset Finset.inter_subset_left fun v hv Dz=>?_).trans
   (c8 Lc)
  have h0:weights σ₁ z₁ v=0:=
   bT (L'.indep hσ₁) Finset.inter_subset_left E3 hv Dz
  have h:=hw₁ v hv
  rw [h0,mul_zero,mul_eq_zero] at h
  rcases h with h | h
  ·rw [h,zero_smul]
  ·exact absurd h (hc_pos v).ne'
 have hx₂':∑ v∈σ₁∩σ₂,weights σ₂ x₂ v • v= x₂:=by
  refine (Finset.sum_subset Finset.inter_subset_right fun v hv Dz=>?_).trans
   (c8 Ld)
  have h0:weights σ₂ z₁ v=0:=
   bT (L'.indep hσ₂) Finset.inter_subset_right E3 hv Dz
  have h:=hw₂ v hv
  rw [h0,mul_zero,mul_eq_zero] at h
  rcases h with h | h
  ·rw [h,zero_smul]
  ·exact absurd h (hc_pos v).ne'
 calc x₁=∑ v∈σ₁∩σ₂,weights σ₁ x₁ v • v:=hx₁'.symm
  _=∑ v∈σ₁∩σ₂,weights σ₂ x₂ v • v:=by
    refine Finset.sum_congr rfl fun v hv=>?_
    have hv₁:v∈σ₁:=Finset.mem_of_mem_inter_left hv
    have hv₂:v∈σ₂:=Finset.mem_of_mem_inter_right hv
    have e₁:weights σ₁ z₁ v= weights (σ₁∩σ₂) z₁ v:=
     kd (L'.indep hσ₁) Finset.inter_subset_left E3 hv
    have e₂:weights σ₂ z₁ v= weights (σ₁∩σ₂) z₁ v:=
     kd (L'.indep hσ₂) Finset.inter_subset_right E3 hv
    have h₁:=hw₁ v hv₁
    have h₂:=hw₂ v hv₂
    rw [e₁] at h₁
    rw [e₂,KX] at h₂
    rw [mul_right_cancel₀ (hc_pos v).ne' (h₁.trans h₂.symm)]
  _= x₂:=hx₂'
lemma r9 [DecidableEq E] (p:E) (L':Geometry.SimplicialComplex ℝ E) (hL':dD p L') (S:Set E) {σ:Finset E} (hσ:σ∈ L'.faces) :
  AffineIndependent ℝ ((↑):{u // u∈σ.image (d5 p S)}→ E):=by
 have hc_pos:∀ v,0 < dO p S v:=oQ p S;have CQ:∀ v∈σ,v∈ L'.space:=fun v hv=>L'.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
 have hrinj:∀ v∈σ,∀ w∈σ,d5 p S v= d5 p S w→ v= w:=by
  intro v hv w hw hvw;refine (hL'.radial v (CQ v hv) w (CQ w hw) (dO p S v / dO p S w) (div_pos (hc_pos v) (hc_pos w)) ?_).symm;have h:dO p S v • (v - p)= dO p S w • (w - p):=by rw [←nZ,←nZ,hvw]
  rw [div_eq_inv_mul,mul_smul,h,smul_smul,inv_mul_cancel₀ (hc_pos w).ne',one_smul,add_sub_cancel]
 refine jd fun a ha₀ ha₁=>?_
 rw [Finset.sum_image hrinj] at ha₀ ha₁;have k7:p∉σ:=fun h=>hL'.g9 (CQ p h)
 have hind:AffineIndependent ℝ ((↑):{x // x∈(insert p σ:Finset E)}→ E):=by have h:=hL'.indep σ hσ;rwa [←Finset.coe_insert] at h
 let b:E→ℝ:=fun v=>
  if v= p then -(∑ u∈σ,a (d5 p S u)* dO p S u)
  else a (d5 p S v)* dO p S v
 have hb:∀ v∈σ,b v= a (d5 p S v)* dO p S v:=fun v hv=>by
  simp only [b,ite_eq_right (ne_of_mem_of_not_mem hv k7)]
 have hb₀:∑ v∈ insert p σ,b v=0:=by rw [Finset.sum_insert k7,Finset.sum_congr rfl hb];simp [b]
 have hb₁:∑ v∈ insert p σ,b v • v=0:=by
  rw [Finset.sum_insert k7,Finset.sum_congr rfl fun v hv=>by rw [hb v hv]]
  simp only [b,ite_true]
  have hsplit:∑ v∈σ,a (d5 p S v) • d5 p S v =
    ∑ v∈σ,a (d5 p S v) • p +
     ∑ v∈σ,(a (d5 p S v)* dO p S v) • (v - p):=by
   rw [←Finset.sum_add_distrib];refine Finset.sum_congr rfl fun v _=>?_
   rw [←smul_smul,←smul_add,←nZ,add_sub_cancel]
  rw [hsplit,←Finset.sum_smul,ha₀,zero_smul,zero_add] at ha₁;simp_rw [smul_sub] at ha₁;rw [Finset.sum_sub_distrib,←Finset.sum_smul,sub_eq_zero] at ha₁;rw [ha₁,neg_smul,neg_add_cancel]
 have hzero:=eD hind hb₀ hb₁;intro u hu;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu;have h:=hzero v (Finset.mem_insert_of_mem hv);rw [hb v hv,mul_eq_zero] at h;rcases h with h | h
 ·exact h
 ·exact absurd h (hc_pos v).ne'
lemma uL [DecidableEq E] (p:E) (L:Geometry.SimplicialComplex ℝ E) (AY:iz p L.space) {σ:Finset E} (hσ:∃ τ∈ L.faces,∀ v∈σ,d5 p L.space v∈ convexHull ℝ (τ:Set E)) {w:E} (hw:w∈ convexHull ℝ (σ:Set E)) (Ql:∃ t:ℝ,0 < t∧ p+ t • (w - p)∈ L.space) :d5 p L.space w ∈
   convexHull ℝ ((σ.image (d5 p L.space):Finset E):Set E):=by
 obtain ⟨τ,hτ,Lg⟩:=hσ;have hrw:d5 p L.space w∈ L.space:=z9 Ql;have hμ₀:∀ v∈σ,0≤ weights σ w v:=fun v hv=>weights_nonneg hw hv
 have hμ₁:∑ v∈σ,weights σ w v=1:=d7 hw;have Iq:∑ v∈σ,weights σ w v • v= w:=c8 hw;have hc_pos:∀ v,0 < dO p L.space v:=oQ p L.space;let β:E→ℝ:=fun v=>dO p L.space w* weights σ w v*(dO p L.space v)⁻¹
 have hβ₀:∀ v∈σ,0≤β v:=fun v hv=>mul_nonneg (mul_nonneg (hc_pos w).le (hμ₀ v hv)) (inv_pos.mpr (hc_pos v)).le
 have hB:0 < ∑ v∈σ,β v:=by
  have:∑ v∈σ,β v =
    ∑ v∈σ,weights σ w v*(dO p L.space w*(dO p L.space v)⁻¹):=Finset.sum_congr rfl fun v _=>by simp only [β]; ring
  rw [this];exact wP hμ₀ hμ₁ fun v _=>mul_pos (hc_pos w) (inv_pos.mpr (hc_pos v))
 have hkey:d5 p L.space w - p=∑ v∈σ,β v • (d5 p L.space v - p):=by
  rw [nZ];simp_rw [nZ p L.space,smul_smul]
  have Qm:∀ v∈σ,β v* dO p L.space v= dO p L.space w* weights σ w v:=
   fun v hv=>by
    simp only [β];rw [mul_assoc,inv_mul_cancel₀ (hc_pos v).ne',mul_one]
  rw [Finset.sum_congr rfl fun v hv=>by rw [Qm v hv]]
  simp_rw [mul_smul];rw [←Finset.smul_sum];congr 1;simp_rw [smul_sub];rw [Finset.sum_sub_distrib,←Finset.sum_smul,hμ₁,one_smul,Iq]
 have hq₀:∀ v∈σ,0≤(∑ u∈σ,β u)⁻¹*β v:=fun v hv=>mul_nonneg (inv_pos.mpr hB).le (hβ₀ v hv)
 have hq₁:∑ v∈σ,(∑ u∈σ,β u)⁻¹*β v=1:=by rw [←Finset.mul_sum,inv_mul_cancel₀ hB.ne']
 have hqmem:∑ v∈σ,((∑ u∈σ,β u)⁻¹*β v) • d5 p L.space v ∈
   convexHull ℝ ((σ.image (d5 p L.space):Finset E):Set E):=(convex_convexHull ℝ _).sum_mem hq₀ hq₁ fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
 have himg:convexHull ℝ ((σ.image (d5 p L.space):Finset E):Set E)⊆ L.space:=by refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans (L.convexHull_subset_space hτ);intro u hu;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hu);exact Lg v hv
 have hq:∑ v∈σ,((∑ u∈σ,β u)⁻¹*β v) • d5 p L.space v =
   p+(∑ u∈σ,β u)⁻¹ • (d5 p L.space w - p):=by rw [hkey,Finset.smul_sum];simp_rw [smul_smul,smul_sub];rw [Finset.sum_sub_distrib,←Finset.sum_smul,hq₁,one_smul];abel
 have:=AY _ (himg hqmem) _ hrw _ hB (by
  rw [hq,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hB.ne',one_smul,add_sub_cancel])
 rw [this];exact hqmem
lemma tj (p:E) (L L':Geometry.SimplicialComplex ℝ E) (AY:iz p L.space) (hL':dD p L') (BK:∀ σ∈ L'.faces,∃ τ∈ L.faces,∀ w∈σ,∃ s:ℝ,0 < s∧ p+ s • (w - p)∈ convexHull ℝ (τ:Set E)) (hsurj:∀ x∈ L.space,∃ s:ℝ,0 < s∧ p+ s • (x - p)∈ L'.space) :
  cE L' (d5 p L.space) '' L'.space= L.space:=by
 classical
 have hτ:∀ σ∈ L'.faces,∃ τ∈ L.faces,∀ v∈σ,
   d5 p L.space v∈ convexHull ℝ (τ:Set E):=by
  intro σ hσ
  obtain ⟨τ,hτ,h⟩:=BK σ hσ
  refine ⟨τ,hτ,fun v hv=>?_⟩
  obtain ⟨s,hs,hmem⟩:=h v hv
  rw [←AY.Bp hs (L.convexHull_subset_space hτ hmem)]
  exact hmem
 have hinj:=oR p L' hL' L.space
 apply Subset.antisymm
 ·rintro _ ⟨x,hx,rfl⟩
  have hσ:=jQ hx
  have hxσ:=iG hx
  obtain ⟨τ,hτ',Lg⟩:=hτ _ hσ
  refine L.convexHull_subset_space hτ' ?_
  refine (convexHull_min ?_ (convex_convexHull ℝ _))
   (f8 L' _ hσ hxσ)
  intro u hu
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hu)
  exact Lg v hv
 ·intro x hx
  obtain ⟨s,hs,hw⟩:=hsurj x hx
  have hσ:=jQ hw
  have DA:=iG hw
  have h1:p+ s⁻¹ • (p+ s • (x - p) - p)= x:=by
   rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,add_sub_cancel]
  have hmem:p+ s⁻¹ • (p+ s • (x - p) - p)∈ L.space:=by
   rw [h1]
   exact hx
  have hrw:d5 p L.space (p+ s • (x - p))= x:=
   (AY.Bp (inv_pos.mpr hs) hmem).symm.trans h1
  have E4:=uL p L AY (hτ _ hσ) DA
   ⟨s⁻¹,inv_pos.mpr hs,hmem⟩
  rw [hrw,←iO L' _ hσ (jv L' _ hinj hσ)] at E4
  exact image_mono (L'.convexHull_subset_space hσ) E4
lemma nW [FiniteDimensional ℝ E] (p:E) (L L':Geometry.SimplicialComplex ℝ E) [Finite L'.faces] (AY:iz p L.space) (hL':dD p L') (BK:∀ σ∈ L'.faces,∃ τ∈ L.faces,∀ w∈σ,∃ s:ℝ,0 < s∧ p+ s • (w - p)∈ convexHull ℝ (τ:Set E)) (hsurj:∀ x∈ L.space,∃ s:ℝ,0 < s∧ p+ s • (x - p)∈ L'.space) :
  ∃ f:E→ E,aF f L'.space L.space:=by
 classical
 refine ⟨cE L' (d5 p L.space),?_⟩
 have h:=n9 L' (d5 p L.space)
  (fun σ hσ=>r9 p L' hL' L.space hσ)
  (oR p L' hL' L.space)
 rwa [pN,tj p L L' AY hL' BK hsurj]
  at h
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma k3 (A:E →ᵃ[ℝ] F) {σ:Finset E} {μ:E→ℝ}
  (hμ:∑ v∈σ,μ v=1):A (∑ v∈σ,μ v • v)=∑ v∈σ,μ v • A v:=by have h1:∑ v∈σ,μ v • v=σ.affineCombination ℝ id μ:=(Finset.affineCombination_eq_linear_combination σ id μ hμ).symm;have h2:∑ v∈σ,μ v • A v=σ.affineCombination ℝ (A∘ id) μ:=(Finset.affineCombination_eq_linear_combination σ (A∘ id) μ hμ).symm;rw [h1,h2,Finset.map_affineCombination σ id μ hμ A]
lemma kG [DecidableEq F] (A:E →ᵃ[ℝ] F) {σ:Finset E} (hσ:AffineIndependent ℝ ((↑):σ→ E)) (hinj:InjOn A (convexHull ℝ (σ:Set E))) :
  AffineIndependent ℝ ((↑):{u // u∈σ.image A}→ F):=by
 have M6:∀ v∈σ,∀ w∈σ,A v= A w→ v= w:=fun v hv w hw h=>
  hinj (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
   (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)) h
 refine jd fun a ha₀ ha₁=>?_
 rw [Finset.sum_image M6] at ha₀ ha₁
 have hsplit:∀ v,max (-a (A v)) 0= max (a (A v)) 0 - a (A v):=fun v=>by
  linarith [max_zero_sub_max_neg_zero_eq_self (a (A v))]
 have hc':∑ v∈σ,max (-a (A v)) 0=∑ v∈σ,max (a (A v)) 0:=by
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib,ha₀,sub_zero]
 have hc0:0≤∑ v∈σ,max (a (A v)) 0:=Finset.sum_nonneg fun v _=>le_max_right _ _
 rcases hc0.lt_or_eq with hpos | hzero
 ·set c:=∑ v∈σ,max (a (A v)) 0 with hc
  have hμ₁:∑ v∈σ,max (a (A v)) 0* c⁻¹=1:=by
   rw [←Finset.sum_mul,mul_inv_cancel₀ hpos.ne']
  have hν₁:∑ v∈σ,max (-a (A v)) 0* c⁻¹=1:=by
   rw [←Finset.sum_mul,hc',mul_inv_cancel₀ hpos.ne']
  have hx₁:∑ v∈σ,(max (a (A v)) 0* c⁻¹) • v∈ convexHull ℝ (σ:Set E):=
   (convex_convexHull ℝ _).sum_mem
    (fun v _=>mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hμ₁
    fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  have hx₂:∑ v∈σ,(max (-a (A v)) 0* c⁻¹) • v∈ convexHull ℝ (σ:Set E):=
   (convex_convexHull ℝ _).sum_mem
    (fun v _=>mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hν₁
    fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  have hdiff:∀ v,max (a (A v)) 0* c⁻¹ - max (-a (A v)) 0* c⁻¹= a (A v)* c⁻¹:=fun v=>by
   rw [←sub_mul,max_zero_sub_max_neg_zero_eq_self]
  have Oz:A (∑ v∈σ,(max (a (A v)) 0* c⁻¹) • v) =
    A (∑ v∈σ,(max (-a (A v)) 0* c⁻¹) • v):=by
   rw [k3 A hμ₁,k3 A hν₁,←sub_eq_zero,←Finset.sum_sub_distrib]
   simp_rw [←sub_smul,hdiff,mul_comm _ c⁻¹,mul_smul]
   rw [←Finset.smul_sum,ha₁,smul_zero]
  have hxx:=hinj hx₁ hx₂ Oz
  have h0:=eD hσ
   (a:=fun v=>max (a (A v)) 0* c⁻¹ - max (-a (A v)) 0* c⁻¹)
   (by rw [Finset.sum_sub_distrib,hμ₁,hν₁,sub_self])
   (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib,hxx,sub_self])
  intro u hu
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
  have h:=h0 v hv
  rw [hdiff,mul_eq_zero] at h
  rcases h with h | h
  ·exact h
  ·exact absurd h (inv_pos.mpr hpos).ne'
 ·intro u hu
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
  have h1:max (a (A v)) 0=0:=
   (Finset.sum_eq_zero_iff_of_nonneg fun v _=>le_max_right _ _).mp hzero.symm v hv
  have h2:max (-a (A v)) 0=0:=
   (Finset.sum_eq_zero_iff_of_nonneg fun v _=>le_max_right _ _).mp
    (hc'.trans hzero.symm) v hv
  have h:=max_zero_sub_max_neg_zero_eq_self (a (A v))
  rw [h1,h2,sub_self] at h
  exact h.symm
lemma aF.congr {f g:E→ F} {P:Set E} {Q:Set F} (h:aF f P Q)
  (hfg:EqOn g f P):aF g P Q:=by
 have hbij:BijOn g P Q:=h.bijOn.congr hfg.symm
 refine ⟨hbij,h.jo.congr hfg,
  h.jY.congr fun y hy=>?_⟩
 have h1:Function.invFunOn g P y∈ P:=hbij.surjOn.mapsTo_invFunOn hy;have h2:g (Function.invFunOn g P y)= y:=hbij.invOn_invFunOn.2 hy;have h3:Function.invFunOn f P y∈ P:=h.bijOn.surjOn.mapsTo_invFunOn hy;have h4:f (Function.invFunOn f P y)= y:=h.bijOn.invOn_invFunOn.2 hy;exact h.bijOn.injOn h1 h3 (by rw [←hfg h1,h2,h4])
lemma r4 (K:Geometry.SimplicialComplex ℝ E) (f:E→ F) (hf:∀ s∈ K.faces,∃ A:E →ᵃ[ℝ] F,EqOn f A (convexHull ℝ (s:Set E))) :
    EqOn (cE K f) f K.space:=by
  intro x hx;obtain ⟨s,hs,hxs⟩:=K.mem_space_iff.mp hx;obtain ⟨A,hA⟩:=hf s hs;rw [fD K f hs hxs,hA hxs]
  calc ∑ v∈ s,weights s x v • f v=∑ v∈ s,weights s x v • A v:=
        Finset.sum_congr rfl fun v hv=>by
          rw [hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    _= A (∑ v∈ s,weights s x v • v):=(k3 A (d7 hxs)).symm
    _= A x:=by rw [c8 hxs]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma oc [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:E→ F} (zR:∀ s∈ K.faces,∃ A:E →ᵃ[ℝ] F,EqOn f A (convexHull ℝ (s:Set E))) (hinj:InjOn f K.space) :∃ L:Geometry.SimplicialComplex ℝ F,L.faces.Finite∧ L.space= f '' K.space ∧ (∀ t:Finset F,t∈ L.faces↔∃ s∈ K.faces,t= s.image f) ∧
   aF f K.space L.space:=by
 classical
 have hsm:=r4 K f zR
 choose A hA using zR
 have hind:∀ σ∈ K.faces,AffineIndependent ℝ ((↑):{u // u∈σ.image f}→ F):=by
  intro σ hσ
  have himg:σ.image f=σ.image (A σ hσ):=
   Finset.image_congr fun v hv=>hA σ hσ (subset_convexHull ℝ _ hv)
  rw [himg]
  refine kG (A σ hσ) (K.indep hσ) ?_
  intro x hx y hy hxy
  exact hinj (K.convexHull_subset_space hσ hx) (K.convexHull_subset_space hσ hy)
   (by rw [hA σ hσ hx,hA σ hσ hy,hxy])
 have hinj':InjOn (cE K f) K.space:=by
  intro x hx y hy hxy
  rw [hsm hx,hsm hy] at hxy
  exact hinj hx hy hxy
 refine ⟨ko K f hind hinj',lG K f hind hinj',?_,
  fun _=>Iff.rfl,?_⟩
 ·rw [pN,hsm.image_eq]
 ·exact (n9 K f hind hinj').congr fun x hx=>(hsm hx).symm
lemma vP (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:E→ F} (hf:bC f K.space) (hinj:InjOn f K.space) :∃ L:Geometry.SimplicialComplex ℝ F,L.faces.Finite∧ L.space= f '' K.space ∧
   aF f K.space L.space:=by
 classical
 obtain ⟨K',hK',rW,zR⟩:=hf.jc K
 have:Finite K'.faces:=rW.to_subtype
 have kC:K'.space= K.space:=hK'.gI
 obtain ⟨L,FU,hL,-,hpl⟩:=oc K' zR
  (kC.symm▸ hinj)
 exact ⟨L,FU,by simpa only [kC] using hL,by simpa only [kC] using hpl⟩
lemma dM.jZ {P:Set E} (hP:dM P) {f:E→ F}
  (hf:bC f P) (hinj:InjOn f P):dM (f '' P):=by
 classical
 obtain ⟨K,hfin,rfl⟩:=hP.n8
 have:=hfin.to_subtype
 obtain ⟨L,FU,hL,-⟩:=vP K hf hinj
 rw [←hL]
 have:=FU.to_subtype
 exact kH L
lemma c9.jU {n:ℕ} {P:Set E} (hP:c9 n P):dM P:=by
 obtain ⟨f,hf⟩:=hP;rw [←hf.image_eq]
 exact (o8 _).jU.jZ
  hf.jo hf.bijOn.injOn
lemma aF.restrict {f:E→ F} {P:Set E} {Q:Set F} (h:aF f P Q)
  {P₀:Set E} (hP₀:dM P₀) (hsub:P₀⊆ P):aF f P₀ (f '' P₀):=by
 have hpl:bC f P₀:=h.jo.f5 hP₀ hsub;have hinj:InjOn f P₀:=h.bijOn.injOn.mono hsub;have himg:dM (f '' P₀):=hP₀.jZ hpl hinj;have F3:f '' P₀⊆ Q:=(image_mono hsub).trans h.image_eq.subset;refine ⟨hinj.bijOn_image,hpl,?_⟩;refine (h.jY.f5 himg F3).congr fun y hy=>?_
 have hbij:BijOn f P₀ (f '' P₀):=hinj.bijOn_image;have h1:Function.invFunOn f P₀ y∈ P₀:=hbij.surjOn.mapsTo_invFunOn hy;have h2:f (Function.invFunOn f P₀ y)= y:=hbij.invOn_invFunOn.2 hy;have h3:Function.invFunOn f P y∈ P:=h.bijOn.surjOn.mapsTo_invFunOn (F3 hy);have h4:f (Function.invFunOn f P y)= y:=h.bijOn.invOn_invFunOn.2 (F3 hy);exact h.bijOn.injOn (hsub h1) h3 (h2.trans h4.symm)
lemma aF.Aa {f:E→ F} {P:Set E} {Q:Set F} (h:aF f P Q) {R:Set F} (hR:dM R) (JK:R⊆ Q) :
  dM (P∩ f ⁻¹' R):=by
 have hsymm:=h.symm
 have heq:P∩ f ⁻¹' R= Function.invFunOn f P '' R:=by
  ext x;constructor
  ·rintro ⟨hxP,hxR⟩;exact ⟨f x,hxR,h.bijOn.invOn_invFunOn.1 hxP⟩
  ·rintro ⟨y,hyR,rfl⟩;refine ⟨h.bijOn.surjOn.mapsTo_invFunOn (JK hyR),?_⟩;rw [mem_preimage,h.bijOn.invOn_invFunOn.2 (JK hyR)];exact hyR
 rw [heq]
 exact hR.jZ
  (hsymm.jo.f5 hR JK) (hsymm.bijOn.injOn.mono JK)
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma aY.union {f:E→ F} {s t:Set E} {x:E} (hs:aY f s x) (ht:aY f t x) :
  aY f (s∪ t) x:=by
 obtain ⟨ι,hι,C,A,hC,hCx⟩:=hs;obtain ⟨κ,hκ,D,B,hD,K5⟩:=ht;have:=hι;have:=hκ;refine ⟨ι ⊕ κ,inferInstance,Sum.elim C D,Sum.elim A B,?_,?_⟩
 ·rintro (i | j)
  ·exact ⟨(hC i).1,(hC i).2.1.trans subset_union_left,(hC i).2.2⟩
  ·exact ⟨(hD j).1,(hD j).2.1.trans subset_union_right,(hD j).2.2⟩
 ·rw [iUnion_sum,nhdsWithin_union,Filter.mem_sup];exact ⟨Filter.mem_of_superset hCx subset_union_left,Filter.mem_of_superset K5 subset_union_right⟩
universe u
variable {n:ℕ} {X:Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section M7
variable [DecidableEq E]
lemma dN {p:E} {σ:Finset E} (k7:p∉σ) {x:E} (hx:x∈ convexHull ℝ ((insert p σ:Finset E):Set E)) :
  x= p∨∃ z∈ convexHull ℝ (σ:Set E),∃ s:ℝ,0 < s∧ s≤1∧ x= p+ s • (z - p):=by
 obtain ⟨μ,hμ₀,hμ₁,hμx⟩:=aR.mp hx;rw [Finset.sum_insert k7] at hμ₁ hμx;have JG:0≤∑ v∈σ,μ v:=Finset.sum_nonneg fun v hv=>hμ₀ v (Finset.mem_insert_of_mem hv)
 by_cases h1:μ p=1
 ·left
  have hzero:∀ v∈σ,μ v=0:=by
   refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv=>hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
   linarith
  rw [←hμx,h1,one_smul,Finset.sum_eq_zero fun v hv=>by rw [hzero v hv,zero_smul],
   add_zero]
 right;have hlt:μ p < 1:=lt_of_le_of_ne (by linarith) h1
 have hs:0 < 1 - μ p:=by linarith
 refine ⟨∑ v∈σ,((1 - μ p)⁻¹*μ v) • v,?_,1 - μ p,hs,?_,?_⟩
 ·refine (convex_convexHull ℝ _).sum_mem
   (fun v hv=>mul_nonneg (inv_pos.mpr hs).le (hμ₀ v (Finset.mem_insert_of_mem hv))) ?_
   fun v hv=>subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  rw [←Finset.mul_sum];have:∑ v∈σ,μ v=1 - μ p:=by linarith
  rw [this,inv_mul_cancel₀ hs.ne']
 ·linarith [hμ₀ p (Finset.mem_insert_self p σ)]
 ·rw [smul_sub,Finset.smul_sum];simp_rw [smul_smul,mul_inv_cancel_left₀ hs.ne'];rw [←hμx];simp only [sub_smul,one_smul];abel
lemma jR {p:E} {σ:Finset E} {z:E} (hz:z∈ convexHull ℝ (σ:Set E)) {s:ℝ} (hs0:0≤ s) (hs1:s≤1) :
  p+ s • (z - p)∈ convexHull ℝ ((insert p σ:Finset E):Set E):=by
 rw [dS]
 refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
  (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hz) (by linarith) hs0
  (by ring)
 exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)
end M7
section EK
variable [DecidableEq E] (p:E) (L:Geometry.SimplicialComplex ℝ E)
def tO:Set (Finset E):={t | t∈ L.faces∨ t={p}∨∃ σ∈ L.faces,t= insert p σ}
lemma zA:IsRelLowerSet (tO p L) Finset.Nonempty:=by
 rintro t ht;rcases ht with ht | rfl | ⟨σ,hσ,rfl⟩
 ·exact ⟨L.nonempty_of_mem_faces ht,fun u hut hu=>Or.inl (L.down_closed ht hut hu)⟩
 ·refine ⟨Finset.singleton_nonempty p,fun u hut hu=>Or.inr (Or.inl ?_)⟩
  rcases Finset.subset_singleton_iff.mp hut with h | h
  ·exact absurd h hu.ne_empty
  ·exact h
 ·refine ⟨Finset.insert_nonempty p σ,fun u hut hu=>?_⟩
  by_cases hpu:p∈ u
  ·have hsub:u.erase p⊆σ:=fun v hv=>by
    rcases Finset.mem_insert.mp (hut (Finset.mem_of_mem_erase hv)) with h | h
    ·exact absurd h (Finset.ne_of_mem_erase hv)
    ·exact h
   by_cases hne:(u.erase p).Nonempty
   ·exact Or.inr (Or.inr ⟨u.erase p,L.down_closed hσ hsub hne,(Finset.insert_erase hpu).symm⟩)
   ·rw [Finset.not_nonempty_iff_eq_empty] at hne;refine Or.inr (Or.inl ?_);rw [←Finset.insert_erase hpu,hne,Finset.insert_empty]
  ·have hsub:u⊆σ:=fun v hv=>by
    rcases Finset.mem_insert.mp (hut hv) with h | h
    ·exact absurd (h▸ hv) hpu
    ·exact h
   exact Or.inl (L.down_closed hσ hsub hu)
variable {p L}
lemma CX (h:dD p L) {t:Finset E} (ht:t∈ tO p L) :
  AffineIndependent ℝ ((↑):t→ E):=by
 rcases ht with ht | rfl | ⟨σ,hσ,rfl⟩
 ·exact L.indep ht
 ·have:Subsingleton {x // x∈({p}:Finset E)}:=
   ⟨fun a b=>Subtype.ext ((Finset.mem_singleton.mp a.2).trans
    (Finset.mem_singleton.mp b.2).symm)⟩
  exact affineIndependent_of_subsingleton ℝ _
 ·have h':=h.indep σ hσ;rwa [←Finset.coe_insert] at h'
omit [DecidableEq E] in
lemma dD.kT (h:dD p L) {σ:Finset E} (hσ:σ∈ L.faces):p∉σ:=
 fun hp=>h.g9 (L.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr
   hp)))
lemma qZ (h:dD p L) {σ₁ σ₂:Finset E} (h₁:σ₁∈ L.faces) (h₂:σ₂∈ L.faces) :convexHull ℝ (σ₁:Set E)∩ convexHull ℝ ((insert p σ₂:Finset E):Set E) ⊆
   convexHull ℝ ((σ₁:Set E)∩((insert p σ₂:Finset E):Set E)):=by
 rintro x ⟨hx₁,hx₂⟩;have hxL:x∈ L.space:=L.convexHull_subset_space h₁ hx₁
 rcases dN (h.kT h₂) hx₂ with rfl | ⟨z,hz,s,hs,-,
   hxz⟩
 ·exact absurd hxL h.g9
 ·have Qn:z∈ L.space:=L.convexHull_subset_space h₂ hz;have hxz':x= z:=h.radial z Qn x hxL s hs hxz;rw [hxz'] at hx₁ ⊢
  exact convexHull_mono (inter_subset_inter_right _ (Finset.coe_subset.mpr (Finset.subset_insert p σ₂)))
   (L.inter_subset_convexHull h₁ h₂ ⟨hx₁,hz⟩)
lemma xB (h:dD p L) {σ₁ σ₂:Finset E} (h₁:σ₁∈ L.faces) (h₂:σ₂∈ L.faces) :convexHull ℝ ((insert p σ₁:Finset E):Set E) ∩ convexHull ℝ ((insert p σ₂:Finset E):Set E) ⊆
   convexHull ℝ (((insert p σ₁:Finset E):Set E)∩((insert p σ₂:Finset E):Set E)):=by
 rintro x ⟨hx₁,hx₂⟩
 have hp₁:p∈((insert p σ₁:Finset E):Set E)∩((insert p σ₂:Finset E):Set E):=
  ⟨Finset.mem_coe.mpr (Finset.mem_insert_self p σ₁),Finset.mem_coe.mpr (Finset.mem_insert_self p σ₂)⟩
 rcases dN (h.kT h₁) hx₁ with rfl | ⟨z₁,hz₁,s₁,hs₁,
   hs₁',hxz₁⟩
 ·exact subset_convexHull ℝ _ hp₁
 rcases dN (h.kT h₂) hx₂ with hxp | ⟨z₂,hz₂,s₂,hs₂,
   -,hxz₂⟩
 ·rw [hxp]
  exact subset_convexHull ℝ _ hp₁
 have FH:z₁∈ L.space:=L.convexHull_subset_space h₁ hz₁
 have Jk:z₂∈ L.space:=L.convexHull_subset_space h₂ hz₂
 have hzz:z₂= z₁:=by
  refine h.radial z₁ FH z₂ Jk (s₁ / s₂) (div_pos hs₁ hs₂) ?_
  have hx:s₁ • (z₁ - p)= s₂ • (z₂ - p):=by
   have:=hxz₁.symm.trans hxz₂
   rwa [add_right_inj] at this
  rw [div_eq_inv_mul,mul_smul,hx,smul_smul,inv_mul_cancel₀ hs₂.ne',one_smul,add_sub_cancel]
 rw [hzz] at hz₂
 have E3:z₁∈ convexHull ℝ ((σ₁:Set E)∩(σ₂:Set E)):=
  L.inter_subset_convexHull h₁ h₂ ⟨hz₁,hz₂⟩
 have hsub:(σ₁:Set E)∩(σ₂:Set E) ⊆
   ((insert p σ₁:Finset E):Set E)∩((insert p σ₂:Finset E):Set E):=
  inter_subset_inter (Finset.coe_subset.mpr (Finset.subset_insert p σ₁))
   (Finset.coe_subset.mpr (Finset.subset_insert p σ₂))
 rw [hxz₁,dS]
 exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₁) (convexHull_mono hsub E3)
  (by linarith) hs₁.le (by ring)
lemma CY (h:dD p L) {t₁ t₂:Finset E} (h₁:t₁∈ tO p L) (h₂:t₂∈ tO p L) :convexHull ℝ (t₁:Set E)∩ convexHull ℝ (t₂:Set E) ⊆
   convexHull ℝ ((t₁:Set E)∩(t₂:Set E)):=by
 have hsing:∀ t∈ tO p L,convexHull ℝ (({p}:Finset E):Set E)∩ convexHull ℝ (t:Set
   E) ⊆
   convexHull ℝ ((({p}:Finset E):Set E)∩(t:Set E)):=by
  intro t ht;rintro x ⟨hx₁,hx₂⟩;rw [Finset.coe_singleton,convexHull_singleton,mem_singleton_iff] at hx₁;rw [hx₁] at hx₂ ⊢;rcases ht with ht | rfl | ⟨σ,hσ,rfl⟩
  ·exact absurd (L.convexHull_subset_space ht hx₂) h.g9
  ·exact subset_convexHull ℝ _ ⟨by simp,by simp⟩
  ·exact subset_convexHull ℝ _ ⟨by simp,Finset.mem_coe.mpr (Finset.mem_insert_self p σ)⟩
 rcases h₁ with h₁ | rfl | ⟨σ₁,hσ₁,rfl⟩
 ·rcases h₂ with h₂ | rfl | ⟨σ₂,hσ₂,rfl⟩
  ·exact L.inter_subset_convexHull h₁ h₂
  ·rw [Set.inter_comm,Set.inter_comm (t₁:Set E)];exact hsing t₁ (Or.inl h₁)
  ·exact qZ h h₁ hσ₂
 ·exact hsing t₂ h₂
 ·rcases h₂ with h₂ | rfl | ⟨σ₂,hσ₂,rfl⟩
  ·rw [Set.inter_comm,Set.inter_comm ((insert p σ₁:Finset E):Set E)];exact qZ h h₂ hσ₁
  ·rw [Set.inter_comm,Set.inter_comm ((insert p σ₁:Finset E):Set E)];exact hsing _ (Or.inr (Or.inr ⟨σ₁,hσ₁,rfl⟩))
  ·exact xB h hσ₁ hσ₂
def c7 (h:dD p L):Geometry.SimplicialComplex ℝ E where
 faces:=tO p L
 isRelLowerSet_faces:=zA p L
 indep ht:=CX h ht
 inter_subset_convexHull h₁ h₂:=CY h h₁ h₂
lemma je (h:dD p L) {t:Finset E} :t∈(c7 h).faces↔ t∈ L.faces∨ t={p}∨∃ σ∈ L.faces,t= insert p σ:=Iff.rfl
lemma og (h:dD p L) (hL:L.faces.Finite) :
  (c7 h).faces.Finite:=by
 refine ((hL.union (Set.finite_singleton ({p}:Finset E))).union
  (hL.image fun σ=>insert p σ)).subset ?_
 rintro t (ht | rfl | ⟨σ,hσ,rfl⟩)
 ·exact Or.inl (Or.inl ht)
 ·exact Or.inl (Or.inr rfl)
 ·exact Or.inr ⟨σ,hσ,rfl⟩
lemma dV (h:dD p L) {x:E} :x∈(c7 h).space ↔
   x= p∨∃ z∈ L.space,∃ s:ℝ,0 < s∧ s≤1∧ x= p+ s • (z - p):=by
 constructor
 ·intro hx;obtain ⟨t,ht,hxt⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hx;rcases ht with ht | rfl | ⟨σ,hσ,rfl⟩
  ·exact Or.inr ⟨x,L.convexHull_subset_space ht hxt,1,one_pos,le_rfl,by
    rw [one_smul,add_sub_cancel]⟩
  ·rw [Finset.coe_singleton,convexHull_singleton] at hxt;exact Or.inl hxt
  ·rcases dN (h.kT hσ) hxt with hxp | ⟨z,hz,s,hs,
    hs',hxz⟩
   ·exact Or.inl hxp
   ·exact Or.inr ⟨z,L.convexHull_subset_space hσ hz,s,hs,hs',hxz⟩
 ·rintro (hxp | ⟨z,hz,s,hs,hs',rfl⟩)
  ·rw [hxp];exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨{p},Or.inr (Or.inl rfl),by simp⟩
  ·obtain ⟨σ,hσ,D9⟩:=L.mem_space_iff.mp hz
   exact Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨insert p σ,Or.inr (Or.inr ⟨σ,hσ,rfl⟩),jR D9 hs.le hs'⟩
lemma qN (h:dD p L):p∈(c7 h).space:=(dV h).mpr (Or.inl rfl)
end EK
section Star
variable [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) {p:E}
lemma uO (hp:{p}∈ K.faces) :
  kF K p=(c7 (kZ K (p:=p))).space:=by
 ext x;rw [dV];constructor
 ·intro hx;obtain ⟨t,⟨ht,hpt⟩,hxt⟩:=mem_iUnion₂.mp hx;have D8:p∈ t:=iE K hp ht hpt;rw [←Finset.insert_erase D8] at hxt
  rcases dN (Finset.notMem_erase p t) hxt with hxp | ⟨z,hz,s,
    hs,hs',hxz⟩
  ·exact Or.inl hxp
  ·refine Or.inr ⟨z,?_,s,hs,hs',hxz⟩;refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p,?_,hz⟩
   refine (SimplicialComplex.cw K p _).mpr
    ⟨?_,Finset.notMem_erase p t,by rwa [Finset.insert_erase D8]⟩
   by_contra hne;rw [Finset.not_nonempty_iff_eq_empty] at hne;rw [hne,Finset.coe_empty,convexHull_empty] at hz;exact hz
 ·rintro (hxp | ⟨z,hz,s,hs,hs',rfl⟩)
  ·rw [hxp]
   exact mem_biUnion (s:={s∈ K.faces | p∈ convexHull ℝ (s:Set E)})
    (t:=fun s=>convexHull ℝ (s:Set E)) ⟨hp,by simp⟩ (by simp)
  ·obtain ⟨σ,hσ,D9⟩:=Geometry.SimplicialComplex.mem_space_iff.mp hz;obtain ⟨-,-,hins⟩:=(SimplicialComplex.cw K p σ).mp hσ
   exact mem_biUnion (s:={s∈ K.faces | p∈ convexHull ℝ (s:Set E)})
    (t:=fun s=>convexHull ℝ (s:Set E))
    ⟨hins,subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))⟩
    (jR D9 hs.le hs')
end Star
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
lemma gO {α M:Type*} [AddCommMonoid M] {s:Finset α} {n:ℕ}
  (e:Fin n ≃ s) (F:α→ M):∑ v∈ s,F v=∑ i,F (e i):=by rw [←Finset.sum_coe_sort s F];exact (Fintype.sum_equiv e (fun i=>F (e i)) (fun v=>F v) fun _=>rfl).symm
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma jG [FiniteDimensional ℝ E] {n:ℕ} (s:Finset E) (hs:AffineIndependent ℝ ((↑):s→ E)) (hcard:s.card= n+1) :
  c9 n (convexHull ℝ (s:Set E)):=by
 classical
 let e:Fin (n+1) ≃ s:=(Finset.equivFinOfCardEq hcard).symm
 let p:Fin (n+1)→ E:=fun i=>(e i:E)
 have hp:∀ i,p i∈ s:=fun i=>(e i).2
 have hpe:∀ i,e.symm ⟨p i,hp i⟩= i:=fun i=>by simp [p]
 let A:(Fin (n+1)→ℝ) →ₗ[ℝ] E:=Fintype.linearCombination ℝ p
 have hA:∀ x,A x=∑ i,x i • p i:=fun x=>by simp [A,Fintype.linearCombination_apply]
 let wx:(Fin (n+1)→ℝ)→ E→ℝ:=fun x v=>if h:v∈ s then x (e.symm ⟨v,h⟩) else 0
 have hwx:∀ x i,wx x (p i)= x i:=fun x i=>by simp only [wx,dite_eq_left (hp i),hpe]
 have Ac:∀ x,∑ v∈ s,wx x v=∑ i,x i:=fun x=>by
  rw [gO e]
  exact Finset.sum_congr rfl fun i _=>hwx x i
 have y6:∀ x,∑ v∈ s,wx x v • v= A x:=fun x=>by
  rw [gO e,hA]
  exact Finset.sum_congr rfl fun i _=>by rw [hwx x i]
 let g:E→ Fin (n+1)→ℝ:=fun y i=>weights s y (p i)
 have hg_mem:∀ y∈ convexHull ℝ (s:Set E),g y∈ Convexity.StdSimplex.aZ ℝ (Fin (n+1)):=fun y hy=>
  ⟨fun i=>weights_nonneg hy (hp i),
   (gO e (weights s y)).symm.trans (d7 hy)⟩
 have hAg:∀ y∈ convexHull ℝ (s:Set E),A (g y)= y:=fun y hy=>by
  rw [hA]
  exact (gO e fun v=>weights s y v • v).symm.trans (c8 hy)
 have hmaps:MapsTo A (Convexity.StdSimplex.aZ ℝ (Fin (n+1))) (convexHull ℝ (s:Set E)):=fun x hx=>by
  rw [hA]
  exact (convex_convexHull ℝ _).sum_mem (fun i _=>hx.1 i) hx.2 fun i _=>
   subset_convexHull ℝ _ (Finset.mem_coe.mpr (hp i))
 have hinj:InjOn A (Convexity.StdSimplex.aZ ℝ (Fin (n+1))):=fun x hx x' hx' hxx'=>by
  have h:=kV hs ((Ac x).trans hx.2) ((Ac x').trans hx'.2)
   (by rw [y6 x,y6 x',hxx'])
  funext i
  rw [←hwx x i,←hwx x' i]
  exact h (p i) (hp i)
 have hbij:BijOn A (Convexity.StdSimplex.aZ ℝ (Fin (n+1))) (convexHull ℝ (s:Set E)):=
  ⟨hmaps,hinj,fun y hy=>⟨g y,hg_mem y hy,hAg y hy⟩⟩
 refine ⟨A,hbij,?_,?_⟩
 ·exact (gN A.toAffineMap
   (o8 (Fin (n+1)))).congr fun _ _=>rfl
 ·let q:E→ Fin (n+1)→ℝ:=fun v=>
   if h:v∈ s then Pi.single (e.symm ⟨v,h⟩) (1:ℝ) else 0
  have hq:∀ i,q (e i)= Pi.single i 1:=fun i=>by
   simp only [q,dite_eq_left (e i).2,Subtype.coe_eta,Equiv.symm_apply_apply]
  obtain ⟨B,hB⟩:=pL hs q
  have hgB:EqOn g B (convexHull ℝ (s:Set E)):=by
   intro y hy
   have hw:=d7 hy
   have h1:∑ v∈ s,weights s y v • v= s.affineCombination ℝ id (weights s y):=
    (Finset.affineCombination_eq_linear_combination s id (weights s y) hw).symm
   have h2:∑ v∈ s,weights s y v • B v= s.affineCombination ℝ (B∘ id) (weights s y):=
    (Finset.affineCombination_eq_linear_combination s (B∘ id) (weights s y) hw).symm
   have Lh:B y=∑ v∈ s,weights s y v • B v:=by
    conv_lhs=>rw [←c8 hy]
    rw [h1,h2,Finset.map_affineCombination s id (weights s y) hw B]
   rw [Lh,Finset.sum_congr rfl fun v hv=>by rw [hB v hv],
    gO e fun v=>weights s y v • q v]
   funext j
   simp only [g,p,Finset.sum_apply,Pi.smul_apply,hq,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have Lj:=hbij.invOn_invFunOn
  refine (gN B (dY s hs)).congr ?_
  intro y hy
  rw [←hgB hy]
  exact hinj (hbij.surjOn.mapsTo_invFunOn hy) (hg_mem y hy)
   ((Lj.2 hy).trans (hAg y hy).symm)
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma e5 {T τ₁ τ₂:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) (h₁:τ₁⊆ T) (h₂:τ₂⊆ T) :convexHull ℝ (τ₁:Set E)∩ convexHull ℝ (τ₂:Set E) ⊆
   convexHull ℝ ((τ₁:Set E)∩(τ₂:Set E)):=by
 classical
 rintro x ⟨hx₁,hx₂⟩
 have hxT:x∈ convexHull ℝ (T:Set E):=convexHull_mono (Finset.coe_subset.mpr h₁) hx₁
 have hzero:∀ v∈ T,v∉τ₁∩τ₂→ weights T x v=0:=by
  intro v hv Dz
  rw [Finset.mem_inter,not_and_or] at Dz
  rcases Dz with h | h
  ·exact bT hT h₁ hx₁ hv h
  ·exact bT hT h₂ hx₂ hv h
 rw [←Finset.coe_inter]
 refine aR.mpr ⟨weights T x,
  fun v hv=>weights_nonneg hxT (h₁ (Finset.mem_of_mem_inter_left hv)),?_,?_⟩
 ·exact (Finset.sum_subset (Finset.inter_subset_left.trans h₁) hzero).trans (d7 hxT)
 ·refine (Finset.sum_subset (Finset.inter_subset_left.trans h₁) fun v hv Dz=>?_).trans
   (c8 hxT)
  rw [hzero v hv Dz,zero_smul]
lemma cI {T τ:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) (hτ:τ⊆ T):AffineIndependent ℝ ((↑):τ→ E):=AffineIndependent.mono (t:=(T:Set E)) hT (Finset.coe_subset.mpr hτ)
def A8 (T:Finset E):Set (Finset E):={τ | τ⊆ T∧τ.Nonempty∧τ≠ T}
def aV (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E)) :
  Geometry.SimplicialComplex ℝ E where
 faces:=A8 T
 isRelLowerSet_faces:=by rintro τ ⟨Ak,hne,hτ⟩;exact ⟨hne,fun u JL hu=>⟨JL.trans Ak,hu,fun h=>hτ (Finset.Subset.antisymm Ak (h▸ JL))⟩⟩
 indep:=by rintro τ ⟨Ak,-,-⟩;exact cI hT Ak
 inter_subset_convexHull:=by rintro τ₁ τ₂ ⟨h₁,-,-⟩ ⟨h₂,-,-⟩;exact e5 hT h₁ h₂
lemma dW {T:Finset E} {hT:AffineIndependent ℝ ((↑):T→ E)} {τ:Finset E}:τ∈(aV T hT).faces↔τ⊆ T∧τ.Nonempty∧τ≠ T:=Iff.rfl
lemma dL (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E)) :(aV T hT).faces.Finite:=(Set.toFinite (T.powerset:Set (Finset E))).subset fun _ hτ=>Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ.1)
section Boundary
variable [DecidableEq E]
lemma eo (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E)) (hcard:2≤ T.card) :
  (aV T hT).space=⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E):=by
 ext x;rw [Geometry.SimplicialComplex.mem_space_iff,mem_iUnion₂];constructor
 ·rintro ⟨τ,⟨Ak,-,hτ⟩,hx⟩;obtain ⟨v,vE,JM⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨Ak,hτ⟩);refine ⟨v,vE,convexHull_mono (Finset.coe_subset.mpr fun u hu=>?_) hx⟩
  exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hu JM,Ak hu⟩
 ·rintro ⟨v,hv,hx⟩;refine ⟨T.erase v,⟨Finset.erase_subset v T,?_,?_⟩,hx⟩
  ·rw [←Finset.card_pos,Finset.card_erase_of_mem hv];omega
  ·intro h;have:=Finset.notMem_erase v T;rw [h] at this;exact this hv
lemma sw {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {p:E} (hp:p∈ bU T) :
  p∉⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E):=by
 intro h;obtain ⟨v,hv,hpv⟩:=mem_iUnion₂.mp h;have hpT:p∈ convexHull ℝ (T:Set E):=aW T hp;have hpos:=(jr hT hpT).mp hp v hv
 have hzero:=bT hT (Finset.erase_subset v T) hpv hv
  (Finset.notMem_erase v T)
 rw [hzero] at hpos;exact lt_irrefl _ hpos
lemma qO {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {p:E} (hp:p∈ bU T) {x y:E} (hx:x∈⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E)) (hy:y∈⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E)) {t:ℝ} (ht0:0 < t)
  (ht1:t < 1) (hyx:y= p+ t • (x - p)):False:=by
 obtain ⟨v,hv,hyv⟩:=mem_iUnion₂.mp hy;obtain ⟨u,hu,hxu⟩:=mem_iUnion₂.mp hx;have hxT:x∈ convexHull ℝ (T:Set E):=convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u T)) hxu;have hpT:p∈ convexHull ℝ (T:Set E):=aW T hp
 have Jm:weights T y v=0:=
  bT hT (Finset.erase_subset v T) hyv hv
   (Finset.notMem_erase v T)
 have hpv:0 < weights T p v:=(jr hT hpT).mp hp v hv;have hxv:0≤ weights T x v:=weights_nonneg hxT hv;have s8:=wX hT hpT hxT (by linarith:(0:ℝ)≤1 - t) ht0.le (by ring) v hv
 rw [←dS,←hyx,Jm] at s8;nlinarith [mul_pos (by linarith:(0:ℝ) < 1 - t) hpv,mul_nonneg ht0.le hxv]
lemma v8 {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {p:E} (hp:p∈ bU T) :
  iz p (⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E)):=by
 intro x hx y hy t ht hyx;rcases lt_trichotomy t 1 with h | h | h
 ·exact (qO hT hp hx hy ht h hyx).elim
 ·rw [hyx,h,one_smul,add_sub_cancel]
 ·have hxy:x= p+ t⁻¹ • (y - p):=by rw [hyx,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,add_sub_cancel]
  exact (qO hT hp hy hx (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ h) hxy).elim
lemma kO {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E))
  {p:E} (hp:p∈ bU T) {v:E} (hv:v∈ T):p∉ T.erase v:=by
 intro hpv;have hpT:p∈ convexHull ℝ (T:Set E):=aW T hp;have hpos:=(jr hT hpT).mp hp;have Dr:p∈ T:=Finset.mem_of_mem_erase hpv;have hne:v≠ p:=(Finset.ne_of_mem_erase hpv).symm
 have hone:weights T p p=1:=by
  have h:=kW hT hpT (w:=fun u=>if u= p then 1 else 0) (by simp [Dr])
   (by simp [ite_smul,Dr]) p Dr
  simpa using h
 have hsum:=d7 hpT;rw [←Finset.add_sum_erase T _ Dr] at hsum
 have hrest:0 < ∑ u∈ T.erase p,weights T p u:=
  Finset.sum_pos' (fun u hu=>(hpos u (Finset.mem_of_mem_erase hu)).le)
   ⟨v,Finset.mem_erase.mpr ⟨hne,hv⟩,hpos v hv⟩
 linarith
lemma sI {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {p:E} (hp:p∈ bU T) {x:E} (hx:x∈ convexHull ℝ (T:Set E)) :
  ∃ v∈ T,x∈ convexHull ℝ ((insert p (T.erase v):Finset E):Set E):=by
 have hpT:p∈ convexHull ℝ (T:Set E):=aW T hp
 have hpos:∀ v∈ T,0 < weights T p v:=(jr hT hpT).mp hp
 have hne:T.Nonempty:=by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have:=d7 hpT
  rw [h,Finset.sum_empty] at this
  exact zero_ne_one this
 obtain ⟨v₀,hv₀,hmin⟩:=
  Finset.exists_min_image T (fun v=>weights T x v / weights T p v) hne
 set s:ℝ:=weights T x v₀ / weights T p v₀ with hs
 have hs0:0≤ s:=div_nonneg (weights_nonneg hx hv₀) (hpos v₀ hv₀).le
 have ha:∀ v∈ T,0≤ weights T x v - s* weights T p v:=fun v hv=>by
  have h:=hmin v hv
  rw [le_div_iff₀ (hpos v hv)] at h
  linarith
 have ha₀:weights T x v₀ - s* weights T p v₀=0:=by
  rw [hs,div_mul_cancel₀ _ (hpos v₀ hv₀).ne',sub_self]
 have Cr:p∉ T.erase v₀:=kO hT hp hv₀
 have F5:∑ v∈ T,(weights T x v - s* weights T p v)=1 - s:=by
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,d7 hx,d7 hpT,mul_one]
 have A9:∑ v∈ T.erase v₀,(weights T x v - s* weights T p v)=1 - s:=by
  rw [←F5,←Finset.add_sum_erase T _ hv₀,ha₀,zero_add]
 have Eb:∑ v∈ T,(weights T x v - s* weights T p v) • v= x - s • p:=by
  simp_rw [sub_smul,mul_smul]
  rw [Finset.sum_sub_distrib,←Finset.smul_sum,c8 hx,c8 hpT]
 have zS:∑ v∈ T.erase v₀,(weights T x v - s* weights T p v) • v= x - s • p:=by
  rw [←Eb,←Finset.add_sum_erase T _ hv₀,ha₀,zero_smul,zero_add]
 set c:E→ℝ:=fun u=>if u= p then s else weights T x u - s* weights T p u with hc
 have hcp:c p= s:=by simp only [hc,ite_true]
 have hcu:∀ u∈ T.erase v₀,c u= weights T x u - s* weights T p u:=fun u hu=>by
  simp only [hc,ite_eq_right (ne_of_mem_of_not_mem hu Cr)]
 refine ⟨v₀,hv₀,aR.mpr ⟨c,?_,?_,?_⟩⟩
 ·intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  ·rw [h,hcp]
   exact hs0
  ·rw [hcu u h]
   exact ha u (Finset.mem_of_mem_erase h)
 ·rw [Finset.sum_insert Cr,hcp,Finset.sum_congr rfl hcu,A9]
  ring
 ·rw [Finset.sum_insert Cr,hcp,Finset.sum_congr rfl fun u hu=>by rw [hcu u hu],
   zS]
  abel
lemma gP [FiniteDimensional ℝ E] {n:ℕ} (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E)) (hcard:T.card= n+2) :
  cO n (⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E)):=by
 classical
 let e:Fin (n+2) ≃ T:=(Finset.equivFinOfCardEq hcard).symm
 let q:Fin (n+2)→ E:=fun i=>(e i:E)
 have hq:∀ i,q i∈ T:=fun i=>(e i).2
 have Qo:∀ i,e.symm ⟨q i,hq i⟩= i:=fun i=>by simp [q]
 have M8:Function.Injective q:=fun i j h=>e.injective (Subtype.ext h)
 let A:(Fin (n+2)→ℝ) →ₗ[ℝ] E:=Fintype.linearCombination ℝ q
 have hA:∀ x,A x=∑ i,x i • q i:=fun x=>by simp [A,Fintype.linearCombination_apply]
 let wx:(Fin (n+2)→ℝ)→ E→ℝ:=fun x v=>if h:v∈ T then x (e.symm ⟨v,h⟩) else 0
 have hwx:∀ x i,wx x (q i)= x i:=fun x i=>by simp only [wx,dite_eq_left (hq i),Qo]
 have Ac:∀ x,∑ v∈ T,wx x v=∑ i,x i:=fun x=>by
  rw [gO e]
  exact Finset.sum_congr rfl fun i _=>hwx x i
 have y6:∀ x,∑ v∈ T,wx x v • v= A x:=fun x=>by
  rw [gO e,hA]
  exact Finset.sum_congr rfl fun i _=>by rw [hwx x i]
 let g:E→ Fin (n+2)→ℝ:=fun y i=>weights T y (q i)
 have hg_mem:∀ y∈ convexHull ℝ (T:Set E),g y∈ Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=fun y hy=>
  ⟨fun i=>weights_nonneg hy (hq i),
   (gO e (weights T y)).symm.trans (d7 hy)⟩
 have hAg:∀ y∈ convexHull ℝ (T:Set E),A (g y)= y:=fun y hy=>by
  rw [hA]
  exact (gO e fun v=>weights T y v • v).symm.trans (c8 hy)
 have hinj:InjOn A (Convexity.StdSimplex.aZ ℝ (Fin (n+2))):=fun x hx x' hx' hxx'=>by
  have h:=kV hT ((Ac x).trans hx.2) ((Ac x').trans hx'.2)
   (by rw [y6 x,y6 x',hxx'])
  funext i
  rw [←hwx x i,←hwx x' i]
  exact h (q i) (hq i)
 set Q:=⋃ v∈ T,convexHull ℝ ((T.erase v:Finset E):Set E) with hQ
 have hmaps:MapsTo A (bZ (n+1)) Q:=by
  rintro x ⟨hx,i,hxi⟩
  refine mem_iUnion₂.mpr ⟨q i,hq i,?_⟩
  rw [hA,←Finset.add_sum_erase _ _ (Finset.mem_univ i),hxi,zero_smul,zero_add]
  have hsum:∑ j∈ Finset.univ.erase i,x j=1:=by
   rw [←hx.2,←Finset.add_sum_erase _ _ (Finset.mem_univ i),hxi,zero_add]
  refine (convex_convexHull ℝ _).sum_mem (fun j _=>hx.1 j) hsum fun j hj=>
   subset_convexHull ℝ _ ?_
  exact Finset.mem_coe.mpr
   (Finset.mem_erase.mpr ⟨fun h=>(Finset.mem_erase.mp hj).1 (M8 h),hq j⟩)
 have hsurj:SurjOn A (bZ (n+1)) Q:=by
  intro y hy
  obtain ⟨v,hv,hyv⟩:=mem_iUnion₂.mp hy
  have hyT:y∈ convexHull ℝ (T:Set E):=
   convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
  refine ⟨g y,⟨hg_mem y hyT,e.symm ⟨v,hv⟩,?_⟩,hAg y hyT⟩
  have hqv:q (e.symm ⟨v,hv⟩)= v:=by simp [q]
  simp only [g,hqv]
  exact bT hT (Finset.erase_subset v T) hyv hv
   (Finset.notMem_erase v T)
 have hbij:BijOn A (bZ (n+1)) Q:=⟨hmaps,hinj.mono fun x hx=>hx.1,hsurj⟩
 refine ⟨A,hbij,?_,?_⟩
 ·have hSU:bZ (n+1)=⋃ i:Fin (n+2),(Convexity.StdSimplex.aZ ℝ (Fin (n+2)) ∩
    (LinearMap.proj i:(Fin (n+2)→ℝ) →ₗ[ℝ] ℝ).toAffineMap ⁻¹'
     convexHull ℝ (({0}:Finset ℝ):Set ℝ)):=by
   ext x
   simp only [bZ,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,Finset.coe_singleton,convexHull_singleton,mem_singleton_iff,LinearMap.coe_toAffineMap,LinearMap.proj_apply]
   exact ⟨fun ⟨hx,i,hi⟩=>⟨i,hx,hi⟩,fun ⟨i,hx,hi⟩=>⟨hx,i,hi⟩⟩
  have hsub:Subsingleton {x // x∈({0}:Finset ℝ)}:=
   ⟨fun a b=>Subtype.ext ((Finset.mem_singleton.mp a.2).trans
    (Finset.mem_singleton.mp b.2).symm)⟩
  rw [hSU]
  refine kP _ (fun i=>?_)
   fun i=>⟨A.toAffineMap,fun _ _=>rfl⟩
  exact (o8 _).z4
   (dY _ (affineIndependent_of_subsingleton ℝ _)) _
 ·let qv:E→ Fin (n+2)→ℝ:=fun v=>
   if h:v∈ T then Pi.single (e.symm ⟨v,h⟩) (1:ℝ) else 0
  have hqv:∀ i,qv (e i)= Pi.single i 1:=fun i=>by
   simp only [qv,dite_eq_left (e i).2,Subtype.coe_eta,Equiv.symm_apply_apply]
  obtain ⟨B,hB⟩:=pL hT qv
  have hgB:EqOn g B (convexHull ℝ (T:Set E)):=by
   intro y hy
   have hw:=d7 hy
   have h1:∑ v∈ T,weights T y v • v= T.affineCombination ℝ id (weights T y):=
    (Finset.affineCombination_eq_linear_combination T id (weights T y) hw).symm
   have h2:∑ v∈ T,weights T y v • B v= T.affineCombination ℝ (B∘ id) (weights T y):=
    (Finset.affineCombination_eq_linear_combination T (B∘ id) (weights T y) hw).symm
   have Lh:B y=∑ v∈ T,weights T y v • B v:=by
    conv_lhs=>rw [←c8 hy]
    rw [h1,h2,Finset.map_affineCombination T id (weights T y) hw B]
   rw [Lh,Finset.sum_congr rfl fun v hv=>by rw [hB v hv],
    gO e fun v=>weights T y v • qv v]
   funext j
   simp only [g,q,Finset.sum_apply,Pi.smul_apply,hqv,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hQU:Q=⋃ v:T,convexHull ℝ ((T.erase v:Finset E):Set E):=by
   ext y
   rw [hQ,mem_iUnion₂,mem_iUnion]
   exact ⟨fun ⟨v,hv,h⟩=>⟨⟨v,hv⟩,h⟩,fun ⟨v,h⟩=>⟨v,v.2,h⟩⟩
  have hpl:bC B (⋃ v:T,convexHull ℝ ((T.erase v:Finset E):Set E)):=
   kP _
    (fun v=>dY _
     (cI hT (Finset.erase_subset _ T)))
    fun v=>⟨B,fun _ _=>rfl⟩
  rw [←hQU] at hpl
  refine hpl.congr fun y hy=>?_
  obtain ⟨v,hv,hyv⟩:=mem_iUnion₂.mp hy
  have hyT:y∈ convexHull ℝ (T:Set E):=
   convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
  rw [←hgB hyT]
  exact hinj (hbij.surjOn.mapsTo_invFunOn hy).1 (hg_mem y hyT)
   ((hbij.invOn_invFunOn.2 hy).trans (hAg y hyT).symm)
end Boundary
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Insert
variable [DecidableEq E]
lemma jw {p:E} {τ:Finset E} (hpτ:p∉τ) (hτ:AffineIndependent ℝ ((↑):τ→ E)) :AffineIndependent ℝ ((↑):{x // x∈(insert p τ:Finset E)}→ E) ↔
   ¬ ∃ c:E→ℝ,∑ v∈τ,c v=1∧∑ v∈τ,c v • v= p:=by
 constructor
 ·rintro h ⟨c,hc₁,hcp⟩;let e:E→ℝ:=fun u=>if u= p then 1 else -c u
  have he:∀ u∈τ,e u=-c u:=fun u hu=>by
   simp only [e,ite_eq_right (ne_of_mem_of_not_mem hu hpτ)]
  have h₀:∑ u∈ insert p τ,e u=0:=by rw [Finset.sum_insert hpτ,Finset.sum_congr rfl he,Finset.sum_neg_distrib,hc₁];simp [e]
  have h₁:∑ u∈ insert p τ,e u • u=0:=by
   rw [Finset.sum_insert hpτ,Finset.sum_congr rfl fun u hu=>by rw [he u hu]]
   simp only [e,ite_true,one_smul,neg_smul,Finset.sum_neg_distrib,hcp,add_neg_cancel]
  have:=eD h h₀ h₁ p (Finset.mem_insert_self p τ);simp [e] at this
 ·intro hnot;refine jd fun a ha₀ ha₁=>?_
  rw [Finset.sum_insert hpτ] at ha₀ ha₁;by_cases hap:a p=0
  ·rw [hap,zero_add] at ha₀;rw [hap,zero_smul,zero_add] at ha₁;have:=eD hτ ha₀ ha₁;intro u hu;rcases Finset.mem_insert.mp hu with h | h
   ·rw [h];exact hap
   ·exact this u h
  ·exfalso;refine hnot ⟨fun v=>-(a p)⁻¹* a v,?_,?_⟩
   ·rw [←Finset.mul_sum];have:∑ v∈τ,a v=-a p:=by linarith
    rw [this,neg_mul,mul_neg,neg_neg,inv_mul_cancel₀ hap]
   ·simp_rw [mul_smul];rw [←Finset.smul_sum,eq_neg_of_add_eq_zero_right ha₁,neg_smul,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ hap,one_smul]
end Insert
lemma dD.tD {p:E} {L L₁:Geometry.SimplicialComplex ℝ E}
  (h:dD p L) (h₁:bR L₁ L):dD p L₁ where
 g9:=by
  rw [h₁.gI]
  exact h.g9
 radial:=by
  rw [h₁.gI]
  exact h.radial
 indep:=by
  classical
  intro σ₁ hσ₁
  obtain ⟨σ,hσ,hsub⟩:=h₁.fG hσ₁
  have OC:p∉σ₁:=fun hp=>h.g9
   (h₁.gI▸ L₁.convexHull_subset_space hσ₁ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)))
  have k7:p∉σ:=h.kT hσ
  have Nb:AffineIndependent ℝ ((↑):{x // x∈(insert p σ:Finset E)}→ E):=by
   have:=h.indep σ hσ
   rwa [←Finset.coe_insert] at this
  have hmem:∀ v∈σ₁,v∈ convexHull ℝ (σ:Set E):=fun v hv=>
   hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
  rw [←Finset.coe_insert]
  refine (jw OC (L₁.indep hσ₁)).mpr ?_
  rintro ⟨c,hc₁,hcp⟩
  refine (jw k7 (L.indep hσ)).mp Nb
   ⟨fun u=>∑ v∈σ₁,c v* weights σ v u,?_,?_⟩
  ·rw [Finset.sum_comm,←hc₁]
   refine Finset.sum_congr rfl fun v hv=>?_
   rw [←Finset.mul_sum,d7 (hmem v hv),mul_one]
  ·simp_rw [Finset.sum_smul,mul_smul]
   rw [Finset.sum_comm,←hcp]
   refine Finset.sum_congr rfl fun v hv=>?_
   rw [←Finset.smul_sum,c8 (hmem v hv)]
lemma wZ {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) (hcard:2≤ T.card) {p:E} (hp:p∈ bU T) :
  dD p (aV T hT) where
 g9:=by
  classical
  rw [eo T hT hcard]
  exact sw hT hp
 radial:=by
  classical
  rw [eo T hT hcard]
  exact v8 hT hp
 indep:=by
  classical
  rintro τ ⟨Ak,-,hτ⟩
  have hpT:p∈ convexHull ℝ (T:Set E):=aW T hp
  have hpos:=(jr hT hpT).mp hp
  obtain ⟨v,vE,JM⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨Ak,hτ⟩)
  have hpτ:p∉τ:=fun h=>kO hT hp vE
   (Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem h JM,Ak h⟩)
  rw [←Finset.coe_insert]
  refine (jw hpτ (cI hT Ak)).mpr ?_
  rintro ⟨c,hc₁,hcp⟩
  let c':E→ℝ:=fun u=>if u∈τ then c u else 0
  have h:=kW hT hpT (w:=c') ?_ ?_ v vE
  ·simp only [c',ite_eq_right JM] at h
   exact (hpos v vE).ne' h
  ·simp only [c']
   rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr Ak]
   exact hc₁
  ·simp only [c',ite_smul,zero_smul]
   rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr Ak]
   exact hcp
section CZ
variable [DecidableEq E]
lemma q5 {p:E} {L L₁:Geometry.SimplicialComplex ℝ E} (h:dD p L) (h₁:bR L₁ L) :
  bR (c7 (h.tD h₁)) (c7 h):=by
 refine ⟨?_,?_⟩
 ·ext x;rw [dV,dV,h₁.gI]
 ·rintro t (ht | rfl | ⟨σ₁,hσ₁,rfl⟩)
  ·obtain ⟨σ,hσ,hsub⟩:=h₁.fG ht;exact ⟨σ,Or.inl hσ,hsub⟩
  ·exact ⟨{p},Or.inr (Or.inl rfl),subset_rfl⟩
  ·obtain ⟨σ,hσ,hsub⟩:=h₁.fG hσ₁;refine ⟨insert p σ,Or.inr (Or.inr ⟨σ,hσ,rfl⟩),?_⟩;refine convexHull_min ?_ (convex_convexHull ℝ _);intro u hu;rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with h' | h'
   ·rw [h'];exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
   ·exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ))
     (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr h')))
end CZ
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
section Embedding
variable (K:Geometry.SimplicialComplex ℝ E) (Θ:E→ G) (π:G →ᵃ[ℝ] E)
 (Qr:∀ s∈ K.faces,∀ v∈ s,π (Θ v)= v)
include Qr
variable [DecidableEq G]
end Embedding
section GlueData
variable (K₁:Geometry.SimplicialComplex ℝ E) (K₂:Geometry.SimplicialComplex ℝ F)
 (A₁:Geometry.SimplicialComplex ℝ E) (A₂:Geometry.SimplicialComplex ℝ F)
 (ψ:E→ F) (ψ':F→ E)
variable (E F) in
def x9:E× F×ℝ →ᵃ[ℝ] E:=AffineMap.fst
variable (E F) in
def yA:E× F×ℝ →ᵃ[ℝ] F:=AffineMap.fst.comp AffineMap.snd
variable (E F) in
def nP:E× F×ℝ →ₗ[ℝ] ℝ:=(LinearMap.snd ℝ F ℝ).comp (LinearMap.snd ℝ E (F×ℝ))
variable [DecidableEq E] [DecidableEq F]
structure iF:Prop where
 wQ:∀ s∈ A₁.faces,s.image ψ∈ A₂.faces
 image₂:∀ t∈ A₂.faces,t.image ψ'∈ A₁.faces
 left:∀ s∈ A₁.faces,∀ v∈ s,ψ' (ψ v)= v
 right:∀ t∈ A₂.faces,∀ u∈ t,ψ (ψ' u)= u
variable {A₁ A₂ ψ ψ'}
lemma iF.symm (h:iF A₁ A₂ ψ ψ'):iF A₂ A₁ ψ' ψ:=⟨h.image₂,h.wQ,h.right,h.left⟩
lemma iF.singleton_mem (h:iF A₁ A₂ ψ ψ') {v:E} (hv:{v}∈ A₁.faces) :
  {ψ v}∈ A₂.faces:=by have:=h.wQ _ hv;rwa [Finset.image_singleton] at this
end GlueData
section Kq
universe u
variable {n:ℕ} {X:Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
 [DecidableEq E] [DecidableEq F]
variable (K₁:Geometry.SimplicialComplex ℝ E) (A₁:Geometry.SimplicialComplex ℝ E) (ψ:E→ F)
 (g₁:E→ X) (g₂:F→ X)
variable {K₁ A₁ ψ g₁ g₂}
end Kq
end aD.Topology.aE
end
section
noncomputable section
namespace aD.Topology.SimplicialComplex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma y7 (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] :IsCompact K.space:=(Set.toFinite K.faces).isCompact_biUnion (fun s _=>s.finite_toSet.isCompact_convexHull ℝ)
end aD.Topology.SimplicialComplex
end
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
section Inverse
variable [DecidableEq E] [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E) (φ:E→ F)
 (hind:∀ σ∈ K.faces,AffineIndependent ℝ ((↑):{u // u∈σ.image φ}→ F))
 (hinj:InjOn (cE K φ) K.space)
lemma tJ :
  ∃ φ':F→ E,iF K (ko K φ hind hinj) φ φ':=by
 let V:Set E:={v | {v}∈ K.faces}
 have hV:∀ v∈ V,v∈ K.space:=fun v hv=>
  K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
 have hφV:InjOn φ V:=by
  intro v hv w hw hvw
  refine hinj (hV v hv) (hV w hw) ?_
  rw [jF K φ hv,jF K φ hw,hvw]
 have Fv:∀ σ∈ K.faces,∀ v∈σ,v∈ V:=fun σ hσ v hv=>
  K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
 have hψφ:∀ σ∈ K.faces,∀ v∈σ,Function.invFunOn φ V (φ v)= v:=fun σ hσ v hv=>
  hφV.leftInvOn_invFunOn (Fv σ hσ v hv)
 refine ⟨Function.invFunOn φ V,fun σ hσ=>⟨σ,hσ,rfl⟩,?_,hψφ,?_⟩
 ·rintro t ⟨σ,hσ,rfl⟩
  rw [Finset.image_image]
  have:σ.image (Function.invFunOn φ V∘φ)=σ.image id:=
   Finset.image_congr fun v hv=>hψφ σ hσ v hv
  rw [this,Finset.image_id]
  exact hσ
 ·rintro t ⟨σ,hσ,rfl⟩ u hu
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
  rw [hψφ σ hσ v hv]
end Inverse
section Transport
variable [DecidableEq E] [DecidableEq F] {A:Geometry.SimplicialComplex ℝ E}
 {B:Geometry.SimplicialComplex ℝ F} {φ:E→ F} {φ':F→ E}
end Transport
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma nD [FiniteDimensional ℝ E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x:E} (hx:x∈ K.space) :∃ K':Geometry.SimplicialComplex ℝ E,bR K' K∧ K'.faces.Finite ∧
   ({x}:Finset E)∈ K'.faces:=by
 have:Subsingleton {u // u∈({x}:Finset E)}:=
  ⟨fun a b=>Subtype.ext ((Finset.mem_singleton.mp a.2).trans
   (Finset.mem_singleton.mp b.2).symm)⟩
 have Nc:dM ({x}:Set E):=by
  have h:=gJ ({x}:Finset E)
   (affineIndependent_of_subsingleton ℝ _)
  rwa [Finset.coe_singleton,convexHull_singleton] at h
 obtain ⟨K',hsub,hfin,hunion⟩:=jA K
  (fun _:Unit=>({x}:Set E)) (fun _=>Nc) fun _=>singleton_subset_iff.mpr hx
 have hxmem:x∈({x}:Set E):=rfl;obtain ⟨s,⟨hs,hsx⟩,-⟩:=mem_iUnion₂.mp ((hunion ()).subset hxmem);have hmem:∀ w∈ s,w= x:=fun w hw=>Set.mem_singleton_iff.mp (hsx (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)))
 obtain ⟨v,hv⟩:=K'.nonempty_of_mem_faces hs;have hseq:s={x}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem v hv▸ hv,hmem⟩;exact ⟨K',hsub,hfin,hseq▸ hs⟩
lemma gQ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] (K₀:Geometry.SimplicialComplex ℝ E) [Finite K₀.faces] (K:Geometry.SimplicialComplex ℝ F) [Finite K.faces] {f:E→ F} (hf:aF f K₀.space K.space) :∃ (vW:Geometry.SimplicialComplex ℝ E) (K':Geometry.SimplicialComplex ℝ F) (φ':F→ E),bR vW K₀∧ vW.faces.Finite∧ bR K' K∧ K'.faces.Finite ∧
    iF vW K' f φ'∧ EqOn (cE vW f) f K₀.space:=by
 obtain ⟨K₁,hK₁,F6,hunion⟩:=jA K₀
  (fun τ:K.faces=>K₀.space∩ f ⁻¹' convexHull ℝ ((τ:Finset F):Set F))
  (fun τ=>hf.Aa
   (gJ _ (K.indep τ.2)) (K.convexHull_subset_space τ.2))
  fun _=>inter_subset_left
 have:Finite K₁.faces:=F6.to_subtype
 have Ds:K₁.space= K₀.space:=hK₁.gI
 have hpa:bC f K₁.space:=by
  rw [Ds]
  exact hf.jo
 obtain ⟨K₂,hK₂,JN,zR⟩:=hpa.jc K₁
 have:Finite K₂.faces:=JN.to_subtype
 have yD:K₂.space= K₀.space:=hK₂.gI.trans Ds
 have hinj:InjOn f K₀.space:=hf.bijOn.injOn
 choose A hA using zR
 have hsm:EqOn (cE K₂ f) f K₂.space:=by
  intro y hy
  obtain ⟨σ,hσ,E0⟩:=K₂.mem_space_iff.mp hy
  rw [fD K₂ f hσ E0,hA _ hσ E0]
  conv_rhs=>rw [←c8 E0]
  rw [k3 (A _ hσ) (d7 E0)]
  exact Finset.sum_congr rfl fun v hv=>by
   rw [hA _ hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
 have hind:∀ σ∈ K₂.faces,AffineIndependent ℝ ((↑):{u // u∈σ.image f}→ F):=by
  intro σ hσ
  have himg:σ.image f=σ.image (A σ hσ):=
   Finset.image_congr fun v hv=>hA σ hσ (subset_convexHull ℝ _ hv)
  rw [himg]
  refine kG (A σ hσ) (K₂.indep hσ) ?_
  intro y hy z hz hyz
  have hyK:y∈ K₀.space:=yD▸ K₂.convexHull_subset_space hσ hy
  have Qt:z∈ K₀.space:=yD▸ K₂.convexHull_subset_space hσ hz
  exact hinj hyK Qt (by rw [hA σ hσ hy,hA σ hσ hz,hyz])
 have hinj':InjOn (cE K₂ f) K₂.space:=by
  intro y hy z hz hyz
  rw [hsm hy,hsm hz] at hyz
  exact hinj (yD▸ hy) (yD▸ hz) hyz
 have OD:EqOn (cE K₂ f) f K₀.space:=by
  rw [←yD]
  exact hsm
 obtain ⟨φ',C4⟩:=tJ K₂ f hind hinj'
 refine ⟨K₂,ko K₂ f hind hinj',φ',hK₂.trans hK₁,JN,⟨?_,?_⟩,lG K₂ f hind hinj',C4,OD⟩
 ·rw [pN K₂ f hind hinj',hsm.image_eq,yD,hf.image_eq]
 ·rintro t ⟨σ,hσ,rfl⟩
  obtain ⟨σ₁,hσ₁,OE⟩:=hK₂.fG hσ
  have hxo:σ₁.centroid ℝ id∈ bU σ₁:=
   jV (K₁.nonempty_of_mem_faces hσ₁)
  have OH:σ₁.centroid ℝ id∈ convexHull ℝ ((σ₁:Finset E):Set E):=
   aW σ₁ hxo
  have hx₀:σ₁.centroid ℝ id∈ K₀.space:=
   Ds▸ K₁.convexHull_subset_space hσ₁ OH
  obtain ⟨τ,hτ,OI⟩:=K.mem_space_iff.mp (hf.bijOn.mapsTo hx₀)
  obtain ⟨s,⟨hs,hsP⟩,hxs⟩:=mem_iUnion₂.mp ((hunion ⟨τ,hτ⟩).subset ⟨hx₀,OI⟩)
  have Nd:σ₁⊆ s:=bY K₁ hσ₁ hs hxo hxs
  refine ⟨τ,hτ,?_⟩
  have himg:convexHull ℝ ((σ.image f:Finset F):Set F) =
    f '' convexHull ℝ ((σ:Finset E):Set E):=by
   rw [←iO K₂ f hσ (jv K₂ f hinj' hσ)]
   exact (hsm.mono (K₂.convexHull_subset_space hσ)).image_eq
  rw [himg]
  rintro _ ⟨y,hy,rfl⟩
  exact (hsP (convexHull_mono (Finset.coe_subset.mpr Nd) (OE hy))).2
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bR.singleton_mem {K' K:Geometry.SimplicialComplex ℝ E}
  (h:bR K' K) {p:E} (hp:{p}∈ K.faces):{p}∈ K'.faces:=by
 have hpK:p∈ K.space:=K.convexHull_subset_space hp (subset_convexHull ℝ _ (by simp))
 have hpK':p∈ K'.space:=h.gI▸ hpK;have hσ:=jQ hpK';have k7:=lX hpK';obtain ⟨t,ht,hsub⟩:=h.fG hσ
 have hpt:p∈ t:=
  iE K hp ht
   (hsub (aW _ k7))
 have CQ:((i9 K' p:Finset E):Set E)⊆ convexHull ℝ (t:Set E):=(subset_convexHull ℝ _).trans hsub
 have z7:((i9 K' p:Finset E):Set E) ⊆
   convexHull ℝ (({p}:Finset E):Set E):=
  lV (K.indep ht) (Finset.singleton_subset_iff.mpr hpt)
   CQ k7 (subset_convexHull ℝ _ (by simp))
 have heq:i9 K' p={p}:=by
  refine Finset.Subset.antisymm ?_ ?_
  ·intro v hv;have:=z7 (Finset.mem_coe.mpr hv);rw [Finset.coe_singleton,convexHull_singleton] at this;exact Finset.mem_singleton.mpr this
  ·intro v hv;rw [Finset.mem_singleton] at hv;subst hv;obtain ⟨w,hw₀,hw₁,hwp⟩:=k7;by_contra mC;obtain ⟨u,hu⟩:=K'.nonempty_of_mem_faces hσ;have:=z7 (Finset.mem_coe.mpr hu);rw [Finset.coe_singleton,convexHull_singleton] at this;exact mC (this▸ hu)
 rw [←heq];exact hσ
lemma gR [FiniteDimensional ℝ E] [DecidableEq E] {K' K:Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (h:bR K' K) {p:E} (hp:{p}∈ K.faces) :∃ f:E→ E,aF f (SimplicialComplex.aO K' {p}).space
   (SimplicialComplex.aO K {p}).space:=by
 have hp':{p}∈ K'.faces:=h.singleton_mem hp
 refine nW p (SimplicialComplex.aO K {p})
  (SimplicialComplex.aO K' {p}) (nV K)
  (kZ K') ?_ ?_
 ·intro σ hσ
  obtain ⟨oq,k7,hins⟩:=(SimplicialComplex.cw K' p σ).mp hσ
  obtain ⟨t,ht,hsub⟩:=h.fG hins
  have hpt:p∈ t:=iE K hp ht
   (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))))
  refine ⟨t.erase p,?_,fun w hw=>?_⟩
  ·refine (SimplicialComplex.cw K p _).mpr
    ⟨?_,Finset.notMem_erase p t,by rwa [Finset.insert_erase hpt]⟩
   obtain ⟨w,hw⟩:=oq
   have hwt:w∈ convexHull ℝ (t:Set E):=
    hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
   by_contra hne
   rw [Finset.not_nonempty_iff_eq_empty,Finset.erase_eq_empty_iff] at hne
   rcases hne with h0 | h0
   ·exact (K.nonempty_of_mem_faces ht).ne_empty h0
   ·rw [h0,Finset.coe_singleton,convexHull_singleton] at hwt
    exact k7 (hwt▸ hw)
  ·have hwt:w∈ convexHull ℝ ((insert p (t.erase p):Finset E):Set E):=by
    rw [Finset.insert_erase hpt]
    exact hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
   exact g5 hwt (ne_of_mem_of_not_mem hw k7)
 ·intro x hx
  have hxp:x≠ p:=ne_of_mem_of_not_mem hx (qM K)
  refine nC K' hp' (fun t ht0 ht1=>?_) hxp
  rw [h.gI]
  exact oa K hx ht0.le ht1
lemma iQ [FiniteDimensional ℝ E] [DecidableEq E] {K' K:Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (h:bR K' K) {p:E} (hp:{p}∈ K.faces) {n:ℕ} :cO n (SimplicialComplex.aO K' {p}).space ↔
   cO n (SimplicialComplex.aO K {p}).space:=by obtain ⟨f,hf⟩:=gR h hp;exact ⟨fun hs=>hs.dH hf,fun hs=>hs.dH hf.symm⟩
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sK {K' K:Geometry.SimplicialComplex ℝ E}
  (h:bR K' K) (x:E):kF K' x⊆ kF K x:=by intro y hy;obtain ⟨t,⟨ht,hxt⟩,hyt⟩:=mem_iUnion₂.mp hy;obtain ⟨s,hs,hsub⟩:=h.fG ht;exact mem_iUnion₂.mpr ⟨s,⟨hs,hsub hxt⟩,hsub hyt⟩
lemma gX [FiniteDimensional ℝ E] [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {u:E} (hu:{u}∈ K.faces) (J:Geometry.SimplicialComplex ℝ E) [Finite J.faces] (hJ:dD u J) (Fz:∀ x∈ kF K u,x≠ u → ∃ τ∈ J.faces,x∈ convexHull ℝ ((insert u τ:Finset E):Set E)) (Lk:∀ y∈ J.space,∀ t:ℝ,0 < t→ t≤1→ u+ t • (y - u)∈ K.space) :
  ∃ f:E→ E,aF f (SimplicialComplex.aO K {u}).space J.space:=by
 classical
 have Cm:u∈ K.space:=K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
 have hQ:∀ τ:J.faces,
   dM (convexHull ℝ ((insert u (τ:Finset E):Finset E):Set E)):=by
  intro τ
  refine gJ _ ?_
  have h:AffineIndependent ℝ ((↑):(insert u ((τ:Finset E):Set E):Set E)→ E):=
   hJ.indep τ τ.2
  rwa [←Finset.coe_insert] at h
 have Ip:∀ τ:J.faces,
   convexHull ℝ ((insert u (τ:Finset E):Finset E):Set E)⊆ K.space:=by
  intro τ x hx
  have JL:u∉(τ:Finset E):=hJ.kT τ.2
  rcases dN JL hx with rfl | ⟨z,hz,s,hs0,hs1,rfl⟩
  ·exact Cm
  ·exact Lk z (J.convexHull_subset_space τ.2 hz) s hs0 hs1
 obtain ⟨K',hK',hfin,hQ'⟩:=jA K
  (fun τ:J.faces=>convexHull ℝ ((insert u (τ:Finset E):Finset E):Set E)) hQ Ip
 have:Finite K'.faces:=hfin.to_subtype
 have hu':{u}∈ K'.faces:=hK'.singleton_mem hu
 have BK:∀ σ∈(SimplicialComplex.aO K' {u}).faces,∃ τ∈ J.faces,∀ w∈σ,
   ∃ s:ℝ,0 < s∧ u+ s • (w - u)∈ convexHull ℝ (τ:Set E):=by
  intro σ hσ
  obtain ⟨oq,pC,hins⟩:=(SimplicialComplex.cw K' u σ).mp hσ
  obtain ⟨x,hx⟩:∃ x,x∈ bU (insert u σ):=
   ⟨_,jV (Finset.insert_nonempty u σ)⟩
  have Ao:x∈ convexHull ℝ ((insert u σ:Finset E):Set E):=
   aW _ hx
  have hxu:x≠ u:=by
   intro hxu
   have hsub:=bY K' hins hu' hx
    (by rw [hxu]; exact subset_convexHull ℝ _ (by simp))
   obtain ⟨w,hw⟩:=oq
   have hw':=Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hw))
   exact pC (hw'▸ hw)
  have Lm:x∈ kF K u:=by
   obtain ⟨t,ht,hsub⟩:=hK'.fG hins
   exact mem_iUnion₂.mpr ⟨t,⟨ht,hsub (subset_convexHull ℝ _ (by simp))⟩,hsub Ao⟩
  obtain ⟨τ,hτ,hxτ⟩:=Fz x Lm hxu
  have hxQ:convexHull ℝ ((insert u τ:Finset E):Set E) =
    ⋃ s∈{s∈ K'.faces | convexHull ℝ (s:Set E) ⊆
     convexHull ℝ ((insert u τ:Finset E):Set E)},convexHull ℝ (s:Set E):=
   hQ' ⟨τ,hτ⟩
  rw [hxQ] at hxτ
  obtain ⟨s,⟨hs,hsQ⟩,hxs⟩:=mem_iUnion₂.mp hxτ
  have hsub:insert u σ⊆ s:=
   bY K' hins hs hx hxs
  refine ⟨τ,hτ,fun w hw=>?_⟩
  have Qu:w∈ convexHull ℝ ((insert u τ:Finset E):Set E):=
   hsQ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem hw))))
  exact g5 Qu (ne_of_mem_of_not_mem hw pC)
 have hsurj:∀ x∈ J.space,∃ s:ℝ,0 < s ∧
   u+ s • (x - u)∈(SimplicialComplex.aO K' {u}).space:=by
  intro x hx
  have hxu:x≠ u:=ne_of_mem_of_not_mem hx hJ.g9
  refine nC K' hu' (fun t ht0 ht1=>?_) hxu
  rw [hK'.gI]
  exact Lk x hx t ht0 ht1
 obtain ⟨f,hf⟩:=nW u J
  (SimplicialComplex.aO K' {u}) hJ.radial (kZ K') BK hsurj
 obtain ⟨g,hg⟩:=gR hK' hu
 exact ⟨_,hg.symm.trans hf⟩
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma r5 (A:E →ᵃ[ℝ] F) {σ:Finset E} {z:E}
  (hz:z∈ convexHull ℝ (σ:Set E)):A z=∑ v∈σ,weights σ z v • A v:=by
 have hw:=d7 hz;have h1:∑ v∈σ,weights σ z v • v=σ.affineCombination ℝ id (weights σ z):=(Finset.affineCombination_eq_linear_combination σ id (weights σ z) hw).symm;have h2:∑ v∈σ,weights σ z v • A v=σ.affineCombination ℝ (A∘ id) (weights σ z):=(Finset.affineCombination_eq_linear_combination σ (A∘ id) (weights σ z) hw).symm;conv_lhs=>rw [←c8 hz]
 rw [h1,h2,Finset.map_affineCombination σ id (weights σ z) hw A]
section Kr
variable [DecidableEq E]
lemma uW {p:E} {L:Geometry.SimplicialComplex ℝ E} (h:dD p L) {φ:E→ F} {q:F} (hφp:φ p= q) {f:E→ F} {σ:Finset E} (hσ:σ∈ L.faces) {A:E →ᵃ[ℝ] F} (hA:EqOn f A (convexHull ℝ (σ:Set E))) (hφ:∀ v∈σ,φ v= f v) {z:E} (hz:z∈ convexHull ℝ (σ:Set E)) {s:ℝ} (hs0:0≤ s)
  (hs1:s≤1):cE (c7 h) φ (p+ s • (z - p))= q+ s • (f z - q):=by
 have hins:insert p σ∈(c7 h).faces:=Or.inr (Or.inr ⟨σ,hσ,rfl⟩);have k7:p∉σ:=h.kT hσ;have hx:p+ s • (z - p)∈ convexHull ℝ ((insert p σ:Finset E):Set E):=jR hz hs0 hs1;rw [fD _ φ hins hx]
 have hw:∀ v∈ insert p σ,weights (insert p σ) (p+ s • (z - p)) v =
   if v= p then 1 - s else s* weights σ z v:=by
  refine kW ((c7 h).indep hins) hx ?_ ?_
  ·rw [Finset.sum_insert k7,ite_eq_left rfl,
    Finset.sum_congr rfl fun v hv=>ite_eq_right (ne_of_mem_of_not_mem hv k7),←Finset.mul_sum,
    d7 hz]
   ring
  ·rw [Finset.sum_insert k7,ite_eq_left rfl,
    Finset.sum_congr rfl fun v hv=>by rw [ite_eq_right (ne_of_mem_of_not_mem hv k7)]]
   simp_rw [mul_smul];rw [←Finset.smul_sum,c8 hz,dS]
 rw [Finset.sum_congr rfl fun v hv=>by rw [hw v hv],Finset.sum_insert k7,ite_eq_left rfl,hφp,
  Finset.sum_congr rfl fun v hv=>by
   rw [ite_eq_right (ne_of_mem_of_not_mem hv k7),hφ v hv,hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]]
 simp_rw [mul_smul];rw [←Finset.smul_sum,←r5 A hz,←hA hz,dS]
lemma oT {p:E} {L:Geometry.SimplicialComplex ℝ E} (h:dD p L) {φ:E→ F} {q:F} (hφp:φ p= q) :
  cE (c7 h) φ p= q:=by rw [jF _ φ (Or.inr (Or.inl rfl)),hφp]
lemma kQ {p:E} {L:Geometry.SimplicialComplex ℝ E} (h:dD p L) {φ:E→ F} {q:F} (hφp:φ p= q) {f:E→ F} (zR:∀ σ∈ L.faces,∃ A:E →ᵃ[ℝ] F,EqOn f A (convexHull ℝ (σ:Set E))) (hφ:∀ σ∈ L.faces,∀ v∈σ,φ v= f v) {z:E} (hz:z∈ L.space) {s:ℝ} (hs0:0≤ s)
  (hs1:s≤1):cE (c7 h) φ (p+ s • (z - p))= q+ s • (f z - q):=by obtain ⟨σ,hσ,D9⟩:=L.mem_space_iff.mp hz;obtain ⟨A,hA⟩:=zR σ hσ;exact uW h hφp hσ hA (hφ σ hσ) D9 hs0 hs1
end Kr
lemma j3 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {p:E} {L:Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL:dD p L) {q:F} {L':Geometry.SimplicialComplex ℝ F} [Finite L'.faces] (hL':dD q L') {f:E→ F} (hf:aF f L.space L'.space) :∃ g:E→ F,aF g (c7 hL).space (c7 hL').space ∧ EqOn g f L.space∧ g p= q ∧
   ∀ z∈ L.space,∀ s:ℝ,0≤ s→ s≤1→ g (p+ s • (z - p))= q+ s • (f z - q):=by
 obtain ⟨L₁,hL₁,F6,zR⟩:=hf.jo.jc L
 obtain ⟨N8,Jp,Ln,Nh⟩:=
  hf.jY.jc L'
 have h₁:dD p L₁:=hL.tD hL₁
 have h'₁:dD q N8:=hL'.tD Jp
 have hC₁:Finite (c7 h₁).faces:=(og h₁ F6).to_subtype
 have Q6:Finite (c7 h'₁).faces:=(og h'₁ Ln).to_subtype
 set f':F→ E:=Function.invFunOn f L.space with Qv
 let φ:E→ F:=fun v=>if v= p then q else f v
 let φ':F→ E:=fun u=>if u= q then p else f' u
 have hφp:φ p= q:=by simp [φ]
 have Lq:φ' q= p:=by simp [φ']
 have hφ:∀ σ∈ L₁.faces,∀ v∈σ,φ v= f v:=fun σ hσ v hv=>by
  simp only [φ,ite_eq_right (ne_of_mem_of_not_mem hv (h₁.kT hσ))]
 have hφ':∀ σ∈ N8.faces,∀ v∈σ,φ' v= f' v:=fun σ hσ v hv=>by
  simp only [φ',ite_eq_right (ne_of_mem_of_not_mem hv (h'₁.kT hσ))]
 set g:=cE (c7 h₁) φ with QX
 set g':=cE (c7 h'₁) φ' with Qw
 have kC:(c7 h₁).space=(c7 hL).space:=
  (q5 hL hL₁).gI
 have z8:(c7 h'₁).space=(c7 hL').space:=
  (q5 hL' Jp).gI
 have hg_apply:∀ z∈ L.space,∀ s:ℝ,0≤ s→ s≤1 →
   g (p+ s • (z - p))= q+ s • (f z - q):=fun z hz s hs0 hs1=>
  kQ h₁ hφp zR hφ (hL₁.gI▸ hz) hs0 hs1
 have BL:∀ w∈ L'.space,∀ s:ℝ,0≤ s→ s≤1 →
   g' (q+ s • (w - q))= p+ s • (f' w - p):=fun w hw s hs0 hs1=>
  kQ h'₁ Lq Nh hφ' (Jp.gI▸ hw) hs0 hs1
 have hgp:g p= q:=oT h₁ hφp
 have Jq:g' q= p:=oT h'₁ Lq
 have hff':∀ z∈ L.space,f' (f z)= z:=fun z hz=>hf.bijOn.invOn_invFunOn.1 hz
 have OJ:∀ w∈ L'.space,f (f' w)= w:=fun w hw=>hf.bijOn.invOn_invFunOn.2 hw
 have hmaps:MapsTo g (c7 hL).space (c7 hL').space:=by
  intro x hx
  rcases (dV hL).mp hx with hxp | ⟨z,hz,s,hs,hs',rfl⟩
  ·rw [hxp,hgp]
   exact qN hL'
  ·rw [hg_apply z hz s hs.le hs']
   exact (dV hL').mpr (Or.inr ⟨f z,hf.bijOn.mapsTo hz,s,hs,hs',rfl⟩)
 have Iw:MapsTo g' (c7 hL').space (c7 hL).space:=by
  intro y hy
  rcases (dV hL').mp hy with hyq | ⟨w,hw,s,hs,hs',rfl⟩
  ·rw [hyq,Jq]
   exact qN hL
  ·rw [BL w hw s hs.le hs']
   exact (dV hL).mpr
    (Or.inr ⟨f' w,hf.bijOn.surjOn.mapsTo_invFunOn hw,s,hs,hs',rfl⟩)
 have hinv:InvOn g' g (c7 hL).space (c7 hL').space:=by
  refine ⟨fun x hx=>?_,fun y hy=>?_⟩
  ·rcases (dV hL).mp hx with hxp | ⟨z,hz,s,hs,hs',rfl⟩
   ·rw [hxp,hgp,Jq]
   ·rw [hg_apply z hz s hs.le hs',BL _ (hf.bijOn.mapsTo hz) s hs.le hs',hff' z hz]
  ·rcases (dV hL').mp hy with hyq | ⟨w,hw,s,hs,hs',rfl⟩
   ·rw [hyq,Jq,hgp]
   ·rw [BL w hw s hs.le hs',hg_apply _ (hf.bijOn.surjOn.mapsTo_invFunOn hw) s hs.le hs',
     OJ w hw]
 have hbij:BijOn g (c7 hL).space (c7 hL').space:=hinv.bijOn hmaps Iw
 refine ⟨g,⟨hbij,?_,?_⟩,fun z hz=>?_,hgp,hg_apply⟩
 ·rw [←kC]
  exact jB _ φ
 ·have hpl:bC g' (c7 hL').space:=by
   rw [←z8]
   exact jB _ φ'
  refine hpl.congr fun y hy=>?_
  have h1:=hbij.invOn_invFunOn
  exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (Iw hy) ((h1.2 hy).trans (hinv.2 hy).symm)
 ·have:=hg_apply z hz 1 zero_le_one le_rfl
  rwa [one_smul,add_sub_cancel,one_smul,add_sub_cancel] at this
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zB (K:Geometry.SimplicialComplex ℝ E) (x:E) :kF K x⊆ K.space:=iUnion₂_subset fun _ hs=>K.convexHull_subset_space hs.1
section Facets
variable [DecidableEq E]
lemma oD {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E))
  (hcard:2≤ T.card) {v:E} (hv:v∈ T):T.erase v∈(aV T hT).faces:=by
 refine ⟨Finset.erase_subset v T,?_,?_⟩
 ·rw [←Finset.card_pos,Finset.card_erase_of_mem hv];omega
 ·intro h;have:=Finset.notMem_erase v T;rw [h] at this;exact this hv
end Facets
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Std
variable (n:ℕ)
noncomputable def bF:Finset (Fin (n+2)→ℝ):=Finset.univ.image fun i:Fin (n+2)=>(Pi.single i (1:ℝ):Fin (n+2)→ℝ)
noncomputable def DB:Fin (n+2)→ℝ:=fun _=>((n:ℝ)+2)⁻¹
lemma qU :
  Function.Injective fun i:Fin (n+2)=>(Pi.single i (1:ℝ):Fin (n+2)→ℝ):=by intro i j h;by_contra hij;have h1:(Pi.single i (1:ℝ):Fin (n+2)→ℝ) i=(Pi.single j (1:ℝ):Fin (n+2)→ℝ) i:=congrFun h i;rw [Pi.single_eq_same,Pi.single_eq_of_ne hij] at h1;exact one_ne_zero h1
lemma zG :((bF n:Finset (Fin (n+2)→ℝ)):Set (Fin (n+2)→ℝ)) =
   Set.range fun i:Fin (n+2)=>(Pi.single i (1:ℝ):Fin (n+2)→ℝ):=by rw [bF,Finset.coe_image,Finset.coe_univ,Set.image_univ]
lemma aP :
  AffineIndependent ℝ ((↑):bF n→(Fin (n+2)→ℝ)):=by
 have hlin:LinearIndependent ℝ fun i:Fin (n+2)=>(Pi.single i (1:ℝ):Fin (n+2)→ℝ):=by
  have h:=(Pi.basisFun ℝ (Fin (n+2))).linearIndependent
  have heq:(⇑(Pi.basisFun ℝ (Fin (n+2))):Fin (n+2)→ Fin (n+2)→ℝ) =
    fun i=>Pi.single i 1:=funext fun i=>by simp
  rwa [heq] at h
 have h:=hlin.affineIndependent.range;rwa [←zG] at h
lemma gT:(bF n).card= n+2:=by rw [bF,Finset.card_image_of_injective _ (qU n),Finset.card_univ,Fintype.card_fin]
lemma j6:2≤(bF n).card:=by rw [gT];omega
lemma g7 :convexHull ℝ ((bF n:Finset (Fin (n+2)→ℝ)):Set (Fin (n+2)→ℝ)) =
   Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by
 have hfun:(fun i:Fin (n+2)=>(Pi.single i (1:ℝ):Fin (n+2)→ℝ)) =
   fun i j=>if i= j then (1:ℝ) else 0:=by
  funext i j;rw [Pi.single_apply];by_cases h:i= j
  ·simp [h]
  ·simp [h,Ne.symm h]
 rw [zG,hfun,Convexity.StdSimplex.s7]
lemma jS:DB n∈ bU (bF n):=by
 have hn2:((n:ℝ)+2)≠0:=by positivity
 refine ⟨fun _=>((n:ℝ)+2)⁻¹,fun _ _=>inv_pos.mpr (by positivity),?_,?_⟩
 ·rw [Finset.sum_const,gT,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
   mul_inv_cancel₀ hn2]
 ·rw [bF,Finset.sum_image fun i _ j _ h=>qU n h]
  funext j;simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true];rfl
lemma r6 :dD (DB n) (aV (bF n) (aP n)):=wZ _ (j6 n) (jS n)
lemma tP :
  (c7 (r6 n)).space= Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by
 rw [←g7];ext x;rw [dV];constructor
 ·rintro (hxp | ⟨z,hz,s,hs,hs',rfl⟩)
  ·rw [hxp];exact aW _ (jS n)
  ·rw [eo _ _ (j6 n)] at hz;obtain ⟨v,-,hzv⟩:=mem_iUnion₂.mp hz;have Qy:z∈ convexHull ℝ ((bF n:Finset _):Set _):=convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v _)) hzv;rw [dS]
   exact (convex_convexHull ℝ _) (aW _ (jS n))
    Qy (by linarith) hs.le (by ring)
 ·intro hx
  obtain ⟨v,hv,hxv⟩:=sI (aP n)
   (jS n) hx
  rcases dN
   (kO (aP n)
    (jS n) hv) hxv with
   hxp | ⟨z,hz,s,hs,hs',rfl⟩
  ·exact Or.inl hxp
  ·refine Or.inr ⟨z,?_,s,hs,hs',rfl⟩
   exact Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨_,oD _ (j6 n) hv,hz⟩
lemma iW :
  cO n (aV (bF n) (aP n)).space:=by rw [eo _ _ (j6 n)];exact gP _ (aP n) (gT n)
end Std
lemma dD.zU [FiniteDimensional ℝ E] [DecidableEq E] {p:E} {L:Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL:dD p L) {n:ℕ}
  (qG:cO n L.space):c9 (n+1) (c7 hL).space:=by obtain ⟨f,hf⟩:=qG;obtain ⟨f₀,hf₀⟩:=iW n;have hfin:Finite (aV (bF n) (aP n)).faces:=(dL _ _).to_subtype;have hhomeo:=hf₀.symm.trans hf;obtain ⟨g,hg,-,-,-⟩:=j3 (r6 n) hL hhomeo;rw [tP] at hg;exact ⟨g,hg⟩
lemma Br [FiniteDimensional ℝ E] [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p:E} (hp:{p}∈ K.faces) {n:ℕ} (qG:cO n (SimplicialComplex.aO K {p}).space) :
  c9 (n+1) (kF K p):=by rw [uO K hp];exact (kZ K).zU qG
end aD.Topology.aE
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
namespace aD.Topology.SimplicialComplex
universe u
variable {ι:Type u} [LinearOrder ι] (K:PreAbstractSimplicialComplex ι)
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory Simplicial
namespace aD.Topology.SimplicialComplex
universe u
variable {ι:Type u} [LinearOrder ι] {K L Q:PreAbstractSimplicialComplex ι}
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u
namespace aD.SSet
variable {X:_root_.SSet.{u}} (s:X.N)
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
namespace aD.Topology.SimplicialComplex
universe u
variable {ι:Type u} [LinearOrder ι]
variable (K:PreAbstractSimplicialComplex ι) (s:Finset ι) (hs:s∈ K)
 {n:ℕ} (hn:s.card= n+1)
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open Finset
open Convexity.StdSimplex
namespace aD.Simplex
variable {ι κ E:Type*} [Fintype ι] [Fintype κ]
 [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Simplex
end
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex
namespace aD.Topology.SimplicialComplex
universe u
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
 (K:Geometry.SimplicialComplex ℝ E)
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open Convexity.StdSimplex
namespace aD.Simplex
variable {ι E:Type*} [Fintype ι]
 [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Simplex
end
end
section
noncomputable section
open scoped BigOperators
open Convexity.StdSimplex
namespace aD.Simplex
variable {I:Type*} [Fintype I] [Nonempty I]
def boundary (I:Type*) [Fintype I]:Set (aZ ℝ I):={x | ∃ i:I,x.val i=0}
end aD.Simplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace aD.Simplex
variable {ι E:Type*} [Fintype ι]
 [NormedAddCommGroup E] [NormedSpace ℝ E]
end aD.Simplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace aD.Topology.SimplicialComplex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:Geometry.SimplicialComplex ℝ E) {s:Finset E}
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace aD.Topology.SimplicialComplex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:Geometry.SimplicialComplex ℝ E) {s:Finset E}
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open Convexity.StdSimplex
namespace aD.Simplex
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
end aD.Simplex
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u
namespace aD.SSet
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
namespace aD.Topology.SimplicialComplex
universe u
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
 (K:Geometry.SimplicialComplex ℝ E) (s:Finset E) (hs:s∈ K.faces)
 {n:ℕ} (hn:s.card= n+1)
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory Simplicial
namespace aD.Topology.SimplicialComplex
universe u
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
 {K L:Geometry.SimplicialComplex ℝ E}
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace aD.Topology.SimplicialComplex
variable {ι:Type*}
section Geometry
variable {𝕜 E:Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
end Geometry
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace aD.SSet
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace aD.Topology.SimplicialComplex
universe u
variable {ι:Type u} [LinearOrder ι]
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace aD.SSet
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
namespace aD.Topology.SimplicialComplex
universe u
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
end aD.Topology.SimplicialComplex
end
end
section
open Finset
namespace aD.Topology.SimplicialComplex
noncomputable section
variable {ι:Type*} (K:PreAbstractSimplicialComplex ι) [Finite K.faces]
end
end aD.Topology.SimplicialComplex
end
section
noncomputable section
open Convexity.StdSimplex
namespace aD.Simplex
end aD.Simplex
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
open Convexity.StdSimplex
universe u
namespace aD.SSet
end aD.SSet
end
end
section
noncomputable section
universe u v
open Convexity.StdSimplex
namespace aD.Simplex
variable (I:Type v) [Fintype I]
end aD.Simplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology
universe u
open Convexity.StdSimplex
namespace aD.Simplex.Bc
variable {I:Type u} [Fintype I] [Nonempty I]
def DG:TopCat.of (boundary I) ⟶ TopCat.of (aZ ℝ I):=TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
variable {X P:TopCat.{u}} {g:TopCat.of (boundary I) ⟶ X}
 {r:TopCat.of (aZ ℝ I) ⟶ P} {b:X ⟶ P}
 (h:IsPushout DG g r b)
include h
end aD.Simplex.Bc
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
open Convexity.StdSimplex
namespace aD.Simplex
variable {I:Type u} [Fintype I] [Nonempty I]
 {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.Simplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology
universe u
open Convexity.StdSimplex
namespace aD.Simplex.Bc
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable {I:Type u} [Fintype I] [Nonempty I]
 {X P:TopCat.{u}} {g:TopCat.of (boundary I) ⟶ X}
 {r:TopCat.of (aZ ℝ I) ⟶ P} {b:X ⟶ P}
 (h:IsPushout DG g r b)
include h
end aD.Simplex.Bc
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Topology
open Convexity.StdSimplex (aZ)
universe u
namespace aD.SSet
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable {n:ℕ} {X Y:_root_.SSet.{u}}
 (g:(_root_.SSet.boundary n:_root_.SSet.{u}) ⟶ X) (r:Δ[n] ⟶ Y)
variable {g r} {b:X ⟶ Y} (h:IsPushout (_root_.SSet.boundary n).ι g r b)
include h
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace aD.SSet
variable {k:Type u} [Ring k]
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
universe u
namespace aD.SSet
variable {A B X Y:_root_.SSet.{u}}
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
variable {f:A ⟶ X} {g:B ⟶ Y} {a:A ⟶ B} {b:X ⟶ Y}
 (w:CategoryTheory.CategoryStruct.comp (f) (b)= CategoryTheory.CategoryStruct.comp (a) (g))
include w
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
universe u
namespace aD.SSet
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
 {n:ℕ} {X Y:_root_.SSet.{u}}
 {g:(_root_.SSet.boundary n:_root_.SSet) ⟶ X}
 {r:(Δ[n]:_root_.SSet) ⟶ Y} {b:X ⟶ Y}
 (h:IsPushout (_root_.SSet.boundary n).ι g r b)
include h
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
namespace aD.SSet
variable {k:Type u} [Ring k] (R:ModuleCat.{u} k)
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits DirectSum
universe u
namespace aD.SSet
variable {k:Type u} [Field k] (X:_root_.SSet.{u}) (R:ModuleCat.{u} k)
variable (k)
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
namespace aD.SSet
variable (k:Type u) [Field k] (X:_root_.SSet.{u}) [X.Finite]
end aD.SSet
end
end
section
noncomputable section
open CategoryTheory
namespace aD.Topology.SimplicialComplex
universe u
variable {ι:Type u} [LinearOrder ι] (K:PreAbstractSimplicialComplex ι) [Finite K.faces]
end aD.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace aD.Topology.SimplicialComplex
universe u
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces]
 (k:Type u) [Field k]
end aD.Topology.SimplicialComplex
end
end
section
open Finset
namespace aD.Topology.SimplicialComplex
variable {ι:Type*}
noncomputable section
end
end aD.Topology.SimplicialComplex
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma cO.jU [FiniteDimensional ℝ E] {n:ℕ} {P:Set E}
  (hP:cO n P):dM P:=by
 obtain ⟨f,hf⟩:=hP;obtain ⟨g,hg⟩:=iW n;have:Finite (aV (bF n) (aP n)).faces:=(dL _ _).to_subtype;have h:=hg.symm.trans hf;rw [←h.image_eq]
 exact dM.jZ (kH _)
  h.jo h.bijOn.injOn
def nF:Prop:=∀ (n:ℕ) (f:(Fin (n+1)→ℝ)→(Fin (n+2)→ℝ)),
 ¬ aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+1))) (bZ (n+1))
lemma c9.pO [Fact nF] {n:ℕ} {P:Set E} (hB:c9 n P)
  (hS:cO n P):False:=by obtain ⟨f,hf⟩:=hB;obtain ⟨g,hg⟩:=hS;exact (Fact.out:nF) n _ (hf.trans hg.symm)
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
section Star
variable [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) (v:E)
end Star
section Kt
variable [DecidableEq E] [DecidableEq F] {K:Geometry.SimplicialComplex ℝ E}
 {L:Geometry.SimplicialComplex ℝ F} {φ:E→ F} {φ':F→ E}
lemma iF.lH [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Finite K.faces] [Finite L.faces] (h:iF K L φ φ') :aF (cE K φ) K.space L.space:=oP K L φ φ' h.wQ h.image₂ h.left h.right
lemma iF.BT (h:iF K L φ φ') {t:Finset E} {v:E}
  (hvt:insert v t∈ K.faces) (hv:v∉ t):φ v∉ t.image φ:=by intro hmem;obtain ⟨w,hw,hwv⟩:=Finset.mem_image.mp hmem;have h1:=h.left _ hvt w (Finset.mem_insert_of_mem hw);have h2:=h.left _ hvt v (Finset.mem_insert_self v t);rw [hwv] at h1;rw [h1] at h2;exact hv (h2▸ hw)
lemma iF.aO (h:iF K L φ φ') {v:E} (hv:{v}∈ K.faces) :iF (SimplicialComplex.aO K {v}) (SimplicialComplex.aO L {φ v})
   φ φ':=by
 have hφv:{φ v}∈ L.faces:=h.singleton_mem hv;refine ⟨?_,?_,?_,?_⟩
 ·intro t ht;rw [SimplicialComplex.cw] at ht ⊢;obtain ⟨htne,hvt,hins⟩:=ht;refine ⟨htne.image φ,h.BT hins hvt,?_⟩;rw [←Finset.image_insert];exact h.wQ _ hins
 ·intro t ht;rw [SimplicialComplex.cw] at ht ⊢;obtain ⟨htne,hvt,hins⟩:=ht;have Fw:=h.image₂ _ hins;rw [Finset.image_insert,h.left _ hv v (Finset.mem_singleton_self v)] at Fw;refine ⟨htne.image φ',?_,Fw⟩;have:=h.symm.BT hins hvt;rwa [h.left _ hv v (Finset.mem_singleton_self v)] at this
 ·intro t ht w hw;rw [SimplicialComplex.cw] at ht;exact h.left _ ht.2.2 w (Finset.mem_insert_of_mem hw)
 ·intro t ht u hu;rw [SimplicialComplex.cw] at ht;exact h.right _ ht.2.2 u (Finset.mem_insert_of_mem hu)
end Kt
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Facet
variable [DecidableEq E] {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {a:E}
 (ha:a∈ T) {p:E} (hp:p∈ bU (T.erase a))
include hT hp
end Facet
section F7
variable [DecidableEq E] {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {a:E}
 (ha:a∈ T)
include hT ha
omit [DecidableEq E] in
lemma qH (hcard:2≤ T.card) :
  ({a}:Finset E)∈(aV T hT).faces:=by
 refine ⟨Finset.singleton_subset_iff.mpr ha,Finset.singleton_nonempty a,fun h=>?_⟩
 have hc:=congrArg Finset.card h;rw [Finset.card_singleton] at hc;omega
lemma uY (hcard:2≤ T.card) :kF (aV T hT) a =
   ⋃ v∈ T.erase a,convexHull ℝ ((T.erase v:Finset E):Set E):=by
 ext x;constructor
 ·intro hx;obtain ⟨s,⟨⟨hsT,-,Ec⟩,has⟩,hxs⟩:=mem_iUnion₂.mp hx;have haS:a∈ s:=jq hT hsT ha has;obtain ⟨v,vE,hvs⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsT,Ec⟩);have hva:v≠ a:=fun h=>hvs (h▸ haS)
  refine mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨hva,vE⟩,?_⟩;refine convexHull_mono (Finset.coe_subset.mpr fun u hu=>?_) hxs
  exact Finset.mem_erase.mpr ⟨fun h=>hvs (h▸ hu),hsT hu⟩
 ·intro hx;obtain ⟨v,hv,hxv⟩:=mem_iUnion₂.mp hx;refine mem_iUnion₂.mpr ⟨T.erase v,⟨oD hT hcard (Finset.mem_of_mem_erase hv),?_⟩,hxv⟩;exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hv).symm,ha⟩))
lemma sO :SimplicialComplex.aO (aV T hT) {a} =
   aV (T.erase a) (cI hT (Finset.erase_subset a T)):=by
 ext τ;rw [SimplicialComplex.cw,dW,dW];constructor
 ·rintro ⟨hne,JO,hsub,-,OL⟩
  refine ⟨fun u hu=>Finset.mem_erase.mpr ⟨fun h=>JO (h▸ hu),
   hsub (Finset.mem_insert_of_mem hu)⟩,hne,fun h=>OL ?_⟩
  rw [h,Finset.insert_erase ha]
 ·rintro ⟨hsub,hne,OO⟩;have JO:a∉τ:=fun h=>Finset.notMem_erase a T (hsub h)
  refine ⟨hne,JO,Finset.insert_subset ha (hsub.trans (Finset.erase_subset a T)),
   Finset.insert_nonempty _ _,fun h=>OO ?_⟩
  rw [←h,Finset.erase_insert JO]
lemma BU [FiniteDimensional ℝ E] {n:ℕ} (hcard:T.card= n+2) :
  c9 n (⋃ v∈ T.erase a,convexHull ℝ ((T.erase v:Finset E):Set E)):=by
 have Iz:2≤ T.card:=by omega
 have Ls:(T.erase a).card= n+1:=by
  have h1:=Finset.card_erase_of_mem ha
  omega
 cases n with
 | zero=>
  obtain ⟨v₀,hv₀⟩:=Finset.card_eq_one.mp Ls
  have Dt:v₀∈ T:=Finset.mem_of_mem_erase (hv₀▸ Finset.mem_singleton_self v₀)
  rw [hv₀,Finset.set_biUnion_singleton]
  refine jG _
   (cI hT (Finset.erase_subset v₀ T)) ?_
  have h1:=Finset.card_erase_of_mem Dt
  omega
 | succ m=>
  rw [←uY hT ha Iz]
  have hfin:=(dL T hT).to_subtype
  refine Br (aV T hT)
   (qH hT ha Iz) ?_
  rw [sO hT ha,eo (T.erase a)
   (cI hT (Finset.erase_subset a T)) (by omega)]
  exact gP (T.erase a)
   (cI hT (Finset.erase_subset a T)) (by omega)
end F7
section EO
end EO
section Cover
variable [DecidableEq E]
end Cover
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Simplex
variable (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E))
def cW:Geometry.SimplicialComplex ℝ E where
 faces:={s | s.Nonempty∧ s⊆ T}
 isRelLowerSet_faces:=by rintro s ⟨hne,hsT⟩;exact ⟨hne,fun t hts ht=>⟨ht,hts.trans hsT⟩⟩
 indep hs:=cI hT hs.2
 inter_subset_convexHull hs ht:=e5 hT hs.2 ht.2
lemma jC:(cW T hT).faces.Finite:=(Set.toFinite (T.powerset:Set (Finset E))).subset fun _ hs=>Finset.mem_coe.mpr (Finset.mem_powerset.mpr hs.2)
lemma i6 (hne:T.Nonempty) :
  (cW T hT).space= convexHull ℝ (T:Set E):=by
 apply Subset.antisymm
 ·intro x hx;obtain ⟨s,hs,hxs⟩:=(cW T hT).mem_space_iff.mp hx;exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs
 ·exact (cW T hT).convexHull_subset_space ⟨hne,subset_rfl⟩
lemma lY:(cW T hT).space⊆ convexHull ℝ (T:Set E):=by intro x hx;obtain ⟨s,hs,hxs⟩:=(cW T hT).mem_space_iff.mp hx;exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs
lemma pG :
  (aV T hT).faces⊆(cW T hT).faces:=fun _ hs=>⟨hs.2.1,hs.1⟩
lemma q6 [DecidableEq E] {p:E} (hpT:p∉ T) (F9:AffineIndependent ℝ ((↑):{x // x∈(insert p T:Finset E)}→ E)) :
    dD p (cW T hT) where
  g9:=fun hp=>
    kq hpT F9 (lY T hT hp)
  indep:=by
    rintro σ ⟨-,DH⟩
    refine F9.mono (t:=((insert p T:Finset E):Set E)) ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert (Finset.coe_subset.mpr DH)
  radial:=by
    intro x hx y hy t ht hyx
    have hxT:x∈ convexHull ℝ (T:Set E):=lY T hT hx
    have hyT:y∈ convexHull ℝ (T:Set E):=lY T hT hy
    by_contra hne
    have ht1:t≠1:=fun h=>hne (by rw [hyx,h,one_smul,add_sub_cancel])
    have h1t:(1:ℝ) - t≠0:=sub_ne_zero.mpr ht1.symm
    obtain ⟨a,-,ha1,hax⟩:=aR.mp hxT
    obtain ⟨b,-,hb1,hby⟩:=aR.mp hyT
    refine (jw hpT hT).mp F9 ⟨fun v=>(b v - t* a v) / (1 - t),?_,
        ?_⟩
    · rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,ha1,hb1,mul_one,
        div_self h1t]
    · calc ∑ v∈ T,((b v - t* a v) / (1 - t)) • v
          = (1 - t)⁻¹ • (∑ v∈ T,b v • v - t • ∑ v∈ T,a v • v):=by
            rw [Finset.smul_sum,←Finset.sum_sub_distrib,Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _=>?_
            rw [div_eq_inv_mul,mul_smul,sub_smul,mul_smul]
        _= p:=by
            rw [hby,hax,hyx]
            have s8:p+ t • (x - p) - t • x=(1 - t) • p:=by
              rw [smul_sub,sub_smul,one_smul]
              abel
            rw [s8,smul_smul,inv_mul_cancel₀ h1t,one_smul]
end Simplex
lemma dD.Bd [FiniteDimensional ℝ E] [DecidableEq E] {p:E} {L:Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL:dD p L) {n:ℕ}
  (hB:c9 n L.space):c9 (n+1) (c7 hL).space:=by
 classical
 let q:Fin (n+2)→ℝ:=Pi.single 0 1
 have hq:q∈ bF n:=by
  rw [bF]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
 have hT₀:AffineIndependent ℝ ((↑):(bF n).erase q→ Fin (n+2)→ℝ):=
  cI (aP n) (Finset.erase_subset q _)
 have Ly:q∉(bF n).erase q:=Finset.notMem_erase q _
 have hins:insert q ((bF n).erase q)= bF n:=Finset.insert_erase hq
 have hind:AffineIndependent ℝ
   ((↑):{x // x∈(insert q ((bF n).erase q):Finset (Fin (n+2)→ℝ))} →
    Fin (n+2)→ℝ):=by
  rw [hins]
  exact aP n
 have hcard:((bF n).erase q).card= n+1:=by
  have h1:=Finset.card_erase_of_mem hq
  have h2:=gT n
  omega
 have hne:((bF n).erase q).Nonempty:=Finset.card_pos.mp (by omega)
 have hcone:=q6 _ hT₀ Ly hind
 have hfin:=(jC _ hT₀).to_subtype
 have hball:c9 n (cW _ hT₀).space:=by
  rw [i6 _ hT₀ hne]
  exact jG _ hT₀ hcard
 obtain ⟨f,hf⟩:=hB
 obtain ⟨f₀,hf₀⟩:=hball
 obtain ⟨g,hg,-,-,-⟩:=j3 hL hcone (hf.symm.trans hf₀)
 have z8:(c7 hcone).space =
   convexHull ℝ ((insert q ((bF n).erase q):Finset (Fin (n+2)→ℝ)) :
    Set (Fin (n+2)→ℝ)):=by
  ext x
  rw [dV,i6 _ hT₀ hne]
  constructor
  ·rintro (rfl | ⟨z,hz,s,hs0,hs1,rfl⟩)
   ·exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self q _))
   ·exact jR hz hs0.le hs1
  ·intro hx
   rcases dN Ly hx with h | ⟨z,hz,s,hs0,hs1,h⟩
   ·exact Or.inl h
   ·exact Or.inr ⟨z,hz,s,hs0,hs1,h⟩
 have kC:(c7 hcone).space= Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by
  rw [z8,hins,g7]
 rw [kC] at hg
 exact ⟨_,hg.symm⟩
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma jD {s:Finset E} {p:E} (hp:p∈ bU s) :
  s.Nonempty:=by by_contra h;rw [Finset.not_nonempty_iff_eq_empty] at h;obtain ⟨w,-,hw1,-⟩:=hp;rw [h,Finset.sum_empty] at hw1;exact zero_ne_one hw1
section Avoiding
variable (T:Finset E) (hT:AffineIndependent ℝ ((↑):T→ E)) (A:Finset (Finset E))
def bD:Geometry.SimplicialComplex ℝ E where
 faces:={s | s.Nonempty∧ s⊆ T∧∀ σ∈ A,¬ σ⊆ s}
 isRelLowerSet_faces:=by rintro s ⟨hne,hsT,hA⟩;exact ⟨hne,fun t hts ht=>⟨ht,hts.trans hsT,fun σ hσ IE=>hA σ hσ (IE.trans hts)⟩⟩
 indep hs:=cI hT hs.2.1
 inter_subset_convexHull hs ht:=e5 hT hs.2.1 ht.2.1
lemma jf {s:Finset E} :s∈(bD T hT A).faces↔ s.Nonempty∧ s⊆ T∧∀ σ∈ A,¬ σ⊆ s:=Iff.rfl
lemma pQ :
  (bD T hT A).faces⊆(cW T hT).faces:=fun _ hs=>⟨hs.1,hs.2.1⟩
lemma g8:(bD T hT A).faces.Finite:=(jC T hT).subset (pQ T hT A)
lemma w5 {B:Finset (Finset E)} (hAB:A⊆ B) :(bD T hT B).faces⊆(bD T hT A).faces:=fun _ hs=>⟨hs.1,hs.2.1,fun σ hσ=>hs.2.2 σ (hAB hσ)⟩
lemma pU :
  (bD T hT A).space⊆ convexHull ℝ (T:Set E):=by intro x hx;obtain ⟨s,hs,hxs⟩:=(bD T hT A).mem_space_iff.mp hx;exact convexHull_mono (Finset.coe_subset.mpr hs.2.1) hxs
lemma vF:bD T hT {T}= aV T hT:=by
 ext s;rw [jf,dW];simp only [Finset.mem_singleton,forall_eq];constructor
 ·rintro ⟨hne,hsT,hTs⟩;refine ⟨hsT,hne,fun h=>hTs ?_⟩
  subst h;exact Finset.Subset.refl _
 ·rintro ⟨hsT,hne,Ec⟩;exact ⟨hne,hsT,fun h=>Ec (Finset.Subset.antisymm hsT h)⟩
end Avoiding
section Weights
variable {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E))
include hT
lemma f6 {σ₀:Finset E} (eW:σ₀⊆ T) {p:E}
  (hp:p∈ bU σ₀) {v:E} (hv:v∈σ₀):0 < weights T p v:=by have k7:p∈ convexHull ℝ (σ₀:Set E):=aW _ hp;have hpos:=(jr (cI hT eW) k7).mp hp v hv;rwa [←kd hT eW k7 hv] at hpos
lemma e4 [DecidableEq E] {σ₀:Finset E} (eW:σ₀⊆ T) {p:E} (hp:p∈ bU σ₀) {x:E} (hx:x∈ convexHull ℝ (T:Set E)) :
  ∃ v∈σ₀,x∈ convexHull ℝ ((insert p (T.erase v):Finset E):Set E):=by
 have k7:p∈ convexHull ℝ (σ₀:Set E):=aW _ hp
 have hpT:p∈ convexHull ℝ (T:Set E):=convexHull_mono (Finset.coe_subset.mpr eW) k7
 have hpos:∀ v∈σ₀,0 < weights T p v:=fun v hv=>
  f6 hT eW hp hv
 have hzero:∀ v∈ T,v∉σ₀→ weights T p v=0:=fun v hv mC=>
  bT hT eW k7 hv mC
 have hne:σ₀.Nonempty:=by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rw [h,Finset.coe_empty,convexHull_empty] at k7
  exact k7
 obtain ⟨v₀,hv₀,hmin⟩:=
  Finset.exists_min_image σ₀ (fun v=>weights T x v / weights T p v) hne
 set s:ℝ:=weights T x v₀ / weights T p v₀ with hs
 have Dt:v₀∈ T:=eW hv₀
 have hs0:0≤ s:=div_nonneg (weights_nonneg hx Dt) (hpos v₀ hv₀).le
 have hcoef:∀ v∈ T,0≤ weights T x v - s* weights T p v:=fun v hv=>by
  by_cases mC:v∈σ₀
  ·have h:=hmin v mC
   rw [le_div_iff₀ (hpos v mC)] at h
   linarith
  ·rw [hzero v hv mC,mul_zero,sub_zero]
   exact weights_nonneg hx hv
 have IG:weights T x v₀ - s* weights T p v₀=0:=by
  rw [hs,div_mul_cancel₀ _ (hpos v₀ hv₀).ne',sub_self]
 have Cr:p∉ T.erase v₀:=by
  intro hpv
  have Dr:p∈ T:=Finset.mem_of_mem_erase hpv
  have h0:weights T p v₀=0:=
   bT hT (Finset.singleton_subset_iff.mpr Dr)
    (subset_convexHull ℝ _ (by simp)) Dt
    (fun h=>(Finset.mem_erase.mp hpv).1 (Finset.mem_singleton.mp h).symm)
  exact (hpos v₀ hv₀).ne' h0
 have F5:∑ v∈ T,(weights T x v - s* weights T p v)=1 - s:=by
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,d7 hx,d7 hpT,mul_one]
 have A9:∑ v∈ T.erase v₀,(weights T x v - s* weights T p v)=1 - s:=by
  rw [←F5,←Finset.add_sum_erase T _ Dt,IG,zero_add]
 have Eb:∑ v∈ T,(weights T x v - s* weights T p v) • v= x - s • p:=by
  simp_rw [sub_smul,mul_smul]
  rw [Finset.sum_sub_distrib,←Finset.smul_sum,c8 hx,c8 hpT]
 have zS:∑ v∈ T.erase v₀,(weights T x v - s* weights T p v) • v= x - s • p:=by
  rw [←Eb,←Finset.add_sum_erase T _ Dt,IG,zero_smul,zero_add]
 set c:E→ℝ:=fun u=>if u= p then s else weights T x u - s* weights T p u with hc
 have hcp:c p= s:=by simp only [hc,ite_true]
 have hcu:∀ u∈ T.erase v₀,c u= weights T x u - s* weights T p u:=fun u hu=>by
  simp only [hc,ite_eq_right (ne_of_mem_of_not_mem hu Cr)]
 refine ⟨v₀,hv₀,aR.mpr ⟨c,?_,?_,?_⟩⟩
 ·intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  ·rw [h,hcp]
   exact hs0
  ·rw [hcu u h]
   exact hcoef u (Finset.mem_of_mem_erase h)
 ·rw [Finset.sum_insert Cr,hcp,Finset.sum_congr rfl hcu,A9]
  ring
 ·rw [Finset.sum_insert Cr,hcp,Finset.sum_congr rfl fun u hu=>by rw [hcu u hu],
   zS]
  abel
lemma lB [DecidableEq E] {σ₀:Finset E} (eW:σ₀⊆ T) {p:E} (hp:p∈ bU σ₀) {s:Finset E} (hsT:s⊆ T) (hs:¬ σ₀⊆ s) :
  AffineIndependent ℝ ((↑):{x // x∈(insert p s:Finset E)}→ E):=by
 obtain ⟨v,mC,hvs⟩:=Finset.not_subset.mp hs;have hpT:p∈ convexHull ℝ (T:Set E):=convexHull_mono (Finset.coe_subset.mpr eW) (aW _ hp);have hpos:0 < weights T p v:=f6 hT eW hp mC
 have hps:p∉ s:=by
  intro hps
  have h0:weights T p v=0:=
   bT hT hsT
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hps)) (eW mC) hvs
  exact hpos.ne' h0
 rw [jw hps (cI hT hsT)];rintro ⟨c,hc1,hcp⟩
 have hw:∀ u∈ T,weights T p u= if u∈ s then c u else 0:=by
  refine kW hT hpT ?_ ?_
  ·rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsT,hc1]
  ·simp only [ite_smul,zero_smul];rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsT,hcp]
 have h:=hw v (eW mC);rw [ite_eq_right hvs] at h;exact hpos.ne' h
variable {A:Finset (Finset E)} {σ₀:Finset E} (hσ₀:σ₀∈ A) (eW:σ₀⊆ T) {p:E}
 (hp:p∈ bU σ₀)
include hσ₀ eW
lemma jN {x:E}
  (hx:x∈(bD T hT A).space):∃ v∈σ₀,weights T x v=0:=by obtain ⟨s,⟨-,hsT,hA⟩,hxs⟩:=(bD T hT A).mem_space_iff.mp hx;obtain ⟨v,mC,hvs⟩:=Finset.not_subset.mp (hA σ₀ hσ₀);exact ⟨v,mC,bT hT hsT hxs (eW mC) hvs⟩
include hp
lemma pV:p∉(bD T hT A).space:=by intro h;obtain ⟨v,hv,hv0⟩:=jN hT hσ₀ eW h;exact (f6 hT eW hp hv).ne' hv0
lemma kD {x y:E} (hx:x∈(bD T hT A).space) (hy:y∈(bD T hT A).space) {t:ℝ} (ht0:0 < t) (ht1:t < 1)
  (hyx:y= p+ t • (x - p)):False:=by
 obtain ⟨v,hv,Jm⟩:=jN hT hσ₀ eW hy;have hxT:x∈ convexHull ℝ (T:Set E):=pU T hT A hx;have hpT:p∈ convexHull ℝ (T:Set E):=convexHull_mono (Finset.coe_subset.mpr eW) (aW _ hp);have hpv:0 < weights T p v:=f6 hT eW hp hv;have hxv:0≤ weights T x v:=weights_nonneg hxT (eW hv)
 have s8:=wX hT hpT hxT (by linarith:(0:ℝ)≤1 - t) ht0.le (by ring) v
  (eW hv)
 rw [←dS,←hyx,Jm] at s8;nlinarith [mul_pos (by linarith:(0:ℝ) < 1 - t) hpv,mul_nonneg ht0.le hxv]
lemma r7 :
  iz p (bD T hT A).space:=by
 intro x hx y hy t ht hyx;rcases lt_trichotomy t 1 with h | h | h
 ·exact (kD hT hσ₀ eW hp hx hy ht h hyx).elim
 ·rw [hyx,h,one_smul,add_sub_cancel]
 ·have hxy:x= p+ t⁻¹ • (y - p):=by rw [hyx,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,add_sub_cancel]
  exact (kD hT hσ₀ eW hp hy hx (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ h) hxy).elim
lemma m4:dD p (bD T hT A) where
 g9:=pV hT hσ₀ eW hp
 indep s hs:=by
  classical
  have h:AffineIndependent ℝ ((↑):((insert p s:Finset E):Set E)→ E):=
   lB hT eW hp hs.2.1 (hs.2.2 σ₀ hσ₀)
  rwa [Finset.coe_insert] at h
 radial:=r7 hT hσ₀ eW hp
end Weights
section Ball
variable {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E))
lemma oE [DecidableEq E] (σ₀:Finset E) :(bD T hT {σ₀}).space =
   ⋃ v∈σ₀,convexHull ℝ ((T.erase v:Finset E):Set E):=by
 ext x;rw [Geometry.SimplicialComplex.mem_space_iff,mem_iUnion₂];constructor
 ·rintro ⟨s,⟨-,hsT,hA⟩,hxs⟩;obtain ⟨v,mC,hvs⟩:=Finset.not_subset.mp (hA σ₀ (Finset.mem_singleton_self σ₀));refine ⟨v,mC,convexHull_mono (Finset.coe_subset.mpr fun u hu=>?_) hxs⟩
  exact Finset.mem_erase.mpr ⟨fun h=>hvs (h▸ hu),hsT hu⟩
 ·rintro ⟨v,mC,hxv⟩;rcases (T.erase v).eq_empty_or_nonempty with h | hne
  ·rw [h,Finset.coe_empty,convexHull_empty] at hxv;exact hxv.elim
  ·refine ⟨T.erase v,⟨hne,Finset.erase_subset v T,?_⟩,hxv⟩;simp only [Finset.mem_singleton,forall_eq];intro h;exact Finset.notMem_erase v T (h mC)
lemma dD.C5 {p:E} {L L':Geometry.SimplicialComplex ℝ E}
  (h:dD p L) (hL':L'.faces⊆ L.faces):dD p L':=by
 have hsp:L'.space⊆ L.space:=fun x hx=>by
  obtain ⟨s,hs,hxs⟩:=L'.mem_space_iff.mp hx;exact L.convexHull_subset_space (hL' hs) hxs
 exact ⟨fun hp=>h.g9 (hsp hp),fun σ hσ=>h.indep σ (hL' hσ),
  fun x hx y hy t ht hyx=>h.radial x (hsp hx) y (hsp hy) t ht hyx⟩
lemma qI [DecidableEq E] {σ₀:Finset E} {a:E} (ha:a∈ T) (Ed:a∉σ₀) (hne:σ₀.Nonempty) (hL:dD a (bD (T.erase a) (cI hT (Finset.erase_subset a T)) {σ₀})) :
  bD T hT {σ₀}= c7 hL:=by
 ext s;rw [je];simp only [jf,Finset.mem_singleton,forall_eq];constructor
 ·rintro ⟨hsne,hsT,JQ⟩;by_cases has:a∈ s
  ·rcases (s.erase a).eq_empty_or_nonempty with h | h
   ·exact Or.inr (Or.inl (((Finset.erase_eq_empty_iff s a).mp h).resolve_left hsne.ne_empty))
   ·refine Or.inr (Or.inr ⟨s.erase a,⟨h,Finset.erase_subset_erase a hsT,fun hσ=>?_⟩,
     (Finset.insert_erase has).symm⟩)
    exact JQ (hσ.trans (Finset.erase_subset a s))
  ·exact Or.inl ⟨hsne,fun u hu=>Finset.mem_erase.mpr ⟨fun h=>has (h▸ hu),hsT hu⟩,JQ⟩
 ·rintro (⟨hsne,hsT,JQ⟩ | rfl | ⟨σ,⟨oq,DH,Qz⟩,rfl⟩)
  ·exact ⟨hsne,hsT.trans (Finset.erase_subset a T),JQ⟩
  ·refine ⟨Finset.singleton_nonempty a,Finset.singleton_subset_iff.mpr ha,fun h=>Ed ?_⟩
   obtain ⟨v,hv⟩:=hne;have hva:=Finset.mem_singleton.mp (h hv);exact hva▸ hv
  ·refine ⟨Finset.insert_nonempty a σ,
    Finset.insert_subset ha (DH.trans (Finset.erase_subset a T)),fun h=>Qz ?_⟩
   intro v hv;rcases Finset.mem_insert.mp (h hv) with rfl | mC
   ·exact absurd hv Ed
   ·exact mC
lemma nI [FiniteDimensional ℝ E] {n:ℕ} (hcard:T.card= n+2) {σ₀:Finset E} (eW:σ₀⊆ T) (hne:σ₀.Nonempty)
  (hσ₀:σ₀≠ T):c9 n (bD T hT {σ₀}).space:=by
 classical
 induction n generalizing T σ₀ with
 | zero=>
  obtain ⟨a,haT,Ed⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨eW,hσ₀⟩)
  have Ga:σ₀⊆ T.erase a:=fun v hv=>
   Finset.mem_erase.mpr ⟨fun h=>Ed (h▸ hv),eW hv⟩
  have hcase:T.erase a=σ₀:=by
   refine (Finset.eq_of_subset_of_card_le Ga ?_).symm
   have h1:=Finset.card_erase_of_mem haT
   have h2:=Finset.card_pos.mpr hne
   omega
  rw [oE hT σ₀,←hcase]
  exact BU hT haT hcard
 | succ m ih=>
  obtain ⟨a,haT,Ed⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨eW,hσ₀⟩)
  have Ga:σ₀⊆ T.erase a:=fun v hv=>
   Finset.mem_erase.mpr ⟨fun h=>Ed (h▸ hv),eW hv⟩
  by_cases hcase:T.erase a=σ₀
  ·rw [oE hT σ₀,←hcase]
   exact BU hT haT hcard
  ·have hT':AffineIndependent ℝ ((↑):T.erase a→ E):=
    cI hT (Finset.erase_subset a T)
   have hind:AffineIndependent ℝ
     ((↑):{x // x∈(insert a (T.erase a):Finset E)}→ E):=by
    rw [Finset.insert_erase haT]
    exact hT
   have hL:dD a (bD (T.erase a) hT' {σ₀}):=
    (q6 (T.erase a) hT' (Finset.notMem_erase a T) hind).C5
     (pQ _ _ _)
   have hcard':(T.erase a).card= m+2:=by
    have h1:=Finset.card_erase_of_mem haT
    omega
   have hfin:=(g8 (T.erase a) hT' {σ₀}).to_subtype
   rw [qI hT haT Ed hne hL]
   exact hL.Bd (ih hT' hcard' Ga hne fun h=>hcase h.symm)
end Ball
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Ee
variable (K₁ K₂:Geometry.SimplicialComplex ℝ E)
 (h:∀ s∈ K₁.faces,∀ t∈ K₂.faces,convexHull ℝ (s:Set E)∩ convexHull ℝ (t:Set E)⊆ convexHull ℝ ((s:Set E)∩(t:Set E)))
def vG:Geometry.SimplicialComplex ℝ E where
 faces:=K₁.faces∪ K₂.faces
 isRelLowerSet_faces:=K₁.isRelLowerSet_faces.union K₂.isRelLowerSet_faces
 indep:=by
  rintro s (hs | hs)
  ·exact K₁.indep hs
  ·exact K₂.indep hs
 inter_subset_convexHull:=by
  rintro s t (hs | hs) (ht | ht)
  ·exact K₁.inter_subset_convexHull hs ht
  ·exact h s hs t ht
  ·rw [Set.inter_comm (convexHull ℝ (s:Set E)),Set.inter_comm (s:Set E)];exact h t ht s hs
  ·exact K₂.inter_subset_convexHull hs ht
lemma w6 {t:Finset E} :t∈(vG K₁ K₂ h).faces↔ t∈ K₁.faces∨ t∈ K₂.faces:=Iff.rfl
lemma xG (h₁:K₁.faces.Finite) (h₂:K₂.faces.Finite) :(vG K₁ K₂ h).faces.Finite:=h₁.union h₂
lemma BW:(vG K₁ K₂ h).space= K₁.space∪ K₂.space:=by
 ext x;simp only [Geometry.SimplicialComplex.mem_space_iff,w6,Set.mem_union];constructor
 ·rintro ⟨s,hs | hs,hxs⟩
  ·exact Or.inl ⟨s,hs,hxs⟩
  ·exact Or.inr ⟨s,hs,hxs⟩
 ·rintro (⟨s,hs,hxs⟩ | ⟨s,hs,hxs⟩)
  ·exact ⟨s,Or.inl hs,hxs⟩
  ·exact ⟨s,Or.inr hs,hxs⟩
end Ee
section Swap
variable {α:Type*} [DecidableEq α]
def nS (a c v:α):α:=if v= a then c else v
lemma oW (a c:α):nS a c a= c:=by simp [nS]
lemma tK {a c v:α} (h:v≠ a):nS a c v= v:=ite_eq_right h
lemma tQ {a c v:α} (h:v≠ c) :
  nS c a (nS a c v)= v:=by
 by_cases hva:v= a
 ·subst hva;rw [oW,oW]
 ·rw [tK hva,tK h]
lemma jL {a c:α} {s:Finset α} (h:a∉ s) :
  s.image (nS a c)= s:=by
 conv_rhs=>rw [←Finset.image_id (s:=s)]
 exact Finset.image_congr fun v hv=>tK (ne_of_mem_of_not_mem hv h)
lemma zC {a c:α} {s:Finset α} (h:a∈ s) :
  s.image (nS a c)= insert c (s.erase a):=by
 conv_lhs=>rw [←Finset.insert_erase h]
 rw [Finset.image_insert,oW,jL (Finset.notMem_erase a s)]
end Swap
section Ku
variable [DecidableEq E] {T σ₀:Finset E} {a c:E} (hT:AffineIndependent ℝ ((↑):T→ E))
 (hT':AffineIndependent ℝ ((↑):T.erase a→ E)) (eW:σ₀⊆ T) (ha:a∈σ₀)
 (hc:c∈ bU (T \ σ₀))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include ha in
lemma nT:T \ σ₀⊆ T.erase a:=fun v hv=>by
 obtain ⟨vE,mC⟩:=Finset.mem_sdiff.mp hv;exact Finset.mem_erase.mpr ⟨fun h=>mC (h▸ ha),vE⟩
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include eW ha in
lemma wR:T.erase a=σ₀.erase a∪ T \ σ₀:=by
 ext v;simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff];constructor
 ·rintro ⟨hva,vE⟩;by_cases mC:v∈σ₀
  ·exact Or.inl ⟨hva,mC⟩
  ·exact Or.inr ⟨vE,mC⟩
 ·rintro (⟨hva,mC⟩ | ⟨vE,mC⟩)
  ·exact ⟨hva,eW mC⟩
  ·exact ⟨fun h=>mC (h▸ ha),vE⟩
include hT' ha hc
lemma oX :dD c (bD (T.erase a) hT' {σ₀.erase a,T \ σ₀}):=
 m4 hT' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  (nT ha) hc
lemma DN {s:Finset E} (hs:s∈(bD (T.erase a) hT' {T \ σ₀}).faces) {t:Finset E} (ht:t∈(c7 (oX hT' ha hc)).faces) :convexHull ℝ (s:Set E)∩ convexHull ℝ (t:Set E) ⊆
   convexHull ℝ ((s:Set E)∩(t:Set E)):=by
 have JG:T \ σ₀∈({T \ σ₀}:Finset (Finset E)):=Finset.mem_singleton_self _;have B8:T \ σ₀⊆ T.erase a:=nT ha;have JR:c∉(bD (T.erase a) hT' {T \ σ₀}).space:=pV hT' JG B8 hc;rcases (je _).mp ht with ht | rfl | ⟨σ,hσ,rfl⟩
 ·exact e5 hT' hs.2.1 ht.2.1
 ·rintro x ⟨hxs,hxc⟩;rw [Finset.coe_singleton,convexHull_singleton,Set.mem_singleton_iff] at hxc;subst hxc;exact absurd ((bD _ hT' _).convexHull_subset_space hs hxs) JR
 ·rintro x ⟨hxs,hxt⟩;have QC:c∉σ:=(oX hT' ha hc).kT hσ
  have hxσ:x∈ convexHull ℝ (σ:Set E):=by
   rcases dN QC hxt with rfl | ⟨z,hz,r,hr0,hr1,rfl⟩
   ·exact absurd ((bD _ hT' _).convexHull_subset_space hs hxs) JR
   ·rcases hr1.lt_or_eq with hr1 | rfl
    ·exfalso
     have hzB:z∈(bD (T.erase a) hT' {T \ σ₀}).space:=
      (bD _ hT' _).convexHull_subset_space
       (w5 _ hT' _ (Finset.subset_insert _ _) hσ) hz
     exact kD hT' JG B8 hc hzB
      ((bD _ hT' _).convexHull_subset_space hs hxs) hr0 hr1 rfl
    ·rwa [one_smul,add_sub_cancel]
  refine convexHull_mono (Set.inter_subset_inter_right _ ?_)
   (e5 hT' hs.2.1 hσ.2.1 ⟨hxs,hxσ⟩)
  rw [Finset.coe_insert];exact Set.subset_insert c _
def lJ:Geometry.SimplicialComplex ℝ E:=
 vG (bD (T.erase a) hT' {T \ σ₀})
  (c7 (oX hT' ha hc)) fun _ hs _ ht=>DN hT' ha hc hs ht
lemma lK {t:Finset E} :t∈(lJ hT' ha hc).faces ↔ t∈(bD (T.erase a) hT' {T \ σ₀}).faces ∨ t∈(c7 (oX hT' ha hc)).faces:=Iff.rfl
lemma wS:(lJ hT' ha hc).faces.Finite:=
 xG _ _ _ (g8 _ _ _)
  (og _ (g8 _ _ _))
include eW in
lemma Bh (hσ':(σ₀.erase a).Nonempty) :
  (lJ hT' ha hc).space=(aV (T.erase a) hT').space:=by
 have B8:T \ σ₀⊆ T.erase a:=nT ha
 have Bj:(T \ σ₀).Nonempty:=jD hc
 have JT:σ₀.erase a⊆ T.erase a:=Finset.erase_subset_erase a eW
 have hdisj:∀ v∈σ₀.erase a,v∉ T \ σ₀:=fun v hv h=>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_of_mem_erase hv)
 rw [lJ,BW]
 apply Subset.antisymm
 ·rintro x (hx | hx)
  ·obtain ⟨s,⟨hsne,hsT,hA⟩,hxs⟩:=(bD _ hT' _).mem_space_iff.mp hx
   refine (aV _ hT').convexHull_subset_space ?_ hxs
   refine dW.mpr ⟨hsT,hsne,fun h=>?_⟩
   exact hA _ (Finset.mem_singleton_self _) (h▸ B8)
  ·rcases (dV _).mp hx with rfl | ⟨z,hz,r,hr0,hr1,rfl⟩
   ·refine (aV _ hT').convexHull_subset_space
     (dW.mpr ⟨B8,Bj,fun h=>?_⟩)
     (aW _ hc)
    obtain ⟨v,hv⟩:=hσ'
    exact hdisj v hv (h▸ JT hv)
   ·obtain ⟨σ,⟨oq,DH,hA⟩,D9⟩:=(bD _ hT' _).mem_space_iff.mp hz
    refine (aV _ hT').convexHull_subset_space (s:=T \ σ₀∪σ)
     (dW.mpr
      ⟨Finset.union_subset B8 DH,Bj.mono Finset.subset_union_left,fun h=>?_⟩) ?_
    ·apply hA (σ₀.erase a) (Finset.mem_insert_self _ _)
     intro v hv
     have hv':v∈ T \ σ₀∪σ:=by
      rw [h]
      exact JT hv
     rcases Finset.mem_union.mp hv' with h' | h'
     ·exact absurd h' (hdisj v hv)
     ·exact h'
    ·rw [dS]
     exact (convex_convexHull ℝ _)
      (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) (aW _ hc))
      (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) D9)
      (by linarith) hr0.le (by ring)
 ·intro x hx
  obtain ⟨F,hF,hxF⟩:=(aV _ hT').mem_space_iff.mp hx
  obtain ⟨hFT,hFne,Ni⟩:=dW.mp hF
  by_cases Jr:T \ σ₀⊆ F
  ·have hF':AffineIndependent ℝ ((↑):F→ E):=cI hT' hFT
   obtain ⟨w,hw,hxw⟩:=
    e4 hF' Jr hc hxF
   refine Or.inr ((c7 _).convexHull_subset_space ?_ hxw)
   rw [je]
   rcases (F.erase w).eq_empty_or_nonempty with h | hne
   ·rw [h,Finset.insert_empty]
    exact Or.inr (Or.inl rfl)
   ·refine Or.inr (Or.inr ⟨F.erase w,⟨hne,(Finset.erase_subset w F).trans hFT,?_⟩,rfl⟩)
    intro σ hσ k4
    rcases Finset.mem_insert.mp hσ with h | hσ
    ·rw [h] at k4
     apply Ni
     refine Finset.Subset.antisymm hFT ?_
     rw [wR eW ha]
     exact Finset.union_subset (k4.trans (Finset.erase_subset w F)) Jr
    ·rw [Finset.mem_singleton] at hσ
     subst hσ
     exact Finset.notMem_erase w F (k4 hw)
  ·refine Or.inl ((bD _ hT' _).convexHull_subset_space ⟨hFne,hFT,?_⟩ hxF)
   intro σ hσ
   rw [Finset.mem_singleton] at hσ
   subst hσ
   exact Jr
include eW in
lemma Ci (hσ':(σ₀.erase a).Nonempty) :iF (bD T hT {σ₀,T \ σ₀}) (lJ hT' ha hc) (nS a c)
   (nS c a):=by
 have OP:T \ σ₀⊆ T:=Finset.sdiff_subset
 have Jt:a∉ T \ σ₀:=fun h=>(Finset.mem_sdiff.mp h).2 ha
 have haT:a∈ T:=eW ha
 have Bj:(T \ σ₀).Nonempty:=jD hc
 have hcT:∀ s:Finset E,s⊆ T→ c∈ s→ T \ σ₀⊆ s:=by
  intro s hsT hcs
  have heq:T \ σ₀={c}:=
   qA hT OP
    (Finset.singleton_subset_iff.mpr (hsT hcs)) hc (qX c)
  rw [heq]
  exact Finset.singleton_subset_iff.mpr hcs
 have hca:c≠ a:=by
  intro h
  obtain ⟨v,hv⟩:=Bj
  have hsub:=hcT {a} (Finset.singleton_subset_iff.mpr haT) (h▸ Finset.mem_singleton_self a)
  have hva:=Finset.mem_singleton.mp (hsub hv)
  exact Jt (hva▸ hv)
 have QD:∀ s∈(bD T hT {σ₀,T \ σ₀}).faces,c∉ s:=fun s hs hcs=>
  hs.2.2 (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hcT s hs.2.1 hcs)
 have JR:∀ s∈(bD (T.erase a) hT' {T \ σ₀}).faces,c∉ s:=fun s hs hcs=>
  hs.2.2 (T \ σ₀) (Finset.mem_singleton_self _)
   (hcT s (hs.2.1.trans (Finset.erase_subset a T)) hcs)
 have Lz:∀ s∈(bD (T.erase a) hT' {σ₀.erase a,T \ σ₀}).faces,c∉ s:=
  fun s hs hcs=>hs.2.2 (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
   (hcT s (hs.2.1.trans (Finset.erase_subset a T)) hcs)
 have haS:∀ t∈(lJ hT' ha hc).faces,a∉ t:=by
  intro t ht
  rcases (lK hT' ha hc).mp ht with ht | ht
  ·exact fun h=>Finset.notMem_erase a T (ht.2.1 h)
  ·rcases (je _).mp ht with ht | rfl | ⟨σ,hσ,rfl⟩
   ·exact fun h=>Finset.notMem_erase a T (ht.2.1 h)
   ·exact fun h=>hca (Finset.mem_singleton.mp h).symm
   ·intro h
    rcases Finset.mem_insert.mp h with h | h
    ·exact hca h.symm
    ·exact Finset.notMem_erase a T (hσ.2.1 h)
 refine ⟨?_,?_,?_,?_⟩
 ·intro s hs
  obtain ⟨hsne,hsT,hA⟩:=hs
  have OQ:¬ σ₀⊆ s:=hA σ₀ (Finset.mem_insert_self _ _)
  have LD:¬ T \ σ₀⊆ s:=hA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [lK]
  by_cases has:a∈ s
  ·rw [zC has]
   refine Or.inr ?_
   rw [je]
   rcases (s.erase a).eq_empty_or_nonempty with h | hne
   ·rw [h,Finset.insert_empty]
    exact Or.inr (Or.inl rfl)
   ·refine Or.inr (Or.inr ⟨s.erase a,⟨hne,Finset.erase_subset_erase a hsT,?_⟩,rfl⟩)
    intro σ hσ k4
    rcases Finset.mem_insert.mp hσ with h | hσ
    ·rw [h] at k4
     apply OQ
     intro v hv
     by_cases hva:v= a
     ·exact hva▸ has
     ·exact Finset.mem_of_mem_erase (k4 (Finset.mem_erase.mpr ⟨hva,hv⟩))
    ·rw [Finset.mem_singleton] at hσ
     subst hσ
     exact LD (k4.trans (Finset.erase_subset a s))
  ·rw [jL has]
   refine Or.inl ⟨hsne,fun v hv=>Finset.mem_erase.mpr ⟨fun h=>has (h▸ hv),hsT hv⟩,?_⟩
   intro σ hσ
   rw [Finset.mem_singleton] at hσ
   subst hσ
   exact LD
 ·intro t ht
  rcases (lK hT' ha hc).mp ht with ht | ht
  ·obtain ⟨htne,htT,hA⟩:=ht
   rw [jL (JR t ⟨htne,htT,hA⟩)]
   refine ⟨htne,htT.trans (Finset.erase_subset a T),?_⟩
   intro σ hσ k4
   rcases Finset.mem_insert.mp hσ with h | hσ
   ·rw [h] at k4
    exact Finset.notMem_erase a T (htT (k4 ha))
   ·rw [Finset.mem_singleton] at hσ
    subst hσ
    exact hA _ (Finset.mem_singleton_self _) k4
  ·rcases (je _).mp ht with ht | rfl | ⟨σ,hσ,rfl⟩
   ·obtain ⟨htne,htT,hA⟩:=ht
    rw [jL (Lz t ⟨htne,htT,hA⟩)]
    refine ⟨htne,htT.trans (Finset.erase_subset a T),?_⟩
    intro σ hσ k4
    rcases Finset.mem_insert.mp hσ with h | hσ
    ·rw [h] at k4
     exact Finset.notMem_erase a T (htT (k4 ha))
    ·rw [Finset.mem_singleton] at hσ
     subst hσ
     exact hA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) k4
   ·rw [Finset.image_singleton,oW]
    refine ⟨Finset.singleton_nonempty a,Finset.singleton_subset_iff.mpr haT,?_⟩
    intro σ hσ k4
    rcases Finset.mem_insert.mp hσ with h | hσ
    ·rw [h] at k4
     obtain ⟨v,hv⟩:=hσ'
     have hva:=Finset.mem_singleton.mp (k4 (Finset.mem_of_mem_erase hv))
     exact (Finset.mem_erase.mp hv).1 hva
    ·rw [Finset.mem_singleton] at hσ
     subst hσ
     obtain ⟨v,hv⟩:=Bj
     have hva:=Finset.mem_singleton.mp (k4 hv)
     exact Jt (hva▸ hv)
   ·obtain ⟨oq,DH,hA⟩:=hσ
    rw [Finset.image_insert,oW,jL (Lz σ ⟨oq,DH,hA⟩)]
    refine ⟨Finset.insert_nonempty a σ,Finset.insert_subset haT (DH.trans (Finset.erase_subset a T)),?_⟩
    intro ρ hρ Gb
    rcases Finset.mem_insert.mp hρ with h | hρ
    ·rw [h] at Gb
     apply hA (σ₀.erase a) (Finset.mem_insert_self _ _)
     intro v hv
     rcases Finset.mem_insert.mp (Gb (Finset.mem_of_mem_erase hv)) with h | h
     ·exact absurd h (Finset.mem_erase.mp hv).1
     ·exact h
    ·rw [Finset.mem_singleton] at hρ
     subst hρ
     apply hA (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
     intro v hv
     rcases Finset.mem_insert.mp (Gb hv) with h | h
     ·exact absurd (h▸ hv) Jt
     ·exact h
 ·intro s hs v hv
  exact tQ (ne_of_mem_of_not_mem hv (QD s hs))
 ·intro t ht v hv
  exact tQ (ne_of_mem_of_not_mem hv (haS t ht))
end Ku
lemma oF [FiniteDimensional ℝ E] [DecidableEq E] {n:ℕ} {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) (hcard:T.card= n+3) {σ₀:Finset E} (eW:σ₀⊆ T) (hne:σ₀.Nonempty) (hσ₀:σ₀≠ T) :
  cO n (bD T hT {σ₀,T \ σ₀}).space:=by
 obtain ⟨a,ha⟩:=hne
 have hT':AffineIndependent ℝ ((↑):T.erase a→ E):=
  cI hT (Finset.erase_subset a T)
 have haT:a∈ T:=eW ha
 have hcard':(T.erase a).card= n+2:=by
  have:=Finset.card_erase_of_mem haT
  omega
 have Bj:(T \ σ₀).Nonempty:=by
  obtain ⟨v,vE,mC⟩:=
   Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨eW,hσ₀⟩)
  exact ⟨v,Finset.mem_sdiff.mpr ⟨vE,mC⟩⟩
 rcases (σ₀.erase a).eq_empty_or_nonempty with hσ' | hσ'
 ·have OT:σ₀={a}:=
   ((Finset.erase_eq_empty_iff σ₀ a).mp hσ').resolve_left (Finset.Nonempty.ne_empty ⟨a,ha⟩)
  have heq:bD T hT {σ₀,T \ σ₀}= aV (T.erase a) hT':=by
   ext s
   rw [jf,dW,OT,Finset.sdiff_singleton_eq_erase]
   simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,Finset.singleton_subset_iff]
   constructor
   ·rintro ⟨hsne,hsT,has,hTs⟩
    refine ⟨fun v hv=>Finset.mem_erase.mpr ⟨fun h=>has (h▸ hv),hsT hv⟩,hsne,fun h=>?_⟩
    subst h
    exact hTs (Finset.Subset.refl _)
   ·rintro ⟨hsT,hsne,Ec⟩
    exact ⟨hsne,hsT.trans (Finset.erase_subset a T),fun h=>Finset.notMem_erase a T (hsT h),
     fun h=>Ec (Finset.Subset.antisymm hsT h)⟩
  rw [heq,eo _ hT' (by omega)]
  exact gP _ hT' hcard'
 ·have hc:(T \ σ₀).centroid ℝ id∈ bU (T \ σ₀):=jV Bj
  have hiso:=Ci hT hT' eW ha hc hσ'
  have Nj:=(g8 T hT {σ₀,T \ σ₀}).to_subtype
  have QY:=(wS hT' ha hc).to_subtype
  have hS:cO n (lJ hT' ha hc).space:=by
   rw [Bh hT' eW ha hc hσ',eo _ hT' (by omega)]
   exact gP _ hT' hcard'
  exact hS.dH hiso.lH.symm
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [DecidableEq E] {T:Finset E}
 (hT:AffineIndependent ℝ ((↑):T→ E))
 {K:Geometry.SimplicialComplex ℝ E} [Finite K.faces]
include hT
lemma gW (hK:bR K (cW T hT)) {u:E} (hu:{u}∈ K.faces) {σ₀:Finset E} (eW:σ₀⊆ T) (pC:u∈ bU σ₀) :∃ f:E→ E,aF f (SimplicialComplex.aO K {u}).space
   (bD T hT {σ₀}).space:=by
 have hfin:=(g8 T hT {σ₀}).to_subtype;have kC:K.space= convexHull ℝ (T:Set E):=by rw [hK.gI];exact i6 T hT ((jD pC).mono eW)
 refine gX K hu _
  (m4 hT (Finset.mem_singleton_self σ₀) eW pC) ?_ ?_
 ·intro x hx hxu;have hxT:x∈ convexHull ℝ (T:Set E):=kC▸ zB K u hx;obtain ⟨v,hv,hxv⟩:=e4 hT eW pC hxT;refine ⟨T.erase v,⟨?_,Finset.erase_subset v T,?_⟩,hxv⟩
  ·rcases (T.erase v).eq_empty_or_nonempty with h | h
   ·exfalso;rw [h,Finset.insert_empty,Finset.coe_singleton,convexHull_singleton] at hxv;exact hxu hxv
   ·exact h
  ·intro σ hσ;rw [Finset.mem_singleton] at hσ;subst hσ;exact fun h=>Finset.notMem_erase v T (h hv)
 ·intro y hy t ht0 ht1;rw [kC,dS]
  exact (convex_convexHull ℝ _)
   (convexHull_mono (Finset.coe_subset.mpr eW) (aW _ pC))
   (pU T hT _ hy) (by linarith) ht0.le (by ring)
lemma j4 (hK:bR K (aV T hT)) {u:E} (hu:{u}∈ K.faces) {σ₀:Finset E} (eW:σ₀⊆ T) (pC:u∈ bU σ₀) :∃ f:E→ E,aF f (SimplicialComplex.aO K {u}).space
   (bD T hT {σ₀,T \ σ₀}).space:=by
 have hfin:=(g8 T hT {σ₀,T \ σ₀}).to_subtype
 have OV:σ₀∈({σ₀,T \ σ₀}:Finset (Finset E)):=Finset.mem_insert_self _ _
 have O1:T \ σ₀∈({σ₀,T \ σ₀}:Finset (Finset E)):=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
 refine gX K hu _
  (m4 hT OV eW pC) ?_ ?_
 ·intro x hx hxu
  obtain ⟨t,⟨ht,hut⟩,hxt⟩:=mem_iUnion₂.mp hx
  obtain ⟨F,hF,hsub⟩:=hK.fG ht
  obtain ⟨hFT,-,hFne⟩:=dW.mp hF
  have huF:u∈ convexHull ℝ (F:Set E):=hsub hut
  have LG:σ₀⊆ F:=e9 hT eW hFT pC huF
  have hxF:x∈ convexHull ℝ (F:Set E):=hsub hxt
  have hF':AffineIndependent ℝ ((↑):F→ E):=cI hT hFT
  obtain ⟨v,hv,hxv⟩:=e4 hF' LG pC hxF
  refine ⟨F.erase v,⟨?_,(Finset.erase_subset v F).trans hFT,?_⟩,hxv⟩
  ·rcases (F.erase v).eq_empty_or_nonempty with h | h
   ·exfalso
    rw [h,Finset.insert_empty,Finset.coe_singleton,convexHull_singleton] at hxv
    exact hxu hxv
   ·exact h
  ·intro σ hσ k4
   rcases Finset.mem_insert.mp hσ with h | hσ
   ·rw [h] at k4
    exact Finset.notMem_erase v F (k4 hv)
   ·rw [Finset.mem_singleton] at hσ
    subst hσ
    apply hFne
    refine Finset.Subset.antisymm hFT fun w hw=>?_
    by_cases DA:w∈σ₀
    ·exact LG DA
    ·exact Finset.mem_of_mem_erase (k4 (Finset.mem_sdiff.mpr ⟨hw,DA⟩))
 ·intro y hy t ht0 ht1
  obtain ⟨s,⟨hsne,hsT,hA⟩,hys⟩:=(bD T hT _).mem_space_iff.mp hy
  rw [hK.gI]
  refine (aV T hT).convexHull_subset_space (s:=σ₀∪ s) ?_ ?_
  ·refine dW.mpr ⟨Finset.union_subset eW hsT,
    (jD pC).mono Finset.subset_union_left,fun h=>?_⟩
   apply hA (T \ σ₀) O1
   intro w hw
   obtain ⟨hwT,DA⟩:=Finset.mem_sdiff.mp hw
   have hw':w∈σ₀∪ s:=by
    rw [h]
    exact hwT
   rcases Finset.mem_union.mp hw' with h' | h'
   ·exact absurd h' DA
   ·exact h'
  ·rw [dS]
   exact (convex_convexHull ℝ _)
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) (aW _ pC))
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hys)
    (by linarith) ht0.le (by ring)
lemma jE {n:ℕ} (hcard:T.card= n+2) (hK:bR K (cW T hT)) {u:E} (hu:{u}∈ K.faces) {σ₀:Finset E} (eW:σ₀⊆ T) (pC:u∈ bU σ₀) (hne:σ₀≠ T) :
  c9 n (SimplicialComplex.aO K {u}).space:=by obtain ⟨f,hf⟩:=gW hT hK hu eW pC;exact (nI hT hcard eW (jD pC) hne).dH hf.symm
lemma gG {n:ℕ} (hcard:T.card= n+2) (hK:bR K (cW T hT)) {u:E} (hu:{u}∈ K.faces) (huT:u∈ bU T) :
  cO n (SimplicialComplex.aO K {u}).space:=by
 obtain ⟨f,hf⟩:=gW hT hK hu
  (Finset.Subset.refl T) huT
 rw [vF,eo T hT (by omega)] at hf
 exact (gP T hT hcard).dH hf.symm
lemma lC {n:ℕ} (hcard:T.card= n+3) (hK:bR K (aV T hT)) {u:E}
  (hu:{u}∈ K.faces):cO n (SimplicialComplex.aO K {u}).space:=by
 have Cm:u∈ K.space:=K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
 rw [hK.gI,eo T hT (by omega)] at Cm
 obtain ⟨w,hw,huw⟩:=mem_iUnion₂.mp Cm;obtain ⟨σ₀,LI,Gd,pC⟩:=fF huw;have eW:σ₀⊆ T:=LI.trans (Finset.erase_subset w T);have hσ₀:σ₀≠ T:=fun h=>Finset.notMem_erase w T (LI (h▸ hw))
 obtain ⟨f,hf⟩:=j4 hT hK hu eW pC;exact (oF hT hcard eW Gd hσ₀).dH hf.symm
lemma f9 [Fact nF] {n:ℕ} (hcard:T.card= n+2) (hK:bR K (cW T hT)) {u:E} (hu:{u}∈ K.faces) :c9 n (SimplicialComplex.aO K {u}).space ↔
   u∈(aV T hT).space:=by
 have Cm:u∈ K.space:=K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
 rw [hK.gI,i6 T hT (Finset.card_pos.mp (by omega))] at Cm
 obtain ⟨σ₀,eW,Gd,pC⟩:=fF Cm;rw [eo T hT (by omega)]
 by_cases hσ₀:σ₀= T
 ·subst hσ₀
  have qG:=gG hT
   hcard hK hu pC
  refine ⟨fun hB=>(hB.pO qG).elim,fun h=>?_⟩
  obtain ⟨w,hw,huw⟩:=mem_iUnion₂.mp h;exact absurd (e9 hT (Finset.Subset.refl _) (Finset.erase_subset w _) pC huw hw) (Finset.notMem_erase w _)
 ·refine ⟨fun _=>?_,fun _=>jE hT hcard hK hu eW pC hσ₀⟩
  obtain ⟨w,hwT,DA⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨eW,hσ₀⟩)
  refine mem_iUnion₂.mpr ⟨w,hwT,convexHull_mono (Finset.coe_subset.mpr fun v hv=>?_)
   (aW _ pC)⟩
  exact Finset.mem_erase.mpr ⟨fun h=>DA (h▸ hv),eW hv⟩
lemma k5 [Fact nF] {n:ℕ} (hcard:T.card= n+2) (hK:bR K (cW T hT)) {u:E} (hu:{u}∈ K.faces) :cO n (SimplicialComplex.aO K {u}).space ↔
   u∉(aV T hT).space:=by
 have Cm:u∈ K.space:=K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
 rw [hK.gI,i6 T hT (Finset.card_pos.mp (by omega))] at Cm
 obtain ⟨σ₀,eW,Gd,pC⟩:=fF Cm;rw [←f9 hT hcard hK hu];by_cases hσ₀:σ₀= T
 ·subst hσ₀
  have qG:=gG hT
   hcard hK hu pC
  exact ⟨fun _ hB=>hB.pO qG,fun _=>qG⟩
 ·have hB:=jE hT hcard hK hu eW pC hσ₀;exact ⟨fun hS=>(hB.pO hS).elim,fun h=>(h hB).elim⟩
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [DecidableEq E]
lemma jg {K' K:Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (h:bR K' K) {p:E} (hp:{p}∈ K.faces) {n:ℕ} :c9 n (SimplicialComplex.aO K' {p}).space ↔
   c9 n (SimplicialComplex.aO K {p}).space:=by obtain ⟨f,hf⟩:=gR h hp;exact ⟨fun hs=>hs.dH hf,fun hs=>hs.dH hf.symm⟩
lemma jO {n:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:cO (n+1) K.space) {u:E} (hu:{u}∈ K.faces) :
  cO n (SimplicialComplex.aO K {u}).space:=by
 classical
 obtain ⟨f,hf⟩:=hK
 obtain ⟨g,hg⟩:=iW (n+1)
 have JX:Finite (aV (bF (n+1))
   (aP (n+1))).faces:=
  (dL _ _).to_subtype
 obtain ⟨vW,K',φ',Cu,BX,hK',rW,hiso,-⟩:=
  gQ _ K (hg.symm.trans hf)
 have:Finite vW.faces:=BX.to_subtype
 have:Finite K'.faces:=rW.to_subtype
 have hu':{u}∈ K'.faces:=hK'.singleton_mem hu
 have Cv:{φ' u}∈ vW.faces:=hiso.symm.singleton_mem hu'
 have hcard:(bF (n+1)).card= n+3:=by
  have:=gT (n+1)
  omega
 have qG:cO n (SimplicialComplex.aO vW {φ' u}).space:=
  lC _ hcard Cu Cv
 rw [←iQ hK' hu]
 exact qG.dH (hiso.symm.aO hu').lH.symm
lemma gC [Fact nF] {n:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:(Fin (n+2)→ℝ)→ E} (hf:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) K.space) {u:E} (hu:{u}∈ K.faces) :c9 n (SimplicialComplex.aO K {u}).space ↔
   u∈ f '' (aV (bF n) (aP n)).space:=by
 classical
 have hT:=aP n
 have hcard:(bF n).card= n+2:=gT n
 have kC:(cW (bF n) hT).space= Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by
  rw [i6 _ hT (Finset.card_pos.mp (by omega)),g7]
 have JX:Finite (cW (bF n) hT).faces:=
  (jC _ hT).to_subtype
 rw [←kC] at hf
 obtain ⟨vW,K',φ',Cu,BX,hK',rW,hiso,-⟩:=
  gQ _ K hf
 have:Finite vW.faces:=BX.to_subtype
 have:Finite K'.faces:=rW.to_subtype
 have hu':{u}∈ K'.faces:=hK'.singleton_mem hu
 have Cv:{φ' u}∈ vW.faces:=hiso.symm.singleton_mem hu'
 have LJ:f (φ' u)= u:=hiso.right _ hu' u (Finset.mem_singleton_self u)
 have Nk:φ' u∈(cW (bF n) hT).space:=by
  rw [←Cu.gI]
  exact vW.convexHull_subset_space Cv (subset_convexHull ℝ _ (by simp))
 have hg:=(hiso.symm.aO hu').lH
 have Gh:c9 n (SimplicialComplex.aO K {u}).space ↔
   c9 n (SimplicialComplex.aO vW {φ' u}).space:=by
  rw [←jg hK' hu]
  exact ⟨fun h=>h.dH hg,fun h=>h.dH hg.symm⟩
 rw [Gh,f9 hT hcard Cu Cv]
 constructor
 ·intro h
  exact ⟨φ' u,h,LJ⟩
 ·rintro ⟨y,hy,hyu⟩
  have O2:y∈(cW (bF n) hT).space:=by
   obtain ⟨s,hs,hys⟩:=(aV _ hT).mem_space_iff.mp hy
   exact (cW _ hT).convexHull_subset_space
    (pG _ hT hs) hys
  have heq:y=φ' u:=hf.1.injOn O2 Nk (by rw [hyu,LJ])
  exact heq▸ hy
lemma k6 [Fact nF] {n:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f:(Fin (n+2)→ℝ)→ E} (hf:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) K.space) {u:E} (hu:{u}∈ K.faces) :cO n (SimplicialComplex.aO K {u}).space ↔
   u∉ f '' (aV (bF n) (aP n)).space:=by
 classical
 have hT:=aP n
 have hcard:(bF n).card= n+2:=gT n
 have kC:(cW (bF n) hT).space= Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by
  rw [i6 _ hT (Finset.card_pos.mp (by omega)),g7]
 have JX:Finite (cW (bF n) hT).faces:=
  (jC _ hT).to_subtype
 rw [←gC K hf hu]
 rw [←kC] at hf
 obtain ⟨vW,K',φ',Cu,BX,hK',rW,hiso,-⟩:=
  gQ _ K hf
 have:Finite vW.faces:=BX.to_subtype
 have:Finite K'.faces:=rW.to_subtype
 have hu':{u}∈ K'.faces:=hK'.singleton_mem hu
 have Cv:{φ' u}∈ vW.faces:=hiso.symm.singleton_mem hu'
 have hg:=(hiso.symm.aO hu').lH
 rw [←jg hK' hu,←iQ hK' hu]
 have hball:c9 n (SimplicialComplex.aO K' {u}).space ↔
   c9 n (SimplicialComplex.aO vW {φ' u}).space:=
  ⟨fun h=>h.dH hg,fun h=>h.dH hg.symm⟩
 have qG:cO n (SimplicialComplex.aO K' {u}).space ↔
   cO n (SimplicialComplex.aO vW {φ' u}).space:=
  ⟨fun h=>h.dH hg,fun h=>h.dH hg.symm⟩
 rw [hball,qG,f9 hT hcard Cu Cv,k5 hT hcard Cu Cv]
lemma iw [Fact nF] {n:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:c9 (n+1) K.space) {u:E} (hu:{u}∈ K.faces) :cO n (SimplicialComplex.aO K {u}).space ∨
   c9 n (SimplicialComplex.aO K {u}).space:=by
 classical
 obtain ⟨f,hf⟩:=hK
 by_cases h:u∈ f '' (aV (bF n) (aP n)).space
 ·exact Or.inr ((gC K hf hu).mpr h)
 ·exact Or.inl ((k6 K hf hu).mpr h)
lemma o9 {m:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:cO (m+1) K.space) {s:Finset E} (hs:s∈ K.faces) {k:ℕ} (hcard:s.card= k+1) (hk:k≤ m) :
  cO (m - k) (SimplicialComplex.aO K s).space:=by
 induction k generalizing K m s with
 | zero=>
  obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp hcard
  rw [Nat.sub_zero]
  exact jO K hK hs
 | succ k ih=>
  obtain ⟨v,hv⟩:=K.nonempty_of_mem_faces hs
  obtain ⟨s',hvs',rfl⟩:∃ s',v∉ s'∧ s= insert v s':=
   ⟨s.erase v,Finset.notMem_erase v s,(Finset.insert_erase hv).symm⟩
  obtain ⟨m',rfl⟩:∃ m',m= m'+1:=⟨m - 1,by omega⟩
  have hcard':s'.card= k+1:=by
   rw [Finset.card_insert_of_notMem hvs'] at hcard
   omega
  have hv':{v}∈ K.faces:=
   K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hL:cO (m'+1) (SimplicialComplex.aO K {v}).space:=
   jO K hK hv'
  have hsL:s'∈(SimplicialComplex.aO K {v}).faces:=
   (SimplicialComplex.cw K v s').mpr
    ⟨Finset.card_pos.mp (by omega),hvs',hs⟩
  rw [u9 K hvs',show m'+1 - (k+1)= m' - k by omega]
  exact ih _ hL hsL hcard' (by omega)
lemma lZ [Fact nF] {m:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:c9 (m+1) K.space) {s:Finset E} (hs:s∈ K.faces) {k:ℕ} (hcard:s.card= k+1) (hk:k≤ m) :cO (m - k) (SimplicialComplex.aO K s).space ∨
   c9 (m - k) (SimplicialComplex.aO K s).space:=by
 induction k generalizing K m s with
 | zero=>
  obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp hcard
  rw [Nat.sub_zero]
  exact iw K hK hs
 | succ k ih=>
  obtain ⟨v,hv⟩:=K.nonempty_of_mem_faces hs
  obtain ⟨s',hvs',rfl⟩:∃ s',v∉ s'∧ s= insert v s':=
   ⟨s.erase v,Finset.notMem_erase v s,(Finset.insert_erase hv).symm⟩
  obtain ⟨m',rfl⟩:∃ m',m= m'+1:=⟨m - 1,by omega⟩
  have hcard':s'.card= k+1:=by
   rw [Finset.card_insert_of_notMem hvs'] at hcard
   omega
  have hv':{v}∈ K.faces:=
   K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hsL:s'∈(SimplicialComplex.aO K {v}).faces:=
   (SimplicialComplex.cw K v s').mpr
    ⟨Finset.card_pos.mp (by omega),hvs',hs⟩
  rw [u9 K hvs',show m'+1 - (k+1)= m' - k by omega]
  rcases iw K hK hv' with hL | hL
  ·exact Or.inl (o9 _ hL hsL hcard' (by omega))
  ·exact ih _ hL hsL hcard' (by omega)
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma uZ:(Convexity.StdSimplex.aZ ℝ (Fin 1)).Subsingleton:=by
 intro x hx y hy;funext i;have h1:=hx.2;have h2:=hy.2;simp only [Fin.sum_univ_one] at h1 h2;rw [Subsingleton.elim i 0,h1,h2]
lemma vQ:(bZ 1).Finite:=by
 have Gk:∀ k:Fin 2,k=0∨ k=1:=by decide
 have hsub:bZ 1 ⊆
   {fun j=>if j=0 then (1:ℝ) else 0,fun j=>if j=0 then (0:ℝ) else 1}:=by
  rintro x ⟨⟨hx0,hx1⟩,i,hi⟩;rw [Fin.sum_univ_two] at hx1;have h0:(0:ℝ)≤ x 0:=hx0 0;have h1:(0:ℝ)≤ x 1:=hx0 1;simp only [mem_insert_iff,mem_singleton_iff];rcases Gk i with rfl | rfl
  ·refine Or.inr (funext fun j=>?_)
   rcases Gk j with rfl | rfl
   ·simpa using hi
   ·rw [ite_eq_right (by decide:¬ (1:Fin 2)=0)]
    linarith
  ·refine Or.inl (funext fun j=>?_)
   rcases Gk j with rfl | rfl
   ·rw [ite_eq_left (rfl:(0:Fin 2)=0)];linarith
   ·simpa using hi
 exact ((finite_singleton _).insert _).subset hsub
lemma c9.Bk {P:Set E} (h:c9 0 P):P.Subsingleton:=by obtain ⟨f,hf⟩:=h;rw [←hf.1.image_eq];exact uZ.image f
lemma cO.Dv {P:Set E} (h:cO 0 P):P.Finite:=by obtain ⟨f,hf⟩:=h;rw [←hf.1.image_eq];exact vQ.image f
lemma y8 {a b:E} (hab:a≠ b) :
    (convexHull ℝ ({a,b}:Set E)).Infinite:=by
  have hba:b - a≠0:=sub_ne_zero.mpr (Ne.symm hab)
  have hinj:InjOn (fun θ:ℝ=>(1 - θ) • a+θ • b) (Icc (0:ℝ) 1):=by
    intro θ _ θ' _ h;have h':(1 - θ) • a+θ • b=(1 - θ') • a+θ' • b:=h
    have hsmul:(θ - θ') • (b - a)=0:=by
      have hrw:((1 - θ) • a+θ • b) - ((1 - θ') • a+θ' • b)=(θ - θ') • (b - a):=by module
      rw [←hrw,h',sub_self]
    by_contra hne;have hθ:θ - θ'≠0:=sub_ne_zero.mpr hne;refine hba ?_
    calc b - a=(θ - θ')⁻¹ • ((θ - θ') • (b - a)):=by rw [smul_smul,inv_mul_cancel₀ hθ,one_smul]
      _=0:=by rw [hsmul,smul_zero]
  rw [convexHull_pair,segment_eq_image]
  exact Set.infinite_of_injOn_mapsTo hinj (mapsTo_image _ _)
    (Set.Icc_infinite (by norm_num:(0:ℝ) < 1))
lemma tq [Fact nF] [FiniteDimensional ℝ E] {m:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:c9 m K.space∨ cO m K.space) {s:Finset E} (hs:s∈ K.faces) :
  s.card≤ m+1:=by
 classical
 have key:∀ (n:ℕ) (L:Geometry.SimplicialComplex ℝ E),Finite L.faces →
   (c9 n L.space∨ cO n L.space)→∀ t∈ L.faces,Finset.card t≤ n+1:=by
  intro n;induction n with
  | zero=>
   intro L _ hL t ht;by_contra hcon;obtain ⟨a,ha,b,hb,hab⟩:=(Finset.one_lt_card (s:=t)).mp (by omega)
   have Nl:({a,b}:Set E)⊆(t:Set E):=by
    intro y hy;rcases hy with rfl | rfl
    ·exact ha
    ·exact hb
   have hsub:convexHull ℝ ({a,b}:Set E)⊆ L.space:=(convexHull_mono Nl).trans (L.convexHull_subset_space ht)
   have hfin:L.space.Finite:=by
    rcases hL with h | h
    ·exact h.Bk.finite
    ·exact h.Dv
   exact y8 hab (hfin.subset hsub)
  | succ n ih=>
   intro L Gm hL t ht;have hinst:Finite L.faces:=Gm;by_contra hcon;obtain ⟨v,hv⟩:t.Nonempty:=Finset.card_pos.mp (by omega)
   have hcard:(t.erase v).card= t.card - 1:=Finset.card_erase_of_mem hv;have hv':{v}∈ L.faces:=L.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
   have hmem:t.erase v∈(SimplicialComplex.aO L {v}).faces:=
    (SimplicialComplex.cw L v (t.erase v)).mpr
     ⟨Finset.card_pos.mp (by omega),Finset.notMem_erase v t,by
      rw [Finset.insert_erase hv]; exact ht⟩
   have Gh:c9 n (SimplicialComplex.aO L {v}).space ∨
     cO n (SimplicialComplex.aO L {v}).space:=by
    rcases hL with h | h
    ·exact (iw L h hv').symm
    ·exact Or.inr (jO L h hv')
   have hle:=ih _ inferInstance Gh _ hmem;omega
 exact key m K inferInstance hK s hs
lemma vX [Fact nF] [FiniteDimensional ℝ E] {m:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK:c9 m K.space) {s:Finset E} (hs:s∈ K.faces):s.card≤ m+1:=tq K (Or.inl hK) hs
lemma rD {s:Finset E} (hs:s.Nonempty) :
  convexHull ℝ (s:Set E)⊆ closure (bU s):=by
 intro x hx;obtain ⟨w,hw₀,hw₁,hwx⟩:=aR.mp hx;have J4:(0:ℝ) < (s.card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr hs);have O4:((s.card:ℝ))≠0:=ne_of_gt J4;have hcont:Continuous fun ε:ℝ=>(1 - ε) • x+ε • ∑ v∈ s,((s.card:ℝ)⁻¹ • v):=by fun_prop
 have htend:Filter.Tendsto
   (fun ε:ℝ=>(1 - ε) • x+ε • ∑ v∈ s,((s.card:ℝ)⁻¹ • v))
   (nhdsWithin (0:ℝ) (Ioi 0)) (nhds x):=by
  have h0:=(hcont.tendsto (0:ℝ)).mono_left
   (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ)))
  rwa [sub_zero,one_smul,zero_smul,add_zero] at h0
 refine mem_closure_of_tendsto htend ?_
 filter_upwards [inter_mem_nhdsWithin (Ioi (0:ℝ))
  (isOpen_Iio.mem_nhds (mem_Iio.mpr (by norm_num:(0:ℝ) < 1)))] with ε hε
 obtain ⟨hε0,QE⟩:=hε;rw [mem_Ioi] at hε0;rw [mem_Iio] at QE;refine ⟨fun v=>(1 - ε)* w v+ε*((s.card:ℝ)⁻¹),?_,?_,?_⟩
 ·intro v hv;have hp1:0≤(1 - ε)* w v:=mul_nonneg (by linarith) (hw₀ v hv)
  have hp2:0 < ε*((s.card:ℝ)⁻¹):=mul_pos hε0 (inv_pos.mpr J4);linarith
 ·rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hw₁,Finset.sum_const,
   nsmul_eq_mul,mul_inv_cancel₀ O4]
  ring
 ·have hterm:∀ v∈ s,((1 - ε)* w v+ε*((s.card:ℝ)⁻¹)) • v
    = (1 - ε) • (w v • v)+ε • (((s.card:ℝ)⁻¹) • v):=by intro v _;rw [add_smul,mul_smul,mul_smul]
  rw [Finset.sum_congr rfl hterm,Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,hwx]
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Boundary
variable [DecidableEq E] (n:ℕ) (K:Geometry.SimplicialComplex ℝ E)
def DQ:Set (Finset E):=
 {s | s∈ K.faces∧∃ t∈ K.faces,s⊆ t∧ t.card≤ n ∧
  c9 (n - t.card) (SimplicialComplex.aO K t).space}
def i7:Geometry.SimplicialComplex ℝ E where
 faces:=DQ n K
 isRelLowerSet_faces:=by rintro s ⟨hs,t,ht,hst,htn,hball⟩;exact ⟨K.nonempty_of_mem_faces hs,fun u hus hu=>⟨K.down_closed hs hus hu,t,ht,hus.trans hst,htn,hball⟩⟩
 indep hs:=K.indep hs.1
 inter_subset_convexHull hs ht:=K.inter_subset_convexHull hs.1 ht.1
lemma rE {t:Finset E} (ht:t∈ K.faces) (htn:t.card≤ n) (hball:c9 (n - t.card) (SimplicialComplex.aO K t).space) :t∈(i7 n K).faces:=⟨ht,t,ht,subset_rfl,htn,hball⟩
end Boundary
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
section Ju
variable (E F) in
def cP:E→ E× F×ℝ:=fun v=>(v,0,0)
variable (E F) in
def cZ:F→ E× F×ℝ:=fun w=>(0,w,1)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma j7:Function.Injective (cP E F):=fun _ _ h=>congrArg Prod.fst h
omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma j8:Function.Injective (cZ E F):=fun _ _ h=>congrArg (fun z:E× F×ℝ=>z.2.1) h
lemma kJ (v:E):nP E F (cP E F v)=0:=rfl
lemma kL (w:F):nP E F (cZ E F w)=1:=rfl
lemma oY (v:E):x9 E F (cP E F v)= v:=rfl
lemma oZ (w:F):yA E F (cZ E F w)= w:=rfl
lemma l5 (v:E) (w:F):cP E F v≠ cZ E F w:=fun h=>by
 have h':=congrArg (nP E F) h;rw [kJ,kL] at h';exact zero_ne_one h'
lemma tL (σ:Finset E) (a:E→ℝ) :
  ∑ v∈σ,a v • cP E F v=(∑ v∈σ,a v • v,0,0):=by
 classical
 induction σ using Finset.induction_on with
 | empty=>
  simp only [Finset.sum_empty]
  rfl
 | insert v σ hv ih=>
  rw [Finset.sum_insert hv,Finset.sum_insert hv,ih]
  simp [cP]
lemma tM (τ:Finset F) (b:F→ℝ) :
  ∑ w∈τ,b w • cZ E F w=(0,∑ w∈τ,b w • w,∑ w∈τ,b w):=by
 classical
 induction τ using Finset.induction_on with
 | empty=>
  simp only [Finset.sum_empty]
  rfl
 | insert w τ hw ih=>
  rw [Finset.sum_insert hw,Finset.sum_insert hw,Finset.sum_insert hw,ih]
  simp [cZ]
variable [DecidableEq E] [DecidableEq F]
lemma f7 (σ:Finset E) (τ:Finset F) :
  Disjoint (σ.image (cP E F)) (τ.image (cZ E F)):=by rw [Finset.disjoint_left];intro z hz hz';obtain ⟨v,-,rfl⟩:=Finset.mem_image.mp hz;obtain ⟨w,-,hw⟩:=Finset.mem_image.mp hz';exact l5 v w hw.symm
lemma gd (σ:Finset E) (τ:Finset F) {z:E× F×ℝ} :z∈ convexHull ℝ ((σ.image (cP E F)∪τ.image (cZ E F) :Finset (E× F×ℝ)):Set (E× F×ℝ)) ↔ ∃ (a:E→ℝ) (b:F→ℝ),(∀ v∈σ,0≤ a v)∧(∀ w∈τ,0≤ b w) ∧ ∑ v∈σ,a v+∑ w∈τ,b w=1 ∧
    z=(∑ v∈σ,a v • v,∑ w∈τ,b w • w,∑ w∈τ,b w):=by
 rw [aR];constructor
 ·rintro ⟨c,hc0,hc1,hcz⟩
  refine ⟨fun v=>c (cP E F v),fun w=>c (cZ E F w),
   fun v hv=>hc0 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)),
   fun w hw=>hc0 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)),?_,?_⟩
  ·rw [←hc1,Finset.sum_union (f7 σ τ),
    Finset.sum_image fun _ _ _ _ h=>j7 h,
    Finset.sum_image fun _ _ _ _ h=>j8 h]
  ·rw [←hcz,Finset.sum_union (f7 σ τ),
    Finset.sum_image fun _ _ _ _ h=>j7 h,
    Finset.sum_image fun _ _ _ _ h=>j8 h,tL,
    tM]
   simp
 ·rintro ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨fun z=>if nP E F z=0 then a (x9 E F z) else b (yA E F z),
   ?_,?_,?_⟩
  ·intro u hu;dsimp only
   rcases Finset.mem_union.mp hu with h | h
   ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;rw [ite_eq_left (kJ v),oY];exact ha v hv
   ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;rw [ite_eq_right (by rw [kL]; exact one_ne_zero),oZ];exact hb w hw
  ·rw [Finset.sum_union (f7 σ τ),
    Finset.sum_image fun _ _ _ _ h=>j7 h,
    Finset.sum_image fun _ _ _ _ h=>j8 h,←hab]
   congr 1
   ·exact Finset.sum_congr rfl fun v _=>by
     rw [ite_eq_left (kJ v),oY]
   ·exact Finset.sum_congr rfl fun w _=>by
     rw [ite_eq_right (by rw [kL]; exact one_ne_zero),oZ]
  ·rw [Finset.sum_union (f7 σ τ),
    Finset.sum_image fun _ _ _ _ h=>j7 h,
    Finset.sum_image fun _ _ _ _ h=>j8 h]
   dsimp only
   have h1:∑ v∈σ,(if nP E F (cP E F v)=0 then a (x9 E F (cP E F v))
     else b (yA E F (cP E F v))) • cP E F v=∑ v∈σ,a v • cP E F v:=Finset.sum_congr rfl fun v _=>by rw [ite_eq_left (kJ v),oY]
   have h2:∑ w∈τ,(if nP E F (cZ E F w)=0 then a (x9 E F (cZ E F w))
     else b (yA E F (cZ E F w))) • cZ E F w=∑ w∈τ,b w • cZ E F w:=
    Finset.sum_congr rfl fun w _=>by
     rw [ite_eq_right (by rw [kL]; exact one_ne_zero),oZ]
   rw [h1,h2,tL,tM];simp
lemma zV (σ:Finset E) (τ:Finset F) {x:E} {y:F} (hx:x∈ convexHull ℝ (σ:Set E)) (hy:y∈ convexHull ℝ (τ:Set F)) {t:ℝ} (ht0:0≤ t) (ht1:t≤1) :((1 - t) • x,t • y,t)∈ convexHull ℝ ((σ.image (cP E F)∪τ.image (cZ E F) :
   Finset (E× F×ℝ)):Set (E× F×ℝ)):=by
 obtain ⟨a,ha0,ha1,hax⟩:=aR.mp hx;obtain ⟨b,hb0,hb1,hby⟩:=aR.mp hy
 refine (gd σ τ).mpr ⟨fun v=>(1 - t)* a v,fun w=>t* b w,
  fun v hv=>mul_nonneg (by linarith) (ha0 v hv),fun w hw=>mul_nonneg ht0 (hb0 w hw),?_,?_⟩
 ·rw [←Finset.mul_sum,←Finset.mul_sum,ha1,hb1];ring
 ·rw [←hax,←hby,Finset.smul_sum,Finset.smul_sum,←Finset.mul_sum,hb1,mul_one];congr 1
  ·exact Finset.sum_congr rfl fun v _=>by rw [mul_smul]
  ·congr 1;exact Finset.sum_congr rfl fun w _=>by rw [mul_smul]
end Ju
section EU
variable [DecidableEq E] [DecidableEq F] (K:Geometry.SimplicialComplex ℝ E)
 (L:Geometry.SimplicialComplex ℝ F)
def wT:Set (Finset (E× F×ℝ)):=
 {t | ∃ (σ:Finset E) (τ:Finset F),(σ=∅∨σ∈ K.faces)∧(τ=∅∨τ∈ L.faces) ∧
  (σ.Nonempty∨τ.Nonempty)∧ t=σ.image (cP E F)∪τ.image (cZ E F)}
lemma zD:IsRelLowerSet (wT K L) Finset.Nonempty:=by
 rintro t ⟨σ,τ,hσ,hτ,hne,rfl⟩;refine ⟨?_,fun g hgt hg=>?_⟩
 ·rcases hne with hne | hne
  ·exact (hne.image _).mono Finset.subset_union_left
  ·exact (hne.image _).mono Finset.subset_union_right
 ·refine ⟨σ.filter fun v=>cP E F v∈ g,τ.filter fun w=>cZ E F w∈ g,?_,?_,?_,
   ?_⟩
  ·rcases (σ.filter fun v=>cP E F v∈ g).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·rcases hσ with rfl | hσ
    ·exact absurd h (by simp)
    ·exact Or.inr (K.down_closed hσ (Finset.filter_subset _ _) h)
  ·rcases (τ.filter fun w=>cZ E F w∈ g).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·rcases hτ with rfl | hτ
    ·exact absurd h (by simp)
    ·exact Or.inr (L.down_closed hτ (Finset.filter_subset _ _) h)
  ·obtain ⟨z,hz⟩:=hg;rcases Finset.mem_union.mp (hgt hz) with h | h
   ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨hv,hz⟩⟩
   ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;exact Or.inr ⟨w,Finset.mem_filter.mpr ⟨hw,hz⟩⟩
  ·ext z;constructor
   ·intro hz;rcases Finset.mem_union.mp (hgt hz) with h | h
    ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,hz⟩))
    ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
     exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,hz⟩))
   ·intro hz;rcases Finset.mem_union.mp hz with h | h
    ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hv).2
    ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hw).2
lemma q7 {t:Finset (E× F×ℝ)} (ht:t∈ wT K L) :
  AffineIndependent ℝ ((↑):t→ E× F×ℝ):=by
 obtain ⟨σ,τ,hσ,hτ,-,rfl⟩:=ht
 have Nm:AffineIndependent ℝ ((↑):σ→ E):=by
  rcases hσ with rfl | hσ
  ·exact affineIndependent_of_subsingleton ℝ _
  ·exact K.indep hσ
 have Np:AffineIndependent ℝ ((↑):τ→ F):=by
  rcases hτ with rfl | hτ
  ·exact affineIndependent_of_subsingleton ℝ _
  ·exact L.indep hτ
 refine jd fun c hc0 hc1=>?_
 rw [Finset.sum_union (f7 σ τ),
  Finset.sum_image fun _ _ _ _ h=>j7 h,
  Finset.sum_image fun _ _ _ _ h=>j8 h] at hc0 hc1
 rw [tL,tM,Prod.mk_add_mk,Prod.mk_add_mk,add_zero,zero_add,zero_add,Prod.mk_eq_zero,Prod.mk_eq_zero] at hc1;obtain ⟨h1,h2,h3⟩:=hc1;have QG:∑ v∈σ,c (cP E F v)=0:=by linarith
 have QH:=eD Nm QG h1;have QI:=eD Np h3 h2;intro u hu;rcases Finset.mem_union.mp hu with h | h
 ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact QH v hv
 ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;exact QI w hw
lemma e6 {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {σ:Finset G} {a:G→ℝ} (ha0:∀ v∈σ,0≤ a v) {s:ℝ} (hs:0 < s)
  (ha1:∑ v∈σ,a v= s):s⁻¹ • ∑ v∈σ,a v • v∈ convexHull ℝ (σ:Set G):=by
 refine aR.mpr ⟨fun v=>s⁻¹* a v,
  fun v hv=>mul_nonneg (inv_nonneg.mpr hs.le) (ha0 v hv),?_,?_⟩
 ·rw [←Finset.mul_sum,ha1,inv_mul_cancel₀ hs.ne']
 ·rw [Finset.smul_sum];exact Finset.sum_congr rfl fun v _=>by rw [mul_smul]
lemma C7 {t₁ t₂:Finset (E× F×ℝ)} (h₁:t₁∈ wT K L) (h₂:t₂∈ wT K L) :convexHull ℝ (t₁:Set (E× F×ℝ))∩ convexHull ℝ (t₂:Set (E× F×ℝ)) ⊆
   convexHull ℝ ((t₁:Set (E× F×ℝ))∩(t₂:Set (E× F×ℝ))):=by
 obtain ⟨σ₁,τ₁,hσ₁,hτ₁,-,rfl⟩:=h₁
 obtain ⟨σ₂,τ₂,hσ₂,hτ₂,-,rfl⟩:=h₂
 rintro z ⟨hz₁,hz₂⟩
 obtain ⟨a₁,b₁,ha₁,hb₁,hab₁,hz₁'⟩:=(gd σ₁ τ₁).mp hz₁
 obtain ⟨a₂,b₂,ha₂,hb₂,hab₂,hz₂'⟩:=(gd σ₂ τ₂).mp hz₂
 have hsub:(((σ₁∩σ₂).image (cP E F)∪(τ₁∩τ₂).image (cZ E F) :
   Finset (E× F×ℝ)):Set (E× F×ℝ)) ⊆
   ((σ₁.image (cP E F)∪τ₁.image (cZ E F):Finset (E× F×ℝ)):Set (E× F×ℝ)) ∩
    ((σ₂.image (cP E F)∪τ₂.image (cZ E F):Finset (E× F×ℝ)) :
     Set (E× F×ℝ)):=by
  intro u hu
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h | h
  ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
   exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hv).1),Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hv).2)⟩
  ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
   exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).1),Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).2)⟩
 refine convexHull_mono hsub ?_
 have hx:∑ v∈σ₁,a₁ v • v=∑ v∈σ₂,a₂ v • v:=by
  have:=congrArg Prod.fst (hz₁'.symm.trans hz₂')
  exact this
 have hy:∑ w∈τ₁,b₁ w • w=∑ w∈τ₂,b₂ w • w:=by
  have:=congrArg (fun p:E× F×ℝ=>p.2.1) (hz₁'.symm.trans hz₂')
  exact this
 have hs:∑ w∈τ₁,b₁ w=∑ w∈τ₂,b₂ w:=by
  have:=congrArg (fun p:E× F×ℝ=>p.2.2) (hz₁'.symm.trans hz₂')
  exact this
 set s:ℝ:=∑ w∈τ₁,b₁ w with DY
 have hs0:0≤ s:=Finset.sum_nonneg hb₁
 have hs1:s≤1:=by linarith [Finset.sum_nonneg ha₁]
 have C8:∑ v∈σ₁,a₁ v=1 - s:=by linarith
 have Eh:∑ v∈σ₂,a₂ v=1 - s:=by linarith
 have E5:1 - s≠0→σ₁∈ K.faces∧σ₂∈ K.faces:=by
  intro hne
  constructor
  ·rcases hσ₁ with rfl | h
   ·exact absurd (by rw [Finset.sum_empty] at C8; exact C8.symm) hne
   ·exact h
  ·rcases hσ₂ with rfl | h
   ·exact absurd (by rw [Finset.sum_empty] at Eh; exact Eh.symm) hne
   ·exact h
 have Fd:s≠0→τ₁∈ L.faces∧τ₂∈ L.faces:=by
  intro hne
  constructor
  ·rcases hτ₁ with rfl | h
   ·exact absurd (DY.trans Finset.sum_empty) hne
   ·exact h
  ·rcases hτ₂ with rfl | h
   ·exact absurd (hs.trans Finset.sum_empty) hne
   ·exact h
 have Ao:1 - s≠0→(1 - s)⁻¹ • ∑ v∈σ₁,a₁ v • v ∈
   convexHull ℝ (((σ₁∩σ₂:Finset E):Set E)):=by
  intro hne
  have hpos:0 < 1 - s:=lt_of_le_of_ne (by linarith) (Ne.symm hne)
  rw [Finset.coe_inter]
  refine K.inter_subset_convexHull (E5 hne).1 (E5 hne).2
   ⟨e6 ha₁ hpos C8,?_⟩
  rw [hx]
  exact e6 ha₂ hpos Eh
 have IL:s≠0→ s⁻¹ • ∑ w∈τ₁,b₁ w • w ∈
   convexHull ℝ (((τ₁∩τ₂:Finset F):Set F)):=by
  intro hne
  have hpos:0 < s:=lt_of_le_of_ne hs0 (Ne.symm hne)
  rw [Finset.coe_inter]
  refine L.inter_subset_convexHull (Fd hne).1 (Fd hne).2
   ⟨e6 hb₁ hpos rfl,?_⟩
  rw [hy]
  exact e6 hb₂ hpos hs.symm
 rw [hz₁']
 rcases eq_or_lt_of_le hs0 with hs0' | xO
 ·have wB:s=0:=hs0'.symm
  have Kw:∀ w∈τ₁,b₁ w=0:=(Finset.sum_eq_zero_iff_of_nonneg hb₁).mp wB
  have hne:(1:ℝ) - s≠0:=by
   rw [wB]
   norm_num
  obtain ⟨c,hc0,hc1,hcx⟩:=aR.mp (Ao hne)
  rw [wB,sub_zero,inv_one,one_smul] at hcx
  have hy0:∑ w∈τ₁,b₁ w • w=0:=
   Finset.sum_eq_zero fun w hw=>by rw [Kw w hw,zero_smul]
  refine (gd _ _).mpr ⟨c,fun _=>0,hc0,fun _ _=>le_rfl,?_,?_⟩
  ·rw [hc1,Finset.sum_const_zero,add_zero]
  ·rw [hcx,hy0,wB]
   simp
 ·rcases eq_or_lt_of_le hs1 with Cw | hslt
  ·have Ky:∀ v∈σ₁,a₁ v=0:=
    (Finset.sum_eq_zero_iff_of_nonneg ha₁).mp (by rw [C8,Cw,sub_self])
   obtain ⟨d,hd0,hd1,hdy⟩:=aR.mp (IL xO.ne')
   rw [Cw,inv_one,one_smul] at hdy
   have hx0:∑ v∈σ₁,a₁ v • v=0:=
    Finset.sum_eq_zero fun v hv=>by rw [Ky v hv,zero_smul]
   refine (gd _ _).mpr ⟨fun _=>0,d,fun _ _=>le_rfl,hd0,?_,?_⟩
   ·rw [hd1,Finset.sum_const_zero,zero_add]
   ·rw [hx0,hdy,hd1,Cw]
    simp
  ·have hne:(1:ℝ) - s≠0:=by linarith
   obtain ⟨c,hc0,hc1,hcx⟩:=aR.mp (Ao hne)
   obtain ⟨d,hd0,hd1,hdy⟩:=aR.mp (IL xO.ne')
   refine (gd _ _).mpr ⟨fun v=>(1 - s)* c v,fun w=>s* d w,
    fun v hv=>mul_nonneg (by linarith) (hc0 v hv),fun w hw=>mul_nonneg hs0 (hd0 w hw),
    ?_,?_⟩
   ·rw [←Finset.mul_sum,←Finset.mul_sum,hc1,hd1]
    ring
   ·have hx':∑ v∈σ₁∩σ₂,((1 - s)* c v) • v=∑ v∈σ₁,a₁ v • v:=by
     have hsm:∑ v∈σ₁∩σ₂,((1 - s)* c v) • v=(1 - s) • ∑ v∈σ₁∩σ₂,c v • v:=by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _=>by rw [mul_smul]
     rw [hsm,hcx,smul_smul,mul_inv_cancel₀ hne,one_smul]
    have hy':∑ w∈τ₁∩τ₂,(s* d w) • w=∑ w∈τ₁,b₁ w • w:=by
     have hsm:∑ w∈τ₁∩τ₂,(s* d w) • w= s • ∑ w∈τ₁∩τ₂,d w • w:=by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun w _=>by rw [mul_smul]
     rw [hsm,hdy,smul_smul,mul_inv_cancel₀ xO.ne',one_smul]
    have hs':∑ w∈τ₁∩τ₂,s* d w= s:=by
     rw [←Finset.mul_sum,hd1,mul_one]
    rw [hx',hy',hs']
def dG:Geometry.SimplicialComplex ℝ (E× F×ℝ) where
 faces:=wT K L
 isRelLowerSet_faces:=zD K L
 indep:=q7 K L
 inter_subset_convexHull:=C7 K L
lemma q8 {t:Finset (E× F×ℝ)} :t∈(dG K L).faces↔∃ (σ:Finset E) (τ:Finset F),(σ=∅∨σ∈ K.faces)∧(τ=∅∨τ∈ L.faces)∧(σ.Nonempty∨τ.Nonempty) ∧ t=σ.image (cP E F)∪τ.image (cZ E F):=Iff.rfl
lemma ow [Finite K.faces] [Finite L.faces] :
  (dG K L).faces.Finite:=by
 refine ((((Set.toFinite K.faces).insert ∅).prod ((Set.toFinite L.faces).insert ∅)).image
  fun p:Finset E× Finset F=>p.1.image (cP E F)∪ p.2.image (cZ E F)).subset ?_
 rintro t ⟨σ,τ,hσ,hτ,-,rfl⟩;refine ⟨(σ,τ),⟨?_,?_⟩,rfl⟩
 ·rcases hσ with rfl | h
  ·exact mem_insert _ _
  ·exact mem_insert_of_mem _ h
 ·rcases hτ with rfl | h
  ·exact mem_insert _ _
  ·exact mem_insert_of_mem _ h
lemma eO {σ:Finset E} {τ:Finset F} (hσ:σ=∅∨σ∈ K.faces) (hτ:τ=∅∨τ∈ L.faces) (hne:σ.Nonempty∨τ.Nonempty) :σ.image (cP E F)∪τ.image (cZ E F)∈(dG K L).faces:=⟨σ,τ,hσ,hτ,hne,rfl⟩
lemma vT {σ:Finset E} (hσ:σ∈ K.faces) :
  σ.image (cP E F)∈(dG K L).faces:=by
 have:=eO K L (Or.inr hσ) (Or.inl rfl)
  (Or.inl (K.nonempty_of_mem_faces hσ)) (τ:=∅)
 rwa [Finset.image_empty,Finset.union_empty] at this
lemma vV {τ:Finset F} (hτ:τ∈ L.faces) :
  τ.image (cZ E F)∈(dG K L).faces:=by
 have:=eO K L (Or.inl rfl) (Or.inr hτ)
  (Or.inr (L.nonempty_of_mem_faces hτ)) (σ:=∅)
 rwa [Finset.image_empty,Finset.empty_union] at this
lemma pW {σ:Finset E} {x:E} (hx:x∈ convexHull ℝ (σ:Set E)) :cP E F x∈ convexHull ℝ ((σ.image (cP E F):Finset (E× F×ℝ)):Set (E× F×ℝ)):=by
 obtain ⟨c,hc0,hc1,hcx⟩:=aR.mp hx
 have h:=(gd σ (∅:Finset F)).mpr ⟨c,fun _=>0,hc0,fun _ _=>le_rfl,
  by rw [hc1,Finset.sum_empty,add_zero],by rw [hcx,Finset.sum_empty,Finset.sum_empty]⟩
 rwa [Finset.image_empty,Finset.union_empty] at h
lemma pZ {τ:Finset F} {y:F} (hy:y∈ convexHull ℝ (τ:Set F)) :cZ E F y∈ convexHull ℝ ((τ.image (cZ E F):Finset (E× F×ℝ)):Set (E× F×ℝ)):=by
 obtain ⟨d,hd0,hd1,hdy⟩:=aR.mp hy
 have h:=(gd (∅:Finset E) τ).mpr ⟨fun _=>0,d,fun _ _=>le_rfl,hd0,
  by rw [hd1,Finset.sum_empty,zero_add],by rw [hdy,Finset.sum_empty,hd1]⟩
 rwa [Finset.image_empty,Finset.empty_union] at h
def IQ (X:Set E) (Y:Set F):Set (E× F×ℝ):=
 cP E F '' X∪ cZ E F '' Y ∪
  {z | ∃ x∈ X,∃ y∈ Y,∃ t∈ Icc (0:ℝ) 1,z=((1 - t) • x,t • y,t)}
lemma pJ:(dG K L).space= IQ K.space L.space:=by
 apply Subset.antisymm
 ·intro z hz
  obtain ⟨t,⟨σ,τ,hσ,hτ,-,rfl⟩,hzt⟩:=(dG K L).mem_space_iff.mp hz
  obtain ⟨a,b,ha,hb,hab,rfl⟩:=(gd σ τ).mp hzt
  set s:ℝ:=∑ w∈τ,b w with DY
  have hs0:0≤ s:=Finset.sum_nonneg hb
  have hs1:s≤1:=by linarith [Finset.sum_nonneg ha]
  have C9:∑ v∈σ,a v=1 - s:=by linarith
  have J6:1 - s≠0→σ∈ K.faces:=by
   intro hne
   rcases hσ with rfl | h
   ·exact absurd (by rw [Finset.sum_empty] at C9; exact C9.symm) hne
   ·exact h
  have Ka:s≠0→τ∈ L.faces:=by
   intro hne
   rcases hτ with rfl | h
   ·exact absurd (DY.trans Finset.sum_empty) hne
   ·exact h
  rcases eq_or_lt_of_le hs0 with hs0' | xO
  ·have wB:s=0:=hs0'.symm
   have LL:∀ w∈τ,b w=0:=(Finset.sum_eq_zero_iff_of_nonneg hb).mp wB
   have hy0:∑ w∈τ,b w • w=0:=
    Finset.sum_eq_zero fun w hw=>by rw [LL w hw,zero_smul]
   have hne:(1:ℝ) - s≠0:=by
    rw [wB]
    norm_num
   have hx:∑ v∈σ,a v • v∈ K.space:=by
    refine K.convexHull_subset_space (J6 hne) ?_
    have:=e6 ha (by rw [wB]; norm_num:(0:ℝ) < 1 - s) C9
    rwa [wB,sub_zero,inv_one,one_smul] at this
   exact Or.inl (Or.inl ⟨_,hx,Prod.ext rfl (Prod.ext hy0.symm wB.symm)⟩)
  ·rcases eq_or_lt_of_le hs1 with Cw | hslt
   ·have hazero:∀ v∈σ,a v=0:=
     (Finset.sum_eq_zero_iff_of_nonneg ha).mp (by rw [C9,Cw,sub_self])
    have hx0:∑ v∈σ,a v • v=0:=
     Finset.sum_eq_zero fun v hv=>by rw [hazero v hv,zero_smul]
    have hy:∑ w∈τ,b w • w∈ L.space:=by
     refine L.convexHull_subset_space (Ka xO.ne') ?_
     have:=e6 hb xO rfl
     rwa [Cw,inv_one,one_smul] at this
    exact Or.inl (Or.inr ⟨_,hy,Prod.ext hx0.symm (Prod.ext rfl Cw.symm)⟩)
   ·have hne:(1:ℝ) - s≠0:=by linarith
    refine Or.inr ⟨(1 - s)⁻¹ • ∑ v∈σ,a v • v,?_,s⁻¹ • ∑ w∈τ,b w • w,?_,s,⟨hs0,hs1⟩,?_⟩
    ·exact K.convexHull_subset_space (J6 hne)
      (e6 ha (by linarith) C9)
    ·exact L.convexHull_subset_space (Ka xO.ne') (e6 hb xO
      rfl)
    ·rw [smul_smul,mul_inv_cancel₀ hne,one_smul,smul_smul,mul_inv_cancel₀ xO.ne',
      one_smul]
 ·rintro z ((⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨x,hx,y,hy,t,ht,rfl⟩)
  ·obtain ⟨σ,hσ,hxσ⟩:=K.mem_space_iff.mp hx
   exact (dG K L).convexHull_subset_space (vT K L hσ)
    (pW hxσ)
  ·obtain ⟨τ,hτ,Io⟩:=L.mem_space_iff.mp hy
   exact (dG K L).convexHull_subset_space (vV K L hτ)
    (pZ Io)
  ·obtain ⟨σ,hσ,hxσ⟩:=K.mem_space_iff.mp hx
   obtain ⟨τ,hτ,Io⟩:=L.mem_space_iff.mp hy
   exact (dG K L).convexHull_subset_space
    (eO K L (Or.inr hσ) (Or.inr hτ) (Or.inl (K.nonempty_of_mem_faces hσ)))
    (zV σ τ hxσ Io ht.1 ht.2)
lemma bR.Cz {K':Geometry.SimplicialComplex ℝ E}
  (h:bR K' K):bR (dG K' L) (dG K L):=by
 refine ⟨by rw [pJ,pJ,h.gI],?_⟩
 rintro t ⟨σ',τ,hσ',hτ,hne,rfl⟩;rcases hσ' with rfl | hσ'
 ·exact ⟨_,eO K L (Or.inl rfl) hτ hne,subset_rfl⟩
 obtain ⟨σ,hσ,hsub⟩:=h.fG hσ';refine ⟨σ.image (cP E F)∪τ.image (cZ E F),eO K L (Or.inr hσ) hτ (Or.inl (K.nonempty_of_mem_faces hσ)),?_⟩;refine convexHull_min ?_ (convex_convexHull ℝ _);intro u hu;rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h' | h'
 ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h'
  exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
   (pW (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))))
 ·exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ h'))
end EU
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Ej
variable [DecidableEq E] (K A B:Geometry.SimplicialComplex ℝ E)
def sP:Set (Finset E):=
 {u | ∃ s t:Finset E,(s=∅∨ s∈ A.faces)∧(t=∅∨ t∈ B.faces) ∧
  (s.Nonempty∨ t.Nonempty)∧ u= s∪ t}
lemma u6 :
  IsRelLowerSet (sP A B) Finset.Nonempty:=by
 rintro u ⟨s,t,hs,ht,hne,rfl⟩;refine ⟨?_,fun w hwu hw=>?_⟩
 ·rcases hne with h | h
  ·exact h.mono Finset.subset_union_left
  ·exact h.mono Finset.subset_union_right
 ·refine ⟨w∩ s,w∩ t,?_,?_,?_,?_⟩
  ·rcases hs with rfl | hs
   ·exact Or.inl (Finset.inter_empty w)
   ·rcases (w∩ s).eq_empty_or_nonempty with h | h
    ·exact Or.inl h
    ·exact Or.inr (A.down_closed hs Finset.inter_subset_right h)
  ·rcases ht with rfl | ht
   ·exact Or.inl (Finset.inter_empty w)
   ·rcases (w∩ t).eq_empty_or_nonempty with h | h
    ·exact Or.inl h
    ·exact Or.inr (B.down_closed ht Finset.inter_subset_right h)
  ·obtain ⟨x,hx⟩:=hw;rcases Finset.mem_union.mp (hwu hx) with h | h
   ·exact Or.inl ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
   ·exact Or.inr ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
  ·rw [←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hwu]
variable (hA:A.faces⊆ K.faces) (hB:B.faces⊆ K.faces)
 (hunion:∀ s∈ A.faces,∀ t∈ B.faces,s∪ t∈ K.faces)
include hA hB hunion in
lemma oz:sP A B⊆ K.faces:=by
 rintro u ⟨s,t,hs,ht,hne,rfl⟩;rcases hs with rfl | hs
 ·rcases ht with rfl | ht
  ·exact absurd (hne.elim id id) Finset.not_nonempty_empty
  ·rw [Finset.empty_union];exact hB ht
 ·rcases ht with rfl | ht
  ·rw [Finset.union_empty];exact hA hs
  ·exact hunion s hs t ht
def vH:Geometry.SimplicialComplex ℝ E where
 faces:=sP A B
 isRelLowerSet_faces:=u6 A B
 indep hs:=K.indep (oz K A B hA hB hunion hs)
 inter_subset_convexHull hs ht:=
  K.inter_subset_convexHull (oz K A B hA hB hunion hs)
   (oz K A B hA hB hunion ht)
lemma w7 {u:Finset E} :u∈(vH K A B hA hB hunion).faces↔∃ s t:Finset E,(s=∅∨ s∈ A.faces) ∧ (t=∅∨ t∈ B.faces)∧(s.Nonempty∨ t.Nonempty)∧ u= s∪ t:=Iff.rfl
lemma xT [Finite A.faces] [Finite B.faces] :
  (vH K A B hA hB hunion).faces.Finite:=by
 refine ((((Set.toFinite A.faces).insert ∅).prod ((Set.toFinite B.faces).insert ∅)).image
  fun p:Finset E× Finset E=>p.1∪ p.2).subset ?_
 rintro u ⟨s,t,hs,ht,-,rfl⟩;refine ⟨(s,t),⟨?_,?_⟩,rfl⟩
 ·rcases hs with rfl | h
  ·exact mem_insert _ _
  ·exact mem_insert_of_mem _ h
 ·rcases ht with rfl | h
  ·exact mem_insert _ _
  ·exact mem_insert_of_mem _ h
end Ej
section IT
variable (A:Geometry.SimplicialComplex ℝ E)
open Classical in
noncomputable def jW (v:E):E× E×ℝ:=if {v}∈ A.faces then cP E E v else cZ E E v
noncomputable def jz (z:E× E×ℝ):E:=if nP E E z=0 then x9 E E z else yA E E z
lemma nU {v:E} (hv:{v}∈ A.faces) :
  jW A v= cP E E v:=by rw [jW,ite_eq_left hv]
lemma lN {v:E} (hv:{v}∉ A.faces) :
  jW A v= cZ E E v:=by rw [jW,ite_eq_right hv]
lemma k8 (v:E):jz (cP E E v)= v:=by rw [jz,ite_eq_left (kJ (F:=E) v),oY]
lemma k9 (w:E):jz (cZ E E w)= w:=by
 have h:¬nP E E (cZ E E w)=0:=by
  rw [kL]
  exact one_ne_zero
 rw [jz,ite_eq_right h,oZ]
lemma sW :jz∘ cP E E=(id:E→ E):=funext k8
lemma s6 :jz∘ cZ E E=(id:E→ E):=funext k9
end IT
section Kz
lemma lA (A B:Geometry.SimplicialComplex ℝ E) (hdisj:∀ s∈ A.faces,∀ t∈ B.faces,Disjoint s t)
  {t:Finset E} (ht:t∈ B.faces) {w:E} (hw:w∈ t):{w}∉ A.faces:=fun hmem=>Finset.disjoint_left.mp (hdisj _ hmem _ ht) (Finset.mem_singleton_self w) hw
lemma zW [DecidableEq E] (K A B:Geometry.SimplicialComplex ℝ E) (hA:A.faces⊆ K.faces) (hB:B.faces⊆ K.faces) (hunion:∀ s∈ A.faces,∀ t∈ B.faces,s∪ t∈ K.faces) (hdisj:∀ s∈ A.faces,∀ t∈ B.faces,Disjoint s t) :iF (vH K A B hA hB hunion) (dG A B) (jW A)
   jz where
 wQ:=by
  rintro u ⟨s,t,hs,ht,hne,rfl⟩
  have Nq:s.image (jW A)= s.image (cP E E):=by
   refine Finset.image_congr fun v hv=>?_
   have hvs:v∈ s:=Finset.mem_coe.mp hv;rcases hs with rfl | hs'
   ·exact absurd hvs (Finset.notMem_empty v)
   ·exact nU A
     (A.down_closed hs' (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
  have Nr:t.image (jW A)= t.image (cZ E E):=by
   refine Finset.image_congr fun w hw=>?_
   have hwt:w∈ t:=Finset.mem_coe.mp hw;rcases ht with rfl | ht'
   ·exact absurd hwt (Finset.notMem_empty w)
   ·exact lN A
     (lA A B hdisj ht' hwt)
  rw [Finset.image_union,Nq,Nr];exact eO A B hs ht hne
 image₂:=by rintro z ⟨σ,τ,hσ,hτ,hne,rfl⟩;rw [Finset.image_union,Finset.image_image,Finset.image_image,sW,s6,Finset.image_id,Finset.image_id];exact ⟨σ,τ,hσ,hτ,hne,rfl⟩
 left:=by
  rintro u ⟨s,t,hs,ht,-,rfl⟩ v hv;rcases Finset.mem_union.mp hv with h | h
  ·rcases hs with rfl | hs'
   ·exact absurd h (Finset.notMem_empty v)
   ·rw [nU A
     (A.down_closed hs' (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty v)),k8]
  ·rcases ht with rfl | ht'
   ·exact absurd h (Finset.notMem_empty v)
   ·rw [lN A (lA A B hdisj ht' h),
     k9]
 right:=by
  rintro z ⟨σ,τ,hσ,hτ,-,rfl⟩ y hy;rcases Finset.mem_union.mp hy with h | h
  ·obtain ⟨v,mC,rfl⟩:=Finset.mem_image.mp h;rcases hσ with rfl | hσ'
   ·exact absurd mC (Finset.notMem_empty v)
   ·rw [k8,nU A
     (A.down_closed hσ' (Finset.singleton_subset_iff.mpr mC) (Finset.singleton_nonempty v))]
  ·obtain ⟨w,N9,rfl⟩:=Finset.mem_image.mp h;rcases hτ with rfl | hτ'
   ·exact absurd N9 (Finset.notMem_empty w)
   ·rw [k9,
     lN A (lA A B hdisj hτ' N9)]
end Kz
section CH
end CH
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
 [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {σ:Finset E}
 (hσ:AffineIndependent ℝ ((↑):σ→ E)) {τ:Finset F}
 (hτ:AffineIndependent ℝ ((↑):τ→ F))
include hσ hτ in
lemma gY :AffineIndependent ℝ ((↑):(σ.image (cP E F)∪τ.image (cZ E F):Finset (E× F×ℝ)) →
    E× F×ℝ):=by
 rcases τ.eq_empty_or_nonempty with Oa | zX
 ·rcases σ.eq_empty_or_nonempty with LO | oq
  ·rw [LO,Oa,Finset.image_empty,Finset.image_empty,Finset.union_empty];have:IsEmpty {x // x∈(∅:Finset (E× F×ℝ))}:=Finset.isEmpty_coe_sort.mpr rfl;exact affineIndependent_of_subsingleton ℝ _
  ·exact q7 (cW σ hσ) (cW τ hτ)
    ⟨σ,τ,Or.inr ⟨oq,subset_rfl⟩,Or.inl Oa,Or.inl oq,rfl⟩
 ·rcases σ.eq_empty_or_nonempty with LO | oq
  ·exact q7 (cW σ hσ) (cW τ hτ)
    ⟨σ,τ,Or.inl LO,Or.inr ⟨zX,subset_rfl⟩,Or.inr zX,rfl⟩
  ·exact q7 (cW σ hσ) (cW τ hτ)
    ⟨σ,τ,Or.inr ⟨oq,subset_rfl⟩,Or.inr ⟨zX,subset_rfl⟩,Or.inl oq,rfl⟩
lemma l6 {σ₁ σ₂:Finset E} {t:Finset (E× F×ℝ)} {τ':Finset F} (h:σ₁.image (cP E F)⊆ t) (ht:t⊆σ₂.image (cP E F) ∪
   τ'.image (cZ E F)):σ₁⊆σ₂:=by
 intro v hv;have hmem:=ht (h (Finset.mem_image_of_mem _ hv));rcases Finset.mem_union.mp hmem with h' | h'
 ·obtain ⟨u,hu,huv⟩:=Finset.mem_image.mp h';rw [j7 huv] at hu;exact hu
 ·obtain ⟨w,-,hw⟩:=Finset.mem_image.mp h';exact absurd hw (l5 v w).symm
lemma rO {τ₁ τ₂:Finset F} {t:Finset (E× F×ℝ)} {σ':Finset E} (h:τ₁.image (cZ E F)⊆ t) (ht:t⊆σ'.image (cP E F) ∪
   τ₂.image (cZ E F)):τ₁⊆τ₂:=by
 intro w hw;have hmem:=ht (h (Finset.mem_image_of_mem _ hw));rcases Finset.mem_union.mp hmem with h' | h'
 ·obtain ⟨v,-,hv⟩:=Finset.mem_image.mp h';exact absurd hv (l5 v w)
 ·obtain ⟨u,hu,huw⟩:=Finset.mem_image.mp h';rw [j8 huw] at hu;exact hu
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma nJ {t:Finset (E× F×ℝ)} (ht:t⊆σ.image (cP E F)∪τ.image (cZ E F)) :
  t=(σ.filter fun v=>cP E F v∈ t).image (cP E F) ∪
   (τ.filter fun w=>cZ E F w∈ t).image (cZ E F):=by
 ext z;constructor
 ·intro hz;rcases Finset.mem_union.mp (ht hz) with h | h
  ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,hz⟩))
  ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,hz⟩))
 ·intro hz;rcases Finset.mem_union.mp hz with h | h
  ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hv).2
  ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hw).2
include hσ hτ in
lemma pH (oq:σ.Nonempty) (zX:τ.Nonempty) :dG (aV σ hσ) (aV τ hτ) = bD (σ.image (cP E F)∪τ.image (cZ E F)) (gY hσ hτ)
    {σ.image (cP E F),τ.image (cZ E F)}:=by
 ext t
 rw [q8,jf]
 simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
 constructor
 ·rintro ⟨σ',τ',hσ',hτ',hne,rfl⟩
  have Jv:σ'⊆σ:=by
   rcases hσ' with rfl | h
   ·exact Finset.empty_subset σ
   ·exact h.1
  have Jw:τ'⊆τ:=by
   rcases hτ' with rfl | h
   ·exact Finset.empty_subset τ
   ·exact h.1
  refine ⟨?_,Finset.union_subset_union (Finset.image_subset_image Jv) (Finset.image_subset_image Jw),?_,?_⟩
  ·rcases hne with h | h
   ·exact (h.image _).mono Finset.subset_union_left
   ·exact (h.image _).mono Finset.subset_union_right
  ·intro h
   have hσσ':σ⊆σ':=l6 h subset_rfl
   rcases hσ' with rfl | h'
   ·exact oq.ne_empty (Finset.subset_empty.mp hσσ')
   ·exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
  ·intro h
   have hττ':τ⊆τ':=rO h subset_rfl
   rcases hτ' with rfl | h'
   ·exact zX.ne_empty (Finset.subset_empty.mp hττ')
   ·exact h'.2.2 (Finset.Subset.antisymm h'.1 hττ')
 ·rintro ⟨htne,ht,IE,QJ⟩
  refine ⟨σ.filter fun v=>cP E F v∈ t,τ.filter fun w=>cZ E F w∈ t,?_,?_,?_,
   nJ ht⟩
  ·rcases (σ.filter fun v=>cP E F v∈ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·refine Or.inr ⟨Finset.filter_subset _ _,h,fun heq=>IE ?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    have hv':v∈σ.filter fun v=>cP E F v∈ t:=by
     rw [heq]
     exact hv
    exact (Finset.mem_filter.mp hv').2
  ·rcases (τ.filter fun w=>cZ E F w∈ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·refine Or.inr ⟨Finset.filter_subset _ _,h,fun heq=>QJ ?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    have hw':w∈τ.filter fun w=>cZ E F w∈ t:=by
     rw [heq]
     exact hw
    exact (Finset.mem_filter.mp hw').2
  ·obtain ⟨z,hz⟩:=htne
   rcases Finset.mem_union.mp (ht hz) with h | h
   ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨hv,hz⟩⟩
   ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
    exact Or.inr ⟨w,Finset.mem_filter.mpr ⟨hw,hz⟩⟩
include hσ hτ in
lemma p7 (oq:σ.Nonempty) :dG (aV σ hσ) (cW τ hτ) = bD (σ.image (cP E F)∪τ.image (cZ E F))
    (gY hσ hτ) {σ.image (cP E F)}:=by
 ext t
 rw [q8,jf]
 simp only [Finset.mem_singleton,forall_eq]
 constructor
 ·rintro ⟨σ',τ',hσ',hτ',hne,rfl⟩
  have Jv:σ'⊆σ:=by
   rcases hσ' with rfl | h
   ·exact Finset.empty_subset σ
   ·exact h.1
  have Jw:τ'⊆τ:=by
   rcases hτ' with rfl | h
   ·exact Finset.empty_subset τ
   ·exact h.2
  refine ⟨?_,Finset.union_subset_union (Finset.image_subset_image Jv) (Finset.image_subset_image Jw),?_⟩
  ·rcases hne with h | h
   ·exact (h.image _).mono Finset.subset_union_left
   ·exact (h.image _).mono Finset.subset_union_right
  ·intro h
   have hσσ':σ⊆σ':=l6 h subset_rfl
   rcases hσ' with rfl | h'
   ·exact oq.ne_empty (Finset.subset_empty.mp hσσ')
   ·exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
 ·rintro ⟨htne,ht,IE⟩
  refine ⟨σ.filter fun v=>cP E F v∈ t,τ.filter fun w=>cZ E F w∈ t,?_,?_,?_,
   nJ ht⟩
  ·rcases (σ.filter fun v=>cP E F v∈ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·refine Or.inr ⟨Finset.filter_subset _ _,h,fun heq=>IE ?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    have hv':v∈σ.filter fun v=>cP E F v∈ t:=by
     rw [heq]
     exact hv
    exact (Finset.mem_filter.mp hv').2
  ·rcases (τ.filter fun w=>cZ E F w∈ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·exact Or.inr ⟨h,Finset.filter_subset _ _⟩
  ·obtain ⟨z,hz⟩:=htne
   rcases Finset.mem_union.mp (ht hz) with h | h
   ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨hv,hz⟩⟩
   ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
    exact Or.inr ⟨w,Finset.mem_filter.mpr ⟨hw,hz⟩⟩
lemma lD (σ:Finset E) (τ:Finset F) :
  (σ.image (cP E F)∪τ.image (cZ E F)).card=σ.card+τ.card:=by rw [Finset.card_union_of_disjoint (f7 σ τ),Finset.card_image_of_injective _ j7,Finset.card_image_of_injective _ j8]
lemma xW (σ:Finset E) (τ:Finset F) :(σ.image (cP E F)∪τ.image (cZ E F)) \ σ.image (cP E F) = τ.image (cZ E F):=Finset.union_sdiff_cancel_left (f7 σ τ)
include hσ hτ in
lemma l7 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {a b:ℕ} (LQ:σ.card= a+2) (LV:τ.card= b+2) :
  cO (a+ b+1) (dG (aV σ hσ) (aV τ hτ)).space:=by
 have oq:σ.Nonempty:=Finset.card_pos.mp (by omega)
 have zX:τ.Nonempty:=Finset.card_pos.mp (by omega)
 rw [pH hσ hτ oq zX]
 have hcard:(σ.image (cP E F)∪τ.image (cZ E F)).card= a+ b+1+3:=by
  rw [lD]
  omega
 have hne:σ.image (cP E F)≠σ.image (cP E F)∪τ.image (cZ E F):=by
  intro h
  obtain ⟨w,hw⟩:=zX
  have hmem:cZ E F w∈σ.image (cP E F)∪τ.image (cZ E F):=
   Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  rw [←h] at hmem
  obtain ⟨v,-,hv⟩:=Finset.mem_image.mp hmem
  exact l5 v w hv
 have h:=oF (gY hσ
   hτ)
  hcard Finset.subset_union_left (oq.image _) hne
 rwa [xW] at h
include hσ hτ in
lemma nL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {a b:ℕ} (LQ:σ.card= a+2) (LV:τ.card= b+1) :
  c9 (a+ b+1) (dG (aV σ hσ) (cW τ hτ)).space:=by
 have oq:σ.Nonempty:=Finset.card_pos.mp (by omega)
 have zX:τ.Nonempty:=Finset.card_pos.mp (by omega)
 rw [p7 hσ hτ oq];refine nI _ ?_ Finset.subset_union_left (oq.image _) ?_
 ·rw [lD];omega
 ·intro h;obtain ⟨w,hw⟩:=zX;have hmem:cZ E F w∈σ.image (cP E F)∪τ.image (cZ E F):=Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw);rw [←h] at hmem;obtain ⟨v,-,hv⟩:=Finset.mem_image.mp hmem;exact l5 v w hv
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E E' F F':Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup F'] [NormedSpace ℝ F']
noncomputable def iJ (φ:E→ E') (ψ:F→ F') (z:E× F×ℝ):E'× F'×ℝ:=
 if nP E F z=0 then cP E' F' (φ (x9 E F z))
 else cZ E' F' (ψ (yA E F z))
omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
lemma p8 (φ:E→ E') (ψ:F→ F') (v:E) :
  iJ φ ψ (cP E F v)= cP E' F' (φ v):=by rw [iJ,ite_eq_left (kJ v),oY]
omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
lemma p9 (φ:E→ E') (ψ:F→ F') (w:F) :
  iJ φ ψ (cZ E F w)= cZ E' F' (ψ w):=by rw [iJ,ite_eq_right (by rw [kL]; exact one_ne_zero),oZ]
omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
lemma Bv [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F'] (φ:E→ E') (ψ:F→ F') (σ:Finset E) (τ:Finset F) :(σ.image (cP E F)∪τ.image (cZ E F)).image (iJ φ ψ) =
   (σ.image φ).image (cP E' F')∪(τ.image ψ).image (cZ E' F'):=by
 have hfst:(σ.image (cP E F)).image (iJ φ ψ) =
   (σ.image φ).image (cP E' F'):=by rw [Finset.image_image,Finset.image_image];exact Finset.image_congr fun v _=>p8 φ ψ v
 have hsnd:(τ.image (cZ E F)).image (iJ φ ψ) =
   (τ.image ψ).image (cZ E' F'):=by rw [Finset.image_image,Finset.image_image];exact Finset.image_congr fun w _=>p9 φ ψ w
 rw [Finset.image_union,hfst,hsnd]
lemma mD [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F'] {K₁:Geometry.SimplicialComplex ℝ E} {K₂:Geometry.SimplicialComplex ℝ E'} {L₁:Geometry.SimplicialComplex ℝ F} {L₂:Geometry.SimplicialComplex ℝ F'} {φ:E→ E'} {ψ:F→ F'} (hφ:∀ s∈ K₁.faces,s.image φ∈ K₂.faces) (hψ:∀ t∈ L₁.faces,t.image ψ∈ L₂.faces) {s:Finset (E× F×ℝ)} (hs:s∈(dG K₁ L₁).faces) :
  s.image (iJ φ ψ)∈(dG K₂ L₂).faces:=by
 obtain ⟨σ,τ,hσ,hτ,hne,rfl⟩:=hs;rw [Bv];refine eO K₂ L₂ ?_ ?_ ?_
 ·rcases hσ with rfl | hσ
  ·exact Or.inl (Finset.image_empty φ)
  ·exact Or.inr (hφ σ hσ)
 ·rcases hτ with rfl | hτ
  ·exact Or.inl (Finset.image_empty ψ)
  ·exact Or.inr (hψ τ hτ)
 ·rcases hne with hne | hne
  ·exact Or.inl (hne.image φ)
  ·exact Or.inr (hne.image ψ)
lemma qz [DecidableEq E] [DecidableEq F] {K₁:Geometry.SimplicialComplex ℝ E} {L₁:Geometry.SimplicialComplex ℝ F} {φ:E→ E'} {φ':E'→ E} {ψ:F→ F'} {ψ':F'→ F} (hφ:∀ s∈ K₁.faces,∀ v∈ s,φ' (φ v)= v) (hψ:∀ t∈ L₁.faces,∀ w∈ t,ψ' (ψ w)= w) {s:Finset (E× F×ℝ)} (hs:s∈(dG K₁ L₁).faces) {z:E× F×ℝ} (hz:z∈ s) :
  iJ φ' ψ' (iJ φ ψ z)= z:=by
 obtain ⟨σ,τ,hσ,hτ,-,rfl⟩:=hs;rcases Finset.mem_union.mp hz with h | h
 ·obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
  have J6:σ∈ K₁.faces:=by
   rcases hσ with rfl | hσ
   ·exact absurd hv (Finset.notMem_empty v)
   ·exact hσ
  rw [p8,p8,hφ σ J6 v hv]
 ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
  have Ka:τ∈ L₁.faces:=by
   rcases hτ with rfl | hτ
   ·exact absurd hw (Finset.notMem_empty w)
   ·exact hτ
  rw [p9,p9,hψ τ Ka w hw]
lemma iF.dG [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F'] {K₁:Geometry.SimplicialComplex ℝ E} {K₂:Geometry.SimplicialComplex ℝ E'} {L₁:Geometry.SimplicialComplex ℝ F} {L₂:Geometry.SimplicialComplex ℝ F'} {φ:E→ E'} {φ':E'→ E} {ψ:F→ F'} {ψ':F'→ F} (h₁:iF K₁ K₂ φ φ') (h₂:iF L₁ L₂ ψ ψ') :iF (dG K₁ L₁) (dG K₂ L₂) (iJ φ ψ)
   (iJ φ' ψ') where
 wQ _ hs:=mD h₁.wQ h₂.wQ hs
 image₂ _ ht:=mD h₁.image₂ h₂.image₂ ht
 left _ hs _ hz:=qz h₁.left h₂.left hs hz
 right _ ht _ hu:=qz h₁.right h₂.right ht hu
lemma bR.Cj [DecidableEq E] [DecidableEq F] {K:Geometry.SimplicialComplex ℝ E} {L' L:Geometry.SimplicialComplex ℝ F}
  (h:bR L' L):bR (dG K L') (dG K L):=by
 refine ⟨by rw [pJ,pJ,h.gI],?_⟩
 rintro t ⟨σ,τ',hσ,hτ',hne,rfl⟩;rcases hτ' with rfl | hτ'
 ·exact ⟨_,eO K L hσ (Or.inl rfl) hne,subset_rfl⟩
 obtain ⟨τ,hτ,hsub⟩:=h.fG hτ';refine ⟨σ.image (cP E F)∪τ.image (cZ E F),eO K L hσ (Or.inr hτ) (Or.inr (L.nonempty_of_mem_faces hτ)),?_⟩;refine convexHull_min ?_ (convex_convexHull ℝ _);intro u hu;rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h' | h'
 ·exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ h'))
 ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h'
  exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
   (pZ (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))))
lemma bR.dG [DecidableEq E] [DecidableEq F] {K' K:Geometry.SimplicialComplex ℝ E} {L' L:Geometry.SimplicialComplex ℝ F} (hK:bR K' K) (hL:bR L' L) :bR (dG K' L') (dG K L):=(bR.Cz K L' hK).trans (bR.Cj hL)
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E E' F F':Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup F'] [NormedSpace ℝ F']
lemma mJ [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F'] {K₁:Geometry.SimplicialComplex ℝ E} [Finite K₁.faces] {K₂:Geometry.SimplicialComplex ℝ E'} [Finite K₂.faces] {L₁:Geometry.SimplicialComplex ℝ F} [Finite L₁.faces] {L₂:Geometry.SimplicialComplex ℝ F'} [Finite L₂.faces] {f:E→ E'} (hf:aF f K₁.space K₂.space) {g:F→ F'} (hg:aF g L₁.space L₂.space) :∃ h:E× F×ℝ→ E'× F'×ℝ,
   aF h (dG K₁ L₁).space (dG K₂ L₂).space:=by obtain ⟨K₁',K₂',_,LW,LX,LY,LZ,Nt,-⟩:=gQ K₁ K₂ hf;obtain ⟨L₁',L₂',_,L6,L7,L9,Mb,Nu,-⟩:=gQ L₁ L₂ hg;have Q7:Finite K₁'.faces:=LX.to_subtype;have hK₂':Finite K₂'.faces:=LZ.to_subtype;have hL₁':Finite L₁'.faces:=L7.to_subtype;have hL₂':Finite L₂'.faces:=Mb.to_subtype;have hJ₁:Finite (dG K₁' L₁').faces:=(ow K₁' L₁').to_subtype;have hJ₂:Finite (dG K₂' L₂').faces:=(ow K₂' L₂').to_subtype;refine ⟨cE (dG K₁' L₁') (iJ f g),?_⟩;rw [←(LW.dG L6).gI,←(LY.dG L9).gI];exact (Nt.dG Nu).lH
lemma vI (b:ℕ) :∃ (T:Finset (Fin (b+2)→ℝ)) (hT:AffineIndependent ℝ ((↑):T→(Fin (b+2)→ℝ))),
   T.card= b+1∧ c9 b (cW T hT).space:=by
 obtain ⟨v,hv⟩:(bF b).Nonempty:=
  Finset.card_pos.mp (by rw [gT]; omega)
 have hcard:((bF b).erase v).card= b+1:=by
  rw [Finset.card_erase_of_mem hv,gT]
  omega
 have hne:((bF b).erase v).Nonempty:=Finset.card_pos.mp (by rw [hcard]; omega)
 have hindep:AffineIndependent ℝ ((↑):((bF b).erase v)→(Fin (b+2)→ℝ)):=
  cI (aP b) (Finset.erase_subset v _)
 refine ⟨(bF b).erase v,hindep,hcard,?_⟩
 rw [i6 _ _ hne]
 exact jG _ hindep hcard
lemma g3 [FiniteDimensional ℝ E] {n:ℕ} {P:Set E} (h:cO n P) :∃ f:(Fin (n+2)→ℝ)→ E,aF f
   (aV (bF n) (aP n)).space P:=by obtain ⟨f,hf⟩:=h;obtain ⟨g,hg⟩:=iW n;exact ⟨f∘ Function.invFunOn g (bZ (n+1)),hg.symm.trans hf⟩
lemma qV [FiniteDimensional ℝ E] {n:ℕ} {P:Set E} (h:c9 n P) :∃ (T:Finset (Fin (n+2)→ℝ)) (hT:AffineIndependent ℝ ((↑):T→(Fin (n+2)→ℝ))) (f:(Fin (n+2)→ℝ)→ E),T.card= n+1 ∧
    aF f (cW T hT).space P:=by obtain ⟨T,hT,hcard,hball⟩:=vI n;obtain ⟨f,hf⟩:=h;obtain ⟨g,hg⟩:=hball;exact ⟨T,hT,f∘ Function.invFunOn g (Convexity.StdSimplex.aZ ℝ (Fin (n+1))),hcard,hg.symm.trans hf⟩
lemma rP [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {K:Geometry.SimplicialComplex ℝ E} [Finite K.faces] {L:Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b:ℕ} (hK:cO a K.space)
  (hL:cO b L.space):cO (a+ b+1) (dG K L).space:=by obtain ⟨f,hf⟩:=g3 hK;obtain ⟨g,hg⟩:=g3 hL;have DZ:Finite (aV (bF a) (aP a)).faces:=(dL _ _).to_subtype;have Kd:Finite (aV (bF b) (aP b)).faces:=(dL _ _).to_subtype;obtain ⟨h,hh⟩:=mJ hf hg;exact (l7 (aP a) (aP b) (gT a) (gT b)).dH hh
lemma oI [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {K:Geometry.SimplicialComplex ℝ E} [Finite K.faces] {L:Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b:ℕ} (hK:cO a K.space)
  (hL:c9 b L.space):c9 (a+ b+1) (dG K L).space:=by obtain ⟨f,hf⟩:=g3 hK;obtain ⟨T,hT,g,hTcard,hg⟩:=qV hL;have DZ:Finite (aV (bF a) (aP a)).faces:=(dL _ _).to_subtype;have Kd:Finite (cW T hT).faces:=(jC T hT).to_subtype;obtain ⟨h,hh⟩:=mJ hf hg;exact (nL (aP a) hT (gT a) hTcard).dH hh
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def g4 [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) (t:Finset E) :
  Geometry.SimplicialComplex ℝ E where
 faces:={s | s∈ K.faces∧ s∪ t∈ K.faces∧¬ t⊆ s}
 isRelLowerSet_faces:=by
  rintro s ⟨hs,hst,hts⟩;refine ⟨K.nonempty_of_mem_faces hs,fun u hus hu=>⟨K.down_closed hs hus hu,?_,?_⟩⟩
  ·exact K.down_closed hst (Finset.union_subset_union_left hus)
    (hu.mono Finset.subset_union_left)
  ·exact fun h=>hts (h.trans hus)
 indep hs:=K.indep hs.1
 inter_subset_convexHull hs hu:=K.inter_subset_convexHull hs.1 hu.1
lemma m5 [DecidableEq E] {K:Geometry.SimplicialComplex ℝ E} {t s:Finset E} :s∈(g4 K t).faces↔ s∈ K.faces∧ s∪ t∈ K.faces∧¬ t⊆ s:=Iff.rfl
lemma xZ [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E)
  (t:Finset E):(g4 K t).faces⊆ K.faces:=fun _ hs=>hs.1
lemma x7 [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (t:Finset E):(g4 K t).faces.Finite:=(Set.toFinite K.faces).subset (xZ K t)
lemma o7 [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) {t:Finset E} {x:E} (hx:x∈ bU t) {x₁ x₂:E} (h₁:x₁∈(g4 K t).space) (h₂:x₂∈(g4 K t).space) {r:ℝ}
  (hr0:0 < r) (hr1:r < 1) (hx₂:x₂= x+ r • (x₁ - x)):False:=by
 obtain ⟨s₁,hs₁,O5⟩:=(g4 K t).mem_space_iff.mp h₁
 obtain ⟨s₂,hs₂,O6⟩:=(g4 K t).mem_space_iff.mp h₂
 have hTK:s₁∪ t∈ K.faces:=hs₁.2.1
 have hTi:AffineIndependent ℝ ((↑):(s₁∪ t:Finset E)→ E):=K.indep hTK
 have hxT:x∈ convexHull ℝ ((s₁∪ t:Finset E):Set E):=
  convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
   (aW _ hx)
 have Jx:x₁∈ convexHull ℝ ((s₁∪ t:Finset E):Set E):=
  convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) O5
 have O7:x₂∈ convexHull ℝ ((s₁∪ t:Finset E):Set E):=by
  rw [hx₂,dS]
  exact (convex_convexHull ℝ _) hxT Jx (by linarith) hr0.le (by ring)
 obtain ⟨v,hvt,O8⟩:=Finset.not_subset.mp hs₂.2.2
 have vE:v∈ s₁∪ t:=Finset.mem_union_right _ hvt
 have s8:=wX hTi hxT Jx (by linarith:(0:ℝ)≤1 - r) hr0.le (by ring) v vE
 rw [←dS,←hx₂] at s8
 have hpos:0 < weights (s₁∪ t) x v:=
  f6 hTi Finset.subset_union_right hx hvt
 have hnn:0≤ weights (s₁∪ t) x₁ v:=weights_nonneg Jx vE
 have hinter:x₂∈ convexHull ℝ ((s₂∩(s₁∪ t):Finset E):Set E):=by
  rw [Finset.coe_inter]
  exact K.inter_subset_convexHull hs₂.1 hTK ⟨O6,O7⟩
 have hzero:weights (s₁∪ t) x₂ v=0:=
  bT hTi Finset.inter_subset_right hinter vE fun h=>
   O8 (Finset.mem_inter.mp h).1
 rw [hzero] at s8
 nlinarith [mul_pos (by linarith:(0:ℝ) < 1 - r) hpos,mul_nonneg hr0.le hnn]
lemma zE [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) {t:Finset E} (ht:t∈ K.faces) {x:E} (hx:x∈ bU t) :
  dD x (g4 K t) where
 g9:=by intro hmem;obtain ⟨s,hs,hxs⟩:=(g4 K t).mem_space_iff.mp hmem;exact hs.2.2 (bY K ht hs.1 hx hxs)
 indep s hs:=by
  have h:AffineIndependent ℝ ((↑):((insert x s:Finset E):Set E)→ E):=
   lB (K.indep hs.2.1) Finset.subset_union_right hx
    Finset.subset_union_left hs.2.2
  rwa [Finset.coe_insert] at h
 radial:=by
  intro x₁ h₁ x₂ h₂ r hr hx₂;rcases lt_trichotomy r 1 with h | h | h
  ·exact (o7 K hx h₁ h₂ hr h hx₂).elim
  ·rw [hx₂,h,one_smul,add_sub_cancel]
  ·have hinv:x₁= x+ r⁻¹ • (x₂ - x):=by rw [hx₂,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,add_sub_cancel]
   exact (o7 K hx h₂ h₁ (inv_pos.mpr hr) (inv_lt_one_of_one_lt₀ h) hinv).elim
lemma g6 [FiniteDimensional ℝ E] [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {t:Finset E} (ht:t∈ K.faces) {x:E} (hx:x∈ bU t) {K':Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (hK':bR K' K) (hx':{x}∈ K'.faces) :∃ f:E→ E,aF f (SimplicialComplex.aO K' {x}).space
   (g4 K t).space:=by
 have:Finite (g4 K t).faces:=(x7 K t).to_subtype
 refine gX K' hx' (g4 K t)
  (zE K ht hx) ?_ ?_
 ·intro y hy hyx;obtain ⟨s,⟨hs,hxs⟩,hys⟩:=mem_iUnion₂.mp (sK hK' x hy);have hts:t⊆ s:=bY K ht hs hx hxs;obtain ⟨w,hwt,hyw⟩:=e4 (K.indep hs) hts hx hys
  have hne:(s.erase w).Nonempty:=by
   rcases (s.erase w).eq_empty_or_nonempty with h | h
   ·rw [h,Finset.insert_empty,Finset.coe_singleton,convexHull_singleton,
     Set.mem_singleton_iff] at hyw
    exact absurd hyw hyx
   ·exact h
  have hunion:s.erase w∪ t= s:=by
   refine Finset.Subset.antisymm (Finset.union_subset (Finset.erase_subset w s) hts)
    fun u hu=>?_
   by_cases huw:u= w
   ·refine Finset.mem_union_right _ ?_;rw [huw];exact hwt
   ·exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huw,hu⟩)
  refine ⟨s.erase w,m5.mpr ⟨K.down_closed hs (Finset.erase_subset w s) hne,?_,?_⟩,hyw⟩
  ·rw [hunion];exact hs
  ·exact fun h=>Finset.notMem_erase w s (h hwt)
 ·intro y hy r hr0 hr1;obtain ⟨s,hs,hys⟩:=(g4 K t).mem_space_iff.mp hy;rw [hK'.gI,dS]
  refine K.convexHull_subset_space hs.2.1 ((convex_convexHull ℝ _) ?_ ?_ (by linarith) hr0.le
   (by ring))
  ·exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
    (aW _ hx)
  ·exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hys
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma oG {x v:E} (hx:x∈ bU {v}):x= v:=by obtain ⟨w,-,hw1,hwx⟩:=hx;rw [Finset.sum_singleton] at hw1 hwx;rw [←hwx,hw1,one_smul]
variable [DecidableEq E] (K:Geometry.SimplicialComplex ℝ E) {t:Finset E} (ht:t∈ K.faces)
include ht
omit [DecidableEq E] in
lemma kR :
  (aV t (K.indep ht)).faces⊆ K.faces:=fun _ hs=>K.down_closed ht hs.1 hs.2.1
lemma jK :∀ s∈(aV t (K.indep ht)).faces,
   ∀ u∈(SimplicialComplex.aO K t).faces,s∪ u∈ K.faces:=by
 intro s hs u hu
 exact K.down_closed hu.2.2 (Finset.union_subset_union hs.1 subset_rfl)
  (hs.2.1.mono Finset.subset_union_left)
omit ht in
lemma m6 {hT:AffineIndependent ℝ ((↑):t→ E)} :∀ s∈(aV t hT).faces,∀ u∈(SimplicialComplex.aO K t).faces,Disjoint s u:=fun _ hs _ hu=>hu.2.1.mono_left hs.1
lemma v9 :g4 K t= vH K (aV t (K.indep ht)) (SimplicialComplex.aO K t) (kR K ht) (qK K t)
   (jK K ht):=by
 ext u;rw [m5,w7];constructor
 ·rintro ⟨hu,hut,htu⟩;refine ⟨u∩ t,u \ t,?_,?_,?_,?_⟩
  ·rcases (u∩ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·refine Or.inr ⟨Finset.inter_subset_right,h,fun heq=>htu ?_⟩
    rw [←heq];exact Finset.inter_subset_left
  ·rcases (u \ t).eq_empty_or_nonempty with h | h
   ·exact Or.inl h
   ·refine Or.inr ⟨h,Finset.disjoint_sdiff,?_⟩;rw [Finset.union_sdiff_self_eq_union,Finset.union_comm];exact hut
  ·obtain ⟨w,hw⟩:=K.nonempty_of_mem_faces hu;by_cases hwt:w∈ t
   ·exact Or.inl ⟨w,Finset.mem_inter.mpr ⟨hw,hwt⟩⟩
   ·exact Or.inr ⟨w,Finset.mem_sdiff.mpr ⟨hw,hwt⟩⟩
  ·rw [Finset.union_comm,Finset.sdiff_union_inter]
 ·rintro ⟨s,r,hs,hr,hne,rfl⟩
  have hst:s⊆ t:=by
   rcases hs with rfl | hs
   ·exact Finset.empty_subset t
   ·exact hs.1
  have htr:t∪ r∈ K.faces:=by
   rcases hr with rfl | hr
   ·rwa [Finset.union_empty]
   ·exact hr.2.2
  have hsub:s∪ r⊆ t∪ r:=Finset.union_subset_union hst subset_rfl;refine ⟨K.down_closed htr hsub ?_,?_,?_⟩
  ·rcases hne with h | h
   ·exact h.mono Finset.subset_union_left
   ·exact h.mono Finset.subset_union_right
  ·have heq:s∪ r∪ t= t∪ r:=by
    ext w;simp only [Finset.mem_union];constructor
    ·rintro ((h | h) | h)
     ·exact Or.inl (hst h)
     ·exact Or.inr h
     ·exact Or.inl h
    ·rintro (h | h)
     ·exact Or.inr h
     ·exact Or.inl (Or.inr h)
   rwa [heq]
  ·intro O9
   have hts:t⊆ s:=by
    intro w hw;rcases Finset.mem_union.mp (O9 hw) with h | h
    ·exact h
    ·exfalso;rcases hr with rfl | hr
     ·exact Finset.notMem_empty w h
     ·exact Finset.disjoint_left.mp hr.2.1 hw h
   rcases hs with rfl | hs
   ·exact (K.nonempty_of_mem_faces ht).ne_empty (Finset.subset_empty.mp hts)
   ·exact hs.2.2 (Finset.Subset.antisymm hs.1 hts)
lemma l8 [FiniteDimensional ℝ E] [Finite K.faces] :∃ f:E→ E× E×ℝ,aF f (g4 K t).space (dG (aV t (K.indep ht))
    (SimplicialComplex.aO K t)).space:=by
 have DZ:=(dL t (K.indep ht)).to_subtype
 have hfin:=(xT K _ _ (kR K ht)
  (qK K t) (jK K ht)).to_subtype
 have Nj:=(ow (aV t (K.indep ht))
  (SimplicialComplex.aO K t)).to_subtype
 rw [v9 K ht];exact ⟨_,(zW K _ _ _ _ _ (m6 K)).lH⟩
lemma oA [FiniteDimensional ℝ E] [Finite K.faces] {x:E} (hx:x∈ bU t) {K':Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (hK':bR K' K) (hx':{x}∈ K'.faces) {k b:ℕ} (hcard:t.card= k+1) (hball:c9 b (SimplicialComplex.aO K t).space) :
  c9 (k+ b) (SimplicialComplex.aO K' {x}).space:=by
 cases k with
 | zero=>obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp hcard;obtain rfl:=oG hx;rw [jg hK' ht,Nat.zero_add];exact hball
 | succ k=>
  obtain ⟨f,hf⟩:=g6 K ht hx hK' hx';obtain ⟨g,hg⟩:=l8 K ht;have DZ:=(dL t (K.indep ht)).to_subtype
  have qG:cO k (aV t (K.indep ht)).space:=by
   rw [eo t (K.indep ht) (by omega)]
   exact gP t (K.indep ht) hcard
  have h:=(oI qG hball).dH
   (hf.trans hg).symm
  rwa [show k+ b+1= k+1+ b by omega] at h
lemma m7 [FiniteDimensional ℝ E] [Finite K.faces] {x:E} (hx:x∈ bU t) {K':Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (hK':bR K' K) (hx':{x}∈ K'.faces) {k b:ℕ} (hcard:t.card= k+1) (qG:cO b (SimplicialComplex.aO K t).space) :
  cO (k+ b) (SimplicialComplex.aO K' {x}).space:=by
 cases k with
 | zero=>obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp hcard;obtain rfl:=oG hx;rw [iQ hK' ht,Nat.zero_add];exact qG
 | succ k=>
  obtain ⟨f,hf⟩:=g6 K ht hx hK' hx';obtain ⟨g,hg⟩:=l8 K ht;have DZ:=(dL t (K.indep ht)).to_subtype
  have Nv:cO k (aV t (K.indep ht)).space:=by
   rw [eo t (K.indep ht) (by omega)]
   exact gP t (K.indep ht) hcard
  have h:=(rP Nv qG).dH
   (hf.trans hg).symm
  rwa [show k+ b+1= k+1+ b by omega] at h
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Ball
variable [DecidableEq E]
lemma jI (n:ℕ) :(aV (bF n) (aP n)).space ⊆
   Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=by intro y hy;obtain ⟨s,hs,hys⟩:=(aV _ _).mem_space_iff.mp hy;rw [←g7];exact convexHull_mono (Finset.coe_subset.mpr hs.1) hys
lemma qP [Fact nF] (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n:ℕ} (hK:c9 (n+1) K.space) {t:Finset E} (ht:t∈ K.faces)
  (hcard:t.card= n+2):g4 K t= aV t (K.indep ht):=by
 ext s;rw [m5,dW];constructor
 ·rintro ⟨hs,hst,hts⟩;have hle:=vX K hK hst;have hsub:t= s∪ t:=Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  refine ⟨fun w hw=>?_,K.nonempty_of_mem_faces hs,fun h=>hts ?_⟩
  ·rw [hsub];exact Finset.mem_union_left t hw
  ·subst h;exact Finset.Subset.refl _
 ·rintro ⟨hst,hne,hst'⟩
  exact ⟨K.down_closed ht hst hne,by rwa [Finset.union_eq_right.mpr hst],
   fun h=>hst' (Finset.Subset.antisymm hst h)⟩
lemma e8 [Fact nF] {n:ℕ} (L:Geometry.SimplicialComplex ℝ E) [Finite L.faces] {f:(Fin (n+2)→ℝ)→ E} (hf:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) L.space) :(i7 (n+1) L).space =
   f '' (aV (bF n) (aP n)).space:=by
 classical
 have hL:c9 (n+1) L.space:=⟨f,hf⟩
 have Kd:Finite (aV (bF n) (aP n)).faces:=
  (dL _ _).to_subtype
 have B9:=jI n
 have hclosed:IsClosed
   (f '' (aV (bF n) (aP n)).space):=
  ((SimplicialComplex.y7 _).image_of_continuousOn (hf.2.1.continuousOn.mono B9)).isClosed
 have hpoint:∀ x∈ L.space,∀ (L':Geometry.SimplicialComplex ℝ E) [Finite L'.faces],
   bR L' L→{x}∈ L'.faces →
   (c9 n (SimplicialComplex.aO L' {x}).space ↔
    x∈ f '' (aV (bF n) (aP n)).space):=by
  intro x _ L' _ hL' hx'
  have hf':aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) L'.space:=by
   rwa [hL'.gI]
  exact gC L' hf' hx'
 apply Subset.antisymm
 ·intro y hy
  obtain ⟨s,⟨-,t,ht,hst,htn,hball⟩,hys⟩:=(i7 (n+1) L).mem_space_iff.mp hy
  have hsub:convexHull ℝ (t:Set E) ⊆
    f '' (aV (bF n) (aP n)).space:=by
   refine (rD (L.nonempty_of_mem_faces ht)).trans ?_
   rw [←hclosed.closure_eq]
   apply closure_mono
   intro x hx
   have hxL:x∈ L.space:=
    L.convexHull_subset_space ht (aW _ hx)
   obtain ⟨L',hL',rW,hx'⟩:=nD L hxL
   have:Finite L'.faces:=rW.to_subtype
   refine (hpoint x hxL L' hL' hx').mp ?_
   obtain ⟨k,hk⟩:∃ k,t.card= k+1:=
    ⟨t.card - 1,by have:=Finset.card_pos.mpr (L.nonempty_of_mem_faces ht); omega⟩
   have h:=oA L ht hx hL' hx' hk hball
   rwa [show k+(n+1 - t.card)= n by omega] at h
  exact hsub (convexHull_mono (Finset.coe_subset.mpr hst) hys)
 ·intro x hx
  have hxL:x∈ L.space:=by
   obtain ⟨y,hy,rfl⟩:=hx
   exact hf.1.mapsTo (B9 hy)
  obtain ⟨t,ht,hxt⟩:=j9 L hxL
  obtain ⟨L',hL',rW,hx'⟩:=nD L hxL
  have:Finite L'.faces:=rW.to_subtype
  have IU:c9 n (SimplicialComplex.aO L' {x}).space:=
   (hpoint x hxL L' hL' hx').mpr hx
  have P9:t.card≤ n+2:=vX L hL ht
  obtain ⟨k,hk⟩:∃ k,t.card= k+1:=
   ⟨t.card - 1,by have:=Finset.card_pos.mpr (L.nonempty_of_mem_faces ht); omega⟩
  have Ao:x∈ convexHull ℝ (t:Set E):=aW _ hxt
  by_cases hk':k≤ n
  ·rcases lZ L hL ht hk hk' with qG | hball
   ·exfalso
    have h:=m7 L ht hxt hL' hx' hk qG
    rw [show k+(n - k)= n by omega] at h
    exact IU.pO h
   ·refine (i7 (n+1) L).convexHull_subset_space
     (rE (n+1) L ht (by omega) ?_) Ao
    rwa [show n+1 - t.card= n - k by omega]
  ·exfalso
   have hcard:t.card= n+2:=by omega
   obtain ⟨g,hg⟩:=g6 L ht hxt hL' hx'
   rw [qP L hL ht hcard,
    eo t (L.indep ht) (by omega)] at hg
   exact IU.pO
    ((gP t (L.indep ht) hcard).dH hg.symm)
end Ball
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma qJ [DecidableEq E] {T:Finset E} (hT:AffineIndependent ℝ ((↑):T→ E)) {v:E} (hv:v∈ T) {x:E} (hx:x∈ convexHull ℝ (T:Set E)) :
  x∈ convexHull ℝ ((T.erase v:Finset E):Set E)↔ weights T x v=0:=by
 constructor
 ·intro hxv
  exact bT hT (Finset.erase_subset v T) hxv hv
   (Finset.notMem_erase v T)
 ·intro hv0
  refine aR.mpr ⟨weights T x,
   fun w hw=>weights_nonneg hx (Finset.mem_of_mem_erase hw),?_,?_⟩
  ·have h:=d7 hx;rw [←Finset.add_sum_erase T _ hv,hv0,zero_add] at h;exact h
  ·have h:=c8 hx;rw [←Finset.add_sum_erase T _ hv,hv0,zero_smul,zero_add] at h;exact h
lemma vY {n:ℕ} {x:Fin (n+2)→ℝ} (hx:x∈ Convexity.StdSimplex.aZ ℝ (Fin (n+2))) (i:Fin (n+2)) :
  weights (bF n) x (Pi.single i (1:ℝ))= x i:=by
 classical
 have hx':x∈ convexHull ℝ ((bF n:Finset _):Set _):=by
  rwa [g7]
 have h:=congrFun (c8 hx') i
 rw [bF,Finset.sum_image (fun j _ k _ h=>qU n h)] at h
 simpa only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,bF,Finset.mem_univ,ite_true] using h
lemma nY (n:ℕ) :(aV (bF n) (aP n)).space =
   bZ (n+1):=by
 classical
 rw [eo _ _ (j6 n)]
 ext x
 constructor
 ·intro hx
  obtain ⟨v,hv,hxv⟩:=mem_iUnion₂.mp hx
  have hxT:=convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v (bF n))) hxv
  rw [g7] at hxT
  obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hv
  refine ⟨hxT,i,?_⟩
  rw [←vY hxT i]
  exact bT (aP n)
   (Finset.erase_subset _ _) hxv (Finset.mem_image_of_mem _ (Finset.mem_univ i))
   (Finset.notMem_erase _ _)
 ·rintro ⟨hx,i,hi⟩
  refine mem_iUnion₂.mpr ⟨Pi.single i (1:ℝ),Finset.mem_image_of_mem _ (Finset.mem_univ i),?_⟩
  apply (qJ (aP n)
   (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by rwa [g7])).mpr
  rwa [vY hx i]
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
open Classical in
lemma qd [Fact nF] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {n:ℕ} (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces] (L:Geometry.SimplicialComplex ℝ F) [Finite L.faces] (hK:c9 (n+1) K.space) (hL:c9 (n+1) L.space) {g:E→ F} (hg:aF g (i7 (n+1) K).space (i7 (n+1) L).space) :∃ G:E→ F,aF G K.space L.space∧ EqOn G g (i7 (n+1) K).space:=
    by
 obtain ⟨f₁,hf₁⟩:=hK
 obtain ⟨f₂,hf₂⟩:=hL
 let B:=aV (bF n) (aP n)
 have:Finite B.faces:=(dL _ _).to_subtype
 have B9:B.space⊆ Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=jI n
 have hBK:=e8 K hf₁
 have hBL:=e8 L hf₂
 have Mc:aF f₁ B.space (i7 (n+1) K).space:=by
  rw [hBK]
  exact hf₁.restrict (kH B) B9
 have Md:aF f₂ B.space (i7 (n+1) L).space:=by
  rw [hBL]
  exact hf₂.restrict (kH B) B9
 have hb:=(Mc.trans hg).trans Md.symm
 obtain ⟨H,hH,Fe,-,-⟩:=j3
  (r6 n) (r6 n) hb
 rw [tP] at hH
 refine ⟨_,(hf₁.symm.trans hH).trans hf₂,?_⟩
 intro x hx
 rw [hBK] at hx
 obtain ⟨z,hz,rfl⟩:=hx
 change f₂ (H (Function.invFunOn f₁ (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) (f₁ z)))= g (f₁ z)
 rw [hf₁.bijOn.invOn_invFunOn.1 (B9 hz),Fe hz]
 exact Md.bijOn.invOn_invFunOn.2 (hg.bijOn.mapsTo (Mc.bijOn.mapsTo hz))
end aD.Topology.aE
end
section
open Set
namespace aD.Topology.aE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma aF.mK {n:ℕ} {P:Set E} {f:(Fin (n+2)→ℝ)→ E} (hf:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) P) :
  cO n (f '' bZ (n+1)):=by
 classical
 let B:=aV (bF n) (aP n)
 let _:Finite B.faces:=(dL _ _).to_subtype
 have h:=(iW n).dH
  (hf.restrict (kH B) (jI n))
 rwa [nY] at h
lemma lQ [Fact nF] {n:ℕ} {P:Set E} {Q:Set F} {f:(Fin (n+2)→ℝ)→ E} {g:(Fin (n+2)→ℝ)→ F} (hf:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) P) (hg:aF g (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) Q) {b:E→ F} (hb:aF b (f '' bZ (n+1)) (g '' bZ (n+1))) :
  ∃ H:E→ F,aF H P Q∧ EqOn H b (f '' bZ (n+1)):=by
 classical
 have hP:c9 (n+1) P:=⟨f,hf⟩
 have hQ:c9 (n+1) Q:=⟨g,hg⟩
 obtain ⟨K,hKfin,hKP⟩:=hP.jU.n8
 obtain ⟨L,Gm,Ob⟩:=hQ.jU.n8
 let _:Finite K.faces:=hKfin.to_subtype
 let _:Finite L.faces:=Gm.to_subtype
 have hfK:aF f (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) K.space:=hKP.symm▸ hf
 have hgL:aF g (Convexity.StdSimplex.aZ ℝ (Fin (n+2))) L.space:=Ob.symm▸ hg
 have Bl:=e8 K hfK
 have Da:=e8 L hgL
 rw [nY] at Bl Da
 have Pd:aF b (i7 (n+1) K).space (i7 (n+1) L).space
   :=by
  rwa [Bl,Da]
 obtain ⟨H,hH,Fe⟩:=qd K L
  (⟨f,hfK⟩:c9 (n+1) K.space) (⟨g,hgL⟩:c9 (n+1) L.space) Pd
 rw [hKP,Ob] at hH
 rw [Bl] at Fe
 exact ⟨H,hH,Fe⟩
end aD.Topology.aE
end
section
open Set Topology
open scoped Manifold
namespace aD.Topology.aE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Zero
variable (K:Geometry.SimplicialComplex ℝ E) [Finite K.faces]
lemma tW (p:E):fq ({p}:Set E):=by
 have:Subsingleton {x // x∈({p}:Finset E)}:=
  ⟨fun a b=>Subtype.ext ((Finset.mem_singleton.mp a.2).trans
   (Finset.mem_singleton.mp b.2).symm)⟩
 have h:=dY ({p}:Finset E)
  (affineIndependent_of_subsingleton ℝ _)
 rwa [Finset.coe_singleton,convexHull_singleton] at h
end Zero
end aD.Topology.aE
end
section
open Set Topology
open scoped Manifold
namespace aD.Topology.aE
def oK (n m:ℕ) :(EuclideanSpace ℝ (Fin n)→ EuclideanSpace ℝ (Fin m))→ Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)→ Prop:=fun g t y=>aY g t y
variable {n m:ℕ}
lemma dK :
  (lP n).LocalInvariantProp (lP m) (oK n m) where
 is_local hu hx:=
  ⟨fun h=>aY.Cd h (hu.mem_nhds hx),
   fun h=>aY.qB h (hu.mem_nhds hx)⟩
 right_invariance':=by
  intro s x f e he hx hf
  have hsymm:aY e.symm e.target (e x):=
   (wO.mp he).2 (e x) (e.map_source hx)
  have hf':aY f s (e.symm (e x)):=by
   rw [e.left_inv hx]
   exact hf
  have hcomp:=hf'.comp hsymm
  rw [inter_comm] at hcomp
  exact hcomp.qB (e.open_target.mem_nhds (e.map_source hx))
 congr_of_forall:=by
  intro s x f g hfg _ hf
  exact aY.congr hf fun y hy=>(hfg y hy).symm
 left_invariance':=by
  intro s x f e' he' hs hx hf
  have he'':aY e' e'.source (f x):=
   (wO.mp he').1 (f x) hx
  have hcomp:=he''.comp hf
  rw [inter_eq_left.mpr hs] at hcomp
  exact hcomp
variable (n m) {M N:Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
 [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
def fO (f:M→ N) (s:Set M) (x:M):Prop:=ChartedSpace.LiftPropWithinAt (oK n m) f s x
def d9 (f:M→ N) (s:Set M):Prop:=ChartedSpace.LiftPropOn (oK n m) f s
variable {n m}
lemma l9 {f:M→ N} {s:Set M} {x:M} {e:OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he:e∈(lP n).maximalAtlas M) (hx:x∈ e.source) {e':OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))} (he':e'∈(lP m).maximalAtlas N) (hfx:f x∈ e'.source) :fO n m f s x ↔ ContinuousWithinAt f s x ∧ aY (e'∘ f∘ e.symm) (e.symm ⁻¹' s) (e x):=dK.liftPropWithinAt_indep_chart he hx he' hfx
universe u
end aD.Topology.aE
end
section
open Set Topology
open scoped Manifold
namespace aD.Topology.aE
variable {n m p:ℕ} {M N P:Type*}
 [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
 [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
 [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
lemma fO.f5 {f:EuclideanSpace ℝ (Fin n)→ N} {s t:Set (EuclideanSpace ℝ (Fin n))} {x:EuclideanSpace ℝ (Fin n)}
  (hf:fO n m f s x) (ht:dM t) (hts:t⊆ s):fO n m f t x:=by refine ⟨hf.continuousWithinAt.mono hts,?_⟩;have yF:=hf.prop;change aY ((chartAt (EuclideanSpace ℝ (Fin m)) (f x))∘ f) s x at yF;exact yF.f5 ht hts
lemma d9.f5 {f:EuclideanSpace ℝ (Fin n)→ N} {s t:Set (EuclideanSpace ℝ (Fin n))} (hf:d9 n m f s) (ht:dM t) (hts:t⊆ s):d9 n m f t:=fun x hx=>fO.f5 (hf x (hts hx)) ht hts
lemma qg {f:EuclideanSpace ℝ (Fin n)→ N} {s:Set (EuclideanSpace ℝ (Fin n))} (e:OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (he:e∈(lP m).maximalAtlas N) (hmap:MapsTo f s e.source) :
  d9 n m f s↔ bC (e∘ f) s:=by
 constructor
 ·intro hf x hx
  have hc:=(l9
   (StructureGroupoid.chart_mem_maximalAtlas (lP n) x) (mem_chart_source _ x) he (hmap hx)).mp (hf x hx)
  exact hc.2
 ·intro hf
  have hcont:ContinuousOn f s:=
   (e.continuousOn_symm.comp hf.continuousOn (fun x hx=>e.map_source (hmap hx))).congr
    (fun x hx=>(e.left_inv (hmap hx)).symm)
  intro x hx;apply (l9 (StructureGroupoid.chart_mem_maximalAtlas (lP n) x) (mem_chart_source _ x) he (hmap hx)).mpr;exact ⟨hcont x hx,hf x hx⟩
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
universe u
section Dw
variable {n:ℕ} {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
def b9 (n:ℕ) {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f:M→ N) (K:Set M):Prop:=
 d9 n n f K∧ InjOn f K ∧
  ∀ y∈ f '' K,∃ g:N→ M,fO n n g (f '' K) y∧ LeftInvOn g f K
variable {f:M→ N} {K:Set M}
lemma b9.wW (hf:b9 n f K):d9 n n f K:=hf.1
lemma b9.injOn (hf:b9 n f K):InjOn f K:=hf.2.1
lemma b9.continuousOn (hf:b9 n f K):ContinuousOn f K:=fun x hx=>(hf.wW x hx).continuousWithinAt
lemma b9.lO (hf:b9 n f K)
  {g:N→ M} (hg:LeftInvOn g f K):d9 n n g (f '' K):=by intro y hy;obtain ⟨g',hg',hleft⟩:=hf.2.2 y hy;apply dK.liftPropWithinAt_congr_of_mem hg' _ hy;rintro z ⟨x,hx,rfl⟩;exact (hg hx).trans (hleft hx).symm
lemma rS (f:M→ N):b9 n f ∅:=by
 refine ⟨fun _ hx=>False.elim hx,fun _ hx=>False.elim hx,?_⟩
 simp
end Dw
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
section KB
variable {n m p:ℕ} {M N P:Type*}
 [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
 [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
 [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
lemma fO.mono_of_mem_nhdsWithin {f:M→ N} {s t:Set M} {x:M} (hf:fO n m f s x) (hts:t⊆ s) (ht:t∈𝓝[s] x) :
  fO n m f t x:=by
 have h:=(dK (n:=n)
  (m:=m)).liftPropWithinAt_inter' (g:=f) ht
 rw [inter_eq_right.mpr hts] at h;exact h.mpr hf
end KB
section EW
variable {E:Type*}
end EW
section Ek
variable {E:Type*} [NormedAddCommGroup E]
end Ek
section Me
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end Me
section Manifold
variable {M₁ M₂:Type*} [TopologicalSpace M₁] [T2Space M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
end Manifold
section Witness
end Witness
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
section Composition
variable {n m p:ℕ} {M N P:Type*}
 [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
 [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
 [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
lemma fO.comp {f:M→ N} {g:N→ P} {s:Set M} {t:Set N} {x:M} (hg:fO m p g t (f x)) (hf:fO n m f s x) (hst:MapsTo f s t) :
  fO n p (g∘ f) s x:=by
 let e:=chartAt (EuclideanSpace ℝ (Fin n)) x
 let e':=chartAt (EuclideanSpace ℝ (Fin m)) (f x)
 let e'':=chartAt (EuclideanSpace ℝ (Fin p)) (g (f x))
 have hx:x∈ e.source:=mem_chart_source _ _
 have hfx:f x∈ e'.source:=mem_chart_source _ _
 have hpre:f ⁻¹' e'.source∈𝓝[s] x:=
  hf.continuousWithinAt.preimage_mem_nhdsWithin (e'.open_source.mem_nhds hfx)
 refine (dK.liftPropWithinAt_inter' hpre).mp ?_
 have hsub:s∩ f ⁻¹' e'.source⊆ s:=inter_subset_left
 have hnb:s∩ f ⁻¹' e'.source∈𝓝[s] x:=Filter.inter_mem self_mem_nhdsWithin hpre
 have hf':fO n m f (s∩ f ⁻¹' e'.source) x:=hf.mono_of_mem_nhdsWithin hsub hnb
 refine ⟨hg.continuousWithinAt.comp hf'.continuousWithinAt (hst.mono_left hsub),?_⟩
 have Fh:aY (e''∘ g∘ e'.symm) (e'.symm ⁻¹' t) (e' (f x)):=
  hg.prop
 have hpoint:(e'∘ f∘ e.symm) (e x)= e' (f x):=by
  change e' (f (e.symm (e x)))= e' (f x)
  rw [e.left_inv hx]
 rw [←hpoint] at Fh
 have hcomp:=Fh.comp hf'.prop
 have hset:e.symm ⁻¹' (s∩ f ⁻¹' e'.source) ∩
   (e'∘ f∘ e.symm) ⁻¹' (e'.symm ⁻¹' t)= e.symm ⁻¹' (s∩ f ⁻¹' e'.source):=by
  refine inter_eq_left.mpr fun z hz=>?_
  change e'.symm (e' (f (e.symm z)))∈ t
  rw [e'.left_inv hz.2]
  exact hst hz.1
 rw [hset] at hcomp
 refine dK.congr_nhdsWithin ?_ ?_ hcomp
 ·filter_upwards [self_mem_nhdsWithin] with z hz
  change e'' (g (e'.symm (e' (f (e.symm z)))))= e'' (g (f (e.symm z)))
  rw [e'.left_inv hz.2]
 ·change e'' (g (e'.symm (e' (f (e.symm (e x))))))= e'' (g (f (e.symm (e x))))
  rw [e.left_inv hx,e'.left_inv hfx]
lemma d9.comp_of_mapsTo {f:M→ N} {g:N→ P} {s:Set M} {t:Set N} (hg:d9 m p g t) (hf:d9 n m f s) (hst:MapsTo f s t):d9 n p (g∘ f) s:=fun x hx=>fO.comp (hg (f x) (hst hx)) (hf x hx) hst
end Composition
section Glue
variable {X Y:Type*}
end Glue
section Mh
variable {n:ℕ} {M₁ M₂:Type*} [TopologicalSpace M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [MetricSpace M₂]
end Mh
section Witness
variable {M₁ M₂:Type*} [TopologicalSpace M₁] [T2Space M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
end Witness
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
section Union
variable {n m:ℕ} {M N:Type*} [TopologicalSpace M]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
 [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
lemma fO.union {f:M→ N} {s t:Set M} {x:M} (hs:fO n m f s x) (ht:fO n m f t x) :
  fO n m f (s∪ t) x:=by refine ⟨hs.1.union ht.1,?_⟩;rw [preimage_union];exact aY.union hs.2 ht.2
lemma d9.congr {f g:M→ N} {s:Set M} (hf:d9 n m f s) (hg:EqOn g f s) :
  d9 n m g s:=fun x hx=>dK.liftPropWithinAt_congr_of_mem (hf x hx) hg hx
lemma d9.union_of_isClosed {f:M→ N} {s t:Set M} (hs:d9 n m f s)
  (ht:d9 n m f t) (hsc:IsClosed s) (htc:IsClosed t):d9 n m f (s∪ t):=by
 intro x hx;by_cases hxs:x∈ s
 ·by_cases hxt:x∈ t
  ·exact fO.union (hs x hxs) (ht x hxt)
  ·have hset:(fun y=>y∈ s) =ᶠ[𝓝 x] (fun y=>y∈ s∪ t):=by filter_upwards [htc.isOpen_compl.mem_nhds hxt] with y hy;apply propext;exact ⟨Or.inl,fun h=>h.resolve_right hy⟩
   exact (dK.liftPropWithinAt_congr_set hset).mp
    (hs x hxs)
 ·have hxt:x∈ t:=hx.resolve_left hxs;have hset:(fun y=>y∈ t) =ᶠ[𝓝 x] (fun y=>y∈ s∪ t):=by filter_upwards [hsc.isOpen_compl.mem_nhds hxs] with y hy;apply propext;exact ⟨Or.inr,fun h=>h.resolve_left hy⟩
  exact (dK.liftPropWithinAt_congr_set hset).mp
   (ht x hxt)
lemma d9.Bm {ι:Type*} {f:M→ N} {s:Set M} {S:ι→ Set M} (hs:d9 n m f s) (hsc:IsClosed s) (hS:∀ i,d9 n m f (S i))
  (hSc:∀ i,IsClosed (S i)) (u:Finset ι):d9 n m f (s∪⋃ i∈ u,S i):=by
 classical
 induction u using Finset.induction_on with
 | empty=>simpa using hs
 | @insert i u hi ih=>
   have hun:=d9.union_of_isClosed ih (hS i)
    (hsc.union (isClosed_biUnion_finset fun j _=>hSc j)) (hSc i)
   simpa [Finset.set_biUnion_insert,union_assoc,union_left_comm,union_comm] using hun
lemma mo {ι:Type*} {f:M→ N} {s:Set M} {S:ι→ Set M} (hs:d9 n m f s) (hsc:IsClosed s) (hS:∀ i,d9 n m f (S i)) (hSc:∀ i,IsClosed (S i))
  (hloc:∀ x∈ s∪⋃ i,S i,∃ U∈𝓝 x,{i | (S i∩ U).Nonempty}.Finite) :
  d9 n m f (s∪⋃ i,S i):=by
 classical
 intro x hx
 obtain ⟨U,hU,hfin⟩:=hloc x hx
 have hxu:x∈ s∪⋃ i∈ hfin.toFinset,S i:=by
  rcases hx with hxs | hxS
  ·exact Or.inl hxs
  ·obtain ⟨i,hxi⟩:=mem_iUnion.mp hxS
   exact Or.inr (mem_iUnion₂.mpr ⟨i,hfin.mem_toFinset.mpr ⟨x,hxi,mem_of_mem_nhds hU⟩,hxi⟩)
 have hbase:=d9.Bm hs hsc hS hSc hfin.toFinset x hxu
 have hset:(fun z=>z∈ s∪⋃ i∈ hfin.toFinset,S i) =ᶠ[𝓝 x]
   (fun z=>z∈ s∪⋃ i,S i):=by
  filter_upwards [hU] with z hz
  apply propext
  constructor
  ·rintro (h | h)
   ·exact Or.inl h
   ·obtain ⟨i,-,hzi⟩:=mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,hzi⟩)
  ·rintro (h | h)
   ·exact Or.inl h
   ·obtain ⟨i,hzi⟩:=mem_iUnion.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hfin.mem_toFinset.mpr ⟨z,hzi,hz⟩,hzi⟩)
 exact (dK.liftPropWithinAt_congr_set hset).mp hbase
end Union
section Pasting
variable {n:ℕ} {M N:Type*} [TopologicalSpace M]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
 [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
open Classical in
lemma lU {ι:Type*} {A:Set M} {B:Set N} {S:ι→ Set M} {T:ι→ Set N} {F₀:M→ N} {f:ι→ M→ N} (hA:IsClosed A) (hB:IsClosed B) (hSc:∀ i,IsClosed (S i)) (hTc:∀ i,IsClosed (T i)) (hF:b9 n F₀ A) (Gp:F₀ '' A= B) (hf:∀ i,b9 n (f i) (S i)) (hfim:∀ i,f i '' S i= T i) (hbase:∀ i,EqOn F₀ (f i) (A∩ S i)) (I7:∀ i,F₀ '' (A∩ S i)= B∩ T i) (Dk:∀ i j,EqOn (f i) (f j) (S i∩ S j)) (Gq:∀ i j,f i '' (S i∩ S j)= T i∩ T j)
  (El:∀ x∈ A∪⋃ i,S i,∃ U∈𝓝 x,{i | (S i∩ U).Nonempty}.Finite)
  (Eo:∀ y∈ B∪⋃ i,T i,∃ V∈𝓝 y,{i | (T i∩ V).Nonempty}.Finite) :
  ∃ G:M→ N,b9 n G (A∪⋃ i,S i)∧ EqOn G F₀ A ∧
   (∀ i,EqOn G (f i) (S i))∧ G '' (A∪⋃ i,S i)= B∪⋃ i,T i:=by
 have Db:BijOn F₀ A B:=⟨fun x hx=>Gp▸ mem_image_of_mem F₀ hx,hF.injOn,Gp.ge⟩
 have hfbij:∀ i,BijOn (f i) (S i) (T i):=fun i=>
  ⟨fun x hx=>(hfim i)▸ mem_image_of_mem (f i) hx,(hf i).injOn,(hfim i).ge⟩
 rcases eq_empty_or_nonempty (A∪⋃ i,S i) with hK | ⟨x₀,hx₀⟩
 ·have hout:∀ x,x∈ A∪⋃ i,S i→ False:=by
   intro x hx
   rw [hK] at hx
   exact hx
  have QN:A=∅:=
   Set.eq_empty_iff_forall_notMem.mpr fun x hx=>hout x (Or.inl hx)
  have Oc:∀ i,S i=∅:=fun i=>
   Set.eq_empty_iff_forall_notMem.mpr fun x hx=>
    hout x (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))
  have hBe:B=∅:=by rw [←Gp,QN,image_empty]
  have QO:∀ i,T i=∅:=fun i=>by rw [←hfim i,Oc i,image_empty]
  refine ⟨F₀,by rw [hK]; exact rS F₀,fun x _=>rfl,
   fun i x hx=>absurd hx (by rw [Oc i]; exact notMem_empty x),?_⟩
  rw [hK,image_empty,hBe]
  simp [QO]
 ·have:Nonempty M:=⟨x₀⟩
  set K:Set M:=A∪⋃ i,S i with QZ
  set Y:Set N:=B∪⋃ i,T i with Q5
  set G:M→ N:=fun x=>
   if hx:x∈ A then F₀ x
   else if hx':∃ i,x∈ S i then f (Classical.choose hx') x else F₀ x with Gt
  have Dd:EqOn G F₀ A:=fun x hx=>by simp [Gt,hx]
  have zH:∀ i,EqOn G (f i) (S i):=by
   intro i x hx
   by_cases hxA:x∈ A
   ·rw [show G x= F₀ x by simp [Gt,hxA],hbase i ⟨hxA,hx⟩]
   ·have hx':∃ j,x∈ S j:=⟨i,hx⟩
    simp only [Gt,dite_eq_right hxA,dite_eq_left hx']
    exact Dk _ i ⟨Classical.choose_spec hx',hx⟩
  have Mj:MapsTo G K Y:=by
   rintro x (hxA | hxS)
   ·rw [Dd hxA]
    exact Or.inl (Db.mapsTo hxA)
   ·obtain ⟨i,hxi⟩:=mem_iUnion.mp hxS
    rw [zH i hxi]
    exact Or.inr (mem_iUnion.mpr ⟨i,(hfbij i).mapsTo hxi⟩)
  have Fj:∀ i,∀ x∈ A,∀ y∈ S i,G x= G y→ x= y:=by
   intro i x hxA y hy hxy
   have Pe:G y∈ B∩ T i:=by
    refine ⟨hxy▸(Dd hxA▸ Db.mapsTo hxA),?_⟩
    rw [zH i hy]
    exact (hfbij i).mapsTo hy
   obtain ⟨z,hz,hzy⟩:=(I7 i).symm.subset Pe
   have hxz:x= z:=by
    refine Db.injOn hxA hz.1 ?_
    rw [←Dd hxA,hxy,hzy]
   have Ph:z= y:=by
    refine (hfbij i).injOn hz.2 hy ?_
    rw [←hbase i ⟨hz.1,hz.2⟩,hzy,zH i hy]
   exact hxz.trans Ph
  have Ml:∀ i j,∀ x∈ S i,∀ y∈ S j,G x= G y→ x= y:=by
   intro i j x hx y hy hxy
   have him:G x∈ T i∩ T j:=by
    refine ⟨zH i hx▸(hfbij i).mapsTo hx,?_⟩
    rw [hxy,zH j hy]
    exact (hfbij j).mapsTo hy
   obtain ⟨z,hz,hzx⟩:=(Gq i j).symm.subset him
   have hxz:x= z:=by
    refine (hfbij i).injOn hx hz.1 ?_
    rw [←zH i hx,hzx]
   have hzy:z= y:=by
    refine (hfbij j).injOn hz.2 hy ?_
    rw [←Dk i j hz,hzx,hxy,zH j hy]
   exact hxz.trans hzy
  have Gv:InjOn G K:=by
   rintro x (hxA | hxS) y (hyA | hyS) hxy
   ·exact Db.injOn hxA hyA ((Dd hxA).symm.trans (hxy.trans (Dd hyA)))
   ·obtain ⟨j,hj⟩:=mem_iUnion.mp hyS
    exact Fj j x hxA y hj hxy
   ·obtain ⟨i,hi⟩:=mem_iUnion.mp hxS
    exact (Fj i y hyA x hi hxy.symm).symm
   ·obtain ⟨i,hi⟩:=mem_iUnion.mp hxS
    obtain ⟨j,hj⟩:=mem_iUnion.mp hyS
    exact Ml i j x hi y hj hxy
  have Mr:SurjOn G K Y:=by
   rintro y (hyB | hyT)
   ·obtain ⟨x,hx,hxy⟩:=Db.surjOn hyB
    exact ⟨x,Or.inl hx,(Dd hx).trans hxy⟩
   ·obtain ⟨i,hyi⟩:=mem_iUnion.mp hyT
    obtain ⟨x,hx,hxy⟩:=(hfbij i).surjOn hyi
    exact ⟨x,Or.inr (mem_iUnion.mpr ⟨i,hx⟩),(zH i hx).trans hxy⟩
  have Gw:BijOn G K Y:=⟨Mj,Gv,Mr⟩
  have Pk:d9 n n G K:=
   mo (d9.congr hF.wW Dd) hA
    (fun i=>d9.congr (hf i).wW (zH i)) hSc El
  have Ep:LeftInvOn (Function.invFunOn G K) G K:=Gv.leftInvOn_invFunOn
  have Mt:LeftInvOn (Function.invFunOn G K) F₀ A:=by
   intro x hx
   rw [←Dd hx]
   exact Ep (Or.inl hx)
  have Mv:∀ i,LeftInvOn (Function.invFunOn G K) (f i) (S i):=by
   intro i x hx
   rw [←zH i hx]
   exact Ep (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))
  have Nw:d9 n n (Function.invFunOn G K) B:=by
   have h:=hF.lO Mt
   rwa [Gp] at h
  have Ny:∀ i,d9 n n (Function.invFunOn G K) (T i):=by
   intro i
   have h:=(hf i).lO (Mv i)
   rwa [hfim i] at h
  have Mw:d9 n n (Function.invFunOn G K) Y:=
   mo Nw hB Ny hTc Eo
  refine ⟨G,⟨Pk,Gv,fun y hy=>⟨Function.invFunOn G K,?_,Ep⟩⟩,Dd,zH,
   Gw.image_eq⟩
  rw [Gw.image_eq]
  exact Mw y (Gw.image_eq▸ hy)
end Pasting
end aD.Topology.aE
end
section
open Set Topology
namespace aD.Topology.aE
section EY
lemma jT {n m:ℕ} {f:EuclideanSpace ℝ (Fin n)→ EuclideanSpace ℝ (Fin m)}
  {s:Set (EuclideanSpace ℝ (Fin n))}:d9 n m f s↔ bC f s:=by
 have Mx:chartAt (EuclideanSpace ℝ (Fin m)) (0:EuclideanSpace ℝ (Fin m)) =
   OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin m)):=chartAt_self_eq
 have he:OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin m)) ∈
   (lP m).maximalAtlas (EuclideanSpace ℝ (Fin m)):=by
  rw [←Mx]
  exact StructureGroupoid.chart_mem_maximalAtlas (lP m) 0
 have hmap:MapsTo f s (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin m))).source:=by
  intro x _
  simp
 rw [qg _ he hmap]
 exact ⟨fun h=>h.congr fun _ _=>rfl,fun h=>h.congr fun _ _=>rfl⟩
end EY
section Conjugation
variable {M₁ M₂:Type*} [TopologicalSpace M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
lemma kA {P Q:Set (EuclideanSpace ℝ (Fin 3))} {u:EuclideanSpace ℝ (Fin 3)→ M₁} {v:EuclideanSpace ℝ (Fin 3)→ M₂} (hu:b9 3 u P) (hv:b9 3 v Q) {H:EuclideanSpace ℝ (Fin 3)→ EuclideanSpace ℝ (Fin 3)} (hH:aF H P Q) :b9 3 (v∘ H∘ Function.invFunOn u P) (u '' P) ∧
   (v∘ H∘ Function.invFunOn u P) '' (u '' P)= v '' Q:=by
 set p:M₁→ EuclideanSpace ℝ (Fin 3):=Function.invFunOn u P with hp
 have hleft:LeftInvOn p u P:=hu.injOn.leftInvOn_invFunOn
 have I8:MapsTo p (u '' P) P:=by
  rintro _ ⟨x,hx,rfl⟩
  rw [hleft hx]
  exact hx
 have Pq:d9 3 3 p (u '' P):=hu.lO hleft
 have Pt:d9 3 3 H P:=jT.mpr hH.jo
 have hcomp1:d9 3 3 (H∘ p) (u '' P):=d9.comp_of_mapsTo Pt Pq I8
 have Mz:MapsTo (H∘ p) (u '' P) Q:=fun y hy=>hH.bijOn.mapsTo (I8 hy)
 have Pv:d9 3 3 (v∘ H∘ p) (u '' P):=
  d9.comp_of_mapsTo hv.wW hcomp1 Mz
 have hval:∀ x∈ P,(v∘ H∘ p) (u x)= v (H x):=by
  intro x hx
  simp only [Function.comp_apply,hleft hx]
 have himage:(v∘ H∘ p) '' (u '' P)= v '' Q:=by
  apply Subset.antisymm
  ·rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   rw [hval x hx]
   exact ⟨H x,hH.bijOn.mapsTo hx,rfl⟩
  ·rintro _ ⟨q,hq,rfl⟩
   obtain ⟨x,hx,rfl⟩:=hH.bijOn.surjOn hq
   exact ⟨u x,⟨x,hx,rfl⟩,hval x hx⟩
 have hinj:InjOn (v∘ H∘ p) (u '' P):=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  rw [hval x hx,hval y hy] at hxy
  exact congrArg u
   (hH.bijOn.injOn hx hy (hv.injOn (hH.bijOn.mapsTo hx) (hH.bijOn.mapsTo hy) hxy))
 refine ⟨⟨Pv,hinj,fun y hy=>⟨u∘ Function.invFunOn H P∘ Function.invFunOn v Q,?_,?_⟩⟩,
  himage⟩
 ·rw [himage]
  have Nz:d9 3 3 (Function.invFunOn v Q) (v '' Q):=
   hv.lO hv.injOn.leftInvOn_invFunOn
  have Ja:MapsTo (Function.invFunOn v Q) (v '' Q) Q:=by
   rintro _ ⟨q,hq,rfl⟩
   rw [hv.injOn.leftInvOn_invFunOn hq]
   exact hq
  have NA:d9 3 3 (Function.invFunOn H P) Q:=
   jT.mpr hH.jY
  have hstep:d9 3 3 (Function.invFunOn H P∘ Function.invFunOn v Q) (v '' Q):=
   d9.comp_of_mapsTo NA Nz Ja
  have Jb:MapsTo (Function.invFunOn H P∘ Function.invFunOn v Q) (v '' Q) P:=
   fun z hz=>hH.bijOn.surjOn.mapsTo_invFunOn (Ja hz)
  exact (d9.comp_of_mapsTo hu.wW hstep Jb) y (himage▸ hy)
 ·rintro _ ⟨x,hx,rfl⟩
  simp only [Function.comp_apply,hleft hx,hv.injOn.leftInvOn_invFunOn (hH.bijOn.mapsTo hx),hH.bijOn.invOn_invFunOn.1 hx]
lemma Aw {P₀ P Q₀ Q:Set (EuclideanSpace ℝ (Fin 3))} {D:Set M₁} {u:EuclideanSpace ℝ (Fin 3)→ M₁} {v:EuclideanSpace ℝ (Fin 3)→ M₂} (hu:b9 3 u P) (hv:b9 3 v Q) (hP₀:dM P₀) (BZ:P₀⊆ P) (ND:P₀.Nonempty) (QS:dM Q₀) (B3:Q₀⊆ Q) {g:M₁→ M₂} (hg:b9 3 g D) (hD:u '' P₀⊆ D) (hgim:g '' (u '' P₀)= v '' Q₀) :
  aF (Function.invFunOn v Q∘ g∘ u) P₀ Q₀:=by
 obtain ⟨x₀,hx₀⟩:=ND
 have hM₁:Nonempty M₁:=⟨u x₀⟩
 set q:M₂→ EuclideanSpace ℝ (Fin 3):=Function.invFunOn v Q with hq
 set b:EuclideanSpace ℝ (Fin 3)→ EuclideanSpace ℝ (Fin 3):=q∘ g∘ u with hb
 have Je:LeftInvOn q v Q:=hv.injOn.leftInvOn_invFunOn
 have Er:LeftInvOn (Function.invFunOn g D) g D:=hg.injOn.leftInvOn_invFunOn
 have Pw:d9 3 3 u P₀:=hu.wW.f5 hP₀ BZ
 have Py:d9 3 3 v Q₀:=hv.wW.f5 QS B3
 have hpre:∀ x∈ P₀,∃ y∈ Q₀,g (u x)= v y:=by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=hgim.subset ⟨u x,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨y,hy,hxy.symm⟩
 have Dh:∀ x∈ P₀,∀ y∈ Q₀,g (u x)= v y→ b x= y:=by
  intro x hx y hy hxy
  simp only [hb,Function.comp_apply,hxy]
  exact Je (B3 hy)
 have MA:MapsTo b P₀ Q₀:=by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=hpre x hx
  rw [Dh x hx y hy hxy]
  exact hy
 have Kh:InjOn b P₀:=by
  intro x hx y hy hxy
  obtain ⟨z,hz,hxz⟩:=hpre x hx
  obtain ⟨t,ht,hyt⟩:=hpre y hy
  have hzt:z= t:=by
   rw [←Dh x hx z hz hxz,←Dh y hy t ht hyt,hxy]
  have:g (u x)= g (u y):=by rw [hxz,hyt,hzt]
  exact hu.injOn (BZ hx) (BZ hy) (hg.injOn (hD ⟨x,hx,rfl⟩) (hD ⟨y,hy,rfl⟩) this)
 have ME:SurjOn b P₀ Q₀:=by
  intro y hy
  obtain ⟨z,⟨x,hx,rfl⟩,hz⟩:=hgim.symm.subset ⟨y,hy,rfl⟩
  exact ⟨x,hx,Dh x hx y hy hz⟩
 have Gz:BijOn b P₀ Q₀:=⟨MA,Kh,ME⟩
 have hgu:d9 3 3 (g∘ u) P₀:=
  d9.comp_of_mapsTo hg.wW Pw fun x hx=>hD ⟨x,hx,rfl⟩
 have KD:MapsTo (g∘ u) P₀ (v '' Q):=by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=hpre x hx
  exact ⟨y,B3 hy,hxy.symm⟩
 have Pz:bC b P₀:=
  jT.mp
   (d9.comp_of_mapsTo (hv.lO Je) hgu KD)
 have hcv:MapsTo v Q₀ (g '' D):=by
  intro y hy
  obtain ⟨z,hz,hzy⟩:=hgim.symm.subset ⟨y,hy,rfl⟩
  exact ⟨z,hD hz,hzy⟩
 have MJ:d9 3 3 (Function.invFunOn g D∘ v) Q₀:=
  d9.comp_of_mapsTo (hg.lO Er) Py hcv
 have Kj:∀ y∈ Q₀,∃ x∈ P₀,(Function.invFunOn g D∘ v) y= u x:=by
  intro y hy
  obtain ⟨z,⟨x,hx,rfl⟩,hz⟩:=hgim.symm.subset ⟨y,hy,rfl⟩
  refine ⟨x,hx,?_⟩
  simp only [Function.comp_apply,←hz]
  exact Er (hD ⟨x,hx,rfl⟩)
 have ML:MapsTo (Function.invFunOn g D∘ v) Q₀ (u '' P):=by
  intro y hy
  obtain ⟨x,hx,hxy⟩:=Kj y hy
  exact ⟨x,BZ hx,hxy.symm⟩
 have PN:bC (Function.invFunOn u P∘ Function.invFunOn g D∘ v) Q₀:=
  jT.mp
   (d9.comp_of_mapsTo (hu.lO hu.injOn.leftInvOn_invFunOn) MJ ML)
 refine ⟨Gz,Pz,PN.congr ?_⟩
 intro y hy
 obtain ⟨x,hx,hxy⟩:=Kj y hy
 have MO:Function.invFunOn u P (u x)= x:=hu.injOn.leftInvOn_invFunOn (BZ hx)
 have hcy:(Function.invFunOn u P∘ Function.invFunOn g D∘ v) y= x:=by
  simp only [Function.comp_apply] at hxy ⊢
  rw [hxy,MO]
 rw [hcy]
 refine Kh (Gz.surjOn.mapsTo_invFunOn hy) hx ?_
 rw [Gz.invOn_invFunOn.2 hy]
 obtain ⟨z,hz,hxz⟩:=hpre x hx
 have hbx:b x= z:=Dh x hx z hz hxz
 have hzy:z= y:=by
  have MQ:g (u x)= v y:=by
   have h1:Function.invFunOn g D (v y)= u x:=by
    simp only [Function.comp_apply] at hxy
    exact hxy
   obtain ⟨z',⟨x',hx',rfl⟩,hz'⟩:=hgim.symm.subset ⟨y,hy,rfl⟩
   have h2:Function.invFunOn g D (v y)= u x':=by
    rw [←hz']
    exact Er (hD ⟨x',hx',rfl⟩)
   rw [h1] at h2
   rw [h2,hz']
  rw [hxz] at MQ
  exact hv.injOn (B3 hz) (B3 hy) MQ
 rw [hbx,hzy]
end Conjugation
section DU
variable {M₁ M₂:Type*} [TopologicalSpace M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
lemma pI [Fact nF] {d:ℕ} (hd:0 < d) {P Q:Set (EuclideanSpace ℝ (Fin 3))} {r:(Fin (d+1)→ℝ)→ EuclideanSpace ℝ (Fin 3)} {s:(Fin (d+1)→ℝ)→ EuclideanSpace ℝ (Fin 3)} (hr:aF r (Convexity.StdSimplex.aZ ℝ (Fin (d+1))) P) (hs:aF s (Convexity.StdSimplex.aZ ℝ (Fin (d+1))) Q) {u:EuclideanSpace ℝ (Fin 3)→ M₁} {v:EuclideanSpace ℝ (Fin 3)→ M₂} (hu:b9 3 u P) (hv:b9 3 v Q) {D:Set M₁} {g:M₁→ M₂} (hg:b9 3 g D) (hD:u '' (r '' bZ d)⊆ D) (hgim:g '' (u '' (r '' bZ d))= v '' (s '' bZ d)) :∃ f:M₁→ M₂,b9 3 f (u '' P)∧ f '' (u '' P)= v '' Q ∧
   EqOn f g (u '' (r '' bZ d)):=by
 obtain ⟨n,rfl⟩:∃ n,d= n+1:=⟨d - 1,by omega⟩
 have Kk:bZ (n+1)⊆ Convexity.StdSimplex.aZ ℝ (Fin (n+2)):=fun x hx=>hx.1
 have Et:cO n (r '' bZ (n+1)):=
  hr.mK
 have Jy:cO n (s '' bZ (n+1)):=
  hs.mK
 have BZ:r '' bZ (n+1)⊆ P:=by
  rw [←hr.image_eq]
  exact image_mono Kk
 have B3:s '' bZ (n+1)⊆ Q:=by
  rw [←hs.image_eq]
  exact image_mono Kk
 have hb:=Aw hu hv Et.jU BZ Et.nonempty
  Jy.jU B3 hg hD hgim
 obtain ⟨H,hH,Fe⟩:=lQ hr hs hb
 obtain ⟨hf,hfim⟩:=kA hu hv hH
 refine ⟨_,hf,hfim,?_⟩
 rintro _ ⟨x,hx,rfl⟩
 have hxP:x∈ P:=BZ hx
 have hval:(v∘ H∘ Function.invFunOn u P) (u x)= v (H x):=by
  simp only [Function.comp_apply,hu.injOn.leftInvOn_invFunOn hxP]
 rw [hval,Fe hx]
 simp only [Function.comp_apply]
 obtain ⟨y,hy,hxy⟩:=hgim.subset ⟨u x,⟨x,hx,rfl⟩,rfl⟩
 rw [←hxy]
 exact congrArg v (hv.injOn.leftInvOn_invFunOn (B3 hy))
lemma oL {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d:ℕ} (hd:d=0) {P:Set E} {Q:Set F} {r:(Fin (d+1)→ℝ)→ E} {s:(Fin (d+1)→ℝ)→ F} (hr:aF r (Convexity.StdSimplex.aZ ℝ (Fin (d+1))) P) (hs:aF s (Convexity.StdSimplex.aZ ℝ (Fin (d+1))) Q) :
  ∃ H:E→ F,aF H P Q:=by
 subst hd;set c:Fin (0+1)→ℝ:=Pi.single 0 1 with hc;have GO:c∈ Convexity.StdSimplex.aZ ℝ (Fin (0+1)):=Convexity.StdSimplex.n5 ℝ 0
 have hunique:∀ x∈ Convexity.StdSimplex.aZ ℝ (Fin (0+1)),x= c:=by
  intro x hx;have h1:∑ i,x i=1:=hx.2;have h2:∑ i,c i=1:=GO.2;rw [Fin.sum_univ_one] at h1 h2;funext i;induction i using Fin.cases with
  | zero=>rw [h1,h2]
  | succ j=>exact j.elim0
 have hP:P={r c}:=by
  rw [←hr.image_eq];refine Subset.antisymm ?_ ?_
  ·rintro _ ⟨x,hx,rfl⟩;rw [hunique x hx];rfl
  ·rintro _ rfl;exact ⟨c,GO,rfl⟩
 have hQ:Q={s c}:=by
  rw [←hs.image_eq];refine Subset.antisymm ?_ ?_
  ·rintro _ ⟨x,hx,rfl⟩;rw [hunique x hx];rfl
  ·rintro _ rfl;exact ⟨c,GO,rfl⟩
 refine ⟨fun _=>s c,?_⟩
 rw [hP,hQ];have hbij:BijOn (fun _:E=>s c) ({r c}:Set E) {s c}:=⟨fun _ _=>rfl,fun x hx y hy _=>hx.trans hy.symm,fun y hy=>⟨r c,rfl,hy.symm⟩⟩
 refine ⟨hbij,?_,?_⟩
 ·exact (gN (AffineMap.const ℝ E (s c))
   (tW (r c))).congr fun _ _=>rfl
 ·refine (gN (AffineMap.const ℝ F (r c))
   (tW (s c))).congr ?_
  intro y hy;exact hbij.surjOn.mapsTo_invFunOn hy
end DU
section JE
universe u
variable {Λ:Type u} {M₁ M₂:Type u} [TopologicalSpace M₁] [T2Space M₁]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂] [T2Space M₂]
 [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [Nonempty M₂]
omit [T2Space M₁] [T2Space M₂] in
lemma pD (dim:Λ→ℕ) (cD:Λ→ Set M₁) (d6:Λ→ Set M₂) (d:ℕ) (q9:Λ→ M₁→ M₂) (hSc:∀ l,IsClosed (cD l)) (hTc:∀ l,IsClosed (d6 l)) (hcell:∀ l,dim l≤ d→ b9 3 (q9 l) (cD l)) (Fk:∀ l,dim l≤ d→ q9 l '' cD l= d6 l) (hagree:∀ l m,dim l≤ d→ dim m≤ d → EqOn (q9 l) (q9 m) (cD l∩ cD m)) (Gq:∀ l m,dim l≤ d→ dim m≤ d → q9 l '' (cD l∩ cD m)= d6 l∩ d6 m)
  (GZ:∀ x∈⋃ l,cD l,∃ U∈𝓝 x,{l | (cD l∩ U).Nonempty}.Finite)
  (G7:∀ y∈⋃ l,d6 l,∃ V∈𝓝 y,{l | (d6 l∩ V).Nonempty}.Finite) :
  ∃ g:M₁→ M₂,b9 3 g (⋃ l,⋃ (_:dim l≤ d),cD l) ∧ (∀ l,dim l≤ d→ g '' cD l= d6 l) ∧
   ∀ l,dim l≤ d→ EqOn g (q9 l) (cD l):=by
 classical
 have KG:(∅:Set M₁)∪⋃ i:{l:Λ // dim l≤ d},cD i.1 =
   ⋃ l,⋃ (_:dim l≤ d),cD l:=by rw [empty_union,iUnion_subtype]
 have NG:∀ x∈(∅:Set M₁)∪⋃ i:{l:Λ // dim l≤ d},cD i.1,
   ∃ U∈𝓝 x,{i:{l:Λ // dim l≤ d} | (cD i.1∩ U).Nonempty}.Finite:=by
  intro x hx
  have hxu:x∈⋃ l,cD l:=by
   rcases hx with hx | hx
   ·exact absurd hx (notMem_empty x)
   ·obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.1,hi⟩
  obtain ⟨U,hU,hfin⟩:=GZ x hxu;refine ⟨U,hU,?_⟩
  have heq:{i:{l:Λ // dim l≤ d} | (cD i.1∩ U).Nonempty} =
    Subtype.val ⁻¹' {l | (cD l∩ U).Nonempty}:=rfl
  rw [heq];exact Set.Finite.preimage Subtype.val_injective.injOn hfin
 have NR:∀ y∈(∅:Set M₂)∪⋃ i:{l:Λ // dim l≤ d},d6 i.1,
   ∃ V∈𝓝 y,{i:{l:Λ // dim l≤ d} | (d6 i.1∩ V).Nonempty}.Finite:=by
  intro y hy
  have hyu:y∈⋃ l,d6 l:=by
   rcases hy with hy | hy
   ·exact absurd hy (notMem_empty y)
   ·obtain ⟨i,hi⟩:=mem_iUnion.mp hy;exact mem_iUnion.mpr ⟨i.1,hi⟩
  obtain ⟨V,hV,hfin⟩:=G7 y hyu;refine ⟨V,hV,?_⟩
  have heq:{i:{l:Λ // dim l≤ d} | (d6 i.1∩ V).Nonempty} =
    Subtype.val ⁻¹' {l | (d6 l∩ V).Nonempty}:=rfl
  rw [heq];exact Set.Finite.preimage Subtype.val_injective.injOn hfin
 obtain ⟨G,hG,-,zH,-⟩:=
  lU (A:=(∅:Set M₁))
   (B:=(∅:Set M₂)) (S:=fun i:{l:Λ // dim l≤ d}=>cD i.1)
   (T:=fun i:{l:Λ // dim l≤ d}=>d6 i.1)
   (F₀:=fun _=>Classical.arbitrary M₂)
   (f:=fun i:{l:Λ // dim l≤ d}=>q9 i.1)
   isClosed_empty isClosed_empty (fun i=>hSc i.1) (fun i=>hTc i.1)
   (rS _) (image_empty _) (fun i=>hcell i.1 i.2)
   (fun i=>Fk i.1 i.2) (fun i x hx=>absurd hx.1 (notMem_empty x))
   (fun i=>by rw [empty_inter,image_empty,empty_inter])
   (fun i j=>hagree i.1 j.1 i.2 j.2) (fun i j=>Gq i.1 j.1 i.2 j.2) NG NR
 refine ⟨G,by rwa [KG] at hG,fun l hl=>?_,fun l hl=>zH ⟨l,hl⟩⟩
 rw [image_congr (zH ⟨l,hl⟩),Fk l hl]
lemma Az [Fact nF] (dim:Λ→ℕ) (face:Λ→ Set Λ) (P Q:Λ→ Set (EuclideanSpace ℝ (Fin 3))) (r:(l:Λ)→(Fin (dim l+1)→ℝ)→ EuclideanSpace ℝ (Fin 3)) (s:(l:Λ)→(Fin (dim l+1)→ℝ)→ EuclideanSpace ℝ (Fin 3)) (u:Λ→ EuclideanSpace ℝ (Fin 3)→ M₁) (v:Λ→ EuclideanSpace ℝ (Fin 3)→ M₂) (cD:Λ→ Set M₁) (d6:Λ→ Set M₂) (hdim:∀ l,dim l≤3) (hr:∀ l,aF (r l) (Convexity.StdSimplex.aZ ℝ (Fin (dim l+1))) (P l)) (hs:∀ l,aF (s l) (Convexity.StdSimplex.aZ ℝ (Fin (dim l+1))) (Q l)) (hu:∀ l,b9 3 (u l) (P l)) (hv:∀ l,b9 3 (v l) (Q l)) (tw:∀ l,cD l= u l '' P l) (zY:∀ l,d6 l= v l '' Q l) (wc:∀ l m,m∈ face l→ m= l∨ dim m < dim l) (vN:∀ l,u l '' (r l '' bZ (dim l)) = ⋃ m∈ face l \ {l},cD m) (Dj:∀ l,v l '' (s l '' bZ (dim l)) = ⋃ m∈ face l \ {l},d6 m) (y9:∀ l m,cD l∩ cD m=⋃ k∈ face l∩ face m,cD k) (B5:∀ l m,d6 l∩ d6 m=⋃ k∈ face l∩ face m,d6 k)
  (GZ:∀ x∈⋃ l,cD l,∃ U∈𝓝 x,{l | (cD l∩ U).Nonempty}.Finite)
  (G7:∀ y∈⋃ l,d6 l,∃ V∈𝓝 y,{l | (d6 l∩ V).Nonempty}.Finite) :
  ∃ f:M₁→ M₂,b9 3 f (⋃ l,cD l) ∧
   ∀ l,f '' cD l= d6 l:=by
 classical
 have hSc:∀ l,IsClosed (cD l):=by
  intro l
  rw [tw l]
  exact (((c9.jU ⟨r l,hr l⟩).isCompact).image_of_continuousOn (hu l).continuousOn).isClosed
 have hTc:∀ l,IsClosed (d6 l):=by
  intro l
  rw [zY l]
  exact (((c9.jU ⟨s l,hs l⟩).isCompact).image_of_continuousOn (hv l).continuousOn).isClosed
 have KI:∀ (d:ℕ) (l m k:Λ),dim l≤ d+1→ dim m≤ d+1→ l≠ m →
   k∈ face l∩ face m→ dim k≤ d:=by
  intro d l m k hl hm hne hk
  rcases wc l k hk.1 with h1 | h1
  ·rcases wc m k hk.2 with h2 | h2
   ·exact absurd (h1.symm.trans h2) hne
   ·omega
  ·omega
 have G8:∀ l m:Λ,l≠ m→ dim l≤ dim m →
   cD l∩ cD m⊆ u m '' (r m '' bZ (dim m)):=by
  intro l m hne hle
  rw [y9 l m,vN m]
  refine iUnion₂_subset fun k hk=>?_
  have hkm:k≠ m:=by
   intro hkm
   rcases wc l k hk.1 with h | h
   ·exact hne (h.symm.trans hkm)
   ·rw [hkm] at h
    omega
  exact subset_biUnion_of_mem ⟨hk.2,hkm⟩
 have key:∀ d:ℕ,∃ fc:Λ→ M₁→ M₂,
   (∀ l,dim l≤ d→ b9 3 (fc l) (cD l)) ∧
   (∀ l,dim l≤ d→ fc l '' cD l= d6 l) ∧
   (∀ l m,dim l≤ d→ dim m≤ d→ EqOn (fc l) (fc m) (cD l∩ cD m)) ∧
   (∀ l m,dim l≤ d→ dim m≤ d →
    fc l '' (cD l∩ cD m)= d6 l∩ d6 m):=by
  intro d
  induction d with
  | zero=>
    have hfe:∀ l m:Λ,dim l≤0→ dim m≤0→ l≠ m→ face l∩ face m=∅:=by
     intro l m hl hm hne
     rw [eq_empty_iff_forall_notMem]
     intro k hk
     have h1:k= l:=(wc l k hk.1).resolve_right (by omega)
     have h2:k= m:=(wc m k hk.2).resolve_right (by omega)
     exact hne (h1.symm.trans h2)
    have Fn:∀ l m:Λ,dim l≤0→ dim m≤0→ l≠ m →
      cD l∩ cD m=∅:=by
     intro l m hl hm hne
     rw [y9 l m,hfe l m hl hm hne]
     simp
    have KO:∀ l m:Λ,dim l≤0→ dim m≤0→ l≠ m →
      d6 l∩ d6 m=∅:=by
     intro l m hl hm hne
     rw [B5 l m,hfe l m hl hm hne]
     simp
    have hzero:∀ l,∃ F:M₁→ M₂,dim l≤0 →
      b9 3 F (cD l)∧ F '' cD l= d6 l:=by
     intro l
     by_cases hl:dim l≤0
     ·obtain ⟨H,hH⟩:=oL
       (d:=dim l) (Nat.le_zero.mp hl) (hr l) (hs l)
      obtain ⟨hA,hB⟩:=kA (hu l) (hv l) hH
      refine ⟨v l∘ H∘ Function.invFunOn (u l) (P l),fun _=>⟨?_,?_⟩⟩
      ·rw [tw l]
       exact hA
      ·rw [tw l,zY l]
       exact hB
     ·exact ⟨fun _=>Classical.arbitrary M₂,fun h=>absurd h hl⟩
    choose F hF using hzero
    refine ⟨F,fun l hl=>(hF l hl).1,fun l hl=>(hF l hl).2,?_,?_⟩
    ·intro l m hl hm
     by_cases hlm:l= m
     ·subst hlm
      exact fun x _=>rfl
     ·rw [Fn l m hl hm hlm]
      exact fun x hx=>absurd hx (notMem_empty x)
    ·intro l m hl hm
     by_cases hlm:l= m
     ·subst hlm
      rw [inter_self,inter_self]
      exact (hF _ hl).2
     ·rw [Fn l m hl hm hlm,KO l m hl hm hlm,image_empty]
  | succ d ih=>
    obtain ⟨H7,Km,Kp,NU,NV⟩:=ih
    obtain ⟨g,hg,hgim,hgeq⟩:=pD dim cD d6 d
     H7 hSc hTc Km Kp NU NV GZ G7
    have Ew:∀ l m:Λ,dim l= d+1→ m∈ face l \ {l}→ dim m≤ d:=by
     intro l m hl hm
     rcases wc l m hm.1 with h | h
     ·exact absurd (mem_singleton_iff.mpr h) hm.2
     ·omega
    have PW:∀ l,dim l= d+1→ u l '' (r l '' bZ (dim l)) ⊆
      ⋃ k,⋃ (_:dim k≤ d),cD k:=by
     intro l hl
     rw [vN l]
     refine iUnion₂_subset fun m hm=>fun x hx=>?_
     exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨Ew l m hl hm,hx⟩⟩
    have NW:∀ l,dim l= d+1 →
      g '' (u l '' (r l '' bZ (dim l))) =
       v l '' (s l '' bZ (dim l)):=by
     intro l hl
     rw [vN l,Dj l,image_iUnion₂]
     exact iUnion₂_congr fun m hm=>hgim m (Ew l m hl hm)
    have hnew:∀ l,∃ F:M₁→ M₂,dim l= d+1 →
      b9 3 F (cD l)∧ F '' cD l= d6 l ∧
       EqOn F g (u l '' (r l '' bZ (dim l))):=by
     intro l
     by_cases hl:dim l= d+1
     ·obtain ⟨F,hF1,hF2,QV⟩:=pI
       (d:=dim l) (by omega) (hr l) (hs l) (hu l) (hv l) hg (PW l hl) (NW l hl)
      refine ⟨F,fun _=>⟨?_,?_,QV⟩⟩
      ·rw [tw l]
       exact hF1
      ·rw [tw l,zY l]
       exact hF2
     ·exact ⟨fun _=>Classical.arbitrary M₂,fun h=>absurd h hl⟩
    choose MU Ie using hnew
    set q9:Λ→ M₁→ M₂:=fun l=>if dim l≤ d then H7 l else MU l with Jg
    have Ez:∀ l,dim l≤ d→ q9 l= H7 l:=fun l hl=>by
     simp only [Jg,ite_eq_left hl]
    have hfc2:∀ l,¬ dim l≤ d→ q9 l= MU l:=fun l hl=>by
     simp only [Jg,ite_eq_right hl]
    have hemb:∀ l,dim l≤ d+1→ b9 3 (q9 l) (cD l):=by
     intro l hl
     by_cases hd:dim l≤ d
     ·rw [Ez l hd]
      exact Km l hd
     ·rw [hfc2 l hd]
      exact (Ie l (by omega)).1
    have himg:∀ l,dim l≤ d+1→ q9 l '' cD l= d6 l:=by
     intro l hl
     by_cases hd:dim l≤ d
     ·rw [Ez l hd]
      exact Kp l hd
     ·rw [hfc2 l hd]
      exact (Ie l (by omega)).2.1
    have C4:∀ l m:Λ,dim l≤ d+1→ dim m≤ d+1→ l≠ m →
      EqOn (q9 l) g (cD l∩ cD m):=by
     intro l m hl hm hne x hx
     by_cases hd:dim l≤ d
     ·rw [Ez l hd]
      exact (hgeq l hd hx.1).symm
     ·rw [hfc2 l hd]
      refine (Ie l (by omega)).2.2 ?_
      rw [inter_comm] at hx
      exact G8 m l (Ne.symm hne) (by omega) hx
    refine ⟨q9,hemb,himg,?_,?_⟩
    ·intro l m hl hm
     by_cases hlm:l= m
     ·subst hlm
      exact fun x _=>rfl
     ·intro x hx
      rw [C4 l m hl hm hlm hx]
      refine (C4 m l hm hl (Ne.symm hlm) ?_).symm
      rw [inter_comm]
      exact hx
    ·intro l m hl hm
     by_cases hlm:l= m
     ·subst hlm
      rw [inter_self,inter_self]
      exact himg _ hl
     ·rw [image_congr (C4 l m hl hm hlm),y9 l m,B5 l m,
       image_iUnion₂]
      exact iUnion₂_congr fun k hk=>hgim k (KI d l m k hl hm hlm hk)
 obtain ⟨fc,Ez,hfc2,P7,P8⟩:=key 3
 obtain ⟨g,hg,hgim,-⟩:=pD dim cD d6 3 fc
  hSc hTc Ez hfc2 P7 P8 GZ G7
 have huniv:(⋃ l,⋃ (_:dim l≤3),cD l)=⋃ l,cD l:=by
  refine Subset.antisymm (iUnion₂_subset fun l _=>subset_iUnion _ l) ?_
  refine iUnion_subset fun l x hx=>?_
  exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hdim l,hx⟩⟩
 exact ⟨g,huniv▸ hg,fun l=>hgim l (hdim l)⟩
end JE
end aD.Topology.aE
end

open Set Topology aD.Topology.aE
open scoped Manifold

namespace MoiseBridge

def HPs {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) : Prop :=
  IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

def PAs {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, HPs (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

theorem hps_iff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :
    HPs C ↔ fq C := by
  constructor
  · rintro ⟨hc, k, l, c, rfl⟩
    exact ⟨hc, Fin k, inferInstance, l, c, rfl⟩
  · rintro ⟨hc, ι, hι, l, c, rfl⟩
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨hc, k, fun i => l (e.symm i), fun i => c (e.symm i), ?_⟩
    ext x
    simp only [mem_setOf_eq]
    exact ⟨fun h i => h (e.symm i), fun h i => by simpa using h (e i)⟩

theorem pas_iff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :
    PAs f s x ↔ aY f s x := by
  constructor
  · rintro ⟨m, C, F, hC, hx⟩
    exact ⟨Fin m, inferInstance, C, F, fun i => ⟨(hps_iff _).1 (hC i).1, (hC i).2⟩, hx⟩
  · rintro ⟨ι, hι, C, F, hC, hx⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨m, fun i => C (e.symm i), fun i => F (e.symm i),
      fun i => ⟨(hps_iff _).2 (hC _).1, (hC _).2⟩, ?_⟩
    rwa [e.symm.surjective.iUnion_comp C]

theorem coord_eq (d : ℕ) :
    Convexity.StdSimplex.aZ ℝ (Fin (d + 1)) = stdSimplex ℝ (Fin (d + 1)) := rfl

theorem bd_eq (d : ℕ) :
    bZ d = {x ∈ stdSimplex ℝ (Fin (d + 1)) | ∃ i, x i = 0} := rfl

def Embs {M : Type} [TopologicalSpace M] (a : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (d : ℕ)
    (α : (Fin (d + 1) → ℝ) → M) : Prop :=
  ContinuousOn α (stdSimplex ℝ (Fin (d + 1))) ∧
    (∀ x ∈ stdSimplex ℝ (Fin (d + 1)), PAs (a.chartAt (α x) ∘ α) (stdSimplex ℝ (Fin (d + 1))) x) ∧
    ∃ α' : M → (Fin (d + 1) → ℝ), LeftInvOn α' α (stdSimplex ℝ (Fin (d + 1))) ∧
      ∀ y ∈ α '' stdSimplex ℝ (Fin (d + 1)),
        PAs (α' ∘ (a.chartAt y).symm) ((a.chartAt y).symm ⁻¹' (α '' stdSimplex ℝ (Fin (d + 1))))
          (a.chartAt y y)

theorem image_invFun {d : ℕ} {r : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin 3)}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hr : BijOn r (stdSimplex ℝ (Fin (d + 1))) P) :
    Function.invFunOn r (stdSimplex ℝ (Fin (d + 1))) '' P = stdSimplex ℝ (Fin (d + 1)) := by
  apply Subset.antisymm
  · exact hr.surjOn.mapsTo_invFunOn.image_subset
  · intro w hw
    exact ⟨r w, hr.mapsTo hw, hr.injOn.leftInvOn_invFunOn hw⟩

theorem embInto {M : Type} [TopologicalSpace M] (a : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    {d : ℕ} {α : (Fin (d + 1) → ℝ) → M} (hα : Embs a d α)
    {r : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin 3)} {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hr : aF r (stdSimplex ℝ (Fin (d + 1))) P) :
    @b9 3 _ M _ _ _ a (α ∘ Function.invFunOn r (stdSimplex ℝ (Fin (d + 1)))) P := by
  let _ := a
  obtain ⟨hcont, hpa, α', hleft, hpa'⟩ := hα
  set D := stdSimplex ℝ (Fin (d + 1)) with hD
  set ι := Function.invFunOn r D with hι
  have hbij : BijOn r D P := hr.1
  have hιmaps : MapsTo ι P D := hbij.surjOn.mapsTo_invFunOn
  have hrι : ∀ x ∈ P, r (ι x) = x := fun x hx => hbij.surjOn.rightInvOn_invFunOn hx
  have hιpa : bC ι P := hr.2.2
  have hιcont : ContinuousOn ι P := hιpa.continuousOn
  have hS : (α ∘ ι) '' P = α '' D := by rw [image_comp, image_invFun hbij]
  refine ⟨fun x hx => ⟨(hcont.comp hιcont hιmaps) x hx, ?_⟩, ?_, ?_⟩
  · change aY _ _ _
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
    change aY ((ChartedSpace.chartAt (α (ι x)) ∘ α) ∘ ι) P x
    have h1 := ((pas_iff _ _ _).1 (hpa (ι x) (hιmaps hx))).comp (hιpa x hx)
    have hPι : P ∩ ι ⁻¹' D = P := inter_eq_left.mpr hιmaps
    rwa [hPι] at h1
  · have hinjι : InjOn ι P := fun x hx y hy h => by rw [← hrι x hx, ← hrι y hy, h]
    exact hleft.injOn.comp hinjι hιmaps
  · rintro y ⟨x, hx, rfl⟩
    have hy : (α ∘ ι) x ∈ α '' D := ⟨ι x, hιmaps hx, rfl⟩
    set y := (α ∘ ι) x with hyx
    set c := chartAt (EuclideanSpace ℝ (Fin 3)) y with hc
    have hys : y ∈ c.source := mem_chart_source _ y
    have h2 : aY (α' ∘ c.symm) (c.symm ⁻¹' (α '' D)) (c y) :=
      (pas_iff _ _ _).1 (hpa' y hy)
    have hpt : (α' ∘ c.symm) (c y) ∈ D := by
      show α' (c.symm (c y)) ∈ D
      rw [c.left_inv hys]
      show α' (α (ι x)) ∈ D
      rw [hleft (hιmaps hx)]
      exact hιmaps hx
    have h3 := (hr.2.1 _ hpt).comp h2
    have h5 := h3.Cd (c.open_target.mem_nhds (c.map_source hys))
    have hset : c.symm ⁻¹' (α '' D) ∩ (α' ∘ c.symm) ⁻¹' D ∩ c.target =
        c.symm ⁻¹' (α '' D) ∩ c.target := by
      ext w
      simp only [mem_inter_iff, mem_preimage, Function.comp]
      constructor
      · rintro ⟨⟨h, -⟩, ht⟩
        exact ⟨h, ht⟩
      · rintro ⟨⟨v, hv, hvw⟩, ht⟩
        refine ⟨⟨⟨v, hv, hvw⟩, ?_⟩, ht⟩
        rw [← hvw, hleft hv]
        exact hv
    rw [hset] at h5
    have h4 := h5.qB (c.open_target.mem_nhds (c.map_source hys))
    refine ⟨r ∘ α', ⟨?_, ?_⟩, ?_⟩
    · rw [hS]
      have hcw : ContinuousWithinAt ((r ∘ α' ∘ c.symm) ∘ c) (α '' D ∩ c.source) y := by
        refine ContinuousWithinAt.comp (t := c.symm ⁻¹' (α '' D)) ?_
          (c.continuousAt hys).continuousWithinAt ?_
        · exact h4.continuousWithinAt
        · intro w hw
          simp only [mem_preimage, c.left_inv hw.2]
          exact hw.1
      have hcw2 : ContinuousWithinAt (r ∘ α') (α '' D ∩ c.source) y :=
        hcw.congr (fun w hw => by simp only [Function.comp_apply, c.left_inv hw.2])
          (by simp only [Function.comp_apply, c.left_inv hys])
      exact (continuousWithinAt_inter (c.open_source.mem_nhds hys)).1 hcw2
    · change aY _ _ _
      rw [hS]
      exact h4
    · intro w hw
      simp only [Function.comp, hleft (hιmaps hw), hrι w hw]


theorem exBall (d : ℕ) (hd : d ≤ 3) : ∃ (P : Set (EuclideanSpace ℝ (Fin 3)))
    (r : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin 3)),
    aF r (stdSimplex ℝ (Fin (d + 1))) P := by
  classical
  let p : Fin (d + 1) → EuclideanSpace ℝ (Fin 3) :=
    Fin.cons 0 (fun i : Fin d => EuclideanSpace.single (Fin.castLE hd i) (1 : ℝ))
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
    have hg : Function.Injective (Fin.castLE hd ∘ fun i : {x : Fin (d + 1) // x ≠ 0} => i.1.pred i.2) :=
      (Fin.castLE_injective hd).comp fun i j h => Subtype.ext (by simpa using h)
    have heq : (fun i : {x : Fin (d + 1) // x ≠ 0} => p i -ᵥ p 0) =
        (fun j => (EuclideanSpace.basisFun (Fin 3) ℝ) j) ∘
          (Fin.castLE hd ∘ fun i : {x : Fin (d + 1) // x ≠ 0} => i.1.pred i.2) := by
      funext i
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [p]
    rw [heq]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.comp _ hg
  have h1 : AffineIndependent ℝ (fun x : Set.range p => (x : EuclideanSpace ℝ (Fin 3))) := hp.range
  have hs : ((Finset.univ.image p : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) = Set.range p := by
    simp
  rw [← hs] at h1
  have hcard : (Finset.univ.image p).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨r, hr⟩ := jG (n := d) (Finset.univ.image p) h1 hcard
  exact ⟨_, r, hr⟩

theorem core2 [Fact nF] (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] [Nonempty M₂]
    (a₁ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁) (a₂ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂)
    (Λ : Type) (dim : Λ → ℕ) (face : Λ → Set Λ)
    (α : (l : Λ) → (Fin (dim l + 1) → ℝ) → M₁) (β : (l : Λ) → (Fin (dim l + 1) → ℝ) → M₂)
    (hcell : ∀ l, dim l ≤ 3 ∧ Embs a₁ (dim l) (α l) ∧ Embs a₂ (dim l) (β l) ∧
      α l '' {x ∈ stdSimplex ℝ (Fin (dim l + 1)) | ∃ i, x i = 0} =
        ⋃ m ∈ face l \ {l}, α m '' stdSimplex ℝ (Fin (dim m + 1)) ∧
      β l '' {x ∈ stdSimplex ℝ (Fin (dim l + 1)) | ∃ i, x i = 0} =
        ⋃ m ∈ face l \ {l}, β m '' stdSimplex ℝ (Fin (dim m + 1)))
    (Nl : ∀ l m, (m ∈ face l → m = l ∨ dim m < dim l) ∧
      α l '' stdSimplex ℝ (Fin (dim l + 1)) ∩ α m '' stdSimplex ℝ (Fin (dim m + 1)) =
        ⋃ k ∈ face l ∩ face m, α k '' stdSimplex ℝ (Fin (dim k + 1)) ∧
      β l '' stdSimplex ℝ (Fin (dim l + 1)) ∩ β m '' stdSimplex ℝ (Fin (dim m + 1)) =
        ⋃ k ∈ face l ∩ face m, β k '' stdSimplex ℝ (Fin (dim k + 1)))
    (hLF : ∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (α l '' stdSimplex ℝ (Fin (dim l + 1)) ∩ W).Nonempty}.Finite)
    (G7 : ∀ y ∈ ⋃ l, β l '' stdSimplex ℝ (Fin (dim l + 1)),
      ∃ W ∈ 𝓝 y, {l | (β l '' stdSimplex ℝ (Fin (dim l + 1)) ∩ W).Nonempty}.Finite)
    :
    ∃ f : M₁ → M₂, InjOn f (⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1))) ∧
      (∀ l, f '' (α l '' stdSimplex ℝ (Fin (dim l + 1))) = β l '' stdSimplex ℝ (Fin (dim l + 1))) ∧
      ∀ x ∈ ⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1)),
        ContinuousWithinAt f (⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1))) x ∧
        PAs (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm)
          ((a₁.chartAt x).symm ⁻¹' ⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1))) (a₁.chartAt x x) := by
  let _ := a₁
  let _ := a₂
  choose P r hr using fun l => exBall (dim l) (hcell l).1
  have hbd : ∀ {N : Type} (γ : (l : Λ) → (Fin (dim l + 1) → ℝ) → N) (l : Λ),
      (γ l ∘ Function.invFunOn (r l) (stdSimplex ℝ (Fin (dim l + 1)))) ''
        (r l '' bZ (dim l)) =
        γ l '' {x ∈ stdSimplex ℝ (Fin (dim l + 1)) | ∃ i, x i = 0} := by
    intro N γ l
    rw [image_image]
    exact image_congr fun x hx => by
      simp only [Function.comp_apply, (hr l).1.injOn.leftInvOn_invFunOn hx.1]
  obtain ⟨f, hf, hfim⟩ := Az dim face P P r r
    (fun l => α l ∘ Function.invFunOn (r l) (stdSimplex ℝ (Fin (dim l + 1))))
    (fun l => β l ∘ Function.invFunOn (r l) (stdSimplex ℝ (Fin (dim l + 1))))
    (fun l => α l '' stdSimplex ℝ (Fin (dim l + 1))) (fun l => β l '' stdSimplex ℝ (Fin (dim l + 1)))
    (fun l => (hcell l).1) hr hr (fun l => embInto a₁ (hcell l).2.1 (hr l))
    (fun l => embInto a₂ (hcell l).2.2.1 (hr l))
    (fun l => by rw [image_comp, image_invFun (hr l).1])
    (fun l => by rw [image_comp, image_invFun (hr l).1])
    (fun l m => (Nl l m).1)
    (fun l => by rw [hbd α l]; exact (hcell l).2.2.2.1)
    (fun l => by rw [hbd β l]; exact (hcell l).2.2.2.2)
    (fun l m => (Nl l m).2.1) (fun l m => (Nl l m).2.2) (fun x _ => hLF x) G7
  let _ := a₁
  let _ := a₂
  refine ⟨f, hf.2.1, hfim, fun x hx => ⟨(hf.1 x hx).1, (pas_iff _ _ _).2 (hf.1 x hx).2⟩⟩

end MoiseBridge

open MoiseBridge in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1]
  intro hBS M₁ M₂ _ _ _ _ _ a₁ a₂ Λ dim face α β hcell hpair hLF hLFt
  have _ : Fact nF := ⟨fun n f hf => hBS n f ⟨hf.1, fun x hx => (pas_iff _ _ _).2 (hf.2.1 x hx),
    fun y hy => (pas_iff _ _ _).2 (hf.2.2 y hy)⟩⟩
  exact core2 M₁ M₂ a₁ a₂ Λ dim face α β hcell hpair hLF hLFt
