import OMAStatements.S_mo_269771
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.W.Basic
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Algebra.Module.TransferInstance

/-
Credit: @bigdegenenergy

A finite commutative first factor splits the tensor cone into finitely many
orthogonal copies of Q. The basis condition describes this case intrinsically,
so no change-of-model assumption on the Hilbert tensor product is needed.
-/
namespace OMA.R_mo_269771_R1

open OMA.S_mo_269771
open scoped ComplexOrder NNReal Kronecker

universe u v w

/-- In the commutative case even the closure in the definition is redundant:
each member is a single sum of positive coordinate vectors. -/
def H1 : Prop :=
  ∀ (H K L : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K) (τ : H →ₗ[ℂ] K →ₗ[ℂ] L),
    IsHilbertTensorProduct τ → ∀ (d : ℕ) (e : OrthonormalBasis (Fin d) ℂ H),
    (∀ (m : ℕ) (X : Matrix (Fin m) (Fin m) H), X ∈ P.cone m ↔
      ∀ i, (X.map (fun h => inner ℂ (e i) h)).PosSemidef) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) L), X ∈ tensorCone P Q τ n ↔
      ∃ Y : Fin d → Matrix (Fin n) (Fin n) K, (∀ i, Y i ∈ Q.cone n) ∧
        X = ∑ i, (Y i).map (τ (e i))

/-- The remaining case excludes every unitary coordinatewise PSD model. -/
def H2 : Prop :=
  ∀ (H K L : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K) (τ : H →ₗ[ℂ] K →ₗ[ℂ] L),
    IsHilbertTensorProduct τ →
    (¬ ∃ (d : ℕ) (e : OrthonormalBasis (Fin d) ℂ H),
      ∀ (m : ℕ) (X : Matrix (Fin m) (Fin m) H), X ∈ P.cone m ↔
        ∀ i, (X.map (fun h => inner ℂ (e i) h)).PosSemidef) →
    ∀ n : ℕ, IsSelfDual (tensorCone P Q τ n)

section Coordinates

variable {H : Type u} {K : Type v} {L : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {τ : H →ₗ[ℂ] K →ₗ[ℂ] L} {d m l n : ℕ}

/-- Adjoint coordinate projections. The reconstruction identity extends from
simple tensors to all of L by density. -/
lemma coordinates [CompleteSpace K] [CompleteSpace L] (ht : IsHilbertTensorProduct τ)
    (e : OrthonormalBasis (Fin d) ℂ H) :
    ∃ D : Fin d → L →L[ℂ] K,
      (∀ i x y, inner ℂ (D i x) y = inner ℂ x (τ (e i) y)) ∧
      (∀ i h y, D i (τ h y) = inner ℂ (e i) h • y) ∧
      ∀ x, (∑ i, τ (e i) (D i x)) = x := by
  let T (i : Fin d) : K →L[ℂ] L := (τ (e i)).mkContinuous 1 (by
    intro y
    rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ) (τ (e i) y), ht.inner_tmul,
      e.inner_eq_ite, if_pos rfl, one_mul, ← norm_eq_sqrt_re_inner])
  let D (i : Fin d) := ContinuousLinearMap.adjoint (T i)
  have hd (i : Fin d) (h : H) (y : K) : D i (τ h y) = inner ℂ (e i) h • y := by
    apply ext_inner_right ℂ
    intro z
    change inner ℂ (ContinuousLinearMap.adjoint (T i) (τ h y)) z = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ (τ h y) (τ (e i) z) = _
    rw [ht.inner_tmul, inner_smul_left, inner_conj_symm]
  refine ⟨D, fun i x y => (T i).adjoint_inner_left y x, hd, ?_⟩
  have hc : Continuous (fun x => ∑ i, T i (D i x)) := by fun_prop
  intro z
  refine closure_minimal ?_ (isClosed_eq hc continuous_id) (ht.dense_span z)
  intro x hx
  change (∑ i, T i (D i x)) = x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨h,y⟩, rfl⟩ := hx
    change (∑ i, τ (e i) (D i (τ h y))) = τ h y
    simp only [hd, map_smul]
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using
      congrArg (fun z => τ z y) (e.sum_repr' h)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [map_smul, ← Finset.smul_sum, hx]

end Coordinates

lemma combine : H1 → H2 →
    ∀ (H K L : Type)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K) (τ : H →ₗ[ℂ] K →ₗ[ℂ] L),
      IsHilbertTensorProduct τ → ∀ n : ℕ, IsSelfDual (tensorCone P Q τ n) := by
  intro h₁ h₂ H K L _ _ _ _ _ _ _ _ _ P Q τ ht
  by_cases hp : ∃ (d : ℕ) (e : OrthonormalBasis (Fin d) ℂ H),
      ∀ (m : ℕ) (X : Matrix (Fin m) (Fin m) H), X ∈ P.cone m ↔
        ∀ i, (X.map (fun h => inner ℂ (e i) h)).PosSemidef
  · obtain ⟨d, e, he⟩ := hp
    have hs := h₁ H K L P Q τ ht d e he
    intro n
    unfold IsSelfDual
    ext X
    rw [Set.mem_setOf_eq, hs]
    constructor
    · rintro ⟨Y, hY, rfl⟩ Z hZ
      obtain ⟨W, hW, rfl⟩ := (hs n Z).mp hZ
      have hpos (i : Fin d) : IsNonnegReal (matInner (Y i) (W i)) := by
        have h := hY i
        rw [Q.isSelfDual n] at h
        exact h _ (hW i)
      have heq : matInner (∑ i, (Y i).map (τ (e i))) (∑ i, (W i).map (τ (e i))) =
          ∑ i, matInner (Y i) (W i) := by
        simp [matInner, Matrix.sum_apply, sum_inner, inner_sum, ht.inner_tmul, e.inner_eq_ite,
          ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
        rw [Finset.sum_comm (f := fun i a => ∑ b, inner ℂ (Y i a b) (W i a b))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [heq]
      exact ⟨by simp [Complex.im_sum, fun i => (hpos i).1], by
        rw [Complex.re_sum]; exact Finset.sum_nonneg fun i _ => (hpos i).2⟩
    · intro hx
      obtain ⟨D, ha, _, hr⟩ := coordinates ht e
      refine ⟨fun i => X.map (D i), ?_, ?_⟩
      · intro i
        rw [Q.isSelfDual n]
        intro Y hY
        have hz : (0 : Matrix (Fin n) (Fin n) K) ∈ Q.cone n := by
          rw [Q.isSelfDual n]
          intro z _
          simp [IsNonnegReal, matInner]
        have haxis : Y.map (τ (e i)) ∈ tensorCone P Q τ n := by
          rw [hs]
          refine ⟨fun j => if j = i then Y else 0, fun j => ?_, ?_⟩
          · dsimp only; split <;> assumption
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              ext a b
              simp [hj]
            · simp
        simpa only [matInner, Matrix.map_apply, ha] using hx _ haxis
      · ext a b
        simp only [Matrix.sum_apply, Matrix.map_apply, hr]
  · exact h₂ H K L P Q τ ht hp

/- Small models suffice, even when the original spaces live in unrelated
universes. Close a set of seeds under linear operations, sequential limits
and a chosen separating matrix for every failure of cone membership. -/
section SmallModels
open Filter Topology
variable {H : Type u} {K : Type v} {L : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {τ : H →ₗ[ℂ] K →ₗ[ℂ] L} {m n : ℕ}

lemma closedHull {I : Type} (s : I → H)
    (F : ∀ n, Matrix (Fin n) (Fin n) H → Matrix (Fin n) (Fin n) H) :
    ∃ S : Submodule ℂ H, Small.{0} S ∧ IsClosed (S : Set H) ∧ (∀ i, s i ∈ S) ∧
      ∀ n (X : Matrix (Fin n) (Fin n) H), (∀ i j, X i j ∈ S) → ∀ i j, F n X i j ∈ S := by
  classical
  let J := I ⊕ Unit ⊕ Unit ⊕ ℂ ⊕ Unit ⊕ (Σ n : ℕ, Fin n × Fin n)
  let B : J → Type := Sum.elim (fun _ => Empty) (Sum.elim (fun _ => Empty)
    (Sum.elim (fun _ => Bool) (Sum.elim (fun _ => Unit)
    (Sum.elim (fun _ => ℕ) (fun p => Fin p.1 × Fin p.1)))))
  let op : (Σ j, B j → H) → H
    | ⟨.inl i, _⟩ => s i
    | ⟨.inr (.inl _), _⟩ => 0
    | ⟨.inr (.inr (.inl _)), f⟩ => f false + f true
    | ⟨.inr (.inr (.inr (.inl a))), f⟩ => a • f ()
    | ⟨.inr (.inr (.inr (.inr (.inl _)))), f⟩ => limUnder (atTop : Filter ℕ) (fun i : ℕ => f i)
    | ⟨.inr (.inr (.inr (.inr (.inr ⟨n,i,j⟩)))), f⟩ =>
        F n (Matrix.of fun a b => f (a,b)) i j
  let g := WType.elim H op
  let S : Submodule ℂ H := {
    carrier := Set.range g
    zero_mem' := ⟨WType.mk (.inr (.inl ())) Empty.elim, rfl⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨WType.mk (.inr (.inr (.inl ()))) (Bool.rec x y), rfl⟩
    smul_mem' := by
      rintro a _ ⟨x,rfl⟩
      exact ⟨WType.mk (.inr (.inr (.inr (.inl a)))) (fun _ => x), rfl⟩ }
  refine ⟨S, small_range g, isSeqClosed_iff_isClosed.mp ?_,
    fun i => ⟨WType.mk (.inl i) Empty.elim, rfl⟩, ?_⟩
  · intro f x hf hx
    change ∀ i, ∃ t, g t = f i at hf
    choose t ht using hf
    have eq : f = g ∘ t := (funext ht).symm
    rw [eq] at hx
    exact ⟨WType.mk (.inr (.inr (.inr (.inr (.inl ()))))) t, hx.limUnder_eq⟩
  · intro n X hX i j
    change ∀ a b, ∃ t, g t = X a b at hX
    choose t ht using hX
    have eq : X = Matrix.of fun a b => g (t a b) := Matrix.ext fun a b => (ht a b).symm
    rw [eq]
    exact ⟨WType.mk (.inr (.inr (.inr (.inr (.inr ⟨n,i,j⟩))))) (fun p => t p.1 p.2), rfl⟩

lemma copySpace [CompleteSpace H] (S : Submodule ℂ H) (hs : Small.{0} S)
    (hc : IsClosed (S : Set H)) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℂ A) (_ : CompleteSpace A)
      (i : A →ₗᵢ[ℂ] H), Set.range i = (S : Set H) := by
  let A := Shrink.{0} S
  let e : A ≃ S := (equivShrink S).symm
  letI := e.addCommGroup
  letI := e.module ℂ
  let f : A ≃ₗ[ℂ] S := e.linearEquiv ℂ
  letI := NormedAddCommGroup.induced A S f f.injective
  letI : InnerProductSpace ℂ A := InnerProductSpace.induced f
  let j : A ≃ₗᵢ[ℂ] S := ⟨f, fun _ => rfl⟩
  haveI : CompleteSpace S := hc.completeSpace_coe
  refine ⟨A, inferInstance, inferInstance, j.toIsometryEquiv.completeSpace,
    S.subtypeₗᵢ.comp j.toLinearIsometry, ?_⟩
  ext x
  exact ⟨by rintro ⟨a,rfl⟩; exact (j a).property,
    fun hx => ⟨j.symm ⟨x,hx⟩, congrArg Subtype.val (j.apply_symm_apply ⟨x,hx⟩)⟩⟩

lemma pullMatrix {A : Type*} (i : A → H) (X : Matrix (Fin n) (Fin n) H)
    (hx : ∀ a b, X a b ∈ Set.range i) : ∃ Y : Matrix (Fin n) (Fin n) A, Y.map i = X := by
  choose f hf using hx
  exact ⟨Matrix.of f, Matrix.ext hf⟩

lemma smallFactor [CompleteSpace H] (P : HilbertSpaceOverRPlus H) {I : Type} (s : I → H) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℂ A) (_ : CompleteSpace A)
      (i : A →ₗᵢ[ℂ] H) (R : HilbertSpaceOverRPlus A), (∀ t, s t ∈ Set.range i) ∧
      ∀ n (X : Matrix (Fin n) (Fin n) A), X ∈ R.cone n ↔ X.map i ∈ P.cone n := by
  classical
  have hw (n : ℕ) (X : Matrix (Fin n) (Fin n) H) :
      ∃ Y ∈ P.cone n, IsNonnegReal (matInner X Y) → X ∈ P.cone n := by
    by_cases hx : X ∈ P.cone n
    · exact ⟨X,hx,fun _ => hx⟩
    rw [P.isSelfDual n, Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨Y,hY,h⟩ := hx
    exact ⟨Y,hY,fun h' => (h h').elim⟩
  choose F hF hf using hw
  obtain ⟨S,hs,hc,hseed,hclose⟩ := closedHull s F
  obtain ⟨A,instA,ipA,cA,i,hi⟩ := copySpace S hs hc
  refine ⟨A,instA,ipA,cA,i,⟨fun n => {X | X.map i ∈ P.cone n}, ?_, ?_⟩,
    fun t => hi.symm ▸ hseed t, fun _ _ => Iff.rfl⟩
  · intro n
    ext X
    have eq (Y : Matrix (Fin n) (Fin n) A) : matInner (X.map i) (Y.map i) = matInner X Y := by
      simp [matInner]
    constructor
    · intro hx Y hy
      change X.map i ∈ P.cone n at hx
      rw [P.isSelfDual n] at hx
      rw [← eq]
      exact hx _ hy
    · intro hx
      obtain ⟨Y,hY⟩ := pullMatrix i (F n (X.map i)) (by
        rw [hi]
        apply hclose
        intro a b
        change i (X a b) ∈ (S : Set H)
        rw [← hi]; exact Set.mem_range_self _)
      apply hf n (X.map i)
      rw [← hY, eq]
      exact hx Y (show Y.map i ∈ P.cone n by rw [hY]; exact hF _ _)
  · intro n m f h X hx
    change (ampl f X).map i ∈ P.cone m
    have eq : (ampl f X).map i = ampl f (X.map i) := by
      ext a b; simp [ampl, map_sum]
    rw [eq]
    exact P.mapsTo n m f h hx

variable {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]

lemma smallTensor [CompleteSpace L] (ht : IsHilbertTensorProduct τ)
    (i : A →ₗᵢ[ℂ] H) (j : B →ₗᵢ[ℂ] K) :
    ∃ (C : Type) (_ : NormedAddCommGroup C) (_ : InnerProductSpace ℂ C) (_ : CompleteSpace C)
      (k : C →ₗᵢ[ℂ] L) (σ : A →ₗ[ℂ] B →ₗ[ℂ] C), IsHilbertTensorProduct σ ∧
      (∀ a b, k (σ a b) = τ (i a) (j b)) ∧
      Set.range k = closure (Submodule.span ℂ
        (Set.range fun p : A × B => τ (i p.1) (j p.2)) : Set L) := by
  let t : A × B → L := fun p => τ (i p.1) (j p.2)
  let S := (Submodule.span ℂ (Set.range t)).topologicalClosure
  obtain ⟨U,hU,hc,htU,_⟩ := closedHull t (fun _ X => X)
  have hSU : S ≤ U := by
    apply closure_minimal _ hc
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr htU)
  have hs : Small.{0} S := small_of_injective (Submodule.inclusion_injective hSU)
  obtain ⟨C,na,ip,cp,k,hk⟩ := copySpace S hs isClosed_closure
  have hr (a : A) (b : B) : ∃ c, k c = τ (i a) (j b) := by
    change t (a,b) ∈ Set.range k
    rw [hk, show (S : Set L) = _ from Submodule.topologicalClosure_coe _]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self (a,b)))
  choose f hf using hr
  let σ : A →ₗ[ℂ] B →ₗ[ℂ] C := {
    toFun := fun a => {
      toFun := f a
      map_add' := by intros; apply k.injective; simp [hf]
      map_smul' := by intros; apply k.injective; simp [hf] }
    map_add' := by intros; ext; apply k.injective; simp [hf]
    map_smul' := by intros; ext; apply k.injective; simp [hf] }
  have he : ∀ a b, k (σ a b) = τ (i a) (j b) := hf
  refine ⟨C,na,ip,cp,k,σ,⟨?_,?_⟩,he,hk⟩
  · intro a a' b b'
    rw [← k.inner_map_map, he, he, ht.inner_tmul, i.inner_map_map, j.inner_map_map]
  · intro x
    rw [k.isometry.isEmbedding.closure_eq_preimage_closure_image, Set.mem_preimage]
    change k x ∈ closure (((Submodule.span ℂ (Set.range fun p : A × B => σ p.1 p.2)).map
      k.toLinearMap : Submodule ℂ L) : Set L)
    rw [Submodule.map_span, ← Set.range_comp]
    have eq : k.toLinearMap ∘ (fun p : A × B => σ p.1 p.2) = t := funext fun p => he p.1 p.2
    rw [eq]
    change k x ∈ (S : Set L)
    rw [← hk]; exact Set.mem_range_self _

/-- Countably many finite supports suffice to approximate any given vector. -/
lemma support (ht : IsHilbertTensorProduct τ) (x : L) :
    ∃ (I : Type) (a : I → H) (b : I → K),
      x ∈ closure (Submodule.span ℂ (Set.range fun r => τ (a r) (b r)) : Set L) := by
  classical
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (ht.dense_span x)
  choose T hT hm using fun n => Submodule.mem_span_finite_of_mem_span (hu n)
  let I := Σ n, Fin (T n).card
  let f (r : I) : L := (T r.1).equivFin.symm r.2
  have hf (r : I) : ∃ p : H × K, τ p.1 p.2 = f r :=
    hT r.1 ((T r.1).equivFin.symm r.2).property
  choose p hp using hf
  refine ⟨I,fun r => (p r).1,fun r => (p r).2,mem_closure_iff_seq_limit.mpr ⟨u,?_,hl⟩⟩
  intro n
  refine Submodule.span_mono ?_ (hm n)
  intro y hy
  refine ⟨⟨n,(T n).equivFin ⟨y,hy⟩⟩, ?_⟩
  simp [hp, f]

lemma amplMap {σ : A →ₗ[ℂ] B →ₗ[ℂ] C}
    (i : A →ₗᵢ[ℂ] H) (j : B →ₗᵢ[ℂ] K) (k : C →ₗᵢ[ℂ] L)
    (he : ∀ a b, k (σ a b) = τ (i a) (j b)) {l : ℕ}
    (X : Matrix (Fin m) (Fin m) A) (Y : Matrix (Fin l) (Fin l) B)
    (f : Matrix (Fin (m*l)) (Fin (m*l)) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (ampl f (tmulMat σ X Y)).map k = ampl f (tmulMat τ (X.map i) (Y.map j)) := by
  ext a b; simp [ampl, tmulMat, map_sum, he]

lemma coneMap {σ : A →ₗ[ℂ] B →ₗ[ℂ] C}
    (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K)
    (R : HilbertSpaceOverRPlus A) (T : HilbertSpaceOverRPlus B)
    (i : A →ₗᵢ[ℂ] H) (j : B →ₗᵢ[ℂ] K) (k : C →ₗᵢ[ℂ] L)
    (hi : ∀ n (X : Matrix (Fin n) (Fin n) A), X ∈ R.cone n ↔ X.map i ∈ P.cone n)
    (hj : ∀ n (X : Matrix (Fin n) (Fin n) B), X ∈ T.cone n ↔ X.map j ∈ Q.cone n)
    (he : ∀ a b, k (σ a b) = τ (i a) (j b))
    (X : Matrix (Fin n) (Fin n) C) (hx : X ∈ tensorCone R T σ n) :
    X.map k ∈ tensorCone P Q τ n := by
  have hc : Continuous (fun Z : Matrix (Fin n) (Fin n) C => Z.map k) := by
    apply continuous_matrix; intro a b; simp only [Matrix.map_apply]; fun_prop
  unfold tensorCone at *
  refine closure_mono ?_ (image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hx))
  rintro _ ⟨Z,hZ,rfl⟩
  dsimp only
  induction hZ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,l,x,y,f,hx,hy,hf,rfl⟩ := hz
    exact Submodule.subset_span ⟨m,l,x.map i,y.map j,f,(hi m x).mp hx,(hj l y).mp hy,hf,
      amplMap i j k he x y f⟩
  | zero =>
    rw [show (0 : Matrix (Fin n) (Fin n) C).map k = 0 by ext; simp]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show (x+y).map k = x.map k + y.map k by ext; simp]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show (a • x).map k = a • x.map k by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, NNReal.smul_def]
      exact (k.toLinearMap.restrictScalars ℝ).map_smul _ _]
    exact Submodule.smul_mem _ a hx

/-- Testing nonnegativity on generators suffices for their closed positive span. -/
lemma testSpan {s : Set (Matrix (Fin n) (Fin n) L)} {Y : Matrix (Fin n) (Fin n) L}
    (h : ∀ Z ∈ s, IsNonnegReal (matInner Z Y))
    {X : Matrix (Fin n) (Fin n) L} (hx : X ∈ closure (Submodule.span ℝ≥0 s : Set _)) :
    IsNonnegReal (matInner X Y) := by
  have hc : Continuous (fun Z => matInner Z Y) := by unfold matInner; fun_prop
  have hcl : IsClosed {Z | IsNonnegReal (matInner Z Y)} :=
    (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  refine closure_minimal ?_ hcl hx
  intro Z hz
  change IsNonnegReal (matInner Z Y)
  induction hz using Submodule.span_induction with
  | mem z hZ => exact h z hZ
  | zero => simp [matInner, IsNonnegReal]
  | add x y _ _ hx hy =>
    rw [show matInner (x+y) Y = matInner x Y + matInner y Y by
      simp [matInner, inner_add_left, Finset.sum_add_distrib]]
    exact ⟨by simp [hx.1,hy.1], add_nonneg hx.2 hy.2⟩
  | smul a x _ hx =>
    have hr (z : L) : a • z = ((a : ℝ) : ℂ) • z :=
      (IsScalarTower.algebraMap_smul ℂ (a : ℝ) z).symm
    rw [show matInner (a • x) Y = ((a : ℝ) : ℂ) * matInner x Y by
      simp only [matInner, Matrix.smul_apply, hr, inner_smul_left, Complex.conj_ofReal,
        Finset.mul_sum]]
    constructor
    · simp [hx.1]
    · simpa using mul_nonneg a.coe_nonneg hx.2

lemma flipTest {X Y : Matrix (Fin n) (Fin n) L} (h : IsNonnegReal (matInner X Y)) :
    IsNonnegReal (matInner Y X) := by
  have e : matInner Y X = star (matInner X Y) := by
    simp [matInner, star_sum, Complex.star_def, inner_conj_symm]
  rw [e]
  simpa [IsNonnegReal, Complex.star_def] using h

end SmallModels

theorem main : H1 → H2 → type_of% @OMA.S_mo_269771.main := by
  intro h₁ h₂ H K L _ _ _ _ _ _ _ _ _ P Q τ ht n
  have hs := combine h₁ h₂
  unfold IsSelfDual
  ext X
  constructor
  · -- Two generators fit in a common small tensor product.
    intro hx Y hy
    refine testSpan ?_ hx
    rintro _ ⟨m,l,x,y,f,hx,hy',hf,rfl⟩
    apply flipTest
    refine testSpan ?_ hy
    rintro _ ⟨p,q,z,w,g,hz,hw,hg,rfl⟩
    obtain ⟨A,na,ia,ca,i,R,si,hi⟩ := smallFactor P
      (Sum.elim (fun r : Fin m × Fin m => x r.1 r.2) (fun r : Fin p × Fin p => z r.1 r.2))
    obtain ⟨B,nb,ib,cb,j,T,sj,hj⟩ := smallFactor Q
      (Sum.elim (fun r : Fin l × Fin l => y r.1 r.2) (fun r : Fin q × Fin q => w r.1 r.2))
    obtain ⟨C,nc,ic,cc,k,σ,hσ,he,_⟩ := smallTensor ht i j
    obtain ⟨x',rfl⟩ := pullMatrix i x (fun a b => si (.inl (a,b)))
    obtain ⟨y',rfl⟩ := pullMatrix j y (fun a b => sj (.inl (a,b)))
    obtain ⟨z',rfl⟩ := pullMatrix i z (fun a b => si (.inr (a,b)))
    obtain ⟨w',rfl⟩ := pullMatrix j w (fun a b => sj (.inr (a,b)))
    have hX : ampl f (tmulMat σ x' y') ∈ tensorCone R T σ n :=
      subset_closure (Submodule.subset_span ⟨m,l,x',y',f,(hi _ _).mpr hx,(hj _ _).mpr hy',hf,rfl⟩)
    have hY : ampl g (tmulMat σ z' w') ∈ tensorCone R T σ n :=
      subset_closure (Submodule.subset_span ⟨p,q,z',w',g,(hi _ _).mpr hz,(hj _ _).mpr hw,hg,rfl⟩)
    rw [hs A B C R T σ hσ n] at hY
    rw [← amplMap i j k he, ← amplMap i j k he]
    simpa only [matInner, Matrix.map_apply, k.inner_map_map] using hY _ hX
  · -- Conversely, one small model contains the whole matrix being tested.
    intro hx
    choose I a b hab using fun r s => support ht (X r s)
    let J := Σ r s, I r s
    obtain ⟨A,na,ia,ca,i,R,si,hi⟩ := smallFactor P (fun t : J => a t.1 t.2.1 t.2.2)
    obtain ⟨B,nb,ib,cb,j,T,sj,hj⟩ := smallFactor Q (fun t : J => b t.1 t.2.1 t.2.2)
    obtain ⟨C,nc,ic,cc,k,σ,hσ,he,hk⟩ := smallTensor ht i j
    have hr (r s : Fin n) : X r s ∈ Set.range k := by
      rw [hk]
      refine closure_mono (Submodule.span_mono ?_) (hab r s)
      rintro _ ⟨t,rfl⟩
      obtain ⟨u,hu⟩ := si ⟨r,s,t⟩
      obtain ⟨v,hv⟩ := sj ⟨r,s,t⟩
      exact ⟨(u,v), by dsimp at hu hv ⊢; rw [hu,hv]⟩
    obtain ⟨Z,rfl⟩ := pullMatrix k X hr
    apply coneMap P Q R T i j k hi hj he Z
    rw [hs A B C R T σ hσ n]
    intro W hw
    simpa only [matInner, Matrix.map_apply, k.inner_map_map] using
      hx _ (coneMap P Q R T i j k hi hj he W hw)

end OMA.R_mo_269771_R1
