import OMAStatements.S_mo_403325
import Mathlib

-- Reduction mo-403325.R1 of Hereditarily primary Banach spaces
-- Credit: @minimumnz
/-!
The decomposable case follows the argument by S. Argyros in his answer at
https://mathoverflow.net/questions/403325 . In a split E × F, compare E to
each closed infinite-dimensional G inside F by applying primeness to E × G.

The reduction to separable spaces does not assume an ambient decomposition.
Failure of a uniform distortion estimate on finite sets would produce countably
many counterexamples, all lying in a single separable closed span. Extend
the local maps algebraically and take pointwise limits of the induced forms
along a fine ultrafilter. The two distortion bounds ensure definiteness and
equivalence of norms. Thus no separability assumption is lost in the conclusion.
-/

namespace OMA.R_mo_403325_R1

open OMA.S_mo_403325 Topology Filter Set TopologicalSpace
open scoped InnerProductSpace ComplexConjugate

section
variable {𝕜 X E F : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

lemma retract_iso [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]
    (iso : E ≃L[𝕜] X) (prime : IsPrimeSpace 𝕜 X)
    (i : F →L[𝕜] E) (r : E →L[𝕜] F) (hi : Function.LeftInverse r i)
    (inf : ¬ FiniteDimensional 𝕜 F) : Nonempty (F ≃L[𝕜] E) := by
  let j := iso.toContinuousLinearMap.comp i
  have left : j.HasLeftInverse := by
    refine ⟨r.comp iso.symm.toContinuousLinearMap,?_⟩
    intro y
    change r (iso.symm (iso (i y))) = y
    rw [iso.symm_apply_apply,hi y]
  let e : F ≃L[𝕜] j.range :=
    ContinuousLinearMap.equivRange left.leftInverse_leftInverse.injective left.isClosed_range
  have dim : ¬ FiniteDimensional 𝕜 j.range := by
    intro hd
    exact inf (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  obtain ⟨f⟩ := prime j.range left.closedComplemented_range dim
  exact ⟨(e.trans f).trans iso.symm⟩

lemma prime_embedded [CompleteSpace X] [CompleteSpace E]
    (hp : IsHereditarilyPrime 𝕜 X) (i : E →L[𝕜] X)
    (ic : IsClosedEmbedding i) (inf : ¬ FiniteDimensional 𝕜 E) : IsPrimeSpace 𝕜 E := by
  have closed : IsClosed (i.range : Set X) := ic.isClosed_range
  have : CompleteSpace i.range := closed.completeSpace_coe
  let e : E ≃L[𝕜] i.range := ContinuousLinearMap.equivRange ic.injective ic.isClosed_range
  have dim : ¬ FiniteDimensional 𝕜 i.range := by
    intro h
    exact inf (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  intro Y hy ny
  have : CompleteSpace Y := hy.isClosed.completeSpace_coe
  obtain ⟨r,hr⟩ := hy
  exact retract_iso e (hp i.range closed dim) Y.subtypeL r hr ny

lemma inherited [CompleteSpace X] (hp : IsHereditarilyPrime 𝕜 X)
    (V : Submodule 𝕜 X) (hV : IsClosed (V : Set X)) : IsHereditarilyPrime 𝕜 V := by
  have : CompleteSpace V := hV.completeSpace_coe
  intro W hW dim
  have : CompleteSpace W := hW.completeSpace_coe
  exact prime_embedded hp (V.subtypeL.comp W.subtypeL)
    ((V.isClosedEmbedding_subtype hV).comp (W.isClosedEmbedding_subtype hW)) dim

lemma factors [CompleteSpace E] [CompleteSpace F] (hp : IsPrimeSpace 𝕜 (E × F))
    (ne : ¬ FiniteDimensional 𝕜 E) (nf : ¬ FiniteDimensional 𝕜 F) :
    Nonempty (E ≃L[𝕜] F) := by
  obtain ⟨e⟩ := retract_iso (ContinuousLinearEquiv.refl 𝕜 (E × F)) hp
    (ContinuousLinearMap.inl 𝕜 E F) (ContinuousLinearMap.fst 𝕜 E F) (fun _ => rfl) ne
  obtain ⟨f⟩ := retract_iso (ContinuousLinearEquiv.refl 𝕜 (E × F)) hp
    (ContinuousLinearMap.inr 𝕜 E F) (ContinuousLinearMap.snd 𝕜 E F) (fun _ => rfl) nf
  exact ⟨e.trans f.symm⟩

lemma argyros [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]
    (hp : IsHereditarilyPrime 𝕜 X) (e : X ≃L[𝕜] (E × F))
    (ne : ¬ FiniteDimensional 𝕜 E) (nf : ¬ FiniteDimensional 𝕜 F) :
    Nonempty (X ≃L[𝕜] F) ∧
    ∀ W : Submodule 𝕜 F, IsClosed (W : Set F) → ¬ FiniteDimensional 𝕜 W →
      Nonempty (W ≃L[𝕜] F) := by
  have go {G : Type} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      (j : G →L[𝕜] F) (hj : IsClosedEmbedding j) (ng : ¬ FiniteDimensional 𝕜 G) :
      Nonempty (E ≃L[𝕜] G) := by
    let i := e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id 𝕜 E).prodMap j)
    have ic : IsClosedEmbedding i :=
      e.symm.toHomeomorph.isClosedEmbedding.comp (IsClosedEmbedding.id.prodMap hj)
    have d : ¬ FiniteDimensional 𝕜 (E × G) := by
      intro h
      exact ne (FiniteDimensional.of_injective (LinearMap.inl 𝕜 E G)
        (fun a b h => congrArg Prod.fst h))
    exact factors (prime_embedded hp i ic d) ne ng
  obtain ⟨ef⟩ := go (ContinuousLinearMap.id 𝕜 F) IsClosedEmbedding.id nf
  have nx : ¬ FiniteDimensional 𝕜 X := by
    intro h
    let i := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl 𝕜 E F)
    exact ne (FiniteDimensional.of_injective i (fun a b t => congrArg Prod.fst (e.symm.injective t)))
  have prime := prime_embedded hp (ContinuousLinearMap.id 𝕜 X) IsClosedEmbedding.id nx
  obtain ⟨fx⟩ := retract_iso e.symm prime (ContinuousLinearMap.inr 𝕜 E F)
    (ContinuousLinearMap.snd 𝕜 E F) (fun _ => rfl) nf
  refine ⟨⟨e.trans fx.symm⟩,?_⟩
  intro W hc nw
  have : CompleteSpace W := hc.completeSpace_coe
  obtain ⟨ew⟩ := go W.subtypeL (W.isClosedEmbedding_subtype hc) nw
  exact ⟨ew.symm.trans ef⟩

lemma equip {𝕜 X H : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (e : X ≃ₗ[𝕜] H) (K : ℝ)
    (hi : ∀ x : X, ‖e x‖ ≤ K*‖x‖) (lo : ∀ x : X, ‖x‖ ≤ K*‖e x‖) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  let r := e.toContinuousLinearEquivOfBounds K K hi (by
    intro x
    simpa only [e.apply_symm_apply] using lo (e.symm x))
  let u : X ≃ᵤ H := {
    toEquiv := e.toEquiv
    uniformContinuous_toFun := r.lipschitz.uniformContinuous
    uniformContinuous_invFun := r.symm.lipschitz.uniformContinuous }
  exact ⟨H,_,_,u.completeSpace_iff.mp inferInstance,⟨r⟩⟩

lemma renorm {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (K : ℝ) (hk : 0<K)
    (c : InnerProductSpace.Core 𝕜 X)
    (hi : ∀ x : X, RCLike.re (c.inner x x) ≤ (K*‖x‖)^2)
    (lo : ∀ x : X, ‖x‖^2 ≤ K^2 * RCLike.re (c.inner x x)) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  refine @equip 𝕜 X X _ _ _ _ (@InnerProductSpace.Core.toNormedAddCommGroup 𝕜 X _ _ _ c)
    (InnerProductSpace.ofCore c.toCore) (LinearEquiv.refl 𝕜 X) K ?_ ?_
  · intro x
    change Real.sqrt (RCLike.re (c.inner x x)) ≤ K*‖x‖
    exact (Real.sqrt_le_left (by positivity)).mpr (hi x)
  · intro x
    change ‖x‖ ≤ K * Real.sqrt (RCLike.re (c.inner x x))
    have h0 := lo x
    have eq := Real.sq_sqrt (c.re_inner_nonneg x)
    have h1 : ‖x‖^2 ≤ (K * Real.sqrt (RCLike.re (c.inner x x)))^2 := by
      rw [mul_pow,eq]
      exact h0
    exact le_of_sq_le_sq h1 (by positivity)


lemma uniform (hs : ∀ V : Submodule 𝕜 X, IsClosed (V : Set X) →
    SeparableSpace V →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (V ≃L[𝕜] Y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : Finset X, ∃ b : PreInnerProductSpace.Core 𝕜 X,
      (∀ x ∈ s, ∀ y ∈ s, ‖b.inner x y‖ ≤ (K*‖x‖)*(K*‖y‖)) ∧
      (∀ x ∈ s, ‖x‖^2 ≤ K^2 * RCLike.re (b.inner x x)) := by
  classical
  by_contra! bad
  have each (k : ℕ) := bad (k+1) (by positivity)
  choose s fail using each
  let S := ⋃ k : ℕ, (s k : Set X)
  have count : S.Countable := Set.countable_iUnion (fun i => (s i).countable_toSet)
  let V := (Submodule.span 𝕜 S).topologicalClosure
  have sep : IsSeparable (V : Set X) := count.isSeparable.span.closure
  obtain ⟨Y,yn,yi,yc,⟨e⟩⟩ := hs V (Submodule.isClosed_topologicalClosure _) sep.separableSpace
  obtain ⟨g,hg⟩ := e.toLinearEquiv.toLinearMap.exists_extend
  let b : PreInnerProductSpace.Core 𝕜 X := {
    inner := fun x y => ⟪g x,g y⟫_𝕜
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
  obtain ⟨k,hk⟩ := exists_nat_gt (max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖)
  have l : ‖e.toContinuousLinearMap‖ ≤ (k:ℝ)+1 := by have := (max_lt_iff.mp hk).1;linarith
  have r : ‖e.symm.toContinuousLinearMap‖ ≤ (k:ℝ)+1 := by have := (max_lt_iff.mp hk).2;linarith
  have mem {x : X} (h : x ∈ s k) : x ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k,h⟩))
  have eq {x : X} (h : x ∈ s k) : g x = e ⟨x,mem h⟩ :=
    DFunLike.congr_fun hg ⟨x,mem h⟩
  have upper {x : X} (h : x ∈ s k) : ‖g x‖ ≤ (k+1:ℝ)*‖x‖ := by
    rw [eq h]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  have lower {x : X} (h : x ∈ s k) : ‖x‖ ≤ (k+1:ℝ)*‖g x‖ := by
    have f : ‖e.symm (g x)‖ ≤ (k+1:ℝ)*‖g x‖ :=
      (e.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right r (norm_nonneg _))
    rw [eq h,e.symm_apply_apply] at f
    rwa [eq h]
  have u : ∀ x ∈ s k, ∀ y ∈ s k, ‖b.inner x y‖ ≤ ((k:ℝ)+1)*‖x‖*(((k:ℝ)+1)*‖y‖) := by
    intro x hx y hy
    exact (norm_inner_le_norm (𝕜:=𝕜) (g x) (g y)).trans
      (mul_le_mul (upper hx) (upper hy) (norm_nonneg _) (by positivity))
  obtain ⟨x,hx,lt⟩ := fail k b u
  change ((k:ℝ)+1)^2 * RCLike.re ⟪g x,g x⟫_𝕜 < ‖x‖^2 at lt
  rw [inner_self_eq_norm_sq,←mul_pow] at lt
  exact lt.not_ge (pow_le_pow_left₀ (norm_nonneg _) (lower hx) 2)


lemma separated [CompleteSpace X] (hs : ∀ V : Submodule 𝕜 X, IsClosed (V : Set X) →
    SeparableSpace V →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (V ≃L[𝕜] Y)) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  classical
  obtain ⟨K,hk,localB⟩ := uniform hs
  choose b hb using localB
  let U : Ultrafilter (Finset X) := Ultrafilter.of atTop
  let L := (U : Filter (Finset X))
  have ev (x : X) : ∀ᶠ s in L, x ∈ s :=
    (eventually_ge_atTop ({x} : Finset X) |>.filter_mono (Ultrafilter.of_le _)).mono
      (fun _ h => h (Finset.mem_singleton_self _))
  let f := fun (x y : X) (s : Finset X) => (b s).inner x y
  have upper (x y : X) : ∀ᶠ s in L, ‖f x y s‖ ≤ (K*‖x‖)*(K*‖y‖) := by
    filter_upwards [ev x,ev y] with s hx hy
    exact (hb s).1 x hx y hy
  have conv (x y : X) : ∃ t : 𝕜, Tendsto (f x y) L (𝓝 t) := by
    have cmp := isCompact_closedBall (0:𝕜) ((K*‖x‖)*(K*‖y‖))
    obtain ⟨t,_,ht⟩ := cmp.ultrafilter_le_nhds (U.map (f x y)) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (upper x y).mono (fun s h => by simpa only [mem_preimage,Metric.mem_closedBall,
        dist_zero_right] using h))
    exact ⟨t,by rw [Ultrafilter.coe_map] at ht;exact ht⟩
  choose a ha using conv
  have up (x : X) : RCLike.re (a x x) ≤ (K*‖x‖)^2 := by
    rw [sq]
    exact (RCLike.re_le_norm _).trans (le_of_tendsto (ha x x).norm (upper x x))
  have low (x : X) : ‖x‖^2 ≤ K^2 * RCLike.re (a x x) := by
    apply ge_of_tendsto (tendsto_const_nhds.mul
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x)))
    filter_upwards [ev x] with s hx
    exact (hb s).2 x hx
  let c : InnerProductSpace.Core 𝕜 X := {
    inner := a
    conj_inner_symm := fun x y => tendsto_nhds_unique_of_eventuallyEq
      (RCLike.continuous_conj.continuousAt.tendsto.comp (ha y x)) (ha x y)
      (Eventually.of_forall fun s => (b s).conj_inner_symm x y)
    re_inner_nonneg := fun x => ge_of_tendsto
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x))
      (Eventually.of_forall fun s => (b s).re_inner_nonneg x)
    add_left := fun x y z => tendsto_nhds_unique_of_eventuallyEq
      (ha (x+y) z) ((ha x z).add (ha y z))
      (Eventually.of_forall fun s => (b s).add_left x y z)
    smul_left := fun x y r => tendsto_nhds_unique_of_eventuallyEq
      (ha (r • x) y) (tendsto_const_nhds.mul (ha x y))
      (Eventually.of_forall fun s => (b s).smul_left x y r)
    definite := fun x h => by
      have d := low x
      rw [h,map_zero,mul_zero] at d
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x]) }
  exact renorm K hk c up low

end

/-- The homogeneous Banach space theorem, in its separable form. -/
def H1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [SeparableSpace Y],
    ¬ FiniteDimensional 𝕜 Y →
    (∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → ¬ FiniteDimensional 𝕜 Z →
      Nonempty (Z ≃L[𝕜] Y)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (Y ≃L[𝕜] H)

/-- Exclude a separable infinite-dimensional hereditarily prime space
    with no decomposition into two infinite-dimensional factors. -/
def H2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [SeparableSpace Y],
    ¬ FiniteDimensional 𝕜 Y → IsHereditarilyPrime 𝕜 Y →
    ∃ V W : Submodule 𝕜 Y, IsClosed (V : Set Y) ∧ IsClosed (W : Set Y) ∧
      ¬ FiniteDimensional 𝕜 V ∧ ¬ FiniteDimensional 𝕜 W ∧
      Nonempty (Y ≃L[𝕜] (V × W))

theorem main : H1 → H2 → type_of% @OMA.S_mo_403325.main := by
  intro h1 h2 𝕜 _ X _ _ _ hp
  apply separated (𝕜:=𝕜)
  intro Y closed sep
  have : CompleteSpace Y := closed.completeSpace_coe
  by_cases hd : FiniteDimensional 𝕜 Y
  · let H := EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 Y))
    have e : Module.finrank 𝕜 Y = Module.finrank 𝕜 H := by simp [H]
    exact ⟨H,_,_,inferInstance,⟨ContinuousLinearEquiv.ofFinrankEq e⟩⟩
  have hy := inherited hp Y closed
  obtain ⟨V,W,cv,cw,nv,nw,⟨e⟩⟩ := h2 𝕜 Y hd hy
  have : CompleteSpace V := cv.completeSpace_coe
  have : CompleteSpace W := cw.completeSpace_coe
  obtain ⟨⟨f⟩,hom⟩ := argyros hy e nv nw
  obtain ⟨H,hn,hi,hc,⟨g⟩⟩ := h1 𝕜 W nw hom
  exact ⟨H,hn,hi,hc,⟨f.trans g⟩⟩

end OMA.R_mo_403325_R1
