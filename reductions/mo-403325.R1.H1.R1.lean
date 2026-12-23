import OMAReductions.R_mo_403325_R1

-- Reduction mo-403325.R1.H1.R1 of step mo-403325.R1.H1
-- Credit: @qixingyiguan
/-!
The first remaining step asks for one unconditional basic subspace in a
homogeneous space. Homogeneity transports its biorthogonal expansion
to every closed infinite-dimensional subspace. The second step has no
homogeneity hypothesis and asks only for uniform finite-dimensional estimates.

We turn the estimates into a single Hilbert norm by extending each local
map algebraically, then passing to a fine ultrafilter. The compactness
argument below is adapted from @minimumnz's separated in mo-403325.R1.
-/
namespace OMA.R_mo_403325_R1_H1_R1

open Topology Filter Set TopologicalSpace
open scoped InnerProductSpace ComplexConjugate

def H1 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [SeparableSpace X], ¬ FiniteDimensional 𝕜 X →
    (∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
      Nonempty (Z ≃L[𝕜] X)) →
    ∃ V : Submodule 𝕜 X, IsClosed (V : Set X) ∧ ¬ FiniteDimensional 𝕜 V ∧
      ∃ (u : ℕ → V) (φ : ℕ → V →L[𝕜] 𝕜),
        (∀ i j, φ i (u j) = if i = j then 1 else 0) ∧
        ∀ v : V, HasSum (fun i => φ i v • u i) v

def H2 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [SeparableSpace X], ¬ FiniteDimensional 𝕜 X →
    (∀ V : Submodule 𝕜 X, IsClosed (V : Set X) → ¬ FiniteDimensional 𝕜 V →
      ∃ (u : ℕ → V) (φ : ℕ → V →L[𝕜] 𝕜),
        (∀ i j, φ i (u j) = if i = j then 1 else 0) ∧
        ∀ v : V, HasSum (fun i => φ i v • u i) v) →
    ∃ K : ℝ, 0 < K ∧ ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E →
      ∃ (n : ℕ) (T : E →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
        ∀ x : E, ‖T x‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖T x‖

private theorem transportBasis {𝕜 V W : Type} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (u : ℕ → V) (φ : ℕ → V →L[𝕜] 𝕜)
    (h : ∀ i j, φ i (u j) = if i = j then 1 else 0)
    (hs : ∀ v : V, HasSum (fun i => φ i v • u i) v) :
    ∃ (b : ℕ → W) (ψ : ℕ → W →L[𝕜] 𝕜),
      (∀ i j, ψ i (b j) = if i = j then 1 else 0) ∧
      ∀ w : W, HasSum (fun i => ψ i w • b i) w := by
  refine ⟨fun j => e (u j), fun i => (φ i).comp e.symm.toContinuousLinearMap, ?_, ?_⟩
  · intro i j
    change φ i (e.symm (e (u j))) = _
    rw [e.symm_apply_apply, h]
  · intro w
    change HasSum (fun i => φ i (e.symm w) • e (u i)) w
    have t : HasSum (fun i => e (φ i (e.symm w) • u i)) w :=
      (e.hasSum (f := fun i => φ i (e.symm w) • u i)).2 (hs (e.symm w))
    simpa only [map_smul] using t

theorem main : H1 → H2 → OMA.R_mo_403325_R1.H1 := by
  classical
  intro one localEst 𝕜 _ X _ _ _ _ inf hom
  obtain ⟨V,cv,nv,u,φ,h,hs⟩ := one 𝕜 X inf hom
  obtain ⟨i⟩ := hom V cv nv
  obtain ⟨K,hk,localMaps⟩ := localEst 𝕜 X inf (by
    intro W cw nw
    obtain ⟨j⟩ := hom W cw nw
    exact transportBasis (i.trans j.symm) u φ h hs)
  have localB (s : Finset X) : ∃ b : PreInnerProductSpace.Core 𝕜 X,
      (∀ x ∈ s, ∀ y ∈ s, ‖b.inner x y‖ ≤ (K*‖x‖)*(K*‖y‖)) ∧
      (∀ x ∈ s, ‖x‖^2 ≤ K^2 * RCLike.re (b.inner x x)) := by
    let E := Submodule.span 𝕜 (s : Set X)
    obtain ⟨n,T,hT⟩ := localMaps E (FiniteDimensional.span_of_finite 𝕜 s.finite_toSet)
    obtain ⟨g,hg⟩ := T.exists_extend
    have bounds (x : X) (hx : x ∈ s) :
        ‖g x‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖g x‖ := by
      let v : E := ⟨x, Submodule.subset_span hx⟩
      have eq : g x = T v := DFunLike.congr_fun hg v
      rw [eq]
      exact hT v
    let b : PreInnerProductSpace.Core 𝕜 X := {
      inner := fun x y => ⟪g x,g y⟫_𝕜
      conj_inner_symm := fun x y => inner_conj_symm _ _
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y z => by rw [map_add,inner_add_left]
      smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
    refine ⟨b, ?_, ?_⟩
    · intro x hx y hy
      exact (norm_inner_le_norm (𝕜:=𝕜) (g x) (g y)).trans
        (mul_le_mul (bounds x hx).1 (bounds y hy).1 (norm_nonneg _) (by positivity))
    · intro x hx
      change ‖x‖^2 ≤ K^2 * RCLike.re ⟪g x,g x⟫_𝕜
      rw [inner_self_eq_norm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bounds x hx).2 2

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
  exact OMA.R_mo_403325_R1.renorm K hk c up low

end OMA.R_mo_403325_R1_H1_R1
