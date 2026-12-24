import OMAStatements.S_mo_417225

open OMA.S_mo_417225
open scoped ContDiff Manifold Topology
open Manifold Topology

namespace OMA.P_mo_417225

abbrev E.{u} := PUnit.{u+1}
abbrev F.{v} := ULift.{v} ℝ
abbrev N.{w} := PUnit.{w+1}
abbrev M.{z} := ULift.{z} ℝ

def cn.{u,w} : N.{w} ≃ₜ E.{u} where
  toEquiv := Equiv.ofUnique _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def cm.{v,z} : M.{z} ≃ₜ F.{v} := Homeomorph.ulift.trans Homeomorph.ulift.symm

noncomputable instance instChartN.{u,w} : ChartedSpace E.{u} N.{w} :=
  cn.{u,w}.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

noncomputable instance instChartM.{v,z} : ChartedSpace F.{v} M.{z} :=
  cm.{v,z}.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

instance instManifoldN.{u,w} : IsManifold 𝓘(ℝ, E.{u}) ∞ N.{w} :=
  cn.{u,w}.toOpenPartialHomeomorph.isManifold_singleton (by simp)

instance instManifoldM.{v,z} : IsManifold 𝓘(ℝ, F.{v}) ∞ M.{z} :=
  cm.{v,z}.toOpenPartialHomeomorph.isManifold_singleton (by simp)

def i.{w,z} : N.{w} → M.{z} := fun _ => 0

lemma emb.{u,v,w,z} : IsSmoothEmbedding 𝓘(ℝ, E.{u}) 𝓘(ℝ, F.{v}) ∞ i.{w,z} := by
  refine ⟨?_, IsEmbedding.of_subsingleton _⟩
  apply IsImmersionOfComplement.isImmersion (F := F.{v})
  intro x
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_const.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ F.{v} E.{u})
    cn.{u,w}.toOpenPartialHomeomorph cm.{v,z}.toOpenPartialHomeomorph
    (by simp) (by simp)
    (IsManifold.subset_maximalAtlas (by change _ ∈ ({cn.{u,w}.toOpenPartialHomeomorph} : Set _); simp))
    (IsManifold.subset_maximalAtlas (by change _ ∈ ({cm.{v,z}.toOpenPartialHomeomorph} : Set _); simp))
  intro y hy
  rfl

noncomputable def lin.{u,v,w,z} (x : N.{w}) : NormalFiber (E := E.{u}) (F := F.{v}) i.{w,z} x ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEqBot _ (by
    change (mfderiv 𝓘(ℝ, E.{u}) 𝓘(ℝ, F.{v}) (fun _ : N.{w} => (0 : M.{z})) x).toLinearMap.range = ⊥
    rw [mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero])).trans ULift.moduleEquiv

noncomputable def coord.{u,v,w,z} : NormalBundle (E := E.{u}) (F := F.{v}) i.{w,z} → ℝ :=
  fun p => lin p.proj p.2

lemma coord_cont.{u,v,w,z} : Continuous (coord.{u,v,w,z}) := by
  apply continuous_coinduced_dom.mpr
  have h : Continuous (fun p : PullbackTangent (F := F.{v}) i.{w,z} => (p.2 : F.{v})) := by
    apply (FiberBundle.totalSpaceMk_isInducing F.{v} (TangentSpace 𝓘(ℝ, F.{v})) (0 : M.{z})).continuous_iff.mpr
    exact Pullback.continuous_lift F.{v} (TangentSpace 𝓘(ℝ, F.{v})) i.{w,z}
  exact (ContinuousLinearEquiv.ulift : F.{v} ≃L[ℝ] ℝ).continuous.comp h

noncomputable def home.{u,v,w,z} : NormalBundle (E := E.{u}) (F := F.{v}) i.{w,z} ≃ₜ ℝ where
  toFun := coord
  invFun r := ⟨PUnit.unit, (lin PUnit.unit).symm r⟩
  left_inv := by
    rintro ⟨x, a⟩
    cases x
    simp [coord]
  right_inv := by
    intro r
    simp [coord]
  continuous_toFun := coord_cont
  continuous_invFun := by
    have h : Continuous (normalQuotient (E := E.{u}) (F := F.{v}) i.{w,z}) :=
      continuous_coinduced_rng
    have h' : Continuous (fun r : F.{v} => (⟨PUnit.unit, r⟩ : PullbackTangent (F := F.{v}) i.{w,z})) :=
      Pullback.continuous_totalSpaceMk F.{v} (TangentSpace 𝓘(ℝ, F.{v}))
    exact (h.comp h').comp (Homeomorph.ulift.symm : ℝ ≃ₜ F.{v}).continuous

noncomputable def n.{u,v,w,z} : FiberNorm (E := E.{u}) (F := F.{v}) i.{w,z} where
  fiber x := (normSeminorm ℝ ℝ).comp (lin x).toLinearMap
  separates x a ha := by
    apply (lin x).injective
    simpa using ha
  continuous_norm := coord_cont.norm

lemma n_eq.{u,v,w,z} (p : NormalBundle (E := E.{u}) (F := F.{v}) i.{w,z}) :
    n.fiber p.proj p.2 = ‖home p‖ := rfl

noncomputable def e0.{u,v,w,z} : TubularEmbedding n.{u,v,w,z} where
  toFun p := ULift.up (home p.val)
  openEmbedding := (Homeomorph.ulift.symm : ℝ ≃ₜ M.{z}).isOpenEmbedding.comp
    (home.isOpenEmbedding.comp (isOpen_lt n.continuous_norm continuous_const).isOpenEmbedding_subtypeVal)
  onZero x := by
    change ULift.up (lin.{u,v,w,z} x 0) = (0 : M.{z})
    simp; rfl

noncomputable def e1.{u,v,w,z} : TubularEmbedding n.{u,v,w,z} where
  toFun p := -e0.toFun p
  openEmbedding := (Homeomorph.neg M.{z}).isOpenEmbedding.comp e0.openEmbedding
  onZero x := by simp [e0.onZero, i]

theorem counter.{u,v,w,z} : ¬ (type_of% @OMA.S_mo_417225.main.{u,v,w,z}) := by
  intro h
  letI : FiniteDimensional ℝ F.{v} := (ULift.moduleEquiv : F.{v} ≃ₗ[ℝ] ℝ).symm.finiteDimensional
  letI : SecondCountableTopology M.{z} := (Homeomorph.ulift : M.{z} ≃ₜ ℝ).secondCountableTopology
  obtain ⟨H, h0, h1, hi, hz⟩ := h i.{w,z} emb n.{u,v,w,z} e0 e1
  let p : OpenDiskBundle n.{u,v,w,z} :=
    ⟨home.symm (1/2), by rw [n_eq, home.apply_symm_apply]; norm_num⟩
  have hp : (e0.toFun p).down = 1/2 := home.apply_symm_apply _
  have hq : (e1.toFun p).down = -(1/2) := congrArg Neg.neg hp
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t => (H (t, p)).down
  have hf : Continuous f := (Homeomorph.ulift : M.{z} ≃ₜ ℝ).continuous.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hz0 : f 0 = 1/2 := (congrArg ULift.down (h0 p)).trans hp
  have hz1 : f 1 = -(1/2) := (congrArg ULift.down (h1 p)).trans hq
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf
    (c := 0) ⟨1, by rw [hz1]; norm_num⟩ ⟨0, by rw [hz0]; norm_num⟩
  have heq : p = diskZero n PUnit.unit := (hi t).injective
    ((ULift.ext _ _ ht).trans (hz t PUnit.unit).symm)
  have hc := congrArg (fun p => (e0.toFun p).down) heq
  rw [hp, e0.onZero] at hc
  norm_num [i] at hc

end OMA.P_mo_417225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417225.main) := OMA.P_mo_417225.counter
