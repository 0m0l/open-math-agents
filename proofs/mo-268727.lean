import OMAStatements.S_mo_268727
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set TopologicalSpace
open scoped Distributions

namespace OMA.CE

open OMA.S_mo_268727

noncomputable def K0 : Compacts ℝ := ⟨{0}, isCompact_singleton⟩

noncomputable def delta (U : Neighborhood K0) : onOpen U :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp
    (TestFunction.toBoundedContinuousFunctionCLM ℝ)

lemma delta_apply (U : Neighborhood K0) (φ : 𝓓((OrderDual.ofDual U).1, ℝ)) :
    delta U φ = φ 0 := rfl

lemma mono_coe {Ω₁ Ω₂ : Opens ℝ} (h : Ω₁ ≤ Ω₂) (φ : 𝓓(Ω₁, ℝ)) (x : ℝ) :
    (TestFunction.monoCLM ℝ φ : 𝓓(Ω₂, ℝ)) x = φ x := by
  rw [TestFunction.monoCLM_apply, if_pos ⟨le_rfl, h⟩]

lemma transition_apply {K : Compacts ℝ} (U V : Neighborhood K) (h : U ≤ V) (T : onOpen U)
    (φ : 𝓓((OrderDual.ofDual V).1, ℝ)) :
    transition U V h T φ = T (TestFunction.monoCLM ℝ φ) := rfl

lemma transition_delta (U V : Neighborhood K0) (h : U ≤ V) :
    transition U V h (delta U) = delta V := by
  ext φ
  show (TestFunction.monoCLM ℝ φ : ℝ → ℝ) 0 = φ 0
  rw [TestFunction.monoCLM_apply, if_pos ⟨le_rfl, h⟩]

lemma supportedIn_zero (φ : 𝓓_{K0}(ℝ, ℝ)) : φ = 0 := by
  ext x
  by_cases hx : x = 0
  · subst hx
    by_contra hne
    have ho : IsOpen (Function.support φ) := φ.continuous.isOpen_support
    have hsub : Function.support φ ⊆ {0} := fun y hy =>
      φ.tsupport_subset (subset_tsupport _ hy)
    have h0 : (0:ℝ) ∈ Function.support φ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
    have : ε / 2 ∈ Function.support φ := hball (by simp [abs_of_pos hε]; linarith)
    have := hsub this
    simp at this; linarith
  · exact φ.zero_on_compl hx

lemma exists_test (V : Neighborhood K0) : ∃ φ : 𝓓((OrderDual.ofDual V).1, ℝ), φ 0 = 1 := by
  have h0V : (0:ℝ) ∈ ((OrderDual.ofDual V).1 : Set ℝ) := (OrderDual.ofDual V).2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (OrderDual.ofDual V).1.isOpen 0 h0V
  let b : ContDiffBump (0:ℝ) :=
    { rIn := ε/4, rOut := ε/2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, ?_⟩, ?_⟩
  · rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ε/2 < ε by linarith)).trans hball
  · exact b.one_of_mem_closedBall (by simp; positivity)

end OMA.CE

open OMA.S_mo_268727 OMA.CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268727.main) := by
  classical
  intro hmain
  let f : ∀ U V : Neighborhood K0, U ≤ V → onOpen U →ₗ[ℝ] onOpen V :=
    fun U V h => (transition U V h).toLinearMap
  have : IsDirectedOrder (Neighborhood K0) := ⟨fun a b =>
    ⟨OrderDual.toDual ⟨(OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1,
      subset_inter (OrderDual.ofDual a).2 (OrderDual.ofDual b).2⟩,
      show _ ≤ (OrderDual.ofDual a).1 from inf_le_left,
      show _ ≤ (OrderDual.ofDual b).1 from inf_le_right⟩⟩
  have : DirectedSystem (fun U : Neighborhood K0 => onOpen U) (fun U V h => f U V h) := by
    constructor
    · intro U T; ext φ
      show T _ = T φ
      congr 1
      apply TestFunction.ext; intro x
      exact mono_coe le_rfl φ x
    · intro U V W hUV hVW T; ext φ
      show T _ = T _
      congr 1
      apply TestFunction.ext; intro x
      refine (mono_coe ?_ _ x).trans ((mono_coe ?_ φ x).trans (mono_coe ?_ φ x).symm)
      · exact hUV
      · exact hVW
      · exact le_trans hVW hUV
  let W := Module.DirectLimit (fun U : Neighborhood K0 => onOpen U) f
  let tW : TopologicalSpace W := ⊤
  have i1 : IsTopologicalAddGroup W :=
    { continuous_add := continuous_top, continuous_neg := continuous_top }
  have i2 : ContinuousSMul ℝ W := ⟨continuous_top⟩
  have i3 : LocallyConvexSpace ℝ W := by
    refine LocallyConvexSpace.ofBasisZero ℝ W (fun _ : Unit => (univ : Set W)) (fun _ => True)
      ?_ (fun _ _ => convex_univ)
    rw [nhds_top]; exact Filter.hasBasis_top
  let F : ∀ U : Neighborhood K0, onOpen U →L[ℝ] W := fun U =>
    { toLinearMap := Module.DirectLimit.of ℝ _ _ f U, cont := continuous_top }
  have hF : ∀ U V (h : U ≤ V) (T : onOpen U), F V (transition U V h T) = F U T :=
    fun U V h T => Module.DirectLimit.of_f
  obtain ⟨L, hL, -⟩ := @hmain ℝ _ _ _ K0 W _ _ tW i1 i2 i3 F hF
  let U0 : Neighborhood K0 := OrderDual.toDual ⟨⊤, subset_univ _⟩
  have hr : restriction U0 (delta U0) = 0 := by
    ext φ; rw [supportedIn_zero φ, map_zero, map_zero]
  have h0 := hL U0 (delta U0)
  rw [hr, map_zero] at h0
  obtain ⟨V, hV, hV0⟩ := Module.DirectLimit.of.zero_exact h0.symm
  have hd : delta V = 0 := (transition_delta U0 V hV).symm.trans hV0
  obtain ⟨φ, h1⟩ := exists_test V
  rw [← delta_apply, hd] at h1
  simp at h1
