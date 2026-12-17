import OMAStatements.S_mo_46870
import Mathlib

/-!
# Compact resolvents on a symmetric core

The shift by i takes the graph norm to the Hilbert norm. Its inverse on
the dense range therefore extends continuously. The image of the open
unit ball under this extension has the same closure as the core graph ball.
For the commutator, the map (x,y) ↦ (Ax, Ay + Cx) preserves the core graph,
and continuity carries that inclusion to the closed graph.
-/

open OMA.S_mo_46870
open scoped InnerProductSpace
namespace CoreResolvent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem energy (T : E →ₗ.[ℂ] E)
    (symm : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (u : T.domain) : ‖shift T u‖^2 = ‖(u : E)‖^2 + ‖T u‖^2 := by
  have h := symm u u
  have hc := inner_conj_symm (𝕜 := ℂ) (T u) (u : E)
  have realInner : (⟪T u, (u : E)⟫_ℂ).im = 0 := by
    rw [← h] at hc
    have hi := congrArg Complex.im hc
    change -(⟪T u, (u : E)⟫_ℂ).im = (⟪T u, (u : E)⟫_ℂ).im at hi
    linarith
  rw [shift, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  simp [realInner,add_comm]

private theorem commutator (T : E →ₗ.[ℂ] E) (closable : T.IsClosable)
    (A C : E →L[ℂ] E) (h : CommutesUpTo T A C) : CommutesUpTo T.closure A C := by
  let F (p : E × E) := (A p.1, A p.2 + C p.1)
  have cont : Continuous F := by dsimp [F]; fun_prop
  have preserves : Set.MapsTo F (T.graph : Set (E × E)) T.graph := by
    rintro p hp
    obtain ⟨u,rfl⟩ := (T.mem_graph_iff').mp hp
    exact T.mem_graph_iff.mpr (h u)
  have closed := preserves.closure cont
  rw [← Submodule.topologicalClosure_coe,closable.graph_closure_eq_closure_graph] at closed
  intro u
  exact T.closure.mem_graph_iff.mp (closed (T.closure.mem_graph u))

private theorem compactTest (T : E →ₗ.[ℂ] E) [CompleteSpace E]
    (dense : DenseRange (shift T)) (R : E →L[ℂ] E)
    (inverse : ∀ u : T.domain, R (shift T u) = (u : E))
    (normId : ∀ u : T.domain, ‖shift T u‖^2 = ‖(u : E)‖^2 + ‖T u‖^2) :
    IsCompactOperator R ↔ TotallyBounded
      {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖^2 + ‖T u‖^2 < 1} := by
  let B := Metric.ball (0:E) 1
  let D := Set.range (shift T)
  let S := {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖^2 + ‖T u‖^2 < 1}
  have inBall (u : T.domain) : shift T u ∈ B ↔ ‖(u : E)‖^2 + ‖T u‖^2 < 1 := by
    rw [← normId,show shift T u ∈ B ↔ ‖shift T u‖ < 1 by simp [B,Metric.mem_ball]]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).symm
  have image : R '' (B ∩ D) = S := by
    ext x
    constructor
    · rintro ⟨_,⟨hb,u,rfl⟩,rfl⟩
      exact ⟨u,(inverse u).symm,(inBall u).mp hb⟩
    · rintro ⟨u,rfl,hu⟩
      exact ⟨shift T u,⟨(inBall u).mpr hu,⟨u,rfl⟩⟩,inverse u⟩
  have approx : B ⊆ closure (B ∩ D) := fun x hx => Metric.isOpen_ball.inter_closure ⟨hx,dense x⟩
  have same : closure (R '' B) = closure S := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      rw [← image]
      exact (Set.image_mono approx).trans (image_closure_subset_closure_image R.continuous)
    · apply closure_mono
      rw [← image]
      exact Set.image_mono Set.inter_subset_left
  change IsCompactOperator R.toLinearMap ↔ TotallyBounded S
  rw [isCompactOperator_iff_isCompact_closure_image_ball R.toLinearMap (zero_lt_one : (0:ℝ)<1)]
  change IsCompact (closure (R '' B)) ↔ TotallyBounded S
  rw [same]
  exact ⟨fun h => h.totallyBounded.subset subset_closure,
    fun h => h.closure.isCompact_of_isClosed isClosed_closure⟩

end CoreResolvent

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T closable symm dense
  have normId := CoreResolvent.energy T symm
  let s : T.domain →ₗ[ℂ] E := T.toFun + Complex.I • T.domain.subtype
  let R := T.domain.subtype.extendOfNorm s
  have bound (u : T.domain) : ‖T.domain.subtype u‖ ≤ 1 * ‖s u‖ := by
    change ‖(u : E)‖ ≤ 1 * ‖shift T u‖
    nlinarith [normId u, norm_nonneg (shift T u),sq_nonneg ‖T u‖,norm_nonneg (u : E)]
  have inverse (u : T.domain) : R (shift T u) = (u : E) :=
    LinearMap.extendOfNorm_eq (e:=s) dense ⟨1,bound⟩ u
  exact ⟨⟨R,inverse,CoreResolvent.compactTest T dense R inverse normId⟩,
    CoreResolvent.commutator T closable⟩
