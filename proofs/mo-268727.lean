import OMAStatements.S_mo_268727
/- References:
Jonathan Gleason, The sheaf of generalized functions on compact subsets, 2017, https://mathoverflow.net/questions/268727
-/
import Mathlib

open Set TopologicalSpace OMA.S_mo_268727
open scoped Distributions

namespace SingletonGerm

abbrev point : Compacts ℝ := ⟨{0}, isCompact_singleton⟩
abbrev N := Neighborhood point
abbrev region (U : N) := (OrderDual.ofDual U).1

noncomputable def delta (U : N) : onOpen U where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const 0

lemma delta_step (U V : N) (h : U ≤ V) :
    transition U V h (delta U) = delta V := by
  ext f
  change (TestFunction.monoCLM ℝ f : 𝓓(region U, ℝ)) 0 = f 0
  have h' : region V ≤ region U := h
  simp [TestFunction.monoCLM_apply, h']

lemma delta_nonzero (V : N) : delta V ≠ 0 := by
  have hmem : (0 : ℝ) ∈ region V := V.2 (by exact Set.mem_singleton 0)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((region V).isOpen.mem_nhds hmem)
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let f : 𝓓(region V, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by rwa [b.tsupport_eq]⟩
  intro he
  have hv := DFunLike.congr_fun he f
  change b 0 = 0 at hv
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hv
  norm_num at hv

lemma delta_restrict (U : N) : restriction U (delta U) = 0 := by
  ext f
  change f 0 = 0
  by_contra hn
  have hs : Function.support (f : ℝ → ℝ) ⊆ {(0 : ℝ)} :=
    Function.support_subset_iff'.2 (fun x hx => f.zero_on_compl' hx)
  have hi := interior_maximal hs (isOpen_ne_fun f.contDiff'.continuous continuous_const)
  have hem := hi (show (0 : ℝ) ∈ Function.support (f : ℝ → ℝ) from hn)
  rw [interior_singleton] at hem
  exact hem

noncomputable abbrev stepMap (U V : N) (h : U ≤ V) := (transition U V h).toLinearMap

lemma system : DirectedSystem (fun U : N => onOpen U) (fun {i j} h => stepMap i j h) := by
  constructor
  · intro i T
    ext f
    change T (TestFunction.monoCLM ℝ f) = T f
    congr 1
    ext x
    simp [TestFunction.monoCLM_apply]
  · intro k j i hij hjk T
    have hji : region j ≤ region i := hij
    have hkj : region k ≤ region j := hjk
    ext f
    change T (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ f : 𝓓(region j, ℝ))) =
      T (TestFunction.monoCLM ℝ f)
    congr 1
    ext x
    simp [TestFunction.monoCLM_apply, hji, hkj, hkj.trans hji]

end SingletonGerm

open SingletonGerm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268727.main) := by
  classical
  intro claim
  let G := fun U : N => onOpen U
  let W := Module.DirectLimit G stepMap
  letI : TopologicalSpace W := ⊤
  letI : IsTopologicalAddGroup W :=
    { continuous_add := continuous_top, continuous_neg := continuous_top }
  letI : ContinuousSMul ℝ W := ⟨continuous_top⟩
  letI : LocallyConvexSpace ℝ W := LocallyConvexSpace.ofBasisZero ℝ W
    (fun _ : Unit => Set.univ) (fun _ => True) (by rw [nhds_top]; exact Filter.hasBasis_top)
    (fun _ _ => convex_univ)
  let F (U : N) : onOpen U →L[ℝ] W :=
    ⟨Module.DirectLimit.of ℝ N G stepMap U, continuous_top⟩
  have compat : ∀ U V (h : U ≤ V) (T : onOpen U), F V (transition U V h T) = F U T :=
    fun _ _ _ _ => Module.DirectLimit.of_f
  obtain ⟨L, hL, _⟩ := claim ℝ point W F compat
  let U : N := OrderDual.toDual ⟨⊤, Set.subset_univ _⟩
  have eqv := (hL U (delta U)).symm.trans (by rw [delta_restrict, map_zero])
  letI : DirectedSystem G (fun {i j} h => stepMap i j h) := system
  letI : IsDirectedOrder N := ⟨fun A B =>
    ⟨OrderDual.toDual ⟨region A ⊓ region B, fun x hx => ⟨A.2 hx, B.2 hx⟩⟩,
      show region A ⊓ region B ≤ region A from inf_le_left,
      show region A ⊓ region B ≤ region B from inf_le_right⟩⟩
  have eqv' : Module.DirectLimit.of ℝ N G stepMap U (delta U) =
      Module.DirectLimit.of ℝ N G stepMap U 0 := eqv.trans (map_zero _).symm
  obtain ⟨V, h, he⟩ := Module.DirectLimit.exists_eq_of_of_eq eqv'
  change transition U V h (delta U) = transition U V h 0 at he
  exact delta_nonzero V (by simpa only [delta_step, map_zero] using he)
