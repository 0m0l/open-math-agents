import OMAStatements.S_mo_391675
import Mathlib

open Set

namespace OMA.S_mo_391675

theorem sep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set (WeakDual ℝ E))
    (hC : Convex ℝ C) (hCc : IsClosed C) (g : WeakDual ℝ E) (hg : g ∉ C) :
    ∃ (x : E) (u : ℝ), (∀ a ∈ C, a x < u) ∧ u < g x := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point hC hCc hg
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
  refine ⟨x, u, fun a ha => ?_, ?_⟩
  · have := h1 a ha
    rw [← hx] at this
    exact this
  · rw [← hx] at h2
    exact h2


end OMA.S_mo_391675

open OMA.S_mo_391675

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro E _ _ M
  constructor
  · constructor
    · intro hd x hx
      apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
      intro g
      have hcl : IsClosed {f : WeakDual ℝ E | f x = 0} :=
        isClosed_eq (WeakDual.eval_continuous x) continuous_const
      have : closure (M : Set (WeakDual ℝ E)) ⊆ {f : WeakDual ℝ E | f x = 0} :=
        closure_minimal (fun f hf => hx f hf) hcl
      exact this (hd.closure_eq ▸ Set.mem_univ (WeakDual.toStrongDual.symm g))
    · intro hsep
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro g
      by_contra hg
      have hconv : Convex ℝ (closure (M : Set (WeakDual ℝ E))) := M.convex.closure
      obtain ⟨x, u, h1, h2⟩ := sep _ hconv isClosed_closure g hg
      have hM : ∀ f ∈ M, f x = 0 := by
        intro f hf
        by_contra hne
        have := h1 (((|u| + 1) / f x) • f) (subset_closure (M.smul_mem _ hf))
        have e : (((|u| + 1) / f x) • f) x = |u| + 1 := by
          change ((|u| + 1) / f x) * f x = _
          field_simp
        rw [e] at this
        linarith [le_abs_self u]
      have hx0 := hsep x hM
      have h0 := h1 0 (subset_closure M.zero_mem)
      subst hx0
      simp at h0 h2
      linarith
  · have hBconv : Convex ℝ (dualBall E) :=
      (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage
        (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap
    have hBc : IsClosed (dualBall E) := WeakDual.isClosed_closedBall 0 1
    have hnorm : ∀ g ∈ dualBall E, ∀ x : E, g x ≤ ‖x‖ := by
      intro g hg x
      have h1 : ‖WeakDual.toStrongDual g‖ ≤ 1 := by
        simpa [dualBall, mem_closedBall_zero_iff] using hg
      have h2 := (WeakDual.toStrongDual g).le_opNorm x
      have h3 : g x ≤ ‖(WeakDual.toStrongDual g) x‖ := Real.le_norm_self _
      calc g x ≤ ‖WeakDual.toStrongDual g‖ * ‖x‖ := h3.trans h2
        _ ≤ 1 * ‖x‖ := by gcongr
        _ = ‖x‖ := one_mul _
    constructor
    · intro h x r hr
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
      have hgB : WeakDual.toStrongDual.symm g ∈ dualBall E := by
        simpa [dualBall, mem_closedBall_zero_iff] using hg1
      rw [← h] at hgB
      have hU : IsOpen {f : WeakDual ℝ E | r < f x} :=
        isOpen_lt continuous_const (WeakDual.eval_continuous x)
      have hgU : WeakDual.toStrongDual.symm g ∈ {f : WeakDual ℝ E | r < f x} := by
        show r < g x
        rw [hgx]; simpa using hr
      obtain ⟨f, hfU, hf⟩ := mem_closure_iff.mp hgB _ hU hgU
      exact ⟨f, hf, hfU⟩
    · intro h
      apply Set.Subset.antisymm (closure_minimal Set.inter_subset_right hBc)
      intro g hg
      by_contra hgc
      have hconv : Convex ℝ (closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E)) :=
        (M.convex.inter hBconv).closure
      obtain ⟨x, u, h1, h2⟩ := sep _ hconv isClosed_closure g hgc
      have hu : u < ‖x‖ := lt_of_lt_of_le h2 (hnorm g hg x)
      obtain ⟨f, hf, hfx⟩ := h x u hu
      have := h1 f (subset_closure hf)
      linarith
