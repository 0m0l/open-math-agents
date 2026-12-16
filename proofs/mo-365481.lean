import OMAStatements.S_mo_365481
import Mathlib
-- Credit: @pankajarm

theorem x213a_aux (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : ¬ TopologicalSpace.SeparableSpace E) (T : E →L[ℂ] E) :
    ∃ V : Submodule ℂ E,
      IsClosed (V : Set E) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  have hnt : ∃ x0 : E, x0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hE
    have : Subsingleton E := ⟨fun a b => by rw [h a, h b]⟩
    infer_instance
  obtain ⟨x0, hx0⟩ := hnt
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x0)
  refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro h
    apply hx0
    have : x0 ∈ S.topologicalClosure := S.le_topologicalClosure
      (Submodule.subset_span ⟨0, by simp⟩)
    rw [h] at this
    simpa using this
  · intro h
    apply hE
    have hsep : TopologicalSpace.IsSeparable (S : Set E) :=
      (Set.countable_range _).isSeparable.span
    have h2 : TopologicalSpace.IsSeparable (S.topologicalClosure : Set E) := by
      rw [Submodule.topologicalClosure_coe]
      exact hsep.closure
    rw [h] at h2
    exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using h2)
  · have hS : ∀ x ∈ S, T x ∈ S := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        exact Submodule.subset_span ⟨n + 1, by simp [pow_succ']⟩
      | zero => simp
      | add a b _ _ ha hb => simpa using S.add_mem ha hb
      | smul c a _ ha => simpa using S.smul_mem c ha
    intro x hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    have : T '' closure (S : Set E) ⊆ closure (T '' (S : Set E)) :=
      image_closure_subset_closure_image T.continuous
    have h3 : closure (T '' (S : Set E)) ⊆ closure (S : Set E) :=
      closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hS y hy)
    exact h3 (this ⟨x, hx, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_365481.main := by
  intro E _ _ hE T
  exact x213a_aux E hE T
