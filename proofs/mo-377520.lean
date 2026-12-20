import OMAStatements.S_mo_377520
import Mathlib

open OMA.S_mo_377520 in
theorem OMA.solution : type_of% @OMA.S_mo_377520.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ j g hj hg P hA v hv hjv
    apply hg
    have hu : -(j v) ∈ P := P.neg_mem hjv
    have : j (-(j v)) = v := by rw [map_neg, hj, neg_neg]
    have := hA _ hu v hv
    rwa [‹j (-(j v)) = v›] at this
  · let u : V := ![1, 0, 0, 0]
    let w : V := ![0, 1, 1, 0]
    refine ⟨Submodule.span ℝ {u, w}, ⟨u, w, ?_, rfl⟩, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [u, w] at h0 h1
      exact ⟨h0, h1⟩
    · intro x hx hjx
      rw [Submodule.mem_span_pair] at hx hjx
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, hcd⟩ := hjx
      have e0 := congrFun hcd 0
      have e1 := congrFun hcd 1
      have e2 := congrFun hcd 2
      have e3 := congrFun hcd 3
      simp [u, w, J] at e0 e1 e2 e3
      funext i
      fin_cases i <;> simp [u, w] <;> linarith
    · intro h
      have := h u (Submodule.subset_span (by simp)) w (Submodule.subset_span (by simp))
      simp [metric, J, u, w, Fin.sum_univ_four] at this
