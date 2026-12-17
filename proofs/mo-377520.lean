import OMAStatements.S_mo_377520
import Mathlib

/-!
If `P` is anti-invariant and `v`, `j v` both lie in `P`, then `g (j v) (j v) = 0`, so `j v = 0` and
`v = -j (j v) = 0`. For the converse failure take the plane spanned by `u = (1,0,0,0)` and
`v = (0,1,1,0)` in `ℝ⁴`. A vector `w = (a, b, b, 0)` of the plane has `J w = (-b, a, 0, b)`, which
lies in the plane only if `b = 0` and then `a = 0`; so the plane is purely real. It is not
anti-invariant because `J u = (0,1,0,0)` has scalar product `1` with `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377520.main := by
  constructor
  · intro E _ _ j g hj hg P hP v hv hjv
    have h1 : j v = 0 := hg (j v) (hP v hv (j v) hjv)
    have h2 := hj v
    rw [h1, map_zero] at h2
    exact neg_eq_zero.mp h2.symm
  · refine ⟨Submodule.span ℝ {![1, 0, 0, 0], ![0, 1, 1, 0]},
      ⟨![1, 0, 0, 0], ![0, 1, 1, 0], ?_, rfl⟩, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp at h0 h2
      exact ⟨h0, h2⟩
    · intro w hw hJw
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      obtain ⟨a', b', h⟩ := Submodule.mem_span_pair.mp hJw
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      simp [OMA.S_mo_377520.J] at e1 e2 e3
      have hb : b = 0 := by linarith
      have ha : a = 0 := by linarith
      rw [ha, hb, zero_smul, zero_smul, add_zero]
    · intro h
      have h1 := h ![1, 0, 0, 0] (Submodule.subset_span (Set.mem_insert _ _)) ![0, 1, 1, 0]
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp [OMA.S_mo_377520.metric, OMA.S_mo_377520.J, Fin.sum_univ_four] at h1
