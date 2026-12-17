import OMAStatements.S_mo_30500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30500.main := by
  classical
  let p0 : C(OMA.S_mo_30500.Interval, ℝ) := ⟨fun t => 3 * t.val - 1, by fun_prop⟩
  refine ⟨Set.Iio 1, Set.Ioi 0, fun f => if f = p0 then 1 else 0, fun _ => 0,
    isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x < 1
    · exact Or.inl hx
    · exact Or.inr (by linarith)
  · intro h
    have := congrFun h p0
    simp at this
  · funext f
    simp only [OMA.S_mo_30500.restrict]
    rw [if_neg]
    intro h
    have h1 := DFunLike.congr_fun h ⟨1, by norm_num, by norm_num⟩
    have h2 := (f ⟨1, by norm_num, by norm_num⟩).2
    simp only [ContinuousMap.coe_mk, p0, Set.mem_Iio] at h1 h2
    norm_num at h1
    linarith
  · funext f
    simp only [OMA.S_mo_30500.restrict]
    rw [if_neg]
    intro h
    have h1 := DFunLike.congr_fun h ⟨0, by norm_num, by norm_num⟩
    have h2 := (f ⟨0, by norm_num, by norm_num⟩).2
    simp only [ContinuousMap.coe_mk, p0, Set.mem_Ioi] at h1 h2
    norm_num at h1
    linarith
