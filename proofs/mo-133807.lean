import OMAStatements.S_mo_133807
import Mathlib
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133807.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 3 2 (Submodule.span ℂ {!![0, 1, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 1, 0, 0]})
    (LinearMap.range (diagonalLinearMap (Fin 2) ℂ ℂ)) (fun M hM => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (by rintro _ ⟨d, rfl⟩; exact isSymm_diagonal d)
    ⟨!![1, 0, 0; 0, 0, 1], !![0, 1; 1, 0; 0, 0], by
      rintro _ ⟨d, rfl⟩
      refine ⟨d 0 • !![0, 1, 0; 1, 0, 0; 0, 0, 0] + d 1 • !![0, 0, 1; 0, 0, 0; 1, 0, 0], Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]⟩
  obtain ⟨_, ha, hA⟩ := hC (diagonal ![1, 0]) ⟨![1, 0], rfl⟩
  obtain ⟨_, hb, hB⟩ := hC (diagonal ![0, 1]) ⟨![0, 1], rfl⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 ha
  obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.1 hb
  have h00 := congrFun (congrFun hA 0) 0
  have h01 := congrFun (congrFun hA 0) 1
  have h11 := congrFun (congrFun hA 1) 1
  have g11 := congrFun (congrFun hB 1) 1
  simp [mul_apply, Fin.sum_univ_three] at h00 h01 h11 g11
  grind
