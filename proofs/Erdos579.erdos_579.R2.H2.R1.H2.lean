import OMAReductions.R_Erdos579_erdos_579_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2_H2_R1.H2 := by
  intro n G hf x y hxy u hu v hv huv z hz w hw
  by_contra hzw
  obtain ⟨hxu, hyu⟩ := G.mem_commonNeighbors.mp hu
  obtain ⟨hxv, hyv⟩ := G.mem_commonNeighbors.mp hv
  obtain ⟨hxz, hyz⟩ := G.mem_commonNeighbors.mp hz.1
  obtain ⟨huz, hvz⟩ := G.mem_commonNeighbors.mp hz.2
  obtain ⟨hxw, hyw⟩ := G.mem_commonNeighbors.mp hw.1
  obtain ⟨huw, hvw⟩ := G.mem_commonNeighbors.mp hw.2
  let f : Fin 3 → Fin 2 → Fin n := ![![x, y], ![u, v], ![z, w]]
  have cross (i j : Fin 3) (a b : Fin 2) (h : i ≠ j) : G.Adj (f i a) (f j b) := by
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | fin_cases a <;> fin_cases b <;> simp [f] <;> first
          | assumption
          | apply SimpleGraph.Adj.symm; assumption
  apply hf
  refine ⟨⟨⟨fun p => f p.1 p.2, ?_⟩, ?_⟩⟩
  · intro p q hpq
    exact cross p.1 q.1 p.2 q.2 hpq
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    change f i a = f j b at he
    have hij : i = j := by
      by_contra h
      exact (cross i j a b h).ne he
    subst j
    have hab : a = b := by
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        first | rfl | simp [f] at he; grind
    rw [hab]
