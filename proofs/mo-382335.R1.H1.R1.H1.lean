import OMAReductions.R_mo_382335_R1_H1_R1

open OMA.S_mo_382335

-- Step mo-382335.R1.H1.R1.H1: K3 identity
-- Credit: @charlesbreeze

theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H1 := by
  intro x0 x1 x2
  have hE : completeEdges 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hR : List.range 3 = [0, 1, 2] := by decide
  rw [hE]
  simp [spinorIG, spinorIGHom, omegaProd, omegaForm, fullTensorHom,
    vertexTensorHom, neighbors, perms, insertEverywhere, allEdgeAssignments,
    spinorHom, vec3, hR]
  ring

