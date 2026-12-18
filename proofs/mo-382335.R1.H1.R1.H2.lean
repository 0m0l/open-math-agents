import OMAReductions.R_mo_382335_R1_H1_R1

open OMA.S_mo_382335

-- Step mo-382335.R1.H1.R1.H2: 2-edge star identity
-- Credit: @charlesbreeze

theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H2 := by
  intro x0 x1 x2
  have hR : List.range 3 = [0, 1, 2] := by decide
  simp [spinorIG, spinorIGHom, omegaProd, omegaForm, fullTensorHom,
    vertexTensorHom, neighbors, perms, insertEverywhere, allEdgeAssignments,
    spinorHom, vec3, hR]
  ring

