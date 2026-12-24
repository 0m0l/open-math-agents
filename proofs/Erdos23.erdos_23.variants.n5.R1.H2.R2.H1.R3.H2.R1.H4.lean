import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1
import Mathlib

-- Credit: @theSoenke
open private ty7 from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3
open private allR tyChk from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1 (allR_of allR_spec)

theorem sp {lo m hi : ℕ} {f : ℕ → Bool} (h1 : allR lo m f = true) (h2 : allR m hi f = true) :
    allR lo hi f = true :=
  allR_of fun t a b => if h : t < m then allR_spec h1 t a h else allR_spec h2 t (by omega) b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1.H4 :=
  ⟨sp (sp (sp (by decide +kernel : allR 1 11 (fun t => tyChk 7 1 8 (ty7 t)) = true) (by decide +kernel : allR 11 21 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel : allR 21 31 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel), sp (sp (sp (sp (sp (sp (by decide +kernel : allR 39 49 (fun t => tyChk 7 1 8 (ty7 t)) = true) (by decide +kernel : allR 49 59 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel : allR 59 69 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel : allR 69 79 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel : allR 79 89 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel : allR 89 99 (fun t => tyChk 7 1 8 (ty7 t)) = true)) (by decide +kernel)⟩
