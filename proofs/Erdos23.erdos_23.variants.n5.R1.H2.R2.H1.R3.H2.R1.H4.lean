import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1
import Mathlib

-- Credit: @theSoenke
open private ty7 from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3
open private allR tyChk from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1 (allR_of allR_spec)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1 : allR 1 11 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11 : allR 11 21 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c21 : allR 21 31 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c31 : allR 31 38 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c39 : allR 39 49 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c49 : allR 49 59 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c59 : allR 59 69 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c69 : allR 69 79 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c79 : allR 79 89 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c89 : allR 89 99 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c99 : allR 99 107 (fun t => tyChk 7 1 8 (ty7 t)) = true := by decide +kernel

theorem sp {lo m hi : ℕ} {f : ℕ → Bool} (h1 : allR lo m f = true) (h2 : allR m hi f = true) :
    allR lo hi f = true :=
  allR_of fun t a b => if h : t < m then allR_spec h1 t a h else allR_spec h2 t (by omega) b

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1.H4 :=
  ⟨sp (sp (sp c1 c11) c21) c31, sp (sp (sp (sp (sp (sp c39 c49) c59) c69) c79) c89) c99⟩
