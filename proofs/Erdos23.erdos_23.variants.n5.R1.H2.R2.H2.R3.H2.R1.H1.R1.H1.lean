import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @theSoenke
open private checkIso checkRowGo checkRowP decP extAdj g1Get g2Get g3Get g4Get g5Get g6Get g7Get g7GetW g8Get g8GetW g9Get g9GetW indepMask okExt8Range okExt9Range sym9Range wit2Code wit2Off wit3Code wit3Off wit4Code wit4Off wit5Code wit5Off wit6Code wit6CodeW wit6Off wit7Code wit7CodeW wit7Off wit8Code wit8CodeW wit8Off wit9Code wit9CodeW wit9Off wit9OffW from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1_H1_R1
open private gr from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3
open private isSymLoopless from OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym1_ok : ((List.range 1).all fun i => isSymLoopless 1 (g1Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym2_ok : ((List.range 2).all fun i => isSymLoopless 2 (g2Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym3_ok : ((List.range 3).all fun i => isSymLoopless 3 (g3Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym4_ok : ((List.range 7).all fun i => isSymLoopless 4 (g4Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym5_ok : ((List.range 14).all fun i => isSymLoopless 5 (g5Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym6_ok : ((List.range 38).all fun i => isSymLoopless 6 (g6Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym7_ok : ((List.range 107).all fun i => isSymLoopless 7 (g7Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym8_ok : ((List.range 410).all fun i => isSymLoopless 8 (g8Get i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c0 : sym9Range 0 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c200 : sym9Range 200 400 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c400 : sym9Range 400 600 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c600 : sym9Range 600 800 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c800 : sym9Range 800 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c1000 : sym9Range 1000 1200 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c1200 : sym9Range 1200 1400 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c1400 : sym9Range 1400 1600 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c1600 : sym9Range 1600 1800 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_sym9_c1800 : sym9Range 1800 1897 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt2 : ((List.range 1).all fun i => checkRowP g2Get 2 (g1Get i) 1 wit2Code (wit2Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt3 : ((List.range 2).all fun i => checkRowP g3Get 3 (g2Get i) 2 wit3Code (wit3Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt4 : ((List.range 3).all fun i => checkRowP g4Get 7 (g3Get i) 3 wit4Code (wit4Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt5 : ((List.range 7).all fun i => checkRowP g5Get 14 (g4Get i) 4 wit5Code (wit5Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt6 : ((List.range 14).all fun i => checkRowP g6Get 38 (g5Get i) 5 wit6Code (wit6Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt7 : ((List.range 38).all fun i => checkRowP g7Get 107 (g6Get i) 6 wit7Code (wit7Off i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c0 : okExt8Range 0 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c10 : okExt8Range 10 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c20 : okExt8Range 20 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c30 : okExt8Range 30 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c40 : okExt8Range 40 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c50 : okExt8Range 50 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c60 : okExt8Range 60 70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c70 : okExt8Range 70 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c80 : okExt8Range 80 90 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c90 : okExt8Range 90 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_okExt8_c100 : okExt8Range 100 107 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def k_g9_gr_ok : ((List.range 1897).all fun i => g9Get i == gr i) = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R3_H2_R1_H1_R1.H1 :=
  ⟨k_sym1_ok, k_sym2_ok, k_sym3_ok, k_sym4_ok, k_sym5_ok, k_sym6_ok, k_sym7_ok, k_sym8_ok, k_sym9_c0, k_sym9_c200, k_sym9_c400, k_sym9_c600, k_sym9_c800, k_sym9_c1000, k_sym9_c1200, k_sym9_c1400, k_sym9_c1600, k_sym9_c1800, k_okExt2, k_okExt3, k_okExt4, k_okExt5, k_okExt6, k_okExt7, k_okExt8_c0, k_okExt8_c10, k_okExt8_c20, k_okExt8_c30, k_okExt8_c40, k_okExt8_c50, k_okExt8_c60, k_okExt8_c70, k_okExt8_c80, k_okExt8_c90, k_okExt8_c100, k_g9_gr_ok⟩
