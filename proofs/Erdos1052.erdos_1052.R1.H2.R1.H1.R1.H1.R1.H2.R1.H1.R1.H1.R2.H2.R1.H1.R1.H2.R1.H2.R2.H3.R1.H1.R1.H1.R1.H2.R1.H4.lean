import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Each of the ten frontier states of group four is refuted by the sharp checker on its own,
with an empty frontier. -/

open Finset
open scoped BigOperators

open private SharpCheck.Inv SharpCheck.cfgOf SharpCheck.run SharpCheck.CutOK
    BalanceProfile.sharpCfg FastSharp.runOf K4Split.tab_12_8_66 K4Split.tab_12_8_66_ok
    from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro p prime high residue far T allowed balance st member seen
  exfalso
  have checked : ∀ st ∈ ([
    (7566332484648960,4736743318443235,[431, 127, 73, 43, 31, 23],431,6),
    (9773179459338240,6121498905737545,[557, 127, 73, 43, 23],557,5),
    (13030905945784320,8165661915552955,[743, 127, 73, 43, 23],743,4),
    (13346169799311360,8363484142309285,[761, 73, 43, 31, 23],761,4),
    (13556345701662720,8495365626813505,[773, 127, 73, 31, 23],773,5),
    (14502137262243840,9088832307082495,[827, 127, 73, 43, 31],827,5),
    (15132664969297920,9484476760595155,[863, 127, 73, 43, 31, 23],863,6),
    (17374541261045760,10891212595306835,[991, 127, 73, 43, 23],991,3),
    (18075127602216960,11330817543654235,[1031, 127, 73, 31, 23],1031,4),
    (19336183016325120,12122106450679555,[1103, 127, 73, 43, 31],1103,4)] :
      List (Nat × Nat × List Nat × Nat × Nat)),
      FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] st.1 st.2.1 st.2.2.1 st.2.2.2.1
        st.2.2.2.2 ≠ 0 := by
    decide +kernel
  have above : (2 : ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p)
    above allowed normalized
  let cfg := SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66
  have cuts : SharpCheck.CutOK cfg T := by
    have canonical := BalanceProfile.sharp_cuts (bits := 66) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [K4Split.tab_12_8_66_ok] at canonical
  refine SharpCheck.run_sound (C := cfg) profile (by decide) cuts []
    (fun _ h => absurd h List.not_mem_nil) 96
    st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ?_ seen
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact checked st member
