import OMAReductions.R_Arxiv_2507_17780_tx_graffiti_conjecture_1_R1_H1_R1
open SimpleGraph
theorem OMA.solution : OMA.R_Arxiv_2507_17780_tx_graffiti_conjecture_1_R1_H1_R1.H2 := fun s => by
  induction s using residueAux.induct <;>
    simp_all [residueAux, havelHakimiStep_length_cons] <;> omega
