-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2405_19090

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b dimHalf eps hkh hdim hb
  unfold OMA.S_arxiv_2405_19090.conformalWeight
    OMA.S_arxiv_2405_19090.unitarityThreshold
  rw [hb, hdim]
  field_simp [hkh] <;> ring
