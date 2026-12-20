import OMAReductions.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1
import Mathlib

-- Credit: @jeonbik

theorem OMA.solution :
    OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1.H2 := by
  intro h
  rcases h with h | h
  · exact ⟨1093, ⟨by norm_num, by decide +kernel⟩, h⟩
  · exact ⟨3511, ⟨by norm_num, by decide +kernel⟩, h⟩
