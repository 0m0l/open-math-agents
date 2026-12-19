import OMAReductions.R_oeis_a252477_R1_H2_R1
import Mathlib

/-!
# oeis-a252477.R1.H2.R1.H2: a prime within 14 above every prime in [52, 188]

Case split on x; composites are refuted by `norm_num`, and each prime gets the next prime as witness.
-/

theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1.H2 := by
  intro x h1 h2 hp
  interval_cases x
  · norm_num at hp
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
