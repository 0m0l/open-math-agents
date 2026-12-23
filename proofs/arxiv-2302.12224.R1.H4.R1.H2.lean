import OMAReductions.R_arxiv_2302_12224_R1_H4_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R1_H4_R1.H2 := by
  intro Ω V _ _ μ _ A hm ht
  obtain ⟨T,hT,shift⟩ := ht
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun m => ?_
  obtain ⟨y,inj,hy⟩ := shift x
  filter_upwards [hT.conservative.ae_mem_imp_frequently_image_mem
    (hm x m).nullMeasurableSet] with ω hw
  intro h
  have inf := Nat.frequently_atTop_iff_infinite.mp (hw h)
  apply (inf.image inj.injOn).mono
  rintro _ ⟨n,hn,rfl⟩
  exact hy ω m n hn
