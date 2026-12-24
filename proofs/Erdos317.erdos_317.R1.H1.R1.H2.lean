import OMAReductions.R_Erdos317_erdos_317_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos317_erdos_317_R1_H1_R1.H2 := by
  intro n k p hk hkn hp hm
  refine ⟨k.factorization p, ?_, Nat.ordProj_dvd k p⟩
  by_contra! hsmall
  have hd : p ^ k.factorization p ∣ Nat.lcmUpto n.sqrt :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨pow_pos hp.pos _, hsmall⟩)
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos n.sqrt).ne').mp hd
  have hkL : k ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk, hkn⟩)
  have hBL : Nat.lcmUpto n.sqrt ∣ Nat.lcmUpto n :=
    Finset.lcm_mono (f := id) (show Icc 1 n.sqrt ⊆ Icc 1 n from
      fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.sqrt_le_self n)⟩)
  apply hm
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) hkL) hk
  apply (hp.pow_dvd_iff_le_factorization hpos.ne').mpr
  rw [Nat.factorization_div hBL, Nat.factorization_div hkL, Finsupp.tsub_apply,
    Finsupp.tsub_apply]
  exact Nat.sub_le_sub_left hle _
