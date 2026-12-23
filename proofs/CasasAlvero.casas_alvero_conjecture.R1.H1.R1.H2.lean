import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
import Mathlib

/-! At a simple root, the coefficient of order one is the product of the
constant terms of the other translated factors. -/

open Polynomial

private theorem translated_coeff_one_ne_zero {K : Type} [Field K]
    {s : Multiset K} (hs : s.Nodup) {z : K} (hz : z ∈ s) :
    ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff 1 ≠ 0 := by
  classical
  have hsplit := Multiset.cons_erase hz
  have hz_erase : z ∉ s.erase z := by
    rw [← hsplit] at hs
    exact (Multiset.nodup_cons.mp hs).1
  rw [← hsplit, Multiset.map_cons, Multiset.prod_cons]
  simp only [sub_self, map_zero, add_zero]
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_multiset_prod, Multiset.map_map]
  apply Multiset.prod_ne_zero
  rintro h
  obtain ⟨r, hr, hrzero⟩ := Multiset.mem_map.mp h
  have hzr : z = r := by
    simpa [Function.comp_def, sub_eq_zero] using hrzero
  exact hz_erase (hzr ▸ hr)

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H2 := by
  intro K _ _ s _ hzero hdist hs
  classical
  obtain ⟨a, ha, _, _, ha0, _, _⟩ := hdist
  refine ⟨1, ?_, ?_, fun z hz _ => translated_coeff_one_ne_zero hs hz⟩
  · have ha_erase := (Multiset.mem_erase_of_ne ha0).2 ha
    have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha_erase⟩
    calc
      1 < (s.erase 0).card + 1 := Nat.succ_lt_succ hpos
      _ = s.card := by rw [← Multiset.card_cons 0, Multiset.cons_erase hzero]
  · simpa only [sub_eq_add_neg, zero_add, map_neg] using translated_coeff_one_ne_zero hs hzero
