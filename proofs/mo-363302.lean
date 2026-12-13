import OMAStatements.S_mo_363302
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K hK P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  obtain ⟨⟨k, v⟩, rfl⟩ := hdecomp g
  have hev : ((e v : P) : G) ∈ K1 := by
    have : (k : G)⁻¹ * ((k : G) * ((e v : P) : G)) ∈ K1 := K1.mul_mem (K1.inv_mem (hKK1 k.2)) hg
    simpa using this
  have hcomp : IsCompact ((Subtype.val : P → G) ⁻¹' (K1 : Set G)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact hK1.inter_left hP
  have hcV : IsCompact (e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G))) := e.isCompact_preimage.mpr hcomp
  obtain ⟨C, hC⟩ := hcV.isBounded.exists_norm_le
  have hv : v = 0 := by
    by_contra hv
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖v‖)
    have hm : n • v ∈ e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G)) := by
      show ((e (n • v) : P) : G) ∈ K1
      rw [hpow]; exact K1.pow_mem hev n
    have := hC (n • v) hm
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at this
    rw [div_lt_iff₀ hpos] at hn
    linarith
  subst hv
  rw [h0, mul_one]
  exact k.2
