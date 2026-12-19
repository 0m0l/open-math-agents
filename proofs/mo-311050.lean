import OMAStatements.S_mo_311050
import Mathlib

open Cardinal

theorem OMA.S_mo_311050.aux_rank (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    (hF : #F ≤ ℵ₀) (hV : ℵ₀ < #V) : Module.rank F V = #V := by
  let b := Module.Free.chooseBasis F V
  rw [← b.mk_eq_rank'']
  have e : #V = #(Module.Free.ChooseBasisIndex F V →₀ F) := Cardinal.mk_congr b.repr.toEquiv
  rcases finite_or_infinite (Module.Free.ChooseBasisIndex F V) with hι | hι
  · exfalso
    haveI : Countable F := Cardinal.mk_le_aleph0_iff.mp hF
    have : #(Module.Free.ChooseBasisIndex F V →₀ F) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [← e] at this
    exact absurd hV (not_lt.mpr this)
  · rw [e, Cardinal.mk_finsupp_of_infinite, max_eq_left]
    exact hF.trans (Cardinal.aleph0_le_mk _)

theorem OMA.S_mo_311050.aux (F V W : Type) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (hF : #F ≤ ℵ₀) (hV : ℵ₀ < #V) (hW : ℵ₀ < #W)
    (h : #V = #W) : Nonempty (V ≃+ W) := by
  have hr : Module.rank F V = Module.rank F W := by
    rw [OMA.S_mo_311050.aux_rank F V hF hV, OMA.S_mo_311050.aux_rank F W hF hW, h]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hr
  exact ⟨e.toAddEquiv⟩

theorem OMA.solution : type_of% @OMA.S_mo_311050.main := by
  intro K L _ _ hK hL hc
  have hK' : ℵ₀ < #K := Cardinal.aleph0_lt_mk_iff.mpr hK
  have hL' : ℵ₀ < #L := Cardinal.aleph0_lt_mk_iff.mpr hL
  constructor
  · rintro ⟨e⟩
    exact Cardinal.mk_congr e.toEquiv
  · intro hcard
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · haveI : Fact (ringChar K).Prime := ⟨hp⟩
      haveI : CharP K (ringChar K) := ringChar.charP K
      haveI : CharP L (ringChar K) := hc ▸ ringChar.charP L
      letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
      letI : Algebra (ZMod (ringChar K)) L := ZMod.algebra L _
      exact OMA.S_mo_311050.aux (ZMod (ringChar K)) K L Cardinal.mk_le_aleph0 hK' hL' hcard
    · haveI : CharP K 0 := h0 ▸ ringChar.charP K
      haveI : CharP L 0 := (hc ▸ h0) ▸ ringChar.charP L
      haveI : CharZero K := CharP.charP_to_charZero K
      haveI : CharZero L := CharP.charP_to_charZero L
      exact OMA.S_mo_311050.aux ℚ K L Cardinal.mk_le_aleph0 hK' hL' hcard
