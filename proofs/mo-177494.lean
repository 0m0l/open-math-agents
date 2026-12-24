import OMAStatements.S_mo_177494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177494.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro k hk
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hk with ⟨t, ht⟩; omega
    exact ⟨(ZMod.chineseRemainder hcop).symm.toAddEquiv⟩
  · intro m hm
    haveI : NeZero (2 * m) := ⟨by omega⟩
    have hcard : Nat.card (ZMod 2 × ZMod (2 * m)) = 4 * m := by
      rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring
    have hexp : ∀ x : ZMod 2 × ZMod (2 * m), (2 * m) • x = 0 := fun ⟨a, b⟩ ↦ by
      ext
      · rw [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, Nat.cast_mul,
          show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_mul]
      · rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hncyc : ¬ ∃ g : ZMod 2 × ZMod (2 * m),
        ∀ x : ZMod 2 × ZMod (2 * m), ∃ r : ℕ, r • g = x := by
      rintro ⟨g, hgen⟩
      let S : Finset (ZMod 2 × ZMod (2 * m)) := (Finset.range (2 * m)).image (fun r ↦ r • g)
      have hsub : (Finset.univ : Finset (ZMod 2 × ZMod (2 * m))) ⊆ S := by
        intro x _
        rcases hgen x with ⟨r, rfl⟩
        refine Finset.mem_image.mpr ⟨r % (2 * m), Finset.mem_range.mpr (Nat.mod_lt r (by omega)), ?_⟩
        conv_rhs => rw [← Nat.div_add_mod r (2 * m)]
        have hkill : (2 * m * (r / (2 * m))) • g = 0 := by
          rw [mul_nsmul g (2 * m) (r / (2 * m)), hexp g, smul_zero]
        rw [add_nsmul, hkill, zero_add]
      have hle : Fintype.card (ZMod 2 × ZMod (2 * m)) ≤ 2 * m := by
        calc Fintype.card (ZMod 2 × ZMod (2 * m))
            = (Finset.univ : Finset (ZMod 2 × ZMod (2 * m))).card := rfl
          _ ≤ S.card := Finset.card_le_card hsub
          _ ≤ (Finset.range (2 * m)).card := Finset.card_image_le
          _ = 2 * m := Finset.card_range _
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at hle
      omega
    exact ⟨hcard, hexp, hncyc⟩
  · refine ⟨?_, by decide, fun x ↦ ?_⟩
    · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    · funext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
        show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
