import OMAStatements.S_mo_177494

namespace OMA.S_mo_177494.Sol1

theorem two_m_smul (m : ℕ) (x : ZMod 2 × ZMod (2 * m)) : (2 * m) • x = 0 := by
  ext
  · rw [Prod.smul_fst, Prod.fst_zero]
    generalize x.1 = y
    rw [mul_comm, mul_smul]
    have h2 : ∀ y : ZMod 2, 2 • y = 0 := by decide
    rw [h2, smul_zero]
  · rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem card_eq (m : ℕ) (hm : 1 ≤ m) : Nat.card (ZMod 2 × ZMod (2 * m)) = 4 * m := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

theorem not_cyc (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ g : ZMod 2 × ZMod (2 * m), ∀ x : ZMod 2 × ZMod (2 * m), ∃ r : ℕ, r • g = x := by
  rintro ⟨g, hg⟩
  haveI : NeZero (2 * m) := ⟨by omega⟩
  have hsurj : Function.Surjective (fun r : Fin (2 * m) => (r : ℕ) • g) := by
    intro x
    obtain ⟨r, hr⟩ := hg x
    refine ⟨⟨r % (2 * m), Nat.mod_lt _ (by omega)⟩, ?_⟩
    simp only
    rw [← hr]
    conv_rhs => rw [← Nat.mod_add_div r (2 * m)]
    rw [add_smul, mul_smul, two_m_smul, add_zero]
  have h1 := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fin] at h1
  have h2 := card_eq m hm
  rw [Nat.card_eq_fintype_card] at h2
  omega

end OMA.S_mo_177494.Sol1

open OMA.S_mo_177494.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_177494.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro k hk
    have hc : Nat.Coprime 2 k := (Nat.coprime_two_left).2 hk
    exact ⟨(ZMod.chineseRemainder hc).symm.toAddEquiv⟩
  · intro m hm
    exact ⟨card_eq m hm, two_m_smul m, not_cyc m hm⟩
  · refine ⟨?_, by norm_num, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    · intro x; ext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      generalize x i = a
      revert a; decide
