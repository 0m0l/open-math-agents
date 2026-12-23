import OMAStatements.S_mo_405171
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  classical
  intro F _ _
  constructor
  · intro d hd
    rw [← Fintype.card_units]
    constructor
    · intro hs
      have hi := Finite.injective_iff_surjective.mpr hs
      by_contra hn
      obtain ⟨p, hp, hpd, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hpc
      have hpow : u ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp (hu.symm ▸ hpd)
      have he : u = 1 := by
        apply Units.ext
        apply hi
        change (u : F) ^ d = (1 : F) ^ d
        rw [one_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
      exact hp.ne_one (hu.symm.trans (he ▸ orderOf_one))
    · intro hc x
      by_cases hx : x = 0
      · exact ⟨0, (zero_pow (Nat.ne_of_gt hd)).trans hx.symm⟩
      have h : Nat.Coprime (Nat.card Fˣ) d := by
        rw [Nat.card_eq_fintype_card]
        exact hc.symm
      obtain ⟨u, hu⟩ := (powCoprime h).surjective (Units.mk0 x hx)
      change u ^ d = Units.mk0 x hx at hu
      exact ⟨u.val, by change (u : F) ^ d = x; rw [← Units.val_pow_eq_pow_val, hu]; rfl⟩
  · intro p _ _
    exact ⟨frobenius_inj F p, Finite.surjective_of_injective (frobenius_inj F p)⟩
