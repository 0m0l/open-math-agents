import OMAStatements.S_mo_356351
import Mathlib

private def psi : (ZMod 3)ˣ →* ℤˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by decide

theorem OMA.solution : type_of% @OMA.S_mo_356351.main := by
  intro A _ _
  constructor
  · rintro ⟨χ, hχ⟩
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hχ
    have ha' : χ a = -1 := (Int.units_eq_one_or (χ a)).resolve_left (by simpa using ha)
    have hpow : χ a ^ orderOf a = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    rw [ha', neg_one_pow_eq_one_iff_even (by decide)] at hpow
    exact (even_iff_two_dvd.1 hpow).trans (orderOf_dvd_card)
  · intro h2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2
    set sq : A →* A := powMonoidHom 2 with hsq
    have hni : ¬ Function.Injective sq := by
      intro hinj
      have : sq g = sq 1 := by
        simp [hsq, ← hg, pow_orderOf_eq_one]
      have := hinj this
      rw [this, orderOf_one] at hg
      exact absurd hg (by decide)
    have hns : ¬ Function.Surjective sq := fun hs =>
      hni (Finite.injective_iff_surjective.2 hs)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ sq.range := by
      by_contra hc; push_neg at hc
      exact hns fun b => hc b
    set Q := A ⧸ sq.range
    have hQ : ∀ q : Q, q ^ 2 = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H b =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact ⟨b, rfl⟩
    have hexp : Monoid.exponent Q ∣ 3 - 1 := Monoid.exponent_dvd_of_forall_pow_eq_one hQ
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : HasEnoughRootsOfUnity (ZMod 3) (Monoid.exponent Q) :=
      HasEnoughRootsOfUnity.of_dvd (ZMod 3) hexp
    have hq : (QuotientGroup.mk a : Q) ≠ 1 := by
      rwa [Ne, QuotientGroup.eq_one_iff]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q (ZMod 3) hq
    refine ⟨(psi.comp φ).comp (QuotientGroup.mk' sq.range), fun h => ?_⟩
    have := DFunLike.congr_fun h a
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.one_apply, psi,
      MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [QuotientGroup.mk'_apply, if_neg hφ] at this
    exact absurd this (by decide)
