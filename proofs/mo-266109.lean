import OMAStatements.S_mo_266109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266109.main := by
  intro p hp I G _ _ _ P _ _ hP hquot hcop f
  have hker : P ≤ f.ker := by
    intro x hx
    obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
    have hk' : x ^ (p ^ k) = 1 := by
      have := congrArg Subtype.val hk
      simpa using this
    have h1 : orderOf (f x) ∣ p ^ k := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk', map_one])
    have h2 : orderOf (f x) ∣ Fintype.card G := orderOf_dvd_card
    have hc : Nat.Coprime (p ^ k) (Fintype.card G) := Nat.Coprime.pow_left k hcop
    have h3 : orderOf (f x) = 1 := Nat.eq_one_of_dvd_coprimes hc h1 h2
    rw [MonoidHom.mem_ker]
    exact orderOf_eq_one_iff.mp h3
  let g : I ⧸ P →* f.range := QuotientGroup.lift P f.rangeRestrict (by
    intro x hx
    rw [MonoidHom.mem_ker, ← MonoidHom.mem_ker, MonoidHom.ker_rangeRestrict]
    exact hker hx)
  have hsurj : Function.Surjective g := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact isCyclic_of_surjective g hsurj
