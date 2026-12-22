import OMAStatements.S_mo_251258
import Mathlib

namespace OMA.Aux251258

theorem exists_inv_exp (p : ℕ) (h : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ k j : ℕ, 5 * k = 1 + j * (p - 1) := by
  rcases h with h | h
  · exact ⟨4 * ((p - 1) / 5) + 1, 4, by omega⟩
  · exact ⟨2 * ((p - 1) / 5) + 1, 2, by omega⟩

theorem pow5_inj (p : ℕ) [Fact p.Prime] (h : p % 5 = 2 ∨ p % 5 = 3) :
    Function.Injective (fun x : ZMod p => x ^ 5) := by
  obtain ⟨k, j, hkj⟩ := exists_inv_exp p h
  have hinv : ∀ x : ZMod p, (x ^ 5) ^ k = x := by
    intro x
    rw [← pow_mul, hkj]
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega)]
    · rw [pow_add, pow_one, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
  intro a b hab
  have hk := congrArg (fun y => y ^ k) hab
  dsimp only at hk
  rw [hinv a, hinv b] at hk
  exact hk

end OMA.Aux251258

theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p _ h
  have hinj := OMA.Aux251258.pow5_inj p h
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 5) := Finite.injective_iff_bijective.mp hinj
  have hf : Function.Bijective
      (fun q : {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1} => q.1.2) := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hbd
      dsimp only at hbd hab hcd
      subst hbd
      have h5 : a ^ 5 = c ^ 5 := by linear_combination hcd - hab
      have hac : a = c := hinj h5
      subst hac
      rfl
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 (y ^ 2 + 1)
      dsimp only at hx
      refine ⟨⟨(x, y), ?_⟩, rfl⟩
      dsimp only
      rw [hx]
      ring
  exact (Fintype.card_of_bijective hf).trans (ZMod.card p)
