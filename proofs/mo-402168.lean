import OMAStatements.S_mo_402168
import Mathlib

-- Problem: divisibility by ℓ^n of an element of order prime to ℓ (MathOverflow 402168)
-- Credit: @yhay81
-- With m = addOrderOf x coprime to ℓ^n, pick u with ℓ^n u ≡ 1 (mod m) and take y = u • x.

theorem OMA.solution : type_of% @OMA.S_mo_402168.main := by
  intro G _ _ x ℓ n hℓ hd
  have hm : 0 < addOrderOf x := addOrderOf_pos x
  have hc : Nat.Coprime (ℓ ^ n) (addOrderOf x) :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hd)
  rcases Nat.lt_or_ge 1 (addOrderOf x) with h1 | h1
  · obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
    refine ⟨u • x, ?_⟩
    rw [← mul_nsmul', ← mod_addOrderOf_nsmul, hu, one_nsmul]
  · have : addOrderOf x = 1 := by omega
    rw [AddMonoid.addOrderOf_eq_one_iff] at this
    exact ⟨0, by rw [this, smul_zero]⟩
