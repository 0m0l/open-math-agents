import OMAStatements.S_mo_290410
import Mathlib.Tactic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  have htf : ∀ (n : ℕ), n ≠ 0 → ∀ x : ℤ, n • x = 0 → x = 0 := by
    intro n hn x hx
    rw [nsmul_eq_mul] at hx
    rcases mul_eq_zero.mp hx with h1 | h1
    · exact absurd (by exact_mod_cast h1) hn
    · exact h1
  have key := h ℤ ℤ (ZMod 2) (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2)) ?_ ?_ ?_ htf htf
    2 (by norm_num) 1 (by decide)
  · exact absurd key (by decide)
  · intro a b hab
    simp only [AddMonoidHom.coe_mulLeft] at hab
    omega
  · intro c
    exact ⟨c.val, by simp⟩
  · intro b
    show ((b : ZMod 2)) = 0 ↔ ∃ a : ℤ, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by push_cast at hc; omega⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, by push_cast; ring⟩
