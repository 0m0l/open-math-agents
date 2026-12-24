import OMAStatements.S_mo_290410
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_290410

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  have ht : ∀ n : ℕ, n ≠ 0 → ∀ x : ℤ, n • x = 0 → x = 0 := by
    intro n hn x hx
    rw [Int.nsmul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Int.ofNat_ne_zero.mpr hn)
  have hi : Function.Injective (AddMonoidHom.mulLeft (2 : ℤ)) := by
    intro a b hab
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) hab
  have hg : Function.Surjective (Int.castAddHom (ZMod 2)) :=
    ZMod.intCast_surjective
  have he : ∀ b : ℤ, Int.castAddHom (ZMod 2) b = 0 ↔
      ∃ a : ℤ, AddMonoidHom.mulLeft (2 : ℤ) a = b := by
    intro b
    change (b : ZMod 2) = 0 ↔ ∃ a : ℤ, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun a => eq_comm
  have hz : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
  exact one_ne_zero (h ℤ ℤ (ZMod 2) _ _ hi hg he ht ht 2 (by decide) 1 hz)
