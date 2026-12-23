import OMAStatements.S_mo_256854
import Mathlib

private lemma intRoot (q : ℚ) (n : ℤ) (h : q^2 = n) : ∃ z : ℤ, (z : ℚ) = q := by
  have hh := congrArg Rat.den h
  simp [Rat.den_pow] at hh
  have hd : q.den = 1 := by nlinarith
  exact ⟨q.num, by simpa [hd] using Rat.num_div_den q⟩

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  let n : ℤ := 9*x^5-54*x^3+2*x^2-27*x
  have hn : (3*y)^2 = (n:ℚ) := by dsimp [n]; push_cast; linarith only [h]
  obtain ⟨z,hz⟩ := intRoot _ _ hn
  rw [← hz] at hn
  have he : z^2 = n := by exact_mod_cast hn
  have hm := congrArg (fun a : ℤ => (a : ZMod 3)) he
  dsimp [n] at hm
  push_cast at hm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp
  generalize (x : ZMod 3) = a at *
  generalize (z : ZMod 3) = b at *
  revert hm
  decide +revert
