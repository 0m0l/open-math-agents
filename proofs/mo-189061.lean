import OMAStatements.S_mo_189061
import Mathlib

/-!
An exact counterexample to Ludwig's constant-perturbation question.
Cherng-tiao Perng previously gave a numerical counterexample.
Source: https://mathoverflow.net/questions/189061
Credit: @zarnab222-dev
-/

open Polynomial OMA.S_mo_189061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189061.main) := by
  intro claim
  let q : ℝ[X] := C 2 * X ^ 2 + X + C 15
  have e (z : ℂ) : q.eval₂ Complex.ofRealHom z = 2 * z ^ 2 + z + 15 := by simp [q]
  obtain ⟨z, hz, h⟩ := claim (q ^ 4 - C ((15 : ℝ) ^ 4)) (by simp [q])
    ⟨⟨1, 3⟩, by norm_num, by
      have : (2 * ⟨1, 3⟩ ^ 2 + ⟨1, 3⟩ + 15 : ℂ) = 15 * Complex.I := by
        apply Complex.ext <;> norm_num [pow_two]
      simp [eval₂_pow, e, this, mul_pow, show Complex.I ^ 4 = 1 by norm_num [pow_succ]]⟩ (15 ^ 4)
  simp [eval₂_pow, e] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  norm_num [pow_two] at hi hr
  have : z.im * (4 * z.re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> nlinarith
