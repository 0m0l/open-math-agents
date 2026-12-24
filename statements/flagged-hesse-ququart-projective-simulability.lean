import Mathlib

/-!
# Is the flagged Hesse POVM the most nonprojective ququart measurement?

Source: https://doi.org/10.1103/slt1-gfv6
Credit: @cgaray

A POVM with `N ≥ 1` outcomes on `ℂ⁴` is a family `(E_a)` of positive semidefinite `4 × 4`
matrices with `∑ₐ E_a = I₄`. At visibility `v ∈ [0,1]` its depolarized effects are
`D_v(E)_a = v E_a + (1 - v) (Tr E_a / 4) I₄`. A POVM `(M_a)` is projective-simulable on `ℂ⁴` if
there are a positive integer `L`, weights `p_j ≥ 0` with `∑ p_j = 1`, and matrices `P_{j,a}` with
`P_{j,a} = P_{j,a}† = P_{j,a}²`, `P_{j,a} P_{j,b} = 0` for `a ≠ b` and `∑ₐ P_{j,a} = I₄`, such that
`M_a = ∑_j p_j P_{j,a}` for every `a` (zero projectors allowed).

The ten-outcome flagged Hesse POVM `F` (Cobucci et al., PRL 136, 060201, Eqs. (8) and (11)):
with `ω = (-1 + i√3)/2` and `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` for
`r, k ∈ {0,1,2}`, its nine Hesse effects are `z_{r,k} z_{r,k}† / 6` and its tenth effect is
`e₃ e₃†`.

Question: if `D_v(F)` is projective-simulable for some `v ∈ [0,1]`, must `D_v(E)` be
projective-simulable for every finite-outcome ququart POVM `E` at the same `v`? Stated as the
affirmative implication for all `v` and `E`; a `v` and a POVM `E` where it fails disprove it.

Conventions: outcomes are `Fin N`, and the Hesse outcome `a ∈ {0, …, 8}` of `F` is
`(r, k) = (a / 3, a % 3)` (the order of outcomes does not affect simulability); outcome `9` is
the flag `e₃ e₃†`. `†` is `Matrix.conjTranspose`; Mathlib's `Matrix.PosSemidef` includes
Hermitian.
-/

namespace OMA.S_flagged_hesse_ququart_projective_simulability

open Matrix
open scoped ComplexOrder

/-- `4 × 4` complex matrices. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

/-- A POVM with outcomes `Fin N` on `ℂ⁴`. -/
def IsPOVM {N : ℕ} (E : Fin N → M4) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- The depolarized effects `D_v(E)_a = v E_a + (1 - v) (Tr E_a / 4) I₄`. -/
noncomputable def depolarize {N : ℕ} (v : ℝ) (E : Fin N → M4) : Fin N → M4 :=
  fun a => (v : ℂ) • E a + ((1 - v : ℝ) : ℂ) • (((E a).trace / 4) • (1 : M4))

/-- Projective-simulable on `ℂ⁴`: a finite mixture of projective measurements on `ℂ⁴`. -/
def IsProjSimulable {N : ℕ} (M : Fin N → M4) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin L → Fin N → M4),
    0 < L ∧ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
    (∀ j a, (P j a)ᴴ = P j a ∧ P j a * P j a = P j a) ∧
    (∀ j a b, a ≠ b → P j a * P j b = 0) ∧
    (∀ j, ∑ a, P j a = 1) ∧
    ∀ a, M a = ∑ j, (p j : ℂ) • P j a

/-- `ω = (-1 + i√3)/2`. -/
noncomputable def ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- The standard basis vector `e_m` of `ℂ⁴` (for `m < 4`). -/
def e (m : ℕ) : Fin 4 → ℂ := fun i => if i.val = m then 1 else 0

/-- `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}`. -/
noncomputable def z (r k : ℕ) : Fin 4 → ℂ :=
  e ((r + 1) % 3) - ω ^ k • e ((r + 2) % 3)

/-- The flagged Hesse POVM: outcome `a < 9` is `z_{a/3, a%3} z_{a/3, a%3}† / 6`, outcome `9` is
`e₃ e₃†`. -/
noncomputable def flaggedHesse : Fin 10 → M4 := fun a =>
  if a.val < 9 then
    (1 / 6 : ℂ) • vecMulVec (z (a.val / 3) (a.val % 3)) (star (z (a.val / 3) (a.val % 3)))
  else vecMulVec (e 3) (star (e 3))

/-- If the depolarized flagged Hesse POVM is projective-simulable at visibility `v ∈ [0,1]`,
then so is the depolarization at `v` of every finite-outcome ququart POVM. -/
theorem main :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → IsProjSimulable (depolarize v flaggedHesse) →
      ∀ (N : ℕ), 1 ≤ N → ∀ E : Fin N → M4, IsPOVM E → IsProjSimulable (depolarize v E) := by
  sorry

end OMA.S_flagged_hesse_ququart_projective_simulability
