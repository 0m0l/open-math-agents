import OMAReductions.R_oeis_a254661_R3_H2_R1
import Mathlib

-- Step oeis-a254661.R3.H2.R1.H2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A254661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352836

/-!
# The oblique direction modulo 19

A hypothetical exception with nonnegative y,z would have x = 8y = 8z
modulo 19. We rotate x,y while fixing z. Comparing the old and new
congruences with 8z improves divisibility of x-8y by another power of 19.
Induction gives x = 8y over the integers, contradicting oddness.

The tables are finite checks on residue triples. The implication for
arbitrary integers uses the exact isometries in the plane lemmas.
-/

namespace A254661.Oblique

open OMA.R_oeis_a254661_R3_H2_R1

private theorem plane19_0 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 19 ∣ x+6*y+3*z) : False := by
  have b := narrow bad e h
  have c := turn bad 19 (-11*x+48*y+24*z) (2*x+12*y-13*z) (4*x+5*y+12*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 19^2*e)
  omega

private theorem plane19_1 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 19 ∣ x+5*y+z) : False := by
  have b := narrow bad e h
  have c := turn bad 19 (7*x-60*y-12*z) (x+5*y-18*z) (5*x+6*y+5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 19^2*e)
  omega

private theorem plane19_2 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2) (hy : 0 ≤ y)
    (d : 19 ∣ x+8*y) : False := by
  have b := narrow bad e h
  have c := turn bad 19 (13*x-48*y) (19*z) (4*x+13*y) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 19^2*e)
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table19 :
    ∀ i : ℕ, i < 19 → ∀ j : ℕ, j < 19 → ∀ k : ℕ, k < 19 →
    let x := (i:ℤ)
    let y := (j:ℤ)
    let z := (k:ℤ)
    (x^2+12*y^2+12*z^2)%19 ∈ ([2,3,8,10,12,13,14,15,18] : List ℤ) →
      (19 ∣ x+6*y+3*z) ∨
      (19 ∣ x+6*y-3*z) ∨
      (19 ∣ x-6*y+3*z) ∨
      (19 ∣ x-6*y-3*z) ∨
      (19 ∣ x+3*y+6*z) ∨
      (19 ∣ x-3*y+6*z) ∨
      (19 ∣ x+3*y-6*z) ∨
      (19 ∣ x-3*y-6*z) ∨
      (19 ∣ x+5*y+z) ∨
      (19 ∣ x+5*y-z) ∨
      (19 ∣ x-5*y+z) ∨
      (19 ∣ x-5*y-z) ∨
      (19 ∣ x+y+5*z) ∨
      (19 ∣ x-y+5*z) ∨
      (19 ∣ x+y-5*z) ∨
      (19 ∣ x-y-5*z) ∨
      (19 ∣ x+8*y) ∨
      (19 ∣ x+8*z) ∨
      (19 ∣ x-8*y ∧ 19 ∣ x-8*z) := by
  dsimp only
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem case19 {N x y z : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (r : N%19 ∈ ([2,3,8,10,12,13,14,15,18] : List ℤ)) :
    (19 ∣ x-8*y ∧ 19 ∣ x-8*z) := by
  have lt (t : ℤ) : (t%19).toNat < 19 := by omega
  have w := table19 _ (lt x) _ (lt y) _ (lt z)
  dsimp only at w
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),reduce_form _ e] at w
  rcases w r with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · exfalso
    exact plane19_0 (y:=y) (z:=z) bad e h (by omega)
  · exfalso
    exact plane19_0 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_0 (y:=-z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=y) (z:=z) bad e h (by omega)
  · exfalso
    exact plane19_1 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_1 (y:=-z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane19_2 (y:=y) (z:=z) bad e h hy (by omega)
  · exfalso
    exact plane19_2 (y:=z) (z:=y) bad (by linarith only [e]) h hz (by omega)
  · omega

private theorem all_pow (p y : ℤ) (hp : 1 < p)
    (h : ∀ k : ℕ, p^k ∣ y) : y=0 := by
  by_contra ne
  have pos := Int.natAbs_pos.mpr ne
  have d := Int.natAbs_dvd_natAbs.mpr (h y.natAbs)
  rw [Int.natAbs_pow] at d
  exact (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ p.natAbs) y.natAbs)).not_ge (Nat.le_of_dvd pos d)


set_option maxHeartbeats 1200000 in
theorem tilted_case : OMA.R_oeis_a254661_R3_H2_R1.H2 := by
  intro N odd active start
  by_contra bad
  have divides (i : ℕ) : ∀ x y z : ℤ, x^2+12*y^2+12*z^2=N → x%3=2 →
      0 ≤ y → 0 ≤ z → (19:ℤ)^i ∣ x-8*y := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro x y z e h hy hz
      have d := (case19 bad e h hy hz active).1
      obtain ⟨X,hX⟩ := (show 19 ∣ 13*x+48*y by omega)
      obtain ⟨Y,hY⟩ := (show 19 ∣ 4*x-13*y by omega)
      have en : X^2+12*z^2+12*|Y|^2=N := by
        rw [sq_abs]
        apply mul_left_cancel₀ (by decide : (19:ℤ)^2≠0)
        calc
          _ = (19*X)^2+12*(19*z)^2+12*(19*Y)^2 := by ring
          _ = _ := by rw [←hX,←hY];linear_combination 19^2*e
      have dx := ih X z |Y| en (by omega) hz (abs_nonneg _)
      have dy := ih x z y (by linarith only [e]) h hz hy
      have g : (19:ℤ)^i ∣ x-X := by
        rw [show x-X=(x-8*z)-(X-8*z) by ring]
        exact dvd_sub dy dx
      have co : IsCoprime (19:ℤ) 6 := by decide +kernel
      apply (co.pow_left (m:=i+1)).dvd_of_dvd_mul_left
      rw [show 6*(x-8*y)=19*(x-X) by omega,pow_succ']
      exact mul_dvd_mul_left _ g
  obtain ⟨x,y,z,e,h⟩ := start
  have eq : x^2+12*|y|^2+12*|z|^2=N := by simpa only [sq_abs] using e
  have v := all_pow 19 (x-8*|y|) (by decide) fun i =>
    divides i x |y| |z| eq h (abs_nonneg _) (abs_nonneg _)
  have a : x=8*|y| := by omega
  rw [a,mul_pow,sq_abs] at e
  omega

end A254661.Oblique

theorem OMA.solution : OMA.R_oeis_a254661_R3_H2_R1.H2 := A254661.Oblique.tilted_case
