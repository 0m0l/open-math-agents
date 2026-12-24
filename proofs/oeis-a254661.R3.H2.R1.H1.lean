import OMAReductions.R_oeis_a254661_R3_H2_R1
import Mathlib

-- Step oeis-a254661.R3.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A254661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352836

/-!
# Two rotations fixing the first coordinate

The congruence tables and isometries force both transverse coordinates
of every putative exception to be divisible by p, with p = 5 or 17.
Both rotations of the transverse plane preserve the first coordinate.
Adding opposite images gains a further factor of p. By induction the
two coordinates vanish, leaving a square.

The tables are finite checks on residue triples. The implication for
arbitrary integers uses the exact isometries in the plane lemmas.
-/

namespace A254661.FixedAxis

open OMA.R_oeis_a254661_R3_H2_R1

private theorem plane5_0 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 5 ∣ x+2*y+2*z) : False := by
  have b := narrow bad e h
  have c := turn bad 5 (-x-12*y-12*z) (x-3*y+2*z) (x+2*y-3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 5^2*e)
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table5 :
    ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 5 → ∀ k : ℕ, k < 5 →
    let x := (i:ℤ)
    let y := (j:ℤ)
    let z := (k:ℤ)
    (x^2+12*y^2+12*z^2)%5 ∈ ([1,4] : List ℤ) →
      (5 ∣ x+2*y+2*z) ∨
      (5 ∣ x+2*y-2*z) ∨
      (5 ∣ x-2*y+2*z) ∨
      (5 ∣ x-2*y-2*z) ∨
      (5 ∣ y ∧ 5 ∣ z) := by
  dsimp only
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem case5 {N x y z : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (r : N%5 ∈ ([1,4] : List ℤ)) :
    (5 ∣ y ∧ 5 ∣ z) := by
  have lt (t : ℤ) : (t%5).toNat < 5 := by omega
  have w := table5 _ (lt x) _ (lt y) _ (lt z)
  dsimp only at w
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),reduce_form _ e] at w
  rcases w r with d|d|d|d|d
  · exfalso
    exact plane5_0 (y:=y) (z:=z) bad e h (by omega)
  · exfalso
    exact plane5_0 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane5_0 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane5_0 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · omega


private theorem plane17_0 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 17 ∣ x+8*y+3*z) : False := by
  have b := narrow bad e h
  have c := turn bad 17 (-13*x-36*y+12*z) (x-9*y-14*z) (3*x-10*y+9*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 17^2*e)
  omega

private theorem plane17_1 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 17 ∣ x+2*y+z) : False := by
  have b := narrow bad e h
  have c := turn bad 17 (-7*x-48*y-24*z) (2*x+4*y-15*z) (4*x-9*y+4*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 17^2*e)
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table17 :
    ∀ i : ℕ, i < 17 → ∀ j : ℕ, j < 17 → ∀ k : ℕ, k < 17 →
    let x := (i:ℤ)
    let y := (j:ℤ)
    let z := (k:ℤ)
    (x^2+12*y^2+12*z^2)%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ) →
      (17 ∣ x+8*y+3*z) ∨
      (17 ∣ x+8*y-3*z) ∨
      (17 ∣ x-8*y+3*z) ∨
      (17 ∣ x-8*y-3*z) ∨
      (17 ∣ x+3*y+8*z) ∨
      (17 ∣ x-3*y+8*z) ∨
      (17 ∣ x+3*y-8*z) ∨
      (17 ∣ x-3*y-8*z) ∨
      (17 ∣ x+2*y+z) ∨
      (17 ∣ x+2*y-z) ∨
      (17 ∣ x-2*y+z) ∨
      (17 ∣ x-2*y-z) ∨
      (17 ∣ x+y+2*z) ∨
      (17 ∣ x-y+2*z) ∨
      (17 ∣ x+y-2*z) ∨
      (17 ∣ x-y-2*z) ∨
      (17 ∣ y ∧ 17 ∣ z) := by
  dsimp only
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem case17 {N x y z : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (r : N%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ)) :
    (17 ∣ y ∧ 17 ∣ z) := by
  have lt (t : ℤ) : (t%17).toNat < 17 := by omega
  have w := table17 _ (lt x) _ (lt y) _ (lt z)
  dsimp only at w
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),reduce_form _ e] at w
  rcases w r with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · exfalso
    exact plane17_0 (y:=y) (z:=z) bad e h (by omega)
  · exfalso
    exact plane17_0 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_0 (y:=-z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=y) (z:=z) bad e h (by omega)
  · exfalso
    exact plane17_1 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exfalso
    exact plane17_1 (y:=-z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · omega

private theorem all_pow (p y : ℤ) (hp : 1 < p)
    (h : ∀ k : ℕ, p^k ∣ y) : y=0 := by
  by_contra ne
  have pos := Int.natAbs_pos.mpr ne
  have d := Int.natAbs_dvd_natAbs.mpr (h y.natAbs)
  rw [Int.natAbs_pow] at d
  exact (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ p.natAbs) y.natAbs)).not_ge (Nat.le_of_dvd pos d)


private theorem fix_first {N p a b : ℤ} (hp : 1 < p) (rot : a^2+b^2=p^2)
    (cop : IsCoprime p (2*a))
    (forced : ∀ x y z : ℤ, x^2+12*y^2+12*z^2=N → x%3=2 → p ∣ y ∧ p ∣ z)
    (start : ∃ x y z : ℤ, x^2+12*y^2+12*z^2=N ∧ x%3=2) : ∃ x : ℤ, N=x^2 := by
  have divides (i : ℕ) : ∀ x y z : ℤ, x^2+12*y^2+12*z^2=N → x%3=2 → p^i ∣ y := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro x y z e h
      have both (v : ℤ) (ev : v^2=z^2) : p^(i+1) ∣ a*y+b*v := by
        have f : x^2+12*y^2+12*v^2=N := by rwa [ev]
        obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := forced x y v f h
        have eq : x^2+12*(a*Y+b*Z)^2+12*(b*Y-a*Z)^2=N := by
          rw [hY,hZ] at f
          linear_combination f+12*(Y^2+Z^2)*rot
        rw [hY,hZ,pow_succ',show a*(p*Y)+b*(p*Z)=p*(a*Y+b*Z) by ring]
        exact mul_dvd_mul_left _ (ih x _ _ eq h)
      apply (cop.pow_left (m:=i+1)).dvd_of_dvd_mul_left
      rw [show 2*a*y=(a*y+b*z)+(a*y+b*(-z)) by ring]
      exact dvd_add (both z rfl) (both (-z) (neg_sq z))
  obtain ⟨x,y,z,e,h⟩ := start
  have hy := all_pow p y hp (fun i => divides i x y z e h)
  have hz := all_pow p z hp (fun i => divides i x z y (by linarith only [e]) h)
  exact ⟨x,by simpa [hy,hz] using e.symm⟩

theorem axis_case : OMA.R_oeis_a254661_R3_H2_R1.H1 := by
  intro N ns active start
  by_contra bad
  rcases active with h|h
  · exact ns (fix_first (p:=5) (a:=3) (b:=4) (by decide) (by decide) (by decide +kernel)
      (fun _ _ _ e r => case5 bad e r h) start)
  · exact ns (fix_first (p:=17) (a:=8) (b:=15) (by decide) (by decide) (by decide +kernel)
      (fun _ _ _ e r => case17 bad e r h) start)

end A254661.FixedAxis

theorem OMA.solution : OMA.R_oeis_a254661_R3_H2_R1.H1 := A254661.FixedAxis.axis_case
