import OMAReductions.R_oeis_a003679_R1

/-!
Reduction of the sharp tail in OEIS A003679.
Credit: @teamwong111.

The ordered-cone argument follows the approach of @anywheredoor on the
3-adic classes. Here the norm multipliers are 11² and 25². The square
completion and bit-convolution lemmas are adapted from the merged R1 and R2
reductions by @thatoneguy006 and @BulletproofXXII, respectively.
-/

namespace PentagonalCover

open OMA.S_oeis_a003679

private theorem twice (k : ℕ) : 2 * pent k + 1*k = 3*k*k := by
  cases k with
  | zero => decide
  | succ k =>
    have sub : 3*(k+1)-1 = 3*k+2 := by omega
    have even : 2 ∣ (k+1)*(3*k+2) := by
      obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' k
      · exact ⟨(2*j+1)*(3*j+1), by ring⟩
      · exact ⟨(j+1)*(3*(2*j+1)+2), by ring⟩
    unfold pent
    rw [sub]
    nlinarith [Nat.div_mul_cancel even]

/-- Completing the square keeps the negative coordinate of the zeroth term. -/
private lemma square (k : ℕ) :
    (6*(k:ℤ)-1)^2 = 24*(pent k:ℤ)+1 := by
  have h : 2*(pent k:ℤ)+1*(k:ℤ) = 3*(k:ℤ)*k := by exact_mod_cast twice k
  nlinarith

private lemma decode {x : ℤ} (h : (-1 ≤ x ∧ 6 ∣ x+1)) : ∃ k : ℕ, x = 6*(k:ℤ)-1 := by
  obtain ⟨lower,j,hj⟩ := h
  exact ⟨j.toNat,by omega⟩

private lemma realize (n : ℕ) (X Y Z : ℤ)
    (hx : -1 ≤ X) (hy : -1 ≤ Y) (hz : -1 ≤ Z)
    (mx : 6 ∣ X+1) (my : 6 ∣ Y+1) (mz : 6 ∣ Z+1)
    (hnorm : X^2+Y^2+Z^2 = 24*(n:ℤ)+3) :
    ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  obtain ⟨a,rfl⟩ := decode ⟨hx,mx⟩
  obtain ⟨b,rfl⟩ := decode ⟨hy,my⟩
  obtain ⟨c,rfl⟩ := decode ⟨hz,mz⟩
  refine ⟨a,b,c,?_⟩
  have e : (n:ℤ) = (pent a:ℤ)+pent b+pent c := by nlinarith [square a,square b,square c]
  exact_mod_cast e

/-- After ordering the three absolute values, one integral matrix works on each sign cone. -/
private theorem ordered25 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : |6*y-1| ≤ |6*x-1|) (hyz : |6*z-1| ≤ |6*y-1|) :
    ∃ a b c : ℕ, 625*m+78 = pent a + pent b + pent c := by
  let X := 6*x-1
  let Y := 6*y-1
  let Z := 6*z-1
  change X^2+Y^2+Z^2 = _ at hnorm
  change |Y| ≤ |X| at hxy
  change |Z| ≤ |Y| at hyz
  by_cases hx : 0 ≤ X <;> by_cases hy : 0 ≤ Y <;> by_cases hz : 0 ≤ Z
  · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz] at hxy hyz
    apply realize (625*m+78) (25 * Z) (25 * Y) (25 * X)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    apply realize (625*m+78) (7 * Y + (-24:ℤ) * Z) (24 * Y + 7 * Z) (25 * X)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy), abs_of_nonneg hz] at hxy hyz
    apply realize (625*m+78) (25 * Z) (7 * X + (-24:ℤ) * Y) (24 * X + 7 * Y)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy), abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    apply realize (625*m+78) ((-15:ℤ) * Y + (-20:ℤ) * Z) ((-20:ℤ) * Y + 15 * Z) (25 * X)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy, abs_of_nonneg hz] at hxy hyz
    apply realize (625*m+78) ((-9:ℤ) * X + 12 * Y + (-20:ℤ) * Z) ((-12:ℤ) * X + 16 * Y + 15 * Z) ((-20:ℤ) * X + (-15:ℤ) * Y)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy, abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    apply realize (625*m+78) (25 * Y) ((-15:ℤ) * X + (-20:ℤ) * Z) ((-20:ℤ) * X + 15 * Z)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy), abs_of_nonneg hz] at hxy hyz
    apply realize (625*m+78) (25 * Z) ((-15:ℤ) * X + (-20:ℤ) * Y) ((-20:ℤ) * X + 15 * Y)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy), abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    apply realize (625*m+78) ((-20:ℤ) * Y + (-15:ℤ) * Z) ((-15:ℤ) * X + (-12:ℤ) * Y + 16 * Z) ((-20:ℤ) * X + 9 * Y + (-12:ℤ) * Z)
    all_goals first | omega | (push_cast; linear_combination 625*hnorm)

theorem lift25 (m : ℕ) (x y z : ℤ) (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3) :
    ∃ a b c : ℕ, 625*m+78 = pent a + pent b + pent c := by
  rcases le_total |6*y-1| |6*x-1| with hyx | hxy
  · rcases le_total |6*z-1| |6*y-1| with hzy | hyz
    · exact ordered25 m x y z hnorm hyx hzy
    · rcases le_total |6*z-1| |6*x-1| with hzx | hxz
      · exact ordered25 m x z y (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hzx hyz
      · exact ordered25 m z x y (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hxz hyx
  · rcases le_total |6*z-1| |6*x-1| with hzx | hxz
    · exact ordered25 m y x z (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hxy hzx
    · rcases le_total |6*z-1| |6*y-1| with hzy | hyz
      · exact ordered25 m y z x (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hzy hxz
      · exact ordered25 m z y x (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hyz hxy

private theorem decodeScaled (d A : ℤ) (hd : 0 < d) (hA : 0 ≤ A)
    (hres : 6*d ∣ A+d) : ∃ i : ℕ, A = d*(6*(i:ℤ)-1) := by
  obtain ⟨u,hu⟩ := hres
  have h : 0 ≤ u := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 6*d by omega) hneg.le
    omega
  exact ⟨u.toNat, by rw [Int.toNat_of_nonneg h]; linarith only [hu]⟩

private theorem realizeScaled (n : ℕ) (d A B C : ℤ) (hd : 0 < d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (rA : 6*d ∣ A+d) (rB : 6*d ∣ B+d) (rC : 6*d ∣ C+d)
    (hN : A^2+B^2+C^2 = d^2*(24*(n:ℤ)+3)) :
    ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  obtain ⟨a,rfl⟩ := decodeScaled d A hd hA rA
  obtain ⟨b,rfl⟩ := decodeScaled d B hd hB rB
  obtain ⟨c,rfl⟩ := decodeScaled d C hd hC rC
  have h : (6*(a:ℤ)-1)^2+(6*(b:ℤ)-1)^2+(6*(c:ℤ)-1)^2 = 24*(n:ℤ)+3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    linear_combination hN
  refine ⟨a,b,c,?_⟩
  have e : (n:ℤ) = (pent a:ℤ)+pent b+pent c := by nlinarith [square a,square b,square c]
  exact_mod_cast e

/- Each of the following fifteen lemmas gives the three rows of a rational matrix.
The norm identity is checked after clearing its denominator. The hypotheses
guarantee the three outputs are nonnegative and are 5 modulo 6. -/
private lemma form1 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-11:ℤ) * (6*z-1))
    (h2 : 0 ≤ (-11:ℤ) * (6*y-1))
    (h3 : 0 ≤ (-11:ℤ) * (6*x-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-11:ℤ) * (6*z-1)) ((-11:ℤ) * (6*y-1)) ((-11:ℤ) * (6*x-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form2 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-2:ℤ) * (6*x-1) + (-9:ℤ) * (6*y-1) + 6 * (6*z-1))
    (h2 : 0 ≤ (-6:ℤ) * (6*x-1) + 6 * (6*y-1) + 7 * (6*z-1))
    (h3 : 0 ≤ (-9:ℤ) * (6*x-1) + (-2:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-2:ℤ) * (6*x-1) + (-9:ℤ) * (6*y-1) + 6 * (6*z-1)) ((-6:ℤ) * (6*x-1) + 6 * (6*y-1) + 7 * (6*z-1)) ((-9:ℤ) * (6*x-1) + (-2:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form3 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-2:ℤ) * (6*x-1) + 6 * (6*y-1) + (-9:ℤ) * (6*z-1))
    (h2 : 0 ≤ (-6:ℤ) * (6*x-1) + 7 * (6*y-1) + 6 * (6*z-1))
    (h3 : 0 ≤ (-9:ℤ) * (6*x-1) + (-6:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-2:ℤ) * (6*x-1) + 6 * (6*y-1) + (-9:ℤ) * (6*z-1)) ((-6:ℤ) * (6*x-1) + 7 * (6*y-1) + 6 * (6*z-1)) ((-9:ℤ) * (6*x-1) + (-6:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form4 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-6:ℤ) * (6*x-1) + 9 * (6*y-1) + (-2:ℤ) * (6*z-1))
    (h2 : 0 ≤ (-6:ℤ) * (6*x-1) + (-2:ℤ) * (6*y-1) + 9 * (6*z-1))
    (h3 : 0 ≤ 7 * (6*x-1) + 6 * (6*y-1) + 6 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-6:ℤ) * (6*x-1) + 9 * (6*y-1) + (-2:ℤ) * (6*z-1)) ((-6:ℤ) * (6*x-1) + (-2:ℤ) * (6*y-1) + 9 * (6*z-1)) (7 * (6*x-1) + 6 * (6*y-1) + 6 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form5 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ 6 * (6*x-1) + (-2:ℤ) * (6*y-1) + (-9:ℤ) * (6*z-1))
    (h2 : 0 ≤ (-6:ℤ) * (6*x-1) + (-9:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1))
    (h3 : 0 ≤ 7 * (6*x-1) + (-6:ℤ) * (6*y-1) + 6 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 (6 * (6*x-1) + (-2:ℤ) * (6*y-1) + (-9:ℤ) * (6*z-1)) ((-6:ℤ) * (6*x-1) + (-9:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1)) (7 * (6*x-1) + (-6:ℤ) * (6*y-1) + 6 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form6 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ 6 * (6*x-1) + (-2:ℤ) * (6*y-1) + 9 * (6*z-1))
    (h2 : 0 ≤ 6 * (6*x-1) + 9 * (6*y-1) + (-2:ℤ) * (6*z-1))
    (h3 : 0 ≤ 7 * (6*x-1) + (-6:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 (6 * (6*x-1) + (-2:ℤ) * (6*y-1) + 9 * (6*z-1)) (6 * (6*x-1) + 9 * (6*y-1) + (-2:ℤ) * (6*z-1)) (7 * (6*x-1) + (-6:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form7 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-2:ℤ) * (6*x-1) + (-6:ℤ) * (6*y-1) + 9 * (6*z-1))
    (h2 : 0 ≤ 6 * (6*x-1) + 7 * (6*y-1) + 6 * (6*z-1))
    (h3 : 0 ≤ 9 * (6*x-1) + (-6:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-2:ℤ) * (6*x-1) + (-6:ℤ) * (6*y-1) + 9 * (6*z-1)) (6 * (6*x-1) + 7 * (6*y-1) + 6 * (6*z-1)) (9 * (6*x-1) + (-6:ℤ) * (6*y-1) + (-2:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form8 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (h1 : 0 ≤ (-2:ℤ) * (6*x-1) + 9 * (6*y-1) + (-6:ℤ) * (6*z-1))
    (h2 : 0 ≤ 6 * (6*x-1) + 6 * (6*y-1) + 7 * (6*z-1))
    (h3 : 0 ≤ 9 * (6*x-1) + (-2:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 1 ((-2:ℤ) * (6*x-1) + 9 * (6*y-1) + (-6:ℤ) * (6*z-1)) (6 * (6*x-1) + 6 * (6*y-1) + 7 * (6*z-1)) (9 * (6*x-1) + (-2:ℤ) * (6*y-1) + (-6:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 121*hnorm)

private lemma form9 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 1 * y + 1 * z) % 3 = 0)
    (h1 : 0 ≤ 17 * (6*x-1) + 20 * (6*y-1) + 20 * (6*z-1))
    (h2 : 0 ≤ 20 * (6*x-1) + (-25:ℤ) * (6*y-1) + 8 * (6*z-1))
    (h3 : 0 ≤ 20 * (6*x-1) + 8 * (6*y-1) + (-25:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 3 (17 * (6*x-1) + 20 * (6*y-1) + 20 * (6*z-1)) (20 * (6*x-1) + (-25:ℤ) * (6*y-1) + 8 * (6*z-1)) (20 * (6*x-1) + 8 * (6*y-1) + (-25:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 1089*hnorm)

private lemma form10 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 1 * y + 1 * z) % 3 = 2)
    (h1 : 0 ≤ (-11:ℤ) * (6*x-1) + 22 * (6*y-1) + 22 * (6*z-1))
    (h2 : 0 ≤ 22 * (6*x-1) + (-11:ℤ) * (6*y-1) + 22 * (6*z-1))
    (h3 : 0 ≤ 22 * (6*x-1) + 22 * (6*y-1) + (-11:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 3 ((-11:ℤ) * (6*x-1) + 22 * (6*y-1) + 22 * (6*z-1)) (22 * (6*x-1) + (-11:ℤ) * (6*y-1) + 22 * (6*z-1)) (22 * (6*x-1) + 22 * (6*y-1) + (-11:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 1089*hnorm)

private lemma form11 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 4 * y + 1 * z) % 9 = 1)
    (h1 : 0 ≤ (-10:ℤ) * (6*x-1) + 95 * (6*y-1) + 26 * (6*z-1))
    (h2 : 0 ≤ 65 * (6*x-1) + 26 * (6*y-1) + (-70:ℤ) * (6*z-1))
    (h3 : 0 ≤ 74 * (6*x-1) + (-10:ℤ) * (6*y-1) + 65 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 9 ((-10:ℤ) * (6*x-1) + 95 * (6*y-1) + 26 * (6*z-1)) (65 * (6*x-1) + 26 * (6*y-1) + (-70:ℤ) * (6*z-1)) (74 * (6*x-1) + (-10:ℤ) * (6*y-1) + 65 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 9801*hnorm)

private lemma form12 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 1 * y + 4 * z) % 9 = 7)
    (h1 : 0 ≤ 49 * (6*x-1) + (-50:ℤ) * (6*y-1) + 70 * (6*z-1))
    (h2 : 0 ≤ (-50:ℤ) * (6*x-1) + 49 * (6*y-1) + 70 * (6*z-1))
    (h3 : 0 ≤ 70 * (6*x-1) + 70 * (6*y-1) + 1 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 9 (49 * (6*x-1) + (-50:ℤ) * (6*y-1) + 70 * (6*z-1)) ((-50:ℤ) * (6*x-1) + 49 * (6*y-1) + 70 * (6*z-1)) (70 * (6*x-1) + 70 * (6*y-1) + 1 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 9801*hnorm)

private lemma form13 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 7 * y + 7 * z) % 9 = 4)
    (h1 : 0 ≤ 1 * (6*x-1) + 70 * (6*y-1) + 70 * (6*z-1))
    (h2 : 0 ≤ 70 * (6*x-1) + (-50:ℤ) * (6*y-1) + 49 * (6*z-1))
    (h3 : 0 ≤ 70 * (6*x-1) + 49 * (6*y-1) + (-50:ℤ) * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 9 (1 * (6*x-1) + 70 * (6*y-1) + 70 * (6*z-1)) (70 * (6*x-1) + (-50:ℤ) * (6*y-1) + 49 * (6*z-1)) (70 * (6*x-1) + 49 * (6*y-1) + (-50:ℤ) * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 9801*hnorm)

private lemma form14 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 7 * y + 7 * z) % 9 = 7)
    (h1 : 0 ≤ (-10:ℤ) * (6*x-1) + 74 * (6*y-1) + 65 * (6*z-1))
    (h2 : 0 ≤ 26 * (6*x-1) + 65 * (6*y-1) + (-70:ℤ) * (6*z-1))
    (h3 : 0 ≤ 95 * (6*x-1) + (-10:ℤ) * (6*y-1) + 26 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 9 ((-10:ℤ) * (6*x-1) + 74 * (6*y-1) + 65 * (6*z-1)) (26 * (6*x-1) + 65 * (6*y-1) + (-70:ℤ) * (6*z-1)) (95 * (6*x-1) + (-10:ℤ) * (6*y-1) + 26 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 9801*hnorm)

private lemma form15 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (r : (1 * x + 4 * y + 1 * z) % 9 = 7)
    (h1 : 0 ≤ 49 * (6*x-1) + 70 * (6*y-1) + (-50:ℤ) * (6*z-1))
    (h2 : 0 ≤ (-50:ℤ) * (6*x-1) + 70 * (6*y-1) + 49 * (6*z-1))
    (h3 : 0 ≤ 70 * (6*x-1) + 1 * (6*y-1) + 70 * (6*z-1)) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  apply realizeScaled (121*m+15) 9 (49 * (6*x-1) + 70 * (6*y-1) + (-50:ℤ) * (6*z-1)) ((-50:ℤ) * (6*x-1) + 70 * (6*y-1) + 49 * (6*z-1)) (70 * (6*x-1) + 1 * (6*y-1) + 70 * (6*z-1)) (by decide) h1 h2 h3
  all_goals first | omega | (push_cast; linear_combination 9801*hnorm)

private theorem residues11 (x y z : ℤ) :
    (1 * x + 1 * y + 1 * z) % 3 = 0 ∨
    (1 * x + 1 * y + 1 * z) % 3 = 2 ∨
    (1 * x + 4 * y + 1 * z) % 9 = 1 ∨
    (1 * x + 1 * y + 4 * z) % 9 = 7 ∨
    (1 * x + 7 * y + 7 * z) % 9 = 4 ∨
    (1 * x + 7 * y + 7 * z) % 9 = 7 ∨
    (1 * x + 4 * y + 1 * z) % 9 = 7 := by
  omega

private theorem ordered11 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : |6*y-1| ≤ |6*x-1|) (hyz : |6*z-1| ≤ |6*y-1|) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  let X := 6*x-1
  let Y := 6*y-1
  let Z := 6*z-1
  change |Y| ≤ |X| at hxy
  change |Z| ≤ |Y| at hyz
  by_cases hx : 0 ≤ X <;> by_cases hy : 0 ≤ Y <;> by_cases hz : 0 ≤ Z
  · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz] at hxy hyz
    rcases residues11 x y z with r | r | r | r | r | r | r
    · have hs : (0 ≤ (-2:ℤ) * X + 9 * Y + (-6:ℤ) * Z ∧ 0 ≤ 6 * X + 6 * Y + 7 * Z ∧ 0 ≤ 9 * X + (-2:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ 17 * X + 20 * Y + 20 * Z ∧ 0 ≤ 20 * X + (-25:ℤ) * Y + 8 * Z ∧ 0 ≤ 20 * X + 8 * Y + (-25:ℤ) * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form8 m x y z hnorm u v w
      · exact form9 m x y z hnorm r u v w
    · have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ (-11:ℤ) * X + 22 * Y + 22 * Z ∧ 0 ≤ 22 * X + (-11:ℤ) * Y + 22 * Z ∧ 0 ≤ 22 * X + 22 * Y + (-11:ℤ) * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form6 m x y z hnorm u v w
      · exact form10 m x y z hnorm r u v w
    · have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ (-10:ℤ) * X + 95 * Y + 26 * Z ∧ 0 ≤ 65 * X + 26 * Y + (-70:ℤ) * Z ∧ 0 ≤ 74 * X + (-10:ℤ) * Y + 65 * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form6 m x y z hnorm u v w
      · exact form11 m x y z hnorm r u v w
    · have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ 49 * X + (-50:ℤ) * Y + 70 * Z ∧ 0 ≤ (-50:ℤ) * X + 49 * Y + 70 * Z ∧ 0 ≤ 70 * X + 70 * Y + 1 * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form6 m x y z hnorm u v w
      · exact form12 m x y z hnorm r u v w
    · have hs : (0 ≤ 1 * X + 70 * Y + 70 * Z ∧ 0 ≤ 70 * X + (-50:ℤ) * Y + 49 * Z ∧ 0 ≤ 70 * X + 49 * Y + (-50:ℤ) * Z) := by omega
      rcases hs with ⟨u,v,w⟩
      exact form13 m x y z hnorm r u v w
    · have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ (-10:ℤ) * X + 74 * Y + 65 * Z ∧ 0 ≤ 26 * X + 65 * Y + (-70:ℤ) * Z ∧ 0 ≤ 95 * X + (-10:ℤ) * Y + 26 * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form6 m x y z hnorm u v w
      · exact form14 m x y z hnorm r u v w
    · have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ 49 * X + 70 * Y + (-50:ℤ) * Z ∧ 0 ≤ (-50:ℤ) * X + 70 * Y + 49 * Z ∧ 0 ≤ 70 * X + 1 * Y + 70 * Z) := by omega
      rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
      · exact form6 m x y z hnorm u v w
      · exact form15 m x y z hnorm r u v w
  · simp only [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    have hs : (0 ≤ (-2:ℤ) * X + 9 * Y + (-6:ℤ) * Z ∧ 0 ≤ 6 * X + 6 * Y + 7 * Z ∧ 0 ≤ 9 * X + (-2:ℤ) * Y + (-6:ℤ) * Z) ∨ (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) := by omega
    rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
    · exact form8 m x y z hnorm u v w
    · exact form6 m x y z hnorm u v w
  · simp only [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy), abs_of_nonneg hz] at hxy hyz
    have hs : (0 ≤ (-2:ℤ) * X + (-6:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 7 * Y + 6 * Z ∧ 0 ≤ 9 * X + (-6:ℤ) * Y + (-2:ℤ) * Z) ∨ (0 ≤ 6 * X + (-2:ℤ) * Y + (-9:ℤ) * Z ∧ 0 ≤ (-6:ℤ) * X + (-9:ℤ) * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + 6 * Z) ∨ (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) := by omega
    rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
    · exact form7 m x y z hnorm u v w
    · exact form5 m x y z hnorm u v w
    · exact form6 m x y z hnorm u v w
  · simp only [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy), abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    have hs : (0 ≤ 6 * X + (-2:ℤ) * Y + (-9:ℤ) * Z ∧ 0 ≤ (-6:ℤ) * X + (-9:ℤ) * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + 6 * Z) ∨ (0 ≤ 6 * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 6 * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ 7 * X + (-6:ℤ) * Y + (-6:ℤ) * Z) := by omega
    rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
    · exact form5 m x y z hnorm u v w
    · exact form6 m x y z hnorm u v w
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy, abs_of_nonneg hz] at hxy hyz
    have hs : (0 ≤ (-2:ℤ) * X + 6 * Y + (-9:ℤ) * Z ∧ 0 ≤ (-6:ℤ) * X + 7 * Y + 6 * Z ∧ 0 ≤ (-9:ℤ) * X + (-6:ℤ) * Y + (-2:ℤ) * Z) ∨ (0 ≤ (-6:ℤ) * X + 9 * Y + (-2:ℤ) * Z ∧ 0 ≤ (-6:ℤ) * X + (-2:ℤ) * Y + 9 * Z ∧ 0 ≤ 7 * X + 6 * Y + 6 * Z) := by omega
    rcases hs with ⟨u,v,w⟩ | ⟨u,v,w⟩
    · exact form3 m x y z hnorm u v w
    · exact form4 m x y z hnorm u v w
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy, abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    have hs : (0 ≤ (-2:ℤ) * X + 6 * Y + (-9:ℤ) * Z ∧ 0 ≤ (-6:ℤ) * X + 7 * Y + 6 * Z ∧ 0 ≤ (-9:ℤ) * X + (-6:ℤ) * Y + (-2:ℤ) * Z) := by omega
    rcases hs with ⟨u,v,w⟩
    exact form3 m x y z hnorm u v w
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy), abs_of_nonneg hz] at hxy hyz
    have hs : (0 ≤ (-2:ℤ) * X + (-9:ℤ) * Y + 6 * Z ∧ 0 ≤ (-6:ℤ) * X + 6 * Y + 7 * Z ∧ 0 ≤ (-9:ℤ) * X + (-2:ℤ) * Y + (-6:ℤ) * Z) := by omega
    rcases hs with ⟨u,v,w⟩
    exact form2 m x y z hnorm u v w
  · simp only [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy), abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
    have hs : (0 ≤ (-11:ℤ) * Z ∧ 0 ≤ (-11:ℤ) * Y ∧ 0 ≤ (-11:ℤ) * X) := by omega
    rcases hs with ⟨u,v,w⟩
    exact form1 m x y z hnorm u v w

theorem lift11 (m : ℕ) (x y z : ℤ) (hnorm : (6*x-1)^2+(6*y-1)^2+(6*z-1)^2 = 24*(m:ℤ)+3) :
    ∃ a b c : ℕ, 121*m+15 = pent a + pent b + pent c := by
  rcases le_total |6*y-1| |6*x-1| with hyx | hxy
  · rcases le_total |6*z-1| |6*y-1| with hzy | hyz
    · exact ordered11 m x y z hnorm hyx hzy
    · rcases le_total |6*z-1| |6*x-1| with hzx | hxz
      · exact ordered11 m x z y (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hzx hyz
      · exact ordered11 m z x y (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hxz hyx
  · rcases le_total |6*z-1| |6*x-1| with hzx | hxz
    · exact ordered11 m y x z (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hxy hzx
    · rcases le_total |6*z-1| |6*y-1| with hzy | hyz
      · exact ordered11 m y z x (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hzy hxz
      · exact ordered11 m z y x (by simpa only [add_assoc,add_comm,add_left_comm] using hnorm) hyz hxy

end PentagonalCover

namespace PentagonalCertificates

open OMA.S_oeis_a003679

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp
  | cons p ps ih =>
    change ((mask <<< p) ||| ps.foldr (fun q acc => (mask <<< q) ||| acc) 0).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private theorem witnesses {v : List ℕ} {m : ℕ}
    (h : let step := fun mask : ℕ => v.foldr (fun p acc => (mask <<< p) ||| acc) 0
         (step (step (step 1))).testBit m = true) :
    ∃ x ∈ v, ∃ y ∈ v, ∃ z ∈ v, m = x+y+z := by
  dsimp only at h
  simp only [testBit_addShifted, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  obtain ⟨x,hx,h₁,y,hy,h₂,z,hz,h₃,h₄⟩ := h
  exact ⟨x,hx,y,hy,z,hz,by omega⟩

private theorem mod_square {x : ℕ} (hx : x % 6 = 1 ∨ x % 6 = 5) : x^2 % 24 = 1 := by
  have h : x%24=1 ∨ x%24=5 ∨ x%24=7 ∨ x%24=11 ∨
           x%24=13 ∨ x%24=17 ∨ x%24=19 ∨ x%24=23 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h|h|h|h|h|h|h <;> rw [h]

private theorem coeff_id {b : ℕ} (hb : b = 1 ∨ b = 5) (k : ℕ) :
    24 * ((6*k+b)^2 / 24) + 1 = (6*k+b)^2 := by
  have hr : (6*k+b)%6=1 ∨ (6*k+b)%6=5 := by omega
  have h := mod_square hr
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem generalized_base (m : ℕ) (hm : m ≤ 33066) :
    ∃ x y z : ℤ, (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3 := by
  let v := (List.range 150).flatMap (fun k => [(6*k+1)^2 / 24, (6*k+5)^2 / 24])
  let step := fun mask : ℕ => v.foldr (fun p acc => (mask <<< p) ||| acc) 0
  have hcert : step (step (step 1)) % 2^33067 = 2^33067-1 := by decide +kernel
  have hb := congrArg (fun a : ℕ => a.testBit m) hcert
  have hm' : m < 33067 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hm', decide_true,
    Bool.true_and] at hb
  obtain ⟨a,ha,b,hb,c,hc,hs⟩ := witnesses (v:=v) hb
  have fromOffset (q : ℕ) (hq : q ∈ v) : ∃ x : ℤ, (6*x-1)^2 = 24*(q:ℤ)+1 := by
    simp only [v, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨i,-,rfl|rfl⟩ := hq
    · have hi : (24:ℤ)*(((6*i+1)^2/24 : ℕ):ℤ)+1 = (6*(i:ℤ)+1)^2 := by
        exact_mod_cast coeff_id (Or.inl rfl) i
      exact ⟨-(i:ℤ), by rw [hi]; ring⟩
    · have hi : (24:ℤ)*(((6*i+5)^2/24 : ℕ):ℤ)+1 = (6*(i:ℤ)+5)^2 := by
        exact_mod_cast coeff_id (Or.inr rfl) i
      exact ⟨(i:ℤ)+1, by rw [hi]; ring⟩
  obtain ⟨x,hx⟩ := fromOffset a ha
  obtain ⟨y,hy⟩ := fromOffset b hb
  obtain ⟨z,hz⟩ := fromOffset c hc
  exact ⟨x,y,z, by rw [hx,hy,hz,hs]; push_cast; ring⟩

private theorem scaled_coord {x t : ℕ} (ht : (t*x)%6=5) :
    ∃ i : ℕ, 24*pent i+1 = t^2*x^2 := by
  let i := (t*x)/6+1
  have he : 6*i = t*x+1 := by unfold i; omega
  have hi := (PentagonalCover.square i).symm
  have hez : (6:ℤ)*i = (t:ℤ)*x+1 := by exact_mod_cast he
  have hh : 6*(i:ℤ)-1 = (t:ℤ)*x := by omega
  rw [hh, mul_pow] at hi
  exact ⟨i,by exact_mod_cast hi⟩

private theorem lift {b m t n : ℕ} (hb : b=1 ∨ b=5)
    (ht : (t*b)%6=5) (hrep : ∃ i j k : ℕ, m = (6*i+b)^2/24 + (6*j+b)^2/24 + (6*k+b)^2/24)
    (hn : 8*n+1 = (8*m+1)*t^2) :
    ∃ i j k : ℕ, n = pent i + pent j + pent k := by
  obtain ⟨i,j,k,h⟩ := hrep
  have residue (u : ℕ) : (t*(6*u+b))%6=5 := by
    have eqn : t*(6*u+b)=6*(t*u)+t*b := by ring
    rw [eqn]
    omega
  obtain ⟨a,ha⟩ := scaled_coord (residue i)
  obtain ⟨d,hd⟩ := scaled_coord (residue j)
  obtain ⟨c,hc⟩ := scaled_coord (residue k)
  rw [← coeff_id hb i] at ha
  rw [← coeff_id hb j] at hd
  rw [← coeff_id hb k] at hc
  refine ⟨a,d,c,?_⟩
  rw [h] at hn
  nlinarith only [hn,ha,hd,hc]

/- The two bit vectors certify positive roots of each uniform sign modulo 6.
Choose the sign dictated by the multiplier modulo 6 before scaling the roots. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem interval_lift {n m t : ℕ} (hl : 33067 ≤ m) (hu : m ≤ 1000000)
    (ht : t%6=1 ∨ t%6=5) (hn : 8*n+1=(8*m+1)*t^2) : n ∉ NotSum3 := by
  let v := fun b : ℕ => (List.range 820).map (fun k => (6*k+b)^2/24)
  let step := fun b mask : ℕ => (v b).foldr (fun p acc => (mask <<< p) ||| acc) 0
  let mask := fun b => step b (step b (step b 1))
  have hcert : (((mask 1 &&& mask 5) >>> 33067) % 2^966934) = 2^966934-1 := by decide +kernel
  have hbit := congrArg (fun a : ℕ => a.testBit (m-33067)) hcert
  have hlt : m-33067 < 966934 := by omega
  have hsum : 33067+(m-33067) = m := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, hlt, decide_true, Bool.true_and, hsum, Bool.and_eq_true_iff] at hbit
  have decode (b : ℕ) (h : (mask b).testBit m = true) :
      ∃ i j k : ℕ, m = (6*i+b)^2/24 + (6*j+b)^2/24 + (6*k+b)^2/24 := by
    obtain ⟨a,ha,d,hd,c,hc,hs⟩ := witnesses (v:=v b) h
    simp only [v, List.mem_map] at ha hd hc
    obtain ⟨i,-,rfl⟩ := ha
    obtain ⟨j,-,rfl⟩ := hd
    obtain ⟨k,-,rfl⟩ := hc
    exact ⟨i,j,k,hs⟩
  intro hno
  rcases ht with ht|ht
  · apply hno (lift (Or.inr rfl) _ (decode 5 hbit.2) hn)
    omega
  · apply hno (lift (Or.inl rfl) _ (decode 1 hbit.1) hn)
    omega

end PentagonalCertificates

namespace OMA.PentagonalGaps

open OMA.S_oeis_a003679

private theorem gap_twice (k : ℕ) : 2 * (pent k : ℤ) + k = 3 * (k : ℤ)^2 := by
  nlinarith only [PentagonalCover.square k]

/-- The sum t of the three indices fixes the triangular part of n. The
remaining part is an Eisenstein norm in the successive gaps a and b. -/
theorem gap_iff (n : ℕ) :
    (∃ x y z : ℕ, n = pent x + pent y + pent z) ↔
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2) := by
  constructor
  · rintro ⟨x,y,z,hsum⟩
    have ordered (i j k : ℕ) (hij : j ≤ i) (hjk : k ≤ j)
        (hn : n = pent i + pent j + pent k) :
        ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
          2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2) := by
      refine ⟨(i:ℤ)+j+k, (i:ℤ)-j, (j:ℤ)-k, by omega, by omega, by omega,
        ⟨k, by ring⟩, ?_⟩
      rw [hn]
      push_cast
      nlinarith [gap_twice i, gap_twice j, gap_twice k]
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · apply ordered z y x <;> omega
      · rcases le_total x z with hxz | hzx
        · apply ordered y z x <;> omega
        · apply ordered y x z <;> omega
    · rcases le_total x z with hxz | hzx
      · apply ordered z x y <;> omega
      · rcases le_total y z with hyz | hzy
        · apply ordered x z y <;> omega
        · apply ordered x y z <;> omega
  · rintro ⟨t,a,b,ha,hb,ht,⟨k,hk⟩,hn⟩
    have hk0 : 0 ≤ k := by omega
    have hi : (((k+b+a).toNat:ℕ):ℤ) = k+b+a := by omega
    have hj : (((k+b).toNat:ℕ):ℤ) = k+b := by omega
    have hl : ((k.toNat:ℕ):ℤ) = k := by omega
    have hp := gap_twice (k+b+a).toNat
    have hq := gap_twice (k+b).toNat
    have hr := gap_twice k.toNat
    rw [hi] at hp
    rw [hj] at hq
    rw [hl] at hr
    have ht' : t = 3*k+a+2*b := by omega
    rw [ht'] at hn
    refine ⟨(k+b+a).toNat, (k+b).toNat, k.toNat, ?_⟩
    have h : (n : ℤ) = (pent (k+b+a).toNat : ℤ) + pent (k+b).toNat + pent k.toNat := by
      linarith only [hp, hq, hr, hn]
    exact_mod_cast h

end OMA.PentagonalGaps

namespace OMA.R_oeis_a003679_R1_H2_R1

open OMA.S_oeis_a003679

/-- In the squarefree case, find a triangular number whose difference from n
is an Eisenstein norm with admissible successive gaps. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → Squarefree (8*n+1) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

/-- When 8n+1 has a square factor, the rotations and the two-sign certificate
handle the excluded progressions and square multiples. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ¬ Squarefree (8*n+1) →
    ¬ 121 ∣ 8*n+1 → ¬ 625 ∣ 8*n+1 →
    (¬ ∃ m s : ℕ, 33067 ≤ m ∧ m ≤ 1000000 ∧ (s%6=1 ∨ s%6=5) ∧
      8*n+1=(8*m+1)*s^2) →
    ∃ t a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+2*b ≤ t ∧ 3 ∣ t-a-2*b ∧
      2*(n:ℤ) = t*(t-1) + 2*(a^2+a*b+b^2)

private theorem to_shifted (n a b c : ℕ) (hn : n = pent a + pent b + pent c) :
    (6*(a:ℤ)-1)^2 + (6*(b:ℤ)-1)^2 + (6*(c:ℤ)-1)^2 = 24*(n:ℤ)+3 := by
  rw [hn, PentagonalCover.square, PentagonalCover.square, PentagonalCover.square]
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_oeis_a003679_R1.H2 := by
  classical
  intro hsf him
  have tail (n : ℕ) : 33066 < n → ∃ a b c : ℕ, n = pent a + pent b + pent c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have smaller (m : ℕ) (hm : m < n) : ∃ x y z : ℤ,
          (6*x-1)^2+(6*y-1)^2+(6*z-1)^2=24*(m:ℤ)+3 := by
        by_cases small : m ≤ 33066
        · exact PentagonalCertificates.generalized_base m small
        obtain ⟨a,b,c,h⟩ := ih m hm (by omega)
        exact ⟨a,b,c,to_shifted m a b c h⟩
      by_cases h11 : 121 ∣ 8*n+1
      · have he : n = 121*(n/121)+15 := by omega
        obtain ⟨x,y,z,h⟩ := smaller (n/121) (by omega)
        simpa only [← he] using PentagonalCover.lift11 (n/121) x y z h
      by_cases h25 : 625 ∣ 8*n+1
      · have he : n = 625*(n/625)+78 := by omega
        obtain ⟨x,y,z,h⟩ := smaller (n/625) (by omega)
        simpa only [← he] using PentagonalCover.lift25 (n/625) x y z h
      have fromClass (m s : ℕ) (hl : 33067 ≤ m) (hu : m ≤ 1000000)
          (hs : s%6=1 ∨ s%6=5) (he : 8*n+1=(8*m+1)*s^2) :
          ∃ a b c : ℕ, n = pent a + pent b + pent c := by
        by_contra h
        exact PentagonalCertificates.interval_lift hl hu hs he h
      by_cases small : n ≤ 1000000
      · exact fromClass n 1 hn small (by decide) (by simp)
      by_cases sf : Squarefree (8*n+1)
      · exact (OMA.PentagonalGaps.gap_iff n).mpr (hsf n (by omega) sf)
      by_cases hc : ∃ m s : ℕ, 33067 ≤ m ∧ m ≤ 1000000 ∧ (s%6=1 ∨ s%6=5) ∧
          8*n+1=(8*m+1)*s^2
      · obtain ⟨m,s,hl,hu,hs,he⟩ := hc
        exact fromClass m s hl hu hs he
      exact (OMA.PentagonalGaps.gap_iff n).mpr (him n (by omega) sf h11 h25 hc)
  intro n hn
  obtain ⟨a,b,c,h⟩ := tail n hn
  have admissible (k : ℕ) : -1 ≤ 6*(k:ℤ)-1 ∧ (6:ℤ) ∣ (6*(k:ℤ)-1)+1 :=
    ⟨by omega, k, by ring⟩
  exact ⟨_,_,_,admissible a,admissible b,admissible c,(to_shifted n a b c h).symm⟩

end OMA.R_oeis_a003679_R1_H2_R1
