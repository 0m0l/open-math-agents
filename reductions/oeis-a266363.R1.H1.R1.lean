import OMAReductions.R_oeis_a266363_R1

/-! Integral progressions and bounded odd denominators for a cube plus a fourth power minus a square. -/

namespace MixedPowerSections


private theorem signed {m x y z : ℤ} (hx : x ≠ 0) (hy : 0 < y) (hz : z ≠ 0)
    (he : m+x^2=y^3+z^4) : (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2=y^3+z^4) := by
  refine ⟨|x|,y,|z|,abs_pos.mpr hx,hy,abs_pos.mpr hz,?_⟩
  simpa only [sq_abs, show (4:ℕ)=2*2 by decide, pow_mul, sq_abs] using he

/-- An evaluated identity suffices for any integral choice of its two parameters. -/
theorem secant (b t : ℤ) (ht : t ≠ 0) (hy : 0 < 2*t+b)
    (hx : t^2+4*t+6*b-8 ≠ 0) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((6*b^2-48*b+64)*t+b^3-(6*b-8)^2)+x^2=y^3+z^4) := by
  apply signed (x:=t^2+4*t+6*b-8) (y:=2*t+b) (z:=t) hx hy ht
  ring

/-- This section works on both signs of an infinite arithmetic progression. -/
theorem cubic_section (t : ℤ) : (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (133132-187176*t)+x^2=y^3+z^4) := by
  apply signed (x:=(t+1)^3+171*(t+1)+594) (y:=(t+1)^2+87) (z:=3*(t+1)+11)
  · by_cases h : 0 ≤ t+4
    · have mono := (show Odd 3 by decide).pow_le_pow.mpr (show (-3:ℤ) ≤ t+1 by omega)
      norm_num at mono
      omega
    · have mono := (show Odd 3 by decide).pow_le_pow.mpr (show t+1 ≤ (-4:ℤ) by omega)
      norm_num at mono
      omega
  · positivity
  · omega
  · ring

/-- Scale a representation through an integer of positive weight. -/
theorem scale {m : ℤ} (h : (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2=y^3+z^4)) (d : ℤ) (hd : 0 < d) : (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (d^12*m)+x^2=y^3+z^4) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  exact ⟨d^6*x,d^4*y,d^3*z,by positivity,by positivity,by positivity,by linear_combination d^12*he⟩

/-- Clearing a fixed denominator in the secant identity gives exact integer witnesses. -/
private theorem cleared (m b q d : ℤ) (hd : 0 < d)
    (hm : d*(m-b^3+(6*b-8)^2)=(6*b^2-48*b+64)*q)
    (hx : q^2+4*d*q+(6*b-8)*d^2 ≠ 0) (hy : 0 < 2*q+b*d) (hz : q ≠ 0) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (d^12*m)+x^2=y^3+z^4) := by
  apply signed (x:=d^4*(q^2+4*d*q+(6*b-8)*d^2)) (y:=d^3*(2*q+b*d)) (z:=d^2*q)
  · exact mul_ne_zero (pow_ne_zero _ hd.ne') hx
  · positivity
  · exact mul_ne_zero (pow_ne_zero _ hd.ne') hz
  · linear_combination d^11*hm

/-- For odd integers both signs have a uniformly bounded odd denominator. -/
theorem odd_scaled (m : ℤ) (hm : Odd m) (large : 1000 ≤ |m|) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (11^12*m)+x^2=y^3+z^4) ∨ (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (13^12*m)+x^2=y^3+z^4) := by
  obtain ⟨a,ha⟩ := hm
  by_cases h : 0 ≤ m
  · rw [abs_of_nonneg h] at large
    left
    let q := a+2
    apply cleared m 1 q 11 (by decide)
    · dsimp [q]; omega
    · dsimp [q]
      nlinarith [sq_nonneg (a+2)]
    · dsimp [q]; omega
    · dsimp [q]; omega
  · rw [abs_of_neg (by omega : m<0)] at large
    right
    let q := -a-37
    apply cleared m 3 q 13 (by decide)
    · dsimp [q]; omega
    · dsimp [q]; nlinarith [sq_nonneg (-a-37)]
    · dsimp [q]; omega
    · dsimp [q]; omega

/-- Positive multiples of eight use denominator 23; negative ones already have integral solutions. -/
theorem eight_scaled (m : ℤ) (hm : 8 ∣ m) (large : 1000 ≤ |m|) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (23^12*m)+x^2=y^3+z^4) := by
  by_cases h : m < 0
  · exact scale (OMA.R_oeis_a266363_R1.negative_eight m h hm) _ (by decide)
  · rw [abs_of_nonneg (by omega : 0 ≤ m)] at large
    obtain ⟨k,hk⟩ := hm
    let q := k+213
    apply cleared m 10 q 23 (by decide)
    · dsimp [q]; omega
    · dsimp [q]; nlinarith [sq_nonneg (k+213)]
    · dsimp [q]; omega
    · dsimp [q]; omega

/-- A cubic section over the rationals covers the remaining multiples of four with an odd denominator. -/
theorem four_scaled (m : ℤ) (hm : m % 8 = 4) (large : 1000000 ≤ |m|) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((1053:ℤ)^12*m)+x^2=y^3+z^4) := by
  let q := (-26892-m)/8
  have rel : 8*q = -26892-m := by dsimp [q]; omega
  have split : q ≤ -10000 ∨ 10000 ≤ q := by
    rcases le_or_gt 0 m with h|h
    · rw [abs_of_nonneg h] at large; omega
    · rw [abs_of_neg h] at large; omega
  apply signed (x:=1053^3*(q^3+27*1053^2*q+162*1053^3))
    (y:=1053^2*(q^2-9*1053^2)) (z:=3*1053^2*(q+1053))
  · apply mul_ne_zero (by norm_num)
    rcases split with h|h
    · have mono := (show Odd 3 by decide).pow_le_pow.mpr h
      norm_num at mono
      norm_num
      omega
    · positivity
  · apply mul_pos (by norm_num)
    rcases split with h|h <;> nlinarith [sq_nonneg (q+10000),sq_nonneg (q-10000)]
  · apply mul_ne_zero (by norm_num)
    omega
  · linear_combination (1053:ℤ)^12*rel

private theorem four_not_eight (v : ℤ) (h4 : 4 ∣ v) (h8 : ¬ 8 ∣ v) : v % 8 = 4 := by omega

/-- One odd multiplier works for every odd integer and every multiple of four. -/
theorem uniform (m : ℤ) (hm : Odd m ∨ 4 ∣ m) :
    (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((5*11*23*1053:ℤ)^12*m)+x^2=y^3+z^4) := by
  by_cases hzero : m=0
  · subst m; simpa using OMA.R_oeis_a266363_R1.zero_rep
  let M : ℤ := 5^12*m
  have large : 1000000 ≤ |M| := by
    dsimp [M]
    rw [abs_mul]
    have bound : 1 ≤ |m| := abs_pos.mpr hzero
    norm_num
    omega
  have medium : 1000 ≤ |M| := le_trans (by decide : (1000:ℤ) ≤ 1000000) large
  rcases hm with odd|four
  · have om : Odd M := (show Odd (5^12:ℤ) by decide).mul odd
    rcases odd_scaled M om medium with a|a
    · rw [show (5*11*23*1053:ℤ)^12*m = (23*1053:ℤ)^12*(11^12*M) by dsimp only [M]; simp only [← mul_assoc]; norm_num]
      exact scale (m:=11^12*M) a (23*1053) (by decide)
    · rw [show (5*11*23*1053:ℤ)^12*m = (11*23*81:ℤ)^12*(13^12*M) by dsimp only [M]; simp only [← mul_assoc]; norm_num]
      exact scale (m:=13^12*M) a (11*23*81) (by decide)
  · by_cases e : 8 ∣ M
    · rw [show (5*11*23*1053:ℤ)^12*m = (11*1053:ℤ)^12*(23^12*M) by dsimp only [M]; simp only [← mul_assoc]; norm_num]
      exact scale (m:=23^12*M) (eight_scaled M e medium) (11*1053) (by decide)
    · have fourM : 4 ∣ M := dvd_mul_of_dvd_right four _
      have c := four_not_eight M fourM e
      rw [show (5*11*23*1053:ℤ)^12*m = (11*23:ℤ)^12*(1053^12*M) by dsimp only [M]; simp only [← mul_assoc]; norm_num]
      exact scale (m:=1053^12*M) (four_scaled M c large) (11*23) (by decide)

end MixedPowerSections

namespace OMA.R_oeis_a266363_R1_H1_R1

/-- The finite positive interval. -/
def H1 : Prop := ∀ m : ℤ, 0 < m → m ≤ 100000 → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^4

/-- Positive primitive inputs remaining after both polynomial sections and the earlier integral progressions. -/
def H2 : Prop := ∀ m : ℤ, 100000 < m → m%4 ≠ 2 → ¬ 64 ∣ m → m % 22 ≠ 1 → m % 22 ≠ 19 →
  (∀ d : ℤ, 2 ≤ d → ¬ d^12 ∣ m) → m % 187176 ≠ 133132 →
  (∀ b t : ℤ, t ≠ 0 → 0 < 2*t+b → t^2+4*t+6*b-8 ≠ 0 →
    m ≠ (6*b^2-48*b+64)*t+b^3-(6*b-8)^2) →
  (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    ((5*11*23*1053:ℤ)^12*m)+x^2=y^3+z^4) → (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2=y^3+z^4)

/-- For inputs congruent to two modulo four, the integral construction is still required. -/
def H3 : Prop := ∀ m : ℤ, 100000 < m → m%4=2 → ¬ 64 ∣ m → m % 22 ≠ 1 → m % 22 ≠ 19 →
  (∀ d : ℤ, 2 ≤ d → ¬ d^12 ∣ m) → m % 187176 ≠ 133132 →
  (∀ b t : ℤ, t ≠ 0 → 0 < 2*t+b → t^2+4*t+6*b-8 ≠ 0 →
    m ≠ (6*b^2-48*b+64)*t+b^3-(6*b-8)^2) →
  (∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2=y^3+z^4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a266363_R1.H1 := by
  intro finite descent tail m pos div64 r1 r19 free
  by_cases big : 100000 < m
  swap
  · exact finite m pos (by omega)
  by_cases cubic : m%187176=133132
  · have he : m=133132-187176*(-(m/187176)) := by omega
    rw [he]; exact MixedPowerSections.cubic_section _
  by_cases line : ∃ b t : ℤ, t ≠ 0 ∧ 0 < 2*t+b ∧ t^2+4*t+6*b-8 ≠ 0 ∧
      m=(6*b^2-48*b+64)*t+b^3-(6*b-8)^2
  · obtain ⟨b,t,ht,hy,hx,rfl⟩ := line
    exact MixedPowerSections.secant _ _ ht hy hx
  · have missing := fun b t ht hy hx eq => line ⟨b,t,ht,hy,hx,eq⟩
    by_cases hard : m%4=2
    · exact tail m big hard div64 r1 r19 free cubic missing
    · have covered : Odd m ∨ 4 ∣ m := by
        rw [Int.odd_iff]; omega
      exact descent m big hard div64 r1 r19 free cubic missing (MixedPowerSections.uniform m covered)

end OMA.R_oeis_a266363_R1_H1_R1
