import OMAReductions.R_mo_357848_R2

/-! Given any two of the diagonal cubic representations in Henri Cohen's
question, construct both remaining ones over the rationals. The chord
through the two corresponding points on Y² = X³ + C² meets the curve a
third time. The products of the three values C-Y and C+Y are both cubes.
The valuations at 2 and 3 ensure that the input abscissas are distinct.

The descent interpretation is due to dan_fulea (MathOverflow answer 360881).
The proof below gives the coordinate construction for every choice of
the two input forms. Formalization by @manolosake.
https://mathoverflow.net/a/360881 -/

namespace CubicDescent357848

/- Vieta's formulas for the intersection with the line Y=mX+h. -/
private theorem chord_cubes {x u m h c : ℚ} (hne : x ≠ u)
    (hx : (m*x+h)^2 = x^3+c^2) (hu : (m*u+h)^2 = u^3+c^2) :
    let w := m^2-x-u
    ((m*x+h)+c) * ((m*u+h)+c) * ((m*w+h)+c) = (h+c)^3 ∧
      (c-(m*x+h)) * (c-(m*u+h)) * (c-(m*w+h)) = (c-h)^3 := by
  let w := m^2-x-u
  have hf : (x-u) * (x^2+x*u+u^2-m^2*(x+u)-2*m*h) = 0 := by
    linear_combination hu - hx
  have hv := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
  have hs : x+u+w = m^2 := by dsimp [w]; ring
  have hp : x*u+x*w+u*w = -2*m*h := by dsimp [w]; linear_combination -hv
  have ht : x*u*w = h^2-c^2 := by dsimp [w]; linear_combination -x*hv - hx
  have product (q : ℚ) (hq : q^2 = c^2) :
      ((m*x+h)+q) * ((m*u+h)+q) * ((m*w+h)+q) = (h+q)^3 := by
    calc
      _ = (h+q)^3 + m*(h+q)^2*(x+u+w) +
          m^2*(h+q)*(x*u+x*w+u*w) + m^3*(x*u*w) := by ring
      _ = _ := by rw [hs, hp, ht]; linear_combination m^3*hq
  exact ⟨product c rfl, by linear_combination -(product (-c) (by ring))⟩

private theorem extract_coordinate {a b k r x y z v : ℚ}
    (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hr3 : r^3 = a*b*k)
    (hv : (6*a*x^3)*(6*b*y^3)*z = v^3) :
    6*k*(v/(6*r*x*y))^3 = z := by
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 3 (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) hx) hy))]
  rw [← hv, show (6*r*x*y)^3 = 216 * r^3 * x^3 * y^3 by ring, hr3]
  ring

private theorem on_mordell {a b d t x y : ℚ}
    (hd : d^3 = 36*a*b) (ht : t = a*x^3+b*y^3) :
    (3*(a*x^3-b*y^3))^2 = (-d*x*y)^3 + (3*t)^2 := by
  rw [ht, show (-d*x*y)^3 = -(d^3)*x^3*y^3 by ring, hd]; ring

/- The two input coefficient pairs can be swapped independently. Once their
products with the desired coefficients are cubes, the outputs are explicit. -/
private theorem compose {t a b c d e f r s g k x y u v : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (he : e^3 = 36*a*b) (hf : f^3 = 36*c*d)
    (hr3 : r^3 = a*c*g) (hs3 : s^3 = b*d*k)
    (hxy : t = a*x^3+b*y^3) (huv : t = c*u^3+d*v^3)
    (hne : -e*x*y ≠ -f*u*v) : ∃ j l : ℚ, t = g*j^3+k*l^3 := by
  let X := -e*x*y
  let U := -f*u*v
  let Y := 3*(a*x^3-b*y^3)
  let V := 3*(c*u^3-d*v^3)
  let m := (Y-V)/(X-U)
  let h := Y-m*X
  have hden : X-U ≠ 0 := sub_ne_zero.mpr hne
  have hxline : m*X+h = Y := by dsimp [h]; ring
  have huline : m*U+h = V := by dsimp [h, m]; field_simp [hden]; ring
  have hxcurve : (m*X+h)^2 = X^3+(3*t)^2 := by rw [hxline]; exact on_mordell he hxy
  have hucurve : (m*U+h)^2 = U^3+(3*t)^2 := by rw [huline]; exact on_mordell hf huv
  obtain ⟨plus, minus⟩ := chord_cubes hne hxcurve hucurve
  have ha : Y+3*t = 6*a*x^3 := by dsimp [Y]; rw [hxy]; ring
  have hb : 3*t-Y = 6*b*y^3 := by dsimp [Y]; rw [hxy]; ring
  have hc : V+3*t = 6*c*u^3 := by dsimp [V]; rw [huv]; ring
  have hd : 3*t-V = 6*d*v^3 := by dsimp [V]; rw [huv]; ring
  change (m*X+h+3*t)*(m*U+h+3*t)*(m*(m^2-X-U)+h+3*t) = (h+3*t)^3 at plus
  change (3*t-(m*X+h))*(3*t-(m*U+h))*(3*t-(m*(m^2-X-U)+h)) = (3*t-h)^3 at minus
  rw [hxline, huline, ha, hc] at plus
  rw [hxline, huline, hb, hd] at minus
  refine ⟨(h+3*t)/(6*r*x*u), (3*t-h)/(6*s*y*v), ?_⟩
  linarith only [extract_coordinate hr hx hu hr3 plus, extract_coordinate hs hy hv hs3 minus]



private def firstCoefficient (i : Fin 4) (reverse : Bool) : ℕ :=
  if reverse then ![6, 3, 12, 18] i else ![1, 2, 4, 9] i

private def secondCoefficient (i : Fin 4) (reverse : Bool) : ℕ :=
  firstCoefficient i (!reverse)

private def scale (i : Fin 4) : ℕ := ![6, 6, 12, 18] i

private def twos (i : Fin 4) (s : Bool) : ℕ :=
  if s then ![1,0,2,1] i else ![0,1,2,0] i

private def threes (i : Fin 4) (s : Bool) : ℕ :=
  if s then ![1,1,1,2] i else ![0,0,0,2] i

private theorem factor_table : ∀ (i : Fin 4) (s : Bool),
    firstCoefficient i s = 2^(twos i s) * 3^(threes i s) := by decide

private theorem coefficients :
    ∀ (i : Fin 4) (b : Bool), 0 < firstCoefficient i b ∧
      firstCoefficient i b ∣ 36 ∧
      (scale i)^3 = 36 * firstCoefficient i b * secondCoefficient i b := by decide

/-- Comparing valuations at 2 and 3 distinguishes all coefficients from
different forms, even when either pair of coefficients has been swapped. -/
private theorem different_classes :
    ∀ (i j : Fin 4) (s t : Bool), i ≠ j →
      (padicValNat 2 (firstCoefficient i s)) % 3 ≠
        (padicValNat 2 (firstCoefficient j t)) % 3 ∨
      (padicValNat 3 (firstCoefficient i s)) % 3 ≠
        (padicValNat 3 (firstCoefficient j t)) % 3 := by
  have val2 (i : Fin 4) (s : Bool) : padicValNat 2 (firstCoefficient i s) = twos i s := by
    rw [factor_table, padicValNat.mul (by positivity) (by positivity),
      padicValNat.prime_pow, padicValNat.pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    simp
  have val3 (i : Fin 4) (s : Bool) : padicValNat 3 (firstCoefficient i s) = threes i s := by
    rw [factor_table, padicValNat.mul (by positivity) (by positivity),
      padicValNat.pow, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    simp
  simp only [val2, val3]
  decide

set_option maxRecDepth 8000 in
private theorem align_coefficients :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ si sj sk : Bool, ∃ r s : Fin 7, 0 < r.val ∧ 0 < s.val ∧
        r.val^3 = firstCoefficient i si * firstCoefficient j sj * firstCoefficient k sk ∧
        s.val^3 = secondCoefficient i si * secondCoefficient j sj * secondCoefficient k sk := by
  decide

private theorem detects_cube_class {q a b : ℕ} [Fact q.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : (a : ℚ)*x^3 = (b : ℚ)*y^3) :
    padicValNat q a % 3 = padicValNat q b % 3 := by
  have v := congrArg (padicValRat q) h
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr ha) (pow_ne_zero _ hx),
    padicValRat.mul (Nat.cast_ne_zero.mpr hb) (pow_ne_zero _ hy),
    padicValRat.of_nat, padicValRat.of_nat, padicValRat.pow, padicValRat.pow] at v
  have v' : (padicValNat q a : ℤ) + 3*padicValRat q x =
      (padicValNat q b : ℤ) + 3*padicValRat q y := v
  have em : (padicValNat q a : ℤ) % 3 = (padicValNat q b : ℤ) % 3 := by
    simpa [Int.add_emod, Int.mul_emod] using congrArg (fun n : ℤ => n % 3) v'
  exact_mod_cast em

private theorem prime_not_cube {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hpa : ¬ p ∣ a)
    (z : ℚ) : (p : ℚ) ≠ a * z^3 := by
  intro h
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
    exact hp.ne_zero h
  let : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.self hp.one_lt, padicValRat.mul (Nat.cast_ne_zero.mpr ha) (pow_ne_zero _ hz),
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpa, padicValRat.pow] at hv
  push_cast at hv
  omega

private theorem no_common_value {i j : Fin 4} {s t : Bool} (hij : i ≠ j)
    {x u : ℚ} (hx : x ≠ 0) (hu : u ≠ 0) :
    (firstCoefficient i s : ℚ)*x^3 ≠ (firstCoefficient j t : ℚ)*u^3 := by
  intro h
  have ha := (coefficients i s).1.ne'
  have hb := (coefficients j t).1.ne'
  rcases different_classes i j s t hij with hval | hval
  · exact hval (detects_cube_class (q := 2) ha hb hx hu h)
  · exact hval (detects_cube_class (q := 3) ha hb hx hu h)

open OMA.S_mo_357848 (Rep)

private theorem orient_iff (p : ℕ) (i : Fin 4) (s : Bool) :
    Rep (firstCoefficient i false) (secondCoefficient i false) p ↔
      Rep (firstCoefficient i s) (secondCoefficient i s) p := by
  cases s
  · rfl
  · constructor <;> rintro ⟨x, y, h⟩ <;>
      exact ⟨y, x, by simpa [firstCoefficient, secondCoefficient, add_comm] using h⟩

private theorem nonzero_coordinates {p : ℕ} (hp : p.Prime) (hp36 : ¬ p ∣ 36)
    {i : Fin 4} {s : Bool} {x y : ℚ}
    (h : (p : ℚ) = (firstCoefficient i s : ℚ)*x^3 + (secondCoefficient i s : ℚ)*y^3) :
    x ≠ 0 ∧ y ≠ 0 := by
  have hx := coefficients i s
  have hy := coefficients i (!s)
  constructor
  · rintro rfl
    apply prime_not_cube hp hy.1.ne' (fun hh => hp36 (hh.trans hy.2.1)) y
    simpa [secondCoefficient] using h
  · rintro rfl
    apply prime_not_cube hp hx.1.ne' (fun hh => hp36 (hh.trans hx.2.1)) x
    simpa using h

private theorem unequal_abscissas {t : ℚ} {i j : Fin 4} {s v : Bool} (hij : i ≠ j)
    {x y u w : ℚ} (hx : x ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h1 : t = (firstCoefficient i s : ℚ)*x^3 + (secondCoefficient i s : ℚ)*y^3)
    (h2 : t = (firstCoefficient j v : ℚ)*u^3 + (secondCoefficient j v : ℚ)*w^3) :
    -(scale i : ℚ)*x*y ≠ -(scale j : ℚ)*u*w := by
  intro he
  have di : (scale i : ℚ)^3 = 36*(firstCoefficient i s : ℚ)*(secondCoefficient i s : ℚ) := by
    exact_mod_cast (coefficients i s).2.2
  have dj : (scale j : ℚ)^3 = 36*(firstCoefficient j v : ℚ)*(secondCoefficient j v : ℚ) := by
    exact_mod_cast (coefficients j v).2.2
  let Y := 3*((firstCoefficient i s : ℚ)*x^3-(secondCoefficient i s : ℚ)*y^3)
  let Z := 3*((firstCoefficient j v : ℚ)*u^3-(secondCoefficient j v : ℚ)*w^3)
  have hY : Y^2 = (-(scale i : ℚ)*x*y)^3+(3*t)^2 := on_mordell di h1
  have hZ : Z^2 = (-(scale j : ℚ)*u*w)^3+(3*t)^2 := on_mordell dj h2
  have heq : Y^2 = Z^2 := by rw [hY, he, hZ]
  have roots : (Y-Z)*(Y+Z) = 0 := by nlinarith [heq]
  rcases mul_eq_zero.mp roots with h | h
  · apply no_common_value (s := s) (t := v) hij hx hu
    dsimp [Y, Z] at h
    linarith
  · apply no_common_value (s := s) (t := !v) hij hx hw
    change (firstCoefficient i s : ℚ)*x^3 = (secondCoefficient j v : ℚ)*w^3
    dsimp [Y, Z] at h
    linarith

private theorem combine_any_two {p : ℕ} (hp : p.Prime) (hp36 : ¬ p ∣ 36)
    (i j k : Fin 4) (hij : i ≠ j)
    (hi : Rep (firstCoefficient i false) (secondCoefficient i false) p)
    (hj : Rep (firstCoefficient j false) (secondCoefficient j false) p) :
    Rep (firstCoefficient k false) (secondCoefficient k false) p := by
  by_cases hik : i = k
  · exact hik ▸ hi
  by_cases hjk : j = k
  · exact hjk ▸ hj
  obtain ⟨si, sj, sk, r, s, hr, hs, hra, hsb⟩ := align_coefficients i j k hij hik hjk
  obtain ⟨x, y, hxy⟩ := (orient_iff p i si).mp hi
  obtain ⟨u, v, huv⟩ := (orient_iff p j sj).mp hj
  obtain ⟨hx, hy⟩ := nonzero_coordinates hp hp36 hxy
  obtain ⟨hu, hv⟩ := nonzero_coordinates hp hp36 huv
  apply (orient_iff p k sk).mpr
  exact compose (e := (scale i : ℚ)) (f := (scale j : ℚ))
    (r := (r.val : ℚ)) (s := (s.val : ℚ)) hx hy hu hv
    (by exact_mod_cast hr.ne') (by exact_mod_cast hs.ne')
    (by exact_mod_cast (coefficients i si).2.2) (by exact_mod_cast (coefficients j sj).2.2)
    (by exact_mod_cast hra) (by exact_mod_cast hsb) hxy huv (unequal_abscissas hij hx hu hv hxy huv)

theorem all_of_two : OMA.R_mo_357848_R2.H2 := by
  intro p hp hm
  dsimp only
  intro i j hij hi hj k
  by_cases h : p = 2
  · subst p
    fin_cases k
    · exact ⟨2, -1, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨1/2, 1/2, by norm_num⟩
    · exact ⟨2/3, -1/3, by norm_num⟩
  · have hp3 : 3 < p := by have := hp.two_le; omega
    have hp36 : ¬ p ∣ 36 := by
      intro hd
      have h6 : p ∣ 6 := hp.dvd_of_dvd_pow (show p ∣ 6^2 by simpa using hd)
      rcases hp.dvd_mul.mp (show p ∣ 2*3 from h6) with h2 | h3
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
    have castFirst (n : Fin 4) :
        (firstCoefficient n false : ℚ) = (![1, 2, 4, 9] : Fin 4 → ℚ) n := by
      fin_cases n <;> rfl
    have castSecond (n : Fin 4) :
        (secondCoefficient n false : ℚ) = (![6, 3, 12, 18] : Fin 4 → ℚ) n := by
      fin_cases n <;> rfl
    simpa only [castFirst, castSecond] using
      combine_any_two hp hp36 i j k hij (by simpa only [castFirst, castSecond] using hi)
        (by simpa only [castFirst, castSecond] using hj)

end CubicDescent357848

theorem OMA.solution : OMA.R_mo_357848_R2.H2 := CubicDescent357848.all_of_two
