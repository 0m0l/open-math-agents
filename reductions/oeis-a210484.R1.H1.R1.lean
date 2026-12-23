import OMAReductions.R_oeis_a210484_R1

/-!
Reduction oeis-a210484.R1.H1.R1 by @treybeathard-jpg.
Source: https://oeis.org/A210484
The geometry and the square-norm split are due to @minimumnz's parent reduction.

Suppose the roots of the norms are r < s and the common square root of
the area is F. There are four restrictions on an equality here.

* The discriminant splits r^3 as x^2 + 27 y^2 with F = 4 r x y.
  This replaces the original triangles by two coprime representations.
* The large root gives a lower bound for 27 F^2, the small one an upper
  bound. In particular s^7 < r^8 and 4 s ≤ r^2.
* A prime power which occurs in one root only must have square less than
  four times the opposite root. If the common divisor g is a prime power,
  the two discriminants instead give g^3 < m^4 + n^4, where r=g*m, s=g*n.
  Together these exclude a prime power on either side.
* Modulo a prime where m^4 and n^4 agree up to sign, compare the two
  quadratic polynomials whose roots are m*x^2 and 27*m*y^2, and the
  corresponding signed pair. Equal sums and products force a square test.
  Modulo 8 there is an independent restriction.

The outstanding cases have integral and nonintegral ratios respectively.
-/

namespace OMA.R_oeis_a210484_R1_H1_R1
open Finset
-- The norm is coprime to each of the three factors of the cubic product.
private theorem sq_coprime (a b r : ℕ) (hc : a.Coprime b)
    (hr : a^2 + a*b + b^2 = r^2) : r.Coprime (a*b*(a+b)) := by
  apply Nat.Coprime.of_dvd_left (dvd_pow_self r (by decide : 2 ≠ 0))
  rw [← hr]
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.mul_right
    · rw [show a^2+a*b+b^2 = a*(a+b)+b^2 by ring, Nat.coprime_mul_left_add_left]
      exact hc.symm.pow_left 2
    · rw [show a^2+a*b+b^2 = a^2+b*(a+b) by ring, Nat.coprime_add_mul_left_left]
      exact hc.pow_left 2
  · rw [show a^2+a*b+b^2 = a^2+(a+b)*b by ring, Nat.coprime_add_mul_left_left]
    exact (Nat.coprime_self_add_right.mpr hc).pow_left 2

private theorem sq_three (a b r : ℕ) (ha : b ≤ a) (hc : a.Coprime b)
    (hr : a^2 + a*b + b^2 = r^2) : r.Coprime 3 := by
  rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  intro h
  have he : (a-b)^2 + 3*(a*b) = r^2 := by
    zify [ha] at hr ⊢
    linear_combination hr
  have h9 := pow_dvd_pow_of_dvd h 2
  have hd : 3 ∣ (a-b)^2 := by omega
  have hd' := pow_dvd_pow_of_dvd (Nat.prime_three.dvd_of_dvd_pow hd) 2
  have h3 : 3 ∣ a*b := by omega
  have hg := Nat.dvd_gcd h (dvd_mul_of_dvd_left h3 (a+b))
  rw [(sq_coprime a b r hc hr).gcd_eq_one] at hg
  omega

private theorem sq_factor (A B t : ℕ) (hc : A.Coprime B) (ha : 3 ∣ A)
    (hm : A*B = 27*t^2) :
    ∃ x y : ℕ, x.Coprime y ∧ A+B = x^2+27*y^2 ∧ t = x*y := by
  have hp : Nat.Coprime 27 B := (hc.of_dvd_left ha).pow_left 3
  obtain ⟨c, he⟩ : 27 ∣ A := hp.dvd_mul_right.mp (by rw [hm]; exact dvd_mul_right _ _)
  have hb : c.Coprime B := hc.of_dvd_left (by rw [he]; exact dvd_mul_left _ _)
  have eq : c*B = t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    rw [← mul_assoc, ← he, hm]
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.coprime_iff_isRelPrime.mp hb (gcd_dvd_left _ _) (gcd_dvd_right _ _)) eq
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.coprime_iff_isRelPrime.mp hb.symm (gcd_dvd_left _ _) (gcd_dvd_right _ _))
    ((mul_comm B c).trans eq)
  refine ⟨x,y,?_,?_,?_⟩
  · exact (hb.symm.of_dvd_left (by rw [hx]; exact dvd_pow_self _ (by decide : 2 ≠ 0))).of_dvd_right
      (by rw [hy]; exact dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [he, hy, hx, add_comm]
  · apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change t^2 = (x*y)^2
    rw [mul_pow, ← hx, ← hy, mul_comm B c, eq]

private theorem sq_mod : ∀ u v w : ZMod 4, u^2+u*v+v^2 = w^2 →
    u*v*(u+v) = 0 ∧ 2*w^3 + (u-v)*(2*u+v)*(u+2*v) = 0 := by decide

theorem split_norm (a b r : ℕ) (hb : 0 < b) (ha : b ≤ a) (hc : a.Coprime b)
    (hr : a^2 + a*b + b^2 = r^2) :
    ∃ x y : ℕ, x.Coprime y ∧ r^3 = x^2 + 27*y^2 ∧ a*b*(a+b) = 4*x*y := by
  let D := (a-b)*(2*a+b)*(a+2*b)
  have htt := sq_mod a b r (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) hr)
  obtain ⟨t, ht⟩ : 4 ∣ a*b*(a+b) :=
    (ZMod.natCast_eq_zero_iff _ 4).mp (by exact_mod_cast htt.1)
  obtain ⟨A, hA⟩ : 4 ∣ 2*r^3 + D := by
    apply (ZMod.natCast_eq_zero_iff _ 4).mp
    dsimp only [D]
    push_cast [Nat.cast_sub ha]
    exact htt.2
  have discr : D^2 + 27*(a*b*(a+b))^2 = 4*(r^3)^2 := by
    rw [show (r^3)^2 = (r^2)^3 by ring, ← hr]
    dsimp only [D]
    zify [ha]
    ring
  have hle : D ≤ 2*r^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have ha0 : 0 < a := hb.trans_le ha
    have hp : 0 < 27*(a*b*(a+b))^2 := by positivity
    nlinarith only [discr, hp]
  let B := r^3-A
  have hsum : A+B = r^3 := by dsimp only [B]; omega
  have hm : A*B = 27*t^2 := by
    rw [ht] at discr
    zify at hsum hA discr ⊢
    rw [← hsum] at hA discr
    rw [show (D : ℤ) = 2*A - 2*B by linarith only [hA]] at discr
    linarith only [discr]
  have ht' : r.Coprime t := (sq_coprime a b r hc hr).of_dvd_right
    (by rw [ht]; exact dvd_mul_left _ _)
  have hpr : r.Coprime (27*t^2) :=
    ((sq_three a b r ha hc hr).pow_right 3).mul_right (ht'.pow_right 2)
  rw [← hm] at hpr
  have hAB : A.Coprime B := by
    have h := (hpr.pow_left 3).of_dvd_right (dvd_mul_left B A)
    rwa [← hsum, Nat.coprime_add_self_left] at h
  have h3 : 3 ∣ A*B := by rw [hm]; exact dvd_mul_of_dvd_left (by decide) _
  have hs : ∃ x y : ℕ, x.Coprime y ∧ A+B = x^2+27*y^2 ∧ t=x*y := by
    rcases Nat.prime_three.dvd_mul.mp h3 with h|h
    · exact sq_factor A B t hAB h hm
    · rw [add_comm A B]
      exact sq_factor B A t hAB.symm h ((mul_comm B A).trans hm)
  obtain ⟨x,y,hxy,heq,hprod⟩ := hs
  exact ⟨x,y,hxy,hsum.symm.trans heq, by rw [ht,hprod,mul_assoc]⟩



private theorem short_inc (x y w : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ w) :
    x * (3*w-x)^2 ≤ y * (3*w-y)^2 := by
  have hs : y^2 ≤ (3*w-x-y)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have hp : x*y ≤ y^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hxy (by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hp.trans hs))]

private theorem large_root_floor (c d s : ℤ) (hd : 0 < d) (hc : d ≤ c)
    (hsp : 2 ≤ s) (hs : c^2+c*d+d^2 = s^2) :
    s^2*(4*s-1)*(3*s^2-4*s+1)^2 ≤ 27*(c*d*(c+d)*s)^2 := by
  have hlt : 2*c+d < 2*s := by
    by_contra! h
    nlinarith only [hs, sq_pos_of_pos hd, pow_le_pow_left₀ (by omega : 0 ≤ 2*s) h 2]
  have hsq : (2*c+d)^2 ≤ (2*s-1)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have hlo : 4*s-1 ≤ 3*d^2 := by nlinarith only [hs, hsq]
  have hhi : 3*d^2 ≤ s^2 := by
    nlinarith only [hs, pow_le_pow_left₀ hd.le hc 2, mul_le_mul_of_nonneg_right hc hd.le]
  have hh : 3*d^2*(3*s^2-3*d^2)^2 = 27*(c*d*(c+d))^2 := by rw [← hs]; ring
  have h := short_inc (4*s-1) (3*d^2) (s^2) (by omega) hlo hhi
  rw [hh] at h
  calc
    _ = s^2*((4*s-1)*(3*s^2-(4*s-1))^2) := by ring
    _ ≤ s^2*(27*(c*d*(c+d))^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

private theorem small_root_ceiling (a b r : ℤ) (hb : 0 < b) (ha : b < a)
    (hrp : 1 ≤ r) (hr : a^2+a*b+b^2 = r^2) :
    27*(a*b*(a+b)*r)^2 + r^2*(3*r^2-1)^2 ≤ 4*r^8 := by
  have hv : 0 ≤ (2*a+b)*(a+2*b)-(a-b)-1 := by
    nlinarith only [ha, hb, mul_nonneg (by omega : 0 ≤ 2*a+b) (by omega : 0 ≤ a+2*b-1)]
  have hgap : 3*r^2-1 ≤ (a-b)*(2*a+b)*(a+2*b) := by
    nlinarith only [hr, mul_nonneg (by omega : 0 ≤ a-b-1) hv]
  have hdisc : 27*(a*b*(a+b))^2 + ((a-b)*(2*a+b)*(a+2*b))^2 =
      4*(a^2+a*b+b^2)^3 := by ring
  rw [hr] at hdisc
  calc
    _ ≤ 27*(a*b*(a+b)*r)^2 + r^2*((a-b)*(2*a+b)*(a+2*b))^2 := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by nlinarith only [hrp]) hgap 2) (sq_nonneg r)) _
    _ = _ := by linear_combination r^2 * hdisc

theorem bounds (a b c d r s : ℕ) (hb : 0 < b) (ha : b ≤ a) (hab : a.Coprime b)
    (hd : 0 < d) (hc : d ≤ c) (hr : a^2+a*b+b^2 = r^2) (hs : c^2+c*d+d^2 = s^2)
    (he : a*b*(a+b)*r = c*d*(c+d)*s) :
    s^2*(4*s-1)*(3*s^2-4*s+1)^2 + r^2*(3*r^2-1)^2 ≤ 4*r^8 := by
  have hab' : b < a := by
    rcases lt_or_eq_of_le ha with h | h
    · exact h
    · subst b
      have h1 : a = 1 := by simpa [Nat.Coprime] using hab
      subst a
      rcases le_or_gt r 1 with h | h <;> nlinarith
  have hrp : 1 ≤ r := by
    by_contra! h
    nlinarith
  have hsp : 2 ≤ s := by
    by_contra! h
    nlinarith
  have h1 : 1 ≤ 4*s := by omega
  have h2 : 4*s ≤ 3*s^2 := by nlinarith
  have h3 : 1 ≤ 3*r^2 := by nlinarith
  zify [h1,h2,h3] at hb hab' hd hc hrp hsp hr hs he ⊢
  have hl := large_root_floor c d s hd hc hsp hs
  rw [← he] at hl
  exact (add_le_add_left hl _).trans (small_root_ceiling a b r hb hab' hrp hr)



theorem coarse (r s : ℕ) (hs : 7 ≤ s)
    (hb : s^2*(4*s-1)*(3*s^2-4*s+1)^2 + r^2*(3*r^2-1)^2 ≤ 4*r^8) :
    s^7 < r^8 ∧ 4*s ≤ r^2 := by
  have h1 : 3*s ≤ 4*s-1 := by omega
  have h2 : 2*s^2 ≤ 3*s^2-4*s+1 := by
    have : 4*s ≤ s^2 := by nlinarith
    omega
  have h3 : 12*s^7 ≤ 4*r^8 := calc
    _ = s^2*(3*s)*(2*s^2)^2 := by ring
    _ ≤ s^2*(4*s-1)*(3*s^2-4*s+1)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.pow_le_pow_left h2 2)
    _ ≤ _ := le_trans (Nat.le_add_right _ _) hb
  have hpos : 0 < s^7 := by positivity
  have hlt : s^7 < r^8 := by omega
  refine ⟨hlt, ?_⟩
  by_contra! h
  have hcube : 4^4 ≤ s^3 := le_trans (by decide : 4^4 ≤ 7^3) (Nat.pow_le_pow_left hs 3)
  apply (not_le_of_gt hlt)
  calc
    r^8 = (r^2)^4 := by ring
    _ ≤ (4*s)^4 := Nat.pow_le_pow_left h.le 4
    _ = 4^4 * s^4 := by rw [mul_pow]
    _ ≤ s^3 * s^4 := Nat.mul_le_mul_right _ hcube
    _ = s^7 := by ring

theorem no_ratio (g n : ℕ) (hn : 1 < n) (hb : (g*n)^7 < g^8)
    (hu : g^3 < 1^4+n^4) : False := by
  rw [mul_pow, show g^8 = g^7*g by ring] at hb
  have hg : n^7 < g := Nat.lt_of_mul_lt_mul_left hb
  have hn4 : n^4 ≤ n^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hg3 : g ≤ g^3 := by
    calc
      g = g^1 := by ring
      _ ≤ g^3 := Nat.pow_le_pow_right (by omega) (by decide)
  norm_num at hu
  omega



private theorem whole_power_side {P x y : ℕ} (hp : IsPrimePow P) (hd : P ∣ x*y)
    (h : ∀ p : ℕ, p.Prime → p ∣ P → p ∣ x → p ∣ y → False) : P ∣ x ∨ P ∣ y := by
  obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hp
  by_cases hpx : p ∣ x
  · have hpy : ¬p ∣ y := h p hpr (dvd_pow_self p hk.ne') hpx
    exact Or.inl (((hpr.coprime_iff_not_dvd.mpr hpy).pow_left k).dvd_of_dvd_mul_right hd)
  · exact Or.inr (((hpr.coprime_iff_not_dvd.mpr hpx).pow_left k).dvd_of_dvd_mul_left hd)

private theorem coprime_power_side {P x y : ℕ} (hp : IsPrimePow P) (hd : P ∣ x*y)
    (hc : x.Coprime y) : P ∣ x ∨ P ∣ y := by
  apply whole_power_side hp hd
  intro p hpr _ hx hy
  have h := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at h
  exact hpr.not_dvd_one h

theorem switched (a b r P : ℕ) (hb : 0 < b) (ha : b ≤ a) (ht : a^2+a*b+b^2=r^2)
    (hc : a.Coprime b) (hp : IsPrimePow P) (ho : Odd P) (hco : P.Coprime r)
    (hd : P ∣ a*b*(a+b)) : P^2 < 4*r := by
  have hab : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_right.mpr hc).mul_left (Nat.coprime_add_self_right.mpr hc.symm)
  have ex : ∃ L T : ℕ, 0 < L ∧ P ∣ L ∧ T^2+3*L^2=4*r^2 := by
    rcases coprime_power_side hp hd hab with h | h
    · rcases coprime_power_side hp h hc with h₁ | h₂
      · exact ⟨a, a+2*b, by omega, h₁, by linear_combination 4*ht⟩
      · exact ⟨b, 2*a+b, hb, h₂, by linear_combination 4*ht⟩
    · refine ⟨a+b, a-b, by omega, h, ?_⟩
      zify [ha] at ht ⊢
      linear_combination 4*ht
  obtain ⟨L,T,hL,hP,he⟩ := ex
  have hT : T < 2*r := by
    by_contra! h
    nlinarith only [he, sq_pos_of_pos hL, Nat.pow_le_pow_left h 2]
  have eq : (2*r-T)*(2*r+T)=3*L^2 := by
    zify [hT.le] at he ⊢
    linear_combination -he
  have h2 : P.Coprime 2 := Nat.coprime_two_right.mpr ho
  have h4 : P.Coprime (4*r) := (h2.mul_right h2).mul_right hco
  have hprod : P^2 ∣ (2*r-T)*(2*r+T) := by
    rw [eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hP 2) _
  have dis : ∀ p : ℕ, p.Prime → p ∣ P^2 → p ∣ 2*r-T → p ∣ 2*r+T → False := by
    intro p hpr hpow h₁ h₂
    have hsum := Nat.dvd_add h₁ h₂
    rw [show 2*r-T+(2*r+T)=4*r by omega] at hsum
    have h := Nat.dvd_gcd (hpr.dvd_of_dvd_pow hpow) hsum
    rw [h4.gcd_eq_one] at h
    exact hpr.not_dvd_one h
  rcases whole_power_side (hp.pow (by decide : 2 ≠ 0)) hprod dis with hl | hr
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hl) (by omega)
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hr) (by omega)



private theorem common_discriminant (a x y : ℕ) (h : a^3 = x^2+27*y^2) :
    ∃ z : ℕ, z^2 + 108*(x*y)^2 = a^6 ∧ z ≤ a^3 := by
  let z := ((x : ℤ)^2 - 27*(y : ℤ)^2).natAbs
  have hz : z^2 + 108*(x*y)^2 = a^6 := by
    unfold z
    zify at h ⊢
    rw [sq_abs, show (a : ℤ)^6=(a^3)^2 by ring, h]
    ring
  refine ⟨z, hz, ?_⟩
  rw [show a^6=(a^3)^2 by ring] at hz
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)

private theorem common_avoid {p g m x y z : ℕ} (hp : p.Prime) (hd : p ∣ g)
    (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3) (hx : x.Coprime y)
    (hr : (g*m)^3 = x^2+27*y^2) (hz : z^2 + 108*(x*y)^2 = (g*m)^6) :
    ¬ p ∣ z := by
  have hm := dvd_mul_of_dvd_left hd m
  have h27 : ¬ p ∣ 27 := fun h => h3 (hp.dvd_of_dvd_pow (n := 3) h)
  have h108 : ¬ p ∣ 108 := by
    intro h
    rw [show 108 = 2^2 * 27 by decide] at h
    exact h2 (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_right h27))
  have hs : p ∣ x^2+27*y^2 := by rw [← hr]; exact dvd_pow hm (by decide)
  intro h
  have hu : p ∣ 108*(x*y)^2 := by
    apply (Nat.dvd_add_right (dvd_pow h (by decide : 2 ≠ 0))).mp
    rw [hz]
    exact dvd_pow hm (by decide)
  have hxy := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hu).resolve_left h108)
  have both : p ∣ x ∧ p ∣ y := by
    rcases hp.dvd_mul.mp hxy with a | b
    · have t := (Nat.dvd_add_right (dvd_pow a (by decide : 2 ≠ 0))).mp hs
      exact ⟨a, hp.dvd_of_dvd_pow ((hp.dvd_mul.mp t).resolve_left h27)⟩
    · have t := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow b (by decide : 2 ≠ 0)) 27)).mp hs
      exact ⟨hp.dvd_of_dvd_pow t, b⟩
  have := Nat.dvd_gcd both.1 both.2
  rw [hx] at this
  exact hp.not_dvd_one this

private theorem common_split {p k g a b : ℕ} (hp : p.Prime) (hpk : p^k = g)
    (h2 : ¬ p ∣ 2) (ha : ¬ p ∣ a) (hlt : a < b)
    (hd : g^6 ∣ (b-a)*(b+a)) : g^6 ≤ b+a := by
  have cop (t : ℕ) (h : ¬ p ∣ t) : (g^6).Coprime t := by
    rw [← hpk]
    exact ((hp.coprime_iff_not_dvd.mpr h).pow_left k).pow_left 6
  by_cases h : p ∣ b-a
  · have hh : ¬ p ∣ b+a := by
      intro q
      have t := Nat.dvd_sub q h
      rw [show b+a-(b-a)=2*a by omega] at t
      exact ha ((hp.dvd_mul.mp t).resolve_left h2)
    have := Nat.le_of_dvd (by omega : 0 < b-a) ((cop _ hh).dvd_mul_right.mp hd)
    omega
  · exact Nat.le_of_dvd (by omega) ((cop _ h).dvd_mul_left.mp hd)

theorem common_power (g m n x y u v : ℕ) (hg : 0 < g) (hm : 0 < m) (hmn : m < n)
    (hodd : Odd g) (hthree : ¬ 3 ∣ g) (hcop : g.Coprime m) (hx : x.Coprime y)
    (hr : (g*m)^3 = x^2+27*y^2) (hs : (g*n)^3 = u^2+27*v^2)
    (he : m*x*y = n*u*v) (hpow : IsPrimePow g) :
    g^3 < m^4+n^4
    := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff g).mp hpow
  have hd : p ∣ g := by rw [← hpk]; exact dvd_pow_self _ hk.ne'
  have h2 : ¬ p ∣ 2 := by
    intro h
    have hp2 := (Nat.dvd_prime Nat.prime_two).mp h
    have eq := hp2.resolve_left hp.ne_one
    rw [eq] at hd
    obtain ⟨t, ht⟩ := hodd
    omega
  have h3 : ¬ p ∣ 3 := by
    intro h
    have eq := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
    rw [eq] at hd
    exact hthree hd
  have hpm : ¬ p ∣ m := by
    intro h
    have := Nat.dvd_gcd hd h
    rw [hcop] at this
    exact hp.not_dvd_one this
  obtain ⟨z,hz,hzb⟩ := common_discriminant _ _ _ hr
  obtain ⟨w,hw,hwb⟩ := common_discriminant _ _ _ hs
  have hpz := common_avoid hp hd h2 h3 hx hr hz
  have hzlt : z < (g*m)^3 := by
    apply lt_of_le_of_ne hzb
    intro h
    rw [h] at hpz
    exact hpz (dvd_pow (dvd_mul_of_dvd_left hd m) (by decide))
  have eq : (n*w)^2 + g^6*m^8 = (m*z)^2 + g^6*n^8 := by
    zify at hz hw he ⊢
    linear_combination n^2 * hw - m^2 * hz + 108*(m*x*y+n*u*v)*he
  have hlt : m*z < n*w := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hmn (by decide : 8 ≠ 0))
      (show 0 < g^6 by positivity)
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have prod : (n*w-m*z)*(n*w+m*z)+(m*z)^2=(n*w)^2 := by
    zify [hlt.le]
    ring
  have div : g^6 ∣ (n*w-m*z)*(n*w+m*z) := by
    apply (Nat.dvd_add_left (dvd_mul_right (g^6) (m^8))).mp
    rw [show (n*w-m*z)*(n*w+m*z)+g^6*m^8=g^6*n^8 by omega]
    exact dvd_mul_right _ _
  have hpmz : ¬ p ∣ m*z := fun h => hpz ((hp.dvd_mul.mp h).resolve_left hpm)
  have big := common_split hp hpk h2 hpmz hlt div
  apply Nat.lt_of_mul_lt_mul_left (a := g^3)
  calc
    _ = g^6 := by ring
    _ ≤ n*w+m*z := big
    _ < n*(g*n)^3+m*(g*m)^3 :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hwb) (Nat.mul_lt_mul_of_pos_left hzlt hm)
    _ = g^3*(m^4+n^4) := by ring

private theorem residue_roots {K : Type} [Field K] (A B C D : K)
    (hs : A+B = C+D) (hp : A*B = C*D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have h : (A-C)*(A-D) = 0 := by
    linear_combination A*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · left
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · right
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

private theorem residue_square {K : Type} [Field K] {A B x y : K}
    (hA : A ≠ 0) (hx : x ≠ 0) (h : A*x^2 = B*y^2) : IsSquare (A*B) := by
  have hy : y ≠ 0 := by
    intro hy
    apply mul_ne_zero hA (pow_ne_zero 2 hx)
    rw [h, hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
  refine ⟨A*x/y, ?_⟩
  field_simp
  linear_combination -h

theorem match_residue (g m n x y u v p : ℕ) [Fact p.Prime]
    (h3 : (3 : ZMod p) ≠ 0) (hm : (m : ZMod p) ≠ 0) (hx : x.Coprime y)
    (hr : (g*m)^3 = x^2+27*y^2) (hs : (g*n)^3 = u^2+27*v^2)
    (he : m*x*y = n*u*v)
    (e : ZMod p) (he2 : e^2=1) (h4 : (m : ZMod p)^4=e*(n : ZMod p)^4) :
    IsSquare (e*(m : ZMod p)*n) ∨ IsSquare (3*e*(m : ZMod p)*n) := by
  have hrr : ((g : ZMod p)*m)^3 = (x : ZMod p)^2+27*(y : ZMod p)^2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) hr
  have hss : ((g : ZMod p)*n)^3 = (u : ZMod p)^2+27*(v : ZMod p)^2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) hs
  have hee : (m : ZMod p)*x*y = (n : ZMod p)*u*v := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) he
  have hsum : (m : ZMod p)*(x : ZMod p)^2 + 27*m*(y : ZMod p)^2 =
      e*n*(u : ZMod p)^2 + 27*e*n*(v : ZMod p)^2 := by
    linear_combination -(m : ZMod p)*hrr + e*n*hss + (g : ZMod p)^3*h4
  have hprod : (m : ZMod p)*(x : ZMod p)^2 * (27*m*(y : ZMod p)^2) =
      e*n*(u : ZMod p)^2 * (27*e*n*(v : ZMod p)^2) := by
    calc
      _ = 27*((m : ZMod p)*x*y)^2 := by ring
      _ = e^2*27*((n : ZMod p)*u*v)^2 := by rw [hee, he2, one_mul]
      _ = _ := by ring
  have hnon : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
    by_contra! h
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp h.1)
      ((ZMod.natCast_eq_zero_iff y p).mp h.2)
    rw [hx.gcd_eq_one] at hg
    exact (Fact.out : p.Prime).not_dvd_one hg
  rcases residue_roots _ _ _ _ hsum hprod with ⟨hxu,hyv⟩|⟨hxv,hyu⟩
  · left
    rw [show e*(m : ZMod p)*n = (m : ZMod p)*(e*n) by ring]
    rcases hnon with hx'|hy'
    · exact residue_square hm hx' hxu
    · have h27 : (27 : ZMod p) ≠ 0 := by
        rw [show (27 : ZMod p) = 3^3 by ring]
        exact pow_ne_zero 3 h3
      apply residue_square (y := (v : ZMod p)) hm hy'
      apply mul_left_cancel₀ h27
      linear_combination hyv
  · right
    rcases hnon with hx'|hy'
    · rw [show 3*e*(m : ZMod p)*n = (m : ZMod p)*(3*e*n) by ring]
      apply residue_square (y := 3*(v : ZMod p)) hm hx'
      linear_combination hxv
    · rw [show 3*e*(m : ZMod p)*n = 3*(m : ZMod p)*(e*n) by ring]
      apply residue_square (y := (u : ZMod p)) (mul_ne_zero h3 hm) (mul_ne_zero h3 hy')
      linear_combination hyu


private theorem mod_class (r x y : ℕ) (hor : Odd r) (hr : r^3 = x^2+27*y^2) :
    ((r%8=1 ∨ r%8=3) ∧ (r*x*y)%4 = 0) ∨
    ((r%8=5 ∨ r%8=7) ∧ (r*x*y)%4 = 2) := by
  have table : ∀ i j k : Fin 8, i.val%2 = 1 →
      i.val^3%8 = (j.val^2+27*k.val^2)%8 →
      ((i.val=1 ∨ i.val=3) ∧ (i.val*j.val*k.val)%4 = 0) ∨
      ((i.val=5 ∨ i.val=7) ∧ (i.val*j.val*k.val)%4 = 2) := by decide
  have ro := Nat.mod_modEq r 8
  have xo := Nat.mod_modEq x 8
  have yo := Nat.mod_modEq y 8
  have eq : (r%8)^3 ≡ (x%8)^2+27*(y%8)^2 [MOD 8] := by
    apply (ro.pow 3).trans
    rw [hr]
    exact ((xo.pow 2).add ((yo.pow 2).mul_left 27)).symm
  have pr : ((r%8)*(x%8)*(y%8))%8 = (r*x*y)%8 := (ro.mul xo).mul yo
  obtain ⟨w,hw⟩ := hor
  have h := table ⟨r%8,by omega⟩ ⟨x%8,by omega⟩ ⟨y%8,by omega⟩
    (by dsimp; omega) eq
  dsimp only at h
  omega

theorem mod_eight (r s x y u v : ℕ) (hor : Odd r) (hos : Odd s)
    (hr : r^3=x^2+27*y^2) (hs : s^3=u^2+27*v^2) (he : r*x*y=s*u*v) :
    (r*s)%8=1 ∨ (r*s)%8=3 := by
  have a := mod_class r x y hor hr
  have b := mod_class s u v hos hs
  rw [he] at a
  rw [Nat.mul_mod]
  rcases a with ⟨a|a,h⟩|⟨a|a,h⟩ <;>
    rcases b with ⟨b|b,g⟩|⟨b|b,g⟩ <;> rw [a,b] <;> omega



private theorem odd_root (a b r : ℕ) (hc : a.Coprime b)
    (hr : a^2+a*b+b^2=r^2) : Odd r := by
  apply Nat.coprime_two_right.mp
  apply (sq_coprime a b r hc hr).of_dvd_right
  rcases Nat.even_or_odd a with ha|ha
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_iff_two_dvd.mp ha) b) _
  rcases Nat.even_or_odd b with hb|hb
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hb) a) _
  exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (ha.add_odd hb)) _

private theorem small_power (a b r s P : ℕ) (hb : 0 < b) (ha : b ≤ a)
    (hc : a.Coprime b) (hr : a^2+a*b+b^2=r^2) (ho : Odd s)
    (hd : P ∣ a*b*(a+b)) (hp : IsPrimePow P) (hs : P ∣ s) : P^2 < 4*r :=
  switched a b r P hb ha hr hc hp
    (Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr ho).of_dvd_left hs))
    ((sq_coprime a b r hc hr).symm.of_dvd_left hd) hd

private theorem excludes_power (a b r s : ℕ) (hb : 0 < b) (ha : b ≤ a)
    (hc : a.Coprime b) (hr : a^2+a*b+b^2=r^2) (ho : Odd s)
    (he : s ∣ a*b*(a+b)*r) (hs : 4*r ≤ s^2) (hp : IsPrimePow s) : s ∣ r := by
  rcases coprime_power_side hp he (sq_coprime a b r hc hr).symm with hd|hd
  · exact absurd (small_power a b r s s hb ha hc hr ho hd hp (dvd_refl s)) (not_lt.mpr hs)
  exact hd

theorem neither_power (a b c d r s : ℕ) (hb : 0 < b) (ha : b ≤ a) (hab : a.Coprime b)
    (hd : 0 < d) (hc : d ≤ c) (hcd : c.Coprime d)
    (hr : a^2+a*b+b^2=r^2) (hs : c^2+c*d+d^2=s^2)
    (hpos : 0 < r) (h7 : 7 ≤ s) (hlt : r < s) (he : a*b*(a+b)*r = c*d*(c+d)*s) :
    ¬ IsPrimePow r ∧ ¬ IsPrimePow s := by
  have hro := odd_root a b r hab hr
  have hso := odd_root c d s hcd hs
  obtain ⟨hbnd,hsq⟩ := coarse r s h7 (bounds a b c d r s hb ha hab hd hc hr hs he)
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := excludes_power c d s r hd hc hcd hs hro
      (by rw [← he]; exact dvd_mul_left _ _) hsq hp
    subst s
    have hgn : 1 < n := Nat.lt_of_mul_lt_mul_left (a:=r) (by simpa using hlt)
    obtain ⟨x,y,hx,hrx,hxy⟩ := split_norm a b r hb ha hab hr
    obtain ⟨u,v,_,hsu,huv⟩ := split_norm c d (r*n) hd hc hcd hs
    have eq : 1*x*y=n*u*v := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*r by positivity)
      rw [hxy,huv] at he
      linear_combination he
    have h3 : ¬3 ∣ r := Nat.prime_three.coprime_iff_not_dvd.mp (sq_three a b r ha hab hr).symm
    exact no_ratio r n hgn hbnd (common_power r 1 n x y u v hpos (by decide) hgn hro h3
      (by simp) hx (by simpa using hrx) hsu eq hp)
  · intro hp
    have hsr := excludes_power a b r s hb ha hab hr hso
      (by rw [he]; exact dvd_mul_left _ _) (by nlinarith) hp
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hsr)


/-- An integral ratio. The smaller norm root must have at least two prime divisors. -/
def H1 : Prop := ∀ g n x y u v : ℕ,
    1 < g → 1 < n → g.Coprime n → Odd g → Odd n → ¬ 3 ∣ g →
    ¬ IsPrimePow g → n^7 < g →
    (n % 8 = 1 ∨ n % 8 = 3) →
    (∀ P : ℕ, IsPrimePow P → P ∣ n → P^2 < 4*g) →
    (∀ p : ℕ, p.Prime → (3 : ZMod p) ≠ 0 → ∀ e : ZMod p, e^2 = 1 →
      1 = e*(n : ZMod p)^4 → IsSquare (e*n) ∨ IsSquare (3*e*n)) →
    x.Coprime y → u.Coprime v → 0 < x*y →
    g^3 = x^2+27*y^2 → (g*n)^3 = u^2+27*v^2 →
    x*y ≠ n*u*v

/-- A nonintegral ratio n/m in lowest terms. Local obstructions involve only
m and n. The common divisor g is coprime to both and satisfies a further
upper bound whenever it is a prime power. -/
def H2 : Prop := ∀ g m n x y u v : ℕ,
    0 < g → 1 < m → m < n → m.Coprime n → g.Coprime (m*n) →
    Odd g → Odd m → Odd n → ¬ 3 ∣ g →
    ¬ IsPrimePow (g*m) → ¬ IsPrimePow (g*n) →
    (IsPrimePow g → g^3 < m^4+n^4) →
    ((m*n)%8 = 1 ∨ (m*n)%8 = 3) →
    (∀ P : ℕ, IsPrimePow P → P ∣ n → P^2 < 4*(g*m)) →
    (∀ P : ℕ, IsPrimePow P → P ∣ m → P^2 < 4*(g*n)) →
    (∀ p : ℕ, p.Prime → (3 : ZMod p) ≠ 0 → (m : ZMod p) ≠ 0 →
      ∀ e : ZMod p, e^2 = 1 → (m : ZMod p)^4 = e*(n : ZMod p)^4 →
      IsSquare (e*(m : ZMod p)*n) ∨ IsSquare (3*e*(m : ZMod p)*n)) →
    (g*n)^2*(4*(g*n)-1)*(3*(g*n)^2-4*(g*n)+1)^2 +
      (g*m)^2*(3*(g*m)^2-1)^2 ≤ 4*(g*m)^8 →
    x.Coprime y → u.Coprime v → 0 < x*y →
    (g*m)^3=x^2+27*y^2 → (g*n)^3=u^2+27*v^2 →
    m*x*y ≠ n*u*v


private theorem cancel_eight (g m n : ℕ) (hg : Odd g)
    (h : (g*m*(g*n))%8=1 ∨ (g*m*(g*n))%8=3) :
    (m*n)%8=1 ∨ (m*n)%8=3 := by
  have hs : g^2 % 8 = 1 := by
    have hh : ∀ i : Fin 8, i.val % 2 = 1 → i.val^2%8=1 := by decide
    have ho := Nat.odd_iff.mp hg
    exact ((Nat.mod_modEq g 8).symm.pow 2).trans
      (show (g%8)^2 ≡ 1 [MOD 8] from hh ⟨g%8,by omega⟩ (by dsimp; omega))
  rw [show g*m*(g*n)=g^2*(m*n) by ring, Nat.mul_mod, hs, one_mul, Nat.mod_mod] at h
  exact h

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a210484_R1.H1 := by
  intro one two a b c d r s p hb ha hab hd hc hcd hlt hr hs hp hmod _ hps he
  have hrp : 0 < r := by nlinarith
  have h7 : 7 ≤ s := by
    have hp7 : 7 ≤ p := by
      have := hp.two_le
      by_contra! h
      have heq : p=4 := by omega
      subst p
      exact (by decide : ¬ Nat.Prime 4) hp
    exact hp7.trans (Nat.le_of_dvd (by omega) hps)
  obtain ⟨m,n,hmn,hrg,hsg⟩ := Nat.exists_coprime r s
  generalize Nat.gcd r s = g at hrg hsg
  rw [mul_comm] at hrg hsg
  subst r s
  have hg : 0 < g := Nat.pos_of_mul_pos_right hrp
  have hm : 0 < m := Nat.pos_of_mul_pos_left hrp
  have hmn' := Nat.lt_of_mul_lt_mul_left hlt
  have hro := odd_root a b (g*m) hab hr
  have hso := odd_root c d (g*n) hcd hs
  have go := Nat.coprime_two_right.mp
    ((Nat.coprime_two_right.mpr hro).of_dvd_left (dvd_mul_right g m))
  have mo := Nat.coprime_two_right.mp
    ((Nat.coprime_two_right.mpr hro).of_dvd_left (dvd_mul_left m g))
  have nO := Nat.coprime_two_right.mp
    ((Nat.coprime_two_right.mpr hso).of_dvd_left (dvd_mul_left n g))
  have gt : ¬3 ∣ g := Nat.prime_three.coprime_iff_not_dvd.mp
    ((sq_three a b (g*m) ha hab hr).of_dvd_left (dvd_mul_right g m)).symm
  have ec : m*(a*b*(a+b)) = n*(c*d*(c+d)) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linear_combination he
  have dn : n ∣ a*b*(a+b) := hmn.symm.dvd_mul_left.mp (by rw [ec]; exact dvd_mul_right _ _)
  have dm : m ∣ c*d*(c+d) := hmn.dvd_mul_left.mp (by rw [← ec]; exact dvd_mul_right _ _)
  have gcn := ((sq_coprime a b (g*m) hab hr).of_dvd_left (dvd_mul_right g m)).of_dvd_right dn
  have gcm := ((sq_coprime c d (g*n) hcd hs).of_dvd_left (dvd_mul_right g n)).of_dvd_right dm
  obtain ⟨x,y,hx,hrx,hxy⟩ := split_norm a b _ hb ha hab hr
  obtain ⟨u,v,hu,hsu,huv⟩ := split_norm c d _ hd hc hcd hs
  have hpos : 0 < x*y := by
    have h : 0 < a := by omega
    have h' : 0 < a*b*(a+b) := by positivity
    rw [hxy, mul_assoc] at h'
    omega
  have ee : m*x*y=n*u*v := by
    rw [hxy,huv] at ec
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    linear_combination ec
  have e8 := cancel_eight g m n go (mod_eight _ _ _ _ _ _ hro hso hrx hsu (by
    linear_combination g*ee))
  have hpower := neither_power a b c d (g*m) (g*n) hb ha hab hd hc hcd hr hs hrp h7 hlt he
  have sz := bounds a b c d (g*m) (g*n) hb ha hab hd hc hr hs he
  have wn : ∀ P : ℕ, IsPrimePow P → P ∣ n → P^2 < 4*(g*m) :=
    fun P hp' hP => small_power a b _ n P hb ha hab hr nO (dvd_trans hP dn) hp' hP
  have wm : ∀ P : ℕ, IsPrimePow P → P ∣ m → P^2 < 4*(g*n) :=
    fun P hp' hP => small_power c d _ m P hd hc hcd hs mo (dvd_trans hP dm) hp' hP
  have res : ∀ p : ℕ, p.Prime → (3 : ZMod p) ≠ 0 → (m : ZMod p) ≠ 0 →
      ∀ e : ZMod p, e^2 = 1 → (m : ZMod p)^4 = e*(n : ZMod p)^4 →
      IsSquare (e*(m : ZMod p)*n) ∨ IsSquare (3*e*(m : ZMod p)*n) := by
    intro q hq
    let : Fact q.Prime := ⟨hq⟩
    exact fun h3 hq' => match_residue g m n x y u v q h3 hq' hx hrx hsu ee
  by_cases h : m = 1
  · subst m
    have hbnd := (coarse _ _ h7 sz).1
    simp only [mul_one, one_mul] at hbnd hpower ee e8 wn hrx hlt
    rw [mul_pow, show g^8 = g^7*g by ring] at hbnd
    have hng := Nat.lt_of_mul_lt_mul_left hbnd
    have hgn : 1 < g := by
      have h1 : n^1 ≤ n^7 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_one] at h1
      exact (hmn'.trans_le h1).trans hng
    apply one g n x y u v hgn hmn' gcn go nO gt hpower.1 hng e8 wn _ hx hu hpos hrx hsu ee
    intro q hq h3
    let : Fact q.Prime := ⟨hq⟩
    simpa using res q hq h3 (by simp)
  · exact two g m n x y u v hg (by omega) hmn' hmn (gcm.mul_right gcn) go mo nO gt
      hpower.1 hpower.2 (common_power g m n x y u v hg hm hmn' go gt gcm hx hrx hsu ee)
      e8 wn wm res sz hx hu hpos hrx hsu ee

end OMA.R_oeis_a210484_R1_H1_R1

