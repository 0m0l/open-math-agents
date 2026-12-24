import OMAReductions.R_oeis_a214017_R1

-- Credit: @RoaringRagnar
/-!
Gauss's quartic criterion for 2, sufficient direction.
Reference: D. A. Cox, Primes of the Form x² + ny², p. 83.
The argument below uses quadratic reciprocity. For q = x² + 64y²,
put z = x + 8y. The characters of y and z determine the power of 2
by comparing the fourth powers of z and y modulo q.
-/
namespace PouletGauss

-- Set z = x + 8y. Then z² = 16xy and z⁴ = -2^14 y⁴ modulo q.
lemma quartic_calc {q : ℕ} [Fact q.Prime] (x y : ZMod q) (e : ℕ)
    (hxy : x^2 + 64*y^2 = 0)
    (hy : y^(4*e) = 1) (hz : (x+8*y)^(4*e) = (-1)^e)
    (h2 : (2 : ZMod q)^(8*e) = 1) :
    (2 : ZMod q)^(2*e) = 1 := by
  have hid : (x+8*y)^2 = 16*x*y := by
    calc
      _ = x^2 + 64*y^2 + 16*x*y := by ring
      _ = _ := by rw [hxy, zero_add]
  have h4 : (x+8*y)^4 = -1 * 2^14 * y^4 := by
    calc
      _ = ((x+8*y)^2)^2 := by ring
      _ = 256*x^2*y^2 := by rw [hid]; ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hxy]; ring
  have h14 : (2 : ZMod q)^(14*e) = 1 := by
    rw [pow_mul, h4, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hy, mul_one] at hz
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hz.trans (mul_one _).symm)
  calc
    (2 : ZMod q)^(2*e) = 2^(14*e) * 2^(2*e) := by rw [h14, one_mul]
    _ = 2^(8*e) * 2^(8*e) := by rw [← pow_add, ← pow_add, show 14*e+2*e = 8*e+8*e by omega]
    _ = 1 := by rw [h2, one_mul]

lemma flip_square {q a b c : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (ho : Odd a) (hlt : a < q) (h : q ≡ b * c^2 [MOD a]) :
    jacobiSym a q = jacobiSym b a := by
  have ha : 0 < a := by obtain ⟨u,hu⟩ := ho; omega
  have hc : Nat.Coprime c a := by
    have hc' : Nat.Coprime q a := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)
    have hbc : Nat.Coprime (b*c^2) a :=
      Nat.coprime_iff_gcd_eq_one.mpr (h.gcd_eq.symm.trans hc'.gcd_eq_one)
    exact hbc.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) b)
  have he := Int.natCast_modEq_iff.mpr h
  push_cast at he
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hq4, jacobiSym.mod_left' he,
    jacobiSym.mul_left, jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hc.gcd_eq_one), mul_one]

lemma y_symbol {q x y : ℕ} (hq : q.Prime) (h8 : q % 8 = 1) (hy : 0 < y)
    (hlt : y < q) (hs : q = x^2 + 64*y^2) : jacobiSym y q = 1 := by
  obtain ⟨e,a,ha,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' 2 (by decide)
  have hoa : Odd a := Nat.odd_iff.mpr (by omega)
  have hd : a ∣ y := he.symm ▸ dvd_mul_left _ _
  have hqa : q ≡ 1 * x^2 [MOD a] := by
    rw [one_mul]
    apply Nat.ModEq.of_dvd hd
    rw [hs]
    symm
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
      rw [Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 2 ≠ 0)) 64)
  have h1 := flip_square hq (by omega) hoa (lt_of_le_of_lt (Nat.le_of_dvd hy hd) hlt) hqa
  have htwo : jacobiSym 2 q = 1 := by
    change jacobiSym (↑(2 : ℕ)) q = 1
    rw [jacobiSym.mod_right' 2 (show Odd q from Nat.odd_iff.mpr (by omega)), show q % (4*2) = 1 from h8]
    norm_num
  rw [he, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left, Nat.cast_two,
    htwo, one_pow, h1, Nat.cast_one, jacobiSym.one_left, one_mul]

lemma sign_symbol {q x y e : ℕ} (hq : q.Prime) (he : q = 8*e+1)
    (hx : Odd x) (hlt : x+8*y < q) (hs : q = x^2 + 64*y^2) :
    jacobiSym (↑(x+8*y : ℕ)) q = (-1)^e := by
  have ho : Odd (x+8*y) := by obtain ⟨u,hu⟩ := hx; exact ⟨u+4*y,by omega⟩
  have hc : q ≡ 2*(8*y)^2 [MOD x+8*y] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [hs]
    push_cast
    exact ⟨8*(y : ℤ)-x, by ring⟩
  rw [flip_square hq (by omega) ho hlt hc, jacobiSym.mod_right' 2 ho]
  have hr : q % 16 = (x%16)^2 % 16 := by
    rw [hs,Nat.add_mod,Nat.pow_mod]
    have h0 : 64*y^2 % 16 = 0 := by omega
    rw [h0, add_zero, Nat.mod_mod]
  have hb : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hcases : ((x+8*y)%(4*2) = 1 ∨ (x+8*y)%(4*2) = 7) ∧ Even e ∨
      ((x+8*y)%(4*2) = 3 ∨ (x+8*y)%(4*2) = 5) ∧ Odd e := by
    rw [Nat.even_iff, Nat.odd_iff]
    interval_cases hval : x % 16 <;> norm_num at hr <;> omega
  rcases hcases with ⟨ha|ha,hh⟩|⟨ha|ha,hh⟩ <;> rw [ha] <;> simp only [hh.neg_one_pow] <;> norm_num

lemma euler (q : ℕ) [Fact q.Prime] (a : ℕ) :
    (a : ZMod q)^(q/2) = (jacobiSym a q : ZMod q) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast]

theorem gauss (q x y : ℕ) (hq : q.Prime) (h8 : q % 8 = 1) (hx : 0 < x)
    (hy : 0 < y) (hs : q = x^2 + 64*y^2) : 2 ^ ((q-1)/4) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  let e := q/8
  have he : q = 8*e+1 := by dsimp [e]; omega
  have hq2 : 2 < q := by have := hq.two_le; omega
  have ho : Odd x := by
    by_contra hn
    have hh : Even x := Nat.not_odd_iff_even.mp hn
    obtain ⟨a,ha⟩ := hh
    have hh2 : 2 ∣ q := ⟨2*a^2 + 32*y^2, by rw [hs, ha]; ring⟩
    omega
  have hz : x + 8*y < q := by
    rw [hs]
    nlinarith [Nat.mul_le_mul_right x hx, Nat.mul_le_mul_right y hy]
  have hxy : (x : ZMod q)^2 + 64*(y : ZMod q)^2 = 0 := by
    have hm := (ZMod.natCast_eq_zero_iff (x^2 + 64*y^2) q).mpr (dvd_of_eq hs)
    push_cast at hm
    exact hm
  have hy' := euler q y
  rw [y_symbol hq h8 hy (by omega) hs, show q/2 = 4*e by omega, Int.cast_one] at hy'
  have hz' := euler q (x+8*y)
  rw [sign_symbol hq he ho hz hs, show q/2 = 4*e by omega] at hz'
  push_cast at hz'
  have h2 : (2 : ZMod q)^(8*e) = 1 := by
    rw [show 8*e = q-1 by omega]
    apply ZMod.pow_card_sub_one_eq_one
    intro hn
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hn)
    exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) hd)
  rw [show (q-1)/4 = 2*e by omega, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact quartic_calc _ _ e hxy hy' hz' h2

end PouletGauss

theorem OMA.solution : OMA.R_oeis_a214017_R1.H1 := PouletGauss.gauss
