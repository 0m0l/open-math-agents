import OMAReductions.R_OeisA253187_conjecture_2_R2
import Mathlib

/-!
# Local solubility of the doubled polygonal equation

At each prime there is a solution with nonzero derivative in the third
coordinate. Lifting that coordinate gives solutions modulo prime powers,
which combine by the Chinese remainder theorem.
-/

namespace OMA.OeisA253187Local

private def quad {R : Type*} [Ring R] (a x : R) : R :=
  a * x ^ 2 + (2 - a) * x

private def slope {R : Type*} [Ring R] (a x : R) : R :=
  2 * a * x + (2 - a)

@[simp] private theorem quad_zero {R : Type*} [Ring R] (a : R) : quad a 0 = 0 := by
  simp [quad]

private theorem cast_quad (p : ℕ) (a x : ℤ) :
    (↑(quad a x) : ZMod p) = quad (a : ZMod p) (x : ZMod p) := by
  simp [quad]

private theorem cast_slope (p : ℕ) (a x : ℤ) :
    (↑(slope a x) : ZMod p) = slope (a : ZMod p) (x : ZMod p) := by
  simp [slope]

/-- Changing the index by a multiple of the current modulus gives a linear
equation for the next digit. -/
private theorem lift_quad {p : ℕ} [Fact p.Prime] {a t u : ℤ}
    (hu : quad (a : ZMod p) u = (t : ZMod p))
    (hs : slope (a : ZMod p) u ≠ 0) (e : ℕ) :
    ∃ v : ℤ, quad a v ≡ t [ZMOD (p : ℤ) ^ (e + 1)] ∧ (v : ZMod p) = (u : ZMod p) := by
  induction e with
  | zero =>
    refine ⟨u, ?_, rfl⟩
    rw [zero_add, pow_one, ← ZMod.intCast_eq_intCast_iff, cast_quad]
    exact hu
  | succ e ih =>
    obtain ⟨v, hv, hvu⟩ := ih
    let M : ℤ := (p : ℤ) ^ (e + 1)
    have hM : (M : ZMod p) = 0 := by
      simp [M, pow_succ]
    obtain ⟨d, hd⟩ := hv.dvd
    have hd' : t - quad a v = M * d := hd
    let D : ZMod p := slope (a : ZMod p) v
    have hD : D ≠ 0 := by simpa only [D, hvu] using hs
    obtain ⟨s, hscast⟩ := ZMod.intCast_surjective ((d : ZMod p) / D)
    have hsd : (s : ZMod p) * D = (d : ZMod p) := by
      rw [hscast, div_mul_cancel₀ _ hD]
    have hinner : (p : ℤ) ∣ d - s * slope a v - a * M * s ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, cast_slope, hM, mul_zero,
        zero_mul, sub_zero]
      change (d : ZMod p) - (s : ZMod p) * D = 0
      rw [hsd, sub_self]
    refine ⟨v + M * s, Int.modEq_iff_dvd.mpr ?_, ?_⟩
    · rw [pow_succ]
      change M * (p : ℤ) ∣ t - quad a (v + M * s)
      have hexpand : t - quad a (v + M * s) =
          M * (d - s * slope a v - a * M * s ^ 2) := calc
        t - quad a (v + M * s) =
            (t - quad a v) - M * (s * slope a v + a * M * s ^ 2) := by
              unfold quad slope
              ring
        _ = _ := by rw [hd']; ring
      rw [hexpand]
      exact mul_dvd_mul_left M hinner
    · simp [hM, hvu]

private def Represents (a c t : ℤ) (q : ℕ) : Prop :=
  ∃ x y z : ℤ, quad a x + quad a y + quad c z ≡ t [ZMOD (q : ℤ)]

private theorem quad_modEq {n a x y : ℤ} (h : x ≡ y [ZMOD n]) :
    quad a x ≡ quad a y [ZMOD n] :=
  ((h.pow 2).mul_left a).add (h.mul_left (2 - a))

private theorem int_crt {m n : ℕ} (hmn : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD (m : ℤ)] ∧ z ≡ y [ZMOD (n : ℤ)] := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hmn
  refine ⟨x + (m : ℤ) * (v * (y - x)), Int.modEq_add_fac_self, ?_⟩
  convert (hv.mul_right (y - x)).add_left x using 1 <;> ring

private theorem represents_mul {a c t : ℤ} {m n : ℕ} (hmn : m.Coprime n)
    (hm : Represents a c t m) (hn : Represents a c t n) : Represents a c t (m * n) := by
  obtain ⟨xm, ym, zm, hsm⟩ := hm
  obtain ⟨xn, yn, zn, hsn⟩ := hn
  obtain ⟨x, hxm, hxn⟩ := int_crt hmn xm xn
  obtain ⟨y, hym, hyn⟩ := int_crt hmn ym yn
  obtain ⟨z, hzm, hzn⟩ := int_crt hmn zm zn
  refine ⟨x, y, z, ?_⟩
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hmn)).mp
  exact ⟨(((quad_modEq hxm).add (quad_modEq hym)).add (quad_modEq hzm)).trans hsm,
    (((quad_modEq hxn).add (quad_modEq hyn)).add (quad_modEq hzn)).trans hsn⟩

/-- Over a field of odd prime order, two values of `a x² + (2 - a) x`
sum to any prescribed residue. -/
private theorem quad_pair {p : ℕ} [Fact p.Prime] (htwo : (2 : ZMod p) ≠ 0)
    (a t : ZMod p) : ∃ x y : ZMod p, quad a x + quad a y = t := by
  by_cases ha : a = 0
  · subst a
    refine ⟨t / 2, 0, ?_⟩
    calc
      quad 0 (t / 2) + quad 0 0 = (t / 2) * 2 := by simp [quad, mul_comm]
      _ = t := div_mul_cancel₀ _ htwo
  · let b := (2 - a) / (2 * a)
    have hb : 2 * a * b = 2 - a := by
      dsimp [b]
      rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero htwo ha)]
    obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (t / a + b ^ 2 + b ^ 2)
    refine ⟨u - b, v - b, ?_⟩
    calc
      quad a (u - b) + quad a (v - b) =
          a * (u ^ 2 + v ^ 2 - b ^ 2 - b ^ 2) := by
            unfold quad
            rw [← hb]
            ring
      _ = a * (t / a) := by rw [huv]; ring
      _ = t := by rw [mul_comm, div_mul_cancel₀ _ ha]

/-- At an odd prime, the derivative in the third coordinate is `2` when
that coordinate is `1/2`. At the prime `2`, the zero triple has odd
derivative in the third coordinate because `c` is odd. -/
private theorem prime_solution {p : ℕ} [Fact p.Prime] {a c t : ℤ}
    (hc : Odd c) (ht : Even t) :
    ∃ x y z : ZMod p, quad (a : ZMod p) x + quad (a : ZMod p) y + quad (c : ZMod p) z = t ∧
      slope (c : ZMod p) z ≠ 0 := by
  by_cases hp : p = 2
  · subst p
    refine ⟨0, 0, 0, by simp [ht.intCast_zmod_two], ?_⟩
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    simp [slope, hc.intCast_zmod_two, htwo]
  · have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_two] using h)
      exact hp (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one)
    let z := (2 : ZMod p)⁻¹
    have hzs : slope (c : ZMod p) z = 2 := by
      dsimp [z]
      rw [slope, mul_right_comm (2 : ZMod p), mul_inv_cancel₀ htwo, one_mul]
      ring
    obtain ⟨x, y, hxy⟩ := quad_pair htwo (a : ZMod p) ((t : ZMod p) - quad (c : ZMod p) z)
    exact ⟨x, y, z, eq_sub_iff_add_eq.mp hxy, by rwa [hzs]⟩

private theorem represents_prime_pow {p : ℕ} [Fact p.Prime] {a c t : ℤ}
    (hc : Odd c) (ht : Even t) (e : ℕ) : Represents a c t (p ^ e) := by
  cases e with
  | zero =>
    exact ⟨0, 0, 0, by simpa only [pow_zero, Nat.cast_one] using Int.modEq_one⟩
  | succ e =>
    obtain ⟨xp, yp, zp, hsum, hzs⟩ := prime_solution (p := p) (a := a) hc ht
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective xp
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective yp
    obtain ⟨w, hw⟩ := ZMod.intCast_surjective zp
    have hwval : quad (c : ZMod p) (w : ZMod p) =
        (↑(t - (quad a x + quad a y)) : ZMod p) := by
      simp only [Int.cast_sub, Int.cast_add, cast_quad, hx, hy, hw]
      rw [← hsum]
      abel
    obtain ⟨z, hz, -⟩ := lift_quad hwval (by rwa [hw]) e
    refine ⟨x, y, z, ?_⟩
    rw [Nat.cast_pow]
    convert hz.add_left (quad a x + quad a y) using 1
    ring

private theorem represents_all {a c t : ℤ} (hc : Odd c) (ht : Even t)
    (q : ℕ) (hq : 0 < q) : Represents a c t q := by
  revert hq
  refine Nat.recOnPrimeCoprime (fun h => (Nat.lt_irrefl 0 h).elim) ?_ ?_ q
  · intro p e hp _
    have : Fact p.Prime := ⟨hp⟩
    exact represents_prime_pow hc ht e
  · intro m n hm hn hmn ih₁ ih₂ _
    exact represents_mul hmn (ih₁ (by omega)) (ih₂ (by omega))

end OMA.OeisA253187Local

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2.H1 := by
  intro k m hkm n F q hq
  have hm : Odd ((m : ℤ) - 2) := by
    simp [OeisA253187.cPairs] at hkm
    rw [Int.odd_iff]
    omega
  obtain ⟨x, y, z, h⟩ :=
    OMA.OeisA253187Local.represents_all (a := (k : ℤ) - 2)
      hm (even_two_mul (n : ℤ)) q hq
  have hF (r : ℕ) (w : ℤ) :
      OMA.OeisA253187Local.quad ((r : ℤ) - 2) w = F r w := by
    dsimp [OMA.OeisA253187Local.quad, F]
    ring
  exact ⟨x, y, z, by simpa only [hF] using h⟩
