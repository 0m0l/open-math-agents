import OMAStatements.S_mo_269278

/-!
The doubled area is the sine of twice the angle. A rational sine
with even numerator and odd square denominator in lowest terms has a
rational half-angle point on the circle. This leaves one circle test
and a condition on the denominator of the sum.
-/

namespace OMA.R_mo_269278_R1

open OMA.S_mo_269278

/-- Sieve for the sum of two leg products at a common denominator.
Each prime power dividing the numerator must fit in one bilinear
factor if the prime divides the first hypotenuse and misses twice
the product of the indicated legs. Signed legs also cover subtraction. -/
theorem power_bound (a b c d e f p : ℤ) (k : ℕ)
    (u : a^2 + b^2 = c^2) (v : d^2 + e^2 = f^2) (hc : 0 < c) (hf : 0 < f)
    (hp : Prime p) (pc : p ∣ c) (unit : ¬ p ∣ 2*a^2*e)
    (nz : a*b*f^2 + d*e*c^2 ≠ 0)
    (dv : p^k ∣ a*b*f^2 + d*e*c^2) : p^k ≤ c*f := by
  let s := a*e+d*b
  let t := b*e+a*d
  have fac : a*b*f^2 + d*e*c^2 = s*t := by
    dsimp [s,t]
    rw [← u, ← v]
    ring
  rw [fac] at nz dv
  have separate : p ∣ s → ¬ p ∣ t := by
    intro hs ht
    apply unit
    have eq : 2*a^2*e = a*s - b*t + c^2*e := by
      dsimp [s,t]
      rw [← u]
      ring
    rw [eq]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right ht _))
      (dvd_mul_of_dvd_left (dvd_pow pc (by decide : 2 ≠ 0)) _)
  have bound (z : ℤ) (hn : z ≠ 0) (hd : p^k ∣ z) (le : z^2 ≤ (c*f)^2) :
      p^k ≤ c*f := by
    have h : p^k ≤ |z| := Int.le_of_dvd (abs_pos.mpr hn) (by
      rcases le_total 0 z with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg])
    exact h.trans (by nlinarith [sq_abs z, mul_pos hc hf, abs_nonneg z])
  by_cases hs : p ∣ s
  · apply bound s (left_ne_zero_of_mul nz) (hp.pow_dvd_of_dvd_mul_right k (separate hs) dv)
    dsimp [s]
    rw [mul_pow, ← u, ← v]
    nlinarith [sq_nonneg (a*d-b*e)]
  · apply bound t (right_ne_zero_of_mul nz) (hp.pow_dvd_of_dvd_mul_left k hs dv)
    dsimp [t]
    rw [mul_pow, ← u, ← v]
    nlinarith [sq_nonneg (a*e-b*d)]

def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < c^2 → a.Coprime c → Even a → Odd c →
    a^2 + b^2 = c^4 → ∃ z : ℚ, 1 < z ∧ 2 * area z * (c : ℚ)^2 = a

def H2 : Prop :=
  ∃ x y : ℚ, 1 < x ∧ 1 < y ∧
    ∃ a b c : ℕ, 0 < a ∧ a < c^2 ∧ a.Coprime c ∧ Even a ∧ Odd c ∧
      a^2 + b^2 = c^4 ∧ 2 * (area x + area y) * (c : ℚ)^2 = a

theorem main : H1 → H2 → type_of% @OMA.S_mo_269278.main := by
  rintro lift ⟨x,y,hx,hy,a,b,c,ha,hlt,co,ev,od,eq,prod⟩
  obtain ⟨z,hz,h⟩ := lift a b c ha hlt co ev od eq
  have hc : 0 < c := by
    by_contra! h0
    have : c = 0 := by omega
    simp [this] at hlt
  exact ⟨x,y,z,hx,hy,hz,mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    (mul_right_cancel₀ (by positivity : (c : ℚ)^2 ≠ 0) (prod.trans h.symm))⟩

end OMA.R_mo_269278_R1
