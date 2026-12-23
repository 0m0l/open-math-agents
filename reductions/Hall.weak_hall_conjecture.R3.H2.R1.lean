import OMAReductions.R_Hall_weak_hall_conjecture_R3

/-
# Square gaps in the canonical Hall residue

Recover the integer square root candidate from the parity condition. A surviving
pair has small gcd, since its square divides the gap. Among primitive pairs,
exclude all negative square gaps and, for odd x, all positive square gaps.
The remaining estimate is H3.
-/

namespace OMA.R_Hall_weak_hall_conjecture_R3_H2_R1

/-- Gaussian cube bound for a primitive negative square gap. -/
def H1 : Prop :=
  ∀ x y z : ℕ, x.Coprime y → 0 < z → y^2 + z^2 = x^3 → 3*x+1 ≤ 4*z^2

/-- Ordinary cube bound for a primitive positive square gap at odd x. -/
def H2 : Prop :=
  ∀ x y z : ℕ, 0 < x → Odd x → x.Coprime y → 0 < z → y^2 = x^3 + z^2 → 3*x ≤ 2*z

/-- Only the remaining small-gcd nonsquare or exceptional pairs need a uniform bound. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ t r : ℤ, 1 ≤ t → 0 ≤ r → r ≤ 2*t → t^2 < 8*r^3 →
      let k := (3*r^2) / (4*t)
      let a := (3*r^2) % (4*t)
      let D : ℤ := r^3 + 2*k^2 - (2*t^2+3*r)*a
      0 < k → 0 < a → k % 2 = (t*r) % 2 → D ≠ 0 → |D| < t →
      ∀ x y : ℕ, (x:ℤ) = t^2+r → 2*(y:ℤ) = 2*t^3+3*t*r+k →
      8*(x.gcd y : ℤ)^2 < t →
      (x.Coprime y → ∀ z : ℕ, 0 < z → y^2 + z^2 ≠ x^3) →
      (x.Coprime y → Odd x → ∀ z : ℕ, 0 < z → y^2 ≠ x^3 + z^2) →
      8*C*((t^2+r : ℤ) : ℝ)^(2⁻¹-ε) < ((|D| : ℤ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Hall_weak_hall_conjecture_R3.H2 := by
  intro hneg hpos hrest ε hε
  obtain ⟨C,hC,h⟩ := hrest ε hε
  refine ⟨C,hC,?_⟩
  intro t r ht hr hr' hw k a D hk ha hp hD hs
  have ht2 : t ≤ t^2 := by nlinarith
  let x := (t^2+r).toNat
  have hx : (x:ℤ) = t^2+r := Int.toNat_of_nonneg (by omega)
  have htx : t ≤ (x:ℤ) := by omega
  let u := 2*t^3+3*t*r+k
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u % 2 = 0 := by
    rw [show u = 2*t^3 + 3*(t*r) + k by unfold u; ring]
    omega
  let y := (u/2).toNat
  have hy : 2*(y:ℤ) = 2*t^3+3*t*r+k := by
    change 2*((u/2).toNat:ℤ) = u
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ u/2)]
    omega
  have hid : D = 8*((y:ℤ)^2-(x:ℤ)^3) := by
    have hk' : k = 2*(y:ℤ)-2*t^3-3*t*r := by linarith only [hy]
    have ha' : a = 3*r^2-4*t*k := by
      have he : a+4*t*k = 3*r^2 := Int.emod_add_mul_ediv _ _
      omega
    unfold D
    rw [ha',hk',hx]
    ring
  refine h t r ht hr hr' hw hk ha hp hD hs x y hx hy ?_ ?_ ?_
  · have hgx : (x.gcd y:ℤ) ∣ (x:ℤ) := by exact_mod_cast Nat.gcd_dvd_left x y
    have hgy : (x.gcd y:ℤ) ∣ (y:ℤ) := by exact_mod_cast Nat.gcd_dvd_right x y
    have hd : 8*(x.gcd y:ℤ)^2 ∣ D := by
      rw [hid]
      exact mul_dvd_mul_left _ (dvd_sub (pow_dvd_pow_of_dvd hgy 2)
        ((pow_dvd_pow_of_dvd hgx 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 3))))
    exact lt_of_le_of_lt (Int.le_of_dvd (abs_pos.mpr hD) (by
      rcases le_total 0 D with hp' | hn
      · rwa [abs_of_nonneg hp']
      · rwa [abs_of_nonpos hn, dvd_neg])) hs
  · intro hc z hz he
    have hb : 3*(x:ℤ)+1 ≤ 4*(z:ℤ)^2 := by exact_mod_cast hneg x y z hc hz he
    have he' : (y:ℤ)^2 + (z:ℤ)^2 = (x:ℤ)^3 := by exact_mod_cast he
    rw [hid, ← he', abs_lt] at hs
    omega
  · intro hc ho z hz he
    have hb : 3*(x:ℤ) ≤ 2*(z:ℤ) := by exact_mod_cast hpos x y z (by omega) ho hc hz he
    have hz' : (z:ℤ) ≤ (z:ℤ)^2 := by exact_mod_cast (show z ≤ z^2 by simpa [pow_two] using Nat.le_mul_self z)
    have he' : (y:ℤ)^2 = (x:ℤ)^3 + (z:ℤ)^2 := by exact_mod_cast he
    rw [hid, he', abs_lt] at hs
    omega

end OMA.R_Hall_weak_hall_conjecture_R3_H2_R1
