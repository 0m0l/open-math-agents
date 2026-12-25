import OMAReductions.R_Erdos242_erdos_242_R2

/-!
Every input has a prime factor above 3. H1 is the elementary prime case
outside 1 modulo 24. For p congruent to 3 modulo 4 take x = (p+1)/4
and split 1/(px) into two consecutive-product fractions. For p congruent
to 2 modulo 3 take x = (p+1)/3 and denominators p and px. For p congruent
to 5 modulo 8 take x = (p+3)/4 and denominators px/2 and px.

H2 is a finite divisor problem for each remaining prime. With a = 4x-p
and b = px, factor b² as d e in the residue class -b modulo a.
The bound 2x < p ensures that even the smaller recovered denominator
exceeds x. The strict factor ordering rules out equal denominators.
-/

namespace OMA.R_Erdos242_erdos_242_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p % 24 ≠ 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 24 = 1 →
    ∃ x d e : ℕ, p < 4*x ∧ 2*x < p ∧ d < e ∧ d*e = (p*x)^2 ∧
      (4*x-p) ∣ (p*x+d) ∧ (4*x-p) ∣ (p*x+e)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2.H2 := by
  intro h1 h2 n hn hr
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hp3 : 3 < p := by
    have := hp.two_le
    by_contra! h
    have hm := Nat.mod_eq_zero_of_dvd hd
    interval_cases p <;> omega
  have rep : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
    by_cases hc : p % 24 = 1
    · obtain ⟨x,d,e,hx,hu,hde,hprod,⟨y,hy⟩,⟨z,hz⟩⟩ := h2 p hp hc
      let a := 4*x-p
      have ha : a + p = 4*x := by unfold a; omega
      have hap : 0 < a := by omega
      have hxp : 0 < x := by omega
      change p*x+d = a*y at hy
      change p*x+e = a*z at hz
      have hxy : x < y := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
        rw [← hy]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show a < p by omega) hxp)
          (Nat.le_add_right _ _)
      have hyz : y < z := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
        rw [← hy, ← hz]
        omega
      have heq : a*(y*z) = p*x*(y+z) := by
        apply Nat.eq_of_mul_eq_mul_left hap
        calc
          a*(a*(y*z)) = (a*y)*(a*z) := by ring
          _ = (p*x+d)*(p*x+e) := by rw [hy,hz]
          _ = p*x*(p*x+d+(p*x+e)) := by nlinarith only [hprod]
          _ = a*(p*x*(y+z)) := by rw [hy,hz]; ring
      have hid : 4*x*y*z = p*y*z + p*x*z + p*x*y := by
        rw [← ha]
        calc
          (a+p)*y*z = a*(y*z) + p*y*z := by ring
          _ = _ := by rw [heq]; ring
      refine ⟨x,y,z,hxp,hxy,hyz,?_⟩
      have hq : (4:ℚ)*x*y*z = (p:ℚ)*y*z + p*x*z + p*x*y := by exact_mod_cast hid
      have hyp : 0 < y := by omega
      have hzp : 0 < z := by omega
      have hpp := hp.pos
      field_simp
      linarith only [hq]
    · exact h1 p hp hp3 hc
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := rep
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk; omega)
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk0,Nat.mul_lt_mul_of_pos_right hy hk0,
    Nat.mul_lt_mul_of_pos_right hz hk0,?_⟩
  rw [hk]
  push_cast
  simp only [← div_div, he, add_div]

end OMA.R_Erdos242_erdos_242_R2_H2_R1
