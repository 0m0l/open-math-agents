import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1

-- For residual numerator r = ax - p, factor (ry - px)(rz - px).
-- The first inequality on the shifted factors ensures x < y.
-- A divisor of p+1 yields the explicit factor pair x, p²x.
def H1 : Prop :=
  ∀ a p r : ℕ, 4 ≤ a → 2 ≤ p → 0 < r → r < p+1 →
    r ∣ p+1 → a ∣ p+r → (
    ∃ x r d e : ℕ, 0 < x ∧ 0 < r ∧ a*x = p+r ∧
      d*e = (p*x)^2 ∧ d < e ∧ r*x < p*x+d ∧
      r ∣ p*x+d ∧ r ∣ p*x+e)

def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ r : ℕ, 0 < r → r < p+1 → r ∣ p+1 → ¬ a ∣ p+r) → (
    ∃ x r d e : ℕ, 0 < x ∧ 0 < r ∧ a*x = p+r ∧
      d*e = (p*x)^2 ∧ d < e ∧ r*x < p*x+d ∧
      r ∣ p*x+d ∧ r ∣ p*x+e)

theorem divisor_case : H1 := by
  intro a p r _ hp hr hlt hd ha
  obtain ⟨x, hx⟩ := ha
  have hx0 : 0 < x := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hx
    omega
  refine ⟨x, r, x, p^2*x, hx0, hr, hx.symm, by ring, ?_, ?_, ?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p^2 by nlinarith) hx0
  · simpa [add_mul] using Nat.mul_lt_mul_of_pos_right hlt hx0
  · rw [show p*x+x = (p+1)*x by ring]
    exact dvd_mul_of_dvd_left hd x
  · rw [show p*x+p^2*x = (p+1)*(p*x) by ring]
    exact dvd_mul_of_dvd_left hd _

private theorem assemble {a p : ℕ} (hp : 0 < p) (h : (
    ∃ x r d e : ℕ, 0 < x ∧ 0 < r ∧ a*x = p+r ∧
      d*e = (p*x)^2 ∧ d < e ∧ r*x < p*x+d ∧
      r ∣ p*x+d ∧ r ∣ p*x+e)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x,r,d,e,hx,hr,ha,hde,hlt,hbound,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  have hxy : x < y := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
    omega
  have hyz : y < z := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
    omega
  refine ⟨x,y,z,hx,hxy,hyz,?_⟩
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have A : (a:ℚ)*x = p+r := by exact_mod_cast ha
  have B : (d:ℚ)*e = ((p:ℚ)*x)^2 := by exact_mod_cast hde
  have C : (p:ℚ)*x+d = r*y := by exact_mod_cast hy
  have D : (p:ℚ)*x+e = r*z := by exact_mod_cast hz
  have E : (r:ℚ)*y*z = p*x*(y+z) := by
    apply mul_left_cancel₀ (show (r:ℚ) ≠ 0 by positivity)
    linear_combination B - (r*z - p*x) * C - d * D
  field_simp
  linear_combination y*z*A + E

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H1 := by
  intro h1 h2 a ha
  obtain ⟨P,hP⟩ := h2 a ha
  refine ⟨P, fun p hp hlarge => assemble hp.pos ?_⟩
  by_cases h : ∃ r : ℕ, 0 < r ∧ r < p+1 ∧ r ∣ p+1 ∧ a ∣ p+r
  · obtain ⟨r,hr,hl,hd,hdiv⟩ := h
    exact h1 a p r ha hp.two_le hr hl hd hdiv
  · exact hP p hp hlarge fun r hr hl hd hdiv => h ⟨r,hr,hl,hd,hdiv⟩

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1
