import OMAStatements.S_mo_365121

namespace JacobiPartitionProof
open OMA.S_mo_365121 Finset PowerSeries

private theorem factor_pair {z w : PS} (h : z*w=1) (v : PS) :
    factor (z+w) (z*v) * factor (z+w) (w*v) =
      (1+v)^2 * quadratic (z+w) v := by
  have a : factor (z+w) (z*v) = (1+v)*(1+z^2*v) := by
    unfold factor
    linear_combination v*h
  have b : factor (z+w) (w*v) = (1+v)*(1+w^2*v) := by
    unfold factor
    linear_combination v*h
  have c : (1+z^2*v)*(1+w^2*v) = quadratic (z+w) v := by
    unfold quadratic
    linear_combination ((z*w+1)*v^2-2*v)*h
  rw [a,b,← c]
  ring

private theorem quadratic_eq {z w : PS} (h : z*w=1) (v : PS) :
    (1+z^2*v)*(1+w^2*v) = quadratic (z+w) v := by
  unfold quadratic
  linear_combination ((z*w+1)*v^2-2*v)*h

private noncomputable def layer (t : PS) (j : ℕ) :=
  ((1+oddPower j)^2*(1+evenPower j)^2) *
    quadratic t (oddPower j) * quadratic t (evenPower j)

private theorem raw_plus (N : ℕ) {z w : PS} (h : z*w=1) :
    raw N (z+w) z w = (2*(1+w^2))*∏ j ∈ range N, layer (z+w) j := by
  have front : factor (z+w) w = 2*(1+w^2) := by
    unfold factor
    linear_combination h
  simp only [raw, front, factor_pair h]
  apply congrArg (fun r : PS => (2*(1+w^2))*r)
  apply Finset.prod_congr rfl
  intro j _
  unfold layer
  ring

private theorem raw_minus (N : ℕ) {z w : PS} (h : z*w=1) :
    raw N (z+w) (-z) (-w)=0 := by
  have front : factor (z+w) (-w)=0 := by
    unfold factor
    linear_combination -h
  simp [raw, front]

private theorem ce (j : ℕ) : constantCoeff (evenPower j) = 0 := by
  simp [evenPower, map_pow, Nat.add_eq_zero_iff]
private theorem co (j : ℕ) : constantCoeff (oddPower j) = 0 := by
  simp [oddPower, map_pow, Nat.add_eq_zero_iff]

private theorem inv_d (j : ℕ) : (1-evenPower j)*(1-evenPower j)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [ce])

private theorem layer_even (j : ℕ) {z w : PS} (h : z*w=1) :
    ((1-evenPower j)*((1+z^2*evenPower j)*(1+w^2*evenPower j))) *
      (common j * quadratic (z+w) (oddPower j)) = layer (z+w) j := by
  rw [quadratic_eq h]
  unfold common layer
  linear_combination ((1+oddPower j)^2*(1+evenPower j)^2*
    quadratic (z+w) (oddPower j)*quadratic (z+w) (evenPower j))*inv_d j

private theorem layer_odd (j : ℕ) {z w : PS} (h : z*w=1) :
    ((1-evenPower j)*((1+z^2*oddPower j)*(1+w^2*oddPower j))) *
      (common j * quadratic (z+w) (evenPower j)) = layer (z+w) j := by
  rw [quadratic_eq h]
  unfold common layer
  linear_combination ((1+oddPower j)^2*(1+evenPower j)^2*
    quadratic (z+w) (oddPower j)*quadratic (z+w) (evenPower j))*inv_d j

private theorem even_sections (N : ℕ) {z w : PS} (h : z*w=1) :
    raw N (z+w) z w + raw N (z+w) (-z) (-w) =
      (2*thetaEven N z w) * ∏ j ∈ range N, common j * quadratic (z+w) (oddPower j) := by
  rw [raw_plus N h, raw_minus N h, add_zero]
  unfold thetaEven
  rw [← mul_assoc, mul_assoc (2*(1+w^2)), ← Finset.prod_mul_distrib]
  simp only [layer_even _ h]

private theorem odd_sections (N : ℕ) {z w : PS} (h : z*w=1) :
    raw N (z+w) z w - raw N (z+w) (-z) (-w) =
      (2*(z+w)*thetaOdd N z w) * ∏ j ∈ range N, common j * quadratic (z+w) (evenPower j) := by
  rw [raw_plus N h, raw_minus N h, sub_zero]
  unfold thetaOdd
  have front : 2*(z+w)*w = 2*(1+w^2) := by linear_combination 2*h
  rw [← mul_assoc, front, mul_assoc (2*(1+w^2)), ← Finset.prod_mul_distrib]
  simp only [layer_odd _ h]

private theorem normalize (a b : PS) (h : constantCoeff a ≠ 0) : a*b*a⁻¹=b := by
  rw [mul_comm a b, mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one]

theorem both (x : ℂ) (hx : x ≠ 0) (ht : x+x⁻¹ ≠ 0) :
    sourceEven x = answer oddPower (x+x⁻¹) ∧ sourceOdd x = answer evenPower (x+x⁻¹) := by
  have h : (C x : PS)*C x⁻¹=1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have hw : (1:ℂ)+(x⁻¹)^2 ≠ 0 := by
    have H : (x+x⁻¹)*x⁻¹ = 1+(x⁻¹)^2 := by rw [add_mul, mul_inv_cancel₀ hx, sq]
    rw [← H]
    exact mul_ne_zero ht (inv_ne_zero hx)
  have hw' : (1:ℂ)+(x^2)⁻¹ ≠ 0 := by simpa using hw
  have two : constantCoeff (2 : PS) = (2 : ℂ) := by
    rw [show (2 : PS) = 1+1 by ring, map_add, map_one]
    norm_num
  constructor
  · ext n
    simp only [sourceEven, answer, coeff_mk, map_add]
    rw [even_sections n h, normalize]
    simp [thetaEven, ce, two, hw', map_prod]
  · ext n
    simp only [sourceOdd, answer, coeff_mk, map_add]
    rw [odd_sections n h, normalize]
    simp [thetaOdd, ce, co, hx, ht, two, map_prod]

end JacobiPartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_365121.main := JacobiPartitionProof.both
