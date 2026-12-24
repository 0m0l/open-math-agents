import OMAReductions.R_mo_435208_R1_H1_R1

-- Reduction mo-435208.R1.H1.R1.H1.R1 of step mo-435208.R1.H1.R1.H1
-- Credit: @connoranderson

/-!
# A criterion for cubic Wieferich primes from a single inverse table modulo p

Use the odd residues j below p. Write r for the least inverse of j modulo p
and h = ⌊j*r/p⌋. The exceptional primes are exactly those for which the sum
of the r is a multiple of p and its quotient agrees with the sum of r*h
modulo p. All inverse lookups in the remaining finiteness question use p.
-/

namespace OMA.R_mo_435208_R1_H1_R1_H1_R1

open Finset

/-- Exact natural-number product identity. -/
def H1 : Prop :=
  ∀ m : ℕ, (∏ i ∈ range m, (2*m+1 + (2*i+1))) =
    2^(2*m) * ∏ i ∈ range m, (2*i+1)

/-- The odd half of the reciprocal squares vanishes after multiplication by p². -/
def H2 : Prop :=
  ∀ m p : ℕ, p.Prime → 5 ≤ p → p = 2*m+1 →
    (p : ZMod (p^3))^2 * (∑ i ∈ range m, ((↑(2*i+1) : ZMod (p^3))⁻¹)^2) = 0

/-- A simultaneous pair of carry and moment conditions using only inverses modulo p. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ≤ p ∧
    let r := fun i : ℕ => ((↑(2*i+1) : ZMod p)⁻¹).val
    let S := ∑ i ∈ range (p/2), r i
    let T := ∑ i ∈ range (p/2), r i * ((2*i+1)*r i / p)
    p ∣ S ∧ S / p ≡ T [MOD p]}.Finite

/-- Expansion through the quadratic term, without denominators. -/
theorem quadratic {R : Type*} [CommRing R] (x : R) (hx : x^3 = 0)
    (f : ℕ → R) (m : ℕ) :
    2 * ∏ i ∈ range m, (1 + x*f i) =
      2 + 2*x*(∑ i ∈ range m, f i) +
        x^2 * ((∑ i ∈ range m, f i)^2 - ∑ i ∈ range m, (f i)^2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,← mul_assoc,ih,sum_range_succ,sum_range_succ]
    linear_combination (f n * ((∑ i ∈ range n, f i)^2 - ∑ i ∈ range n, (f i)^2)) * hx

theorem collapse {R : Type*} [CommRing R] (x : R) (hx : x^3 = 0)
    (u : IsUnit (2 : R)) (f : ℕ → R) (m : ℕ)
    (ht : x^2 * (∑ i ∈ range m, (f i)^2) = 0) :
    (∏ i ∈ range m, (1 + x*f i)) = 1 ↔ x*(∑ i ∈ range m, f i) = 0 := by
  let y := x*(∑ i ∈ range m, f i)
  have h : 2 * (∏ i ∈ range m, (1 + x*f i)) = 2 + 2*y + y^2 := by
    unfold y
    linear_combination quadratic x hx f m - ht
  have hy : y^3 = 0 := by unfold y; rw [mul_pow,hx,zero_mul]
  change _ ↔ y = 0
  constructor
  · intro he
    rw [he,mul_one] at h
    have h2 : y^2 = 0 := by
      apply u.mul_left_cancel
      linear_combination -y * h - hy
    apply u.mul_left_cancel
    linear_combination -h - h2
  · intro he
    apply u.mul_left_cancel
    simpa [he] using h

theorem unit_cube (p j : ℕ) (hp : p.Prime) (hj : 0 < j) (hle : j < p) :
    IsUnit (j : ZMod (p^3)) := by
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hle)).symm).pow_right 3)

theorem product_mod (h : H1) (p m : ℕ) (hp : p.Prime) (he : p = 2*m+1) :
    (∏ i ∈ range m, (1 + (p : ZMod (p^3)) * (↑(2*i+1) : ZMod (p^3))⁻¹)) =
      (2 : ZMod (p^3))^(p-1) := by
  let f (i : ℕ) := (↑(2*i+1) : ZMod (p^3))
  have hu (i : ℕ) (hi : i ∈ range m) : IsUnit (f i) := by
    rw [mem_range] at hi
    exact unit_cube p _ hp (by omega) (by omega)
  have hw : IsUnit (∏ i ∈ range m, f i) := IsUnit.prod_iff.mpr hu
  apply hw.mul_right_cancel
  rw [← prod_mul_distrib]
  calc
    _ = ∏ i ∈ range m, ((p : ZMod (p^3)) + f i) := by
      apply prod_congr rfl
      intro i hi
      change (1 + (p : ZMod (p^3)) * (f i)⁻¹) * f i = _
      rw [add_mul,one_mul,mul_assoc,mul_comm _ (f i),ZMod.mul_inv_of_unit _ (hu i hi),
        mul_one,add_comm]
    _ = _ := by
      have hh := congrArg (fun k : ℕ => (k : ZMod (p^3))) (h m)
      simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_pow] at hh
      rw [show p-1 = 2*m by omega]
      simp only [f,← Nat.cast_add,show ∀ i : ℕ, p + (2*i+1) = 2*m+1 + (2*i+1) by
        intro i;omega]
      simpa only [Nat.cast_ofNat] using hh

/-- One Newton step gives the next digit of the inverse without a lookup modulo p². -/
theorem lift_digit (p j : ℕ) (hp : p.Prime) (hj : 0 < j) (hle : j < p) :
    let r := ((j : ZMod p)⁻¹).val
    (p : ZMod (p^3)) * (j : ZMod (p^3))⁻¹ =
      p * (r : ZMod (p^3)) - (p : ZMod (p^3))^2 * ↑(r * (j*r/p)) := by
  intro r
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hu : IsUnit (j : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hle)).symm
  have hmod : j*r % p = 1 := by
    have zz : ((j*r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_one,Nat.cast_mul]
      unfold r
      rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ hu]
    simpa [Nat.mod_eq_of_lt hp.one_lt] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp zz
  have hnat : j*r = 1 + p*(j*r/p) := by rw [← hmod, Nat.mod_add_div]
  have e : (j : ZMod (p^3)) * r = 1 + p * (↑(j*r/p) : ZMod (p^3)) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      congrArg (fun t : ℕ => (t : ZMod (p^3))) hnat
  have nil : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow,CharP.cast_eq_zero]
  have hunit := unit_cube p j hp hj hle
  apply hunit.mul_left_cancel
  rw [mul_left_comm _ (p : ZMod (p^3)),ZMod.mul_inv_of_unit _ hunit,Nat.cast_mul]
  linear_combination ((p : ZMod (p^3))^2 * ↑(j*r/p) - p) * e + (↑(j*r/p) : ZMod (p^3))^2 * nil

theorem divide_carry (p S T : ℕ) (hp : 0 < p) :
    (p : ZMod (p^3)) * S - (p : ZMod (p^3))^2 * T = 0 ↔
    p ∣ S ∧ S / p ≡ T [MOD p] := by
  have h : (p : ZMod (p^3)) * S - (p : ZMod (p^3))^2 * T = 0 ↔
      p*S ≡ p*(p*T) [MOD p*(p*p)] := by
    rw [sub_eq_zero,show p*(p*p) = p^3 by ring,← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [sq,mul_assoc]
  rw [h,Nat.ModEq.mul_left_cancel_iff' hp.ne']
  constructor
  · intro e
    have d : p ∣ S := Nat.modEq_zero_iff_dvd.mp
      ((e.of_dvd (dvd_mul_right p p)).trans (dvd_mul_right p T).modEq_zero_nat)
    refine ⟨d, Nat.ModEq.mul_left_cancel' hp.ne' ?_⟩
    rwa [Nat.mul_div_cancel' d]
  · rintro ⟨d,e⟩
    simpa only [Nat.mul_div_cancel' d] using e.mul_left' p

/-- The two carry tests together characterize the cubic Wieferich congruence. -/
theorem criterion (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let r := fun i : ℕ => ((↑(2*i+1) : ZMod p)⁻¹).val
    let S := ∑ i ∈ range (p/2), r i
    let T := ∑ i ∈ range (p/2), r i * ((2*i+1)*r i / p)
    p^3 ∣ 2^(p-1)-1 ↔ p ∣ S ∧ S/p ≡ T [MOD p] := by
  intro r S T
  have he : p = 2*(p/2)+1 := by
    have := hp.eq_two_or_odd
    omega
  have u : IsUnit (2 : ZMod (p^3)) := by
    simpa only [Nat.cast_ofNat] using unit_cube p 2 hp (by decide) (by omega)
  have nil : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow,CharP.cast_eq_zero]
  have expand :
      (p : ZMod (p^3)) * (∑ i ∈ range (p/2), ((↑(2*i+1) : ZMod (p^3))⁻¹)) =
      (p : ZMod (p^3)) * S - (p : ZMod (p^3))^2 * T := by
    unfold S T
    rw [Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    exact lift_digit p (2*i+1) hp (by omega) (by omega)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_eq_zero,← product_mod h₁ p (p/2) hp he,
    collapse _ nil u _ _ (h₂ _ _ hp h5 he),expand,divide_carry _ _ _ hp.pos]

theorem main : H1 → H2 → H3 → OMA.R_mo_435208_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃
  apply ((Set.finite_Iio 5).union h₃).subset
  rintro p ⟨hp,h⟩
  rcases lt_or_ge p 5 with h5|h5
  · exact Or.inl h5
  · exact Or.inr ⟨hp,h5,(criterion h₁ h₂ p hp h5).mp h⟩

end OMA.R_mo_435208_R1_H1_R1_H1_R1
