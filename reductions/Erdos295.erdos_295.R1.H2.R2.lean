import OMAReductions.R_Erdos295_erdos_295_R1

namespace OMA.R_Erdos295_erdos_295_R1_H2_R2

open Filter

/-- Reduce d/v to lowest terms. Its numerator and denominator together divide v. -/
def H1 : Prop :=
  ∀ d v : ℕ, 0 < d → d < v → d ∣ v^2 →
    ∃ g x y : ℕ, 0 < g ∧ 0 < x ∧ x < y ∧ Nat.Coprime x y ∧
      d = g*x ∧ v = g*y ∧ x*y ∣ v

theorem factorization : H1 := by
  intro d v hd hlt hdiv
  let g := Nat.gcd d v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hd
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left d v
  obtain ⟨y,hy⟩ := Nat.gcd_dvd_right d v
  change d = g*x at hx
  change v = g*y at hy
  have hc : Nat.Coprime x y := by
    have he : g = g * Nat.gcd x y := calc
      g = Nat.gcd d v := rfl
      _ = _ := by rw [hx, hy, Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hg (he.symm.trans (mul_one g).symm)
  rw [hx, hy] at hdiv hlt
  rw [mul_pow, pow_two g, mul_assoc] at hdiv
  have h : x ∣ g * y^2 := Nat.dvd_of_mul_dvd_mul_left hg hdiv
  have h' : x ∣ g := (hc.pow_right 2).dvd_of_dvd_mul_right h
  refine ⟨g,x,y,hg,?_,lt_of_mul_lt_mul_left' hlt,hc,hx,hy,?_⟩
  · by_contra! hz
    simp [show x = 0 by omega] at hx
    omega
  · rw [hy]
    exact mul_dvd_mul h' (dvd_refl y)

/-- For each admissible prefix, exclude multiples of the residual numerator
among sums of coprime factors with product dividing the denominator.
The multiplier k determines the smaller completion denominator v*k/y. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N+m-1
    let t := (Finset.univ.filter fun i => B < a i).card
    N*t^2 ≤ A*(B*(B+t)) →
    let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
    0 < r → ∀ x y k : ℕ, 0 < x → x < y → Nat.Coprime x y →
      x*y ∣ r.den → 0 < k → y*N ≤ r.den*k → (∀ i, y*a i < r.den*k) →
      x+y ≠ r.num.natAbs*k

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R1.H2 := by
  intro factor exclude A
  filter_upwards [exclude A] with N h
  intro m a mono low mass B t bound
  intro r
  intro u
  intro v
  intro hr d hd hlt hdiv hu hn ha
  obtain ⟨g,x,y,hg,hx,hxy,hc,dx,vy,hprod⟩ := factor d v hd hlt hdiv
  have hp : 0 < u := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne'
  have hcg : Nat.Coprime u g := Nat.Coprime.of_dvd_right ⟨y,vy⟩ r.reduced
  have he : v+d = g*(x+y) := by rw [vy, dx, mul_add, add_comm]
  change u ∣ v+d at hu
  rw [he] at hu
  obtain ⟨k,hk⟩ := hcg.dvd_of_dvd_mul_left hu
  have hkpos : 0 < k := by
    by_contra! hz
    simp [show k = 0 by omega] at hk
    omega
  have eq : v+d = u*(g*k) := by rw [he,hk]; ring
  refine h m a mono low mass bound hr x y k hx hxy hc hprod hkpos ?_ ?_ hk
  · change u*N ≤ v+d at hn
    rw [eq] at hn
    rw [show r.den*k = y*(g*k) from by change v*k = _; rw [vy]; ring]
    exact Nat.mul_le_mul_left y (Nat.le_of_mul_le_mul_left hn hp)
  · intro i
    specialize ha i
    change u*a i < v+d at ha
    rw [eq] at ha
    rw [show r.den*k = y*(g*k) from by change v*k = _; rw [vy]; ring]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left' ha) (by omega)

end OMA.R_Erdos295_erdos_295_R1_H2_R2
