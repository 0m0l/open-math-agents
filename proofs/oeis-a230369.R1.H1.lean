import OMAReductions.R_oeis_a230369_R1

private theorem leftBound {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} (c : IsCoprime x y) (u : ¬ IsUnit x) (h : x ≠ 0)
    {r s t v : ℕ} (e : x^r*y^s=x^t*y^v) : t ≤ r := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt.le
  have pos : 0 < k := by omega
  rw [hk,pow_add,mul_assoc] at e
  have eq := mul_left_cancel₀ (pow_ne_zero r h) e
  have dv : x ∣ y^s := eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow (dvd_refl x) pos.ne') _
  exact u (c.pow_right.isUnit_of_dvd dv)

theorem OMA.solution : OMA.R_oeis_a230369_R1.H1 := by
  intro x y c ux uy hx hy i j hi hj r s t v e
  have cp : IsCoprime (x^i) (y^j) := c.pow
  have u := mt (isUnit_pow_iff hi.ne').mp ux
  have w := mt (isUnit_pow_iff hj.ne').mp uy
  have nx := pow_ne_zero i hx
  have ny := pow_ne_zero j hy
  constructor
  · exact le_antisymm (leftBound cp u nx e.symm) (leftBound cp u nx e)
  rw [mul_comm,mul_comm ((x^i)^t)] at e
  exact le_antisymm (leftBound cp.symm w ny e.symm) (leftBound cp.symm w ny e)
