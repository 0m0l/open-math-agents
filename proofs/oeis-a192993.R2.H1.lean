import OMAReductions.R_oeis_a192993_R2

/- For the quadratic-form step of reduction #151665 of Zhuorui He's
A192993 conjecture, factor the difference of the two scaled norm equations. -/

private theorem obstruction {N a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < N)
    (h : N ∣ a*b) (par : a % 2 = b % 2) :
    ¬ N.Prime ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → N ≠ 2*p := by
  have na : ¬ N ∣ a := fun d => by have := Nat.le_of_dvd ha d; omega
  have nb : ¬ N ∣ b := fun d => by have := Nat.le_of_dvd (by omega : 0 < b) d; omega
  refine ⟨fun hp => (hp.dvd_mul.mp h).elim na nb, ?_⟩
  intro p hp hp2 eq
  subst N
  have ht : 2 ∣ a*b := dvd_trans (dvd_mul_right 2 p) h
  have he := Nat.prime_two.dvd_mul.mp ht
  have ea : 2 ∣ a := by omega
  have eb : 2 ∣ b := by omega
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hd : p ∣ a*b := dvd_trans (dvd_mul_left p 2) h
  rcases hp.dvd_mul.mp hd with d | d
  · exact na (cop.mul_dvd_of_dvd_of_dvd ea d)
  · exact nb (cop.mul_dvd_of_dvd_of_dvd eb d)

theorem OMA.solution : OMA.R_oeis_a192993_R2.H1 := by
  intro N D u v x y hD hu hv hx hy hxy h1 h2 hs1 hs2
  have hvu : v < u := by
    by_contra! bad
    have hle : D*u^2 ≤ D*v^2 := by gcongr
    have hlt : x^2 < y^2 := by gcongr
    omega
  have hprod : x*v < y*u := by gcongr
  have hbound : y*u + x*v < N := by
    zify at *
    by_cases h : (D:ℤ) = 1
    · rw [h] at h1 h2 hs2
      have hxv : (x:ℤ) < v := by nlinarith
      have hsq := sq_pos_of_pos (sub_pos.mpr hxv)
      nlinarith [sq_nonneg ((y:ℤ)-u)]
    · have hd' : (0:ℤ) < (D-1)*(u^2+v^2) :=
        mul_pos (by omega) (by positivity)
      nlinarith [sq_nonneg ((x:ℤ)-v), sq_nonneg ((y:ℤ)-u)]
  apply obstruction (a := y*u-x*v) (b := y*u+x*v) (by omega) (by omega) hbound
  · refine ⟨u^2-v^2, ?_⟩
    have hs : v^2 ≤ u^2 := by gcongr
    zify [hprod.le, hs] at h1 h2 ⊢
    linear_combination (u:ℤ)^2 * h2 - (v:ℤ)^2 * h1
  · omega
