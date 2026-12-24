import OMAReductions.R_mo_269278_R1

/- The two coprime factors of the square b^2 give the sum and
difference of the legs. Inverting the circle parametrization then
recovers a slope strictly above one. -/

open OMA.S_mo_269278

private theorem splitSquares (a b c : ℕ) (hlt : a < c^2) (co : a.Coprime c)
    (ev : Even a) (od : Odd c) (eq : a^2 + b^2 = c^4) :
    ∃ u v : ℕ, c^2 = u^2 + a ∧ c^2 + a = v^2 := by
  have cop : (c^2-a).Coprime (c^2+a) := by
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have d : p ∣ 2*c^2 := by
      rw [show 2*c^2 = c^2-a+(c^2+a) by omega]
      exact dvd_add h₁ h₂
    rcases hp.dvd_mul.mp d with ht | hc
    · have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
      subst p
      obtain ⟨m,hm⟩ := (show Odd (c^2) from od.pow)
      obtain ⟨j,hj⟩ := ev
      omega
    · have pc := hp.dvd_of_dvd_pow hc
      have pa : p ∣ a := (Nat.dvd_add_right hc).mp h₂
      exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pa pc)
  have prod : (c^2-a)*(c^2+a) = b^2 := by
    have h : c^2-a+a = c^2 := Nat.sub_add_cancel hlt.le
    have he : (c^2-a)*(c^2+a) + a^2 = c^4 := by
      calc
        _ = (c^2-a+a)*c^2 := by nlinarith [congrArg (fun x : ℕ => x*a) h]
        _ = c^4 := by rw [h]; ring
    omega
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [gcd_eq_nat_gcd, cop.gcd_eq_one]; exact isUnit_one) prod
  rw [mul_comm] at prod
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [gcd_eq_nat_gcd, cop.symm.gcd_eq_one]; exact isUnit_one) prod
  exact ⟨u,v,by omega,hv⟩

private theorem recover (u v c a : ℚ) (hc : 0 < c) (hu : 0 ≤ u) (hv : u < v)
    (h₁ : c^2 = u^2 + a) (h₂ : c^2 + a = v^2) :
    ∃ z : ℚ, 1 < z ∧ 2 * area z * c^2 = a := by
  let r := v+u
  let s := v-u
  have hs : 0 < s := sub_pos.mpr hv
  have h : r^2+s^2 = 4*c^2 := by dsimp [r,s]; linarith
  have ht : r*s = 2*a := by dsimp [r,s]; linarith
  let z := (2*c+r)/s
  have hz : 1 < z := by
    apply (lt_div_iff₀ hs).mpr
    dsimp [r,s]
    linarith
  have hz0 : 0 < z := by linarith
  have hplus : z^2+1 = 4*c*z/s := by
    dsimp [z]
    field_simp
    linarith
  have hminus : z^2-1 = 2*r*z/s := by
    dsimp [z]
    field_simp
    linarith
  refine ⟨z,hz,?_⟩
  rw [area,hminus,hplus]
  field_simp
  nlinarith

theorem OMA.solution : OMA.R_mo_269278_R1.H1 := by
  intro a b c ha hlt co ev od eq
  obtain ⟨u,v,h₁,h₂⟩ := splitSquares a b c hlt co ev od eq
  have hc : 0 < c := by by_contra! h; simp [show c = 0 by omega] at hlt
  have huv : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  exact recover u v c a (by positivity) (by positivity) (by exact_mod_cast huv)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)
