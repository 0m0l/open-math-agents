import OMAStatements.S_oeis_a025758

namespace OMA.S_oeis_a025758

noncomputable def u (r : ℚ) (n : ℕ) : ℚ := Ring.choose r n * (-25 : ℚ)^n
noncomputable def d (n : ℕ) : ℚ := -64*u (1/5) n+16*u (2/5) n-4*u (3/5) n+u (4/5) n

lemma H_add (r s : ℚ) : H (r+s) = H r * H s := by
  simp only [H, PowerSeries.binomialSeries_add, map_mul]

lemma H_one : H 1 = 1-25*PowerSeries.X := by
  unfold H
  rw [show (1 : ℚ) = (1 : ℕ) by rfl, PowerSeries.binomialSeries_nat]
  simp only [pow_one, map_add, map_one, PowerSeries.rescale_X, map_neg, map_ofNat]
  ring

lemma H_const (r : ℚ) : PowerSeries.constantCoeff (H r) = 1 := by
  simp [H, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma T_pow (n : ℕ) : T^n = H ((n : ℚ)/5) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [pow_succ, ih, T, ← H_add]
    congr 1
    push_cast
    ring

lemma T_five : T^5 = 1-25*PowerSeries.X := by
  rw [T_pow]
  norm_num only [Nat.cast_ofNat, show (5 : ℚ)/5 = 1 by norm_num]
  exact H_one

lemma defining_relation : (4+T)*G = 5 := by
  have hc : PowerSeries.constantCoeff (4+T) ≠ 0 := by
    simp only [map_add, T, H_const, map_ofNat]
    norm_num
  unfold G
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hc, mul_one]

lemma rationalization :
    (PowerSeries.C 205-PowerSeries.C 5*PowerSeries.X)*G =
      PowerSeries.C 256-PowerSeries.C 64*T+PowerSeries.C 16*T^2-PowerSeries.C 4*T^3+T^4 := by
  have hn : (4+T) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    simp only [map_add, T, H_const, map_ofNat, map_zero] at hc
    norm_num at hc
  apply mul_left_cancel₀ (a := 4+T) hn
  have hp : (4+T)*(PowerSeries.C 256-PowerSeries.C 64*T+PowerSeries.C 16*T^2-PowerSeries.C 4*T^3+T^4) =
      5*(PowerSeries.C 205-PowerSeries.C 5*PowerSeries.X) := by
    simp only [map_ofNat]
    calc
      _ = 1024+T^5 := by ring
      _ = _ := by rw [T_five]; ring
  rw [hp]
  calc
    _ = (PowerSeries.C 205-PowerSeries.C 5*PowerSeries.X)*((4+T)*G) := by ring
    _ = _ := by rw [defining_relation]; ring

lemma coeff_H (r : ℚ) (n : ℕ) : PowerSeries.coeff n (H r) = u r n := by
  simp [H, u]
  ring

lemma coefficient_relation (n : ℕ) : 205*a (n+1)-5*a n = d (n+1) := by
  have hc := congrArg (PowerSeries.coeff (n+1)) rationalization
  rw [T_pow 2,T_pow 3,T_pow 4] at hc
  simp only [sub_mul,mul_assoc,map_add,map_sub,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C,Nat.add_one_ne_zero,if_false,T,coeff_H] at hc
  norm_num at hc
  unfold a d
  linear_combination hc

lemma choose_step (r : ℚ) (n : ℕ) :
    ((n : ℚ)+1)*Ring.choose r (n+1) = (r-(n : ℚ))*Ring.choose r n := by
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ (a := (n.factorial : ℚ)) hf
  calc
    (n.factorial : ℚ)*(((n : ℚ)+1)*Ring.choose r (n+1)) =
        ((n+1).factorial : ℚ)*Ring.choose r (n+1) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    _ = (descPochhammer ℤ (n+1)).smeval r := by
      rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
    _ = (descPochhammer ℤ n).smeval r * (r-(n : ℚ)) := by
      rw [descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X,
        show (n : Polynomial ℤ) = Polynomial.C (n : ℤ) by simp,
        Polynomial.smeval_C]
      simp
    _ = (n.factorial : ℚ)*((r-(n : ℚ))*Ring.choose r n) := by
      rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
      ring


lemma u_step (r : ℚ) (n : ℕ) :
    ((n : ℚ)+1)*u r (n+1) = (25*(n : ℚ)-25*r)*u r n := by
  unfold u
  rw [pow_succ]
  linear_combination (-25 : ℚ)^n * (-25) * choose_step r n

lemma u_fourth_shift (r : ℚ)
    (hr : (5*r-1)*(5*r-2)*(5*r-3)*(5*r-4) = 0) (n : ℕ) :
    ((n : ℚ)+4)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+4) +
      (-100*(n : ℚ)-100)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+3) +
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+2) +
      (-62500*(n : ℚ)^3-12500*(n : ℚ))*((n : ℚ)+1)*u r (n+1) +
      625*(5*(n : ℚ)-1)*(5*(n : ℚ)-2)*(5*(n : ℚ)-3)*(5*(n : ℚ)-4)*u r n = 0 := by
  have h0 := u_step r n
  have h1 := u_step r (n+1)
  have h2 := u_step r (n+2)
  have h3 := u_step r (n+3)
  push_cast at h1 h2 h3
  linear_combination
    ((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*h3 +
    ((n : ℚ)+2)*((n : ℚ)+1)*(-75*(n : ℚ)-25-25*r)*h2 +
    ((n : ℚ)+1)*(3750*(n : ℚ)^2+3750*(n : ℚ)+1500+
      (-75*(n : ℚ)-25-25*r)*(25*(n : ℚ)+50-25*r))*h1 +
    (-62500*(n : ℚ)^3-12500*(n : ℚ)+
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500+
        (-75*(n : ℚ)-25-25*r)*(25*(n : ℚ)+50-25*r))*(25*(n : ℚ)+25-25*r))*h0 +
    625*u r n*hr

lemma d_fourth_shift (n : ℕ) :
    ((n : ℚ)+4)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+4) +
      (-100*(n : ℚ)-100)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+3) +
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+2) +
      (-62500*(n : ℚ)^3-12500*(n : ℚ))*((n : ℚ)+1)*d (n+1) +
      625*(5*(n : ℚ)-1)*(5*(n : ℚ)-2)*(5*(n : ℚ)-3)*(5*(n : ℚ)-4)*d n = 0 := by
  have h1 := u_fourth_shift (1/5) (by norm_num) n
  have h2 := u_fourth_shift (2/5) (by norm_num) n
  have h3 := u_fourth_shift (3/5) (by norm_num) n
  have h4 := u_fourth_shift (4/5) (by norm_num) n
  unfold d
  linear_combination -64*h1+16*h2-4*h3+h4

lemma d_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (n : ℚ)*((n : ℚ)-1)*((n : ℚ)-2)*((n : ℚ)-3)*d n +
      (300-100*(n : ℚ))*((n : ℚ)-1)*((n : ℚ)-2)*((n : ℚ)-3)*d (n-1) +
      (3750*(n : ℚ)^2-26250*(n : ℚ)+46500)*((n : ℚ)-2)*((n : ℚ)-3)*d (n-2) +
      (-62500*(n : ℚ)^3+750000*(n : ℚ)^2-3012500*(n : ℚ)+4050000)*((n : ℚ)-3)*d (n-3) +
      625*(5*(n : ℚ)-21)*(5*(n : ℚ)-22)*(5*(n : ℚ)-23)*(5*(n : ℚ)-24)*d (n-4) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4, by omega⟩
  rw [show k+4-1 = k+3 by omega, show k+4-2 = k+2 by omega,
    show k+4-3 = k+1 by omega, show k+4-4 = k by omega]
  push_cast
  convert d_fourth_shift k using 1; ring

theorem solution_lemma : ∀ n : ℕ, 5 ≤ n →
    41*(n : ℚ)*((n : ℚ)-1)*((n : ℚ)-2)*((n : ℚ)-3)*a n -
      3*(1367*(n : ℚ)-4100)*((n : ℚ)-1)*((n : ℚ)-2)*((n : ℚ)-3)*a (n-1) +
      50*((n : ℚ)-2)*((n : ℚ)-3)*(3077*(n : ℚ)^2-21533*(n : ℚ)+38136)*a (n-2) -
      250*((n : ℚ)-3)*(10265*(n : ℚ)^3-123135*(n : ℚ)^2+494446*(n : ℚ)-664572)*a (n-3) +
      1875*(8575*(n : ℚ)^4-154250*(n : ℚ)^3+1039765*(n : ℚ)^2-3112730*(n : ℚ)+3491808)*a (n-4) -
      625*(5*(n : ℚ)-22)*(5*(n : ℚ)-21)*(5*(n : ℚ)-24)*(5*(n : ℚ)-23)*a (n-5) = 0 := by
  intro n hn
  have h0 := coefficient_relation (n-1)
  have h1 := coefficient_relation (n-2)
  have h2 := coefficient_relation (n-3)
  have h3 := coefficient_relation (n-4)
  have h4 := coefficient_relation (n-5)
  rw [show n-1+1 = n by omega] at h0
  rw [show n-2+1 = n-1 by omega] at h1
  rw [show n-3+1 = n-2 by omega] at h2
  rw [show n-4+1 = n-3 by omega] at h3
  rw [show n-5+1 = n-4 by omega] at h4
  have h := d_recurrence n (by omega)
  rw [← h0, ← h1, ← h2, ← h3, ← h4] at h
  linear_combination (1/5 : ℚ)*h

end OMA.S_oeis_a025758


theorem OMA.solution : type_of% @OMA.S_oeis_a025758.main := by
  exact OMA.S_oeis_a025758.solution_lemma
