import OMAReductions.R_oeis_a224529_R1

open PowerSeries

private theorem fresh {p : ℕ} (hp : Nat.Prime p) (F : PowerSeries (ZMod p)) :
    F^p = expand p hp.ne_zero F := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : CharP (PowerSeries (ZMod p)) p := by
    constructor
    intro k
    rw [← ZMod.natCast_eq_zero_iff k p]
    constructor
    · intro e
      simpa using congrArg (constantCoeff (R:=ZMod p)) e
    · intro e
      simpa using congrArg (C (R:=ZMod p)) e
  ext n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    let G := PowerSeries.mk (fun i => coeff (i+1) F)
    have hF : F = X * G + C (constantCoeff F) := eq_X_mul_shift_add_const F
    conv => lhs;rw [hF]
    conv => rhs;rw [hF]
    rw [add_pow_char,mul_pow,← map_pow,ZMod.pow_card,map_add (expand p hp.ne_zero),map_mul (expand p hp.ne_zero),
      expand_X,expand_C,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul']
    by_cases h : p ≤ n
    · rw [if_pos h,if_pos h,ih (n-p) (by have := hp.pos;omega)]
    · simp [h]

private theorem freshInt {p : ℕ} (hp : Nat.Prime p) (F : PowerSeries ℤ) :
    (p : PowerSeries ℤ) ∣ F^p - expand p hp.ne_zero F := by
  let D := F^p - expand p hp.ne_zero F
  have h : PowerSeries.map (Int.castRingHom (ZMod p)) D = 0 := by
    unfold D
    rw [map_sub,map_pow,map_expand,fresh hp,sub_self]
  have dvd (i : ℕ) : (p:ℤ) ∣ coeff i D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e := congrArg (coeff i) h
    simpa [coeff_map] using e
  choose g hg using dvd
  change (p:PowerSeries ℤ) ∣ D
  refine ⟨PowerSeries.mk g,?_⟩
  ext i
  rw [show (p:PowerSeries ℤ) = C (p:ℤ) by simp,coeff_C_mul,coeff_mk,hg]

private theorem up {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    {x y : R} (h : (p:R) ∣ x-y) (r : ℕ) :
    (p:R)^(r+1) ∣ x^(p^r) - y^(p^r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ p r,pow_mul,pow_mul]
    have a := hp.dvd_add_pow_sub_pow_of_dvd (x^(p^r)-y^(p^r)) (y^(p^r))
      (r:=(p:R)^(r+1+1)) (by
        apply dvd_trans _ (pow_dvd_pow_of_dvd ih p)
        rw [← pow_mul]
        exact pow_dvd_pow _ (by have := hp.two_le;nlinarith))
      (by rw [pow_succ' (p:R) (r+1)];exact mul_dvd_mul_left _ ih)
    rwa [sub_add_cancel] at a

private theorem scale {p : ℕ} (hp : Nat.Prime p) (M : PowerSeries ℤ)
    (recM : ∀ i : ℕ, coeff (p*i) M - coeff i M =
      (p:ℤ)^2 * (coeff i M - if p ∣ i then coeff (i/p) M else 0)) (i r : ℕ) (x : ℤ)
    (hx : (p:ℤ)^r ∣ (i:ℤ)*x) :
    (p:ℤ)^(r+1) ∣ (coeff (p*i) M - coeff i M) * x := by
  have nz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction r generalizing i x with
  | zero =>
    rw [recM]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _
  | succ r ih =>
    rw [pow_succ'] at hx
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ((dvd_mul_right _ _).trans hx) with d|d
    · obtain ⟨j,rfl⟩ := Int.natCast_dvd_natCast.mp d
      rw [Nat.cast_mul,mul_assoc,mul_dvd_mul_iff_left nz] at hx
      rw [recM (p*j),if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos,mul_assoc]
      exact (pow_dvd_pow _ (show r+1+1 ≤ 2+(r+1) by omega)).trans
        (by rw [pow_add];exact mul_dvd_mul (dvd_refl _) (ih j x hx))
    · obtain ⟨y,rfl⟩ := d
      rw [mul_left_comm,mul_dvd_mul_iff_left nz] at hx
      rw [pow_succ' (p:ℤ) (r+1),mul_left_comm]
      exact mul_dvd_mul_left _ (ih i y hx)

private theorem derivDiv (B : PowerSeries ℤ) (n k : ℕ) :
    (n:ℤ) ∣ (k:ℤ) * coeff k (B^n) := by
  cases k with
  | zero => simp
  | succ j =>
    rw [mul_comm,Nat.cast_succ,← coeff_derivative,derivative_pow,mul_assoc,
        show (n:PowerSeries ℤ) = C (n:ℤ) by simp,coeff_C_mul]
    exact dvd_mul_right _ _

private theorem anti (B M : PowerSeries ℤ) (p : ℕ) (hp : Nat.Prime p)
    (recM : ∀ i : ℕ, coeff (p*i) M - coeff i M =
      (p:ℤ)^2 * (coeff i M - if p ∣ i then coeff (i/p) M else 0)) (n r : ℕ) (d : p^r ∣ n) :
    (p:ℤ)^(r+1) ∣ coeff (p*n) ((M-expand p hp.ne_zero M)*expand p hp.ne_zero (B^n)) := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hij
  have e : i+j=p*n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  change _ ∣ coeff i _ * coeff j _
  by_cases dj : p ∣ j
  · have di := (Nat.dvd_add_iff_left dj).mpr (e.symm ▸ dvd_mul_right p n)
    obtain ⟨u,rfl⟩ := di
    obtain ⟨v,rfl⟩ := dj
    rw [← mul_add] at e
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos e
    rw [map_sub,coeff_expand_mul,coeff_expand_mul]
    apply scale hp M recM u r
    have dn : (p:ℤ)^r ∣ (n:ℤ) := by exact_mod_cast d
    apply dn.trans
    have a : (u:ℤ) = n - (v:ℤ) := by omega
    rw [a,sub_mul]
    exact dvd_sub (dvd_mul_right _ _) (derivDiv _ _ _)
  · rw [coeff_expand_of_not_dvd _ _ _ dj,mul_zero]
    exact dvd_zero _

private theorem powDiv (B : PowerSeries ℤ) (p : ℕ) (hp : Nat.Prime p)
    (n r : ℕ) (d : p^r ∣ n) :
    (p:PowerSeries ℤ)^(r+1) ∣ B^(p*n) - expand p hp.ne_zero (B^n) := by
  obtain ⟨k,rfl⟩ := d
  rw [pow_mul B p,map_pow,pow_mul (B^p),pow_mul (expand p hp.ne_zero B)]
  exact (up hp (freshInt hp B) r).trans (sub_dvd_pow_sub_pow _ _ _)

theorem OMA.solution : OMA.R_oeis_a224529_R1.H1 := by
  intro B M p hp recM n r d
  have t := anti B M p hp recM n r d
  rw [sub_mul,← map_mul,map_sub,coeff_expand_mul] at t
  have u : (p:ℤ)^(r+1) ∣ coeff (p*n) (M * (B^(p*n) - expand p hp.ne_zero (B^n))) := by
    obtain ⟨W,eq⟩ := dvd_mul_of_dvd_right (powDiv B p hp n r d) M
    rw [eq,show (p:PowerSeries ℤ)^(r+1) = C ((p:ℤ)^(r+1)) by simp,coeff_C_mul]
    exact dvd_mul_right _ _
  rw [mul_sub,map_sub] at u
  simpa only [sub_add_sub_cancel] using dvd_add u t
