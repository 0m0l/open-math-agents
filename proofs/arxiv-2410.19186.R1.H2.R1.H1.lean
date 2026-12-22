import OMAReductions.R_arxiv_2410_19186_R1_H2_R1

/-!
A rational primitive with reduced denominator Q has Q dividing the
denominator D of its derivative. We show this by differentiating multiples
of Q with auxiliary factors coprime to the part missing from D. Comparison
of the highest possible coefficients then gives the numerator bound.
-/
-- Credit: @manolosake

open Polynomial

private lemma coprimeOfUnitGcd {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hu : IsUnit (gcd P Q)) : IsCoprime P Q := by
  apply isCoprime_of_dvd P Q (fun h => hQ h.2)
  intro z hz _ hp hq
  exact hz (isUnit_of_dvd_unit (dvd_gcd hp hq) hu)

/-- If S divides Q and is coprime to U, the relation Q ∣ U Q' forces S
to be a unit. Descend on the degree of F with Q ∣ b F and b coprime to S. -/
private lemma unitOfStableFactor (S Q U : ℂ[X]) (hs : S ∣ Q)
    (hU : IsCoprime S U) (h : Q ∣ U * derivative Q)
    (F b : ℂ[X]) (hf : F ≠ 0) (hb : IsCoprime S b) (hd : Q ∣ b * F) :
    IsUnit S := by
  by_cases hdeg : F.natDegree = 0
  · have hu : IsUnit F := isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hf, hdeg]; rfl)
    exact isUnit_of_dvd_unit (hb.dvd_of_dvd_mul_left (hs.trans hd)) hu
  have stable : Q ∣ U * derivative (b * F) := by
    obtain ⟨R, hR⟩ := hd
    rw [hR, derivative_mul, mul_add, ← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (dvd_mul_right Q _) _)
  have step : Q ∣ (b * (U * b)) * derivative F := by
    have e : (b * (U * b)) * derivative F =
        b * (U * derivative (b * F)) - (U * derivative b) * (b * F) := by
      rw [derivative_mul]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right stable _) (dvd_mul_of_dvd_right hd _)
  exact unitOfStableFactor S Q U hs hU h (derivative F) (b * (U * b))
    (mt derivative_eq_zero.mp hdeg) (hb.mul_right (hU.mul_right hb)) step
termination_by F.natDegree
decreasing_by exact natDegree_derivative_lt hdeg

private lemma denominatorDvd (P Q N D : ℂ[X]) (hq : Q ≠ 0) (hpq : IsCoprime P Q)
    (h : N * Q ^ 2 = (derivative P * Q - P * derivative Q) * D) : Q ∣ D := by
  obtain ⟨S, T, hs, ht, hu⟩ := extract_gcd Q D
  let g := gcd Q D
  have hg : g ≠ 0 := fun he => hq (hs.trans (by change g * S = 0; rw [he, zero_mul]))
  have hS : S ≠ 0 := fun he => hq (hs.trans (by rw [he, mul_zero]))
  have cop := (coprimeOfUnitGcd hS (by rw [gcd_comm]; exact hu) : IsCoprime T S).symm
  have eq : N * Q * S = (derivative P * Q - P * derivative Q) * T := by
    apply mul_left_cancel₀ hg
    calc
      g * (N * Q * S) = N * Q * (g * S) := by ring
      _ = N * Q ^ 2 := by rw [show g * S = Q from hs.symm]; ring
      _ = _ := h
      _ = g * ((derivative P * Q - P * derivative Q) * T) := by
        rw [show D = g * T from ht]; ring
  have hsQ : S ∣ Q := ⟨g, hs.trans (mul_comm _ _)⟩
  have hd : Q ∣ T * P * derivative Q := by
    refine ⟨derivative P * T - N * S, ?_⟩
    linear_combination eq
  have hunit := unitOfStableFactor S Q (T * P) hsQ
    (cop.mul_right (hpq.symm.of_isCoprime_of_dvd_left hsQ)) hd Q 1 hq
    isCoprime_one_right (by simp)
  exact hs.symm ▸ (show g * S ∣ D from ht.symm ▸ mul_dvd_mul_left g hunit.dvd)

private lemma eulerDegree (F : ℂ[X]) : (X * derivative F).natDegree ≤ F.natDegree := by
  by_cases h : derivative F = 0
  · simp [h]
  rw [natDegree_X_mul h]
  exact natDegree_derivative_lt (mt derivative_eq_zero.mpr h)

private lemma eulerCoeff (F : ℂ[X]) :
    (X * derivative F).coeff F.natDegree = F.leadingCoeff * (F.natDegree : ℂ) := by
  rw [← coeff_natDegree]
  cases F.natDegree with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- At degree deg A + deg D the Euler derivatives contribute the difference
of the two degrees, multiplied by the leading coefficients. -/
private lemma degreeBound (A N D : ℂ[X]) (hD : D ≠ 0)
    (h : derivative A * D - A * derivative D = N * D) :
    A.natDegree ≤ max D.natDegree (N.natDegree + 1) := by
  by_contra! hlt
  obtain ⟨hd, hn⟩ := max_lt_iff.mp hlt
  have hA : A ≠ 0 := fun hz => by simp [hz] at hd
  have he : X * derivative A * D - A * (X * derivative D) = X * N * D := by
    linear_combination X * h
  have hs : (X * N * D).natDegree < A.natDegree + D.natDegree := by
    have h1 : (X * N).natDegree ≤ 1 + N.natDegree :=
      natDegree_mul_le.trans (by rw [natDegree_X])
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hc := congrArg (fun F : ℂ[X] => F.coeff (A.natDegree + D.natDegree)) he
  rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le (eulerDegree A) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (eulerDegree D), eulerCoeff, eulerCoeff,
    coeff_natDegree, coeff_natDegree, coeff_eq_zero_of_natDegree_lt hs] at hc
  have hne : (A.natDegree : ℂ) ≠ (D.natDegree : ℂ) := by exact_mod_cast hd.ne'
  apply (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hA)
    (leadingCoeff_ne_zero.mpr hD)) (sub_ne_zero.mpr hne))
  linear_combination hc

private lemma scaleWronskian (g P Q : ℂ[X]) :
    derivative (g * P) * (g * Q) - g * P * derivative (g * Q) =
    g ^ 2 * (derivative P * Q - P * derivative Q) := by
  rw [derivative_mul, derivative_mul]; ring

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1_H2_R1.H1 := by
  intro f P Q hQ h
  have eq : f.num * Q ^ 2 = (derivative P * Q - P * derivative Q) * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (pow_ne_zero 2 hQ)).mpr
      ((eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ))).mpr h.symm)
  obtain ⟨p, q, hp, hq, hu⟩ := extract_gcd P Q
  let g := gcd P Q
  have hprod : g * q ≠ 0 := by rw [show g * q = Q from hq.symm]; exact hQ
  have hg : g ≠ 0 := left_ne_zero_of_mul hprod
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hprod
  have red : f.num * q ^ 2 = (derivative p * q - p * derivative q) * f.denom := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    calc
      g ^ 2 * (f.num * q ^ 2) = f.num * (g * q) ^ 2 := by ring
      _ = (derivative (g * p) * (g * q) - g * p * derivative (g * q)) * f.denom := by
        rw [show g * q = Q from hq.symm, show g * p = P from hp.symm]; exact eq
      _ = _ := by rw [scaleWronskian, mul_assoc]
  obtain ⟨r, hr⟩ := denominatorDvd p q f.num f.denom hq0 (coprimeOfUnitGcd hq0 hu) red
  have goal : derivative (r * p) * f.denom - r * p * derivative f.denom =
      f.num * f.denom := by
    rw [hr, mul_comm q r, scaleWronskian]
    rw [hr] at red
    apply mul_right_cancel₀ hq0
    linear_combination -r * red
  exact ⟨r * p, degreeBound _ _ _ f.denom_ne_zero goal, goal⟩
