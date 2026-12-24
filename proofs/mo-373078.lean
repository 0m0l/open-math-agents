import OMAStatements.S_mo_373078
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.S_mo_373078

lemma single_ne_aux (m n : ℕ) (h : m ≠ n) :
    (Finsupp.single (0 : Fin 2) m) ≠ Finsupp.single (0 : Fin 2) n := by
  intro h'
  exact h (by simpa using congrArg (fun z => z 0) h')

lemma coeff_sq_aux {A : Type} [CommRing A] (c : A) :
    coeff (Finsupp.single (0 : Fin 2) 2)
      ((X 0 + X 0 + C c * X 0 * X 0 : MvPolynomial (Fin 2) A)) = c := by
  have : (X 0 + X 0 + C c * X 0 * X 0 : MvPolynomial (Fin 2) A) =
      monomial (Finsupp.single 0 1) 2 + monomial (Finsupp.single 0 2) c := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_ofNat]
    ring
  rw [this, coeff_add, coeff_monomial, coeff_monomial]
  simp [single_ne_aux 1 2 (by norm_num)]

lemma coeff_g_aux {A : Type} [CommRing A] (a b : A) :
    coeff (Finsupp.single (0 : Fin 2) 2)
      ((X 0 + X 0 + C a * X 0 * X 0) + C b * (X 0 + X 0 + C a * X 0 * X 0) ^ 2 :
        MvPolynomial (Fin 2) A) = a + 4 * b := by
  have : ((X 0 + X 0 + C a * X 0 * X 0) + C b * (X 0 + X 0 + C a * X 0 * X 0) ^ 2 :
        MvPolynomial (Fin 2) A) =
      monomial (Finsupp.single 0 1) 2 + monomial (Finsupp.single 0 2) (a + 4 * b) +
      monomial (Finsupp.single 0 3) (4 * a * b) + monomial (Finsupp.single 0 4) (b * a ^ 2) := by
    simp only [← C_mul_X_pow_eq_monomial, map_ofNat, map_add, map_mul, map_pow]
    ring
  rw [this]
  simp [coeff_monomial, single_ne_aux 1 2 (by norm_num), single_ne_aux 3 2 (by norm_num),
    single_ne_aux 4 2 (by norm_num)]

lemma coeff_rhs_aux {A : Type} [CommRing A] (b t : A) :
    coeff (Finsupp.single (0 : Fin 2) 2)
      ((X 0 + C b * X 0 ^ 2) + (X 0 + C b * X 0 ^ 2) + C t * (X 0 + C b * X 0 ^ 2) *
        (X 0 + C b * X 0 ^ 2) : MvPolynomial (Fin 2) A) = 2 * b + t := by
  have : ((X 0 + C b * X 0 ^ 2) + (X 0 + C b * X 0 ^ 2) + C t * (X 0 + C b * X 0 ^ 2) *
        (X 0 + C b * X 0 ^ 2) : MvPolynomial (Fin 2) A) =
      monomial (Finsupp.single 0 1) 2 + monomial (Finsupp.single 0 2) (2 * b + t) +
      monomial (Finsupp.single 0 3) (2 * t * b) + monomial (Finsupp.single 0 4) (t * b ^ 2) := by
    simp only [← C_mul_X_pow_eq_monomial, map_ofNat, map_add, map_mul, map_pow]
    ring
  rw [this]
  simp [coeff_monomial, single_ne_aux 1 2 (by norm_num), single_ne_aux 3 2 (by norm_num),
    single_ne_aux 4 2 (by norm_num)]

lemma v1_two : v1 2 = lawCoeff 2 (0, 0) := by
  have h1 : nSeries 2 2 1 = X 0 := by
    simp [nSeries, law]
  have h2 : nSeries 2 2 2 = X 0 + X 0 + C (lawCoeff 2 (0, 0)) * X 0 * X 0 := by
    rw [nSeries, h1]
    simp [law]
  rw [v1, h2]
  exact coeff_sq_aux (A := Lazard 2) (lawCoeff 2 (0, 0))


lemma coord_two {A : Type} [Semiring A] (b : ℕ → A) (x : A) :
    coord 2 b x = x + b 0 * x ^ 2 := by
  simp [coord]

lemma law_two {A : Type} [Semiring A] (a : ℕ × ℕ → A) (x y : A) :
    law 2 a x y = x + y + a (0, 0) * x * y := by
  simp [law]

/-- The ring map from the 2-local integers to the rationals. -/
noncomputable def toQLoc : LocalInt 2 →+* ℚ :=
  IsLocalization.lift (M := denominators 2) (g := Int.castRingHom ℚ) (by
    rintro ⟨n, hn⟩
    simp only [Int.coe_castRingHom, isUnit_iff_ne_zero, ne_eq, Int.cast_eq_zero]
    rintro rfl
    simp only [denominators, Submonoid.mem_comap] at hn
    rw [IsUnit.mem_submonoid_iff] at hn
    exact not_isUnit_zero hn)

/-- Values of the generators. -/
def valsQ : Option ℕ → ℚ
  | none => 2
  | some 0 => 1
  | some (_ + 1) => 0

/-- The ring map from the target to the rationals. -/
noncomputable def toQ : Target 2 →+* ℚ :=
  IsLocalization.Away.lift (bottVar 2) (g := eval₂Hom toQLoc valsQ) (by
    simp [bottVar, valsQ])

lemma toQ_bott : toQ (bott 2) = 2 := by
  simp only [toQ, bott, IsLocalization.Away.lift]
  erw [IsLocalization.lift_eq]
  simp [bottVar, valsQ]

lemma toQ_coord : toQ (coordCoeff 2 0) = 1 := by
  simp [toQ, coordCoeff, IsLocalization.Away.lift, IsLocalization.lift_eq, valsQ]

theorem counter : ¬ (∀ p : ℕ, p.Prime →
    ∃ f : LocalLazard p →+* Target p,
      ClassifiesTransport p (fun r => f (intoLocalLazard p r)) ∧
      f.FaithfullyFlat) := by
  intro H
  obtain ⟨f, hT, -⟩ := H 2 Nat.prime_two
  have hdeg : (Finsupp.single (0 : Fin 2) 2).degree ≤ 2 := by simp
  have h := hT 2 (X 0) (X 0) (Finsupp.single (0 : Fin 2) 2) hdeg (by simp) (by simp)
  simp only [coord_two, law_two] at h
  have h' := h
  rw [coeff_g_aux, coeff_rhs_aux] at h'
  have hu : IsUnit (f (intoLocalLazard 2 (lawCoeff 2 (0, 0)))) := by
    apply IsUnit.map
    rw [← v1_two]
    exact IsLocalization.Away.algebraMap_isUnit (v1 2)
  have hu2 := hu.map toQ
  have h3 := congrArg toQ h'
  simp only [map_add, map_mul, map_ofNat, toQ_bott, toQ_coord] at h3
  have h4 : toQ (f (intoLocalLazard 2 (lawCoeff 2 (0, 0)))) = 0 := by linarith
  rw [h4] at hu2
  exact not_isUnit_zero hu2

end OMA.S_mo_373078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373078.main) := OMA.S_mo_373078.counter
