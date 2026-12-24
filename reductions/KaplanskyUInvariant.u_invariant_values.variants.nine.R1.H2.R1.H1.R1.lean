import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1
import Mathlib

/-! The isotropic ten-form case and the explicit-chart anisotropic case.
The nonsquare-radicand argument is from the merged reduction R2 (#111384). -/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1

/-- Preservation on the chart of an isotropic ten-form. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
    ∀ (b : Fin 10 → K), (∀ j, b j ≠ 0) →
    (∃ y : Fin 10 → K, y ≠ 0 ∧ (∑ j, b j * y j ^ 2) = 0) →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L), AlgebraicIndependent K t →
    (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
      algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 →
    IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
    ∀ x : Fin 9 → L, (∑ i, algebraMap K L (a i) * x i ^ 2) = 0 → x = 0

/-- Preservation in the explicit anisotropic chart of reduction R2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ x : Fin 9 → Q, (∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2) = 0 → x = 0

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1

namespace KaplanskyNineLocalRadicand

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq


end KaplanskyNineLocalRadicand

/- Detecting isotropy of a diagonal form over an affine quadric chart. -/

namespace KaplanskyNineBinarySubform

/-- An anisotropic diagonal form becomes isotropic over an extension obtained by
adjoining a square root precisely when it has orthogonal vectors whose values
have ratio the negative of the radicand. This formulation also works for the
quadratic algebra before its field structure is installed. -/
theorem isotropy_over_quadratic_iff {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (δ : F) (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    (∃ z : I → QuadraticAlgebra F δ 0, z ≠ 0 ∧
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = 0) ↔
      ∃ x y : I → F, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  classical
  have hreal (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re =
        (∑ i, a i * (z i).re ^ 2) + δ * (∑ i, a i * (z i).im ^ 2) := by
    change QuadraticAlgebra.reₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  have himag (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im =
        2 * (∑ i, a i * (z i).re * (z i).im) := by
    change QuadraticAlgebra.imₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  constructor
  · rintro ⟨z, hz, hzero⟩
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    have hr : (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0 := by
      rw [← hreal z, hzero, QuadraticAlgebra.re_zero]
    have hi : 2 * (∑ i, a i * x i * y i) = 0 := by
      rw [← himag z, hzero, QuadraticAlgebra.im_zero]
    have hy : y ≠ 0 := by
      intro hy
      have hx : x = 0 := ha x (by simpa [hy] using hr)
      apply hz
      funext i
      apply QuadraticAlgebra.ext
      · exact congrFun hx i
      · exact congrFun hy i
    exact ⟨x, y, hy, by linear_combination hr, (mul_eq_zero.mp hi).resolve_left (NeZero.ne 2)⟩
  · rintro ⟨x, y, hy, hr, hi⟩
    let z : I → QuadraticAlgebra F δ 0 := fun i => ⟨x i, y i⟩
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      exact congrArg QuadraticAlgebra.im (congrFun hz i)
    · apply QuadraticAlgebra.ext
      · rw [hreal]
        change (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0
        linear_combination hr
      · rw [himag]
        change 2 * (∑ i, a i * x i * y i) = 0
        rw [hi, mul_zero]

/-- For integral coefficients and radicand, a common denominator turns an
orthogonal pair over the fraction field into an orthogonal pair over the ring. -/
theorem orthogonalPair_fractionRing_iff {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I] (δ : R) (a : I → R) :
    (∃ x y : I → F, y ≠ 0 ∧
      (∑ i, algebraMap R F (a i) * x i ^ 2) =
        -(algebraMap R F δ) * (∑ i, algebraMap R F (a i) * y i ^ 2) ∧
      (∑ i, algebraMap R F (a i) * x i * y i) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  let f := algebraMap R F
  have hfinj := IsFractionRing.injective R F
  constructor
  · rintro ⟨x, y, hy, heq, horth⟩
    let vec := Sum.elim x y
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors R) vec
    have hdnz : f (d : R) ≠ 0 := by
      exact (map_ne_zero_iff f hfinj).2 (nonZeroDivisors.ne_zero d.2)
    have hx (i : I) : ∃ w : R, f w = f (d : R) * x i := by
      simpa only [vec, Sum.elim_inl, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inl i) from hd (Sum.inl i))
    have hy' (i : I) : ∃ w : R, f w = f (d : R) * y i := by
      simpa only [vec, Sum.elim_inr, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inr i) from hd (Sum.inr i))
    choose X hX using hx
    choose Y hY using hy'
    have hscale (u v : I → F) :
        (∑ i, f (a i) * (f (d : R) * u i) * (f (d : R) * v i)) =
          f (d : R) ^ 2 * (∑ i, f (a i) * u i * v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · intro hzero
      apply hy
      funext i
      have hi := hY i
      rw [congrFun hzero i, Pi.zero_apply, map_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hdnz
    · apply hfinj
      change f (∑ i, a i * X i ^ 2) = f (-δ * ∑ i, a i * Y i ^ 2)
      simp only [map_sum, map_mul, map_neg, map_pow, hX, hY]
      have hs (u : I → F) :
          (∑ i, f (a i) * (f (d : R) * u i) ^ 2) =
            f (d : R) ^ 2 * (∑ i, f (a i) * u i ^ 2) := by
        simpa only [pow_two, mul_assoc] using hscale u u
      rw [hs, hs]
      change (∑ i, f (a i) * x i ^ 2) = -f δ * (∑ i, f (a i) * y i ^ 2) at heq
      rw [heq]
      ring
    · apply hfinj
      change f (∑ i, a i * X i * Y i) = f 0
      simp only [map_sum, map_mul, map_zero, hX, hY, hscale]
      rw [show (∑ i, f (a i) * x i * y i) = 0 from horth, mul_zero]
  · rintro ⟨x, y, hy, heq, horth⟩
    refine ⟨f ∘ x, f ∘ y, ?_, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      apply hfinj
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hz i
    · simpa only [Function.comp_apply, map_sum, map_mul, map_pow, map_neg] using congrArg f heq
    · simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using congrArg f horth

/-- With polynomial coefficients and radicand, the possible isotropic vectors
over a quadratic extension of the fraction field are detected entirely by
two polynomial vector equations. -/
theorem isotropy_over_integral_radicand_iff
    {R F I : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [NeZero (2 : F)] [Fintype I] (δ : R) (a : I → R)
    (ha : ∀ x : I → F, (∑ i, algebraMap R F (a i) * x i ^ 2) = 0 → x = 0) :
    let Q := QuadraticAlgebra F (algebraMap R F δ) 0
    (∃ z : I → Q, z ≠ 0 ∧
      (∑ i, algebraMap F Q (algebraMap R F (a i)) * z i ^ 2) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 :=
  (isotropy_over_quadratic_iff (algebraMap R F δ) (fun i => algebraMap R F (a i)) ha).trans
    (orthogonalPair_fractionRing_iff (F := F) δ a)

open Polynomial
open scoped Polynomial

/-- If the radicand has a nonzero square value at zero, an orthogonal
polynomial witness would specialize to an isotropic vector over the base field. -/
theorem noOrthogonalPair_of_square_at_zero {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : F[X]) (s : F) (hs : s ≠ 0) (hδ : δ.eval 0 = s ^ 2) :
    ¬ ∃ x y : I → F[X], y ≠ 0 ∧
      (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
      (∑ i, C (a i) * x i * y i) = 0 := by
  classical
  let W (n : ℕ) : Prop := ∃ (x y : I → F[X]) (j : I), y j ≠ 0 ∧
    (y j).natDegree = n ∧
    (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
    (∑ i, C (a i) * x i * y i) = 0
  rintro ⟨x, y, hy, hratio, horth⟩
  have hex : ∃ n, W n := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    exact ⟨_, x, y, j, hj, rfl, hratio, horth⟩
  obtain ⟨p, q, j, hj, hdeg, hr, ho⟩ := Nat.find_spec hex
  let f := evalRingHom (0 : F)
  have evratio : (∑ i, a i * f (p i) ^ 2) = -(s ^ 2) * (∑ i, a i * f (q i) ^ 2) := by
    simpa only [map_sum, map_mul, map_pow, map_neg, f, coe_evalRingHom, eval_C, hδ] using
      congrArg f hr
  have evorth : (∑ i, a i * f (p i) * f (q i)) = 0 := by
    simpa only [map_sum, map_mul, map_zero, f, coe_evalRingHom, eval_C] using congrArg f ho
  have iso (t : F) (ht : t ^ 2 = s ^ 2) : (fun i => f (p i) + t * f (q i)) = 0 := by
    apply ha
    calc
      (∑ i, a i * (f (p i) + t * f (q i)) ^ 2) =
          (∑ i, a i * f (p i) ^ 2) + t ^ 2 * (∑ i, a i * f (q i) ^ 2) +
            (2 * t) * (∑ i, a i * f (p i) * f (q i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [evratio, ht, evorth]; ring
  have evzero (i : I) : f (p i) = 0 ∧ f (q i) = 0 := by
    have hplus : f (p i) + s * f (q i) = 0 := congrFun (iso s rfl) i
    have hminus : f (p i) + (-s) * f (q i) = 0 := congrFun (iso (-s) (by ring)) i
    have htwo : (2 : F) * s * f (q i) = 0 := by linear_combination hplus - hminus
    have hq := (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero (NeZero.ne 2) hs)
    exact ⟨by simpa [hq] using hplus, hq⟩
  have dvdP (i : I) : X ∣ p i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).1)
  have dvdQ (i : I) : X ∣ q i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).2)
  choose p' hp' using dvdP
  choose q' hq' using dvdQ
  have hj' : q' j ≠ 0 := by
    intro h
    exact hj (by simp [hq' j, h])
  have hlt : (q' j).natDegree < Nat.find hex := by
    rw [hq' j, natDegree_X_mul hj'] at hdeg
    omega
  apply (Nat.find_min hex hlt)
  have scale (u v : I → F[X]) :
      (∑ i, C (a i) * (X * u i) * (X * v i)) =
        X ^ 2 * (∑ i, C (a i) * u i * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have squareScale (u : I → F[X]) :
      (∑ i, C (a i) * (X * u i) ^ 2) = X ^ 2 * (∑ i, C (a i) * u i ^ 2) := by
    simpa only [pow_two, mul_assoc] using scale u u
  have hX : (X : F[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨p', q', j, hj', rfl, ?_, ?_⟩
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', squareScale] at hr
    rwa [mul_left_comm (X ^ 2)]
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', scale] at ho
    simpa only [mul_zero] using ho

/-- Restrict to a line through the specialization point and a point where a
nonzero witness coordinate remains nonzero. -/
theorem noOrthogonalPair_of_square_at_point {F I J : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    ¬ ∃ x y : I → MvPolynomial J F, y ≠ 0 ∧
      (∑ i, MvPolynomial.C (a i) * x i ^ 2) =
        -δ * (∑ i, MvPolynomial.C (a i) * y i ^ 2) ∧
      (∑ i, MvPolynomial.C (a i) * x i * y i) = 0 := by
  rintro ⟨x, y, hy, hratio, horth⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨other, hother⟩ : ∃ other : J → F, MvPolynomial.eval other (y j) ≠ 0 := by
    by_contra! h
    exact hj (MvPolynomial.funext fun u => by simpa using h u)
  let line (k : J) : F[X] := C (point k) + C (other k - point k) * X
  let g : MvPolynomial J F →ₐ[F] F[X] := MvPolynomial.aeval line
  have ev0 (p : MvPolynomial J F) : (g p).eval 0 = MvPolynomial.eval point p := by
    change ((Polynomial.aeval (0 : F)).comp g) p = _
    rw [show (Polynomial.aeval (0 : F)).comp g = MvPolynomial.aeval point by
      ext k
      simp [g, line]]
    rfl
  have ev1 (p : MvPolynomial J F) : (g p).eval 1 = MvPolynomial.eval other p := by
    change ((Polynomial.aeval (1 : F)).comp g) p = _
    rw [show (Polynomial.aeval (1 : F)).comp g = MvPolynomial.aeval other by
      ext k
      simp [g, line]]
    rfl
  have hc (c : F) : g (MvPolynomial.C c) = C c := by simp [g]
  apply noOrthogonalPair_of_square_at_zero a ha (g δ) s hs ((ev0 δ).trans hδ)
  refine ⟨g ∘ x, g ∘ y, ?_, ?_, ?_⟩
  · intro hzero
    apply hother
    rw [← ev1]
    have h := congrFun hzero j
    change g (y j) = 0 at h
    rw [h, eval_zero]
  · simpa only [map_sum, map_mul, map_pow, map_neg, hc, Function.comp_apply] using
      congrArg g hratio
  · simpa only [map_sum, map_mul, map_zero, hc, Function.comp_apply] using congrArg g horth

/-- Anisotropy over an infinite field persists in a multivariate
rational function field. -/
theorem anisotropic_fractionRing_mvPolynomial {F I J E : Type*}
    [Field F] [Infinite F] [Fintype I] [Field E] [Algebra (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (x : I → E) (hx : (∑ i, algebraMap (MvPolynomial J F) E (MvPolynomial.C (a i)) *
      x i ^ 2) = 0) : x = 0 := by
  classical
  let R := MvPolynomial J F
  let f := algebraMap R E
  let D := nonZeroDivisors R
  let d := IsLocalization.commonDenom D Finset.univ x
  let y (i : I) := IsLocalization.integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : f (d : R) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2)
  have hy (i : I) : f (y i) = f (d : R) * x i := by
    simpa only [y, d, D, f, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hp : (∑ i, MvPolynomial.C (a i) * y i ^ 2) = 0 := by
    apply IsFractionRing.injective R E
    change f (∑ i, MvPolynomial.C (a i) * y i ^ 2) = f 0
    simp only [map_sum, map_mul, map_pow, map_zero, hy]
    calc
      (∑ i, f (MvPolynomial.C (a i)) * (f (d : R) * x i) ^ 2) =
          f (d : R) ^ 2 * (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) = 0 from hx, mul_zero]
  have heval (point : J → F) : (fun i => MvPolynomial.eval point (y i)) = 0 := by
    apply ha
    simpa only [map_sum, map_mul, map_pow, map_zero, MvPolynomial.eval_C] using congrArg (MvPolynomial.eval point) hp
  funext i
  have hi : y i = 0 := MvPolynomial.funext fun point => by
    simpa only [Pi.zero_apply, map_zero] using congrFun (heval point) i
  have hm := hy i
  rw [hi, map_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hd

/-- The quadric chart cannot make a diagonal form isotropic if the radicand
takes a nonzero square value at a base-field point. -/
theorem anisotropic_chart_of_square_at_point {F I J E : Type*}
    [Field F] [NeZero (2 : F)] [Infinite F] [Fintype I] [Field E] [NeZero (2 : E)]
    [Algebra (MvPolynomial J F) E] [IsFractionRing (MvPolynomial J F) E]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    let R := MvPolynomial J F
    let Q := QuadraticAlgebra E (algebraMap R E δ) 0
    ∀ z : I → Q,
      (∑ i, algebraMap E Q (algebraMap R E (MvPolynomial.C (a i))) * z i ^ 2) = 0 →
        z = 0 := by
  dsimp only
  intro z hz
  by_contra hne
  have hbase := anisotropic_fractionRing_mvPolynomial (J := J) (E := E) a ha
  exact noOrthogonalPair_of_square_at_point a ha δ point s hs hδ
    ((isotropy_over_integral_radicand_iff δ (fun i => MvPolynomial.C (a i)) hbase).mp
      ⟨z, hne, hz⟩)

/-- Over an infinite field a nondegenerate isotropic diagonal form has an
isotropic vector with all coordinates nonzero. Reflect an initial isotropic
vector in a vector chosen outside the finitely many polynomial zero sets. -/
theorem exists_isotropic_all_coordinates {F I : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] [Nontrivial I]
    (b : I → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : I → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∑ i, b i * x i ^ 2) = 0 := by
  classical
  obtain ⟨x, hx, hq⟩ := hiso
  let q (v : I → F) := ∑ i, b i * v i ^ 2
  let B (v : I → F) := ∑ i, b i * x i * v i
  let qP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i) * MvPolynomial.X i ^ 2
  let BP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i * x i) * MvPolynomial.X i
  let P (i : I) := MvPolynomial.C (x i) * qP - 2 * BP * MvPolynomial.X i
  have eqQ (v : I → F) : MvPolynomial.eval v qP = q v := by simp [qP, q]
  have eqB (v : I → F) : MvPolynomial.eval v BP = B v := by simp [BP, B]
  have eqP (v : I → F) (i : I) :
      MvPolynomial.eval v (P i) = x i * q v - 2 * B v * v i := by
    simp [P, eqQ, eqB]
  have qsingle (j : I) : q (Pi.single j 1) = b j := by
    simp [q, Pi.single_apply, apply_ite]
  have bsingle (j : I) : B (Pi.single j 1) = b j * x j := by
    simp [B, Pi.single_apply, mul_ite]
  have hqP : qP ≠ 0 := by
    intro he
    obtain ⟨j⟩ := (inferInstance : Nonempty I)
    have hn := eqQ (Pi.single j 1)
    rw [he, map_zero, qsingle] at hn
    exact hb j hn.symm
  have hP (i : I) : P i ≠ 0 := by
    by_cases hxi : x i = 0
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      have hji : j ≠ i := by rintro rfl; exact hj hxi
      let v : I → F := Pi.single j 1 + Pi.single i 1
      have hvi : v i = 1 := by simp [v, hji.symm]
      have hBv : B v = b j * x j := by
        have hadd : B v = B (Pi.single j 1) + B (Pi.single i 1) := by
          simp [v, B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, bsingle, bsingle, hxi, mul_zero, add_zero]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hxi, zero_mul, hBv, hvi, mul_one, zero_sub] at hp
      exact (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2) (mul_ne_zero (hb j) hj))) hp.symm
    · obtain ⟨j, hji⟩ := exists_ne i
      let v : I → F := Pi.single j 1
      have hvi : v i = 0 := by simp [v, hji.symm]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hvi, mul_zero, sub_zero, qsingle j] at hp
      exact (mul_ne_zero hxi (hb j)) hp.symm
  let avoid : MvPolynomial I F := qP * ∏ i, P i
  have hAvoid : avoid ≠ 0 := mul_ne_zero hqP (Finset.prod_ne_zero_iff.mpr fun i _ => hP i)
  obtain ⟨v, hv⟩ : ∃ v : I → F, MvPolynomial.eval v avoid ≠ 0 := by
    by_contra! h
    exact hAvoid (MvPolynomial.funext fun u => by simpa using h u)
  simp only [avoid, map_mul, map_prod, eqQ, eqP] at hv
  have hqv : q v ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hvP (i : I) : x i * q v - 2 * B v * v i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2 i (Finset.mem_univ i)
  let c := 2 * B v / q v
  have hc : c * q v = 2 * B v := div_mul_cancel₀ _ hqv
  let w (i : I) := x i - c * v i
  refine ⟨w, ?_, ?_⟩
  · intro i h
    have hm : w i * q v = x i * q v - 2 * B v * v i := by
      dsimp only [w]
      rw [sub_mul]
      congr 1
      linear_combination v i * hc
    exact hvP i (by simpa [h] using hm.symm)
  · calc
      (∑ i, b i * w i ^ 2) = q x + c ^ 2 * q v - (2 * c) * B v := by
        simp only [w, q, B, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        change q x = 0 at hq
        rw [hq]
        linear_combination c * hc

/-- An isotropic ten-form over an infinite base field supplies a nonzero
square specialization of the radicand in its standard affine chart. -/
theorem tenForm_nonzero_square_specialization {F : Type*} [Field F] [Infinite F]
    [NeZero (2 : F)] (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let δ : MvPolynomial (Fin 8) F := MvPolynomial.C (-((b 9)⁻¹)) *
      (MvPolynomial.C (b 8) +
        ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
    ∃ point : Fin 8 → F, ∃ s : F, s ≠ 0 ∧ MvPolynomial.eval point δ = s ^ 2 := by
  obtain ⟨x, hn, h⟩ := exists_isotropic_all_coordinates b hb hiso
  let point (i : Fin 8) := x i.castSucc.castSucc / x 8
  let s := x 9 / x 8
  refine ⟨point, s, div_ne_zero (hn 9) (hn 8), ?_⟩
  have hnormalized :
      (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) + b 8 + b 9 * s ^ 2 = 0 := by
    let y (i : Fin 10) := x i / x 8
    have hy : (∑ i, b i * y i ^ 2) = 0 := by
      simp only [y, div_pow, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hy
    have h8 : y 8 = 1 := div_self (hn 8)
    have hy' : (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) +
        b 8 * y 8 ^ 2 + b 9 * y 9 ^ 2 = 0 := hy
    simpa only [h8, one_pow, mul_one] using hy'
  simp only [map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp [hb 9]
  linear_combination -hnormalized

/-- Over an infinite base field, the affine chart of an isotropic ten-form
preserves anisotropy of every diagonal form over the base field. -/
theorem anisotropic_tenForm_chart_of_isotropic {F I : Type*} [Field F]
    [Infinite F] [NeZero (2 : F)] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : I → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  dsimp only
  let R := MvPolynomial (Fin 8) F
  let E := FractionRing R
  let d : R := MvPolynomial.C (-((b 9)⁻¹)) *
    (MvPolynomial.C (b 8) +
      ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
  have hd : algebraMap R E d = -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2) := by
    have hC (x : F) : algebraMap R E (MvPolynomial.C x) = algebraMap F E x := by
      rw [IsScalarTower.algebraMap_apply F R E]
      rfl
    simp only [d, map_mul, map_add, map_sum, map_pow, hC, map_neg, map_inv₀]
  have : NeZero (2 : E) := ⟨by
    have h := (algebraMap F E).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h⟩
  obtain ⟨point, s, hs, hpoint⟩ := tenForm_nonzero_square_specialization b hb hiso
  have hchart := anisotropic_chart_of_square_at_point (E := E) a ha d point s hs hpoint
  have toChart (u v : E) (he : u = v)
      (hh : ∀ x : I → QuadraticAlgebra E u 0,
        (∑ i, algebraMap F (QuadraticAlgebra E u 0) (a i) * x i ^ 2) = 0 → x = 0) :
      ∀ x : I → QuadraticAlgebra E v 0,
        (∑ i, algebraMap F (QuadraticAlgebra E v 0) (a i) * x i ^ 2) = 0 → x = 0 := by
    subst v
    exact hh
  apply toChart _ _ hd
  exact hchart

end KaplanskyNineBinarySubform
namespace KaplanskyNineFiniteField

open MvPolynomial

/-- A diagonal quadratic form in more than two variables is isotropic over
a finite field, by the unary Chevalley–Warning theorem. -/
theorem infinite_of_anisotropic {F ι : Type*} [Field F] [Fintype ι]
    (hι : 2 < Fintype.card ι) (a : ι → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) : Infinite F := by
  classical
  by_contra! hn
  let := Fintype.ofFinite F
  let : CharP F (ringChar F) := ringChar.charP F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let f : ι → MvPolynomial ι F := fun i => C (a i) * X i ^ 2
  have hdeg (s : Finset ι) : (∑ i ∈ s, f i).totalDegree ≤ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (totalDegree_add _ _).trans (max_le ?_ ih)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
  let P : MvPolynomial ι F := ∑ i, f i
  have heval (x : ι → F) : eval x P = ∑ i, a i * x i ^ 2 := by
    simp [P, f, map_sum]
  have hdiv := char_dvd_card_solutions (ringChar F)
    (f := P) ((hdeg Finset.univ).trans_lt hι)
  let : Unique { x : ι → F // eval x P = 0 } :=
    { default := ⟨0, by rw [heval]; simp⟩
      uniq := fun x => Subtype.ext (ha x (by simpa only [heval] using x.property)) }
  rw [Fintype.card_unique] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

/-- The already isotropic ten-form chart preserves the anisotropy of a nine-form
over any base field of characteristic different from two. -/
theorem anisotropic_tenForm_chart_of_isotropic {F : Type*} [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F) (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : Fin 9 → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  let : Infinite F := infinite_of_anisotropic (by simp) a ha
  exact KaplanskyNineBinarySubform.anisotropic_tenForm_chart_of_isotropic a ha b hb hiso

end KaplanskyNineFiniteField
/- Affine chart comparison for the quadric preservation steps of Izhboldin's theorem. -/

namespace KaplanskyNineQuadricChart

/-- Identify a field generated by an algebraically independent tuple and a
quadratic root with the corresponding quadratic extension of a rational
function field. The field instance is available when the radicand is nonsquare. -/
theorem chartEquiv {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (t : ι → L) (ht : AlgebraicIndependent K t) (z : L)
    (δ : FractionRing (MvPolynomial ι K))
    (hz : z * z = IsFractionRing.liftAlgHom ht δ)
    (hgen : IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤)
    [Fact (∀ r : FractionRing (MvPolynomial ι K), r ^ 2 ≠ δ + 0 * r)] :
    Nonempty (QuadraticAlgebra (FractionRing (MvPolynomial ι K)) δ 0 ≃ₐ[K] L) := by
  refine ⟨?_⟩
  let R := MvPolynomial ι K
  let F := FractionRing R
  let Q := QuadraticAlgebra F δ 0
  let g : F →ₐ[K] L := IsFractionRing.liftAlgHom ht
  letI : Algebra F L := g.toRingHom.toAlgebra
  letI : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have hroot : z * z = δ • (1 : L) + (0 : F) • z := by
    rw [Algebra.smul_def, mul_one, zero_smul, add_zero]
    exact hz
  let f : Q →ₐ[K] L := (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L).restrictScalars K
  have ht_map (i : ι) :
      f (algebraMap F Q (algebraMap R F (MvPolynomial.X i))) = t i := by
    change (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L)
      (algebraMap F Q (algebraMap R F (MvPolynomial.X i))) = t i
    rw [AlgHom.commutes]
    change g (algebraMap R F (MvPolynomial.X i)) = t i
    exact (IsFractionRing.lift_algebraMap ht _).trans (MvPolynomial.aeval_X t i)
  have hz_map : f QuadraticAlgebra.omega = z := by
    change (QuadraticAlgebra.lift ⟨z, hroot⟩ : Q →ₐ[F] L) QuadraticAlgebra.omega = z
    simp [QuadraticAlgebra.lift, QuadraticAlgebra.omega]
  have htop : ⊤ ≤ f.fieldRange := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | rfl)
    · exact ⟨_, ht_map i⟩
    · exact ⟨_, hz_map⟩
  exact AlgEquiv.ofBijective f ⟨f.injective, fun w => htop (IntermediateField.mem_top : w ∈ ⊤)⟩

private theorem anisotropic_of_equiv {K E L ι : Type*} [Field K] [CommRing E] [CommRing L]
    [Algebra K E] [Algebra K L] [Fintype ι] (e : E ≃ₐ[K] L) (a : ι → K)
    (h : ∀ x : ι → E, (∑ i, algebraMap K E (a i) * x i ^ 2) = 0 → x = 0)
    (x : ι → L) (hx : (∑ i, algebraMap K L (a i) * x i ^ 2) = 0) : x = 0 := by
  have hs : (∑ i, algebraMap K E (a i) * (e.symm (x i)) ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, AlgEquiv.commutes, map_zero] using congrArg e.symm hx
  funext i
  have hi := congrFun (h _ hs) i
  simpa using congrArg e hi

/-- Anisotropy of a diagonal form transports across a base-field algebra equivalence. -/
theorem anisotropic_iff {K E L ι : Type*} [Field K] [CommRing E] [CommRing L]
    [Algebra K E] [Algebra K L] [Fintype ι] (e : E ≃ₐ[K] L) (a : ι → K) :
    (∀ x : ι → E, (∑ i, algebraMap K E (a i) * x i ^ 2) = 0 → x = 0) ↔
    (∀ x : ι → L, (∑ i, algebraMap K L (a i) * x i ^ 2) = 0 → x = 0) :=
  ⟨anisotropic_of_equiv e a, anisotropic_of_equiv e.symm a⟩

/-- A Pfister-neighbor witness over an equivalent field can be pulled back
by applying the inverse field map to its coefficients and linear map. -/
theorem noPfisterNeighbor_of_equiv {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] (e : E ≃ₐ[K] L) (a : Fin 9 → K)
    (h : ∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x : Fin 9 → E,
          (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, algebraMap K E (a i) * x i ^ 2) :
    ∀ (c : L), c ≠ 0 → ∀ (u : Fin 4 → L), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → L) →ₗ[L] ((Fin 4 → Bool) → L)),
        ¬ ∀ x : Fin 9 → L,
          (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, algebraMap K L (a i) * x i ^ 2 := by
  intro c hc u hu T hT
  let liftVector (x : Fin 9 → E) : Fin 9 → L := fun i => e (x i)
  let pull : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E) :=
    { toFun := fun x s => e.symm (T (liftVector x) s)
      map_add' := by
        intro x y
        have he : liftVector (x + y) = liftVector x + liftVector y := by
          ext i
          simp [liftVector]
        ext s
        simp [he, map_add, Pi.add_apply]
      map_smul' := by
        intro r x
        have he : liftVector (r • x) = e r • liftVector x := by
          ext i
          simp [liftVector, Pi.smul_apply, smul_eq_mul]
        ext s
        simp [he, Pi.smul_apply, smul_eq_mul] }
  have hc' : e.symm c ≠ 0 := by simpa using hc
  have hu' (j : Fin 4) : e.symm (u j) ≠ 0 := by simpa using hu j
  apply h (e.symm c) hc' (fun j => e.symm (u j)) hu' pull
  intro x
  apply e.injective
  have hcoeff (s : Fin 4 → Bool) (j : Fin 4) :
      e (if s j then e.symm (u j) else 1) = if s j then u j else 1 := by
    split <;> simp
  simpa only [map_sum, map_prod, map_mul, map_pow, AlgEquiv.commutes,
    hcoeff, AlgEquiv.apply_symm_apply, pull, LinearMap.coe_mk, AddHom.coe_mk, liftVector] using
    hT (liftVector x)

private theorem swapLast_apply_cast (i : Fin 8) :
    Equiv.swap (8 : Fin 10) 9 i.castSucc.castSucc = i.castSucc.castSucc := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have he := congrArg Fin.val h
    simp at he
    exact (Nat.ne_of_lt i.isLt) he
  · intro h
    have he := congrArg Fin.val h
    simp at he
    exact (Nat.ne_of_lt (i.isLt.trans (by decide : 8 < 9))) he

/-- The chart from the first reduction is the quadratic extension obtained by
solving for coordinate nine and setting coordinate eight to one. -/
theorem tenFormChartEquiv {K L : Type} [Field K] [NeZero (2 : K)]
    [Field L] [Algebra K L] (b : Fin 10 → K) (hb : ∀ i, b i ≠ 0)
    (t : Fin 8 → L) (z : L) (ht : AlgebraicIndependent K t)
    (hz : (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤) :
    let R := MvPolynomial (Fin 8) K
    let F := FractionRing R
    let δ : F := -((algebraMap K F (b 9))⁻¹) *
      (algebraMap K F (b 8) +
        ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
          (algebraMap R F (MvPolynomial.X i)) ^ 2)
    Nonempty (QuadraticAlgebra F δ 0 ≃ₐ[K] L) := by
  dsimp only
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let δ : F := -((algebraMap K F (b 9))⁻¹) *
    (algebraMap K F (b 8) +
      ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
        (algebraMap R F (MvPolynomial.X i)) ^ 2)
  let σ := Equiv.swap (8 : Fin 10) 9
  let b' := b ∘ σ
  have h8 : b' 8 = b 9 := by simp [b', σ]
  have h9 : b' 9 = b 8 := by simp [b', σ]
  have hfirst (i : Fin 8) : b' i.castSucc.castSucc = b i.castSucc.castSucc := by
    exact congrArg b (swapLast_apply_cast i)
  letI : Fact (∀ r : F, r ^ 2 ≠ δ + 0 * r) := ⟨by
    simpa only [δ, h8, h9, hfirst, inv_neg, map_inv₀] using
      (KaplanskyNineLocalRadicand.quadric_radicand_not_sq
        b' (fun j => hb (σ j)))⟩
  let g : F →ₐ[K] L := IsFractionRing.liftAlgHom ht
  have hg (i : Fin 8) : g (algebraMap R F (MvPolynomial.X i)) = t i :=
    (IsFractionRing.lift_algebraMap ht _).trans (MvPolynomial.aeval_X t i)
  have hn : algebraMap K L (b 9) ≠ 0 := by simpa using hb 9
  have hgcoef : g (-((algebraMap K F (b 9))⁻¹)) = -((algebraMap K L (b 9))⁻¹) := by
    rw [map_neg, map_inv₀, g.commutes]
  have hroot : z * z = g δ := by
    simp only [δ, map_mul, hgcoef, AlgHom.commutes, map_add, map_sum, map_pow, hg]
    field_simp
    linear_combination hz
  exact chartEquiv t ht z δ hroot hgen

/-- In the anisotropic ten-form case, R2.H2 implies anisotropy preservation
in the chart used by the first reduction. -/
theorem anisotropyStep
    (preserve : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1.H2)
    (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K)
    (ha : ∀ i, a i ≠ 0)
    (haniso : ∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hpf : ∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2)
    (hcl : ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
    (b : Fin 10 → K) (hb : ∀ i, b i ≠ 0)
    (haniso_b : ∀ y : Fin 10 → K, (∑ i, b i * y i ^ 2) = 0 → y = 0)
    (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L)
    (ht : AlgebraicIndependent K t)
    (hz : (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0)
    (hgen : IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤) :
    ∀ x : Fin 9 → L, (∑ i, algebraMap K L (a i) * x i ^ 2) = 0 → x = 0 := by
  let σ := Equiv.swap (8 : Fin 10) 9
  let b' := b ∘ σ
  have h8 : b' 8 = b 9 := by simp [b', σ]
  have h9 : b' 9 = b 8 := by simp [b', σ]
  have hfirst (i : Fin 8) : b' i.castSucc.castSucc = b i.castSucc.castSucc := by
    exact congrArg b (swapLast_apply_cast i)
  have h : ∀ y : Fin 10 → K, (∑ j, b' j * y j ^ 2) = 0 → y = 0 := by
    intro y hy
    have hsum : (∑ j, b j * (y (σ.symm j)) ^ 2) = 0 := by
      rw [← Equiv.sum_comp σ]
      simpa [b'] using hy
    have hzero := haniso_b _ hsum
    funext j
    simpa only [Pi.zero_apply, Equiv.symm_apply_apply] using congrFun hzero (σ j)
  let R := MvPolynomial (Fin 8) K
  let F := FractionRing R
  let δ' : F := - algebraMap K F (b' 8)⁻¹ *
    (algebraMap K F (b' 9) +
      ∑ i : Fin 8, algebraMap K F (b' i.castSucc.castSucc) *
        (algebraMap R F (MvPolynomial.X i)) ^ 2)
  let δ : F := -((algebraMap K F (b 9))⁻¹) *
    (algebraMap K F (b 8) +
      ∑ i : Fin 8, algebraMap K F (b i.castSucc.castSucc) *
        (algebraMap R F (MvPolynomial.X i)) ^ 2)
  have hδ : δ' = δ := by simp only [δ', δ, h8, h9, hfirst, map_inv₀]
  have congrRadicand {u v : F} (huv : u = v) :
      Nonempty (QuadraticAlgebra F u 0 ≃ₐ[K] QuadraticAlgebra F v 0) := by
    subst v
    exact ⟨AlgEquiv.refl⟩
  obtain ⟨e⟩ := congrRadicand hδ
  obtain ⟨eChart⟩ := tenFormChartEquiv b hb t z ht hz hgen
  exact (anisotropic_iff (e.trans eChart) a).mp
    (preserve K a ha haniso hpf hcl b' h)


end KaplanskyNineQuadricChart

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1

open KaplanskyNineQuadricChart

theorem isotropic_case : H1 := by
  intro K _ _ a haniso b hb hiso L _ _ t z ht hz hgen
  obtain ⟨e⟩ := tenFormChartEquiv b hb t z ht hz hgen
  exact (anisotropic_iff e a).mp
    (KaplanskyNineFiniteField.anisotropic_tenForm_chart_of_isotropic a haniso b hb hiso)

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1.H1 := by
  intro isotropic preserve K _ _ _ a ha haniso hpf hcl b hb L _ _ t z ht hz hgen
  by_cases h : ∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0
  · exact anisotropyStep preserve K a ha haniso hpf hcl b hb h L t z ht hz hgen
  · push Not at h
    obtain ⟨y, hy, hne⟩ := h
    exact isotropic K a haniso b hb ⟨y, hne, hy⟩ L t z ht hz hgen

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1
