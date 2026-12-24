import OMAStatements.S_mo_229029

open scoped Polynomial BigOperators
open OMA.S_mo_229029

noncomputable section

namespace OMA_mo_229029_Proof

/-! ### Section 1: Basic algebra of `HypRing` -/

section HypRingBasics

variable {R S : Type*} [CommRing R] [CommRing S] {D : R[X]}

lemma HypRing.ext {x y : HypRing R D} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp_all

lemma zero_u : (0 : HypRing R D).u = 0 := rfl
lemma zero_v : (0 : HypRing R D).v = 0 := rfl
lemma one_u : (1 : HypRing R D).u = 1 := rfl
lemma one_v : (1 : HypRing R D).v = 0 := rfl
lemma add_u (x y : HypRing R D) : (x + y).u = x.u + y.u := rfl
lemma add_v (x y : HypRing R D) : (x + y).v = x.v + y.v := rfl
lemma neg_u (x : HypRing R D) : (-x).u = -x.u := rfl
lemma neg_v (x : HypRing R D) : (-x).v = -x.v := rfl
lemma sub_u (x y : HypRing R D) : (x - y).u = x.u - y.u := rfl
lemma sub_v (x y : HypRing R D) : (x - y).v = x.v - y.v := rfl
lemma mul_u (x y : HypRing R D) : (x * y).u = x.u * y.u + D * x.v * y.v := rfl
lemma mul_v (x y : HypRing R D) : (x * y).v = x.u * y.v + x.v * y.u := rfl

lemma natCast_u (n : ℕ) : ((n : HypRing R D)).u = (n : R[X]) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_u, Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_u, ih, one_u, Nat.cast_succ]

lemma natCast_v (n : ℕ) : ((n : HypRing R D)).v = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_v]
  | succ n ih =>
    rw [Nat.cast_succ, add_v, ih, one_v, add_zero]

/-- Embedding `R[X] →+* HypRing R D` sending `p ↦ (p, 0)`. -/
def ofPoly (D : R[X]) : R[X] →+* HypRing R D where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by
    apply HypRing.ext
    · simp [mul_u]
    · simp [mul_v]
  map_zero' := rfl
  map_add' p q := by
    apply HypRing.ext
    · rfl
    · simp [add_v]

/-- Embedding `R →+* HypRing R D` sending `c ↦ (C c, 0)`. -/
def ofConst (D : R[X]) : R →+* HypRing R D :=
  (ofPoly D).comp Polynomial.C

lemma ofPoly_u (p : R[X]) : (ofPoly D p).u = p := rfl
lemma ofPoly_v (p : R[X]) : (ofPoly D p).v = 0 := rfl
lemma ofConst_u (c : R) : (ofConst D c).u = Polynomial.C c := rfl
lemma ofConst_v (c : R) : (ofConst D c).v = 0 := rfl

lemma ofConst_mul_u (c : R) (x : HypRing R D) :
    (ofConst D c * x).u = Polynomial.C c * x.u := by
  simp [mul_u, ofConst_u, ofConst_v]

lemma ofConst_mul_v (c : R) (x : HypRing R D) :
    (ofConst D c * x).v = Polynomial.C c * x.v := by
  simp [mul_v, ofConst_u, ofConst_v]

/-- Conjugation automorphism `u + v*y ↦ u - v*y` on `HypRing R D`. -/
def conj (D : R[X]) : HypRing R D →+* HypRing R D where
  toFun x := ⟨x.u, -x.v⟩
  map_one' := HypRing.ext rfl (by simp [one_v])
  map_mul' x y := by
    apply HypRing.ext
    · show x.u * y.u + D * x.v * y.v = x.u * y.u + D * (-x.v) * (-y.v); ring
    · show -(x.u * y.v + x.v * y.u) = x.u * (-y.v) + (-x.v) * y.u; ring
  map_zero' := HypRing.ext rfl (by simp [zero_v])
  map_add' x y := HypRing.ext rfl (by show -(x.v + y.v) = -x.v + -y.v; ring)

lemma conj_u (x : HypRing R D) : (conj D x).u = x.u := rfl
lemma conj_v (x : HypRing R D) : (conj D x).v = -x.v := rfl
lemma conj_conj (x : HypRing R D) : conj D (conj D x) = x :=
  HypRing.ext rfl (neg_neg x.v)

/-- Norm `N(u + v*y) = u^2 - D * v^2` in `R[X]`. -/
def hnorm (x : HypRing R D) : R[X] :=
  x.u ^ 2 - D * x.v ^ 2

lemma mul_conj (x : HypRing R D) : x * conj D x = ofPoly D (hnorm x) := by
  apply HypRing.ext
  · show x.u * x.u + D * x.v * (-x.v) = x.u ^ 2 - D * x.v ^ 2; ring
  · show x.u * (-x.v) + x.v * x.u = 0; ring

lemma hnorm_one : hnorm (1 : HypRing R D) = 1 := by
  simp [hnorm, one_u, one_v]

lemma hnorm_zero : hnorm (0 : HypRing R D) = 0 := by
  simp [hnorm, zero_u, zero_v]

lemma hnorm_mul (x y : HypRing R D) : hnorm (x * y) = hnorm x * hnorm y := by
  simp only [hnorm, mul_u, mul_v]
  ring

lemma hnorm_pow (x : HypRing R D) (n : ℕ) : hnorm (x ^ n) = (hnorm x) ^ n := by
  induction n with
  | zero => simp [hnorm_one]
  | succ n ih => rw [pow_succ, hnorm_mul, ih, pow_succ]

lemma hnorm_conj (x : HypRing R D) : hnorm (conj D x) = hnorm x := by
  simp [hnorm, conj_u, conj_v]

lemma hnorm_ofConst (c : R) : hnorm (ofConst D c) = Polynomial.C (c ^ 2) := by
  simp [hnorm, ofConst_u, ofConst_v, map_pow]

/-- Functorial ring homomorphism `HypRing R D →+* HypRing S (D.map φ)`. -/
def mapHyp (φ : R →+* S) (D : R[X]) : HypRing R D →+* HypRing S (D.map φ) where
  toFun x := ⟨x.u.map φ, x.v.map φ⟩
  map_one' := by
    apply HypRing.ext <;> simp [one_u, one_v]
  map_mul' x y := by
    apply HypRing.ext <;> simp [mul_u, mul_v, Polynomial.map_add, Polynomial.map_mul]
  map_zero' := by
    apply HypRing.ext <;> simp [zero_u, zero_v]
  map_add' x y := by
    apply HypRing.ext <;> simp [add_u, add_v, Polynomial.map_add]

lemma mapHyp_u (φ : R →+* S) (x : HypRing R D) : (mapHyp φ D x).u = x.u.map φ := rfl
lemma mapHyp_v (φ : R →+* S) (x : HypRing R D) : (mapHyp φ D x).v = x.v.map φ := rfl

lemma mapHyp_ofConst (φ : R →+* S) (c : R) :
    mapHyp φ D (ofConst D c) = ofConst (D.map φ) (φ c) := by
  apply HypRing.ext <;> simp [mapHyp_u, mapHyp_v, ofConst_u, ofConst_v]

lemma hnorm_mapHyp (φ : R →+* S) (x : HypRing R D) :
    hnorm (mapHyp φ D x) = (hnorm x).map φ := by
  simp [hnorm, mapHyp_u, mapHyp_v, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

lemma mapHyp_comp {T : Type*} [CommRing T] (ψ : S →+* T) (φ : R →+* S) (x : HypRing R D) :
    mapHyp ψ (D.map φ) (mapHyp φ D x) =
      ⟨x.u.map (ψ.comp φ), x.v.map (ψ.comp φ)⟩ := by
  apply HypRing.ext <;> simp [mapHyp_u, mapHyp_v, Polynomial.map_map]

/-- Degree bound for elements of `HypRing R D`. -/
def HasDegBound (d M : ℕ) (x : HypRing R D) : Prop :=
  x.u.natDegree ≤ M ∧ x.v.natDegree + d ≤ M

lemma hasDegBound_zero {d M : ℕ} (hd : d ≤ M) : HasDegBound d M (0 : HypRing R D) := by
  exact ⟨by simp [zero_u], by simp [zero_v, hd]⟩

lemma hasDegBound_add {d M : ℕ} {x y : HypRing R D}
    (hx : HasDegBound d M x) (hy : HasDegBound d M y) :
    HasDegBound d M (x + y) := by
  have hx2 := hx.2; have hy2 := hy.2
  refine ⟨?_, ?_⟩
  · rw [add_u]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hx.1 hy.1)
  · rw [add_v]
    have hv : (x.v + y.v).natDegree ≤ M - d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (Nat.le_sub_of_add_le hx2) (Nat.le_sub_of_add_le hy2))
    omega

lemma hasDegBound_sub {d M : ℕ} {x y : HypRing R D}
    (hx : HasDegBound d M x) (hy : HasDegBound d M y) :
    HasDegBound d M (x - y) := by
  have hx2 := hx.2; have hy2 := hy.2
  refine ⟨?_, ?_⟩
  · rw [sub_u]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le hx.1 hy.1)
  · rw [sub_v]
    have hv : (x.v - y.v).natDegree ≤ M - d :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Nat.le_sub_of_add_le hx2) (Nat.le_sub_of_add_le hy2))
    omega

lemma hasDegBound_ofConst_mul {d M : ℕ} {x : HypRing R D} (c : R)
    (hx : HasDegBound d M x) :
    HasDegBound d M (ofConst D c * x) := by
  refine ⟨?_, ?_⟩
  · rw [ofConst_mul_u]
    exact (Polynomial.natDegree_C_mul_le c x.u).trans hx.1
  · rw [ofConst_mul_v]
    exact (Nat.add_le_add_right (Polynomial.natDegree_C_mul_le c x.v) d).trans hx.2

lemma hasDegBound_mul {d M₁ M₂ : ℕ} {x y : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hx : HasDegBound d M₁ x) (hy : HasDegBound d M₂ y) :
    HasDegBound d (M₁ + M₂) (x * y) := by
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  refine ⟨?_, ?_⟩
  · rw [mul_u]
    apply (Polynomial.natDegree_add_le _ _).trans (max_le _ _)
    · exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hx1 hy1)
    · calc (D * x.v * y.v).natDegree
        _ ≤ (D * x.v).natDegree + y.v.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (D.natDegree + x.v.natDegree) + y.v.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ M₁ + M₂ := by omega
  · rw [mul_v]
    have h1 : (x.u * y.v).natDegree + d ≤ M₁ + M₂ := by
      have := Polynomial.natDegree_mul_le (p := x.u) (q := y.v)
      omega
    have h2 : (x.v * y.u).natDegree + d ≤ M₁ + M₂ := by
      have := Polynomial.natDegree_mul_le (p := x.v) (q := y.u)
      omega
    have hadd := Polynomial.natDegree_add_le (x.u * y.v) (x.v * y.u)
    omega

lemma hasDegBound_pow {d M k : ℕ} {x : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hk : 1 ≤ k) (hx : HasDegBound d M x) :
    HasDegBound d (k * M) (x ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simpa using hx
    · have ih' := ih (Nat.pos_of_ne_zero hk0)
      rw [pow_succ, Nat.succ_mul]
      exact hasDegBound_mul hD ih' hx

lemma hasDegBound_mapHyp {d M : ℕ} {x : HypRing R D} (φ : R →+* S)
    (hx : HasDegBound d M x) :
    HasDegBound d M (mapHyp φ D x) := by
  refine ⟨?_, ?_⟩
  · exact Polynomial.natDegree_map_le.trans hx.1
  · exact (Nat.add_le_add_right Polynomial.natDegree_map_le d).trans hx.2

lemma hnorm_natDegree_le {d M : ℕ} {x : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hx : HasDegBound d M x) :
    (hnorm x).natDegree ≤ 2 * M := by
  have hx1 := hx.1; have hx2 := hx.2
  rw [hnorm]
  apply (Polynomial.natDegree_sub_le _ _).trans (max_le _ _)
  · calc (x.u ^ 2).natDegree ≤ 2 * x.u.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * M := by omega
  · calc (D * x.v ^ 2).natDegree
      _ ≤ D.natDegree + (x.v ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 * d + 2 * x.v.natDegree := Nat.add_le_add hD Polynomial.natDegree_pow_le
      _ ≤ 2 * M := by omega

end HypRingBasics

section HypRingField

variable {k : Type*} [Field k] {D : k[X]}

lemma not_isSquare_of_squarefree (hsq : Squarefree D) (hpos : 0 < D.natDegree) :
    ¬ ∃ P : k[X], D = P ^ 2 := by
  rintro ⟨P, hP⟩
  have hu : IsUnit P := hsq P (by rw [hP, sq])
  have hdeg : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have : D.natDegree = 0 := by rw [hP, Polynomial.natDegree_pow, hdeg, mul_zero]
  omega

lemma hnorm_eq_zero_iff (hsq : Squarefree D) (hpos : 0 < D.natDegree) (x : HypRing k D) :
    hnorm x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    have heq : x.u ^ 2 = D * x.v ^ 2 := sub_eq_zero.mp h
    by_cases hv : x.v = 0
    · have hu2 : x.u ^ 2 = 0 := by rw [heq, hv, zero_pow two_ne_zero, mul_zero]
      have hu : x.u = 0 := sq_eq_zero_iff.mp hu2
      exact HypRing.ext hu hv
    · exfalso
      let g := EuclideanDomain.gcd x.u x.v
      have hg : g ≠ 0 := fun h0 => hv (by
        have hdv : g ∣ x.v := EuclideanDomain.gcd_dvd_right x.u x.v
        rw [h0, zero_dvd_iff] at hdv
        exact hdv)
      obtain ⟨u₁, hu₁⟩ := EuclideanDomain.gcd_dvd_left x.u x.v
      obtain ⟨v₁, hv₁⟩ := EuclideanDomain.gcd_dvd_right x.u x.v
      have hcop : IsCoprime u₁ v₁ := by
        refine ⟨EuclideanDomain.gcdA x.u x.v, EuclideanDomain.gcdB x.u x.v, ?_⟩
        apply mul_left_cancel₀ hg
        calc g * (EuclideanDomain.gcdA x.u x.v * u₁ + EuclideanDomain.gcdB x.u x.v * v₁)
          _ = (g * u₁) * EuclideanDomain.gcdA x.u x.v + (g * v₁) * EuclideanDomain.gcdB x.u x.v := by ring
          _ = x.u * EuclideanDomain.gcdA x.u x.v + x.v * EuclideanDomain.gcdB x.u x.v := by rw [← hu₁, ← hv₁]
          _ = g := (EuclideanDomain.gcd_eq_gcd_ab x.u x.v).symm
          _ = g * 1 := (mul_one g).symm
      have heq1 : u₁ ^ 2 = D * v₁ ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hg)
        calc g ^ 2 * u₁ ^ 2 = (g * u₁) ^ 2 := by ring
          _ = x.u ^ 2 := by rw [← hu₁]
          _ = D * x.v ^ 2 := heq
          _ = D * (g * v₁) ^ 2 := by rw [hv₁]
          _ = g ^ 2 * (D * v₁ ^ 2) := by ring
      have hvdvd : v₁ ∣ u₁ ^ 2 := ⟨D * v₁, by rw [heq1]; ring⟩
      have hcop2 : IsCoprime v₁ (u₁ ^ 2) := hcop.symm.pow_right
      have hvunit : IsUnit v₁ := by
        rcases hcop2 with ⟨a, b, hab⟩
        rcases hvdvd with ⟨q, hq⟩
        refine isUnit_iff_exists_inv.mpr ⟨a + b * q, ?_⟩
        calc v₁ * (a + b * q) = a * v₁ + b * (v₁ * q) := by ring
          _ = a * v₁ + b * u₁ ^ 2 := by rw [← hq]
          _ = 1 := hab
      rcases hvunit.exists_right_inv with ⟨w, hw⟩
      apply not_isSquare_of_squarefree hsq hpos
      refine ⟨u₁ * w, ?_⟩
      calc D = D * (v₁ * w) ^ 2 := by rw [hw, one_pow, mul_one]
        _ = (D * v₁ ^ 2) * w ^ 2 := by ring
        _ = u₁ ^ 2 * w ^ 2 := by rw [← heq1]
        _ = (u₁ * w) ^ 2 := by ring
  · rintro rfl
    exact hnorm_zero

lemma isDomain_hypRing (hsq : Squarefree D) (hpos : 0 < D.natDegree) :
    IsDomain (HypRing k D) := by
  have hnt : Nontrivial (HypRing k D) := ⟨⟨1, 0, fun h => by
    have := congrArg HypRing.u h
    simp [one_u, zero_u] at this⟩⟩
  have hnzd : NoZeroDivisors (HypRing k D) := by
    refine ⟨fun {a b} hab => ?_⟩
    have hn : hnorm a * hnorm b = 0 := by
      rw [← hnorm_mul, hab, hnorm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((hnorm_eq_zero_iff hsq hpos a).mp ha)
    · exact Or.inr ((hnorm_eq_zero_iff hsq hpos b).mp hb)
  exact NoZeroDivisors.to_isDomain _

end HypRingField

/-! ### Section 2: `shiftRecip`, `sqrtRecip`, `evalPlus`, and `evalMinus` -/

section PowerSeriesTools

variable {R S : Type*} [CommRing R] [CommRing S]

lemma coeff_shiftRecip (M : ℕ) (P : R[X]) (i : ℕ) :
    PowerSeries.coeff i (shiftRecip M P) = if i ≤ M then P.coeff (M - i) else 0 := by
  simp [shiftRecip]

lemma shiftRecip_zero (M : ℕ) : shiftRecip M (0 : R[X]) = 0 := by
  ext i
  simp [coeff_shiftRecip]

lemma shiftRecip_add (M : ℕ) (P Q : R[X]) :
    shiftRecip M (P + Q) = shiftRecip M P + shiftRecip M Q := by
  ext i
  by_cases hi : i ≤ M <;> simp [coeff_shiftRecip, hi]

lemma shiftRecip_sub (M : ℕ) (P Q : R[X]) :
    shiftRecip M (P - Q) = shiftRecip M P - shiftRecip M Q := by
  ext i
  by_cases hi : i ≤ M <;> simp [coeff_shiftRecip, hi]

lemma shiftRecip_neg (M : ℕ) (P : R[X]) :
    shiftRecip M (-P) = -shiftRecip M P := by
  ext i
  by_cases hi : i ≤ M <;> simp [coeff_shiftRecip, hi]

lemma shiftRecip_C_mul (M : ℕ) (c : R) (P : R[X]) :
    shiftRecip M (Polynomial.C c * P) = PowerSeries.C c * shiftRecip M P := by
  ext i
  by_cases hi : i ≤ M <;> simp [coeff_shiftRecip, hi]

lemma shiftRecip_C (M : ℕ) (c : R) :
    shiftRecip M (Polynomial.C c) = PowerSeries.X ^ M * PowerSeries.C c := by
  ext i
  rw [coeff_shiftRecip, PowerSeries.coeff_X_pow_mul']
  by_cases hi : i ≤ M
  · simp only [hi, ↓reduceIte]
    by_cases hMi : M ≤ i
    · have heq : i = M := le_antisymm hi hMi
      subst heq
      simp
    · have hne : M - i ≠ 0 := by omega
      simp [hMi, Polynomial.coeff_C, hne]
  · have hMi : M ≤ i := by omega
    have hne : i - M ≠ 0 := by omega
    simp [hi, hMi, PowerSeries.coeff_C, hne]

lemma shiftRecip_map (φ : R →+* S) (M : ℕ) (P : R[X]) :
    (shiftRecip M P).map φ = shiftRecip M (P.map φ) := by
  ext i
  by_cases hi : i ≤ M <;> simp [coeff_shiftRecip, hi]

lemma shiftRecip_add_right {M : ℕ} {P : R[X]} (hP : P.natDegree ≤ M) (r : ℕ) :
    shiftRecip (M + r) P = PowerSeries.X ^ r * shiftRecip M P := by
  ext i
  rw [coeff_shiftRecip, PowerSeries.coeff_X_pow_mul']
  by_cases hir : r ≤ i
  · simp only [hir, ↓reduceIte, coeff_shiftRecip]
    by_cases hiM : i ≤ M + r
    · have h1 : i - r ≤ M := by omega
      have h2 : M + r - i = M - (i - r) := by omega
      simp [hiM, h1, h2]
    · have h1 : ¬ (i - r ≤ M) := by omega
      simp [hiM, h1]
  · simp only [hir, ↓reduceIte]
    have hiM : i ≤ M + r := by omega
    simp only [hiM, ↓reduceIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma shiftRecip_mul {M₁ M₂ : ℕ} {P Q : R[X]}
    (hP : P.natDegree ≤ M₁) (hQ : Q.natDegree ≤ M₂) :
    shiftRecip (M₁ + M₂) (P * Q) = shiftRecip M₁ P * shiftRecip M₂ Q := by
  ext i
  rw [coeff_shiftRecip, PowerSeries.coeff_mul]
  by_cases hi : i ≤ M₁ + M₂
  · simp only [hi, ↓reduceIte, Polynomial.coeff_mul]
    have hL : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (M₁ + M₂ - i), P.coeff q.1 * Q.coeff q.2 =
        ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal (M₁ + M₂ - i)).filter (fun q => q.1 ≤ M₁ ∧ q.2 ≤ M₂),
          P.coeff q.1 * Q.coeff q.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_
      simp only [Finset.mem_filter, hq, true_and, not_and_or, not_le] at hnq
      rcases hnq with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
    have hR : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff p.1 (shiftRecip M₁ P) * PowerSeries.coeff p.2 (shiftRecip M₂ Q) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => p.1 ≤ M₁ ∧ p.2 ≤ M₂),
          PowerSeries.coeff p.1 (shiftRecip M₁ P) * PowerSeries.coeff p.2 (shiftRecip M₂ Q) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
      simp only [Finset.mem_filter, hp, true_and, not_and_or] at hnp
      rw [coeff_shiftRecip, coeff_shiftRecip]
      rcases hnp with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hL, hR]
    refine Finset.sum_nbij' (fun q => (M₁ - q.1, M₂ - q.2))
      (fun p => (M₁ - p.1, M₂ - p.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_filter] at hq
      ext <;> dsimp <;> omega
    · intro p hp
      simp only [Finset.mem_filter] at hp
      ext <;> dsimp <;> omega
    · intro q hq
      simp only [Finset.mem_filter] at hq
      have h1 : M₁ - q.1 ≤ M₁ := Nat.sub_le _ _
      have h2 : M₂ - q.2 ≤ M₂ := Nat.sub_le _ _
      have h3 : M₁ - (M₁ - q.1) = q.1 := by omega
      have h4 : M₂ - (M₂ - q.2) = q.2 := by omega
      simp [coeff_shiftRecip, h1, h2, h3, h4]
  · simp only [hi, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_shiftRecip, coeff_shiftRecip]
    by_cases h1 : p.1 ≤ M₁
    · have h2 : ¬ p.2 ≤ M₂ := by omega
      simp [h1, h2]
    · simp [h1]

lemma coeff_sqrtRecip (D : R[X]) (d : ℕ) (a inv2a : R) (n : ℕ) :
    PowerSeries.coeff n (sqrtRecip D d a inv2a) = sqrtRecipCoeff D d a inv2a n := by
  simp [sqrtRecip]

lemma sqrtRecipCoeff_zero (D : R[X]) (d : ℕ) (a inv2a : R) :
    sqrtRecipCoeff D d a inv2a 0 = a := by
  simp [sqrtRecipCoeff]

lemma sqrtRecipCoeff_succ (D : R[X]) (d : ℕ) (a inv2a : R) (n : ℕ) :
    sqrtRecipCoeff D d a inv2a (n + 1) =
      inv2a * ((if n + 1 ≤ 2 * d then D.coeff (2 * d - (n + 1)) else 0) -
        ∑ j ∈ Finset.Ioo 0 (n + 1),
          sqrtRecipCoeff D d a inv2a j * sqrtRecipCoeff D d a inv2a (n + 1 - j)) := by
  conv_lhs => rw [sqrtRecipCoeff]
  congr 2
  exact Finset.sum_attach (Finset.Ioo 0 (n + 1))
    (fun j => sqrtRecipCoeff D d a inv2a j * sqrtRecipCoeff D d a inv2a (n + 1 - j))

lemma sqrtRecip_sq {D : R[X]} {d : ℕ} {a inv2a : R}
    (hcoeff : D.coeff (2 * d) = a ^ 2) (hinv : inv2a * (2 * a) = 1) :
    (sqrtRecip D d a inv2a) ^ 2 = shiftRecip (2 * d) D := by
  rw [sq]
  ext n
  rw [PowerSeries.coeff_mul, coeff_shiftRecip]
  cases n with
  | zero =>
    simp [coeff_sqrtRecip, sqrtRecipCoeff_zero, hcoeff, sq]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (sqrtRecip D d a inv2a) * PowerSeries.coeff j (sqrtRecip D d a inv2a))]
    simp only [coeff_sqrtRecip]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hIoo : ∑ j ∈ Finset.range n,
        sqrtRecipCoeff D d a inv2a (j + 1) * sqrtRecipCoeff D d a inv2a (n + 1 - (j + 1)) =
      ∑ j ∈ Finset.Ioo 0 (n + 1),
        sqrtRecipCoeff D d a inv2a j * sqrtRecipCoeff D d a inv2a (n + 1 - j) := by
      refine Finset.sum_nbij' (fun j => j + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ioo]
        omega
      · intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [Finset.mem_range]
        omega
      · intro j _; omega
      · intro j hj; rw [Finset.mem_Ioo] at hj; omega
      · intro j _; rfl
    rw [hIoo]
    simp only [Nat.sub_self, Nat.sub_zero, sqrtRecipCoeff_zero]
    rw [sqrtRecipCoeff_succ]
    have hmul : 2 * a * inv2a = 1 := by rw [mul_comm]; exact hinv
    set T := if n + 1 ≤ 2 * d then D.coeff (2 * d - (n + 1)) else 0
    set Ssum := ∑ j ∈ Finset.Ioo 0 (n + 1),
      sqrtRecipCoeff D d a inv2a j * sqrtRecipCoeff D d a inv2a (n + 1 - j)
    calc Ssum + a * (inv2a * (T - Ssum)) + inv2a * (T - Ssum) * a
      _ = Ssum + (2 * a * inv2a) * (T - Ssum) := by ring
      _ = Ssum + 1 * (T - Ssum) := by rw [hmul]
      _ = T := by ring

lemma sqrtRecipCoeff_map (φ : R →+* S) (D : R[X]) (d : ℕ) (a inv2a : R) (n : ℕ) :
    φ (sqrtRecipCoeff D d a inv2a n) = sqrtRecipCoeff (D.map φ) d (φ a) (φ inv2a) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [sqrtRecipCoeff_zero]
    | succ n =>
      rw [sqrtRecipCoeff_succ, sqrtRecipCoeff_succ, map_mul, map_sub, map_sum]
      congr 1
      congr 1
      · by_cases h : n + 1 ≤ 2 * d <;> simp [h]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ioo] at hj
        rw [map_mul, ih j hj.2, ih (n + 1 - j) (by omega)]

lemma sqrtRecip_map (φ : R →+* S) (D : R[X]) (d : ℕ) (a inv2a : R) :
    (sqrtRecip D d a inv2a).map φ = sqrtRecip (D.map φ) d (φ a) (φ inv2a) := by
  ext n
  simp [coeff_sqrtRecip, sqrtRecipCoeff_map]

lemma evalPlus_add (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x y : HypRing R D) :
    evalPlus D d a inv2a M (x + y) = evalPlus D d a inv2a M x + evalPlus D d a inv2a M y := by
  simp only [evalPlus, add_u, add_v, shiftRecip_add]
  ring

lemma evalMinus_add (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x y : HypRing R D) :
    evalMinus D d a inv2a M (x + y) = evalMinus D d a inv2a M x + evalMinus D d a inv2a M y := by
  simp only [evalMinus, add_u, add_v, shiftRecip_add]
  ring

lemma evalPlus_sub (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x y : HypRing R D) :
    evalPlus D d a inv2a M (x - y) = evalPlus D d a inv2a M x - evalPlus D d a inv2a M y := by
  simp only [evalPlus, sub_u, sub_v, shiftRecip_sub]
  ring

lemma evalMinus_sub (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x y : HypRing R D) :
    evalMinus D d a inv2a M (x - y) = evalMinus D d a inv2a M x - evalMinus D d a inv2a M y := by
  simp only [evalMinus, sub_u, sub_v, shiftRecip_sub]
  ring

lemma evalPlus_ofConst_mul (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (c : R) (x : HypRing R D) :
    evalPlus D d a inv2a M (ofConst D c * x) = PowerSeries.C c * evalPlus D d a inv2a M x := by
  simp only [evalPlus, ofConst_mul_u, ofConst_mul_v, shiftRecip_C_mul]
  ring

lemma evalMinus_ofConst_mul (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (c : R) (x : HypRing R D) :
    evalMinus D d a inv2a M (ofConst D c * x) = PowerSeries.C c * evalMinus D d a inv2a M x := by
  simp only [evalMinus, ofConst_mul_u, ofConst_mul_v, shiftRecip_C_mul]
  ring

lemma evalPlus_map (φ : R →+* S) (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    (evalPlus D d a inv2a M x).map φ = evalPlus (D.map φ) d (φ a) (φ inv2a) M (mapHyp φ D x) := by
  simp [evalPlus, mapHyp_u, mapHyp_v, shiftRecip_map, sqrtRecip_map]

lemma evalMinus_map (φ : R →+* S) (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    (evalMinus D d a inv2a M x).map φ = evalMinus (D.map φ) d (φ a) (φ inv2a) M (mapHyp φ D x) := by
  simp [evalMinus, mapHyp_u, mapHyp_v, shiftRecip_map, sqrtRecip_map]

lemma evalPlus_add_evalMinus (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    evalPlus D d a inv2a M x + evalMinus D d a inv2a M x =
      PowerSeries.C (2 : R) * shiftRecip M x.u := by
  simp only [evalPlus, evalMinus, map_ofNat]
  ring

lemma evalPlus_sub_evalMinus (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    evalPlus D d a inv2a M x - evalMinus D d a inv2a M x =
      PowerSeries.C (2 : R) * shiftRecip (M - d) x.v * sqrtRecip D d a inv2a := by
  simp only [evalPlus, evalMinus, map_ofNat]
  ring

lemma evalPlus_mul_evalMinus {D : R[X]} {d : ℕ} {a inv2a : R} {M : ℕ} {x : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hcoeff : D.coeff (2 * d) = a ^ 2)
    (hinv : inv2a * (2 * a) = 1) (hx : HasDegBound d M x) :
    evalPlus D d a inv2a M x * evalMinus D d a inv2a M x =
      shiftRecip (2 * M) (hnorm x) := by
  have hdM : d ≤ M := by have := hx.2; omega
  have hv : x.v.natDegree ≤ M - d := Nat.le_sub_of_add_le hx.2
  have h1 : shiftRecip M x.u * shiftRecip M x.u = shiftRecip (2 * M) (x.u ^ 2) := by
    rw [sq, ← shiftRecip_mul hx.1 hx.1, two_mul]
  have h2 : (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a) *
      (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a) =
      shiftRecip (2 * M) (D * x.v ^ 2) := by
    calc (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a) *
          (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a)
      _ = (sqrtRecip D d a inv2a) ^ 2 * (shiftRecip (M - d) x.v * shiftRecip (M - d) x.v) := by ring
      _ = shiftRecip (2 * d) D * shiftRecip ((M - d) + (M - d)) (x.v * x.v) := by
          rw [sqrtRecip_sq hcoeff hinv, ← shiftRecip_mul hv hv]
      _ = shiftRecip (2 * d + ((M - d) + (M - d))) (D * (x.v * x.v)) := by
          rw [← shiftRecip_mul hD (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hv hv))]
      _ = shiftRecip (2 * M) (D * x.v ^ 2) := by
          rw [sq]
          congr 1
          omega
  calc evalPlus D d a inv2a M x * evalMinus D d a inv2a M x
    _ = shiftRecip M x.u * shiftRecip M x.u -
        (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a) *
        (shiftRecip (M - d) x.v * sqrtRecip D d a inv2a) := by
        simp only [evalPlus, evalMinus]; ring
    _ = shiftRecip (2 * M) (x.u ^ 2) - shiftRecip (2 * M) (D * x.v ^ 2) := by rw [h1, h2]
    _ = shiftRecip (2 * M) (hnorm x) := by rw [← shiftRecip_sub, hnorm]

lemma evalPlus_mul {D : R[X]} {d M₁ M₂ : ℕ} {a inv2a : R} {x y : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hcoeff : D.coeff (2 * d) = a ^ 2)
    (hinv : inv2a * (2 * a) = 1) (hx : HasDegBound d M₁ x) (hy : HasDegBound d M₂ y) :
    evalPlus D d a inv2a (M₁ + M₂) (x * y) =
      evalPlus D d a inv2a M₁ x * evalPlus D d a inv2a M₂ y := by
  have hd1 : d ≤ M₁ := by have := hx.2; omega
  have hd2 : d ≤ M₂ := by have := hy.2; omega
  have hv1 : x.v.natDegree ≤ M₁ - d := Nat.le_sub_of_add_le hx.2
  have hv2 : y.v.natDegree ≤ M₂ - d := Nat.le_sub_of_add_le hy.2
  have hdv : (D * x.v).natDegree ≤ 2 * d + (M₁ - d) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hD hv1)
  have h1 : shiftRecip (M₁ + M₂) (x.u * y.u) = shiftRecip M₁ x.u * shiftRecip M₂ y.u :=
    shiftRecip_mul hx.1 hy.1
  have h2 : shiftRecip (M₁ + M₂) (D * x.v * y.v) =
      shiftRecip (M₁ - d) x.v * shiftRecip (M₂ - d) y.v * (sqrtRecip D d a inv2a) ^ 2 := by
    rw [sqrtRecip_sq hcoeff hinv]
    have hsum : 2 * d + (M₁ - d) + (M₂ - d) = M₁ + M₂ := by omega
    rw [← hsum, shiftRecip_mul hdv hv2, shiftRecip_mul hD hv1]
    ring
  have h3 : shiftRecip (M₁ + M₂ - d) (x.u * y.v) = shiftRecip M₁ x.u * shiftRecip (M₂ - d) y.v := by
    have hsum : M₁ + (M₂ - d) = M₁ + M₂ - d := by omega
    rw [← hsum, shiftRecip_mul hx.1 hv2]
  have h4 : shiftRecip (M₁ + M₂ - d) (x.v * y.u) = shiftRecip (M₁ - d) x.v * shiftRecip M₂ y.u := by
    have hsum : (M₁ - d) + M₂ = M₁ + M₂ - d := by omega
    rw [← hsum, shiftRecip_mul hv1 hy.1]
  simp only [evalPlus, mul_u, mul_v, shiftRecip_add, h1, h2, h3, h4]
  ring

lemma evalMinus_mul {D : R[X]} {d M₁ M₂ : ℕ} {a inv2a : R} {x y : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hcoeff : D.coeff (2 * d) = a ^ 2)
    (hinv : inv2a * (2 * a) = 1) (hx : HasDegBound d M₁ x) (hy : HasDegBound d M₂ y) :
    evalMinus D d a inv2a (M₁ + M₂) (x * y) =
      evalMinus D d a inv2a M₁ x * evalMinus D d a inv2a M₂ y := by
  have hd1 : d ≤ M₁ := by have := hx.2; omega
  have hd2 : d ≤ M₂ := by have := hy.2; omega
  have hv1 : x.v.natDegree ≤ M₁ - d := Nat.le_sub_of_add_le hx.2
  have hv2 : y.v.natDegree ≤ M₂ - d := Nat.le_sub_of_add_le hy.2
  have hdv : (D * x.v).natDegree ≤ 2 * d + (M₁ - d) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hD hv1)
  have h1 : shiftRecip (M₁ + M₂) (x.u * y.u) = shiftRecip M₁ x.u * shiftRecip M₂ y.u :=
    shiftRecip_mul hx.1 hy.1
  have h2 : shiftRecip (M₁ + M₂) (D * x.v * y.v) =
      shiftRecip (M₁ - d) x.v * shiftRecip (M₂ - d) y.v * (sqrtRecip D d a inv2a) ^ 2 := by
    rw [sqrtRecip_sq hcoeff hinv]
    have hsum : 2 * d + (M₁ - d) + (M₂ - d) = M₁ + M₂ := by omega
    rw [← hsum, shiftRecip_mul hdv hv2, shiftRecip_mul hD hv1]
    ring
  have h3 : shiftRecip (M₁ + M₂ - d) (x.u * y.v) = shiftRecip M₁ x.u * shiftRecip (M₂ - d) y.v := by
    have hsum : M₁ + (M₂ - d) = M₁ + M₂ - d := by omega
    rw [← hsum, shiftRecip_mul hx.1 hv2]
  have h4 : shiftRecip (M₁ + M₂ - d) (x.v * y.u) = shiftRecip (M₁ - d) x.v * shiftRecip M₂ y.u := by
    have hsum : (M₁ - d) + M₂ = M₁ + M₂ - d := by omega
    rw [← hsum, shiftRecip_mul hv1 hy.1]
  simp only [evalMinus, mul_u, mul_v, shiftRecip_add, h1, h2, h3, h4]
  ring

lemma evalPlus_pow {D : R[X]} {d M k : ℕ} {a inv2a : R} {x : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hcoeff : D.coeff (2 * d) = a ^ 2)
    (hinv : inv2a * (2 * a) = 1) (hk : 1 ≤ k) (hx : HasDegBound d M x) :
    evalPlus D d a inv2a (k * M) (x ^ k) = (evalPlus D d a inv2a M x) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [pow_succ, Nat.succ_mul,
        evalPlus_mul hD hcoeff hinv (hasDegBound_pow hD hk1 hx) hx, ih hk1, pow_succ]

lemma evalMinus_pow {D : R[X]} {d M k : ℕ} {a inv2a : R} {x : HypRing R D}
    (hD : D.natDegree ≤ 2 * d) (hcoeff : D.coeff (2 * d) = a ^ 2)
    (hinv : inv2a * (2 * a) = 1) (hk : 1 ≤ k) (hx : HasDegBound d M x) :
    evalMinus D d a inv2a (k * M) (x ^ k) = (evalMinus D d a inv2a M x) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [pow_succ, Nat.succ_mul,
        evalMinus_mul hD hcoeff hinv (hasDegBound_pow hD hk1 hx) hx, ih hk1, pow_succ]

lemma evalPlus_shift {D : R[X]} {d M : ℕ} {a inv2a : R} {x : HypRing R D}
    (hx : HasDegBound d M x) (r : ℕ) :
    evalPlus D d a inv2a (M + r) x = PowerSeries.X ^ r * evalPlus D d a inv2a M x := by
  have hdM : d ≤ M := by have := hx.2; omega
  have hv : x.v.natDegree ≤ M - d := Nat.le_sub_of_add_le hx.2
  have hsub : M + r - d = (M - d) + r := by omega
  simp only [evalPlus, hsub, shiftRecip_add_right hx.1 r, shiftRecip_add_right hv r]
  ring

lemma evalMinus_shift {D : R[X]} {d M : ℕ} {a inv2a : R} {x : HypRing R D}
    (hx : HasDegBound d M x) (r : ℕ) :
    evalMinus D d a inv2a (M + r) x = PowerSeries.X ^ r * evalMinus D d a inv2a M x := by
  have hdM : d ≤ M := by have := hx.2; omega
  have hv : x.v.natDegree ≤ M - d := Nat.le_sub_of_add_le hx.2
  have hsub : M + r - d = (M - d) + r := by omega
  simp only [evalMinus, hsub, shiftRecip_add_right hx.1 r, shiftRecip_add_right hv r]
  ring

lemma evalPlus_coeff_zero (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    PowerSeries.coeff 0 (evalPlus D d a inv2a M x) =
      x.u.coeff M + x.v.coeff (M - d) * a := by
  rw [evalPlus, map_add, coeff_shiftRecip, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftRecip, coeff_sqrtRecip,
    sqrtRecipCoeff_zero]
  simp

lemma evalMinus_coeff_zero (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    PowerSeries.coeff 0 (evalMinus D d a inv2a M x) =
      x.u.coeff M - x.v.coeff (M - d) * a := by
  rw [evalMinus, map_sub, coeff_shiftRecip, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftRecip, coeff_sqrtRecip,
    sqrtRecipCoeff_zero]
  simp

lemma evalPlus_conj (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    evalPlus D d a inv2a M (conj D x) = evalMinus D d a inv2a M x := by
  simp only [evalPlus, evalMinus, conj_u, conj_v, shiftRecip_neg]
  ring

lemma evalMinus_conj (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ) (x : HypRing R D) :
    evalMinus D d a inv2a M (conj D x) = evalPlus D d a inv2a M x := by
  simp only [evalPlus, evalMinus, conj_u, conj_v, shiftRecip_neg]
  ring

/-- In an integral domain, if `F.coeff 0 ≠ 0` and `(F * G).coeff i = 0` for all `i < N`,
then `G.coeff i = 0` for all `i < N`. -/
lemma coeff_eq_zero_of_mul_coeff_zero [IsDomain R] {F G : PowerSeries R} {N : ℕ}
    (hF0 : PowerSeries.coeff 0 F ≠ 0)
    (hFG : ∀ i < N, PowerSeries.coeff i (F * G) = 0) :
    ∀ i < N, PowerSeries.coeff i G = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h0 := hFG i hi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h0
    have hsum0 : ∑ k ∈ Finset.range i,
        PowerSeries.coeff (k + 1) F * PowerSeries.coeff (i - (k + 1)) G = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ih (i - (k + 1)) (by omega) (by omega), mul_zero]
    rw [hsum0, zero_add, Nat.sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hF0

end PowerSeriesTools

/-! ### Section 3: Valuations at infinity and Pell equivalence -/

section FieldDivisorTheory

variable {k : Type*} [Field k] {D : k[X]} {d : ℕ} {a : k}

lemma hasDegBound_hypDeg (d : ℕ) (g : HypRing k D) : HasDegBound d (hypDeg d g) g :=
  ⟨le_max_left _ _, le_max_right _ _⟩

lemma shiftRecip_ne_zero_of_ne_zero {M : ℕ} {P : k[X]} (hP : P ≠ 0) (hM : P.natDegree ≤ M) :
    shiftRecip M P ≠ 0 := by
  intro h0
  have hc : PowerSeries.coeff (M - P.natDegree) (shiftRecip M P) = 0 := by
    rw [h0]; simp
  rw [coeff_shiftRecip] at hc
  have hle : M - P.natDegree ≤ M := Nat.sub_le _ _
  have hsub : M - (M - P.natDegree) = P.natDegree := by omega
  rw [if_pos hle, hsub] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hP hc

lemma order_shiftRecip {M : ℕ} {P : k[X]} (hP : P ≠ 0) (hM : P.natDegree ≤ M) :
    (shiftRecip M P).order = (M - P.natDegree : ℕ) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · rw [coeff_shiftRecip, if_pos (Nat.sub_le _ _)]
    have hsub : M - (M - P.natDegree) = P.natDegree := by omega
    rw [hsub]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  · intro i hi
    rw [coeff_shiftRecip, if_pos (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma evalPlus_ne_zero (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {M : ℕ} {g : HypRing k D} (hg : g ≠ 0) (hM : HasDegBound d M g) :
    evalPlus D d a (2 * a)⁻¹ M g ≠ 0 := by
  have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
  have hcoeff : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
  have hprod := evalPlus_mul_evalMinus (le_of_eq hdeg) hcoeff hinv hM
  have hn0 : hnorm g ≠ 0 := mt (hnorm_eq_zero_iff hsq (by omega) g).mp hg
  have hne : shiftRecip (2 * M) (hnorm g) ≠ 0 :=
    shiftRecip_ne_zero_of_ne_zero hn0 (hnorm_natDegree_le (le_of_eq hdeg) hM)
  intro h0
  rw [h0, zero_mul] at hprod
  exact hne hprod.symm

lemma evalMinus_ne_zero (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {M : ℕ} {g : HypRing k D} (hg : g ≠ 0) (hM : HasDegBound d M g) :
    evalMinus D d a (2 * a)⁻¹ M g ≠ 0 := by
  have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
  have hcoeff : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
  have hprod := evalPlus_mul_evalMinus (le_of_eq hdeg) hcoeff hinv hM
  have hn0 : hnorm g ≠ 0 := mt (hnorm_eq_zero_iff hsq (by omega) g).mp hg
  have hne : shiftRecip (2 * M) (hnorm g) ≠ 0 :=
    shiftRecip_ne_zero_of_ne_zero hn0 (hnorm_natDegree_le (le_of_eq hdeg) hM)
  intro h0
  rw [h0, mul_zero] at hprod
  exact hne hprod.symm

lemma order_toNat_X_pow_mul {F : PowerSeries k} (hF : F ≠ 0) (r : ℕ) :
    (PowerSeries.X ^ r * F).order.toNat = r + F.order.toNat := by
  have hfin : F.order ≠ ⊤ := mt PowerSeries.order_eq_top.mp hF
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [PowerSeries.order_mul, PowerSeries.order_X_pow, ← hm]
  simp [← Nat.cast_add]

lemma order_toNat_mul {F G : PowerSeries k} (hF : F ≠ 0) (hG : G ≠ 0) :
    (F * G).order.toNat = F.order.toNat + G.order.toNat := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hF)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hG)
  rw [PowerSeries.order_mul, ← hm, ← hn]
  simp [← Nat.cast_add]

lemma ordInfPlusRing_eq_of_hasDegBound (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {M : ℕ} {g : HypRing k D} (hg : g ≠ 0) (hM : HasDegBound d M g) :
    ordInfPlusRing k D d a g = ((evalPlus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ) := by
  unfold ordInfPlusRing
  have hle : hypDeg d g ≤ M := max_le hM.1 hM.2
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hne := evalPlus_ne_zero h2 hd hdeg hsq ha hlead hg (hasDegBound_hypDeg d g)
  rw [hr, evalPlus_shift (hasDegBound_hypDeg d g) r, order_toNat_X_pow_mul hne r]
  push_cast
  ring

lemma ordInfMinusRing_eq_of_hasDegBound (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {M : ℕ} {g : HypRing k D} (hg : g ≠ 0) (hM : HasDegBound d M g) :
    ordInfMinusRing k D d a g = ((evalMinus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ) := by
  unfold ordInfMinusRing
  have hle : hypDeg d g ≤ M := max_le hM.1 hM.2
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hne := evalMinus_ne_zero h2 hd hdeg hsq ha hlead hg (hasDegBound_hypDeg d g)
  rw [hr, evalMinus_shift (hasDegBound_hypDeg d g) r, order_toNat_X_pow_mul hne r]
  push_cast
  ring

lemma ordInfPlusRing_mul (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {x y : HypRing k D} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordInfPlusRing k D d a (x * y) = ordInfPlusRing k D d a x + ordInfPlusRing k D d a y := by
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
  have hcoeff : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
  have hbx := hasDegBound_hypDeg d x
  have hby := hasDegBound_hypDeg d y
  have hbxy := hasDegBound_mul (le_of_eq hdeg) hbx hby
  rw [ordInfPlusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hxy hbxy,
    evalPlus_mul (le_of_eq hdeg) hcoeff hinv hbx hby,
    order_toNat_mul (evalPlus_ne_zero h2 hd hdeg hsq ha hlead hx hbx)
      (evalPlus_ne_zero h2 hd hdeg hsq ha hlead hy hby)]
  unfold ordInfPlusRing
  push_cast
  ring

lemma ordInfMinusRing_mul (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {x y : HypRing k D} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordInfMinusRing k D d a (x * y) = ordInfMinusRing k D d a x + ordInfMinusRing k D d a y := by
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
  have hcoeff : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
  have hbx := hasDegBound_hypDeg d x
  have hby := hasDegBound_hypDeg d y
  have hbxy := hasDegBound_mul (le_of_eq hdeg) hbx hby
  rw [ordInfMinusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hxy hbxy,
    evalMinus_mul (le_of_eq hdeg) hcoeff hinv hbx hby,
    order_toNat_mul (evalMinus_ne_zero h2 hd hdeg hsq ha hlead hx hbx)
      (evalMinus_ne_zero h2 hd hdeg hsq ha hlead hy hby)]
  unfold ordInfMinusRing
  push_cast
  ring

lemma ordInfPlusRing_ofConst (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {c : k} (hc : c ≠ 0) :
    ordInfPlusRing k D d a (ofConst D c) = 0 := by
  have hne : ofConst D c ≠ 0 := fun h => hc (by
    have := congrArg (fun x => x.u.coeff 0) h
    simpa [ofConst_u, zero_u] using this)
  have hb : HasDegBound d d (ofConst D c) := by
    exact ⟨by simp [ofConst_u], by simp [ofConst_v]⟩
  rw [ordInfPlusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hne hb]
  have hev : evalPlus D d a (2 * a)⁻¹ d (ofConst D c) = PowerSeries.X ^ d * PowerSeries.C c := by
    simp [evalPlus, ofConst_u, ofConst_v, shiftRecip_zero, shiftRecip_C]
  rw [hev]
  have hCne : (PowerSeries.C c : PowerSeries k) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp at this
    exact hc this
  have hCord : (PowerSeries.C c : PowerSeries k).order = 0 :=
    PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hc))
  rw [order_toNat_X_pow_mul hCne d, hCord]
  simp

lemma ordInfMinusRing_ofConst (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {c : k} (hc : c ≠ 0) :
    ordInfMinusRing k D d a (ofConst D c) = 0 := by
  have hne : ofConst D c ≠ 0 := fun h => hc (by
    have := congrArg (fun x => x.u.coeff 0) h
    simpa [ofConst_u, zero_u] using this)
  have hb : HasDegBound d d (ofConst D c) := by
    exact ⟨by simp [ofConst_u], by simp [ofConst_v]⟩
  rw [ordInfMinusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hne hb]
  have hev : evalMinus D d a (2 * a)⁻¹ d (ofConst D c) = PowerSeries.X ^ d * PowerSeries.C c := by
    simp [evalMinus, ofConst_u, ofConst_v, shiftRecip_zero, shiftRecip_C]
  rw [hev]
  have hCne : (PowerSeries.C c : PowerSeries k) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp at this
    exact hc this
  have hCord : (PowerSeries.C c : PowerSeries k).order = 0 :=
    PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hc))
  rw [order_toNat_X_pow_mul hCne d, hCord]
  simp

lemma ordInfPlusRing_pow (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {x : HypRing k D} (hx : x ≠ 0) (n : ℕ) :
    ordInfPlusRing k D d a (x ^ n) = (n : ℤ) * ordInfPlusRing k D d a x := by
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  induction n with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : HypRing k D) = ofConst D 1 := by
      apply HypRing.ext <;> simp [one_u, one_v, ofConst_u, ofConst_v]
    rw [h1, ordInfPlusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero]
    simp
  | succ n ih =>
    rw [pow_succ, ordInfPlusRing_mul h2 hd hdeg hsq ha hlead (pow_ne_zero n hx) hx, ih]
    push_cast; ring

lemma ordInfMinusRing_pow (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {x : HypRing k D} (hx : x ≠ 0) (n : ℕ) :
    ordInfMinusRing k D d a (x ^ n) = (n : ℤ) * ordInfMinusRing k D d a x := by
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  induction n with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : HypRing k D) = ofConst D 1 := by
      apply HypRing.ext <;> simp [one_u, one_v, ofConst_u, ofConst_v]
    rw [h1, ordInfMinusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero]
    simp
  | succ n ih =>
    rw [pow_succ, ordInfMinusRing_mul h2 hd hdeg hsq ha hlead (pow_ne_zero n hx) hx, ih]
    push_cast; ring

/-- An element of `FractionRing A` lying in `A_m` for every maximal ideal `m` belongs to `A`. -/
lemma mem_ring_of_mem_all_maximal_local_rings (f : FractionRing (HypRing k D))
    (hf : ∀ m : Ideal (HypRing k D), m.IsMaximal → MemLocalRing k D m f) :
    ∃ x : HypRing k D,
      algebraMap (HypRing k D) (FractionRing (HypRing k D)) x = f := by
  let A := HypRing k D
  let K := FractionRing A
  let I : Ideal A :=
    { carrier := {s : A | ∃ x : A, algebraMap A K s * f = algebraMap A K x}
      add_mem' := by
        rintro s₁ s₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
        refine ⟨x₁ + x₂, ?_⟩
        rw [map_add, add_mul, h₁, h₂, map_add]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r s ⟨x, hx⟩
        refine ⟨r * x, ?_⟩
        simp only [smul_eq_mul, map_mul, mul_assoc, hx] }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨x, s, hs, hsf⟩ := hf m hm_max
    exact hs (hIm ⟨x, hsf⟩)
  have h1 : (1 : A) ∈ I := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := h1
  refine ⟨x, ?_⟩
  simpa using hx.symm

/-- A Pell solution `g : HypRing k D` has `g.u.natDegree = m > 0` iff `g.v ≠ 0` and
`g.v.natDegree + d = m`. -/
lemma pell_deg_v (hdeg : D.natDegree = 2 * d) {g : HypRing k D} {c : k}
    (hc : c ≠ 0) (hnorm_g : hnorm g = Polynomial.C c) (hm : 0 < g.u.natDegree) :
    g.v ≠ 0 ∧ g.v.natDegree + d = g.u.natDegree := by
  have heq : g.u ^ 2 = D * g.v ^ 2 + Polynomial.C c := by
    have : g.u ^ 2 - D * g.v ^ 2 = Polynomial.C c := hnorm_g
    linear_combination this
  have hD0 : D ≠ 0 := by
    intro h0
    have hmul0 : D * g.v ^ 2 = 0 := by
      have h1 : ∀ P : k[X], D * P = 0 := fun P => by rw [h0, zero_mul]
      exact h1 (g.v ^ 2)
    rw [hmul0, zero_add] at heq
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at this
    omega
  have hv0 : g.v ≠ 0 := by
    intro hv
    rw [hv, zero_pow two_ne_zero, mul_zero, zero_add] at heq
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at this
    omega
  have hdeg_Dv2 : (D * g.v ^ 2).natDegree = 2 * d + 2 * g.v.natDegree := by
    rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 2 hv0), hdeg, Polynomial.natDegree_pow]
  have hdeg_u2 : (g.u ^ 2).natDegree = 2 * g.u.natDegree := Polynomial.natDegree_pow _ _
  have hC_lt : (Polynomial.C c).natDegree < (D * g.v ^ 2).natDegree := by
    rw [Polynomial.natDegree_C, hdeg_Dv2]
    by_contra hle
    have : (D * g.v ^ 2).natDegree = 0 := by omega
    have hadd : (D * g.v ^ 2 + Polynomial.C c).natDegree ≤ 0 :=
      (Polynomial.natDegree_add_le _ _).trans (by rw [this, Polynomial.natDegree_C]; simp)
    rw [← heq, hdeg_u2] at hadd
    omega
  have hdeg_sum : (D * g.v ^ 2 + Polynomial.C c).natDegree = (D * g.v ^ 2).natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hC_lt
  rw [← heq, hdeg_u2, hdeg_Dv2] at hdeg_sum
  exact ⟨hv0, by omega⟩

/-- Key equivalence: `m * (∞₊ - ∞₋)` is principal on `C : y^2 = D(t)` iff `HypRing k D`
has a unit `g` with `hnorm g = C c` (`c ≠ 0`) and `g.u.natDegree = m`. -/
lemma isPrincipalInftyMul_iff_pell (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2) {m : ℕ} (hm : 0 < m) :
    IsPrincipalInftyMul k D d a m ↔
      ∃ g : HypRing k D, (∃ c : k, c ≠ 0 ∧ hnorm g = Polynomial.C c) ∧ g.u.natDegree = m := by
  classical
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  have hinj : Function.Injective (algebraMap (HypRing k D) (FractionRing (HypRing k D))) :=
    IsFractionRing.injective _ _
  constructor
  · rintro ⟨f, finv, hfg, hloc, n₁, n₂, hn₁, hn₂, hfrac, hplus, hminus⟩
    obtain ⟨g, rfl⟩ := mem_ring_of_mem_all_maximal_local_rings f (fun M hM => (hloc M hM).1)
    obtain ⟨h, rfl⟩ := mem_ring_of_mem_all_maximal_local_rings finv (fun M hM => (hloc M hM).2)
    have hgh : g * h = 1 := hinj (by rw [map_mul, map_one]; exact hfg)
    have hg0 : g ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hgh
      exact zero_ne_one hgh
    have hunit_norm : IsUnit (hnorm g) := isUnit_iff_exists_inv.mpr ⟨hnorm h, by
      rw [← hnorm_mul, hgh, hnorm_one]⟩
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hunit_norm
    have hc0 : c ≠ 0 := hc.1.ne_zero
    have hng : hnorm g = Polynomial.C c := hc.2.symm
    have heq_n : n₂ * g = n₁ := hinj (by rw [map_mul]; exact hfrac)
    have hordP : ordInfPlusRing k D d a g = (m : ℤ) := by
      have := ordInfPlusRing_mul h2 hd hdeg hsq ha hlead hn₂ hg0
      rw [heq_n] at this
      linarith
    have hordM : ordInfMinusRing k D d a g = -(m : ℤ) := by
      have := ordInfMinusRing_mul h2 hd hdeg hsq ha hlead hn₂ hg0
      rw [heq_n] at this
      linarith
    set M := hypDeg d g
    have hPne := evalPlus_ne_zero h2 hd hdeg hsq ha hlead hg0 (hasDegBound_hypDeg d g)
    have hMne := evalMinus_ne_zero h2 hd hdeg hsq ha hlead hg0 (hasDegBound_hypDeg d g)
    have hordP_nat : (evalPlus D d a (2 * a)⁻¹ M g).order = ((M + m : ℕ) : ENat) := by
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hPne)
      rw [← hr]
      unfold ordInfPlusRing at hordP
      change ((evalPlus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ) = (m : ℤ) at hordP
      rw [← hr, ENat.toNat_natCast] at hordP
      exact congrArg Nat.cast (by omega : r = M + m)
    have hordM_nat : (evalMinus D d a (2 * a)⁻¹ M g).order = ((M - m : ℕ) : ENat) := by
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hMne)
      rw [← hr]
      unfold ordInfMinusRing at hordM
      change ((evalMinus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ) = -(m : ℤ) at hordM
      rw [← hr, ENat.toNat_natCast] at hordM
      exact congrArg Nat.cast (by omega : r = M - m)
    have hmM : m ≤ M := by
      unfold ordInfMinusRing at hordM
      change ((evalMinus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ) = -(m : ℤ) at hordM
      omega
    have hne_ord : (evalPlus D d a (2 * a)⁻¹ M g).order ≠ (evalMinus D d a (2 * a)⁻¹ M g).order := by
      rw [hordP_nat, hordM_nat]
      intro heq
      have := Nat.cast_injective (R := ENat) heq
      omega
    have hsum_ord : (PowerSeries.C (2 : k) * shiftRecip M g.u).order = ((M - m : ℕ) : ENat) := by
      rw [← evalPlus_add_evalMinus, PowerSeries.order_add_of_order_ne _ _ hne_ord,
        hordP_nat, hordM_nat]
      exact min_eq_right (Nat.cast_le.mpr (by omega))
    have h2ord : (PowerSeries.C (2 : k) : PowerSeries k).order = 0 :=
      PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr h2))
    rw [PowerSeries.order_mul, h2ord, zero_add] at hsum_ord
    have hgu0 : g.u ≠ 0 := by
      intro h0
      rw [h0, shiftRecip_zero, PowerSeries.order_zero] at hsum_ord
      exact (ENat.top_ne_natCast _ hsum_ord).elim
    rw [order_shiftRecip hgu0 (hasDegBound_hypDeg d g).1] at hsum_ord
    have hdeg_eq : M - g.u.natDegree = M - m := Nat.cast_injective hsum_ord
    have hgu_le : g.u.natDegree ≤ M := (hasDegBound_hypDeg d g).1
    exact ⟨g, ⟨c, hc0, hng⟩, by omega⟩
  · rintro ⟨g₀, ⟨c, hc0, hng₀⟩, hdeg_u⟩
    have hv_info := pell_deg_v hdeg hc0 hng₀ (by omega)
    have hlead_sq : g₀.u.leadingCoeff ^ 2 = (a * g₀.v.leadingCoeff) ^ 2 := by
      have heq : g₀.u ^ 2 - D * g₀.v ^ 2 = Polynomial.C c := hng₀
      have hc2m : (g₀.u ^ 2 - D * g₀.v ^ 2).coeff (2 * m) = 0 := by
        rw [heq, Polynomial.coeff_C, if_neg (by omega)]
      rw [Polynomial.coeff_sub] at hc2m
      have h1 : (g₀.u ^ 2).coeff (2 * m) = g₀.u.leadingCoeff ^ 2 := by
        have hdu : (g₀.u ^ 2).natDegree = 2 * m := by rw [Polynomial.natDegree_pow, hdeg_u]
        rw [← hdu, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
      have h2' : (D * g₀.v ^ 2).coeff (2 * m) = a ^ 2 * g₀.v.leadingCoeff ^ 2 := by
        have hD0 : D ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
        have hdv : (D * g₀.v ^ 2).natDegree = 2 * m := by
          rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 2 hv_info.1), hdeg, Polynomial.natDegree_pow]
          omega
        rw [← hdv, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
          hlead]
      rw [h1, h2'] at hc2m
      linear_combination hc2m
    have hsigns : g₀.u.leadingCoeff = -(a * g₀.v.leadingCoeff) ∨
        g₀.u.leadingCoeff = a * g₀.v.leadingCoeff := by
      have : (g₀.u.leadingCoeff - a * g₀.v.leadingCoeff) *
          (g₀.u.leadingCoeff + a * g₀.v.leadingCoeff) = 0 := by linear_combination hlead_sq
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inr (sub_eq_zero.mp h)
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    let g : HypRing k D :=
      if g₀.u.leadingCoeff = -(a * g₀.v.leadingCoeff) then g₀ else conj D g₀
    have hg_norm : hnorm g = Polynomial.C c := by
      dsimp only [g]
      split_ifs <;> simp [hng₀, hnorm_conj]
    have hg_u : g.u = g₀.u := by
      dsimp only [g]
      split_ifs <;> rfl
    have hg_deg_u : g.u.natDegree = m := by rw [hg_u, hdeg_u]
    have hg_deg_v : g.v.natDegree + d = m := by
      dsimp only [g]
      split_ifs
      · rw [hv_info.2, hdeg_u]
      · rw [conj_v, Polynomial.natDegree_neg, hv_info.2, hdeg_u]
    have hg_lead_neg : g.u.leadingCoeff = -(a * g.v.leadingCoeff) := by
      dsimp only [g]
      split_ifs with hs
      · exact hs
      · have hs' := hsigns.resolve_left hs
        rw [conj_u, conj_v, Polynomial.leadingCoeff_neg]
        ring_nf at hs' ⊢
        linear_combination hs'
    have hg0 : g ≠ 0 := fun h0 => by
      rw [h0, zero_u, Polynomial.natDegree_zero] at hg_deg_u; omega
    have hg_inv_eq : g * (ofConst D c⁻¹ * conj D g) = 1 := by
      calc g * (ofConst D c⁻¹ * conj D g)
        _ = ofConst D c⁻¹ * (g * conj D g) := by ring
        _ = ofConst D c⁻¹ * ofPoly D (Polynomial.C c) := by rw [mul_conj, hg_norm]
        _ = ofConst D (c⁻¹ * c) := by
            apply HypRing.ext <;> simp [mul_u, mul_v, ofConst_u, ofConst_v, ofPoly_u, ofPoly_v]
        _ = 1 := by
            rw [inv_mul_cancel₀ hc0]
            apply HypRing.ext <;> simp [ofConst_u, ofConst_v, one_u, one_v]
    have hdeg_b : HasDegBound d m g := ⟨le_of_eq hg_deg_u, le_of_eq hg_deg_v⟩
    have hM0_ne : PowerSeries.coeff 0 (evalMinus D d a (2 * a)⁻¹ m g) ≠ 0 := by
      rw [evalMinus_coeff_zero]
      have hu_m : g.u.coeff m = g.u.leadingCoeff := by rw [← hg_deg_u]; rfl
      have hv_md : g.v.coeff (m - d) = g.v.leadingCoeff := by
        have : m - d = g.v.natDegree := by omega
        rw [this]; rfl
      rw [hu_m, hv_md, hg_lead_neg]
      have hgu_ne : g.u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg_u; omega)
      have hv_ne : a * g.v.leadingCoeff ≠ 0 := by
        intro h0
        rw [h0, neg_zero] at hg_lead_neg
        exact hgu_ne hg_lead_neg
      have : -(a * g.v.leadingCoeff) - g.v.leadingCoeff * a = -(2 * (a * g.v.leadingCoeff)) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero h2 hv_ne)
    have hordM0 : (evalMinus D d a (2 * a)⁻¹ m g).order = 0 := by
      change (evalMinus D d a (2 * a)⁻¹ m g).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨hM0_ne, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have hinv2a : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
    have hcoeffD : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
    have hprod_ord : (evalPlus D d a (2 * a)⁻¹ m g).order +
        (evalMinus D d a (2 * a)⁻¹ m g).order = ((2 * m : ℕ) : ENat) := by
      rw [← PowerSeries.order_mul, evalPlus_mul_evalMinus (le_of_eq hdeg) hcoeffD hinv2a hdeg_b,
        hg_norm, shiftRecip_C, PowerSeries.order_mul, PowerSeries.order_X_pow,
        PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hc0)),
        add_zero]
    rw [hordM0, add_zero] at hprod_ord
    have hordP_eq : ordInfPlusRing k D d a g = (m : ℤ) := by
      rw [ordInfPlusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hg0 hdeg_b, hprod_ord,
        ENat.toNat_natCast]
      omega
    have hordM_eq : ordInfMinusRing k D d a g = -(m : ℤ) := by
      rw [ordInfMinusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hg0 hdeg_b, hordM0]
      simp
    refine ⟨algebraMap (HypRing k D) (FractionRing (HypRing k D)) g,
      algebraMap (HypRing k D) (FractionRing (HypRing k D)) (ofConst D c⁻¹ * conj D g), ?_, ?_,
      g, 1, hg0, one_ne_zero, ?_, ?_, ?_⟩
    · rw [← map_mul, hg_inv_eq, map_one]
    · intro M hM
      refine ⟨⟨g, 1, hM.ne_top ∘ (Ideal.eq_top_of_isUnit_mem M · isUnit_one), by simp⟩,
        ⟨ofConst D c⁻¹ * conj D g, 1, hM.ne_top ∘ (Ideal.eq_top_of_isUnit_mem M · isUnit_one), by simp⟩⟩
    · simp
    · have h1eq : (1 : HypRing k D) = ofConst D 1 :=
        HypRing.ext rfl rfl
      rw [h1eq, ordInfPlusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero, hordP_eq, sub_zero]
    · have h1eq : (1 : HypRing k D) = ofConst D 1 :=
        HypRing.ext rfl rfl
      rw [h1eq, ordInfMinusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero, hordM_eq, sub_zero]

lemma inftyDivisorOrder_iff_neg (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2) (n : ℕ) :
    InftyDivisorOrder k D d (-a) n ↔ InftyDivisorOrder k D d a n := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hlead' : D.leadingCoeff = (-a) ^ 2 := by rw [neg_sq]; exact hlead
  have heq : ∀ m : ℕ, 0 < m → (IsPrincipalInftyMul k D d (-a) m ↔ IsPrincipalInftyMul k D d a m) := by
    intro m hm
    rw [isPrincipalInftyMul_iff_pell h2 hd hdeg hsq hna hlead' hm,
      isPrincipalInftyMul_iff_pell h2 hd hdeg hsq ha hlead hm]
  unfold InftyDivisorOrder
  constructor
  · rintro ⟨hn, hp, hmin⟩
    exact ⟨hn, (heq n hn).mp hp, fun m hm hmn => mt (heq m hm).mpr (hmin m hm hmn)⟩
  · rintro ⟨hn, hp, hmin⟩
    exact ⟨hn, (heq n hn).mpr hp, fun m hm hmn => mt (heq m hm).mp (hmin m hm hmn)⟩

end FieldDivisorTheory

/-! ### Section 4: Integer leading coefficient and finiteness of bad reduction primes -/

section GoodReduction

lemma natDegree_map_eq_of_lc_ne_zero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {P : R[X]} (h : φ P.leadingCoeff ≠ 0) :
    (P.map φ).natDegree = P.natDegree := by
  apply le_antisymm Polynomial.natDegree_map_le
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_map]
  exact h

lemma leadingCoeff_eq_int_sq {D : ℤ[X]} {a : ℚ}
    (ha : a ≠ 0) (hlead : (D.map (Int.castRingHom ℚ)).leadingCoeff = a ^ 2) :
    ∃ a₀ : ℤ, a₀ ≠ 0 ∧ D.leadingCoeff = a₀ ^ 2 ∧ ((a₀ : ℚ) = a ∨ (a₀ : ℚ) = -a) := by
  have hdeg : (D.map (Int.castRingHom ℚ)).natDegree = D.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective D
  have hlc : (D.leadingCoeff : ℚ) = a ^ 2 := by
    rw [← hlead, Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map]
    rfl
  have hden_eq : (a.den : ℤ) ^ 2 * D.leadingCoeff = a.num ^ 2 := by
    have hq : ((a.den : ℤ) ^ 2 * D.leadingCoeff : ℚ) = (a.num : ℚ) ^ 2 := by
      have ha_eq : (a.num : ℚ) = a * (a.den : ℚ) := by
        rw [← Rat.mul_den_eq_num]
      rw [ha_eq, mul_pow, ← hlc]
      push_cast
      ring
    exact_mod_cast hq
  have hdvd : (a.den : ℤ) ∣ a.num ^ 2 := ⟨(a.den : ℤ) * D.leadingCoeff, by linear_combination -hden_eq⟩
  have hcop : IsCoprime (a.den : ℤ) (a.num ^ 2) := by
    have h1 : IsCoprime (a.den : ℤ) a.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact a.reduced.symm
    exact h1.pow_right
  have hden_unit : IsUnit (a.den : ℤ) := by
    rcases hcop with ⟨u, v, huv⟩
    rcases hdvd with ⟨q, hq⟩
    refine isUnit_iff_exists_inv.mpr ⟨u + v * q, ?_⟩
    calc (a.den : ℤ) * (u + v * q) = u * (a.den : ℤ) + v * ((a.den : ℤ) * q) := by ring
      _ = u * (a.den : ℤ) + v * a.num ^ 2 := by rw [← hq]
      _ = 1 := huv
  have hden1 : a.den = 1 := by
    rcases Int.isUnit_iff.mp hden_unit with h | h
    · omega
    · omega
  refine ⟨a.num, ?_, ?_, Or.inl ?_⟩
  · intro h0
    apply ha
    rw [← Rat.num_div_den a, h0]
    simp
  · rw [hden1] at hden_eq
    simpa using hden_eq
  · rw [← Rat.num_div_den a, hden1]
    simp

/-- Clearing denominators of a polynomial over `ℚ` gives a positive integer multiple in `ℤ[X]`. -/
lemma exists_int_poly_mul (P : ℚ[X]) :
    ∃ (N : ℕ) (P₀ : ℤ[X]), 0 < N ∧ P₀.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * P := by
  let N : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hNpos : 0 < N := Finset.prod_pos fun i _ => (P.coeff i).pos
  have hden_dvd : ∀ i, (P.coeff i).den ∣ N := by
    intro i
    by_cases hi : i ∈ P.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0]
      simp
  let P₀ : ℤ[X] := ∑ i ∈ P.support,
    Polynomial.C ((P.coeff i).num * ((N / (P.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  refine ⟨N, P₀, hNpos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [P₀]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
      have hd : (P.coeff i).den ∣ N := hden_dvd i
      have hmul : ((N / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hd
      have hpos_d : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).den_nz
      calc ((P.coeff i).num : ℚ) * ((N / (P.coeff i).den : ℕ) : ℚ)
        _ = ((P.coeff i).num : ℚ) / ((P.coeff i).den : ℚ) *
            (((N / (P.coeff i).den : ℕ) : ℚ) * ((P.coeff i).den : ℚ)) := by
            field_simp [hpos_d]
        _ = P.coeff i * (N : ℚ) := by rw [Rat.num_div_den, hmul]
        _ = (N : ℚ) * P.coeff i := mul_comm _ _
    · intro j _ hji
      rw [if_neg (Ne.symm hji)]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero, map_zero]
    · intro j hj
      rw [if_neg (fun heq : i = j => hi (heq ▸ hj))]

lemma finite_bad_primes {D : ℤ[X]} {d : ℕ}
    (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree (D.map (Int.castRingHom ℚ))) :
    ({p : ℕ | p.Prime ∧ ¬ IsOddGoodReduction D p}).Finite := by
  have hsep : Polynomial.Separable (D.map (Int.castRingHom ℚ)) :=
    (PerfectField.separable_iff_squarefree).mpr hsq
  rcases hsep with ⟨U, V, hUV⟩
  obtain ⟨NU, U₀, hNU, hU₀⟩ := exists_int_poly_mul U
  obtain ⟨NV, V₀, hNV, hV₀⟩ := exists_int_poly_mul V
  let r : ℤ := (NU : ℤ) * (NV : ℤ)
  have hr0 : r ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hNU.ne') (Nat.cast_ne_zero.mpr hNV.ne')
  have hbezout_Q :
      ((Polynomial.C (NV : ℤ) * U₀) * D + (Polynomial.C (NU : ℤ) * V₀) * Polynomial.derivative D).map
        (Int.castRingHom ℚ) = (Polynomial.C r).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, hU₀, hV₀, Int.coe_castRingHom, Int.cast_natCast, Int.cast_mul, r]
    have h1 : Polynomial.C (NV : ℚ) * (Polynomial.C (NU : ℚ) * U) * D.map (Int.castRingHom ℚ) +
          Polynomial.C (NU : ℚ) * (Polynomial.C (NV : ℚ) * V) *
            Polynomial.derivative (D.map (Int.castRingHom ℚ)) =
        Polynomial.C ((NU : ℚ) * (NV : ℚ)) *
          (U * D.map (Int.castRingHom ℚ) + V * Polynomial.derivative (D.map (Int.castRingHom ℚ))) := by
      rw [map_mul]; ring
    rw [h1, hUV, mul_one]
  have hbezout :
      (Polynomial.C (NV : ℤ) * U₀) * D + (Polynomial.C (NU : ℤ) * V₀) * Polynomial.derivative D =
        Polynomial.C r :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hbezout_Q
  have hD0 : D ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hlc0 : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD0
  let B : ℕ := 2 * D.leadingCoeff.natAbs * r.natAbs
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr hlc0))
    (Int.natAbs_ne_zero.mpr hr0)
  refine (Set.finite_le_nat B).subset ?_
  intro p ⟨hp, hbad⟩
  by_contra hgt
  have hgt' : B < p := Nat.lt_of_not_le hgt
  have hp2 : p ≠ 2 := by
    intro h2
    have : 2 ≤ B := by
      have h1 : 1 ≤ D.leadingCoeff.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlc0)
      have h2' : 1 ≤ r.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr0)
      dsimp only [B]
      nlinarith
    omega
  have hndvd_lc : ¬ (p : ℤ) ∣ D.leadingCoeff := by
    intro hdvd
    have hnat : p ∣ D.leadingCoeff.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ D.leadingCoeff.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlc0)) hnat
    have h1 : 1 ≤ r.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr0)
    have : D.leadingCoeff.natAbs ≤ B := by dsimp only [B]; nlinarith
    omega
  have hndvd_r : ¬ (p : ℤ) ∣ r := by
    intro hdvd
    have hnat : p ∣ r.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ r.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr0)) hnat
    have h1 : 1 ≤ D.leadingCoeff.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlc0)
    have : r.natAbs ≤ B := by dsimp only [B]; nlinarith
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hlc_ne : (Int.castRingHom (ZMod p)) D.leadingCoeff ≠ 0 := by
    intro h0
    apply hndvd_lc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd D.leadingCoeff p).mp h0
  have hdeg_p : (D.map (Int.castRingHom (ZMod p))).natDegree = D.natDegree :=
    natDegree_map_eq_of_lc_ne_zero _ hlc_ne
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h0
    apply hndvd_r
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h0
  have hbez_p := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hbezout
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.derivative_map] at hbez_p
  have hcop : IsCoprime (D.map (Int.castRingHom (ZMod p)))
      (Polynomial.derivative (D.map (Int.castRingHom (ZMod p)))) := by
    refine ⟨Polynomial.C (r : ZMod p)⁻¹ *
        ((Polynomial.C (NV : ℤ) * U₀).map (Int.castRingHom (ZMod p))),
      Polynomial.C (r : ZMod p)⁻¹ *
        ((Polynomial.C (NU : ℤ) * V₀).map (Int.castRingHom (ZMod p))), ?_⟩
    have hmul : Polynomial.C (r : ZMod p)⁻¹ *
        (((Polynomial.C (NV : ℤ) * U₀).map (Int.castRingHom (ZMod p))) *
          D.map (Int.castRingHom (ZMod p)) +
         ((Polynomial.C (NU : ℤ) * V₀).map (Int.castRingHom (ZMod p))) *
          Polynomial.derivative (D.map (Int.castRingHom (ZMod p)))) = 1 := by
      have hbez' : ((Polynomial.C (NV : ℤ) * U₀).map (Int.castRingHom (ZMod p))) *
            D.map (Int.castRingHom (ZMod p)) +
           ((Polynomial.C (NU : ℤ) * V₀).map (Int.castRingHom (ZMod p))) *
            Polynomial.derivative (D.map (Int.castRingHom (ZMod p))) =
          Polynomial.C (r : ZMod p) := by
        simpa [Polynomial.map_mul, Polynomial.map_C] using hbez_p
      rw [hbez', ← map_mul, inv_mul_cancel₀ hr_ne, map_one]
    linear_combination hmul
  have hsq_p : Squarefree (D.map (Int.castRingHom (ZMod p))) :=
    Polynomial.Separable.squarefree hcop
  exact hbad ⟨hp2, hdeg_p, hsq_p⟩

end GoodReduction

/-! ### Section 5: Primitive reduction mod `p` and factorization `f̄ = λ̄ * ḡ^k` -/

section ModPReduction

lemma padicInt_isUnit_iff_not_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ ¬ (p : ℤ_[p]) ∣ x := by
  rw [← not_iff_not, not_not, PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd]

/-- Primitive scaling in `HypRing ℤ D` so that not all coefficients are divisible by `p`. -/
lemma exists_primitive_int_pell {D : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (gQ : HypRing ℚ (D.map (Int.castRingHom ℚ))) {cQ : ℚ} (hcQ : cQ ≠ 0)
    (hnorm_Q : hnorm gQ = Polynomial.C cQ) :
    ∃ (g₀ : HypRing ℤ D) (c₀ : ℤ),
      c₀ ≠ 0 ∧
      hnorm g₀ = Polynomial.C c₀ ∧
      g₀.u.natDegree = gQ.u.natDegree ∧
      mapHyp (Int.castRingHom (ZMod p)) D g₀ ≠ 0 := by
  obtain ⟨Nu, u₁, hNu, hu₁⟩ := exists_int_poly_mul gQ.u
  obtain ⟨Nv, v₁, hNv, hv₁⟩ := exists_int_poly_mul gQ.v
  let N : ℕ := Nu * Nv
  have hNpos : 0 < N := Nat.mul_pos hNu hNv
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let g₁ : HypRing ℤ D := ⟨Polynomial.C (Nv : ℤ) * u₁, Polynomial.C (Nu : ℤ) * v₁⟩
  have hg₁_map : mapHyp (Int.castRingHom ℚ) D g₁ = ofConst (D.map (Int.castRingHom ℚ)) (N : ℚ) * gQ := by
    apply HypRing.ext
    · simp only [mapHyp_u, g₁, Polynomial.map_mul, Polynomial.map_C, hu₁, ofConst_mul_u, N]
      have : Polynomial.C ((Int.castRingHom ℚ) (Nv : ℤ)) = Polynomial.C (Nv : ℚ) := by simp
      rw [this, Nat.cast_mul, map_mul]
      ring
    · simp only [mapHyp_v, g₁, Polynomial.map_mul, Polynomial.map_C, hv₁, ofConst_mul_v, N]
      have : Polynomial.C ((Int.castRingHom ℚ) (Nu : ℤ)) = Polynomial.C (Nu : ℚ) := by simp
      rw [this, Nat.cast_mul, map_mul]
      ring
  have hg₁_norm_Q : (hnorm g₁).map (Int.castRingHom ℚ) = Polynomial.C ((N : ℚ) ^ 2 * cQ) := by
    rw [← hnorm_mapHyp, hg₁_map, hnorm_mul, hnorm_ofConst, hnorm_Q, ← map_mul]
  have hN2c_int : ∃ c₁ : ℤ, (c₁ : ℚ) = (N : ℚ) ^ 2 * cQ := by
    refine ⟨(hnorm g₁).coeff 0, ?_⟩
    have h0 := congrArg (fun P : ℚ[X] => P.coeff 0) hg₁_norm_Q
    rw [Polynomial.coeff_map, Polynomial.coeff_C_zero] at h0
    exact h0
  obtain ⟨c₁, hc₁⟩ := hN2c_int
  have hnorm_g₁ : hnorm g₁ = Polynomial.C c₁ := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hg₁_norm_Q, Polynomial.map_C]
    exact congrArg Polynomial.C hc₁.symm
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hc₁
    exact mul_ne_zero (pow_ne_zero 2 hN0) hcQ hc₁.symm
  have hdeg_g₁ : g₁.u.natDegree = gQ.u.natDegree := by
    have h1 : (g₁.u.map (Int.castRingHom ℚ)).natDegree = g₁.u.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have h2 : g₁.u.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * gQ.u := by
      have h0 := congrArg HypRing.u hg₁_map
      rw [mapHyp_u, ofConst_mul_u] at h0
      exact h0
    rw [← h1, h2, Polynomial.natDegree_C_mul hN0]
  -- Now strip powers of p by strong induction on the L1 norm of coefficients.
  let sz : HypRing ℤ D → ℕ := fun g =>
    (∑ i ∈ g.u.support, (g.u.coeff i).natAbs) + (∑ i ∈ g.v.support, (g.v.coeff i).natAbs)
  have hstrip : ∀ s : ℕ, ∀ g : HypRing ℤ D, ∀ c : ℤ,
      sz g = s → c ≠ 0 → hnorm g = Polynomial.C c →
      ∃ (g₀ : HypRing ℤ D) (c₀ : ℤ),
        c₀ ≠ 0 ∧ hnorm g₀ = Polynomial.C c₀ ∧ g₀.u.natDegree = g.u.natDegree ∧
        mapHyp (Int.castRingHom (ZMod p)) D g₀ ≠ 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro g c hs hc hng
      by_cases hred : mapHyp (Int.castRingHom (ZMod p)) D g ≠ 0
      · exact ⟨g, c, hc, hng, rfl, hred⟩
      · push Not at hred
        have hu_dvd : ∀ i, (p : ℤ) ∣ g.u.coeff i := fun i => by
          have := congrArg (fun x : HypRing (ZMod p) _ => x.u.coeff i) hred
          simp only [mapHyp_u, Polynomial.coeff_map, zero_u, Polynomial.coeff_zero] at this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
        have hv_dvd : ∀ i, (p : ℤ) ∣ g.v.coeff i := fun i => by
          have := congrArg (fun x : HypRing (ZMod p) _ => x.v.coeff i) hred
          simp only [mapHyp_v, Polynomial.coeff_map, zero_v, Polynomial.coeff_zero] at this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
        let u' : ℤ[X] := ∑ i ∈ g.u.support, Polynomial.C (g.u.coeff i / (p : ℤ)) * Polynomial.X ^ i
        let v' : ℤ[X] := ∑ i ∈ g.v.support, Polynomial.C (g.v.coeff i / (p : ℤ)) * Polynomial.X ^ i
        let g' : HypRing ℤ D := ⟨u', v'⟩
        have hu'_coeff : ∀ i, u'.coeff i = g.u.coeff i / (p : ℤ) := by
          intro i
          dsimp only [u']
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hi : i ∈ g.u.support
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; rw [if_neg (Ne.symm hji)]
            · intro hni; exact absurd hi hni
          · rw [Finset.sum_eq_zero]
            · have h0 : g.u.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
              rw [h0, Int.zero_ediv]
            · intro j hj; rw [if_neg (fun heq : i = j => hi (heq ▸ hj))]
        have hv'_coeff : ∀ i, v'.coeff i = g.v.coeff i / (p : ℤ) := by
          intro i
          dsimp only [v']
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hi : i ∈ g.v.support
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; rw [if_neg (Ne.symm hji)]
            · intro hni; exact absurd hi hni
          · rw [Finset.sum_eq_zero]
            · have h0 : g.v.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
              rw [h0, Int.zero_ediv]
            · intro j hj; rw [if_neg (fun heq : i = j => hi (heq ▸ hj))]
        have hg_eq : g = ofConst D (p : ℤ) * g' := by
          apply HypRing.ext
          · ext i
            rw [ofConst_mul_u, Polynomial.coeff_C_mul, hu'_coeff]
            exact (Int.mul_ediv_cancel' (hu_dvd i)).symm
          · ext i
            rw [ofConst_mul_v, Polynomial.coeff_C_mul, hv'_coeff]
            exact (Int.mul_ediv_cancel' (hv_dvd i)).symm
        have hng_fac : Polynomial.C ((p : ℤ) ^ 2) * hnorm g' = Polynomial.C c := by
          calc Polynomial.C ((p : ℤ) ^ 2) * hnorm g'
            _ = hnorm (ofConst D (p : ℤ)) * hnorm g' := by rw [hnorm_ofConst]
            _ = hnorm g := by rw [← hnorm_mul, ← hg_eq]
            _ = Polynomial.C c := hng
        have hp2_dvd_c : (p : ℤ) ^ 2 ∣ c := by
          have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) hng_fac
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_zero] at h0
          exact ⟨(hnorm g').coeff 0, h0.symm⟩
        let c' : ℤ := c / ((p : ℤ) ^ 2)
        have hc_eq : (p : ℤ) ^ 2 * c' = c := Int.mul_ediv_cancel' hp2_dvd_c
        have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hnorm_g' : hnorm g' = Polynomial.C c' := by
          apply mul_left_cancel₀ (show Polynomial.C ((p : ℤ) ^ 2) ≠ 0 by
            rw [ne_eq, Polynomial.C_eq_zero]; exact pow_ne_zero 2 hp_ne)
          rw [hng_fac, ← hc_eq, map_mul]
        have hc'0 : c' ≠ 0 := fun h0 => hc (by rw [← hc_eq, h0, mul_zero])
        have hgu_eq : g.u = Polynomial.C (p : ℤ) * g'.u := by
          have h0 := congrArg HypRing.u hg_eq
          rw [ofConst_mul_u] at h0
          exact h0
        have hgv_eq : g.v = Polynomial.C (p : ℤ) * g'.v := by
          have h0 := congrArg HypRing.v hg_eq
          rw [ofConst_mul_v] at h0
          exact h0
        have hdeg_g' : g'.u.natDegree = g.u.natDegree := by
          rw [hgu_eq, Polynomial.natDegree_C_mul hp_ne]
        have hsz_eq : sz g = p * sz g' := by
          have hu_sum : ∑ i ∈ g.u.support, (g.u.coeff i).natAbs =
              p * ∑ i ∈ g'.u.support, (g'.u.coeff i).natAbs := by
            have hsup : g.u.support = g'.u.support := by
              ext i
              simp only [Polynomial.mem_support_iff]
              rw [hgu_eq, Polynomial.coeff_C_mul, mul_ne_zero_iff]
              exact and_iff_right hp_ne
            rw [hsup, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hgu_eq, Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
          have hv_sum : ∑ i ∈ g.v.support, (g.v.coeff i).natAbs =
              p * ∑ i ∈ g'.v.support, (g'.v.coeff i).natAbs := by
            have hsup : g.v.support = g'.v.support := by
              ext i
              simp only [Polynomial.mem_support_iff]
              rw [hgv_eq, Polynomial.coeff_C_mul, mul_ne_zero_iff]
              exact and_iff_right hp_ne
            rw [hsup, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hgv_eq, Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
          dsimp only [sz]
          rw [hu_sum, hv_sum, mul_add]
        have hsz_pos : 0 < sz g' := by
          by_contra h0
          have hz : sz g' = 0 := by omega
          have hu0 : g'.u = 0 := by
            ext i
            by_cases hi : i ∈ g'.u.support
            · have hle := Finset.single_le_sum (f := fun j => (g'.u.coeff j).natAbs)
                (fun _ _ => Nat.zero_le _) hi
              have : (g'.u.coeff i).natAbs = 0 := by dsimp only [sz] at hz; omega
              exact Int.natAbs_eq_zero.mp this
            · exact Polynomial.notMem_support_iff.mp hi
          have hv0 : g'.v = 0 := by
            ext i
            by_cases hi : i ∈ g'.v.support
            · have hle := Finset.single_le_sum (f := fun j => (g'.v.coeff j).natAbs)
                (fun _ _ => Nat.zero_le _) hi
              have : (g'.v.coeff i).natAbs = 0 := by dsimp only [sz] at hz; omega
              exact Int.natAbs_eq_zero.mp this
            · exact Polynomial.notMem_support_iff.mp hi
          have hg'0 : g' = 0 := HypRing.ext hu0 hv0
          rw [hg'0, hnorm_zero] at hnorm_g'
          have := congrArg (fun P : ℤ[X] => P.coeff 0) hnorm_g'
          simp at this
          exact hc'0 this.symm
        have hlt : sz g' < s := by
          rw [← hs, hsz_eq]
          exact lt_mul_of_one_lt_left hsz_pos hp.one_lt
        obtain ⟨g₀, c₀, hc₀, hng₀, hdeg₀, hred₀⟩ := ih (sz g') hlt g' c' rfl hc'0 hnorm_g'
        exact ⟨g₀, c₀, hc₀, hng₀, hdeg₀.trans hdeg_g', hred₀⟩
  obtain ⟨g₀, c₀, hc₀, hng₀, hdeg₀, hred₀⟩ := hstrip (sz g₁) g₁ c₁ rfl hc₁0 hnorm_g₁
  exact ⟨g₀, c₀, hc₀, hng₀, hdeg₀.trans hdeg_g₁, hred₀⟩

/-- Leading coefficient of a primitive integral Pell solution is not divisible by an odd
prime `p` of good reduction. -/
lemma primitive_pell_leadingCoeff_not_dvd {D : ℤ[X]} {d p n : ℕ} [Fact p.Prime] {a₀ c₀ : ℤ}
    (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hgood : IsOddGoodReduction D p)
    (ha₀ : a₀ ≠ 0) (hlead : D.leadingCoeff = a₀ ^ 2)
    (g₀ : HypRing ℤ D) (hn : 0 < n) (hdeg_u : g₀.u.natDegree = n)
    (hnorm_g : hnorm g₀ = Polynomial.C c₀) (hc₀_ndvd : ¬ (p : ℤ) ∣ c₀) :
    ¬ (p : ℤ) ∣ g₀.u.leadingCoeff := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := hgood.1
  have ha₀_ndvd : ¬ (p : ℤ) ∣ a₀ := by
    intro hdvd
    have hlc_dvd : (p : ℤ) ∣ D.leadingCoeff := by rw [hlead, sq]; exact dvd_mul_of_dvd_left hdvd a₀
    have h0 : (D.leadingCoeff : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd D.leadingCoeff p).mpr hlc_dvd
    have hdeg_p := hgood.2.1
    have hD0 : D.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro hdz
      rw [hdz, Polynomial.natDegree_zero] at hdeg_p
      omega
    have hlc_ne : (D.map (Int.castRingHom (ZMod p))).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hD0
    rw [Polynomial.leadingCoeff, hdeg_p, Polynomial.coeff_map] at hlc_ne
    exact hlc_ne h0
  have h2a_unit : IsUnit ((2 : ℤ_[p]) * (a₀ : ℤ_[p])) := by
    apply IsUnit.mul
    · rw [padicInt_isUnit_iff_not_dvd]
      intro h
      have h2d : (p : ℤ) ∣ 2 := by
        have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 2).mp (by simpa using h)
        simpa using this
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp h2d)
      have := hp.two_le
      omega
    · rw [padicInt_isUnit_iff_not_dvd]
      intro h
      have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 a₀).mp (by simpa using h)
      exact ha₀_ndvd (by simpa using this)
  obtain ⟨u2a, hu2a⟩ := h2a_unit
  let inv2a : ℤ_[p] := (u2a⁻¹ : ℤ_[p]ˣ)
  have hinv2a : inv2a * (2 * (a₀ : ℤ_[p])) = 1 := by
    rw [← hu2a]
    exact Units.inv_mul u2a
  -- Compute degree of g₀.v and leading coefficient relation over ℚ.
  have hD_Q_deg : (D.map (Int.castRingHom ℚ)).natDegree = 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hD_Q_lead : (D.map (Int.castRingHom ℚ)).leadingCoeff = (a₀ : ℚ) ^ 2 := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.coeff_map]
    rw [← Polynomial.leadingCoeff, hlead]; simp
  have hc₀0 : c₀ ≠ 0 := fun h0 => hc₀_ndvd (by rw [h0]; exact dvd_zero _)
  let gQ := mapHyp (Int.castRingHom ℚ) D g₀
  have hnorm_Q : hnorm gQ = Polynomial.C (c₀ : ℚ) := by
    rw [hnorm_mapHyp, hnorm_g, Polynomial.map_C]
    rfl
  have hdeg_uQ : gQ.u.natDegree = n := by
    rw [mapHyp_u, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg_u]
  have hv_info := pell_deg_v hD_Q_deg (Int.cast_ne_zero.mpr hc₀0) hnorm_Q (by omega)
  have hdeg_v : g₀.v.natDegree + d = n := by
    have hv_eq : gQ.v.natDegree = g₀.v.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    omega
  have hlead_sq : g₀.u.leadingCoeff ^ 2 = (a₀ * g₀.v.leadingCoeff) ^ 2 := by
    have hcoeff2n : (g₀.u ^ 2 - D * g₀.v ^ 2).coeff (2 * n) = 0 := by
      change (hnorm g₀).coeff (2 * n) = 0
      rw [hnorm_g, Polynomial.coeff_C, if_neg (by omega)]
    rw [Polynomial.coeff_sub] at hcoeff2n
    have h1 : (g₀.u ^ 2).coeff (2 * n) = g₀.u.leadingCoeff ^ 2 := by
      have hdu : (g₀.u ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hdeg_u]
      rw [← hdu, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
    have hD0 : D ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hv0 : g₀.v ≠ 0 := fun h0 => hv_info.1 (by simp [gQ, mapHyp_v, h0])
    have h2' : (D * g₀.v ^ 2).coeff (2 * n) = a₀ ^ 2 * g₀.v.leadingCoeff ^ 2 := by
      have hdv : (D * g₀.v ^ 2).natDegree = 2 * n := by
        rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 2 hv0), hdeg, Polynomial.natDegree_pow]
        omega
      rw [← hdv, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
        hlead]
    rw [h1, h2'] at hcoeff2n
    linear_combination hcoeff2n
  have hsigns : g₀.u.leadingCoeff = a₀ * g₀.v.leadingCoeff ∨
      g₀.u.leadingCoeff = -(a₀ * g₀.v.leadingCoeff) := by
    have : (g₀.u.leadingCoeff - a₀ * g₀.v.leadingCoeff) *
        (g₀.u.leadingCoeff + a₀ * g₀.v.leadingCoeff) = 0 := by linear_combination hlead_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- Orient g₁ so that evalPlus has nonzero constant term 2 * lc(u).
  let g₁ : HypRing ℤ D := if g₀.u.leadingCoeff = a₀ * g₀.v.leadingCoeff then g₀ else conj D g₀
  have hg₁_u : g₁.u = g₀.u := by dsimp only [g₁]; split_ifs <;> rfl
  have hg₁_norm : hnorm g₁ = Polynomial.C c₀ := by
    dsimp only [g₁]; split_ifs <;> simp [hnorm_g, hnorm_conj]
  have hg₁_deg_v : g₁.v.natDegree + d = n := by
    dsimp only [g₁]; split_ifs
    · exact hdeg_v
    · rw [conj_v, Polynomial.natDegree_neg]; exact hdeg_v
  have hg₁_lead : g₁.u.leadingCoeff = a₀ * g₁.v.leadingCoeff := by
    dsimp only [g₁]; split_ifs with hs
    · exact hs
    · rw [conj_u, conj_v, Polynomial.leadingCoeff_neg]
      have hs' := hsigns.resolve_left hs
      linear_combination hs'
  let Dp := D.map (Int.castRingHom ℤ_[p])
  let gp := mapHyp (Int.castRingHom ℤ_[p]) D g₁
  have hDp_deg : Dp.natDegree ≤ 2 * d := (Polynomial.natDegree_map_le).trans (le_of_eq hdeg)
  have hDp_coeff : Dp.coeff (2 * d) = (a₀ : ℤ_[p]) ^ 2 := by
    rw [Polynomial.coeff_map, ← hdeg, ← Polynomial.leadingCoeff, hlead]
    simp
  have hgp_deg : HasDegBound d n gp :=
    hasDegBound_mapHyp _ ⟨le_of_eq (by rw [hg₁_u, hdeg_u]), le_of_eq hg₁_deg_v⟩
  let F := evalPlus Dp d (a₀ : ℤ_[p]) inv2a n gp
  let G := evalMinus Dp d (a₀ : ℤ_[p]) inv2a n gp
  have hFG : F * G = PowerSeries.X ^ (2 * n) * PowerSeries.C (c₀ : ℤ_[p]) := by
    rw [evalPlus_mul_evalMinus hDp_deg hDp_coeff hinv2a hgp_deg, hnorm_mapHyp, hg₁_norm,
      Polynomial.map_C, shiftRecip_C]
    rfl
  have hF0_eq : PowerSeries.coeff 0 F = (2 : ℤ_[p]) * (g₀.u.leadingCoeff : ℤ_[p]) := by
    rw [evalPlus_coeff_zero, mapHyp_u, mapHyp_v, Polynomial.coeff_map, Polynomial.coeff_map]
    have hu_n : g₁.u.coeff n = g₀.u.leadingCoeff := by rw [hg₁_u, ← hdeg_u]; rfl
    have hv_nd : g₁.v.coeff (n - d) = g₁.v.leadingCoeff := by
      have : n - d = g₁.v.natDegree := by omega
      rw [this]; rfl
    rw [hu_n, hv_nd]
    have hlc_eq : (g₀.u.leadingCoeff : ℤ_[p]) = (a₀ : ℤ_[p]) * (g₁.v.leadingCoeff : ℤ_[p]) := by
      rw [← hg₁_u, hg₁_lead]; push_cast; rfl
    simp only [Int.coe_castRingHom]
    rw [mul_comm (g₁.v.leadingCoeff : ℤ_[p]) (a₀ : ℤ_[p]), ← hlc_eq]
    ring
  have hgu_ne0 : g₀.u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdeg_u; omega)
  have hF0_ne : PowerSeries.coeff 0 F ≠ 0 := by
    rw [hF0_eq]
    refine mul_ne_zero (by exact_mod_cast (by decide : (2 : ℤ) ≠ 0)) ?_
    exact_mod_cast hgu_ne0
  have hG_zero : ∀ i < 2 * n, PowerSeries.coeff i G = 0 := by
    refine coeff_eq_zero_of_mul_coeff_zero hF0_ne fun i hi => ?_
    rw [hFG, PowerSeries.coeff_X_pow_mul']
    rw [if_neg (not_le_of_gt hi)]
  have hc2n : (c₀ : ℤ_[p]) = PowerSeries.coeff 0 F * PowerSeries.coeff (2 * n) G := by
    have h1 := congrArg (PowerSeries.coeff (2 * n)) hFG
    rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_C] at h1
    rw [← h1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    have hsum0 : ∑ k ∈ Finset.range (2 * n),
        PowerSeries.coeff (k + 1) F * PowerSeries.coeff (2 * n - (k + 1)) G = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hG_zero (2 * n - (k + 1)) (by omega), mul_zero]
    rw [hsum0, zero_add, Nat.sub_zero]
  have hc₀_unit : IsUnit (c₀ : ℤ_[p]) := by
    rw [padicInt_isUnit_iff_not_dvd]
    intro h
    have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 c₀).mp (by simpa using h)
    exact hc₀_ndvd (by simpa using this)
  have hF0_unit : IsUnit (PowerSeries.coeff 0 F) := by
    rw [hc2n] at hc₀_unit
    exact isUnit_of_mul_isUnit_left hc₀_unit
  rw [hF0_eq] at hF0_unit
  have hlc_unit : IsUnit (g₀.u.leadingCoeff : ℤ_[p]) := isUnit_of_mul_isUnit_right hF0_unit
  intro hdvd
  have hp_dvd : (p : ℤ_[p]) ∣ (g₀.u.leadingCoeff : ℤ_[p]) := by
    have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 g₀.u.leadingCoeff).mpr (by simpa using hdvd)
    simpa using this
  exact (padicInt_isUnit_iff_not_dvd _).mp hlc_unit hp_dvd

/-- Over any field `k` of characteristic ≠ 2, if `f̄` has degree `n` and `ḡ` has minimal
positive degree `m`, then `m ∣ n` and `f̄ = λ̄ * ḡ^k` (for oriented `f̄, ḡ`). -/
lemma pell_factor_mod_p {k : Type*} [Field k] {D : k[X]} {d : ℕ} {a : k}
    (h2 : (2 : k) ≠ 0) (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq : Squarefree D) (ha : a ≠ 0) (hlead : D.leadingCoeff = a ^ 2)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hmin : ∀ r : ℕ, 0 < r → r < m →
      ¬ ∃ h : HypRing k D, (∃ c : k, c ≠ 0 ∧ hnorm h = Polynomial.C c) ∧ h.u.natDegree = r)
    (f g : HypRing k D) {cf cg : k} (hcf : cf ≠ 0) (hcg : cg ≠ 0)
    (hnf : hnorm f = Polynomial.C cf) (hng : hnorm g = Polynomial.C cg)
    (hdeg_f : f.u.natDegree = n) (hdeg_g : g.u.natDegree = m)
    (hf_pos : PowerSeries.coeff 0 (evalPlus D d a (2 * a)⁻¹ n f) ≠ 0)
    (hg_pos : PowerSeries.coeff 0 (evalPlus D d a (2 * a)⁻¹ m g) ≠ 0) :
    ∃ (kpow : ℕ) (lam : k), 1 ≤ kpow ∧ n = kpow * m ∧ lam ≠ 0 ∧ f = ofConst D lam * g ^ kpow := by
  have : IsDomain (HypRing k D) := isDomain_hypRing hsq (by omega)
  have hinv2a : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 ha)
  have hcoeffD : D.coeff (2 * d) = a ^ 2 := by rw [← hdeg]; exact hlead
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, zero_u, Polynomial.natDegree_zero] at hdeg_f; omega
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, zero_u, Polynomial.natDegree_zero] at hdeg_g; omega
  have hfv := pell_deg_v hdeg hcf hnf (by omega)
  have hgv := pell_deg_v hdeg hcg hng (by omega)
  have hbf : HasDegBound d n f := ⟨le_of_eq hdeg_f, le_of_eq (by rw [hfv.2, hdeg_f])⟩
  have hbg : HasDegBound d m g := ⟨le_of_eq hdeg_g, le_of_eq (by rw [hgv.2, hdeg_g])⟩
  have hordP_f : ordInfPlusRing k D d a f = -(n : ℤ) := by
    rw [ordInfPlusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hf0 hbf]
    have h0 : (evalPlus D d a (2 * a)⁻¹ n f).order = 0 := by
      change (evalPlus D d a (2 * a)⁻¹ n f).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨hf_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [h0]; simp
  have hordM_f : ordInfMinusRing k D d a f = (n : ℤ) := by
    rw [ordInfMinusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hf0 hbf]
    have h0 : (evalPlus D d a (2 * a)⁻¹ n f).order = 0 := by
      change (evalPlus D d a (2 * a)⁻¹ n f).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨hf_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have hprod : (evalPlus D d a (2 * a)⁻¹ n f).order +
        (evalMinus D d a (2 * a)⁻¹ n f).order = ((2 * n : ℕ) : ENat) := by
      rw [← PowerSeries.order_mul, evalPlus_mul_evalMinus (le_of_eq hdeg) hcoeffD hinv2a hbf,
        hnf, shiftRecip_C, PowerSeries.order_mul, PowerSeries.order_X_pow,
        PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hcf)),
        add_zero]
    rw [h0, zero_add] at hprod
    rw [hprod, ENat.toNat_natCast]
    omega
  have hordP_g : ordInfPlusRing k D d a g = -(m : ℤ) := by
    rw [ordInfPlusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hg0 hbg]
    have h0 : (evalPlus D d a (2 * a)⁻¹ m g).order = 0 := by
      change (evalPlus D d a (2 * a)⁻¹ m g).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨hg_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [h0]; simp
  have hordM_g : ordInfMinusRing k D d a g = (m : ℤ) := by
    rw [ordInfMinusRing_eq_of_hasDegBound h2 hd hdeg hsq ha hlead hg0 hbg]
    have h0 : (evalPlus D d a (2 * a)⁻¹ m g).order = 0 := by
      change (evalPlus D d a (2 * a)⁻¹ m g).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨hg_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have hprod : (evalPlus D d a (2 * a)⁻¹ m g).order +
        (evalMinus D d a (2 * a)⁻¹ m g).order = ((2 * m : ℕ) : ENat) := by
      rw [← PowerSeries.order_mul, evalPlus_mul_evalMinus (le_of_eq hdeg) hcoeffD hinv2a hbg,
        hng, shiftRecip_C, PowerSeries.order_mul, PowerSeries.order_X_pow,
        PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hcg)),
        add_zero]
    rw [h0, zero_add] at hprod
    rw [hprod, ENat.toNat_natCast]
    omega
  let ginv : HypRing k D := ofConst D cg⁻¹ * conj D g
  have hginv_mul : g * ginv = 1 := by
    calc g * (ofConst D cg⁻¹ * conj D g)
      _ = ofConst D cg⁻¹ * (g * conj D g) := by ring
      _ = ofConst D cg⁻¹ * ofPoly D (Polynomial.C cg) := by rw [mul_conj, hng]
      _ = ofConst D (cg⁻¹ * cg) := by
          apply HypRing.ext <;> simp [mul_u, mul_v, ofConst_u, ofConst_v, ofPoly_u, ofPoly_v]
      _ = 1 := by
          rw [inv_mul_cancel₀ hcg]
          apply HypRing.ext <;> simp [ofConst_u, ofConst_v, one_u, one_v]
  have hginv0 : ginv ≠ 0 := fun h0 => by rw [h0, mul_zero] at hginv_mul; exact zero_ne_one hginv_mul
  have h1_ordP : ordInfPlusRing k D d a (1 : HypRing k D) = 0 := by
    have h1 : (1 : HypRing k D) = ofConst D 1 := HypRing.ext rfl rfl
    rw [h1, ordInfPlusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero]
  have h1_ordM : ordInfMinusRing k D d a (1 : HypRing k D) = 0 := by
    have h1 : (1 : HypRing k D) = ofConst D 1 := HypRing.ext rfl rfl
    rw [h1, ordInfMinusRing_ofConst h2 hd hdeg hsq ha hlead one_ne_zero]
  have hordP_ginv : ordInfPlusRing k D d a ginv = (m : ℤ) := by
    have := ordInfPlusRing_mul h2 hd hdeg hsq ha hlead hg0 hginv0
    rw [hginv_mul, h1_ordP, hordP_g] at this
    omega
  have hordM_ginv : ordInfMinusRing k D d a ginv = -(m : ℤ) := by
    have := ordInfMinusRing_mul h2 hd hdeg hsq ha hlead hg0 hginv0
    rw [hginv_mul, h1_ordM, hordM_g] at this
    omega
  let q := n / m
  let r := n % m
  have hqr : n = q * m + r := by
    dsimp only [q, r]
    rw [mul_comm]
    exact (Nat.div_add_mod n m).symm
  have hr_lt : r < m := Nat.mod_lt n hm
  let h : HypRing k D := f * ginv ^ q
  have hh0 : h ≠ 0 := mul_ne_zero hf0 (pow_ne_zero q hginv0)
  have hnorm_ginv : hnorm ginv = Polynomial.C cg⁻¹ := by
    rw [hnorm_mul, hnorm_ofConst, hnorm_conj, hng, ← map_mul]
    congr 1; field_simp [hcg]
  have hnorm_h : hnorm h = Polynomial.C (cf * (cg⁻¹) ^ q) := by
    rw [hnorm_mul, hnf, hnorm_pow, hnorm_ginv, ← map_pow, ← map_mul]
  have hch0 : cf * (cg⁻¹) ^ q ≠ 0 := mul_ne_zero hcf (pow_ne_zero q (inv_ne_zero hcg))
  have hqrZ : (n : ℤ) = (q : ℤ) * (m : ℤ) + (r : ℤ) := by exact_mod_cast hqr
  have hordP_h : ordInfPlusRing k D d a h = -(r : ℤ) := by
    rw [ordInfPlusRing_mul h2 hd hdeg hsq ha hlead hf0 (pow_ne_zero q hginv0),
      ordInfPlusRing_pow h2 hd hdeg hsq ha hlead hginv0 q, hordP_f, hordP_ginv]
    linarith
  have hordM_h : ordInfMinusRing k D d a h = (r : ℤ) := by
    rw [ordInfMinusRing_mul h2 hd hdeg hsq ha hlead hf0 (pow_ne_zero q hginv0),
      ordInfMinusRing_pow h2 hd hdeg hsq ha hlead hginv0 q, hordM_f, hordM_ginv]
    linarith
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    set M := hypDeg d h
    have hPne := evalPlus_ne_zero h2 hd hdeg hsq ha hlead hh0 (hasDegBound_hypDeg d h)
    have hMne := evalMinus_ne_zero h2 hd hdeg hsq ha hlead hh0 (hasDegBound_hypDeg d h)
    have hordP_nat : (evalPlus D d a (2 * a)⁻¹ M h).order = ((M - r : ℕ) : ENat) := by
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hPne)
      rw [← ht]
      unfold ordInfPlusRing at hordP_h
      change ((evalPlus D d a (2 * a)⁻¹ M h).order.toNat : ℤ) - (M : ℤ) = -(r : ℤ) at hordP_h
      rw [← ht, ENat.toNat_natCast] at hordP_h
      exact congrArg Nat.cast (by omega : t = M - r)
    have hordM_nat : (evalMinus D d a (2 * a)⁻¹ M h).order = ((M + r : ℕ) : ENat) := by
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hMne)
      rw [← ht]
      unfold ordInfMinusRing at hordM_h
      change ((evalMinus D d a (2 * a)⁻¹ M h).order.toNat : ℤ) - (M : ℤ) = (r : ℤ) at hordM_h
      rw [← ht, ENat.toNat_natCast] at hordM_h
      exact congrArg Nat.cast (by omega : t = M + r)
    have hrM : r ≤ M := by
      unfold ordInfPlusRing at hordP_h
      change ((evalPlus D d a (2 * a)⁻¹ M h).order.toNat : ℤ) - (M : ℤ) = -(r : ℤ) at hordP_h
      omega
    have hne_ord : (evalPlus D d a (2 * a)⁻¹ M h).order ≠ (evalMinus D d a (2 * a)⁻¹ M h).order := by
      rw [hordP_nat, hordM_nat]
      intro heq
      have := Nat.cast_injective (R := ENat) heq
      omega
    have hsum_ord : (PowerSeries.C (2 : k) * shiftRecip M h.u).order = ((M - r : ℕ) : ENat) := by
      rw [← evalPlus_add_evalMinus, PowerSeries.order_add_of_order_ne _ _ hne_ord,
        hordP_nat, hordM_nat]
      exact min_eq_left (Nat.cast_le.mpr (by omega))
    have h2ord : (PowerSeries.C (2 : k) : PowerSeries k).order = 0 :=
      PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr h2))
    rw [PowerSeries.order_mul, h2ord, zero_add] at hsum_ord
    have hhu0 : h.u ≠ 0 := by
      intro h0
      rw [h0, shiftRecip_zero, PowerSeries.order_zero] at hsum_ord
      exact (ENat.top_ne_natCast _ hsum_ord).elim
    rw [order_shiftRecip hhu0 (hasDegBound_hypDeg d h).1] at hsum_ord
    have hdeg_hu : h.u.natDegree = r := by
      have : M - h.u.natDegree = M - r := Nat.cast_injective hsum_ord
      have hle := (hasDegBound_hypDeg d h).1
      omega
    exact hmin r hr_pos hr_lt ⟨h, ⟨cf * (cg⁻¹) ^ q, hch0, hnorm_h⟩, hdeg_hu⟩
  -- Since r = 0, ordInfPlusRing h = 0 and ordInfMinusRing h = 0, so h is a nonzero constant.
  set M := hypDeg d h
  have hPne := evalPlus_ne_zero h2 hd hdeg hsq ha hlead hh0 (hasDegBound_hypDeg d h)
  have hMne := evalMinus_ne_zero h2 hd hdeg hsq ha hlead hh0 (hasDegBound_hypDeg d h)
  have hordP_M : ((M : ℕ) : ENat) ≤ (evalPlus D d a (2 * a)⁻¹ M h).order := by
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hPne)
    rw [← ht]
    unfold ordInfPlusRing at hordP_h
    change ((evalPlus D d a (2 * a)⁻¹ M h).order.toNat : ℤ) - (M : ℤ) = -(r : ℤ) at hordP_h
    rw [hr0, ← ht, ENat.toNat_natCast] at hordP_h
    exact Nat.cast_le.mpr (by omega)
  have hordM_M : ((M : ℕ) : ENat) ≤ (evalMinus D d a (2 * a)⁻¹ M h).order := by
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hMne)
    rw [← ht]
    unfold ordInfMinusRing at hordM_h
    change ((evalMinus D d a (2 * a)⁻¹ M h).order.toNat : ℤ) - (M : ℤ) = (r : ℤ) at hordM_h
    rw [hr0, ← ht, ENat.toNat_natCast] at hordM_h
    exact Nat.cast_le.mpr (by omega)
  have hhu_const : h.u.natDegree = 0 := by
    by_contra hne0
    have hhu0 : h.u ≠ 0 := fun h0 => hne0 (by rw [h0, Polynomial.natDegree_zero])
    have h2ord : (PowerSeries.C (2 : k) : PowerSeries k).order = 0 :=
      PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr h2))
    have hle : ((M : ℕ) : ENat) ≤ (shiftRecip M h.u).order := by
      have hsum : ((M : ℕ) : ENat) ≤ (evalPlus D d a (2 * a)⁻¹ M h + evalMinus D d a (2 * a)⁻¹ M h).order :=
        (le_min hordP_M hordM_M).trans (PowerSeries.min_order_le_order_add _ _)
      rw [evalPlus_add_evalMinus, PowerSeries.order_mul, h2ord, zero_add] at hsum
      exact hsum
    rw [order_shiftRecip hhu0 (hasDegBound_hypDeg d h).1] at hle
    have := Nat.cast_le.mp hle
    have hleM := (hasDegBound_hypDeg d h).1
    omega
  have hhv_zero : h.v = 0 := by
    by_contra hhv0
    have h2ord : (PowerSeries.C (2 : k) : PowerSeries k).order = 0 :=
      PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr h2))
    have hsqrt_ord : (sqrtRecip D d a (2 * a)⁻¹).order = 0 := by
      change (sqrtRecip D d a (2 * a)⁻¹).order = ((0 : ℕ) : ENat)
      rw [PowerSeries.order_eq_nat]
      exact ⟨by simp [coeff_sqrtRecip, sqrtRecipCoeff_zero, ha], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have hle : ((M : ℕ) : ENat) ≤ (shiftRecip (M - d) h.v).order := by
      have hsub : ((M : ℕ) : ENat) ≤ (evalPlus D d a (2 * a)⁻¹ M h - evalMinus D d a (2 * a)⁻¹ M h).order := by
        rw [sub_eq_add_neg]
        refine (le_min hordP_M ?_).trans (PowerSeries.min_order_le_order_add _ _)
        rw [PowerSeries.order_neg]
        exact hordM_M
      rw [evalPlus_sub_evalMinus, PowerSeries.order_mul, PowerSeries.order_mul,
        h2ord, hsqrt_ord, zero_add, add_zero] at hsub
      exact hsub
    have hv_le : h.v.natDegree ≤ M - d := Nat.le_sub_of_add_le (hasDegBound_hypDeg d h).2
    rw [order_shiftRecip hhv0 hv_le] at hle
    have := Nat.cast_le.mp hle
    have hdM : d ≤ M := by have := (hasDegBound_hypDeg d h).2; omega
    omega
  let lam : k := h.u.coeff 0
  have hh_eq : h = ofConst D lam := by
    apply HypRing.ext
    · rw [ofConst_u]
      exact Polynomial.eq_C_of_natDegree_eq_zero hhu_const
    · rw [ofConst_v, hhv_zero]
  have hlam0 : lam ≠ 0 := fun h0 => hh0 (by
    rw [hh_eq, h0]
    apply HypRing.ext <;> simp [ofConst_u, ofConst_v, zero_u, zero_v])
  have hf_eq : f = ofConst D lam * g ^ q := by
    calc f = f * (g * ginv) ^ q := by rw [hginv_mul, one_pow, mul_one]
      _ = (f * ginv ^ q) * g ^ q := by rw [mul_pow]; ring
      _ = h * g ^ q := rfl
      _ = ofConst D lam * g ^ q := by rw [hh_eq]
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hqz, zero_mul, hr0, add_zero] at hqr
    omega
  exact ⟨q, lam, hq1, by rw [hqr, hr0, add_zero], hlam0, hf_eq⟩

end ModPReduction

/-! ### Section 6: Hensel lifting in `HypRing ℤ_[p] D` and descent to `ℚ` -/

section HenselAndDescent

variable {p : ℕ} [Fact p.Prime]

/-- Congruence modulo `p^r` on polynomials over `ℤ_[p]`. -/
def PolyModPow (p r : ℕ) [Fact p.Prime] (P Q : ℤ_[p][X]) : Prop :=
  ∀ i : ℕ, (p : ℤ_[p]) ^ r ∣ (P - Q).coeff i

/-- Congruence modulo `p^r` on `HypRing ℤ_[p] D`. -/
def HypModPow (p r : ℕ) [Fact p.Prime] {D : ℤ_[p][X]} (x y : HypRing ℤ_[p] D) : Prop :=
  PolyModPow p r x.u y.u ∧ PolyModPow p r x.v y.v

lemma padicInt_toZMod_eq_zero_iff (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma padicInt_toZMod_map_poly_eq_zero_iff (P : ℤ_[p][X]) :
    P.map PadicInt.toZMod = 0 ↔ ∀ i, (p : ℤ_[p]) ∣ P.coeff i := by
  constructor
  · intro h i
    have hi := congrArg (fun Q : (ZMod p)[X] => Q.coeff i) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
    exact (padicInt_toZMod_eq_zero_iff _).mp hi
  · intro h
    ext i
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact (padicInt_toZMod_eq_zero_iff _).mpr (h i)

lemma polyModPow_iff_exists {r : ℕ} {P Q : ℤ_[p][X]} :
    PolyModPow p r P Q ↔ ∃ R : ℤ_[p][X], P - Q = Polynomial.C ((p : ℤ_[p]) ^ r) * R := by
  constructor
  · intro h
    choose q hq using h
    let R : ℤ_[p][X] := ∑ i ∈ (P - Q).support, Polynomial.C (q i) * Polynomial.X ^ i
    refine ⟨R, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul]
    dsimp only [R]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ (P - Q).support
    · rw [Finset.sum_eq_single i]
      · simp [hq i]
      · intro j _ hji; rw [if_neg (Ne.symm hji)]
      · intro hni; exact absurd hi hni
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]
        exact Polynomial.notMem_support_iff.mp hi
      · intro j hj; rw [if_neg (fun heq : i = j => hi (heq ▸ hj))]
  · rintro ⟨R, hR⟩ i
    rw [hR, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _

lemma polyModPow_iff_exists_deg {r M : ℕ} {P Q : ℤ_[p][X]}
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ M) :
    PolyModPow p r P Q ↔
      ∃ R : ℤ_[p][X], R.natDegree ≤ M ∧ P - Q = Polynomial.C ((p : ℤ_[p]) ^ r) * R := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := polyModPow_iff_exists.mp h
    have hp0 : (p : ℤ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hdeg : R.natDegree ≤ M := by
      have h1 : (P - Q).natDegree ≤ M := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
      rw [hR, Polynomial.natDegree_C_mul hp0] at h1
      exact h1
    exact ⟨R, hdeg, hR⟩
  · rintro ⟨R, _, hR⟩
    exact polyModPow_iff_exists.mpr ⟨R, hR⟩

lemma hypModPow_iff_exists {D : ℤ_[p][X]} {r : ℕ} {x y : HypRing ℤ_[p] D} :
    HypModPow p r x y ↔ ∃ z : HypRing ℤ_[p] D, x - y = ofConst D ((p : ℤ_[p]) ^ r) * z := by
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨Ru, hRu⟩ := polyModPow_iff_exists.mp hu
    obtain ⟨Rv, hRv⟩ := polyModPow_iff_exists.mp hv
    refine ⟨⟨Ru, Rv⟩, ?_⟩
    apply HypRing.ext
    · rw [sub_u, ofConst_mul_u]; exact hRu
    · rw [sub_v, ofConst_mul_v]; exact hRv
  · rintro ⟨z, hz⟩
    refine ⟨polyModPow_iff_exists.mpr ⟨z.u, ?_⟩, polyModPow_iff_exists.mpr ⟨z.v, ?_⟩⟩
    · have h0 := congrArg HypRing.u hz; rw [sub_u, ofConst_mul_u] at h0; exact h0
    · have h0 := congrArg HypRing.v hz; rw [sub_v, ofConst_mul_v] at h0; exact h0

lemma hypModPow_hnorm {D : ℤ_[p][X]} {r : ℕ} {x y : HypRing ℤ_[p] D}
    (h : HypModPow p r x y) : PolyModPow p r (hnorm x) (hnorm y) := by
  obtain ⟨z, hz⟩ := hypModPow_iff_exists.mp h
  have hxy : x = y + ofConst D ((p : ℤ_[p]) ^ r) * z := by rw [add_comm]; exact eq_add_of_sub_eq hz
  rw [polyModPow_iff_exists]
  have hxu : x.u = y.u + Polynomial.C ((p : ℤ_[p]) ^ r) * z.u := by
    have h0 := congrArg HypRing.u hxy; rw [add_u, ofConst_mul_u] at h0; exact h0
  have hxv : x.v = y.v + Polynomial.C ((p : ℤ_[p]) ^ r) * z.v := by
    have h0 := congrArg HypRing.v hxy; rw [add_v, ofConst_mul_v] at h0; exact h0
  refine ⟨2 * y.u * z.u + Polynomial.C ((p : ℤ_[p]) ^ r) * z.u ^ 2 -
      D * (2 * y.v * z.v + Polynomial.C ((p : ℤ_[p]) ^ r) * z.v ^ 2), ?_⟩
  rw [hnorm, hnorm, hxu, hxv]
  ring

/-- Step 5a: If `P^k ≡ C c [mod p^r]` with `k` and `c` units in `ℤ_[p]`, then `P ≡ C c_r [mod p^r]`. -/
lemma poly_const_mod_pow_of_pow_const {k r : ℕ} {P : ℤ_[p][X]} {c : ℤ_[p]}
    (hk : 1 ≤ k) (hk_unit : IsUnit (k : ℤ_[p])) (hc_unit : IsUnit c)
    (hr : 1 ≤ r) (hPk : PolyModPow p r (P ^ k) (Polynomial.C c)) :
    ∃ cr : ℤ_[p], PolyModPow p r P (Polynomial.C cr) := by
  have hmain : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∃ cj : ℤ_[p], PolyModPow p j P (Polynomial.C cj) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjr
      by_cases hj0 : j = 0
      · subst hj0
        have hP1 : PolyModPow p 1 (P ^ k) (Polynomial.C c) := fun i =>
          dvd_trans (pow_dvd_pow (p : ℤ_[p]) hr) (hPk i)
        have hmap : (P.map PadicInt.toZMod) ^ k = Polynomial.C (PadicInt.toZMod c) := by
          rw [← Polynomial.map_pow, ← Polynomial.map_C]
          apply sub_eq_zero.mp
          rw [← Polynomial.map_sub, padicInt_toZMod_map_poly_eq_zero_iff]
          intro i
          simpa using hP1 i
        have hcz : PadicInt.toZMod c ≠ 0 := by
          intro h0
          exact (padicInt_isUnit_iff_not_dvd c).mp hc_unit ((padicInt_toZMod_eq_zero_iff c).mp h0)
        have hdeg0 : (P.map PadicInt.toZMod).natDegree = 0 := by
          have := congrArg Polynomial.natDegree hmap
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at this
          have hk0 : k ≠ 0 := by omega
          exact (mul_eq_zero.mp this).resolve_left hk0
        have hPbar : P.map PadicInt.toZMod = Polynomial.C ((P.map PadicInt.toZMod).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        refine ⟨P.coeff 0, ?_⟩
        intro i
        rw [pow_one, ← padicInt_toZMod_eq_zero_iff, ← Polynomial.coeff_map,
          Polynomial.map_sub, Polynomial.map_C, hPbar, Polynomial.coeff_map]
        simp
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        obtain ⟨cj, hcj⟩ := ih hj1 (by omega)
        obtain ⟨Q, hQ⟩ := polyModPow_iff_exists.mp hcj
        have hP_eq : P = Polynomial.C cj + Polynomial.C ((p : ℤ_[p]) ^ j) * Q := by
          rw [add_comm]; exact eq_add_of_sub_eq hQ
        have hbinom : PolyModPow p (j + 1) (P ^ k)
            (Polynomial.C (cj ^ k) + Polynomial.C ((k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1)) * Q) := by
          rw [hP_eq]
          clear hP_eq hQ hcj hPk
          have hind : ∀ s : ℕ, 1 ≤ s →
              ∃ W : ℤ_[p][X], (Polynomial.C cj + Polynomial.C ((p : ℤ_[p]) ^ j) * Q) ^ s -
                (Polynomial.C (cj ^ s) + Polynomial.C ((s : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (s - 1)) * Q) =
                Polynomial.C ((p : ℤ_[p]) ^ (j + 1)) * W := by
            intro s hs
            induction s with
            | zero => omega
            | succ s ihs =>
              by_cases hs0 : s = 0
              · subst hs0
                refine ⟨0, ?_⟩
                simp
              · obtain ⟨W, hW⟩ := ihs (Nat.pos_of_ne_zero hs0)
                have hpow_le : ∃ t : ℤ_[p], (p : ℤ_[p]) ^ (2 * j) = (p : ℤ_[p]) ^ (j + 1) * t := by
                  refine ⟨(p : ℤ_[p]) ^ (2 * j - (j + 1)), ?_⟩
                  rw [← pow_add, Nat.add_sub_cancel' (by omega)]
                obtain ⟨t, ht⟩ := hpow_le
                have hW' : (Polynomial.C cj + Polynomial.C ((p : ℤ_[p]) ^ j) * Q) ^ s =
                    Polynomial.C (cj ^ s) + Polynomial.C ((s : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (s - 1)) * Q +
                    Polynomial.C ((p : ℤ_[p]) ^ (j + 1)) * W :=
                  (eq_add_of_sub_eq hW).trans (add_comm _ _)
                refine ⟨W * (Polynomial.C cj + Polynomial.C ((p : ℤ_[p]) ^ j) * Q) +
                    Polynomial.C (t * (s : ℤ_[p]) * cj ^ (s - 1)) * Q ^ 2, ?_⟩
                rw [pow_succ, hW', Nat.add_sub_cancel]
                have hcs : cj ^ s = cj ^ (s - 1) * cj := by
                  cases s with
                  | zero => omega
                  | succ s' => simp [pow_succ]
                have hC_p2 : Polynomial.C ((p : ℤ_[p]) ^ j) * Polynomial.C ((p : ℤ_[p]) ^ j) =
                    Polynomial.C ((p : ℤ_[p]) ^ (j + 1)) * Polynomial.C t := by
                  rw [← map_mul, ← map_mul, ← pow_add, ← two_mul, ht]
                have h1 : Polynomial.C (cj ^ (s + 1)) = Polynomial.C (cj ^ s) * Polynomial.C cj := by
                  rw [pow_succ, map_mul]
                have h2 : Polynomial.C (((s + 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ s) =
                    Polynomial.C (s : ℤ_[p]) * Polynomial.C ((p : ℤ_[p]) ^ j) * Polynomial.C (cj ^ (s - 1)) * Polynomial.C cj +
                    Polynomial.C ((p : ℤ_[p]) ^ j) * Polynomial.C (cj ^ s) := by
                  rw [Nat.cast_succ, hcs]
                  simp only [add_mul, one_mul, map_add, map_mul]
                  ring
                have h3 : Polynomial.C ((s : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (s - 1)) =
                    Polynomial.C (s : ℤ_[p]) * Polynomial.C ((p : ℤ_[p]) ^ j) * Polynomial.C (cj ^ (s - 1)) := by
                  simp only [map_mul]
                have h4 : Polynomial.C (t * (s : ℤ_[p]) * cj ^ (s - 1)) =
                    Polynomial.C t * Polynomial.C (s : ℤ_[p]) * Polynomial.C (cj ^ (s - 1)) := by
                  simp only [map_mul]
                rw [h1, h2, h3, h4]
                linear_combination (Polynomial.C (s : ℤ_[p]) * Polynomial.C (cj ^ (s - 1)) * Q ^ 2) * hC_p2
          obtain ⟨W, hW⟩ := hind k hk
          exact polyModPow_iff_exists.mpr ⟨W, hW⟩
        have hPkj1 : PolyModPow p (j + 1) (P ^ k) (Polynomial.C c) := fun i =>
          dvd_trans (pow_dvd_pow (p : ℤ_[p]) hjr) (hPk i)
        have hdiff : PolyModPow p (j + 1)
            (Polynomial.C (cj ^ k - c) + Polynomial.C ((k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1)) * Q) 0 := by
          intro i
          have h1 := hbinom i
          have h2 := hPkj1 i
          have h3 := dvd_sub h2 h1
          have heq : (P ^ k - Polynomial.C c) -
              (P ^ k - (Polynomial.C (cj ^ k) +
                Polynomial.C ((k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1)) * Q)) =
              (Polynomial.C (cj ^ k - c) +
                Polynomial.C ((k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1)) * Q) - 0 := by
            simp only [map_sub, sub_zero]; ring
          rwa [← Polynomial.coeff_sub, heq] at h3
        -- For every i ≥ 1, p^(j+1) divides k * p^j * cj^(k-1) * Q.coeff i, so p divides Q.coeff i!
        have hcj_u : IsUnit cj := by
          have h0 := hdiff 0
          simp only [sub_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
            Polynomial.coeff_C_mul] at h0
          have hp_dvd_sub : (p : ℤ_[p]) ∣ (cj ^ k - c) := by
            have h1 : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (j + 1) := dvd_pow_self _ (by omega)
            have h2 : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ j := dvd_pow_self _ (by omega)
            have h3 := dvd_trans h1 h0
            have h4 : (p : ℤ_[p]) ∣ (k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1) * Q.coeff 0 := by
              have : (k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1) * Q.coeff 0 =
                  (p : ℤ_[p]) ^ j * ((k : ℤ_[p]) * cj ^ (k - 1) * Q.coeff 0) := by ring
              rw [this]; exact dvd_mul_of_dvd_left h2 _
            simpa using dvd_sub h3 h4
          have hck_unit : IsUnit (cj ^ k) := by
            rw [padicInt_isUnit_iff_not_dvd]
            intro hck_dvd
            have hc_dvd : (p : ℤ_[p]) ∣ c := by simpa using dvd_sub hck_dvd hp_dvd_sub
            exact (padicInt_isUnit_iff_not_dvd c).mp hc_unit hc_dvd
          exact (isUnit_pow_iff (by omega)).mp hck_unit
        have hku : IsUnit ((k : ℤ_[p]) * cj ^ (k - 1)) := hk_unit.mul (hcj_u.pow (k - 1))
        have hQ_dvd : ∀ i, 1 ≤ i → (p : ℤ_[p]) ∣ Q.coeff i := by
          intro i hi
          have hdi := hdiff i
          simp only [sub_zero, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega : i ≠ 0),
            zero_add, Polynomial.coeff_C_mul] at hdi
          have hpj0 : (p : ℤ_[p]) ^ j ≠ 0 :=
            pow_ne_zero j (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
          have hrew : (k : ℤ_[p]) * (p : ℤ_[p]) ^ j * cj ^ (k - 1) * Q.coeff i =
              (p : ℤ_[p]) ^ j * ((k : ℤ_[p]) * cj ^ (k - 1) * Q.coeff i) := by ring
          rw [hrew, pow_succ] at hdi
          have hp_dvd_mul : (p : ℤ_[p]) ∣ (k : ℤ_[p]) * cj ^ (k - 1) * Q.coeff i :=
            (mul_dvd_mul_iff_left hpj0).mp hdi
          exact hku.dvd_mul_left.mp hp_dvd_mul
        refine ⟨cj + (p : ℤ_[p]) ^ j * Q.coeff 0, ?_⟩
        intro i
        rw [hP_eq]
        have heq : (Polynomial.C cj + Polynomial.C ((p : ℤ_[p]) ^ j) * Q -
            Polynomial.C (cj + (p : ℤ_[p]) ^ j * Q.coeff 0)).coeff i =
            (p : ℤ_[p]) ^ j * (Q.coeff i - if i = 0 then Q.coeff 0 else 0) := by
          simp only [map_add, map_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C]
          split_ifs <;> ring
        rw [heq, pow_succ]
        refine mul_dvd_mul_left ((p : ℤ_[p]) ^ j) ?_
        by_cases hi : i = 0
        · simp [hi]
        · rw [if_neg hi, sub_zero]
          exact hQ_dvd i (Nat.pos_of_ne_zero hi)
  exact hmain r hr le_rfl

/-- Step 5b: If `F.coeff 0` is a unit and `p^r` divides `(F * G).coeff i` for all `i < N`,
then `p^r` divides `G.coeff i` for all `i < N`. -/
lemma coeff_dvd_of_mul_coeff_dvd {F G : PowerSeries ℤ_[p]} {r N : ℕ}
    (hF0 : IsUnit (PowerSeries.coeff 0 F))
    (hFG : ∀ i < N, (p : ℤ_[p]) ^ r ∣ PowerSeries.coeff i (F * G)) :
    ∀ i < N, (p : ℤ_[p]) ^ r ∣ PowerSeries.coeff i G := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h0 := hFG i hi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h0
    have hsum : (p : ℤ_[p]) ^ r ∣ ∑ k ∈ Finset.range i,
        PowerSeries.coeff (k + 1) F * PowerSeries.coeff (i - (k + 1)) G := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact dvd_mul_of_dvd_right (ih (i - (k + 1)) (by omega) (by omega)) _
    have hsub := dvd_sub h0 hsum
    rw [add_sub_cancel_left, Nat.sub_zero] at hsub
    exact hF0.dvd_mul_left.mp hsub

/-- Step 5c: If `p^r ∣ G.coeff i` for all `i < L` (`r ≥ 1`, `k ≥ 2`), then
`p^(r+1) ∣ (G^k).coeff i` for all `i < (k - 1) * L`. -/
lemma pow_coeff_dvd_of_low_coeff_dvd {G : PowerSeries ℤ_[p]} {r k L : ℕ}
    (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hG : ∀ i < L, (p : ℤ_[p]) ^ r ∣ PowerSeries.coeff i G) :
    ∀ i < (k - 1) * L, (p : ℤ_[p]) ^ (r + 1) ∣ PowerSeries.coeff i (G ^ k) := by
  let A : PowerSeries ℤ_[p] := PowerSeries.mk fun i => if i < L then PowerSeries.coeff i G else 0
  let B : PowerSeries ℤ_[p] := PowerSeries.mk fun i => if L ≤ i then PowerSeries.coeff i G else 0
  have hGAB : G = A + B := by
    ext i
    simp only [A, B, map_add, PowerSeries.coeff_mk]
    by_cases hi : i < L
    · have hge : ¬ L ≤ i := by omega
      simp [hi, hge]
    · have hge : L ≤ i := by omega
      simp [hi, hge]
  have hA_dvd : ∀ i, (p : ℤ_[p]) ^ r ∣ PowerSeries.coeff i A := by
    intro i
    simp only [A, PowerSeries.coeff_mk]
    split_ifs with hi
    · exact hG i hi
    · exact dvd_zero _
  have hA_mul_dvd : ∀ (F : PowerSeries ℤ_[p]) (m : ℕ), 2 ≤ m →
      ∀ i, (p : ℤ_[p]) ^ (r + 1) ∣ PowerSeries.coeff i (A ^ m * F) := by
    intro F m hm i
    have hA_factor : ∃ A' : PowerSeries ℤ_[p], A = PowerSeries.C ((p : ℤ_[p]) ^ r) * A' := by
      choose q hq using hA_dvd
      refine ⟨PowerSeries.mk q, ?_⟩
      ext j
      have h1 := hq j
      simp only [A, PowerSeries.coeff_mk] at h1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact h1
    obtain ⟨A', hA'⟩ := hA_factor
    rw [hA']
    rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_C_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) (by nlinarith)) _
  have hB_low : ∀ m : ℕ, ∀ i < m * L, PowerSeries.coeff i (B ^ m) = 0 := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases h1 : q.1 < m * L
      · rw [ih q.1 h1, zero_mul]
      · have h2 : q.2 < L := by
          rw [Nat.succ_mul] at hi
          omega
        simp only [B, PowerSeries.coeff_mk, if_neg (not_le_of_gt h2), mul_zero]
  intro i hi
  rw [hGAB, add_pow, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  rw [Finset.mem_range] at hm
  by_cases hm2 : 2 ≤ m
  · have heq : A ^ m * B ^ (k - m) * ↑(k.choose m) = A ^ m * (B ^ (k - m) * ↑(k.choose m)) := by ring
    rw [heq]
    exact hA_mul_dvd _ m hm2 i
  · have hkm : k - 1 ≤ k - m := by omega
    have hi' : i < (k - m) * L := lt_of_lt_of_le hi (Nat.mul_le_mul_right L hkm)
    have hzero : PowerSeries.coeff i (A ^ m * B ^ (k - m) * ((k.choose m : ℕ) : PowerSeries ℤ_[p])) = 0 := by
      have hre : A ^ m * B ^ (k - m) * ((k.choose m : ℕ) : PowerSeries ℤ_[p]) =
          B ^ (k - m) * (A ^ m * ((k.choose m : ℕ) : PowerSeries ℤ_[p])) := by ring
      rw [hre, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [hB_low (k - m) q.1 (by omega), zero_mul]
    rw [hzero]
    exact dvd_zero _

/-- Lift a polynomial over `ZMod p` to `ℤ_[p][X]` preserving degree bound. -/
def liftPolyToPadic (P : (ZMod p)[X]) : ℤ_[p][X] :=
  ∑ i ∈ P.support, Polynomial.C (((P.coeff i).val : ℕ) : ℤ_[p]) * Polynomial.X ^ i

lemma liftPolyToPadic_map (P : (ZMod p)[X]) :
    (liftPolyToPadic P).map PadicInt.toZMod = P := by
  ext i
  rw [Polynomial.coeff_map]
  dsimp only [liftPolyToPadic]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, map_natCast, ZMod.natCast_zmod_val]
    · intro j _ hji; rw [if_neg (Ne.symm hji)]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    · rw [map_zero]
      exact (Polynomial.notMem_support_iff.mp hi).symm
    · intro j hj; rw [if_neg (fun heq : i = j => hi (heq ▸ hj))]

lemma liftPolyToPadic_natDegree_le (P : (ZMod p)[X]) :
    (liftPolyToPadic P).natDegree ≤ P.natDegree := by
  dsimp only [liftPolyToPadic]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Polynomial.le_natDegree_of_mem_supp i hi

/-- Lift an element of `HypRing (ZMod p) D̄` to `HypRing ℤ_[p] D` preserving degree bound. -/
def liftHypToPadic {D : ℤ_[p][X]} (x : HypRing (ZMod p) (D.map PadicInt.toZMod)) :
    HypRing ℤ_[p] D :=
  ⟨liftPolyToPadic x.u, liftPolyToPadic x.v⟩

lemma liftHypToPadic_map {D : ℤ_[p][X]} (x : HypRing (ZMod p) (D.map PadicInt.toZMod)) :
    mapHyp PadicInt.toZMod D (liftHypToPadic x) = x := by
  apply HypRing.ext <;> simp [mapHyp_u, mapHyp_v, liftHypToPadic, liftPolyToPadic_map]

lemma liftHypToPadic_hasDegBound {D : ℤ_[p][X]} {d M : ℕ}
    {x : HypRing (ZMod p) (D.map PadicInt.toZMod)} (hx : HasDegBound d M x) :
    HasDegBound d M (liftHypToPadic x) := by
  exact ⟨(liftPolyToPadic_natDegree_le x.u).trans hx.1,
    (Nat.add_le_add_right (liftPolyToPadic_natDegree_le x.v) d).trans hx.2⟩

/-- Binomial expansion in `HypRing ℤ_[p] D` modulo `p^(r+1)` for `r ≥ 1`. -/
lemma hyp_add_pow_mod {D : ℤ_[p][X]} {r : ℕ} (hr : 1 ≤ r) (gr delta : HypRing ℤ_[p] D) :
    ∀ s : ℕ, 1 ≤ s →
      ∃ T : HypRing ℤ_[p] D,
        (gr + ofConst D ((p : ℤ_[p]) ^ r) * delta) ^ s -
          (gr ^ s + ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (s : ℤ_[p]) * gr ^ (s - 1) * delta)) =
        ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ihs =>
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨0, ?_⟩
      simp [map_one]
    · obtain ⟨T, hT⟩ := ihs (Nat.pos_of_ne_zero hs0)
      have hpow_le : ∃ t : ℤ_[p], (p : ℤ_[p]) ^ (2 * r) = (p : ℤ_[p]) ^ (r + 1) * t := by
        refine ⟨(p : ℤ_[p]) ^ (2 * r - (r + 1)), ?_⟩
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      obtain ⟨t, ht⟩ := hpow_le
      have hT' : (gr + ofConst D ((p : ℤ_[p]) ^ r) * delta) ^ s =
          gr ^ s + ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (s : ℤ_[p]) * gr ^ (s - 1) * delta) +
          ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T :=
        (eq_add_of_sub_eq hT).trans (add_comm _ _)
      refine ⟨T * (gr + ofConst D ((p : ℤ_[p]) ^ r) * delta) +
          ofConst D t * ofConst D (s : ℤ_[p]) * gr ^ (s - 1) * delta ^ 2, ?_⟩
      rw [pow_succ, hT', Nat.add_sub_cancel]
      have hgs1 : gr ^ (s + 1) = gr ^ s * gr := pow_succ gr s
      have hgs : gr ^ s = gr ^ (s - 1) * gr := by
        cases s with
        | zero => omega
        | succ s' => simp [pow_succ]
      have hC_p2 : ofConst D ((p : ℤ_[p]) ^ r) * ofConst D ((p : ℤ_[p]) ^ r) =
          ofConst D ((p : ℤ_[p]) ^ (r + 1)) * ofConst D t := by
        rw [← map_mul, ← map_mul, ← pow_add, ← two_mul, ht]
      have hcast_s : ofConst D ((s + 1 : ℕ) : ℤ_[p]) = ofConst D (s : ℤ_[p]) + 1 := by
        rw [Nat.cast_succ, map_add, map_one]
      rw [hgs1, hcast_s, hgs]
      linear_combination (ofConst D (s : ℤ_[p]) * gr ^ (s - 1) * delta ^ 2) * hC_p2

/-- Power difference in `HypRing ℤ_[p] D` modulo `p^r`. -/
lemma hyp_add_pow_sub_mod {D : ℤ_[p][X]} {r : ℕ} (x z : HypRing ℤ_[p] D) (k : ℕ) :
    ∃ w : HypRing ℤ_[p] D,
      (x + ofConst D ((p : ℤ_[p]) ^ r) * z) ^ k - x ^ k =
        ofConst D ((p : ℤ_[p]) ^ r) * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w * (x + ofConst D ((p : ℤ_[p]) ^ r) * z) + x ^ s * z, ?_⟩
    calc (x + ofConst D ((p : ℤ_[p]) ^ r) * z) ^ (s + 1) - x ^ (s + 1)
      _ = ((x + ofConst D ((p : ℤ_[p]) ^ r) * z) ^ s - x ^ s) *
            (x + ofConst D ((p : ℤ_[p]) ^ r) * z) +
          ofConst D ((p : ℤ_[p]) ^ r) * (x ^ s * z) := by
          rw [pow_succ, pow_succ]; ring
      _ = ofConst D ((p : ℤ_[p]) ^ r) *
            (w * (x + ofConst D ((p : ℤ_[p]) ^ r) * z) + x ^ s * z) := by rw [hw]; ring

/-- Step 5d + 5e: Single Hensel lifting step from `mod p^r` to `mod p^(r+1)`. -/
lemma hensel_step {D : ℤ_[p][X]} {d m k r : ℕ} {a inv2a cf : ℤ_[p]}
    (hp2 : p ≠ 2) (hd : 0 < d) (hD_deg : D.natDegree ≤ 2 * d)
    (hD_deg_p : (D.map PadicInt.toZMod).natDegree = 2 * d)
    (hD_sq_p : Squarefree (D.map PadicInt.toZMod))
    (hD_coeff : D.coeff (2 * d) = a ^ 2) (hinv2a : inv2a * (2 * a) = 1)
    (ha_unit : IsUnit a) (hcf_unit : IsUnit cf)
    (hm : 0 < m) (hk : 2 ≤ k) (hk_unit : IsUnit (k : ℤ_[p])) (hr : 1 ≤ r)
    (f : HypRing ℤ_[p] D) (hf_deg : HasDegBound d (k * m) f)
    (hf_norm : hnorm f = Polynomial.C cf)
    (hf_G_zero : ∀ i < 2 * k * m, PowerSeries.coeff i (evalMinus D d a inv2a (k * m) f) = 0)
    (gbar : HypRing (ZMod p) (D.map PadicInt.toZMod))
    {cgbar : ZMod p} (hcgbar : cgbar ≠ 0) (hngbar : hnorm gbar = Polynomial.C cgbar)
    (hgbar_deg : gbar.u.natDegree = m)
    (hgbar_pos : PowerSeries.coeff 0
      (evalPlus (D.map PadicInt.toZMod) d (PadicInt.toZMod a) (PadicInt.toZMod inv2a) m gbar) ≠ 0)
    (gr : HypRing ℤ_[p] D) (hgr_deg : HasDegBound d m gr)
    (hgr_red : mapHyp PadicInt.toZMod D gr = gbar)
    (hgr_pow : HypModPow p r (gr ^ k) f) :
    ∃ gr1 : HypRing ℤ_[p] D,
      HasDegBound d m gr1 ∧
      mapHyp PadicInt.toZMod D gr1 = gbar ∧
      HypModPow p r gr1 gr ∧
      HypModPow p (r + 1) (gr1 ^ k) f := by
  have hp : p.Prime := Fact.out
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have ha_p : PadicInt.toZMod a ≠ 0 := by
    intro h0
    exact (padicInt_isUnit_iff_not_dvd a).mp ha_unit ((padicInt_toZMod_eq_zero_iff a).mp h0)
  have hinv_p : PadicInt.toZMod inv2a = (2 * PadicInt.toZMod a)⁻¹ := by
    have h1 : PadicInt.toZMod inv2a * (2 * PadicInt.toZMod a) = 1 := by
      have := congrArg PadicInt.toZMod hinv2a
      simpa [map_mul, map_ofNat] using this
    exact eq_inv_of_mul_eq_one_left h1
  have hDp_lead : (D.map PadicInt.toZMod).leadingCoeff = (PadicInt.toZMod a) ^ 2 := by
    rw [Polynomial.leadingCoeff, hD_deg_p, Polynomial.coeff_map, hD_coeff, map_pow]
  -- Step 5a: hnorm gr ≡ C cr [mod p^r].
  have hnorm_pow_mod : PolyModPow p r ((hnorm gr) ^ k) (Polynomial.C cf) := by
    rw [← hnorm_pow, ← hf_norm]
    exact hypModPow_hnorm hgr_pow
  obtain ⟨cr, hcr⟩ := poly_const_mod_pow_of_pow_const (by omega) hk_unit hcf_unit hr hnorm_pow_mod
  -- Step 5b: p^r divides (evalMinus m gr).coeff i for all i < 2 * m.
  have hFr0_unit : IsUnit (PowerSeries.coeff 0 (evalPlus D d a inv2a m gr)) := by
    rw [padicInt_isUnit_iff_not_dvd, ← padicInt_toZMod_eq_zero_iff]
    rw [← PowerSeries.coeff_map, evalPlus_map, hgr_red]
    exact hgbar_pos
  have hGr_low : ∀ i < 2 * m, (p : ℤ_[p]) ^ r ∣ PowerSeries.coeff i (evalMinus D d a inv2a m gr) := by
    refine coeff_dvd_of_mul_coeff_dvd hFr0_unit fun i hi => ?_
    rw [evalPlus_mul_evalMinus hD_deg hD_coeff hinv2a hgr_deg, coeff_shiftRecip]
    by_cases hle : i ≤ 2 * m
    · rw [if_pos hle]
      have hc0 : (Polynomial.C cr).coeff (2 * m - i) = 0 := by
        rw [Polynomial.coeff_C, if_neg (by omega)]
      have hdvd := hcr (2 * m - i)
      rwa [Polynomial.coeff_sub, hc0, sub_zero] at hdvd
    · rw [if_neg hle]; exact dvd_zero _
  -- Step 5c: p^(r+1) divides (evalMinus (k*m) (gr^k)).coeff i for all i < 2*(k-1)*m.
  have hGrk_low : ∀ i < 2 * (k - 1) * m,
      (p : ℤ_[p]) ^ (r + 1) ∣ PowerSeries.coeff i (evalMinus D d a inv2a (k * m) (gr ^ k)) := by
    rw [evalMinus_pow hD_deg hD_coeff hinv2a (by omega) hgr_deg]
    have hmul_eq : 2 * (k - 1) * m = (k - 1) * (2 * m) := by ring
    rw [hmul_eq]
    exact pow_coeff_dvd_of_low_coeff_dvd hr hk hGr_low
  -- Write f - gr^k = p^r * E with degree bound k*m.
  have hgrk_deg : HasDegBound d (k * m) (gr ^ k) := hasDegBound_pow hD_deg (by omega) hgr_deg
  have hsub_mod : HypModPow p r f (gr ^ k) := by
    obtain ⟨z, hz⟩ := hypModPow_iff_exists.mp hgr_pow
    refine hypModPow_iff_exists.mpr ⟨-z, ?_⟩
    rw [mul_neg, ← hz, neg_sub]
  obtain ⟨Eu, hEu_deg, hEu_eq⟩ := (polyModPow_iff_exists_deg hf_deg.1 hgrk_deg.1).mp hsub_mod.1
  have hdm : d ≤ k * m := by have := hf_deg.2; omega
  obtain ⟨Ev, hEv_deg, hEv_eq⟩ := (polyModPow_iff_exists_deg
    (Nat.le_sub_of_add_le hf_deg.2) (Nat.le_sub_of_add_le hgrk_deg.2)).mp hsub_mod.2
  let E : HypRing ℤ_[p] D := ⟨Eu, Ev⟩
  have hE_deg : HasDegBound d (k * m) E := ⟨hEu_deg, by dsimp only [E]; omega⟩
  have hE_eq : f - gr ^ k = ofConst D ((p : ℤ_[p]) ^ r) * E := by
    apply HypRing.ext
    · rw [sub_u, ofConst_mul_u]; exact hEu_eq
    · rw [sub_v, ofConst_mul_v]; exact hEv_eq
  -- Modulo p, evalMinus (k*m) Ebar vanishes for i < 2*(k-1)*m.
  let Dbar := D.map PadicInt.toZMod
  let abar := PadicInt.toZMod a
  let Ebar : HypRing (ZMod p) Dbar := mapHyp PadicInt.toZMod D E
  have hEbar_low : ∀ i < 2 * (k - 1) * m,
      PowerSeries.coeff i (evalMinus Dbar d abar (2 * abar)⁻¹ (k * m) Ebar) = 0 := by
    intro i hi
    rw [← hinv_p, ← evalMinus_map, PowerSeries.coeff_map, padicInt_toZMod_eq_zero_iff]
    have hdiff_ev : PowerSeries.C ((p : ℤ_[p]) ^ r) * evalMinus D d a inv2a (k * m) E =
        evalMinus D d a inv2a (k * m) f - evalMinus D d a inv2a (k * m) (gr ^ k) := by
      rw [← evalMinus_ofConst_mul, ← hE_eq, evalMinus_sub]
    have hci := congrArg (PowerSeries.coeff i) hdiff_ev
    have hi_lt : i < 2 * k * m := by
      have hle : 2 * (k - 1) * m ≤ 2 * k * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 (Nat.sub_le k 1))
      omega
    rw [PowerSeries.coeff_C_mul, map_sub, hf_G_zero i hi_lt, zero_sub] at hci
    have hdvd : (p : ℤ_[p]) ^ (r + 1) ∣ (p : ℤ_[p]) ^ r * PowerSeries.coeff i (evalMinus D d a inv2a (k * m) E) := by
      rw [hci]
      exact dvd_neg.mpr (hGrk_low i hi)
    have hpr0 : (p : ℤ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left hpr0).mp hdvd
  -- Step 5d: Solve kbar * gbar^(k-1) * deltabar = Ebar in HypRing (ZMod p) Dbar.
  have : IsDomain (HypRing (ZMod p) Dbar) := isDomain_hypRing hD_sq_p (by dsimp only [Dbar]; rw [hD_deg_p]; omega)
  let gbar_inv : HypRing (ZMod p) Dbar := ofConst Dbar cgbar⁻¹ * conj Dbar gbar
  have hgbar_inv_mul : gbar * gbar_inv = 1 := by
    calc gbar * (ofConst Dbar cgbar⁻¹ * conj Dbar gbar)
      _ = ofConst Dbar cgbar⁻¹ * (gbar * conj Dbar gbar) := by ring
      _ = ofConst Dbar cgbar⁻¹ * ofPoly Dbar (Polynomial.C cgbar) := by rw [mul_conj, hngbar]
      _ = ofConst Dbar (cgbar⁻¹ * cgbar) := by
          apply HypRing.ext <;> simp [mul_u, mul_v, ofConst_u, ofConst_v, ofPoly_u, ofPoly_v]
      _ = 1 := by
          rw [inv_mul_cancel₀ hcgbar]
          apply HypRing.ext <;> simp [ofConst_u, ofConst_v, one_u, one_v]
  have hkbar_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ_[p]) ∣ (k : ℤ_[p]) := (padicInt_toZMod_eq_zero_iff (k : ℤ_[p])).mp (by simpa using h0)
    exact (padicInt_isUnit_iff_not_dvd (k : ℤ_[p])).mp hk_unit hdvd
  let deltabar : HypRing (ZMod p) Dbar :=
    ofConst Dbar (k : ZMod p)⁻¹ * gbar_inv ^ (k - 1) * Ebar
  have hdelta_eq : ofConst Dbar (k : ZMod p) * gbar ^ (k - 1) * deltabar = Ebar := by
    dsimp only [deltabar]
    calc ofConst Dbar (k : ZMod p) * gbar ^ (k - 1) *
          (ofConst Dbar (k : ZMod p)⁻¹ * gbar_inv ^ (k - 1) * Ebar)
      _ = (ofConst Dbar (k : ZMod p) * ofConst Dbar (k : ZMod p)⁻¹) *
          (gbar * gbar_inv) ^ (k - 1) * Ebar := by rw [mul_pow]; ring
      _ = ofConst Dbar ((k : ZMod p) * (k : ZMod p)⁻¹) * 1 * Ebar := by
          rw [← map_mul, hgbar_inv_mul, one_pow]
      _ = Ebar := by
          rw [mul_inv_cancel₀ hkbar_ne, map_one, one_mul, one_mul]
  -- Prove HasDegBound d m deltabar using ordInfPlusRing and ordInfMinusRing!
  have hdelta_deg : HasDegBound d m deltabar := by
    have hgv := pell_deg_v hD_deg_p hcgbar hngbar (by omega)
    have hdm_le : d ≤ m := by omega
    by_cases hE0 : Ebar = 0
    · have hd0 : deltabar = 0 := by simp [deltabar, hE0]
      rw [hd0]
      exact hasDegBound_zero hdm_le
    · have hd0 : deltabar ≠ 0 := fun h0 => hE0 (by rw [← hdelta_eq, h0, mul_zero])
      have hgbar0 : gbar ≠ 0 := fun h0 => by
        rw [h0, zero_u, Polynomial.natDegree_zero] at hgbar_deg; omega
      have hbgbar : HasDegBound d m gbar := ⟨le_of_eq hgbar_deg, le_of_eq (by rw [hgv.2, hgbar_deg])⟩
      have hordP_g : ordInfPlusRing (ZMod p) Dbar d abar gbar = -(m : ℤ) := by
        rw [ordInfPlusRing_eq_of_hasDegBound h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hgbar0 hbgbar]
        have h0 : (evalPlus Dbar d abar (2 * abar)⁻¹ m gbar).order = 0 := by
          change (evalPlus Dbar d abar (2 * abar)⁻¹ m gbar).order = ((0 : ℕ) : ENat)
          rw [PowerSeries.order_eq_nat]
          exact ⟨by rw [← hinv_p]; exact hgbar_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        rw [h0]; simp
      have hordM_g : ordInfMinusRing (ZMod p) Dbar d abar gbar = (m : ℤ) := by
        rw [ordInfMinusRing_eq_of_hasDegBound h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hgbar0 hbgbar]
        have h0 : (evalPlus Dbar d abar (2 * abar)⁻¹ m gbar).order = 0 := by
          change (evalPlus Dbar d abar (2 * abar)⁻¹ m gbar).order = ((0 : ℕ) : ENat)
          rw [PowerSeries.order_eq_nat]
          exact ⟨by rw [← hinv_p]; exact hgbar_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        have hinv2a_p : (2 * abar)⁻¹ * (2 * abar) = 1 := inv_mul_cancel₀ (mul_ne_zero h2p ha_p)
        have hcoeff_p : Dbar.coeff (2 * d) = abar ^ 2 := by rw [← hD_deg_p]; exact hDp_lead
        have hprod : (evalPlus Dbar d abar (2 * abar)⁻¹ m gbar).order +
            (evalMinus Dbar d abar (2 * abar)⁻¹ m gbar).order = ((2 * m : ℕ) : ENat) := by
          rw [← PowerSeries.order_mul,
            evalPlus_mul_evalMinus (le_of_eq hD_deg_p) hcoeff_p hinv2a_p hbgbar,
            hngbar, shiftRecip_C, PowerSeries.order_mul, PowerSeries.order_X_pow,
            PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr hcgbar)),
            add_zero]
        rw [h0, zero_add] at hprod
        rw [hprod, ENat.toNat_natCast]
        omega
      have hEbar_deg : HasDegBound d (k * m) Ebar := hasDegBound_mapHyp PadicInt.toZMod hE_deg
      have hordP_E : -((k * m : ℕ) : ℤ) ≤ ordInfPlusRing (ZMod p) Dbar d abar Ebar := by
        rw [ordInfPlusRing_eq_of_hasDegBound h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hE0 hEbar_deg]
        omega
      have hordM_E : ((2 * (k - 1) * m : ℕ) : ℤ) - ((k * m : ℕ) : ℤ) ≤
          ordInfMinusRing (ZMod p) Dbar d abar Ebar := by
        rw [ordInfMinusRing_eq_of_hasDegBound h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hE0 hEbar_deg]
        have hne := evalMinus_ne_zero h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hE0 hEbar_deg
        obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hne)
        have ht_ge : 2 * (k - 1) * m ≤ t := by
          by_contra hlt
          push Not at hlt
          have hc0 := hEbar_low t hlt
          have hord_t := (PowerSeries.order_eq_nat.mp ht.symm).1
          exact hord_t hc0
        rw [← ht, ENat.toNat_natCast]
        omega
      have hkb_ne : ofConst Dbar (k : ZMod p) ≠ 0 := fun h0 => hkbar_ne (by
        have h1 := congrArg (fun x => x.u.coeff 0) h0
        rw [ofConst_u, zero_u, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
        exact h1)
      have hordP_delta : -(m : ℤ) ≤ ordInfPlusRing (ZMod p) Dbar d abar deltabar := by
        have heq := congrArg (ordInfPlusRing (ZMod p) Dbar d abar) hdelta_eq
        rw [ordInfPlusRing_mul h2p hd hD_deg_p hD_sq_p ha_p hDp_lead
            (mul_ne_zero hkb_ne (pow_ne_zero _ hgbar0)) hd0,
          ordInfPlusRing_mul h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hkb_ne (pow_ne_zero _ hgbar0),
          ordInfPlusRing_ofConst h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hkbar_ne,
          ordInfPlusRing_pow h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hgbar0 (k - 1),
          hordP_g, zero_add] at heq
        have hkm : ((k * m : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) := by push_cast; ring
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkm1] at heq
        rw [hkm] at hordP_E
        linarith
      have hordM_delta : -(m : ℤ) ≤ ordInfMinusRing (ZMod p) Dbar d abar deltabar := by
        have heq := congrArg (ordInfMinusRing (ZMod p) Dbar d abar) hdelta_eq
        rw [ordInfMinusRing_mul h2p hd hD_deg_p hD_sq_p ha_p hDp_lead
            (mul_ne_zero hkb_ne (pow_ne_zero _ hgbar0)) hd0,
          ordInfMinusRing_mul h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hkb_ne (pow_ne_zero _ hgbar0),
          ordInfMinusRing_ofConst h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hkbar_ne,
          ordInfMinusRing_pow h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hgbar0 (k - 1),
          hordM_g, zero_add] at heq
        have hkm : ((k * m : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) := by push_cast; ring
        have h2km : ((2 * (k - 1) * m : ℕ) : ℤ) = 2 * ((k : ℤ) - 1) * (m : ℤ) := by
          zify [show 1 ≤ k by omega]
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkm1] at heq
        rw [hkm, h2km] at hordM_E
        linarith
      -- Translate ordInfPlus ≥ -m and ordInfMinus ≥ -m into HasDegBound d m deltabar!
      set M := hypDeg d deltabar
      by_cases hMm : M ≤ m
      · exact ⟨(hasDegBound_hypDeg d deltabar).1.trans hMm,
          (hasDegBound_hypDeg d deltabar).2.trans hMm⟩
      · push Not at hMm
        have hPne := evalPlus_ne_zero h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hd0 (hasDegBound_hypDeg d deltabar)
        have hMne := evalMinus_ne_zero h2p hd hD_deg_p hD_sq_p ha_p hDp_lead hd0 (hasDegBound_hypDeg d deltabar)
        have hordP_ge : ((M - m : ℕ) : ENat) ≤ (evalPlus Dbar d abar (2 * abar)⁻¹ M deltabar).order := by
          obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hPne)
          rw [← ht]
          unfold ordInfPlusRing at hordP_delta
          change -(m : ℤ) ≤ ((evalPlus Dbar d abar (2 * abar)⁻¹ M deltabar).order.toNat : ℤ) - (M : ℤ) at hordP_delta
          rw [← ht, ENat.toNat_natCast] at hordP_delta
          exact Nat.cast_le.mpr (by omega)
        have hordM_ge : ((M - m : ℕ) : ENat) ≤ (evalMinus Dbar d abar (2 * abar)⁻¹ M deltabar).order := by
          obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hMne)
          rw [← ht]
          unfold ordInfMinusRing at hordM_delta
          change -(m : ℤ) ≤ ((evalMinus Dbar d abar (2 * abar)⁻¹ M deltabar).order.toNat : ℤ) - (M : ℤ) at hordM_delta
          rw [← ht, ENat.toNat_natCast] at hordM_delta
          exact Nat.cast_le.mpr (by omega)
        have h2ord : (PowerSeries.C (2 : ZMod p) : PowerSeries (ZMod p)).order = 0 :=
          PowerSeries.order_zero_of_unit (IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr h2p))
        have hu_le : deltabar.u.natDegree ≤ m := by
          by_cases hu0 : deltabar.u = 0
          · simp [hu0]
          · have hsum : ((M - m : ℕ) : ENat) ≤ (shiftRecip M deltabar.u).order := by
              have h1 := (le_min hordP_ge hordM_ge).trans (PowerSeries.min_order_le_order_add _ _)
              rw [evalPlus_add_evalMinus, PowerSeries.order_mul, h2ord, zero_add] at h1
              exact h1
            rw [order_shiftRecip hu0 (hasDegBound_hypDeg d deltabar).1] at hsum
            have := Nat.cast_le.mp hsum
            have hleM := (hasDegBound_hypDeg d deltabar).1
            omega
        have hv_le : deltabar.v.natDegree + d ≤ m := by
          by_cases hv0 : deltabar.v = 0
          · simp [hv0, hdm_le]
          · have hsqrt_ord : (sqrtRecip Dbar d abar (2 * abar)⁻¹).order = 0 := by
              change (sqrtRecip Dbar d abar (2 * abar)⁻¹).order = ((0 : ℕ) : ENat)
              rw [PowerSeries.order_eq_nat]
              exact ⟨by rw [coeff_sqrtRecip, sqrtRecipCoeff_zero]; exact ha_p,
                fun i hi => absurd hi (Nat.not_lt_zero i)⟩
            have hsub : ((M - m : ℕ) : ENat) ≤ (shiftRecip (M - d) deltabar.v).order := by
              have h1 : ((M - m : ℕ) : ENat) ≤
                  (evalPlus Dbar d abar (2 * abar)⁻¹ M deltabar -
                    evalMinus Dbar d abar (2 * abar)⁻¹ M deltabar).order := by
                rw [sub_eq_add_neg]
                refine (le_min hordP_ge ?_).trans (PowerSeries.min_order_le_order_add _ _)
                rw [PowerSeries.order_neg]
                exact hordM_ge
              rw [evalPlus_sub_evalMinus, PowerSeries.order_mul, PowerSeries.order_mul,
                h2ord, hsqrt_ord, zero_add, add_zero] at h1
              exact h1
            have hdM : d ≤ M := by have := (hasDegBound_hypDeg d deltabar).2; omega
            have hv_leM : deltabar.v.natDegree ≤ M - d :=
              Nat.le_sub_of_add_le (hasDegBound_hypDeg d deltabar).2
            rw [order_shiftRecip hv0 hv_leM] at hsub
            have hle_nat : M - m ≤ M - d - deltabar.v.natDegree := Nat.cast_le.mp hsub
            omega
        exact ⟨hu_le, hv_le⟩
  -- Step 5e: Lift deltabar to delta in HypRing ℤ_[p] D and set gr1 = gr + p^r * delta.
  let delta : HypRing ℤ_[p] D := liftHypToPadic deltabar
  have hdelta_deg_p : HasDegBound d m delta := liftHypToPadic_hasDegBound hdelta_deg
  have hdelta_map : mapHyp PadicInt.toZMod D delta = deltabar := liftHypToPadic_map deltabar
  let gr1 : HypRing ℤ_[p] D := gr + ofConst D ((p : ℤ_[p]) ^ r) * delta
  have hgr1_deg : HasDegBound d m gr1 :=
    hasDegBound_add hgr_deg (hasDegBound_ofConst_mul _ hdelta_deg_p)
  have hgr1_red : mapHyp PadicInt.toZMod D gr1 = gbar := by
    dsimp only [gr1]
    rw [map_add, map_mul, mapHyp_ofConst, map_pow]
    have hpz : PadicInt.toZMod (p : ℤ_[p]) = 0 := (padicInt_toZMod_eq_zero_iff _).mpr dvd_rfl
    rw [hpz, zero_pow (by omega), map_zero, zero_mul, add_zero, hgr_red]
  have hgr1_mod : HypModPow p r gr1 gr := by
    rw [hypModPow_iff_exists]
    exact ⟨delta, by dsimp only [gr1]; ring⟩
  have hgr1_pow : HypModPow p (r + 1) (gr1 ^ k) f := by
    have hmap_k : mapHyp PadicInt.toZMod D (ofConst D (k : ℤ_[p]) * gr ^ (k - 1) * delta) = Ebar := by
      rw [map_mul, map_mul, mapHyp_ofConst, map_pow, hgr_red, hdelta_map, map_natCast]
      exact hdelta_eq
    have hdiff_mod_p : HypModPow p 1 (ofConst D (k : ℤ_[p]) * gr ^ (k - 1) * delta) E := by
      refine ⟨?_, ?_⟩
      · intro i
        rw [pow_one, ← padicInt_toZMod_eq_zero_iff, ← Polynomial.coeff_map, Polynomial.map_sub,
          Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
        have hu := congrArg (fun x => x.u.coeff i) hmap_k
        dsimp only [Ebar] at hu
        rw [mapHyp_u, mapHyp_u, Polynomial.coeff_map, Polynomial.coeff_map] at hu
        exact sub_eq_zero.mpr hu
      · intro i
        rw [pow_one, ← padicInt_toZMod_eq_zero_iff, ← Polynomial.coeff_map, Polynomial.map_sub,
          Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
        have hv := congrArg (fun x => x.v.coeff i) hmap_k
        dsimp only [Ebar] at hv
        rw [mapHyp_v, mapHyp_v, Polynomial.coeff_map, Polynomial.coeff_map] at hv
        exact sub_eq_zero.mpr hv
    obtain ⟨W, hW⟩ := hypModPow_iff_exists.mp hdiff_mod_p
    rw [pow_one] at hW
    rw [hypModPow_iff_exists]
    obtain ⟨T, hT⟩ := hyp_add_pow_mod hr gr delta k (by omega)
    have hT' : gr1 ^ k =
        gr ^ k + ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (k : ℤ_[p]) * gr ^ (k - 1) * delta) +
        ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T :=
      (eq_add_of_sub_eq hT).trans (add_comm _ _)
    have hf_eq' : f = gr ^ k + ofConst D ((p : ℤ_[p]) ^ r) * E := by
      rw [add_comm]; exact eq_add_of_sub_eq hE_eq
    have hmul_p : ofConst D ((p : ℤ_[p]) ^ (r + 1)) =
        ofConst D ((p : ℤ_[p]) ^ r) * ofConst D (p : ℤ_[p]) := by
      rw [pow_succ, map_mul]
    refine ⟨W + T, ?_⟩
    rw [hT', hf_eq']
    calc (gr ^ k +
          ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (k : ℤ_[p]) * gr ^ (k - 1) * delta) +
          ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T) -
        (gr ^ k + ofConst D ((p : ℤ_[p]) ^ r) * E)
      _ = ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (k : ℤ_[p]) * gr ^ (k - 1) * delta - E) +
          ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T := by ring
      _ = ofConst D ((p : ℤ_[p]) ^ r) * (ofConst D (p : ℤ_[p]) * W) +
          ofConst D ((p : ℤ_[p]) ^ (r + 1)) * T := by rw [hW]
      _ = ofConst D ((p : ℤ_[p]) ^ (r + 1)) * (W + T) := by rw [hmul_p]; ring
  exact ⟨gr1, hgr1_deg, hgr1_red, hgr1_mod, hgr1_pow⟩

/-- Any sequence in `ℤ_[p]` with `p^r ∣ (x (r+1) - x r)` for all `r ≥ 1` converges to a limit `L`
satisfying `p^r ∣ (L - x r)` for all `r ≥ 1`. -/
lemma padicInt_limit_of_step_dvd (x : ℕ → ℤ_[p])
    (hstep : ∀ r ≥ 1, (p : ℤ_[p]) ^ r ∣ (x (r + 1) - x r)) :
    ∃ L : ℤ_[p], ∀ r ≥ 1, (p : ℤ_[p]) ^ r ∣ (L - x r) := by
  have hp : p.Prime := Fact.out
  have hdvd_le : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → (p : ℤ_[p]) ^ r₁ ∣ (x r₂ - x r₁) := by
    intro r₁ r₂ hr₁ hle
    induction hle with
    | refl => rw [sub_self]; exact dvd_zero _
    | @step r₂ hle ih =>
      have hstep' : (p : ℤ_[p]) ^ r₁ ∣ (x (r₂ + 1) - x r₂) :=
        dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) (hstep r₂ (le_trans hr₁ hle))
      have heq : x (r₂ + 1) - x r₁ = (x (r₂ + 1) - x r₂) + (x r₂ - x r₁) := by ring
      rw [heq]
      exact dvd_add hstep' ih
  have hnorm_le : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → ‖x r₂ - x r₁‖ ≤ ((p : ℝ)⁻¹) ^ r₁ := by
    intro r₁ r₂ hr₁ hle
    have hd := hdvd_le r₁ r₂ hr₁ hle
    have hmem : x r₂ - x r₁ ∈ (Ideal.span {(p : ℤ_[p]) ^ r₁} : Ideal ℤ_[p]) :=
      Ideal.mem_span_singleton.mpr hd
    have hle' := (PadicInt.norm_le_pow_iff_mem_span_pow (x r₂ - x r₁) r₁).mpr hmem
    simpa [zpow_neg, zpow_natCast, inv_pow] using hle'
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine ⟨max N 1, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      calc ‖x n - x m‖ ≤ ((p : ℝ)⁻¹) ^ m := hnorm_le m n (le_trans (le_max_right N 1) hm) hmn
        _ ≤ ((p : ℝ)⁻¹) ^ N := pow_le_pow_of_le_one hinv_nonneg hinv_lt.le (le_trans (le_max_left N 1) hm)
        _ < ε := hN
    · calc ‖x m - x n‖ ≤ ((p : ℝ)⁻¹) ^ n := hnorm_le n m (le_trans (le_max_right N 1) hn) hnm
        _ ≤ ((p : ℝ)⁻¹) ^ N := pow_le_pow_of_le_one hinv_nonneg hinv_lt.le (le_trans (le_max_left N 1) hn)
        _ < ε := hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun r hr => ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have hcont : Filter.Tendsto (fun n => ‖x n - x r‖) Filter.atTop (nhds ‖L - x r‖) :=
    ((hL.sub tendsto_const_nhds).norm)
  have hev : ∀ᶠ n in Filter.atTop, ‖x n - x r‖ ≤ (p : ℝ) ^ (-r : ℤ) := by
    rw [Filter.eventually_atTop]
    refine ⟨r, fun n hn => ?_⟩
    have := hnorm_le r n hr hn
    simpa [zpow_neg, zpow_natCast, inv_pow] using this
  exact le_of_tendsto hcont hev

/-- If `p^r ∣ z` for all `r ≥ 1` in `ℤ_[p]`, then `z = 0`. -/
lemma padicInt_eq_zero_of_forall_pow_dvd {z : ℤ_[p]} (h : ∀ r ≥ 1, (p : ℤ_[p]) ^ r ∣ z) :
    z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp : p.Prime := Fact.out
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hpos hinv_lt
  have hle : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ (r + 1) := by
    have hmem : z ∈ (Ideal.span {(p : ℤ_[p]) ^ (r + 1)} : Ideal ℤ_[p]) :=
      Ideal.mem_span_singleton.mpr (h (r + 1) (by omega))
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow z (r + 1)).mpr hmem
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
    exact h1
  have hle2 : ((p : ℝ)⁻¹) ^ (r + 1) ≤ ((p : ℝ)⁻¹) ^ r :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg p)) hinv_lt.le (Nat.le_succ r)
  linarith

/-- Descent from a `ℚ_[p]`-solution of `evalMinus m gLim` vanishing up to `2*m - 1`
to a rational Pell solution of degree `m`. -/
lemma descent_to_rat_pell {D : ℤ[X]} {d m : ℕ} {a₀ : ℤ}
    (hd : 0 < d) (hdeg : D.natDegree = 2 * d)
    (hsq_Q : Squarefree (D.map (Int.castRingHom ℚ)))
    (ha₀ : a₀ ≠ 0) (hlead : D.leadingCoeff = a₀ ^ 2)
    (hm : 0 < m) (hdm : d ≤ m)
    {inv2a_p : ℤ_[p]} (hinv2a_p : inv2a_p * (2 * (a₀ : ℤ_[p])) = 1)
    (gLim : HypRing ℤ_[p] (D.map (Int.castRingHom ℤ_[p])))
    (hgLim_deg : HasDegBound d m gLim)
    (hgLim_m : gLim.u.coeff m ≠ 0)
    (hgLim_low : ∀ i < 2 * m,
      PowerSeries.coeff i (evalMinus (D.map (Int.castRingHom ℤ_[p])) d (a₀ : ℤ_[p]) inv2a_p m gLim) = 0) :
    ∃ gQ : HypRing ℚ (D.map (Int.castRingHom ℚ)),
      (∃ c : ℚ, c ≠ 0 ∧ hnorm gQ = Polynomial.C c) ∧ gQ.u.natDegree = m := by
  let coeQp : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hcoe_inj : Function.Injective coeQp := fun x y h => PadicInt.ext h
  have hcm_ne : coeQp (gLim.u.coeff m) ≠ 0 := fun h0 => hgLim_m (hcoe_inj (by simpa using h0))
  -- Construct a ℚ-linear functional φ : ℚ_[p] →ₗ[ℚ] ℚ with φ (coeQp (gLim.u.coeff m)) ≠ 0.
  let b := Module.Basis.ofVectorSpace ℚ ℚ_[p]
  have hex : ∃ ι, b.repr (coeQp (gLim.u.coeff m)) ι ≠ 0 := by
    by_contra h
    push Not at h
    have hrepr0 : b.repr (coeQp (gLim.u.coeff m)) = 0 := Finsupp.ext h
    exact hcm_ne (b.repr.injective (by rw [hrepr0, map_zero]))
  obtain ⟨ι₀, hι₀⟩ := hex
  let φ : ℚ_[p] →ₗ[ℚ] ℚ := b.coord ι₀
  have hφ_m : φ (coeQp (gLim.u.coeff m)) ≠ 0 := hι₀
  let A' : ℚ[X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (φ (coeQp (gLim.u.coeff j))) * Polynomial.X ^ j
  let B' : ℚ[X] := ∑ j ∈ Finset.range (m - d + 1), Polynomial.C (φ (coeQp (gLim.v.coeff j))) * Polynomial.X ^ j
  let D_Q : ℚ[X] := D.map (Int.castRingHom ℚ)
  let gQ : HypRing ℚ D_Q := ⟨A', B'⟩
  have hA'_coeff : ∀ j, A'.coeff j = if j ≤ m then φ (coeQp (gLim.u.coeff j)) else 0 := by
    intro j
    dsimp only [A']
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ m
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro l _ hlj; rw [if_neg (Ne.symm hlj)]
      · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro l hl; rw [Finset.mem_range] at hl; rw [if_neg (by omega)]
  have hB'_coeff : ∀ j, B'.coeff j = if j ≤ m - d then φ (coeQp (gLim.v.coeff j)) else 0 := by
    intro j
    dsimp only [B']
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ m - d
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro l _ hlj; rw [if_neg (Ne.symm hlj)]
      · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro l hl; rw [Finset.mem_range] at hl; rw [if_neg (by omega)]
  have hA'_deg_le : A'.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hA'_coeff, if_neg (by omega)]
  have hB'_deg_le : B'.natDegree ≤ m - d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hB'_coeff, if_neg (by omega)]
  have hA'_deg : A'.natDegree = m := by
    apply le_antisymm hA'_deg_le
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hA'_coeff, if_pos le_rfl]
    exact hφ_m
  have hgQ_deg : HasDegBound d m gQ := ⟨hA'_deg_le, by dsimp only [gQ]; omega⟩
  -- Compare sqrtRecip over ℚ and over ℤ_[p] inside ℚ_[p].
  have haQ0 : (a₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₀
  have hinv_Q : (2 * (a₀ : ℚ))⁻¹ * (2 * (a₀ : ℚ)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero haQ0)
  let embQ : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]
  have hcomp_eq : coeQp.comp (Int.castRingHom ℤ_[p]) = embQ.comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  have hD_map_eq : (D.map (Int.castRingHom ℤ_[p])).map coeQp = D_Q.map embQ := by
    rw [Polynomial.map_map, Polynomial.map_map, hcomp_eq]
  have hinv_coe_eq : coeQp inv2a_p = embQ (2 * (a₀ : ℚ))⁻¹ := by
    have h1 : coeQp inv2a_p * (2 * (a₀ : ℚ_[p])) = 1 := by
      have := congrArg coeQp hinv2a_p
      simpa [coeQp, map_mul, map_ofNat] using this
    have h2 : embQ (2 * (a₀ : ℚ))⁻¹ * (2 * (a₀ : ℚ_[p])) = 1 := by
      have := congrArg embQ hinv_Q
      simpa [embQ] using this
    have hne : (2 : ℚ_[p]) * (a₀ : ℚ_[p]) ≠ 0 := by
      have hneQ : (2 : ℚ) * (a₀ : ℚ) ≠ 0 := mul_ne_zero two_ne_zero haQ0
      have := embQ.injective.ne hneQ
      simpa [embQ] using this
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  have hsqrt_eq : ∀ k, coeQp (sqrtRecipCoeff (D.map (Int.castRingHom ℤ_[p])) d (a₀ : ℤ_[p]) inv2a_p k) =
      embQ (sqrtRecipCoeff D_Q d (a₀ : ℚ) (2 * (a₀ : ℚ))⁻¹ k) := by
    intro k
    rw [sqrtRecipCoeff_map coeQp, sqrtRecipCoeff_map embQ, hD_map_eq, hinv_coe_eq]
    congr 1
  -- Show (evalMinus m gQ).coeff i = 0 for all i < 2 * m!
  have hGQ_low : ∀ i < 2 * m,
      PowerSeries.coeff i (evalMinus D_Q d (a₀ : ℚ) (2 * (a₀ : ℚ))⁻¹ m gQ) = 0 := by
    intro i hi
    have hp0 := hgLim_low i hi
    have hQp0 : φ (coeQp (PowerSeries.coeff i
        (evalMinus (D.map (Int.castRingHom ℤ_[p])) d (a₀ : ℤ_[p]) inv2a_p m gLim))) = 0 := by
      rw [hp0, map_zero, map_zero]
    rw [← hQp0]
    simp only [evalMinus, map_sub, PowerSeries.coeff_mul, coeff_shiftRecip, coeff_sqrtRecip]
    rw [map_sum, map_sum]
    congr 1
    · by_cases him : i ≤ m
      · dsimp only [gQ]
        simp only [him, ↓reduceIte, hA'_coeff (m - i), Nat.sub_le m i]
      · simp [him]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [map_mul, hsqrt_eq q.2]
      by_cases hqm : q.1 ≤ m - d
      · dsimp only [gQ]
        simp only [hqm, ↓reduceIte, hB'_coeff (m - d - q.1), Nat.sub_le (m - d) q.1]
        have hsmul : coeQp (gLim.v.coeff (m - d - q.1)) *
            embQ (sqrtRecipCoeff D_Q d (a₀ : ℚ) (2 * (a₀ : ℚ))⁻¹ q.2) =
            (sqrtRecipCoeff D_Q d (a₀ : ℚ) (2 * (a₀ : ℚ))⁻¹ q.2) •
              coeQp (gLim.v.coeff (m - d - q.1)) := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsmul, φ.map_smul, smul_eq_mul, mul_comm]
      · simp [hqm]
  -- Multiply evalPlus m gQ * evalMinus m gQ = shiftRecip (2 * m) (hnorm gQ).
  have hD_Q_deg : D_Q.natDegree = 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hD_Q_coeff : D_Q.coeff (2 * d) = (a₀ : ℚ) ^ 2 := by
    rw [Polynomial.coeff_map, ← hdeg, ← Polynomial.leadingCoeff, hlead]
    simp
  have hnorm_low : ∀ i < 2 * m,
      PowerSeries.coeff i (shiftRecip (2 * m) (hnorm gQ)) = 0 := by
    intro i hi
    rw [← evalPlus_mul_evalMinus (le_of_eq hD_Q_deg) hD_Q_coeff hinv_Q hgQ_deg,
      PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [hGQ_low q.2 (by omega), mul_zero]
  have hnorm_const : hnorm gQ = Polynomial.C ((hnorm gQ).coeff 0) := by
    have hdeg_le : (hnorm gQ).natDegree ≤ 2 * m :=
      hnorm_natDegree_le (le_of_eq hD_Q_deg) hgQ_deg
    ext j
    cases j with
    | zero => simp
    | succ j =>
      rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero j)]
      by_cases hjm : j + 1 ≤ 2 * m
      · have hc := hnorm_low (2 * m - (j + 1)) (by omega)
        rw [coeff_shiftRecip, if_pos (by omega)] at hc
        have hsub : 2 * m - (2 * m - (j + 1)) = j + 1 := by omega
        rwa [hsub] at hc
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hgQ_ne : gQ ≠ 0 := fun h0 => by
    have h1 := congrArg HypRing.u h0
    dsimp only [gQ] at h1
    rw [zero_u] at h1
    rw [h1, Polynomial.natDegree_zero] at hA'_deg
    omega
  have hc_ne : (hnorm gQ).coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hnorm_const
    exact hgQ_ne ((hnorm_eq_zero_iff hsq_Q (by rw [hD_Q_deg]; omega) gQ).mp hnorm_const)
  exact ⟨gQ, ⟨(hnorm gQ).coeff 0, hc_ne, hnorm_const⟩, hA'_deg⟩

end HenselAndDescent

/-! ### Section 7: Assembly of the main theorem -/

theorem main_proof :
    ∀ (D : ℤ[X]) (d : ℕ) (a : ℚ),
      0 < d →
      D.natDegree = 2 * d →
      Squarefree (D.map (Int.castRingHom ℚ)) →
      a ≠ 0 →
      (D.map (Int.castRingHom ℚ)).leadingCoeff = a ^ 2 →
      ({p : ℕ | p.Prime ∧ ¬ IsOddGoodReduction D p}).Finite ∧
      ∀ (p : ℕ) [Fact p.Prime] (ap : ZMod p) (n : ℕ),
        IsOddGoodReduction D p →
        ap ≠ 0 →
        (D.map (Int.castRingHom (ZMod p))).leadingCoeff = ap ^ 2 →
        InftyDivisorOrder ℚ (D.map (Int.castRingHom ℚ)) d a n →
        ¬ (p ∣ n) →
        InftyDivisorOrder (ZMod p) (D.map (Int.castRingHom (ZMod p))) d ap n := by
  intro D d a hd hdeg hsq_Q ha hlead_Q
  refine ⟨finite_bad_primes hd hdeg hsq_Q, ?_⟩
  intro p hp_fact ap n hgood hap hlead_p hord_Q hp_ndvd_n
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := hgood.1
  have h2Q : (2 : ℚ) ≠ 0 := two_ne_zero
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  -- Extract integer square root a₀ of D.leadingCoeff.
  obtain ⟨a₀, ha₀, hlead_Z, ha₀_Q⟩ := leadingCoeff_eq_int_sq ha hlead_Q
  have hD_Q_deg : (D.map (Int.castRingHom ℚ)).natDegree = 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hD_p_deg : (D.map (Int.castRingHom (ZMod p))).natDegree = 2 * d := by
    rw [hgood.2.1, hdeg]
  have hD_p_sq : Squarefree (D.map (Int.castRingHom (ZMod p))) := hgood.2.2
  have ha₀_p_sq : (a₀ : ZMod p) ^ 2 = ap ^ 2 := by
    rw [← hlead_p, Polynomial.leadingCoeff, hgood.2.1, Polynomial.coeff_map]
    rw [← Polynomial.leadingCoeff, hlead_Z]; simp
  have ha₀_p_ne : (a₀ : ZMod p) ≠ 0 := fun h0 => hap (by
    rw [h0, zero_pow two_ne_zero] at ha₀_p_sq
    exact sq_eq_zero_iff.mp ha₀_p_sq.symm)
  have hap_cases : ap = (a₀ : ZMod p) ∨ ap = -(a₀ : ZMod p) := by
    have : (ap - (a₀ : ZMod p)) * (ap + (a₀ : ZMod p)) = 0 := by linear_combination ha₀_p_sq.symm
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- Reduce to the case a = (a₀ : ℚ) and ap = (a₀ : ZMod p).
  have hord_Q_a₀ : InftyDivisorOrder ℚ (D.map (Int.castRingHom ℚ)) d (a₀ : ℚ) n := by
    rcases ha₀_Q with h | h
    · rwa [h]
    · have h1 : (a₀ : ℚ) = -a := h
      rw [h1]
      exact (inftyDivisorOrder_iff_neg h2Q hd hD_Q_deg hsq_Q ha hlead_Q n).mpr hord_Q
  suffices htarget : InftyDivisorOrder (ZMod p) (D.map (Int.castRingHom (ZMod p))) d (a₀ : ZMod p) n by
    rcases hap_cases with rfl | rfl
    · exact htarget
    · exact (inftyDivisorOrder_iff_neg h2p hd hD_p_deg hD_p_sq ha₀_p_ne
        (by rw [hlead_p]; exact ha₀_p_sq.symm) n).mpr htarget
  clear ha₀_p_sq hap_cases hord_Q hlead_p hap ap ha₀_Q hlead_Q ha a
  have hlead_Q : (D.map (Int.castRingHom ℚ)).leadingCoeff = (a₀ : ℚ) ^ 2 := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.coeff_map]
    rw [← Polynomial.leadingCoeff, hlead_Z]; simp
  have hlead_p : (D.map (Int.castRingHom (ZMod p))).leadingCoeff = (a₀ : ZMod p) ^ 2 := by
    rw [Polynomial.leadingCoeff, hgood.2.1, Polynomial.coeff_map]
    rw [← Polynomial.leadingCoeff, hlead_Z]; simp
  have ha₀_Q_ne : (a₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₀
  -- Step 1: Extract a Pell solution over ℚ of degree n and scale it to primitive g₀ ∈ HypRing ℤ D.
  have hn_pos : 0 < n := hord_Q_a₀.1
  obtain ⟨gQ, ⟨cQ, hcQ, hnorm_Q⟩, hdeg_Q⟩ :=
    (isPrincipalInftyMul_iff_pell h2Q hd hD_Q_deg hsq_Q ha₀_Q_ne hlead_Q hn_pos).mp hord_Q_a₀.2.1
  obtain ⟨g₀, c₀, hc₀, hnorm_g₀, hdeg_g₀, hred_ne⟩ :=
    exists_primitive_int_pell hp gQ hcQ hnorm_Q
  rw [hdeg_Q] at hdeg_g₀
  -- Step 2: Show p ∤ c₀ and p ∤ g₀.u.leadingCoeff.
  have hc₀_ndvd : ¬ (p : ℤ) ∣ c₀ := by
    intro hdvd
    have hcz : (c₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c₀ p).mpr hdvd
    have hnorm_red : hnorm (mapHyp (Int.castRingHom (ZMod p)) D g₀) = 0 := by
      rw [hnorm_mapHyp, hnorm_g₀, Polynomial.map_C]
      change Polynomial.C (c₀ : ZMod p) = 0
      rw [hcz, map_zero]
    exact hred_ne ((hnorm_eq_zero_iff hD_p_sq (by omega) _).mp hnorm_red)
  have hlc_ndvd : ¬ (p : ℤ) ∣ g₀.u.leadingCoeff :=
    primitive_pell_leadingCoeff_not_dvd hd hdeg hgood ha₀ hlead_Z g₀ hn_pos hdeg_g₀ hnorm_g₀ hc₀_ndvd
  -- Reduce g₀ mod p: it has degree n and nonzero constant norm.
  let Dbar := D.map (Int.castRingHom (ZMod p))
  let fbar0 : HypRing (ZMod p) Dbar := mapHyp (Int.castRingHom (ZMod p)) D g₀
  have hc₀_p_ne : (c₀ : ZMod p) ≠ 0 := fun h0 =>
    hc₀_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c₀ p).mp h0)
  have hnorm_fbar0 : hnorm fbar0 = Polynomial.C (c₀ : ZMod p) := by
    rw [hnorm_mapHyp, hnorm_g₀, Polynomial.map_C]; rfl
  have hdeg_fbar0 : fbar0.u.natDegree = n := by
    rw [mapHyp_u, natDegree_map_eq_of_lc_ne_zero _ (fun h0 =>
      hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)), hdeg_g₀]
  have hprin_n_p : IsPrincipalInftyMul (ZMod p) Dbar d (a₀ : ZMod p) n :=
    (isPrincipalInftyMul_iff_pell h2p hd hD_p_deg hD_p_sq ha₀_p_ne hlead_p hn_pos).mpr
      ⟨fbar0, ⟨(c₀ : ZMod p), hc₀_p_ne, hnorm_fbar0⟩, hdeg_fbar0⟩
  -- Step 3: Let m be the least positive integer such that m*(∞₊ - ∞₋) is principal over ZMod p.
  classical
  let P_prop : ℕ → Prop := fun r => 0 < r ∧ IsPrincipalInftyMul (ZMod p) Dbar d (a₀ : ZMod p) r
  have hex_P : ∃ r, P_prop r := ⟨n, hn_pos, hprin_n_p⟩
  let m : ℕ := Nat.find hex_P
  have hm_spec : P_prop m := Nat.find_spec hex_P
  have hm_pos : 0 < m := hm_spec.1
  have hm_prin : IsPrincipalInftyMul (ZMod p) Dbar d (a₀ : ZMod p) m := hm_spec.2
  have hm_min : ∀ r : ℕ, 0 < r → r < m → ¬ IsPrincipalInftyMul (ZMod p) Dbar d (a₀ : ZMod p) r := by
    intro r hr hrm hpr
    exact Nat.find_min hex_P hrm ⟨hr, hpr⟩
  -- Enough to show m = n!
  suffices hmn_eq : m = n by
    subst hmn_eq
    exact ⟨hm_pos, hm_prin, hm_min⟩
  -- Orient g₀ and gbar so both have nonzero constant term in evalPlus.
  have hfv_Z : g₀.v.natDegree + d = n := by
    have h1 := pell_deg_v hD_Q_deg (Int.cast_ne_zero.mpr hc₀)
      (by rw [hnorm_mapHyp, hnorm_g₀, Polynomial.map_C]; rfl)
      (by rw [mapHyp_u, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg_g₀]; exact hn_pos)
    have h2 : (mapHyp (Int.castRingHom ℚ) D g₀).v.natDegree = g₀.v.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have h3 : (mapHyp (Int.castRingHom ℚ) D g₀).u.natDegree = n := by
      rw [mapHyp_u, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg_g₀]
    omega
  have hfbar0_v : fbar0.v.natDegree + d = n := by
    have := pell_deg_v hD_p_deg hc₀_p_ne hnorm_fbar0 (by omega)
    omega
  have hfbar0_lead_sq : fbar0.u.leadingCoeff ^ 2 = ((a₀ : ZMod p) * fbar0.v.leadingCoeff) ^ 2 := by
    have hc2n : (fbar0.u ^ 2 - Dbar * fbar0.v ^ 2).coeff (2 * n) = 0 := by
      change (hnorm fbar0).coeff (2 * n) = 0
      rw [hnorm_fbar0, Polynomial.coeff_C, if_neg (by omega)]
    rw [Polynomial.coeff_sub] at hc2n
    have h1 : (fbar0.u ^ 2).coeff (2 * n) = fbar0.u.leadingCoeff ^ 2 := by
      have hdu : (fbar0.u ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hdeg_fbar0]
      rw [← hdu, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
    have hD0 : Dbar ≠ 0 := fun h0 => by have hdeg' : Dbar.natDegree = 2 * d := hD_p_deg; rw [h0, Polynomial.natDegree_zero] at hdeg'; omega
    have hv0 : fbar0.v ≠ 0 := (pell_deg_v hD_p_deg hc₀_p_ne hnorm_fbar0 (by omega)).1
    have h2' : (Dbar * fbar0.v ^ 2).coeff (2 * n) = (a₀ : ZMod p) ^ 2 * fbar0.v.leadingCoeff ^ 2 := by
      have hdv : (Dbar * fbar0.v ^ 2).natDegree = 2 * n := by
        rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 2 hv0), hD_p_deg, Polynomial.natDegree_pow]
        omega
      rw [← hdv, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
        hlead_p]
    rw [h1, h2'] at hc2n
    linear_combination hc2n
  have hfbar0_signs : fbar0.u.leadingCoeff = (a₀ : ZMod p) * fbar0.v.leadingCoeff ∨
      fbar0.u.leadingCoeff = -((a₀ : ZMod p) * fbar0.v.leadingCoeff) := by
    have : (fbar0.u.leadingCoeff - (a₀ : ZMod p) * fbar0.v.leadingCoeff) *
        (fbar0.u.leadingCoeff + (a₀ : ZMod p) * fbar0.v.leadingCoeff) = 0 := by
      linear_combination hfbar0_lead_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let g_ori : HypRing ℤ D :=
    if fbar0.u.leadingCoeff = (a₀ : ZMod p) * fbar0.v.leadingCoeff then g₀ else conj D g₀
  let fbar : HypRing (ZMod p) Dbar := mapHyp (Int.castRingHom (ZMod p)) D g_ori
  have hg_ori_u : g_ori.u = g₀.u := by dsimp only [g_ori]; split_ifs <;> rfl
  have hg_ori_norm : hnorm g_ori = Polynomial.C c₀ := by
    dsimp only [g_ori]; split_ifs <;> simp [hnorm_g₀, hnorm_conj]
  have hg_ori_deg_v : g_ori.v.natDegree + d = n := by
    dsimp only [g_ori]; split_ifs
    · exact hfv_Z
    · rw [conj_v, Polynomial.natDegree_neg]; exact hfv_Z
  have hfbar_u : fbar.u = fbar0.u := by
    simp only [fbar, fbar0, mapHyp_u, hg_ori_u]
  have hfbar_norm : hnorm fbar = Polynomial.C (c₀ : ZMod p) := by
    rw [hnorm_mapHyp, hg_ori_norm, Polynomial.map_C]; rfl
  have hfbar_deg : fbar.u.natDegree = n := by rw [hfbar_u, hdeg_fbar0]
  have hfbar_v_deg : fbar.v.natDegree + d = n := by
    have := pell_deg_v hD_p_deg hc₀_p_ne hfbar_norm (by omega)
    omega
  have hfbar_pos : PowerSeries.coeff 0
      (evalPlus Dbar d (a₀ : ZMod p) (2 * (a₀ : ZMod p))⁻¹ n fbar) ≠ 0 := by
    rw [evalPlus_coeff_zero]
    have hu_n : fbar.u.coeff n = fbar.u.leadingCoeff := by rw [← hfbar_deg]; rfl
    have hv_nd : fbar.v.coeff (n - d) = fbar.v.leadingCoeff := by
      have : n - d = fbar.v.natDegree := by omega
      rw [this]; rfl
    rw [hu_n, hv_nd]
    have hlead_eq : fbar.u.leadingCoeff = (a₀ : ZMod p) * fbar.v.leadingCoeff := by
      dsimp only [fbar, g_ori]
      split_ifs with hs
      · exact hs
      · have hs' := hfbar0_signs.resolve_left hs
        have hv_eq : (mapHyp (Int.castRingHom (ZMod p)) D (conj D g₀)).v = -fbar0.v := by
          simp [fbar0, mapHyp_v, conj_v, Polynomial.map_neg]
        have hu_eq : (mapHyp (Int.castRingHom (ZMod p)) D (conj D g₀)).u = fbar0.u := by
          simp [fbar0, mapHyp_u, conj_u]
        rw [hu_eq, hv_eq, Polynomial.leadingCoeff_neg]
        linear_combination hs'
    rw [hlead_eq]
    have hgu_ne : fbar.u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hfbar_deg; omega)
    have hv_ne : (a₀ : ZMod p) * fbar.v.leadingCoeff ≠ 0 := by rwa [← hlead_eq]
    have : (a₀ : ZMod p) * fbar.v.leadingCoeff + fbar.v.leadingCoeff * (a₀ : ZMod p) =
        2 * ((a₀ : ZMod p) * fbar.v.leadingCoeff) := by ring
    rw [this]
    exact mul_ne_zero h2p hv_ne
  -- Extract minimal degree Pell solution gbar over ZMod p, oriented similarly.
  obtain ⟨gbar0, ⟨cgbar, hcgbar, hngbar0⟩, hdeg_gbar0⟩ :=
    (isPrincipalInftyMul_iff_pell h2p hd hD_p_deg hD_p_sq ha₀_p_ne hlead_p hm_pos).mp hm_prin
  have hgbar0_v : gbar0.v.natDegree + d = m := by
    have := pell_deg_v hD_p_deg hcgbar hngbar0 (by omega)
    omega
  have hgbar0_lead_sq : gbar0.u.leadingCoeff ^ 2 = ((a₀ : ZMod p) * gbar0.v.leadingCoeff) ^ 2 := by
    have hc2m : (gbar0.u ^ 2 - Dbar * gbar0.v ^ 2).coeff (2 * m) = 0 := by
      change (hnorm gbar0).coeff (2 * m) = 0
      rw [hngbar0, Polynomial.coeff_C, if_neg (by omega)]
    rw [Polynomial.coeff_sub] at hc2m
    have h1 : (gbar0.u ^ 2).coeff (2 * m) = gbar0.u.leadingCoeff ^ 2 := by
      have hdu : (gbar0.u ^ 2).natDegree = 2 * m := by rw [Polynomial.natDegree_pow, hdeg_gbar0]
      rw [← hdu, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
    have hD0 : Dbar ≠ 0 := fun h0 => by have hdeg' : Dbar.natDegree = 2 * d := hD_p_deg; rw [h0, Polynomial.natDegree_zero] at hdeg'; omega
    have hv0 : gbar0.v ≠ 0 := (pell_deg_v hD_p_deg hcgbar hngbar0 (by omega)).1
    have h2' : (Dbar * gbar0.v ^ 2).coeff (2 * m) = (a₀ : ZMod p) ^ 2 * gbar0.v.leadingCoeff ^ 2 := by
      have hdv : (Dbar * gbar0.v ^ 2).natDegree = 2 * m := by
        rw [Polynomial.natDegree_mul hD0 (pow_ne_zero 2 hv0), hD_p_deg, Polynomial.natDegree_pow]
        omega
      rw [← hdv, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
        hlead_p]
    rw [h1, h2'] at hc2m
    linear_combination hc2m
  have hgbar0_signs : gbar0.u.leadingCoeff = (a₀ : ZMod p) * gbar0.v.leadingCoeff ∨
      gbar0.u.leadingCoeff = -((a₀ : ZMod p) * gbar0.v.leadingCoeff) := by
    have : (gbar0.u.leadingCoeff - (a₀ : ZMod p) * gbar0.v.leadingCoeff) *
        (gbar0.u.leadingCoeff + (a₀ : ZMod p) * gbar0.v.leadingCoeff) = 0 := by
      linear_combination hgbar0_lead_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let gbar : HypRing (ZMod p) Dbar :=
    if gbar0.u.leadingCoeff = (a₀ : ZMod p) * gbar0.v.leadingCoeff then gbar0 else conj Dbar gbar0
  have hgbar_norm : hnorm gbar = Polynomial.C cgbar := by
    dsimp only [gbar]; split_ifs <;> simp [hngbar0, hnorm_conj]
  have hgbar_deg : gbar.u.natDegree = m := by
    dsimp only [gbar]; split_ifs <;> simp [hdeg_gbar0, conj_u]
  have hgbar_v_deg : gbar.v.natDegree + d = m := by
    have := pell_deg_v hD_p_deg hcgbar hgbar_norm (by omega)
    omega
  have hgbar_pos : PowerSeries.coeff 0
      (evalPlus Dbar d (a₀ : ZMod p) (2 * (a₀ : ZMod p))⁻¹ m gbar) ≠ 0 := by
    rw [evalPlus_coeff_zero]
    have hu_m : gbar.u.coeff m = gbar.u.leadingCoeff := by rw [← hgbar_deg]; rfl
    have hv_md : gbar.v.coeff (m - d) = gbar.v.leadingCoeff := by
      have : m - d = gbar.v.natDegree := by omega
      rw [this]; rfl
    rw [hu_m, hv_md]
    have hlead_eq : gbar.u.leadingCoeff = (a₀ : ZMod p) * gbar.v.leadingCoeff := by
      dsimp only [gbar]
      split_ifs with hs
      · exact hs
      · have hs' := hgbar0_signs.resolve_left hs
        rw [conj_u, conj_v, Polynomial.leadingCoeff_neg]
        linear_combination hs'
    rw [hlead_eq]
    have hgu_ne : gbar.u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hgbar_deg; omega)
    have hv_ne : (a₀ : ZMod p) * gbar.v.leadingCoeff ≠ 0 := by rwa [← hlead_eq]
    have : (a₀ : ZMod p) * gbar.v.leadingCoeff + gbar.v.leadingCoeff * (a₀ : ZMod p) =
        2 * ((a₀ : ZMod p) * gbar.v.leadingCoeff) := by ring
    rw [this]
    exact mul_ne_zero h2p hv_ne
  -- Step 4: Factor fbar = lam * gbar^kpow with n = kpow * m.
  have hm_min_pell : ∀ r : ℕ, 0 < r → r < m →
      ¬ ∃ h : HypRing (ZMod p) Dbar, (∃ c : ZMod p, c ≠ 0 ∧ hnorm h = Polynomial.C c) ∧ h.u.natDegree = r := by
    intro r hr hrm hex_h
    exact hm_min r hr hrm ((isPrincipalInftyMul_iff_pell h2p hd hD_p_deg hD_p_sq ha₀_p_ne hlead_p hr).mpr hex_h)
  obtain ⟨kpow, lam, hkpow1, hn_eq, hlam0, hfbar_fac⟩ :=
    pell_factor_mod_p h2p hd hD_p_deg hD_p_sq ha₀_p_ne hlead_p hn_pos hm_pos hm_min_pell
      fbar gbar hc₀_p_ne hcgbar hfbar_norm hgbar_norm hfbar_deg hgbar_deg hfbar_pos hgbar_pos
  -- If kpow = 1, then m = n immediately!
  by_cases hk1 : kpow = 1
  · rw [hk1, one_mul] at hn_eq
    exact hn_eq.symm
  -- Otherwise kpow ≥ 2 and p ∤ kpow: derive a contradiction by Hensel lifting + descent to ℚ!
  exfalso
  have hk2 : 2 ≤ kpow := by omega
  have hp_ndvd_k : ¬ (p ∣ kpow) := fun hdvd => hp_ndvd_n (by rw [hn_eq]; exact dvd_mul_of_dvd_left hdvd m)
  have hk_unit : IsUnit (kpow : ℤ_[p]) := by
    rw [padicInt_isUnit_iff_not_dvd]
    intro hdvd
    have h1 : (p : ℤ) ∣ (kpow : ℤ) := by
      have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 (kpow : ℤ)).mp (by simpa using hdvd)
      simpa using this
    exact hp_ndvd_k (Int.natCast_dvd_natCast.mp h1)
  have ha₀_ndvd : ¬ (p : ℤ) ∣ a₀ := fun hdvd =>
    ha₀_p_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd a₀ p).mpr hdvd)
  have ha₀_unit : IsUnit (a₀ : ℤ_[p]) := by
    rw [padicInt_isUnit_iff_not_dvd]
    intro hdvd
    have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 a₀).mp (by simpa using hdvd)
    exact ha₀_ndvd (by simpa using this)
  have h2_unit : IsUnit (2 : ℤ_[p]) := by
    rw [padicInt_isUnit_iff_not_dvd]
    intro hdvd
    have h1 : (p : ℤ) ∣ (2 : ℤ) := by
      have h0 := (PadicInt.pow_p_dvd_int_iff (p := p) 1 2).mp (by simpa using hdvd)
      simpa using h0
    have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using h1)
    have hle := Nat.le_of_dvd (by decide) h2nat
    have := hp.two_le
    omega
  obtain ⟨u2a, hu2a⟩ := h2_unit.mul ha₀_unit
  let inv2a_p : ℤ_[p] := (u2a⁻¹ : ℤ_[p]ˣ)
  have hinv2a_p : inv2a_p * (2 * (a₀ : ℤ_[p])) = 1 := by
    rw [← hu2a]; exact Units.inv_mul u2a
  -- Set up Dp = D over ℤ_[p] and scaled f ∈ HypRing ℤ_[p] Dp reducing to gbar^kpow.
  let Dp : ℤ_[p][X] := D.map (Int.castRingHom ℤ_[p])
  have hDp_map_ZMod : Dp.map PadicInt.toZMod = Dbar := by
    dsimp only [Dp, Dbar]
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hDp_deg : Dp.natDegree ≤ 2 * d := (Polynomial.natDegree_map_le).trans (le_of_eq hdeg)
  have hDp_coeff : Dp.coeff (2 * d) = (a₀ : ℤ_[p]) ^ 2 := by
    rw [Polynomial.coeff_map, ← hdeg, ← Polynomial.leadingCoeff, hlead_Z]
    simp
  let lam_inv_p : ℤ_[p] := ((lam⁻¹).val : ℕ)
  have hlam_inv_map : PadicInt.toZMod lam_inv_p = lam⁻¹ := by
    simp [lam_inv_p]
  have hlam_inv_unit : IsUnit lam_inv_p := by
    rw [padicInt_isUnit_iff_not_dvd, ← padicInt_toZMod_eq_zero_iff, hlam_inv_map]
    exact inv_ne_zero hlam0
  let f : HypRing ℤ_[p] Dp := ofConst Dp lam_inv_p * mapHyp (Int.castRingHom ℤ_[p]) D g_ori
  let cf : ℤ_[p] := lam_inv_p ^ 2 * (c₀ : ℤ_[p])
  have hc₀_unit : IsUnit (c₀ : ℤ_[p]) := by
    rw [padicInt_isUnit_iff_not_dvd]
    intro hdvd
    have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 c₀).mp (by simpa using hdvd)
    exact hc₀_ndvd (by simpa using this)
  have hcf_unit : IsUnit cf := (hlam_inv_unit.pow 2).mul hc₀_unit
  have hf_norm : hnorm f = Polynomial.C cf := by
    dsimp only [f, cf]
    rw [hnorm_mul, hnorm_ofConst, hnorm_mapHyp, hg_ori_norm, Polynomial.map_C, ← map_mul]
    rfl
  have hf_deg : HasDegBound d (kpow * m) f := by
    rw [← hn_eq]
    exact hasDegBound_ofConst_mul _ (hasDegBound_mapHyp _ ⟨le_of_eq (by rw [hg_ori_u, hdeg_g₀]),
      le_of_eq hg_ori_deg_v⟩)
  -- Check reduction of f to ZMod p equals gbar^kpow (after transporting along hDp_map_ZMod).
  let gbar' : HypRing (ZMod p) (Dp.map PadicInt.toZMod) := ⟨gbar.u, gbar.v⟩
  have hf_red : mapHyp PadicInt.toZMod Dp f = gbar' ^ kpow := by
    have hf_map_eq : (mapHyp PadicInt.toZMod Dp f).u = (ofConst Dbar lam⁻¹ * fbar).u ∧
        (mapHyp PadicInt.toZMod Dp f).v = (ofConst Dbar lam⁻¹ * fbar).v := by
      constructor
      · simp only [f, fbar, mapHyp_u, ofConst_mul_u, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_map, hlam_inv_map]
        congr 2
        exact RingHom.ext_int _ _
      · simp only [f, fbar, mapHyp_v, ofConst_mul_v, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_map, hlam_inv_map]
        congr 2
        exact RingHom.ext_int _ _
    have hcancel : ofConst Dbar lam⁻¹ * fbar = gbar ^ kpow := by
      rw [hfbar_fac, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam0, map_one, one_mul]
    have hpow_u : ∀ j, (gbar' ^ j).u = (gbar ^ j).u ∧ (gbar' ^ j).v = (gbar ^ j).v := by
      intro j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        constructor
        · simp only [pow_succ, mul_u, ih.1, ih.2, hDp_map_ZMod]; rfl
        · simp only [pow_succ, mul_v, ih.1, ih.2]; rfl
    apply HypRing.ext
    · rw [hf_map_eq.1, hcancel, (hpow_u kpow).1]
    · rw [hf_map_eq.2, hcancel, (hpow_u kpow).2]
  -- Check evalMinus (kpow * m) f vanishes for all i < 2 * kpow * m!
  have hF_f0_ne : PowerSeries.coeff 0 (evalPlus Dp d (a₀ : ℤ_[p]) inv2a_p (kpow * m) f) ≠ 0 := by
    intro h0
    have hred0 := congrArg PadicInt.toZMod h0
    rw [map_zero, ← PowerSeries.coeff_map, evalPlus_map, hf_red] at hred0
    have ha_map : PadicInt.toZMod (a₀ : ℤ_[p]) = (a₀ : ZMod p) := by simp
    have hinv_map : PadicInt.toZMod inv2a_p = (2 * (a₀ : ZMod p))⁻¹ := by
      have := congrArg PadicInt.toZMod hinv2a_p
      simp only [map_mul, map_ofNat, ha_map, map_one] at this
      exact eq_inv_of_mul_eq_one_left this
    have hbgbar' : HasDegBound d m gbar' := ⟨le_of_eq hgbar_deg, le_of_eq hgbar_v_deg⟩
    have hDp_deg_z : (Dp.map PadicInt.toZMod).natDegree = 2 * d := by rw [hDp_map_ZMod]; exact hD_p_deg
    have hDp_coeff_z : (Dp.map PadicInt.toZMod).coeff (2 * d) = (a₀ : ZMod p) ^ 2 := by
      rw [hDp_map_ZMod, ← hD_p_deg, ← Polynomial.leadingCoeff]; exact hlead_p
    have hinv_z : (2 * (a₀ : ZMod p))⁻¹ * (2 * (a₀ : ZMod p)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero h2p ha₀_p_ne)
    rw [ha_map, hinv_map, evalPlus_pow (le_of_eq hDp_deg_z) hDp_coeff_z hinv_z (by omega) hbgbar',
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff] at hred0
    have hne : PowerSeries.coeff 0
        (evalPlus (Dp.map PadicInt.toZMod) d (a₀ : ZMod p) (2 * (a₀ : ZMod p))⁻¹ m gbar') ≠ 0 := by
      rw [evalPlus_coeff_zero]
      have := hgbar_pos
      rwa [evalPlus_coeff_zero] at this
    exact pow_ne_zero kpow hne hred0
  have hf_G_zero : ∀ i < 2 * kpow * m,
      PowerSeries.coeff i (evalMinus Dp d (a₀ : ℤ_[p]) inv2a_p (kpow * m) f) = 0 := by
    refine coeff_eq_zero_of_mul_coeff_zero hF_f0_ne fun i hi => ?_
    rw [evalPlus_mul_evalMinus hDp_deg hDp_coeff hinv2a_p hf_deg, hf_norm, shiftRecip_C,
      PowerSeries.coeff_X_pow_mul']
    have : ¬ (2 * (kpow * m) ≤ i) := by rw [← mul_assoc]; exact not_le_of_gt hi
    rw [if_neg this]
  -- Step 5: Build the Hensel lifting sequence gSeq : ℕ → HypRing ℤ_[p] Dp!
  have hDp_deg_z : (Dp.map PadicInt.toZMod).natDegree = 2 * d := by rw [hDp_map_ZMod]; exact hD_p_deg
  have hDp_sq_z : Squarefree (Dp.map PadicInt.toZMod) := by rw [hDp_map_ZMod]; exact hD_p_sq
  have hgbar'_norm : hnorm gbar' = Polynomial.C cgbar := by
    dsimp only [gbar', hnorm]
    rw [hDp_map_ZMod]
    exact hgbar_norm
  have hgbar'_pos : PowerSeries.coeff 0
      (evalPlus (Dp.map PadicInt.toZMod) d (PadicInt.toZMod (a₀ : ℤ_[p]))
        (PadicInt.toZMod inv2a_p) m gbar') ≠ 0 := by
    rw [evalPlus_coeff_zero]
    have ha_map : PadicInt.toZMod (a₀ : ℤ_[p]) = (a₀ : ZMod p) := by simp
    rw [ha_map]
    have := hgbar_pos
    rwa [evalPlus_coeff_zero] at this
  let g1 : HypRing ℤ_[p] Dp := liftHypToPadic gbar'
  have hg1_deg : HasDegBound d m g1 := liftHypToPadic_hasDegBound ⟨le_of_eq hgbar_deg, le_of_eq hgbar_v_deg⟩
  have hg1_red : mapHyp PadicInt.toZMod Dp g1 = gbar' := liftHypToPadic_map gbar'
  have hg1_pow : HypModPow p 1 (g1 ^ kpow) f := by
    have hmap_eq : mapHyp PadicInt.toZMod Dp (g1 ^ kpow - f) = 0 := by
      rw [map_sub, map_pow, hg1_red, hf_red, sub_self]
    refine ⟨?_, ?_⟩
    · intro i
      rw [pow_one, ← padicInt_toZMod_eq_zero_iff, ← Polynomial.coeff_map]
      have hu := congrArg (fun x => x.u.coeff i) hmap_eq
      rw [mapHyp_u, sub_u, zero_u, Polynomial.coeff_zero] at hu
      exact hu
    · intro i
      rw [pow_one, ← padicInt_toZMod_eq_zero_iff, ← Polynomial.coeff_map]
      have hv := congrArg (fun x => x.v.coeff i) hmap_eq
      rw [mapHyp_v, sub_v, zero_v, Polynomial.coeff_zero] at hv
      exact hv
  -- Define the sequence recursively via Classical.choose on hensel_step.
  let GoodAt : ℕ → Type := fun r =>
    { g : HypRing ℤ_[p] Dp //
      HasDegBound d m g ∧ mapHyp PadicInt.toZMod Dp g = gbar' ∧ HypModPow p (r + 1) (g ^ kpow) f }
  have hstep_fn : ∀ r : ℕ, ∀ x : GoodAt r,
      { y : GoodAt (r + 1) // HypModPow p (r + 1) y.1 x.1 } := fun r x => by
    have hex := hensel_step hp2 hd hDp_deg hDp_deg_z hDp_sq_z hDp_coeff hinv2a_p ha₀_unit hcf_unit
      hm_pos hk2 hk_unit (Nat.succ_pos r) f hf_deg hf_norm hf_G_zero gbar' hcgbar hgbar'_norm
      hgbar_deg hgbar'_pos x.1 x.2.1 x.2.2.1 x.2.2.2
    exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1,
      (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2.2⟩,
      (Classical.choose_spec hex).2.2.1⟩
  let seqG : ∀ r : ℕ, GoodAt r := Nat.rec ⟨g1, hg1_deg, hg1_red, hg1_pow⟩
    (fun r prev => (hstep_fn r prev).1)
  -- Extract coefficient limits in ℤ_[p] for j ≤ m (for u) and j ≤ m - d (for v).
  have hstep_u : ∀ j : ℕ, ∀ r ≥ 1,
      (p : ℤ_[p]) ^ r ∣ ((seqG r).1.u.coeff j - (seqG (r - 1)).1.u.coeff j) := by
    intro j r hr
    cases r with
    | zero => omega
    | succ r =>
      have hmod := (hstep_fn r (seqG r)).2.1 j
      simpa [seqG, Polynomial.coeff_sub] using hmod
  have hstep_v : ∀ j : ℕ, ∀ r ≥ 1,
      (p : ℤ_[p]) ^ r ∣ ((seqG r).1.v.coeff j - (seqG (r - 1)).1.v.coeff j) := by
    intro j r hr
    cases r with
    | zero => omega
    | succ r =>
      have hmod := (hstep_fn r (seqG r)).2.2 j
      simpa [seqG, Polynomial.coeff_sub] using hmod
  have hlim_u : ∀ j : ℕ, ∃ L : ℤ_[p], ∀ r ≥ 1, (p : ℤ_[p]) ^ r ∣ (L - (seqG (r - 1)).1.u.coeff j) := by
    intro j
    refine padicInt_limit_of_step_dvd (fun r => (seqG (r - 1)).1.u.coeff j) ?_
    intro r hr
    have := hstep_u j r hr
    simpa [Nat.add_sub_cancel] using this
  have hlim_v : ∀ j : ℕ, ∃ L : ℤ_[p], ∀ r ≥ 1, (p : ℤ_[p]) ^ r ∣ (L - (seqG (r - 1)).1.v.coeff j) := by
    intro j
    refine padicInt_limit_of_step_dvd (fun r => (seqG (r - 1)).1.v.coeff j) ?_
    intro r hr
    have := hstep_v j r hr
    simpa [Nat.add_sub_cancel] using this
  choose lu hlu using hlim_u
  choose lv hlv using hlim_v
  have hdm : d ≤ m := by omega
  let Alim : ℤ_[p][X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (lu j) * Polynomial.X ^ j
  let Blim : ℤ_[p][X] := ∑ j ∈ Finset.range (m - d + 1), Polynomial.C (lv j) * Polynomial.X ^ j
  let gLim : HypRing ℤ_[p] Dp := ⟨Alim, Blim⟩
  have hAlim_coeff : ∀ j, Alim.coeff j = if j ≤ m then lu j else 0 := by
    intro j
    dsimp only [Alim]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ m
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro l _ hlj; rw [if_neg (Ne.symm hlj)]
      · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro l hl; rw [Finset.mem_range] at hl; rw [if_neg (by omega)]
  have hBlim_coeff : ∀ j, Blim.coeff j = if j ≤ m - d then lv j else 0 := by
    intro j
    dsimp only [Blim]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ m - d
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro l _ hlj; rw [if_neg (Ne.symm hlj)]
      · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro l hl; rw [Finset.mem_range] at hl; rw [if_neg (by omega)]
  have hgLim_deg : HasDegBound d m gLim := by
    refine ⟨?_, ?_⟩
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [hAlim_coeff, if_neg (by omega)]
    · have hv : Blim.natDegree ≤ m - d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
          rw [hBlim_coeff, if_neg (by omega)]
      dsimp only [gLim]
      omega
  -- Show gLim ≡ seqG (r - 1) [mod p^r] for all r ≥ 1!
  have hgLim_mod : ∀ r ≥ 1, HypModPow p r gLim (seqG (r - 1)).1 := by
    intro r hr
    refine ⟨?_, ?_⟩
    · intro j
      rw [Polynomial.coeff_sub]
      change (p : ℤ_[p]) ^ r ∣ Alim.coeff j - (seqG (r - 1)).1.u.coeff j
      rw [hAlim_coeff]
      by_cases hj : j ≤ m
      · rw [if_pos hj]; exact hlu j r hr
      · rw [if_neg hj]
        have h0 : (seqG (r - 1)).1.u.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (seqG (r - 1)).2.1.1 (by omega))
        rw [h0, sub_zero]; exact dvd_zero _
    · intro j
      rw [Polynomial.coeff_sub]
      change (p : ℤ_[p]) ^ r ∣ Blim.coeff j - (seqG (r - 1)).1.v.coeff j
      rw [hBlim_coeff]
      by_cases hj : j ≤ m - d
      · rw [if_pos hj]; exact hlv j r hr
      · rw [if_neg hj]
        have h0 : (seqG (r - 1)).1.v.coeff j = 0 := by
          have hvle := (seqG (r - 1)).2.1.2
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, sub_zero]; exact dvd_zero _
  -- Deduce gLim^kpow = f!
  have hgLim_pow_eq : gLim ^ kpow = f := by
    have hpow_mod : ∀ r ≥ 1, HypModPow p r (gLim ^ kpow) f := by
      intro r hr
      obtain ⟨z, hz⟩ := hypModPow_iff_exists.mp (hgLim_mod r hr)
      have hpow_sub : HypModPow p r (gLim ^ kpow) ((seqG (r - 1)).1 ^ kpow) := by
        rw [hypModPow_iff_exists]
        have h1 : gLim = (seqG (r - 1)).1 + ofConst Dp ((p : ℤ_[p]) ^ r) * z :=
          (eq_add_of_sub_eq hz).trans (add_comm _ _)
        rw [h1]
        exact hyp_add_pow_sub_mod (seqG (r - 1)).1 z kpow
      obtain ⟨w₁, hw₁⟩ := hypModPow_iff_exists.mp hpow_sub
      have hseq_pow : HypModPow p r ((seqG (r - 1)).1 ^ kpow) f := by
        have hsub_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr
        have h0 := (seqG (r - 1)).2.2.2
        exact ⟨fun j => by rw [← hsub_eq]; exact h0.1 j,
          fun j => by rw [← hsub_eq]; exact h0.2 j⟩
      obtain ⟨w₂, hw₂⟩ := hypModPow_iff_exists.mp hseq_pow
      refine hypModPow_iff_exists.mpr ⟨w₁ + w₂, ?_⟩
      calc gLim ^ kpow - f = (gLim ^ kpow - (seqG (r - 1)).1 ^ kpow) + ((seqG (r - 1)).1 ^ kpow - f) := by ring
        _ = ofConst Dp ((p : ℤ_[p]) ^ r) * (w₁ + w₂) := by rw [hw₁, hw₂]; ring
    apply HypRing.ext
    · ext j
      apply sub_eq_zero.mp
      rw [← Polynomial.coeff_sub]
      exact padicInt_eq_zero_of_forall_pow_dvd fun r hr => (hpow_mod r hr).1 j
    · ext j
      apply sub_eq_zero.mp
      rw [← Polynomial.coeff_sub]
      exact padicInt_eq_zero_of_forall_pow_dvd fun r hr => (hpow_mod r hr).2 j
  -- Deduce hnorm gLim = C c_lim, gLim.u.coeff m ≠ 0, and evalMinus m gLim vanishes for i < 2 * m.
  have hgLim_norm_const : hnorm gLim = Polynomial.C ((hnorm gLim).coeff 0) := by
    have hpow_norm : (hnorm gLim) ^ kpow = Polynomial.C cf := by
      rw [← hnorm_pow, hgLim_pow_eq, hf_norm]
    have hdeg0 : (hnorm gLim).natDegree = 0 := by
      have := congrArg Polynomial.natDegree hpow_norm
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at this
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hgLim_red : mapHyp PadicInt.toZMod Dp gLim = gbar' := by
    have h1 := hgLim_mod 1 le_rfl
    have hmap_sub : mapHyp PadicInt.toZMod Dp (gLim - (seqG 0).1) = 0 := by
      apply HypRing.ext
      · rw [mapHyp_u, sub_u, zero_u, padicInt_toZMod_map_poly_eq_zero_iff]
        intro i; simpa using h1.1 i
      · rw [mapHyp_v, sub_v, zero_v, padicInt_toZMod_map_poly_eq_zero_iff]
        intro i; simpa using h1.2 i
    rw [map_sub, sub_eq_zero] at hmap_sub
    exact hmap_sub.trans (seqG 0).2.2.1
  have hgLim_m : gLim.u.coeff m ≠ 0 := by
    intro h0
    have hbar0 : gbar'.u.coeff m = 0 := by
      rw [← hgLim_red, mapHyp_u, Polynomial.coeff_map, h0, map_zero]
    have hlc : gbar.u.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hgbar_deg]
      exact hbar0
    have hg0 : gbar.u = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hg0, Polynomial.natDegree_zero] at hgbar_deg
    omega
  have hgLim_F0_ne : PowerSeries.coeff 0 (evalPlus Dp d (a₀ : ℤ_[p]) inv2a_p m gLim) ≠ 0 := by
    intro h0
    have h1 := congrArg PadicInt.toZMod h0
    rw [map_zero, ← PowerSeries.coeff_map, evalPlus_map, hgLim_red] at h1
    exact hgbar'_pos h1
  have hgLim_low : ∀ i < 2 * m,
      PowerSeries.coeff i (evalMinus Dp d (a₀ : ℤ_[p]) inv2a_p m gLim) = 0 := by
    refine coeff_eq_zero_of_mul_coeff_zero hgLim_F0_ne fun i hi => ?_
    rw [evalPlus_mul_evalMinus hDp_deg hDp_coeff hinv2a_p hgLim_deg, hgLim_norm_const,
      shiftRecip_C, PowerSeries.coeff_X_pow_mul']
    rw [if_neg (not_le_of_gt hi)]
  -- Step 6: Descend to a rational Pell solution of degree m < n, contradicting hord_Q_a₀!
  obtain ⟨gQ_small, hnorm_small, hdeg_small⟩ :=
    descent_to_rat_pell hd hdeg hsq_Q ha₀ hlead_Z hm_pos hdm hinv2a_p gLim hgLim_deg hgLim_m hgLim_low
  have hprin_Q_m : IsPrincipalInftyMul ℚ (D.map (Int.castRingHom ℚ)) d (a₀ : ℚ) m :=
    (isPrincipalInftyMul_iff_pell h2Q hd hD_Q_deg hsq_Q ha₀_Q_ne hlead_Q hm_pos).mpr
      ⟨gQ_small, hnorm_small, hdeg_small⟩
  have hm_lt_n : m < n := by
    rw [hn_eq]
    exact lt_mul_of_one_lt_left hm_pos (by omega)
  exact hord_Q_a₀.2.2 m hm_pos hm_lt_n hprin_Q_m

end OMA_mo_229029_Proof

theorem OMA.solution : type_of% @OMA.S_mo_229029.main :=
  OMA_mo_229029_Proof.main_proof
