import OMAStatements.S_mo_263760
open OMA.S_mo_263760

namespace DeterminantZeta

open PowerSeries

noncomputable def pointZeta (N : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.mk (fun n => (N n : ℚ) / (n : ℚ))) (PowerSeries.exp ℚ)

def Bounded (N : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧ P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
    (Q : PowerSeries ℚ) * pointZeta N = (P : PowerSeries ℚ)

theorem pointZeta_constant (N : ℕ → ℕ) : constantCoeff (pointZeta N) = 1 := by
  let g : PowerSeries ℚ := mk (fun n => (N n : ℚ) / (n : ℚ))
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' (by
    simp [g])
  change constantCoeff ((exp ℚ).subst g) = 1
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
  · simp
  · intro j hj
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [g, zero_pow hj]

theorem pointZeta_derivative (N : ℕ → ℕ) :
    derivative ℚ (pointZeta N) = pointZeta N * mk (fun n => (N (n+1) : ℚ)) := by
  let g : PowerSeries ℚ := mk (fun n => (N n : ℚ) / (n : ℚ))
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' (by
    simp [g])
  have hd : derivative ℚ g = mk (fun n => (N (n+1) : ℚ)) := by
    ext n
    rw [coeff_derivative]
    simp only [g, coeff_mk, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ (by positivity)
  change derivative ℚ ((exp ℚ).subst g) = (exp ℚ).subst g * _
  rw [derivative_subst hg, derivative_exp, hd]

section Trace

variable {F : Type*} [Field F]

noncomputable def factors : List F → Polynomial F
  | [] => 1
  | a :: t => (1 - Polynomial.C a * Polynomial.X) * factors t

noncomputable def sums (t : List F) (n : ℕ) : F :=
  (t.map (fun a => a ^ n)).sum

noncomputable def series (t : List F) : PowerSeries F :=
  mk fun n => sums t (n+1)

theorem factors_constant (t : List F) : constantCoeff (factors t : PowerSeries F) = 1 := by
  induction t with
  | nil => simp [factors]
  | cons a t ih =>
    rw [factors, Polynomial.coe_mul, map_mul, ih, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    simp

theorem factors_degree (t : List F) : (factors t).natDegree ≤ t.length := by
  induction t with
  | nil => simp [factors]
  | cons a t ih =>
    rw [factors, List.length_cons, Nat.add_comm]
    refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ ih)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

theorem geo (a : F) :
    (1 - C a * X) * (mk (fun n => a ^ (n+1)) : PowerSeries F) = C a := by
  rw [sub_mul, one_mul, mul_right_comm (C a)]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_sub, coeff_succ_mul_X, coeff_C_mul, coeff_mk, coeff_mk, coeff_C]
    simp [pow_succ, mul_comm]

theorem series_cons (a : F) (t : List F) :
    series (a :: t) = mk (fun n => a ^ (n+1)) + series t := by
  ext n
  simp [series, sums]

theorem factors_derivative (t : List F) :
    derivative F (factors t : PowerSeries F) = -(factors t : PowerSeries F) * series t := by
  induction t with
  | nil =>
    have h : series ([] : List F) = 0 := by ext n; simp [series, sums]
    rw [factors, Polynomial.coe_one, derivative_one, h, mul_zero]
  | cons a t ih =>
    rw [series_cons, factors, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, ih, map_sub, derivative_one, Derivation.leibniz,
      derivative_X, derivative_C, smul_eq_mul, smul_eq_mul]
    linear_combination (factors t : PowerSeries F) * geo a

theorem equation_unique [CharZero F] {f g a : PowerSeries F}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (df : derivative F f = f * a) (dg : derivative F g = g * a) : f = g := by
  have hu : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
  have hv : f * g⁻¹ = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_inv', df, dg, derivative_one]
      linear_combination -f * g⁻¹ * a * hu
    · rw [map_mul, map_one, hf, constantCoeff_inv, hg, inv_one, one_mul]
  calc
    f = f * (g * g⁻¹) := by rw [hu, mul_one]
    _ = (f * g⁻¹) * g := by ring
    _ = g := by rw [hv, one_mul]

theorem map_pointZeta_derivative [Algebra ℚ F] (N : ℕ → ℕ) :
    derivative F (PowerSeries.map (algebraMap ℚ F) (pointZeta N)) =
      PowerSeries.map (algebraMap ℚ F) (pointZeta N) * mk (fun n => (N (n+1) : F)) := by
  have hm : ∀ f : PowerSeries ℚ, derivative F (PowerSeries.map (algebraMap ℚ F) f) =
      PowerSeries.map (algebraMap ℚ F) (derivative ℚ f) := by
    intro f
    ext n
    simp only [coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]
  rw [hm, pointZeta_derivative, map_mul]
  congr 1
  ext n
  simp

theorem power_sum_identity [CharZero F] [Algebra ℚ F] (N : ℕ → ℕ) (u v : List F)
    (h : ∀ n : ℕ, 0 < n → (N n : F) = sums v n - sums u n) :
    (factors v : PowerSeries F) * PowerSeries.map (algebraMap ℚ F) (pointZeta N) =
      (factors u : PowerSeries F) := by
  have hs : (mk (fun n => (N (n+1) : F)) : PowerSeries F) = series v - series u := by
    ext n
    rw [coeff_mk, h _ (Nat.succ_pos n), map_sub, series, series, coeff_mk, coeff_mk]
  apply equation_unique (a := -series u)
  · rw [map_mul, factors_constant, one_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, pointZeta_constant, map_one]
  · exact factors_constant u
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_pointZeta_derivative, hs,
      factors_derivative]
    ring
  · rw [factors_derivative]
    ring

theorem project_coefficients [Algebra ℚ F] (L : F →ₗ[ℚ] ℚ) (p : Polynomial F) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ p.natDegree ∧ ∀ i, q.coeff i = L (p.coeff i) := by
  let f : PowerSeries ℚ := mk (fun i => L (p.coeff i))
  refine ⟨trunc (p.natDegree+1) f, Nat.le_of_lt_succ (natDegree_trunc_lt f _), ?_⟩
  intro i
  rw [coeff_trunc]
  split_ifs with hi
  · exact coeff_mk _ _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), map_zero]

theorem descend [Algebra ℚ F] (N : ℕ → ℕ) (d : ℕ) (P Q : Polynomial F)
    (hQ : constantCoeff (Q : PowerSeries F) = 1)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (he : (Q : PowerSeries F) * PowerSeries.map (algebraMap ℚ F) (pointZeta N) =
      (P : PowerSeries F)) : Bounded N d := by
  let ι : ℚ →ₗ[ℚ] F := Algebra.linearMap ℚ F
  have hi : Function.Injective ι := (algebraMap ℚ F).injective
  obtain ⟨L, hL⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h1 : L 1 = 1 := by
    have ht : L (algebraMap ℚ F 1) = 1 := DFunLike.congr_fun hL 1
    rwa [map_one] at ht
  obtain ⟨p, dp, cp⟩ := project_coefficients L P
  obtain ⟨q, dq, cq⟩ := project_coefficients L Q
  refine ⟨p, q, ?_, dp.trans hp, dq.trans hq, ?_⟩
  · rw [cq, ← Polynomial.constantCoeff_coe, hQ, h1]
  · ext n
    have ht := congrArg (fun f : PowerSeries F => L (coeff n f)) he
    simp only [coeff_mul, Polynomial.coeff_coe, coeff_map, map_sum] at ht
    rw [coeff_mul, Polynomial.coeff_coe, cp, ← ht]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Polynomial.coeff_coe, cq, mul_comm (Q.coeff _), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]

theorem rational_of_traces [CharZero F] [Algebra ℚ F] (N : ℕ → ℕ) (d : ℕ) (u v : List F)
    (hu : u.length ≤ d) (hv : v.length ≤ d)
    (h : ∀ n : ℕ, 0 < n → (N n : F) = sums v n - sums u n) : Bounded N d :=
  descend N d (factors u) (factors v) (factors_constant v) ((factors_degree u).trans hu)
    ((factors_degree v).trans hv) (power_sum_identity N u v h)

end Trace

section SizeOne

def linearIndex : CoeffIndex 1 := fun _ => 1

variable {K : Type*} [Field K]

theorem coeff_size_one (A : Variables 1 → Variables 1 → K) (e : CoeffIndex 1) :
    coefficients (determinantPolynomial A) e =
      if e = linearIndex then A (0, 0) default else 0 := by
  classical
  have he : Finsupp.single (default : Variables 1) (1 : ℕ) =
      Finsupp.equivFunOnFinite.symm (fun v => (e v).val) ↔ e = linearIndex := by
    constructor
    · intro h
      funext v
      have h' := DFunLike.congr_fun h v
      rw [Finsupp.single_apply, if_pos (Subsingleton.elim _ _)] at h'
      exact Fin.ext h'.symm
    · rintro rfl
      ext v
      rw [Finsupp.single_apply, if_pos (Subsingleton.elim _ _)]
      rfl
  rw [coefficients, determinantPolynomial, Matrix.det_fin_one, Matrix.of_apply,
    Finset.sum_eq_single (default : Variables 1)]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h : e = linearIndex
    · rw [if_pos (he.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt he.mp h), if_neg h, mul_zero]
  · intro b _ h; exact (h (Subsingleton.elim _ _)).elim
  · simp

theorem cone_size_one (x : CoeffIndex 1 → K) :
    InDeterminantCone x ↔ ∀ e, e ≠ linearIndex → x e = 0 := by
  constructor
  · intro h e he
    have hx := h (MvPolynomial.X e) (by
      intro A
      rw [MvPolynomial.eval_X, coeff_size_one, if_neg he])
    rwa [MvPolynomial.eval_X] at hx
  · intro h P hP
    let A : Variables 1 → Variables 1 → K := fun _ _ => x linearIndex
    have ha : x = coefficients (determinantPolynomial A) := by
      funext e
      rw [coeff_size_one]
      by_cases he : e = linearIndex
      · rw [if_pos he, he]
      · rw [if_neg he, h e he]
    rw [ha]
    exact hP A

abbrev RationalVectors (m : ℕ) (K : Type*) [Field K] :=
  {x : CoeffIndex m → K // x ≠ 0 ∧
    InDeterminantCone (fun e => algebraMap K (AlgebraicClosure K) (x e))}

theorem card_size_one (K : Type*) [Field K] : Nat.card (RationalVectors 1 K) = Nat.card K - 1 := by
  classical
  have hv (x : RationalVectors 1 K) (e : CoeffIndex 1) (he : e ≠ linearIndex) :
      x.val e = 0 := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_zero]
    exact (cone_size_one _).mp x.property.2 e he
  let f : RationalVectors 1 K → {a : K // a ≠ 0} := fun x =>
    ⟨x.val linearIndex, by
      intro he
      apply x.property.1
      funext e
      by_cases h : e = linearIndex
      · subst e; exact he
      · exact hv x e h⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext e
      by_cases he : e = linearIndex
      · subst e; exact congrArg Subtype.val hxy
      · rw [hv x e he, hv y e he]
    · intro a
      let x : CoeffIndex 1 → K := fun e => if e = linearIndex then a.val else 0
      have hx : x ≠ 0 := by
        intro hx
        apply a.property
        simpa [x] using congrFun hx linearIndex
      have hc : InDeterminantCone (fun e => algebraMap K (AlgebraicClosure K) (x e)) := by
        apply (cone_size_one _).mpr
        intro e h
        simp [x, h]
      exact ⟨⟨x, hx, hc⟩, Subtype.ext (by simp [f, x])⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), ← Nat.card_congr unitsEquivNeZero, Nat.card_units]

theorem count_size_one (p r n : ℕ) [Fact p.Prime] (hr : 0 < r) (hn : 0 < n) :
    projectivePointCount 1 p r n = 1 := by
  have h : r * n ≠ 0 := (Nat.mul_pos hr hn).ne'
  change Nat.card (RationalVectors 1 (GaloisField p (r*n))) / (p^(r*n)-1) = 1
  rw [card_size_one, ← GaloisField.card p _ h]
  exact Nat.div_self (Nat.sub_pos_of_lt Finite.one_lt_card)

theorem bounded_size_one (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    Bounded (fun n => projectivePointCount 1 p r n) 1 := by
  apply rational_of_traces _ _ ([] : List ℚ) [1] (by simp) (by simp)
  intro n hn
  simp [count_size_one p r n hr hn, sums]

end SizeOne

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

abbrev Parameter (m : ℕ) := Variables m × Variables m

theorem parameter_card (m : ℕ) : Fintype.card (Parameter m) = m^4 := by
  simp [Parameter, Variables]
  ring

theorem coefficient_card (m : ℕ) : Fintype.card (CoeffIndex m) = (m+1)^(m^2) := by
  simp [CoeffIndex, Variables, sq]

noncomputable def universal (m : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin m) (Fin m) (MvPolynomial (Variables m) (MvPolynomial (Parameter m) R)) :=
  Matrix.of fun i j => ∑ v : Variables m, C (X ((i,j),v)) * X v

noncomputable def family (m : ℕ) (R : Type*) [CommRing R] (e : CoeffIndex m) :
    MvPolynomial (Parameter m) R :=
  coeff (Finsupp.equivFunOnFinite.symm (fun v => (e v).val)) (universal m R).det

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem family_map (f : R →+* S) (e : CoeffIndex m) :
    MvPolynomial.map f (family m R e) = family m S e := by
  rw [family, family, ← coeff_map, RingHom.map_det]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map (MvPolynomial.map f) ((universal m R) i j) = (universal m S) i j
  simp [universal]

theorem family_homogeneous (m : ℕ) (R : Type*) [CommRing R] (e : CoeffIndex m) :
    IsHomogeneous (family m R e) m := by
  classical
  have entry (i j : Fin m) (d : Variables m →₀ ℕ) :
      IsHomogeneous (coeff d ((universal m R) i j)) 1 := by
    rw [universal, Matrix.of_apply, coeff_sum]
    apply IsHomogeneous.sum
    intro v _
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]; exact isHomogeneous_X _ _
    · rw [mul_zero]; exact isHomogeneous_zero _ _ _
  have perm (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) (d : Variables m →₀ ℕ) :
      IsHomogeneous (coeff d (∏ i ∈ s, (universal m R) (σ i) i)) s.card := by
    induction s using Finset.induction_on generalizing d with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty, coeff_one]
      split_ifs
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm, coeff_mul]
      apply IsHomogeneous.sum
      intro x _
      exact (entry _ _ _).mul (ih _)
  rw [family, Matrix.det_apply, coeff_sum]
  apply IsHomogeneous.sum
  intro σ _
  have h := perm σ Finset.univ (Finsupp.equivFunOnFinite.symm (fun v => (e v).val))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact h
  · rw [hs, Units.neg_smul, one_smul, coeff_neg]; exact h.neg

variable {K : Type*} [Field K]

theorem family_eval (A : Parameter m → K) (e : CoeffIndex m) :
    eval A (family m K e) = coefficients (determinantPolynomial (Function.curry A)) e := by
  rw [family, ← coeff_map, RingHom.map_det, coefficients, determinantPolynomial]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map (eval A) ((universal m K) i j) = _
  simp [universal, Function.curry]

theorem cone_equations [Infinite K] (x : CoeffIndex m → K) :
    InDeterminantCone x ↔ ∀ P : MvPolynomial (CoeffIndex m) K,
      bind₁ (family m K) P = 0 → eval x P = 0 := by
  have h (A : Parameter m → K) (P : MvPolynomial (CoeffIndex m) K) :
      eval A (bind₁ (family m K) P) =
        eval (coefficients (determinantPolynomial (Function.curry A))) P := by
    change eval₂Hom (RingHom.id K) A (bind₁ (family m K) P) = _
    rw [eval₂Hom_bind₁]
    change eval (fun e => eval A (family m K e)) P = _
    simp only [family_eval]
  constructor
  · intro hx P hP
    apply hx P
    intro A
    have ht := h (Function.uncurry A) P
    rw [hP, map_zero] at ht
    exact ht.symm
  · intro hx P hP
    apply hx P
    apply MvPolynomial.funext
    intro A
    rw [h, map_zero]
    exact hP _

theorem family_totalDegree (m : ℕ) (R : Type*) [CommRing R] (e : CoeffIndex m) :
    (family m R e).totalDegree ≤ m :=
  (family_homogeneous m R e).totalDegree_le

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {m : ℕ} {K : Type*} [Field K]

theorem eval_bind {ι τ : Type*} (x : τ → K) (f : ι → MvPolynomial τ K)
    (P : MvPolynomial ι K) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P :=
  eval₂Hom_bind₁ (RingHom.id K) x f P

theorem det_scale (a : K) (A : Variables m → Variables m → K) :
    determinantPolynomial (a • A) = C (a ^ m) * determinantPolynomial A := by
  let B : Matrix (Fin m) (Fin m) (MvPolynomial (Variables m) K) :=
    Matrix.of fun i j => ∑ v : Variables m, C (A (i,j) v) * X v
  have hb : (Matrix.of fun i j : Fin m =>
      ∑ v : Variables m, C ((a • A) (i,j) v) * X v) = (C a : MvPolynomial (Variables m) K) • B := by
    apply Matrix.ext
    intro i j
    simp [B, Finset.mul_sum, mul_assoc]
  rw [determinantPolynomial, hb, Matrix.det_smul, Fintype.card_fin, ← map_pow]
  rfl

theorem cone_scale [IsAlgClosed K] (hm : 0 < m) {x : CoeffIndex m → K}
    (hx : InDeterminantCone x) (a : K) : InDeterminantCone (a • x) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  intro P hP
  let f : CoeffIndex m → MvPolynomial (CoeffIndex m) K := fun i => C a * X i
  have he (y : CoeffIndex m → K) : eval y (bind₁ f P) = eval (a • y) P := by
    rw [eval_bind]
    simp [f, Pi.smul_def, smul_eq_mul]
  rw [← he]
  apply hx
  intro A
  rw [he]
  have hh : a • coefficients (determinantPolynomial A) =
      coefficients (determinantPolynomial (b • A)) := by
    funext e
    rw [det_scale, hb, Pi.smul_apply, smul_eq_mul, coefficients, coefficients, coeff_C_mul]
  rw [hh]
  exact hP _

theorem cone_zero [IsAlgClosed K] (hm : 0 < m) :
    InDeterminantCone (m := m) (K := K) 0 := by
  have h : InDeterminantCone (coefficients (determinantPolynomial
      (0 : Variables m → Variables m → K))) := fun _ hP => hP _
  simpa only [zero_smul] using cone_scale hm h (0 : K)

def rationalCone (m : ℕ) (x : CoeffIndex m → K) : Prop :=
  InDeterminantCone (fun e => algebraMap K (AlgebraicClosure K) (x e))

theorem rational_scale (hm : 0 < m) {x : CoeffIndex m → K} (hx : rationalCone m x)
    (a : K) : rationalCone m (a • x) := by
  unfold rationalCone at *
  simpa only [Pi.smul_def, smul_eq_mul, map_mul] using
    cone_scale hm hx (algebraMap K (AlgebraicClosure K) a)

abbrev RationalPoints (m : ℕ) (K : Type*) [Field K] :=
  {z : Projectivization K (CoeffIndex m → K) // rationalCone m z.rep}

theorem card_vectors (K : Type*) [Field K] (hm : 0 < m) :
    Nat.card (RationalVectors m K) = Nat.card (RationalPoints m K) * (Nat.card K - 1) := by
  let f : RationalPoints m K × Kˣ → RationalVectors m K := fun z =>
    ⟨(z.2 : K) • z.1.val.rep, smul_ne_zero (Units.ne_zero _) z.1.val.rep_nonzero,
      rational_scale hm z.1.property _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ hxy
      have h : (a : K) • x.val.rep = (b : K) • y.val.rep := congrArg Subtype.val hxy
      have hrep : x = y := by
        apply Subtype.ext
        have ht : Projectivization.mk K x.val.rep x.val.rep_nonzero =
            Projectivization.mk K y.val.rep y.val.rep_nonzero := by
          apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
          refine ⟨a⁻¹ * b, ?_⟩
          rw [mul_smul]
          change a⁻¹ • (b • y.val.rep) = _
          have hb : b • y.val.rep = a • x.val.rep := h.symm
          rw [hb, inv_smul_smul]
        simpa only [Projectivization.mk_rep] using ht
      subst y
      exact Prod.ext rfl (Units.ext ((smul_left_injective K x.val.rep_nonzero) h))
    · rintro ⟨v,hv,hx⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := K) v hv
      have hc : rationalCone m (Projectivization.mk K v hv).rep := by
        rw [← ha]
        exact rational_scale hm hx (a : K)
      refine ⟨(⟨Projectivization.mk K v hv, hc⟩, a⁻¹), Subtype.ext ?_⟩
      change a⁻¹ • (Projectivization.mk K v hv).rep = v
      rw [← ha, inv_smul_smul]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_units]

theorem count_points (p r n : ℕ) [Fact p.Prime] (hm : 0 < m) (hr : 0 < r) (hn : 0 < n) :
    projectivePointCount m p r n = Nat.card (RationalPoints m (GaloisField p (r*n))) := by
  change Nat.card (RationalVectors m (GaloisField p (r*n))) / (p^(r*n)-1) = _
  rw [card_vectors _ hm, ← GaloisField.card p _ (Nat.mul_pos hr hn).ne',
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Finite.one_lt_card)]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι : Type*} [Fintype σ] [Fintype ι] {K : Type*} [Field K]

theorem rank_box (σ K : Type*) [Fintype σ] [Field K] (b : ℕ) :
    Module.finrank K (restrictDegree σ K b) = (b+1)^Fintype.card σ := by
  classical
  let e : {s : σ →₀ ℕ // ∀ i, s i ≤ b} ≃ (σ → Fin (b+1)) :=
    { toFun := fun s i => ⟨s.val i, Nat.lt_succ_of_le (s.property i)⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
        fun i => Nat.le_of_lt_succ (f i).isLt⟩
      left_inv := by intro a; apply Subtype.ext; ext; rfl
      right_inv := by intro a; funext i; rfl }
  unfold restrictDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  change Nat.card {s : σ →₀ ℕ // ∀ i, s i ≤ b} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

omit [Fintype σ] in
theorem degree_after_substitution {b d : ℕ} (f : ι → MvPolynomial σ K)
    (hf : ∀ i, (f i).totalDegree ≤ d)
    (P : MvPolynomial ι K) (hP : P ∈ restrictDegree ι K b) :
    (bind₁ f P).totalDegree ≤ Fintype.card ι * (b * d) := by
  rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s.support, b*d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul
        ((mem_restrictDegree ι P b).mp hP s hs i) (hf i))
    _ = s.support.card * (b*d) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

def relationBound (s n d : ℕ) := (s*d + 1)^n

theorem box_strict (s n d : ℕ) (hn : n < s) :
    (s * (relationBound s n d * d) + 1)^n < (relationBound s n d + 1)^s := by
  let b := relationBound s n d
  have hi : s * (b*d) + 1 ≤ (b+1) * (s*d + 1) := by
    nlinarith
  calc
    _ ≤ ((b+1) * (s*d + 1))^n := Nat.pow_le_pow_left hi _
    _ = (b+1)^n * b := by rw [mul_pow]; rfl
    _ < (b+1)^n * (b+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) (by positivity)
    _ = (b+1)^(n+1) := by rw [pow_succ]
    _ ≤ (b+1)^s := Nat.pow_le_pow_right (Nat.succ_pos b) hn

theorem bounded_dependence {d : ℕ} (f : ι → MvPolynomial σ K)
    (hn : Fintype.card σ < Fintype.card ι) (hf : ∀ i, (f i).totalDegree ≤ d) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      P ∈ restrictDegree ι K (relationBound (Fintype.card ι) (Fintype.card σ) d) ∧ bind₁ f P = 0 := by
  let b := relationBound (Fintype.card ι) (Fintype.card σ) d
  let D := Fintype.card ι * (b*d)
  let U := restrictDegree ι K b
  let V := restrictDegree σ K D
  let T : U →ₗ[K] V := LinearMap.codRestrict V ((bind₁ f).toLinearMap.comp U.subtype)
    (fun P => restrictTotalDegree_le_restrictDegree σ K D <|
      (mem_restrictTotalDegree σ _ _).mpr (degree_after_substitution f hf P.val P.property))
  have hr : Module.finrank K V < Module.finrank K U := by
    dsimp only [V, U, D, b]
    rw [rank_box, rank_box]
    exact box_strict _ _ _ hn
  have hk : LinearMap.ker T ≠ ⊥ := by
    intro hk
    exact (not_le.mpr hr) (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp hk))
  obtain ⟨P, hP, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨P.val, fun h => hne (Subtype.ext h), P.property, ?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp hP)

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι : Type*} {K : Type*} [Field K]

def locus (f : ι → MvPolynomial σ K) : Set (ι → K) :=
  {x | ∀ P : MvPolynomial ι K, (∀ t : σ → K, eval (fun i => eval t (f i)) P = 0) →
    eval x P = 0}

theorem mem_locus_iff [Infinite K] (f : ι → MvPolynomial σ K) (x : ι → K) :
    x ∈ locus f ↔ ∀ P : MvPolynomial ι K, bind₁ f P = 0 → eval x P = 0 := by
  constructor
  · intro h P hP
    apply h P
    intro t
    rw [← eval_bind, hP, map_zero]
  · intro h P hP
    apply h P
    apply MvPolynomial.funext
    intro t
    rw [eval_bind, hP, map_zero]

theorem in_family {m : ℕ} [Infinite K] (x : CoeffIndex m → K) :
    x ∈ locus (family m K) ↔ InDeterminantCone x :=
  (mem_locus_iff _ _).trans (cone_equations _).symm

def conePart (f : ι → MvPolynomial σ K) : Set (ι → K) :=
  {x | ∀ a : K, a • x ∈ locus f}

theorem conePart_family {m : ℕ} [IsAlgClosed K] (hm : 0 < m) (x : CoeffIndex m → K) :
    x ∈ conePart (family m K) ↔ InDeterminantCone x := by
  constructor
  · intro h
    apply (in_family x).mp
    simpa only [one_smul] using h 1
  · intro h a
    exact (in_family _).mpr (cone_scale hm h a)

noncomputable def differences (f : ι → MvPolynomial σ K) (i : ι) :
    MvPolynomial (σ ⊕ σ) K :=
  rename Sum.inl (f i) - rename Sum.inr (f i)

theorem secants (f : ι → MvPolynomial σ K) {x y : ι → K}
    (hx : x ∈ locus f) (hy : y ∈ locus f) : x - y ∈ locus (differences f) := by
  intro P h
  let g : ι → MvPolynomial ι K := fun i => X i - C (y i)
  have hg (z : ι → K) : eval z (bind₁ g P) = eval (z - y) P := by
    rw [eval_bind]
    simp [g, Pi.sub_def]
  rw [← hg]
  apply hx
  intro s
  rw [hg]
  let u : ι → K := fun i => eval s (f i)
  let k : ι → MvPolynomial ι K := fun i => C (u i) - X i
  have hk (z : ι → K) : eval z (bind₁ k P) = eval (u - z) P := by
    rw [eval_bind]
    simp [k, Pi.sub_def]
  change eval (u - y) P = 0
  rw [← hk]
  apply hy
  intro t
  rw [hk]
  simpa only [differences, map_sub, eval_rename, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, Pi.sub_def, u] using h (Sum.elim s t)

theorem grid_witness {s : ℕ} (P : MvPolynomial (Fin s) K) (T : Finset K)
    (hp : P ≠ 0) (ht : P.totalDegree < T.card) :
    ∃ x : Fin s → K, (∀ i, x i ∈ T) ∧ eval x P ≠ 0 := by
  classical
  by_contra! h
  have he : (Fintype.piFinset fun _ : Fin s => T).filter (fun x => eval x P = 0) =
      Fintype.piFinset (fun _ : Fin s => T) :=
    Finset.filter_true_of_mem fun x hx => h x (Fintype.mem_piFinset.mp hx)
  have hl := schwartz_zippel_totalDegree hp T
  have hc : 0 < (T.card : ℚ≥0) := by exact_mod_cast Nat.zero_lt_of_lt ht
  rw [he, Fintype.card_piFinset_const, Nat.cast_pow, div_self (pow_ne_zero _ hc.ne')] at hl
  exact (not_lt_of_ge hl) ((div_lt_one hc).mpr (by exact_mod_cast ht))

theorem box_totalDegree [Fintype ι] {b : ℕ} {P : MvPolynomial ι K}
    (hP : P ∈ restrictDegree ι K b) : P.totalDegree ≤ Fintype.card ι * b := by
  rw [totalDegree, Finset.sup_le_iff]
  intro s hs
  change (∑ i ∈ s.support, s i) ≤ _
  exact (Finset.sum_le_sum (fun i _ => (mem_restrictDegree ι P b).mp hP s hs i)).trans
    (by simpa using Nat.mul_le_mul_right b (Finset.card_le_univ s.support))

def gridBound (s n d : ℕ) := s * relationBound s (n+n) d + 1

theorem direction [Fintype σ] {s d : ℕ} (f : Fin (s+1) → MvPolynomial σ K)
    (hf : ∀ i, (f i).totalDegree ≤ d) (T : Finset K)
    (ht : gridBound (s+1) (Fintype.card σ) d < T.card)
    (hs : Fintype.card σ + Fintype.card σ < s+1) :
    ∃ v : Fin (s+1) → K, (∀ i, v i ∈ T) ∧ v 0 ≠ 0 ∧
      ∀ x ∈ locus f, ∀ y ∈ locus f, x - y ≠ v := by
  have hd (i) : (differences f i).totalDegree ≤ d := by
    apply (totalDegree_sub _ _).trans
    exact max_le ((totalDegree_rename_le _ _).trans (hf _))
      ((totalDegree_rename_le _ _).trans (hf _))
  obtain ⟨P, hp, hb, hz⟩ := bounded_dependence (differences f) (by simpa using hs) hd
  have hb' := box_totalDegree hb
  rw [Fintype.card_sum, Fintype.card_fin] at hb'
  have hdeg : (P * X 0).totalDegree < T.card := by
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    rw [totalDegree_X]
    exact lt_of_le_of_lt (Nat.add_le_add_right hb' 1) ht
  obtain ⟨v,hv,hne⟩ := grid_witness _ T (mul_ne_zero hp (X_ne_zero _)) hdeg
  rw [map_mul, eval_X] at hne
  refine ⟨v,hv,right_ne_zero_of_mul hne,?_⟩
  intro x hx y hy he
  have h := secants f hx hy
  rw [he] at h
  apply left_ne_zero_of_mul hne
  apply h P
  intro t
  rw [← eval_bind, hz, map_zero]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι : Type*} {K : Type*} [Field K] {s d : ℕ}

noncomputable def dropDir (v : Fin (s+1) → K) :
    (Fin (s+1) → K) →ₗ[K] (Fin s → K) where
  toFun := fun x i => x i.succ - v i.succ / v 0 * x 0
  map_add' := by intro x y; ext i; simp; ring
  map_smul' := by intro a x; ext i; simp; ring

noncomputable def dropFamily (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K)
    (i : Fin s) : MvPolynomial σ K :=
  f i.succ - C (v i.succ / v 0) * f 0

theorem drop_degree (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K)
    (hf : ∀ i, (f i).totalDegree ≤ d) : ∀ i, (dropFamily v f i).totalDegree ≤ d := by
  intro i
  apply (totalDegree_sub _ _).trans
  refine max_le (hf _) ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact hf _

theorem drop_mem (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K)
    {x : Fin (s+1) → K} (hx : x ∈ locus f) : dropDir v x ∈ locus (dropFamily v f) := by
  intro P hP
  let w : Fin s → MvPolynomial (Fin (s+1)) K := dropFamily v X
  have hw (y : Fin (s+1) → K) : eval y (bind₁ w P) = eval (dropDir v y) P := by
    rw [eval_bind]
    simp [w, dropFamily, dropDir]
  rw [← hw]
  apply hx
  intro a
  rw [hw]
  simpa [dropDir, dropFamily] using hP a

theorem drop_cone (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K) :
    Set.MapsTo (dropDir v) (conePart f) (conePart (dropFamily v f)) := by
  intro x hx a
  rw [← map_smul]
  exact drop_mem _ _ (hx a)

theorem drop_injective (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K)
    (hv : v 0 ≠ 0) (h : ∀ x ∈ locus f, ∀ y ∈ locus f, x - y ≠ v) :
    Set.InjOn (dropDir v) (conePart f) := by
  intro x hx y hy he
  let a := (x 0 - y 0) / v 0
  have diff : x - y = a • v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (div_mul_cancel₀ _ hv).symm
    · have hj := congrFun he j
      change x j.succ - v j.succ / v 0 * x 0 = y j.succ - v j.succ / v 0 * y 0 at hj
      change x j.succ - y j.succ = (x 0 - y 0) / v 0 * v j.succ
      linear_combination hj
  by_cases ha : a = 0
  · rw [ha, zero_smul] at diff
    exact sub_eq_zero.mp diff
  · exfalso
    apply h _ (hx a⁻¹) _ (hy a⁻¹)
    rw [← smul_sub, diff, inv_smul_smul₀ ha]

theorem grid_mono {r s : ℕ} (h : r ≤ s) (n d : ℕ) :
    gridBound r n d ≤ gridBound s n d := by
  unfold gridBound relationBound
  gcongr

theorem projection [Fintype σ] (f : Fin s → MvPolynomial σ K)
    (hf : ∀ i, (f i).totalDegree ≤ d) (T : Finset K)
    (ht : gridBound s (Fintype.card σ) d < T.card) :
    ∃ r ≤ Fintype.card σ + Fintype.card σ,
      ∃ (g : Fin r → MvPolynomial σ K) (L : (Fin s → K) →ₗ[K] (Fin r → K)),
      (∀ i, (g i).totalDegree ≤ d) ∧ Set.InjOn L (conePart f) ∧
      Set.MapsTo L (conePart f) (conePart g) ∧
      (∀ t : σ → K, L (fun i => eval t (f i)) = fun j => eval t (g j)) ∧
      (∀ E : Subfield K, (∀ t ∈ T, t ∈ E) → ∀ x : Fin s → K,
        (∀ i, x i ∈ E) → ∀ j, L x j ∈ E) := by
  induction s with
  | zero => exact ⟨0, Nat.zero_le _, f, LinearMap.id, hf, Set.injOn_id _, Set.mapsTo_id _,
      fun _ => rfl, fun _ _ _ h => h⟩
  | succ s ih =>
    by_cases hs : s+1 ≤ Fintype.card σ + Fintype.card σ
    · exact ⟨s+1, hs, f, LinearMap.id, hf, Set.injOn_id _, Set.mapsTo_id _,
        fun _ => rfl, fun _ _ _ h => h⟩
    obtain ⟨v, hv, h0, hdir⟩ := direction f hf T ht (lt_of_not_ge hs)
    obtain ⟨r, hr, g, L, hg, hi, hm, he, hE⟩ :=
      ih (dropFamily v f) (drop_degree v f hf)
        (lt_of_le_of_lt (grid_mono (Nat.le_succ _) _ _) ht)
    refine ⟨r, hr, g, L.comp (dropDir v), hg, ?_, ?_, ?_, ?_⟩
    · exact hi.comp (drop_injective v f h0 hdir) (drop_cone v f)
    · exact hm.comp (drop_cone v f)
    · intro t
      rw [LinearMap.comp_apply, ← he]
      congr 1
      funext i
      simp [dropDir, dropFamily]
    · intro E hT x hx j
      apply hE E hT _ _ j
      intro i
      exact E.sub_mem (hx _) (E.mul_mem (E.div_mem (hT _ (hv _)) (hT _ (hv _))) (hx _))

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι σ : Type*} {K R : Type*} [Field K] [CommRing R] {n : ℕ}

theorem homogeneous_scale (x : ι → K) (c : K) {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous n) : eval (c • x) p = c ^ n * eval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval_monomial, eval_monomial, hp.degree_eq_sum_deg_support hd]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem homogeneous_vanishing [Infinite K] (x : ι → K) (P : MvPolynomial ι K)
    (h : ∀ a : K, eval (a • x) P = 0) {i : ℕ} (hi : i ∈ Finset.range (P.totalDegree + 1)) :
    eval x (homogeneousComponent i P) = 0 := by
  let F : Polynomial K := ∑ j ∈ Finset.range (P.totalDegree+1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hz : F = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_zero, ← h a]
    unfold F
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      homogeneous_scale x a (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have hh := congrArg (fun f => Polynomial.coeff f i) hz
  simpa [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using hh

theorem homogeneous_separation [Infinite K] (f : ι → MvPolynomial σ K)
    (hs : ∀ x ∈ locus f, ∀ a : K, a • x ∈ locus f) (v : ι → K) (hv : v ∉ locus f) :
    ∃ n : ℕ, ∃ H : MvPolynomial ι K, H.IsHomogeneous n ∧ bind₁ f H = 0 ∧ eval v H ≠ 0 := by
  rw [mem_locus_iff] at hv
  push Not at hv
  obtain ⟨P, hp, hv⟩ := hv
  have hne : ∃ i ∈ Finset.range (P.totalDegree + 1),
      eval v (homogeneousComponent i P) ≠ 0 := by
    by_contra! h
    apply hv
    rw [← sum_homogeneousComponent P, map_sum, Finset.sum_eq_zero h]
  obtain ⟨i, hi, hi'⟩ := hne
  refine ⟨i, _, homogeneousComponent_isHomogeneous i P, ?_, hi'⟩
  apply MvPolynomial.funext
  intro t
  rw [eval_bind, map_zero]
  refine homogeneous_vanishing _ P (fun a => ?_) hi
  have ht : (fun j => eval t (f j)) ∈ locus f := fun _ h => h t
  exact (mem_locus_iff _ _).mp (hs _ ht a) P hp

theorem line_product (w : ι → Polynomial R) (hw : ∀ i, (w i).natDegree ≤ 1)
    (d : ι →₀ ℕ) (S : Finset ι) :
    (∏ i ∈ S, w i ^ d i).natDegree ≤ ∑ i ∈ S, d i ∧
    (∏ i ∈ S, w i ^ d i).coeff (∑ i ∈ S, d i) = ∏ i ∈ S, (w i).coeff 1 ^ d i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, Finset.prod_insert h]
    have h1 : (w i ^ d i).natDegree ≤ d i := Polynomial.natDegree_pow_le.trans
      (by simpa using Nat.mul_le_mul_left (d i) (hw i))
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, ih.2]
    congr 1
    simpa using (Polynomial.coeff_pow_of_natDegree_le (m := d i) (hw i))

theorem line_top (a : K →+* R) (w : ι → Polynomial R) (hw : ∀ i, (w i).natDegree ≤ 1)
    {P : MvPolynomial ι K} (hp : P.IsHomogeneous n) :
    (eval₂Hom (Polynomial.C.comp a) w P).natDegree ≤ n ∧
    (eval₂Hom (Polynomial.C.comp a) w P).coeff n =
      eval₂Hom a (fun i => (w i).coeff 1) P := by
  rw [P.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    rw [eval₂Hom_monomial, RingHom.comp_apply, hp.degree_eq_sum_deg_support hd]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (line_product w hw d d.support).1
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [eval₂Hom_monomial, eval₂Hom_monomial, RingHom.comp_apply,
      Polynomial.coeff_C_mul, hp.degree_eq_sum_deg_support hd]
    exact congrArg (fun y => a (coeff d P) * y) (line_product w hw d d.support).2

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] {s : ℕ}

noncomputable def lineVariable (v : Fin (s+1) → K) (i : Fin (s+1)) :
    Polynomial (MvPolynomial (Fin s) K) :=
  Polynomial.C (Fin.cases 0 (fun j => X j) i) + Polynomial.C (C (v i)) * Polynomial.X

noncomputable def lineChange (v : Fin (s+1) → K) :
    MvPolynomial (Fin (s+1)) K →+* Polynomial (MvPolynomial (Fin s) K) :=
  eval₂Hom (Polynomial.C.comp C) (lineVariable v)

theorem line_C (v : Fin (s+1) → K) (c : K) :
    lineChange v (C c) = Polynomial.C (C c) := eval₂Hom_C _ _ _

theorem line_zero (v : Fin (s+1) → K) :
    lineChange v (X 0) = Polynomial.C (C (v 0)) * Polynomial.X := by
  rw [lineChange, eval₂Hom_X', lineVariable, Fin.cases_zero, map_zero, zero_add]

theorem line_succ (v : Fin (s+1) → K) (i : Fin s) :
    lineChange v (X i.succ) =
      Polynomial.C (X i) + Polynomial.C (C (v i.succ)) * Polynomial.X := by
  rw [lineChange, eval₂Hom_X', lineVariable, Fin.cases_succ]

theorem line_projection (v : Fin (s+1) → K) (hv : v 0 ≠ 0) (i : Fin s) :
    lineChange v (dropFamily v X i) = Polynomial.C (X i) := by
  rw [dropFamily, map_sub, map_mul, line_C, line_succ, line_zero,
    ← mul_assoc (Polynomial.C (C (v i.succ / v 0))), ← map_mul, ← map_mul,
    div_mul_cancel₀ _ hv, add_sub_cancel_right]

theorem line_leading (v : Fin (s+1) → K) {n : ℕ}
    {H : MvPolynomial (Fin (s+1)) K} (hh : H.IsHomogeneous n)
    (hv : eval v H ≠ 0) : IsUnit (lineChange v H).leadingCoeff := by
  have h1 (i) : (lineVariable v i).natDegree ≤ 1 := by
    unfold lineVariable
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have h2 (i) : (lineVariable v i).coeff 1 = C (v i) := by
    simp [lineVariable]
  obtain ⟨hb, hc⟩ := line_top C (lineVariable v) h1 hh
  change (lineChange v H).natDegree ≤ n at hb
  have ht : (lineChange v H).coeff n = C (eval v H) := by
    change (lineChange v H).coeff n = _ at hc
    simp_rw [h2] at hc
    rw [hc]
    exact (map_eval₂Hom (RingHom.id K) v C H).symm
  have hu := hv.isUnit.map (C : K →+* MvPolynomial (Fin s) K)
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hb
      (ht.symm ▸ hu.ne_zero), ht]
  exact hu

noncomputable def lineBack (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K) :
    Polynomial (MvPolynomial (Fin s) K) →+* MvPolynomial σ K :=
  Polynomial.eval₂RingHom (bind₁ (dropFamily v f)).toRingHom (C (v 0)⁻¹ * f 0)

theorem back_C (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K)
    (p : MvPolynomial (Fin s) K) :
    lineBack v f (Polynomial.C p) = bind₁ (dropFamily v f) p :=
  Polynomial.eval₂_C _ _

theorem back_X (v : Fin (s+1) → K) (f : Fin (s+1) → MvPolynomial σ K) :
    lineBack v f Polynomial.X = C (v 0)⁻¹ * f 0 :=
  Polynomial.eval₂_X _ _

theorem line_retract (v : Fin (s+1) → K) (hv : v 0 ≠ 0)
    (f : Fin (s+1) → MvPolynomial σ K) :
    (lineBack v f).comp (lineChange v) = (bind₁ f).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, line_C, back_C, bind₁_C_right]
    exact (bind₁_C_right f r).symm
  · intro i
    change lineBack v f (lineChange v (X i)) = bind₁ f (X i)
    rw [bind₁_X_right]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [line_zero, map_mul, back_C, back_X, bind₁_C_right, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hv, map_one, one_mul]
    · rw [line_succ, map_add, map_mul, back_C, back_C, back_X, bind₁_C_right, bind₁_X_right,
        dropFamily, div_eq_mul_inv, map_mul]
      ring

end DeterminantZeta

namespace DeterminantZeta

theorem integral_quotient {R : Type*} [CommRing R] {I : Ideal (Polynomial R)}
    {P : Polynomial R} (hp : IsUnit P.leadingCoeff) (he : P ∈ I) :
    Algebra.IsIntegral R (Polynomial R ⧸ I) := by
  have hmon := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hp
  exact ⟨hmon.quotient_isIntegral (I := I) (Submodule.smul_of_tower_mem _ hp.unit⁻¹.val he)⟩

theorem extend_ideal {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    (j : A →+* Polynomial R) (ρ : Polynomial R →+* B) (φ : A →+* B)
    (rel : ρ.comp j = φ)
    (m : Ideal R) [m.IsMaximal] (hker : ∀ p : R, ρ (Polynomial.C p) = 0 → p ∈ m)
    (H : A) (hf : φ H = 0) (hu : IsUnit (j H).leadingCoeff) :
    ∃ M : Ideal A, M.IsMaximal ∧ RingHom.ker φ ≤ M ∧
      ∀ b : A, ∀ p ∈ m, j b = Polynomial.C p → b ∈ M := by
  let I := RingHom.ker φ
  let J := I.map j
  let q := Ideal.Quotient.mk J
  let π := q.comp j
  have hm : j H ∈ J := Ideal.mem_map_of_mem _ (show H ∈ I from RingHom.mem_ker.mpr hf)
  have hint : Algebra.IsIntegral R (Polynomial R ⧸ J) := integral_quotient hu hm
  have hJ : J ≤ RingHom.ker ρ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, rel]
    exact hP
  have hk : RingHom.ker (algebraMap R (Polynomial R ⧸ J)) ≤ m := by
    intro P hP
    change q (Polynomial.C P) = 0 at hP
    exact hker _ (RingHom.mem_ker.mp (hJ (Ideal.Quotient.eq_zero_iff_mem.mp hP)))
  obtain ⟨M, hM, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hk
  obtain ⟨N, hN, hn⟩ := Ideal.exists_le_maximal (M.comap π) (Ideal.comap_ne_top π hM.ne_top)
  refine ⟨N, hN, ?_, ?_⟩
  · intro P hP
    apply hn
    have he : q (j P) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j (show P ∈ I from hP))
    change q (j P) ∈ M
    rw [he]
    exact M.zero_mem
  · intro b p hp hb
    apply hn
    change q (j b) ∈ M
    rw [hb]
    rw [← hc] at hp
    exact hp

open MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] [IsAlgClosed K] {s : ℕ}

theorem lift_direction (f : Fin (s+1) → MvPolynomial σ K)
    (hs : ∀ x ∈ locus f, ∀ a : K, a • x ∈ locus f)
    (v : Fin (s+1) → K) (hv : v 0 ≠ 0) (hvf : v ∉ locus f)
    (y : Fin s → K) (hy : y ∈ locus (dropFamily v f)) :
    ∃ x ∈ locus f, dropDir v x = y := by
  obtain ⟨n, H, hH, hf, hH'⟩ := homogeneous_separation f hs v hvf
  have hk (P : MvPolynomial (Fin s) K) (h : lineBack v f (Polynomial.C P) = 0) :
      P ∈ vanishingIdeal K {y} := by
    rw [back_C] at h
    exact (mem_vanishingIdeal_singleton_iff y P).mpr
      ((mem_locus_iff _ _).mp hy P h)
  obtain ⟨N, hN, hi, hn⟩ := extend_ideal (lineChange v) (lineBack v f) (bind₁ f).toRingHom
    (line_retract v hv f) (vanishingIdeal K {y}) hk H hf (line_leading v hH hH')
  obtain ⟨x, hNx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hN
  have ev (P) (hP : P ∈ N) : eval x P = 0 := by
    rw [hNx, mem_vanishingIdeal_singleton_iff] at hP
    exact hP
  refine ⟨x, (mem_locus_iff f x).mpr (fun P hP => ev P (hi hP)), ?_⟩
  funext i
  have hpi : X i - C (y i) ∈ vanishingIdeal K {y} := by
    rw [mem_vanishingIdeal_singleton_iff]
    simp
  have hq : dropFamily v X i - C (y i) ∈ N := by
    apply hn _ _ hpi
    rw [map_sub, line_projection v hv, line_C, map_sub]
  have he := ev _ hq
  simp only [map_sub, eval_C, dropFamily, map_mul, eval_X] at he
  exact sub_eq_zero.mp he

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι : Type*} {K : Type*} [Field K] [IsAlgClosed K] {s d : ℕ}

theorem locus_conic (f : ι → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hd : 0 < d) :
    ∀ x ∈ locus f, ∀ a : K, a • x ∈ locus f := by
  intro x hx a P hP
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hd
  let g : ι → MvPolynomial ι K := fun i => C a * X i
  have hg (z : ι → K) : eval z (bind₁ g P) = eval (a • z) P := by
    rw [eval_bind]; simp [g, Pi.smul_def, smul_eq_mul]
  rw [← hg]
  apply hx
  intro t
  rw [hg]
  have hh : (fun i => eval (b • t) (f i)) = a • (fun i => eval t (f i)) := by
    funext i
    rw [homogeneous_scale _ _ (hf _), hb, Pi.smul_apply, smul_eq_mul]
  rw [← hh]
  exact hP _

theorem locus_has_zero (f : ι → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hd : 0 < d) : 0 ∈ locus f := by
  have hx : (fun i => eval 0 (f i)) ∈ locus f := fun _ h => h _
  simpa only [zero_smul] using locus_conic f hf hd _ hx 0

theorem projected_bijective (f : Fin (s+1) → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hd : 0 < d)
    (v : Fin (s+1) → K) (hv : v 0 ≠ 0)
    (hne : ∀ x ∈ locus f, ∀ y ∈ locus f, x - y ≠ v) :
    Set.BijOn (dropDir v) (locus f) (locus (dropFamily v f)) := by
  have hc := locus_conic f hf hd
  have hvf : v ∉ locus f := fun h => hne v h 0 (locus_has_zero f hf hd) (sub_zero _)
  exact ⟨fun _ hx => drop_mem _ _ hx,
    (drop_injective v f hv hne).mono (fun x hx => hc x hx),
    fun y hy => lift_direction f hc v hv hvf y hy⟩

theorem closed_projection [Fintype σ] (f : Fin s → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hd : 0 < d) (T : Finset K)
    (ht : gridBound s (Fintype.card σ) d < T.card) :
    ∃ r ≤ Fintype.card σ + Fintype.card σ,
      ∃ (g : Fin r → MvPolynomial σ K) (L : (Fin s → K) →ₗ[K] (Fin r → K)),
      (∀ i, (g i).IsHomogeneous d) ∧ Set.BijOn L (locus f) (locus g) ∧
      (∀ t : σ → K, L (fun i => eval t (f i)) = fun j => eval t (g j)) ∧
      (∀ E : Subfield K, (∀ t ∈ T, t ∈ E) → ∀ x : Fin s → K,
        (∀ i, x i ∈ E) → ∀ j, L x j ∈ E) := by
  induction s with
  | zero => exact ⟨0, Nat.zero_le _, f, LinearMap.id, hf, Set.bijOn_id _,
      fun _ => rfl, fun _ _ _ h => h⟩
  | succ s ih =>
    by_cases hs : s+1 ≤ Fintype.card σ + Fintype.card σ
    · exact ⟨s+1, hs, f, LinearMap.id, hf, Set.bijOn_id _,
        fun _ => rfl, fun _ _ _ h => h⟩
    obtain ⟨v, hv, h0, hdir⟩ :=
      direction f (fun i => (hf i).totalDegree_le) T ht (lt_of_not_ge hs)
    have hdrop (i : Fin s) : (dropFamily v f i).IsHomogeneous d :=
      (hf _).sub ((hf _).C_mul _)
    obtain ⟨r, hr, g, L, hg, hi, he, hE⟩ :=
      ih (dropFamily v f) hdrop (lt_of_le_of_lt (grid_mono (Nat.le_succ _) _ _) ht)
    refine ⟨r, hr, g, L.comp (dropDir v), hg,
      hi.comp (projected_bijective f hf hd v h0 hdir), ?_, ?_⟩
    · intro t
      rw [LinearMap.comp_apply, ← he]
      congr 1
      funext i
      simp [dropDir, dropFamily]
    · intro E hT x hx j
      apply hE E hT _ _ j
      intro i
      exact E.sub_mem (hx _) (E.mul_mem (E.div_mem (hT _ (hv _)) (hT _ (hv _))) (hx _))

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} [Field K] {s : ℕ}

theorem insert_eval (f : Fin s → MvPolynomial σ K) (t : MvPolynomial σ K)
    (P : MvPolynomial (Fin (s+1)) K) :
    (finSuccEquiv K s P).eval₂ (bind₁ f).toRingHom t = bind₁ (Fin.cases t f) P := by
  let a := (Polynomial.eval₂RingHom (bind₁ f).toRingHom t).comp
    (finSuccEquiv K s).toRingEquiv.toRingHom
  have ha : a = (bind₁ (Fin.cases t f)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (finSuccEquiv K s (C c)).eval₂ (bind₁ f).toRingHom t = bind₁ _ (C c)
      rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C,
        bind₁_C_right]
      exact bind₁_C_right _ _
    · intro i
      change (finSuccEquiv K s (X i)).eval₂ (bind₁ f).toRingHom t = bind₁ _ (X i)
      rw [bind₁_X_right]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [finSuccEquiv_X_zero, Polynomial.eval₂_X, Fin.cases_zero]
      · rw [finSuccEquiv_X_succ, Polynomial.eval₂_C, Fin.cases_succ]
        exact bind₁_X_right _ _
  exact RingHom.congr_fun ha P

theorem peel_variable (f : Fin s → MvPolynomial σ K) (t : MvPolynomial σ K)
    (ht : Transcendental (bind₁ f).range t)
    (P : MvPolynomial (Fin (s+1)) K) (hP : P ≠ 0) (hp : bind₁ (Fin.cases t f) P = 0) :
    ∃ Q : MvPolynomial (Fin s) K, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ bind₁ f Q = 0 := by
  let φ := (bind₁ f).rangeRestrict.toRingHom
  have h0 : (finSuccEquiv K s P).map φ = 0 := by
    apply (transcendental_iff.mp ht)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (insert_eval f t P).trans hp
  have hne : finSuccEquiv K s P ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv K s).injective).mpr hP
  obtain ⟨i,hi⟩ : ∃ i, (finSuccEquiv K s P).coeff i ≠ 0 := by
    by_contra! h
    exact hne (Polynomial.ext fun i => by rw [h, Polynomial.coeff_zero])
  refine ⟨_, hi, (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le P i hi), ?_⟩
  have he := congrArg (fun p => Polynomial.coeff p i) h0
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
  exact congrArg Subtype.val he

variable [Fintype σ]

theorem free_variable (f : Fin s → MvPolynomial σ K)
    (hf : ¬AlgebraicIndependent K f) (hs : s ≤ Fintype.card σ) :
    ∃ i : σ, Transcendental (bind₁ f).range (X i : MvPolynomial σ K) := by
  rw [← aeval_eq_bind₁, aeval_range]
  by_contra! hn
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range f)) (MvPolynomial σ K) := by
    constructor
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact isAlgebraic_algebraMap (⟨C c, (Algebra.adjoin K (Set.range f)).algebraMap_mem c⟩ :
        Algebra.adjoin K (Set.range f))
    | add a b ha hb => exact ha.add hb
    | mul_X a i ha =>
      have hi : IsAlgebraic (Algebra.adjoin K (Set.range f)) (X i : MvPolynomial σ K) :=
        not_not.mp (hn i)
      exact ha.mul hi
  apply hf
  have ht : Cardinal.mk (Fin s) ≤ Algebra.trdeg K (MvPolynomial σ K) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Fintype.card_fin]
    exact_mod_cast hs
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K f ht).1

def implicitBound (s n d : ℕ) := s * relationBound s n d

theorem implicit_mono {r s : ℕ} (h : r ≤ s) (n d : ℕ) :
    implicitBound r n d ≤ implicitBound s n d := by
  unfold implicitBound relationBound
  gcongr

theorem perron {d M : ℕ} (hd : 0 < d) (hM : Fintype.card σ < M)
    (f : Fin s → MvPolynomial σ K) (hs : s ≤ M)
    (hf : ∀ i, (f i).totalDegree ≤ d) (ha : ¬AlgebraicIndependent K f) :
    ∃ P : MvPolynomial (Fin s) K, P ≠ 0 ∧
      P.totalDegree ≤ implicitBound M (Fintype.card σ) d ∧ bind₁ f P = 0 := by
  suffices ∀ b : ℕ, M ≤ s + b → ∃ P : MvPolynomial (Fin s) K, P ≠ 0 ∧
      P.totalDegree ≤ implicitBound M (Fintype.card σ) d ∧ bind₁ f P = 0 from
    this M (by omega)
  intro b
  induction b generalizing s with
  | zero =>
    intro hb
    obtain ⟨P,hp,hu,hz⟩ := bounded_dependence f (by rw [Fintype.card_fin]; omega) hf
    have h := box_totalDegree hu
    rw [Fintype.card_fin] at h
    exact ⟨P,hp,h.trans (implicit_mono hs _ _),hz⟩
  | succ b ih =>
    intro hb
    by_cases hn : Fintype.card σ < s
    · obtain ⟨P,hp,hu,hz⟩ := bounded_dependence f (by simpa using hn) hf
      have h := box_totalDegree hu
      rw [Fintype.card_fin] at h
      exact ⟨P,hp,h.trans (implicit_mono hs _ _),hz⟩
    obtain ⟨i,hi⟩ := free_variable f ha (by omega)
    let g : Fin (s+1) → MvPolynomial σ K := Fin.cases (X i) f
    have hg : ∀ j, (g j).totalDegree ≤ d := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [g]; exact hd
      · simpa [g] using hf k
    have hdep : ¬AlgebraicIndependent K g := by
      intro h
      apply ha
      have he : g ∘ Fin.succ = f := by funext j; simp [g]
      rw [← he]
      exact h.comp Fin.succ (Fin.succ_injective s)
    obtain ⟨P,hp,hb',hz⟩ := ih g (by omega) hg hdep (by omega)
    obtain ⟨Q,hq,hq',hz'⟩ := peel_variable f (X i) hi P hp hz
    exact ⟨Q,hq,hq'.trans hb',hz'⟩

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι K : Type} [Field K] {s d M : ℕ}

theorem linear_deg (w : ι → MvPolynomial σ K) (hw : ∀ i, (w i).totalDegree ≤ 1)
    (P : MvPolynomial ι K) : (bind₁ w P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i => a i) fun i _ => ?_).trans (le_totalDegree ha)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (hw i))

theorem small_monic [Fintype σ] (hd : 0 < d) (hM : Fintype.card σ < M)
    (hs : s + 1 ≤ M) (g : Fin s → MvPolynomial σ K) (z : MvPolynomial σ K)
    (hg : AlgebraicIndependent K g) (hi : (bind₁ g).toRingHom.IsIntegralElem z)
    (hg' : ∀ i, (g i).totalDegree ≤ d) (hz : z.totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin (s+1)) K, bind₁ (Fin.cases z g) Q = 0 ∧
      Q.totalDegree ≤ implicitBound M (Fintype.card σ) d ∧ (finSuccEquiv K s Q).Monic := by
  let A := MvPolynomial (Fin s) K
  let : Algebra A (MvPolynomial σ K) := (bind₁ g).toRingHom.toAlgebra
  have hint : IsIntegral A z := hi
  have : Module.IsTorsionFree A (MvPolynomial σ K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraicIndependent_iff_injective_aeval.mp hg)
  let Q := (finSuccEquiv K s).symm (minpoly A z)
  have he : finSuccEquiv K s Q = minpoly A z := AlgEquiv.apply_symm_apply _ _
  have hmon : (finSuccEquiv K s Q).Monic := he.symm ▸ minpoly.monic hint
  have hne : Q ≠ 0 := fun h => hmon.ne_zero (by rw [h, map_zero])
  have hQ : bind₁ (Fin.cases z g) Q = 0 := by
    rw [← insert_eval, he]
    exact minpoly.aeval A z
  have hdep : ¬AlgebraicIndependent K (Fin.cases z g) :=
    fun h => hne (h.eq_zero_of_aeval_eq_zero Q hQ)
  have ht : ∀ i : Fin (s+1), (Fin.cases z g i : MvPolynomial σ K).totalDegree ≤ d := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz
    · exact hg' j
  obtain ⟨P,hp,hb,h0⟩ := perron hd hM _ hs ht hdep
  rw [← insert_eval] at h0
  have hdiv : minpoly A z ∣ finSuccEquiv K s P :=
    minpoly.isIntegrallyClosed_dvd hint h0
  have hdv := map_dvd (finSuccEquiv K s).symm hdiv
  rw [AlgEquiv.symm_apply_apply] at hdv
  exact ⟨Q, hQ, (totalDegree_le_of_dvd_of_isDomain hdv hp).trans hb, hmon⟩

theorem integral_direction [IsAlgClosed K] (f : Fin (s+1) → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hd : 0 < d)
    (v : Fin (s+1) → K) (hv : v 0 ≠ 0) (hvf : v ∉ locus f) :
    (bind₁ (dropFamily v f)).toRingHom.IsIntegralElem (C (v 0)⁻¹ * f 0) := by
  obtain ⟨n,H,hH,hf',hV⟩ := homogeneous_separation f (locus_conic f hf hd) v hvf
  have hu := line_leading v hH hV
  have h : lineBack v f (lineChange v H) = 0 := (RingHom.congr_fun (line_retract v hv f) H).trans hf'
  refine ⟨_, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change lineBack v f (hu.unit⁻¹ • lineChange v H) = 0
  rw [Units.smul_def, ← Polynomial.C_mul', map_mul, h, mul_zero]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι K : Type} [Field K] {s d M : ℕ}

def Separates (f : ι → MvPolynomial σ K) (v : ι → K) (D : ℕ) : Prop :=
  ∃ P : MvPolynomial ι K, P.totalDegree ≤ D ∧
    (∀ x ∈ locus f, eval x P = 0) ∧ eval v P ≠ 0

theorem separate_independent [IsAlgClosed K] [Fintype σ] (hd : 0 < d)
    (hM : Fintype.card σ < M) (hs : s + 1 ≤ M)
    (f : Fin (s+1) → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d)
    (v : Fin (s+1) → K) (hv : v 0 ≠ 0) (hvf : v ∉ locus f)
    (hg : AlgebraicIndependent K (dropFamily v f)) :
    Separates f v (implicitBound M (Fintype.card σ) d) := by
  have hdeg (i) := (hf i).totalDegree_le
  have hz : (C (v 0)⁻¹ * f 0).totalDegree ≤ d :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdeg _)
  obtain ⟨Q,hQ,hb,hm⟩ := small_monic hd hM hs _ _ hg
    (integral_direction f hf hd v hv hvf) (drop_degree _ _ hdeg) hz
  let w : Fin (s+1) → MvPolynomial (Fin (s+1)) K :=
    Fin.cases (C (v 0)⁻¹ * X 0) (dropFamily v X)
  have hw (i) : (w i).totalDegree ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [w, Fin.cases_zero]
      exact (totalDegree_mul _ _).trans (by simp)
    · simp only [w, Fin.cases_succ]
      exact drop_degree v X (fun _ => by simp) j
  have hvan (x : Fin (s+1) → K) (hx : x ∈ locus f) : eval x (bind₁ w Q) = 0 := by
    apply hx
    intro t
    have he : (fun i => eval (fun k => eval t (f k)) (w i)) =
        (fun i => eval t (Fin.cases (C (v 0)⁻¹ * f 0) (dropFamily v f) i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [w, dropFamily]
    rw [eval_bind, he, ← eval_bind, hQ, map_zero]
  let p := (finSuccEquiv K s Q).map (eval (0 : Fin s → K))
  have hp : p.Monic := hm.map _
  obtain ⟨a,ha⟩ : ∃ a, p.eval a ≠ 0 := by
    by_contra! hn
    exact hp.ne_zero (Polynomial.funext fun a => by rw [hn a, Polynomial.eval_zero])
  have hn : eval (a • v) (bind₁ w Q) ≠ 0 := by
    have he : (fun i => eval (a • v) (w i)) =
        (Fin.cons a (0 : Fin s → K) : Fin (s+1) → K) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w]; field_simp
      · simp [w, dropFamily]; field_simp; ring
    rw [eval_bind, he, eval_eq_eval_mv_eval']
    exact ha
  let u : Fin (s+1) → MvPolynomial (Fin (s+1)) K := fun i => C a * X i
  have hu (i) : (u i).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)
  have he (x : Fin (s+1) → K) : eval x (bind₁ u (bind₁ w Q)) = eval (a • x) (bind₁ w Q) := by
    rw [eval_bind]; simp [u, Pi.smul_def, smul_eq_mul]
  refine ⟨_, (linear_deg u hu _).trans ((linear_deg w hw _).trans hb), ?_, ?_⟩
  · intro x hx
    rw [he]
    exact hvan _ (locus_conic f hf hd x hx a)
  · rwa [he]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} [Field K] {s d M : ℕ}

theorem outside_axis [Infinite K] (g : Fin (s+1) → MvPolynomial σ K)
    (P : MvPolynomial (Fin (s+1)) K) (hp : P ≠ 0) (hP : bind₁ g P = 0) :
    ∃ u : Fin (s+1) → K, u 0 ≠ 0 ∧ u ∉ locus g := by
  by_contra! h
  apply mul_ne_zero hp (X_ne_zero 0)
  apply MvPolynomial.funext
  intro u
  rw [map_mul, eval_X, map_zero]
  by_cases hu : u 0 = 0
  · rw [hu, mul_zero]
  · rw [(mem_locus_iff _ _).mp (h u hu) P hP, zero_mul]

theorem avoid_projection [IsAlgClosed K] (hd : 0 < d)
    (f : Fin (s+1+1) → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d)
    (v : Fin (s+1+1) → K) (hv : v 0 ≠ 0) (hvf : v ∉ locus f)
    (u : Fin (s+1) → K) (hu : u 0 ≠ 0) (hu' : u ∉ locus (dropFamily v f)) :
    ∃ w : Fin (s+1+1) → K, dropDir w v 0 ≠ 0 ∧ dropDir w v ∉ locus (dropFamily w f) := by
  let w : Fin (s+1+1) → K := Fin.cases 1 (fun j => u j + v j.succ / v 0)
  have hw : w 0 ≠ 0 := one_ne_zero
  have hwu : dropDir v w = u := by
    funext i
    simp [w, dropDir]
  have hwf : w ∉ locus f := fun h => hu' (hwu ▸ drop_mem v f h)
  refine ⟨w, ?_, ?_⟩
  · have he : dropDir w v 0 = -(u 0 * v 0) := by
      simp [w, dropDir]
      field_simp
      ring
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero hu hv)
  · intro hm
    obtain ⟨x,hx,he⟩ := lift_direction f (locus_conic f hf hd) w hw hwf _ hm
    let a := x 0 - v 0
    have diff : x - v = a • w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w, a]
      · have hj := congrFun he j
        change x j.succ - w j.succ / 1 * x 0 = v j.succ - w j.succ / 1 * v 0 at hj
        change x j.succ - v j.succ = (x 0 - v 0) * w j.succ
        rw [div_one] at hj
        linear_combination hj
    have ha : a ≠ 0 := by
      intro ha
      rw [ha, zero_smul, sub_eq_zero] at diff
      exact hvf (diff ▸ hx)
    have hvv : dropDir v v = 0 := by
      funext i
      change v i.succ - v i.succ / v 0 * v 0 = 0
      rw [div_mul_cancel₀ _ hv, sub_self]
    have heq := congrArg (dropDir v) diff
    rw [map_sub, hvv, sub_zero, map_smul, hwu] at heq
    have hdrop (i) : (dropFamily v f i).IsHomogeneous d := (hf _).sub ((hf _).C_mul _)
    have h := locus_conic _ hdrop hd _ (drop_mem v f hx) a⁻¹
    rw [heq, inv_smul_smul₀ ha] at h
    exact hu' h

theorem pull_separator (f : Fin (s+1) → MvPolynomial σ K)
    (v w : Fin (s+1) → K) {D : ℕ}
    (h : Separates (dropFamily w f) (dropDir w v) D) : Separates f v D := by
  obtain ⟨P,hb,hP,hv⟩ := h
  have he (x : Fin (s+1) → K) :
      eval x (bind₁ (dropFamily w X) P) = eval (dropDir w x) P := by
    rw [eval_bind]
    simp [dropFamily, dropDir]
  refine ⟨_, (linear_deg _ (drop_degree w X (d := 1) (fun _ => by simp)) P).trans hb, ?_, ?_⟩
  · intro x hx
    rw [he]
    exact hP _ (drop_mem w f hx)
  · rwa [he]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} [Field K] [IsAlgClosed K] [Fintype σ] {s d M : ℕ}

theorem separate_zero_chart (hd : 0 < d) (hM : Fintype.card σ < M) (hs : s+1 ≤ M)
    (f : Fin (s+1) → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d)
    (v : Fin (s+1) → K) (hv : v 0 ≠ 0) (hvf : v ∉ locus f) :
    Separates f v (implicitBound M (Fintype.card σ) d) := by
  induction s with
  | zero =>
    apply separate_independent hd hM hs f hf v hv hvf
    exact algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective _ _)
  | succ s ih =>
    by_cases ha : AlgebraicIndependent K (dropFamily v f)
    · exact separate_independent hd hM hs f hf v hv hvf ha
    have hdeg (i) := (hf i).totalDegree_le
    obtain ⟨P,hp,_,hP⟩ := perron hd hM _ (by omega) (drop_degree v f hdeg) ha
    obtain ⟨u,hu,hu'⟩ := outside_axis _ P hp hP
    obtain ⟨w,hw,hw'⟩ := avoid_projection hd f hf v hv hvf u hu hu'
    have hdrop (i) : (dropFamily w f i).IsHomogeneous d := (hf _).sub ((hf _).C_mul _)
    exact pull_separator f v w (ih (by omega) _ hdrop _ hw hw')

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι τ σ K : Type} [Field K] {s d M D : ℕ}

theorem locus_comp (f : ι → MvPolynomial σ K) (e : τ → ι)
    {x : ι → K} (hx : x ∈ locus f) : x ∘ e ∈ locus (f ∘ e) := by
  intro P h
  rw [← eval_rename]
  apply hx
  intro t
  rw [eval_rename]
  exact h t

theorem locus_reindex (f : ι → MvPolynomial σ K) (e : τ ≃ ι) (x : ι → K) :
    x ∘ e ∈ locus (f ∘ e) ↔ x ∈ locus f := by
  refine ⟨fun h => ?_, locus_comp f e⟩
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    locus_comp (f ∘ e) e.symm h

theorem separate [IsAlgClosed K] [Fintype σ] (hd : 0 < d) (hM : Fintype.card σ < M)
    (hs : s ≤ M) (f : Fin s → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d)
    (v : Fin s → K) (hv : v ∉ locus f) :
    Separates f v (implicitBound M (Fintype.card σ) d) := by
  have hne : ∃ j, v j ≠ 0 := by
    by_contra! hz
    have h0 : v = 0 := funext hz
    exact hv (h0.symm ▸ locus_has_zero f hf hd)
  cases s with
  | zero => obtain ⟨j,_⟩ := hne; exact Fin.elim0 j
  | succ s =>
    obtain ⟨j,hj⟩ := hne
    let e := Equiv.swap (0 : Fin (s+1)) j
    have hv' : (v ∘ e) 0 ≠ 0 := by simpa [e] using hj
    obtain ⟨P,hb,hP,hvP⟩ := separate_zero_chart hd hM hs (f ∘ e) (fun i => hf _)
      (v ∘ e) hv' (mt (locus_reindex f e v).mp hv)
    refine ⟨rename e P,(totalDegree_rename_le e P).trans hb,?_,?_⟩
    · intro x hx
      rw [eval_rename]
      exact hP _ (locus_comp f e hx)
    · rwa [eval_rename]

theorem homogeneous_separator [IsAlgClosed K] (hd : 0 < d) (f : ι → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (v : ι → K) (h : Separates f v D) :
    ∃ H : MvPolynomial ι K, H.IsHomogeneous D ∧ (∀ x ∈ locus f, eval x H = 0) ∧
      eval v H ≠ 0 := by
  obtain ⟨P,hb,hP,hv⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hn
    have h0 : v = 0 := funext hn
    exact hv (hP _ (h0.symm ▸ locus_has_zero f hf hd))
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ Finset.range (P.totalDegree + 1),
      eval v (homogeneousComponent i P) ≠ 0 := by
    by_contra! hn
    exact hv (by rw [← sum_homogeneousComponent P, map_sum, Finset.sum_eq_zero hn])
  have hle : i ≤ D := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hb
  refine ⟨homogeneousComponent i P * X j ^ (D-i), ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hle] using
      (homogeneousComponent_isHomogeneous i P).mul (isHomogeneous_X_pow j (D-i))
  · intro x hx
    have hz := homogeneous_vanishing x P (fun a => hP _ (locus_conic f hf hd x hx a)) hi
    rw [map_mul, hz, zero_mul]
  · rw [map_mul, map_pow, eval_X]
    exact mul_ne_zero hi' (pow_ne_zero _ hj)

theorem finite_equations [Fintype ι] (f : ι → MvPolynomial σ K)
    (h : ∀ v ∉ locus f, ∃ H : MvPolynomial ι K, H.IsHomogeneous D ∧
       (∀ x ∈ locus f, eval x H = 0) ∧ eval v H ≠ 0) :
    ∃ r : ℕ, ∃ F : Fin r → MvPolynomial ι K,
      (∀ i, (F i).IsHomogeneous D) ∧ (∀ x, x ∈ locus f ↔ ∀ i, eval x (F i) = 0) := by
  classical
  let S := {P : MvPolynomial ι K | P.IsHomogeneous D ∧ ∀ x ∈ locus f, eval x P = 0}
  obtain ⟨T,hT,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι K) S).mp (Ideal.span S).fg_of_isNoetherianRing
  let e := (Fintype.equivFin T).symm
  refine ⟨_,fun i => (e i).val,fun i => (hT (e i).property).1,fun x => ⟨?_,?_⟩⟩
  · exact fun hx i => (hT (e i).property).2 x hx
  · intro he
    by_contra hx
    obtain ⟨H,hH,hh,hv⟩ := h x hx
    have hk : Ideal.span S ≤ RingHom.ker (eval x) := by
      change Submodule.span (MvPolynomial ι K) S ≤ _
      rw [hspan]
      apply Submodule.span_le.mpr
      intro p hp
      obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
      have hh' : eval x (e i).val = 0 := he i
      rw [hi] at hh'
      exact RingHom.mem_ker.mpr hh'
    exact hv (RingHom.mem_ker.mp (hk (Ideal.subset_span (show H ∈ S from ⟨hH,hh⟩))))

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} [Field K] [IsAlgClosed K] {s d r M D : ℕ}

theorem drop_zero (hd : 0 < D) (F : Fin (r+1) → MvPolynomial σ K)
    (hf : ∀ i, (F i).IsHomogeneous D)
    (u : Fin (r+1) → K) (hu : u 0 ≠ 0) (hn : u ∉ locus F) (x : σ → K) :
    (∀ i, eval x (F i) = 0) ↔ ∀ i, eval x (dropFamily u F i) = 0 := by
  constructor
  · intro h i
    simp [dropFamily, h]
  · intro h
    let a := eval x (F 0) / u 0
    have he : (fun i => eval x (F i)) = a • u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (div_mul_cancel₀ _ hu).symm
      · have hj := h j
        rw [dropFamily, map_sub, map_mul, eval_C, sub_eq_zero] at hj
        change eval x (F j.succ) = eval x (F 0) / u 0 * u j.succ
        rw [hj]
        ring
    have hz : a = 0 := by
      by_contra ha
      have hmem : (fun i => eval x (F i)) ∈ locus F := fun _ h => h x
      have ht := locus_conic _ hf hd _ hmem a⁻¹
      rw [he, inv_smul_smul₀ ha] at ht
      exact hn ht
    rw [hz, zero_smul] at he
    exact fun i => congrFun he i

theorem compress_equations (hd : 0 < D) (F : Fin r → MvPolynomial (Fin s) K)
    (hf : ∀ i, (F i).IsHomogeneous D) :
    ∃ t ≤ s, ∃ G : Fin t → MvPolynomial (Fin s) K, (∀ i, (G i).IsHomogeneous D) ∧
      ∀ x, (∀ i, eval x (F i) = 0) ↔ (∀ i, eval x (G i) = 0) := by
  induction r with
  | zero => exact ⟨0,Nat.zero_le _,F,hf,fun _ => Iff.rfl⟩
  | succ r ih =>
    by_cases hl : r+1 ≤ s
    · exact ⟨_,hl,F,hf,fun _ => Iff.rfl⟩
    obtain ⟨P,hp,_,hP⟩ := bounded_dependence F
      (by rw [Fintype.card_fin, Fintype.card_fin]; omega) (fun i => (hf i).totalDegree_le)
    obtain ⟨u,hu,hn⟩ := outside_axis F P hp hP
    have hdrop (i) : (dropFamily u F i).IsHomogeneous D := (hf _).sub ((hf _).C_mul _)
    obtain ⟨t,ht,G,hG,he⟩ := ih _ hdrop
    exact ⟨t,ht,G,hG,fun x => (drop_zero hd F hf u hu hn x).trans (he x)⟩

theorem implicit_pos (n d : ℕ) (hM : n < M) : 0 < implicitBound M n d := by
  unfold implicitBound relationBound
  have : 0 < M := Nat.zero_lt_of_lt hM
  positivity

theorem bounded_equations [Fintype σ] (hd : 0 < d) (hM : Fintype.card σ < M)
    (hs : s ≤ M) (f : Fin s → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d) :
    ∃ t ≤ s, ∃ F : Fin t → MvPolynomial (Fin s) K,
      (∀ i, (F i).IsHomogeneous (implicitBound M (Fintype.card σ) d)) ∧
      (∀ x, x ∈ locus f ↔ ∀ i, eval x (F i) = 0) := by
  obtain ⟨r,G,hG,he⟩ := finite_equations f (fun v hv =>
    homogeneous_separator hd f hf v (separate hd hM hs f hf v hv))
  obtain ⟨t,ht,F,hF,h⟩ := compress_equations (implicit_pos _ _ hM) G hG
  exact ⟨t,ht,F,hF,fun x => (he x).trans (h x)⟩

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι τ σ K : Type} [Field K] {s d r a : ℕ}

noncomputable def reindex (K : Type) [Field K] (e : τ ≃ ι) :
    (ι → K) →ₗ[K] (τ → K) where
  toFun := fun x => x ∘ e
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem reindex_bijective (f : ι → MvPolynomial σ K) (e : τ ≃ ι) :
    Set.BijOn (reindex K e) (locus f) (locus (f ∘ e)) := by
  refine ⟨fun _ hx => locus_comp f e hx, ?_, ?_⟩
  · intro x _ y _ he
    exact funext fun i => by simpa [reindex] using congrFun he (e.symm i)
  · intro x hx
    have he : reindex K e (x ∘ e.symm) = x := by funext i; simp [reindex]
    refine ⟨x ∘ e.symm, (locus_reindex f e _).mp ?_, he⟩
    change reindex K e (x ∘ e.symm) ∈ locus (f ∘ e)
    rwa [he]

theorem fixes_bot (φ : K ≃+* K) (x : K) (hx : x ∈ (⊥ : Subfield K)) : φ x = x := by
  have h : (⊥ : Subfield K) ≤ (φ.toRingHom.eqLocusField (RingHom.id K)) := bot_le
  exact h hx

theorem kernel_vector (p : ℕ) [Fact p.Prime] [CharP K p] (E : Subfield K)
    (hE : Nat.card E = p ^ a) (h : a * r < s)
    (L : (Fin s → K) →ₗ[K] (Fin r → K))
    (hL : ∀ x : Fin s → K, (∀ i, x i ∈ E) → ∀ j, L x j ∈ E) :
    ∃ v : Fin s → K, (∀ i, v i ∈ (⊥ : Subfield K)) ∧ v ≠ 0 ∧ L v = 0 := by
  let A := (⊥ : Subfield K)
  have hAE : A ≤ E := bot_le
  let u : (Fin s → A) → (Fin s → K) := fun x i => x i
  let g : (Fin s → A) → (Fin r → E) :=
    fun x j => ⟨L (u x) j, hL _ (fun i => hAE (x i).property) j⟩
  have hp := (Fact.out : p.Prime).one_lt
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hn : ¬ Function.Injective g := by
    intro hi
    have hh := Nat.card_le_card_of_injective g hi
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,
      show Nat.card A = p from Subfield.card_bot K p,hE,← pow_mul] at hh
    exact (Nat.pow_lt_pow_right hp h).not_ge hh
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,he,hn⟩ := hn
  refine ⟨u x - u y, fun i => A.sub_mem (x i).property (y i).property, ?_, ?_⟩
  · intro hz
    exact hn (funext fun i => Subtype.ext (congrFun (sub_eq_zero.mp hz) i))
  · rw [map_sub, sub_eq_zero]
    exact funext fun i => congrArg Subtype.val (congrFun he i)

theorem finite_subfield (p a : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    ∃ E : Subfield (AlgebraicClosure (ZMod p)), Nat.card E = p^a := by
  let φ := (IsAlgClosed.lift (R := ZMod p) (S := GaloisField p a)
    (M := AlgebraicClosure (ZMod p))).toRingHom
  exact ⟨φ.fieldRange, (Nat.card_congr φ.rangeRestrictFieldEquiv.toEquiv).symm.trans
    (GaloisField.card p a ha)⟩

theorem prime_direction [IsAlgClosed K] [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E : Subfield K) (hE : Nat.card E = p ^ a) (hd : 0 < d)
    (ht : gridBound s (Fintype.card σ) d < p^a)
    (hs : a * (Fintype.card σ + Fintype.card σ) < s)
    (f : Fin s → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d) :
    ∃ v : Fin s → K, (∀ i, v i ∈ (⊥ : Subfield K)) ∧ v ≠ 0 ∧
      ∀ x ∈ locus f, ∀ y ∈ locus f, x - y ≠ v := by
  have hp := (Fact.out : p.Prime).one_lt
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  let _ := Fintype.ofFinite E
  let T := Finset.univ.map (Function.Embedding.subtype (fun x => x ∈ E))
  have hc : T.card = p^a := by unfold T; rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card, hE]
  have hsub : ∀ t ∈ T, t ∈ E := by
    intro t ht
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ht
    exact u.property
  obtain ⟨r,hr,g,L,_,hi,_,hl⟩ := closed_projection f hf hd T (by rw [hc]; exact ht)
  obtain ⟨v,hv,hn,hL⟩ := kernel_vector p E hE
    (lt_of_le_of_lt (Nat.mul_le_mul_left a hr) hs) L (hl E hsub)
  refine ⟨v,hv,hn,?_⟩
  intro x hx y hy hxy
  rw [← hxy, map_sub, sub_eq_zero] at hL
  exact hn (hxy.symm.trans (sub_eq_zero.mpr (hi.injOn hx hy hL)))

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι τ σ K : Type} [Field K] {s d r a : ℕ}

def OverPrime (L : (ι → K) →ₗ[K] (τ → K)) : Prop :=
  ∀ (φ : K ≃+* K) (x : ι → K), L (φ ∘ x) = φ ∘ L x

theorem OverPrime.comp {υ : Type} {L : (ι → K) →ₗ[K] (τ → K)}
    {M : (τ → K) →ₗ[K] (υ → K)} (hM : OverPrime M) (hL : OverPrime L) :
    OverPrime (M.comp L) := by
  intro φ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hM]

theorem prime_drop (v : Fin (s+1) → K) (hv : ∀ i, v i ∈ (⊥ : Subfield K)) :
    OverPrime (dropDir v) := by
  intro φ x
  funext i
  change φ (x i.succ) - v i.succ / v 0 * φ (x 0) =
    φ (x i.succ - v i.succ / v 0 * x 0)
  rw [map_sub, map_mul, map_div₀, fixes_bot φ _ (hv _), fixes_bot φ _ (hv _)]

theorem prime_projection [IsAlgClosed K] [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP K p]
    (E : Subfield K) (hE : Nat.card E = p ^ a) (hd : 0 < d)
    (ht : gridBound s (Fintype.card σ) d < p^a)
    (f : Fin s → MvPolynomial σ K) (hf : ∀ i, (f i).IsHomogeneous d) :
    ∃ r ≤ a * (Fintype.card σ + Fintype.card σ),
      ∃ (g : Fin r → MvPolynomial σ K) (L : (Fin s → K) →ₗ[K] (Fin r → K)),
      (∀ i, (g i).IsHomogeneous d) ∧ Set.BijOn L (locus f) (locus g) ∧ OverPrime L := by
  induction s with
  | zero => exact ⟨0,Nat.zero_le _,f,LinearMap.id,hf,Set.bijOn_id _,fun _ _ => rfl⟩
  | succ s ih =>
    by_cases hs : s+1 ≤ a * (Fintype.card σ + Fintype.card σ)
    · exact ⟨s+1,hs,f,LinearMap.id,hf,Set.bijOn_id _,fun _ _ => rfl⟩
    obtain ⟨v,hv,hn,ha⟩ := prime_direction p E hE hd ht (lt_of_not_ge hs) f hf
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let e := Equiv.swap (0 : Fin (s+1)) j
    let w := v ∘ e
    have hw : w 0 ≠ 0 := by simpa [w, e] using hj
    have hbij := reindex_bijective f e
    have hne : ∀ x ∈ locus (f ∘ e), ∀ y ∈ locus (f ∘ e), x - y ≠ w := by
      intro x hx y hy
      obtain ⟨x',hx',rfl⟩ := hbij.surjOn hx
      obtain ⟨y',hy',rfl⟩ := hbij.surjOn hy
      intro he
      apply ha x' hx' y' hy'
      funext i
      simpa [reindex,w] using congrFun he (e.symm i)
    have hf' (i) : ((f ∘ e) i).IsHomogeneous d := hf _
    have hdrop (i) : (dropFamily w (f ∘ e) i).IsHomogeneous d :=
      (hf' _).sub ((hf' _).C_mul _)
    have hb := projected_bijective _ hf' hd w hw hne
    obtain ⟨t,hT,g,L,hg,hi,hL⟩ := ih
      (lt_of_le_of_lt (grid_mono (Nat.le_succ s) _ _) ht) _ hdrop
    exact ⟨t,hT,g,L.comp ((dropDir w).comp (reindex K e)),hg,hi.comp (hb.comp hbij),
      hL.comp ((prime_drop w (fun i => hv _)).comp (fun _ _ => rfl))⟩

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {K E ι τ : Type} [Field K] [Field E] {m : ℕ}

theorem family_transport (φ : K →+* E) (t : Parameter m → K) (i : CoeffIndex m) :
    φ (eval t (family m K i)) = eval (φ ∘ t) (family m E i) := by
  rw [map_eval, family_map]

theorem locus_transport (φ : K ≃+* E) (x : CoeffIndex m → K)
    (hx : x ∈ locus (family m K)) : φ ∘ x ∈ locus (family m E) := by
  intro P hP
  apply φ.symm.injective
  change φ.symm.toRingHom (eval (φ ∘ x) P) = φ.symm.toRingHom 0
  have hc : φ.symm.toRingHom ∘ (φ ∘ x) = x := funext fun i => φ.symm_apply_apply _
  rw [map_zero, map_eval, hc]
  apply hx
  intro t
  have he : (fun i => eval t (family m K i)) =
      φ.symm.toRingHom ∘ (fun i => eval (φ.toRingHom ∘ t) (family m E i)) := by
    funext i
    rw [Function.comp_apply, ← family_transport]
    exact (φ.symm_apply_apply _).symm
  rw [he, ← map_eval, hP, map_zero]

theorem transport_iff (φ : K ≃+* E) (x : CoeffIndex m → K) :
    φ ∘ x ∈ locus (family m E) ↔ x ∈ locus (family m K) := by
  refine ⟨fun h => ?_,locus_transport _ _⟩
  have hh := locus_transport φ.symm _ h
  rwa [show φ.symm ∘ (φ ∘ x) = x from funext fun i => φ.symm_apply_apply _] at hh

theorem pow_fixed_iff [Finite K] (i : K →+* E) (x : E) :
    x ^ Nat.card K = x ↔ ∃ y, i y = x := by
  constructor
  · intro h
    have hs : (Polynomial.X ^ Nat.card K - Polynomial.X : Polynomial K).Splits :=
      Polynomial.splits_X_pow_nat_card_sub_X
    apply hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K Finite.one_lt_card)
      (i := i)
    simp [Polynomial.IsRoot, h]
  · rintro ⟨y,rfl⟩
    let _ := Fintype.ofFinite K
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

abbrev FixedVectors (X : Set (ι → K)) (q : ℕ) :=
  {x : ι → K // x ≠ 0 ∧ x ∈ X ∧ ∀ i, x i ^ q = x i}

noncomputable def fixedCount (X : Set (ι → K)) (q : ℕ) :=
  Nat.card (FixedVectors X q) / (q-1)

theorem fixed_vectors_card [Finite K] (m : ℕ) (φ : AlgebraicClosure K ≃+* E) :
    Nat.card (RationalVectors m K) =
      Nat.card (FixedVectors (locus (family m E)) (Nat.card K)) := by
  let i := φ.toRingHom.comp (algebraMap K (AlgebraicClosure K))
  have he (x : CoeffIndex m → K) :
      i ∘ x ∈ locus (family m E) ↔ rationalCone m x :=
    (transport_iff φ (fun j => algebraMap K (AlgebraicClosure K) (x j))).trans (in_family _)
  have h0 (x : CoeffIndex m → K) : i ∘ x = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext j
      exact i.injective ((congrFun h j).trans (map_zero i).symm)
    · rintro rfl
      funext j
      exact map_zero i
  let f : RationalVectors m K → FixedVectors (locus (family m E)) (Nat.card K) :=
    fun x => ⟨i ∘ x.val, mt (h0 _).mp x.property.1, (he _).mpr x.property.2,
      fun j => (pow_fixed_iff i _).mpr ⟨x.val j,rfl⟩⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y h
    exact Subtype.ext (funext fun j => i.injective (congrFun (congrArg Subtype.val h) j))
  · rintro ⟨x,hx,hf,hq⟩
    choose y hy using fun j => (pow_fixed_iff i _).mp (hq j)
    have hxy : i ∘ y = x := funext hy
    subst x
    exact ⟨⟨y,mt (h0 y).mpr hx,(he y).mp hf⟩,rfl⟩

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

theorem projective_fixed (m p r n : ℕ) [Fact p.Prime] (hr : 0 < r) (hn : 0 < n) :
    projectivePointCount m p r n =
    fixedCount (locus (family m (Closure p))) (p ^ (r*n)) := by
  let K := GaloisField p (r*n)
  let φ := IsAlgClosure.equivOfAlgebraic (ZMod p) K (AlgebraicClosure K) (Closure p)
  change Nat.card (RationalVectors m K) / (p^(r*n)-1) = _
  rw [fixed_vectors_card m φ.toRingEquiv, show Nat.card K = p^(r*n) from
    GaloisField.card p _ (Nat.mul_pos hr hn).ne']
  rfl

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {K ι τ : Type} [Field K] {X : Set (ι → K)} {Y : Set (τ → K)}

def Stable (X : Set (ι → K)) : Prop := ∀ (φ : K ≃+* K) (x : ι → K), x ∈ X → φ ∘ x ∈ X

theorem stable_image {L : (ι → K) →ₗ[K] (τ → K)} (hL : OverPrime L)
    (hb : Set.BijOn L X Y) (hs : Stable X) : Stable Y := by
  intro φ y hy
  obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
  rw [← hL]
  exact hb.mapsTo (hs _ _ hx)

theorem projection_count (p k : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {L : (ι → K) →ₗ[K] (τ → K)} (hL : OverPrime L)
    (hb : Set.BijOn L X Y) (hs : Stable X) (h0 : 0 ∈ X) :
    fixedCount X (p ^ k) = fixedCount Y (p ^ k) := by
  let φ := iterateFrobeniusEquiv K p k
  have hnonzero (x : ι → K) (hx : x ∈ X) (hn : x ≠ 0) : L x ≠ 0 := by
    intro he
    exact hn (hb.injOn hx h0 (he.trans (map_zero L).symm))
  have he (x : ι → K) (hx : x ∈ X) :
      (∀ i, L x i ^ p ^ k = L x i) ↔ ∀ i, x i ^ p ^ k = x i := by
    constructor
    · intro h
      have h' : φ ∘ L x = L x := funext h
      rw [← hL] at h'
      exact fun i => congrFun (hb.injOn (hs φ x hx) hx h') i
    · intro h i
      have h' : φ ∘ x = x := funext h
      exact congrFun ((hL φ x).symm.trans (congrArg L h')) i
  let f : FixedVectors X (p^k) → FixedVectors Y (p^k) := fun x =>
    ⟨L x.val, hnonzero _ x.property.2.1 x.property.1, hb.mapsTo x.property.2.1,
      (he _ x.property.2.1).mpr x.property.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hb.injOn x.property.2.1 y.property.2.1 (congrArg Subtype.val hxy))
    · rintro ⟨y,hy,hm,hp⟩
      obtain ⟨x,hx,rfl⟩ := hb.surjOn hm
      have hn : x ≠ 0 := fun hz => hy (by rw [hz, map_zero])
      exact ⟨⟨x,hn,hx,(he _ hx).mp hp⟩,rfl⟩
  unfold fixedCount
  rw [Nat.card_eq_of_bijective f hf]

def gridExponent (b n d : ℕ) := b + (b+d+1) * (n+n) + 2

theorem grid_estimate {s b p : ℕ} (hs : s ≤ 2^b) (hp : 2 ≤ p) (n d : ℕ) :
    gridBound s n d < p ^ gridExponent b n d := by
  have h : s*d + 1 ≤ 2^(b+d+1) := by
    rw [pow_succ, pow_add]
    have hsd := Nat.mul_le_mul hs (Nat.lt_two_pow_self (n := d)).le
    have hpos : 0 < 2^b * 2^d := by positivity
    omega
  have hle := Nat.mul_le_mul hs (Nat.pow_le_pow_left h (n+n))
  rw [← pow_mul, ← pow_add] at hle
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp _)
  unfold gridBound relationBound gridExponent
  rw [pow_add _ _ 2]
  have hpos : 0 < 2^(b + (b+d+1)*(n+n)) := by positivity
  omega

def gridSize (m : ℕ) := gridExponent ((m+1)*m^2) (m^4) m

theorem grid_size_estimate (m p : ℕ) [Fact p.Prime] :
    gridBound (Fintype.card (CoeffIndex m)) (m^4) m < p ^ gridSize m := by
  apply grid_estimate _ (Fact.out : p.Prime).two_le
  rw [coefficient_card, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m+1)).le _

def ambient (m : ℕ) := gridSize m * (m^4 + m^4)

def capacity (m : ℕ) := ambient m + m^4 + 1

def definingDegree (m : ℕ) := implicitBound (capacity m) (m^4) m

theorem defining_pos (m : ℕ) : 0 < definingDegree m := by
  apply implicit_pos
  unfold capacity
  omega

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι τ K : Type} [Field K]

def commonZeros (F : τ → MvPolynomial ι K) : Set (ι → K) :=
  {x | ∀ i, eval x (F i) = 0}

theorem projected_family (m p : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ s ≤ ambient m, ∃ (g : Fin s → MvPolynomial (Parameter m) (Closure p))
      (L : (CoeffIndex m → Closure p) →ₗ[Closure p] (Fin s → Closure p)),
      (∀ i, (g i).IsHomogeneous m) ∧
      Set.BijOn L (locus (family m (Closure p))) (locus g) ∧ OverPrime L := by
  let e := (Fintype.equivFin (CoeffIndex m)).symm
  let f := family m (Closure p)
  have hf (i) : ((f ∘ e) i).IsHomogeneous m := family_homogeneous m _ _
  obtain ⟨E,hE⟩ := finite_subfield p (gridSize m)
    (by unfold gridSize gridExponent; omega)
  have ht := grid_size_estimate m p
  rw [← parameter_card m] at ht
  obtain ⟨s,hs,g,L,hg,hi,hL⟩ := prime_projection p E hE hm ht _ hf
  rw [parameter_card] at hs
  exact ⟨s,hs,g,L.comp (reindex _ e),hg,hi.comp (reindex_bijective f e),
    hL.comp (fun _ _ => rfl)⟩

theorem small_model (m p : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ s ≤ ambient m, ∃ t ≤ s, ∃ F : Fin t → MvPolynomial (Fin s) (Closure p),
      (∀ i, (F i).IsHomogeneous (definingDegree m)) ∧ Stable (commonZeros F) ∧
      ∀ r n : ℕ, 0 < r → 0 < n →
        projectivePointCount m p r n = fixedCount (commonZeros F) (p ^ (r*n)) := by
  obtain ⟨s,hs,g,L,hg,hi,hL⟩ := projected_family m p hm
  have hM : Fintype.card (Parameter m) < capacity m := by
    rw [parameter_card]; unfold capacity; omega
  obtain ⟨t,ht,F,hF,he⟩ := bounded_equations hm hM (by unfold capacity; omega : s ≤ capacity m)
    g hg
  have heq : locus g = commonZeros F := Set.ext he
  rw [heq] at hi
  rw [parameter_card] at hF
  have hu : Stable (locus (family m (Closure p))) := fun φ x hx => locus_transport φ x hx
  refine ⟨s,hs,t,ht,F,hF,stable_image hL hi hu,?_⟩
  intro r n hr hn
  rw [projective_fixed m p r n hr hn]
  exact projection_count p _ hL hi hu (locus_has_zero _ (family_homogeneous m _) hm)

end DeterminantZeta

namespace DeterminantZeta

def PolySize (f : ℕ → ℕ) := ∃ c k : ℕ, ∀ m : ℕ, f m ≤ c * (m+1)^k

namespace PolySize

variable {f g : ℕ → ℕ}

theorem const (d : ℕ) : PolySize (fun _ => d) :=
  ⟨d,0,fun _ => by simp⟩

theorem arg : PolySize (fun m => m) :=
  ⟨1,1,fun _ => by simp⟩

theorem add (hf : PolySize f) (hg : PolySize g) : PolySize (fun m => f m + g m) := by
  obtain ⟨c,k,h⟩ := hf
  obtain ⟨e,l,he⟩ := hg
  refine ⟨c+e,k+l,fun m => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h m).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_right _ _))))
    ((he m).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_left _ _))))

theorem mul (hf : PolySize f) (hg : PolySize g) : PolySize (fun m => f m * g m) := by
  obtain ⟨c,k,h⟩ := hf
  obtain ⟨e,l,he⟩ := hg
  refine ⟨c*e,k+l,fun m => ?_⟩
  rw [pow_add,mul_mul_mul_comm c e]
  exact Nat.mul_le_mul (h m) (he m)

theorem pow (hf : PolySize f) (k : ℕ) : PolySize (fun m => (f m)^k) := by
  obtain ⟨c,j,h⟩ := hf
  refine ⟨c^k,j*k,fun m => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (h m) _

theorem bound (hf : PolySize f) :
    ∃ c k : ℕ, 0 < c ∧ ∀ m : ℕ, f m ≤ c * (m+1)^k := by
  obtain ⟨c,k,h⟩ := hf
  exact ⟨c+1,k,Nat.succ_pos _,fun m => (h m).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end PolySize

def degreeExponent (m : ℕ) := capacity m + (capacity m * m + 1) * m^4

theorem defining_le (m : ℕ) : definingDegree m ≤ 2 ^ degreeExponent m := by
  unfold definingDegree implicitBound relationBound degreeExponent
  rw [pow_add, pow_mul _ _ (m^4)]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self (n := capacity m)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := capacity m * m + 1)).le _)

open PolySize in
theorem grid_poly : PolySize gridSize := by
    have hb := (arg.add (const 1)).mul (arg.pow 2)
    exact (hb.add (((hb.add arg).add (const 1)).mul ((arg.pow 4).add (arg.pow 4)))).add (const 2)

theorem ambient_poly : PolySize ambient :=
  grid_poly.mul ((PolySize.arg.pow 4).add (PolySize.arg.pow 4))

theorem degree_poly : PolySize degreeExponent := by
  have hc : PolySize capacity := (ambient_poly.add (PolySize.arg.pow 4)).add (PolySize.const 1)
  exact hc.add (((hc.mul PolySize.arg).add (PolySize.const 1)).mul (PolySize.arg.pow 4))

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

def PowerSums (N : ℕ → ℕ) (B : ℕ) : Prop :=
  ∃ u v : List ℂ, u.length ≤ B ∧ v.length ≤ B ∧
    ∀ n : ℕ, 0 < n → (N n : ℂ) = sums v n - sums u n

theorem PowerSums.bound {N : ℕ → ℕ} {B D : ℕ} (h : PowerSums N B) (hle : B ≤ D) :
    Bounded N D := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  exact rational_of_traces _ _ u v (hu.trans hle) (hv.trans hle) he

theorem PowerSums.congr {N M : ℕ → ℕ} {B : ℕ} (h : PowerSums N B)
    (he : ∀ n : ℕ, 0 < n → M n = N n) : PowerSums M B := by
  obtain ⟨u,v,hu,hv,h⟩ := h
  exact ⟨u,v,hu,hv,fun n hn => by rw [he n hn, h n hn]⟩

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι K : Type} [Field K] {s : ℕ}

noncomputable def affineCount (X : Set (ι → K)) (q : ℕ) :=
  Nat.card {x : ι → K // x ∈ X ∧ ∀ i, x i ^ q = x i}

def chart (X : Set (Fin s → K)) (j : Fin s) : Set (Fin s → K) :=
  {x | x ∈ X ∧ x j = 1 ∧ ∀ i < j, x i = 0}

abbrev Points (E : Subfield K) (X : Set (ι → K)) :=
  {x : ι → E // E.subtype ∘ x ∈ X}

theorem affine_card (E : Subfield K) [Finite E] (X : Set (ι → K)) :
    affineCount X (Nat.card E) = Nat.card (Points E X) := by
  let f : Points E X → {x : ι → K // x ∈ X ∧ ∀ i, x i ^ Nat.card E = x i} :=
    fun x => ⟨E.subtype ∘ x.val,x.property,fun i =>
      (pow_fixed_iff E.subtype _).mpr ⟨x.val i,rfl⟩⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i))
  · rintro ⟨x,hx,hq⟩
    choose y hy using fun j => (pow_fixed_iff E.subtype _).mp (hq j)
    have hxy : E.subtype ∘ y = x := funext hy
    subst x
    exact ⟨⟨y,hx⟩,rfl⟩

theorem chart_card (E : Subfield K) [Finite E] (X : Set (Fin s → K)) (j : Fin s) :
    affineCount (chart X j) (Nat.card E) = Nat.card (chart {x | E.subtype ∘ x ∈ X} j) := by
  rw [affine_card]
  have he : {x : Fin s → E | E.subtype ∘ x ∈ chart X j} =
      chart {x : Fin s → E | E.subtype ∘ x ∈ X} j := by
    ext x
    simp [chart, Function.comp_def]
    tauto
  exact Nat.card_congr (Equiv.setCongr he)

def Conic (X : Set (ι → K)) : Prop := ∀ x ∈ X, ∀ a : K, a • x ∈ X

theorem split_cone [Finite K] (X : Set (Fin s → K)) (hc : Conic X) :
    Nat.card {x : Fin s → K // x ≠ 0 ∧ x ∈ X} =
      (∑ j, Nat.card (chart X j)) * (Nat.card K - 1) := by
  classical
  let f : (Σ j, chart X j) × Kˣ → {x : Fin s → K // x ≠ 0 ∧ x ∈ X} :=
    fun z => ⟨(z.2 : K) • z.1.2.val, by
      intro h
      have hj := congrFun h z.1.1
      rw [Pi.smul_apply, z.1.2.property.2.1, smul_eq_mul, mul_one, Pi.zero_apply] at hj
      exact z.2.ne_zero hj, hc _ z.1.2.property.1 _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨j,x⟩,a⟩ ⟨⟨k,y⟩,b⟩ h
      have he : (a : K) • x.val = (b : K) • y.val := congrArg Subtype.val h
      have h1 := congrFun he j
      have h2 := congrFun he k
      simp only [Pi.smul_apply, x.property.2.1, y.property.2.1, smul_eq_mul, mul_one] at h1 h2
      have hjk : j = k := by
        rcases lt_trichotomy j k with hj|hj|hj
        · rw [y.property.2.2 j hj, mul_zero] at h1
          exact (a.ne_zero h1).elim
        · exact hj
        · rw [x.property.2.2 k hj, mul_zero] at h2
          exact (b.ne_zero h2.symm).elim
      subst k
      rw [y.property.2.1, mul_one] at h1
      have hab : a = b := Units.ext h1
      subst b
      have hxy : x = y := Subtype.ext
        (funext fun i => mul_left_cancel₀ a.ne_zero (congrFun he i))
      subst y
      rfl
    · rintro ⟨x,hx,hm⟩
      let S := Finset.univ.filter (fun i => x i ≠ 0)
      have hn : S.Nonempty := by
        by_contra! h
        apply hx
        funext i
        by_contra hi
        have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
        rw [h] at him
        exact Finset.notMem_empty _ him
      let j := S.min' hn
      have hjm : j ∈ S := Finset.min'_mem S hn
      have hj : x j ≠ 0 := (Finset.mem_filter.mp hjm).2
      have hz (i : Fin s) (hi : i < j) : x i = 0 := by
        by_contra h
        exact (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).not_gt hi
      have hh : (x j)⁻¹ • x ∈ chart X j := by
        exact ⟨hc _ hm _,inv_mul_cancel₀ hj,fun i hi => by simp [hz i hi]⟩
      exact ⟨(⟨j,⟨_,hh⟩⟩,Units.mk0 _ hj),Subtype.ext (smul_inv_smul₀ hj x)⟩
  rw [← Nat.card_eq_of_bijective f hf,Nat.card_prod,Nat.card_sigma,Nat.card_units]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι K : Type} [Field K] {s D : ℕ}

theorem sum_charts (E : Subfield K) [Finite E] (X : Set (Fin s → K)) (hc : Conic X) :
    fixedCount X (Nat.card E) = ∑ j, affineCount (chart X j) (Nat.card E) := by
  let Y := {x : Fin s → E | E.subtype ∘ x ∈ X}
  have hc' : Conic Y := by
    intro x hx a
    change E.subtype ∘ (a • x) ∈ X
    have he : E.subtype ∘ (a • x) = (a : K) • (E.subtype ∘ x) := by
      funext i
      exact E.subtype.map_mul a (x i)
    rw [he]
    exact hc _ hx _
  let U := {x : Fin s → K | x ≠ 0 ∧ x ∈ X}
  have he (x : Fin s → E) : E.subtype ∘ x = 0 ↔ x = 0 := by
    constructor
    · intro h
      exact funext fun i => Subtype.ext (congrFun h i)
    · rintro rfl
      rfl
  have hU : {x : Fin s → E | E.subtype ∘ x ∈ U} = {x | x ≠ 0 ∧ x ∈ Y} := by
    ext x
    simp only [Set.mem_ofPred_eq,U,Y,ne_eq,he]
  have h : Nat.card (FixedVectors X (Nat.card E)) = affineCount U (Nat.card E) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun _ => and_assoc.symm)
  unfold fixedCount
  rw [h, affine_card, show Nat.card (Points E U) = Nat.card {x : Fin s → E // x ≠ 0 ∧ x ∈ Y}
    from Nat.card_congr (Equiv.setCongr hU), split_cone Y hc',
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Finite.one_lt_card)]
  exact Finset.sum_congr rfl fun j _ => (chart_card E X j).symm

theorem fixed_sum_charts (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (X : Set (Fin s → Closure p)) (hc : Conic X) :
    fixedCount X (p^k) = ∑ j, affineCount (chart X j) (p^k) := by
  obtain ⟨E,hE⟩ := finite_subfield p k hk.ne'
  have hp := (Fact.out : p.Prime).pos
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  rw [← hE]
  exact sum_charts E X hc

theorem common_conic (F : ι → MvPolynomial (Fin s) K) (hf : ∀ i, (F i).IsHomogeneous D) :
    Conic (commonZeros F) := by
  intro x hx a i
  rw [homogeneous_scale _ _ (hf i),hx i,mul_zero]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {ι : Type} {N M : ℕ → ℕ} {B D : ℕ}

theorem PowerSums.mono (h : PowerSums N B) (hle : B ≤ D) : PowerSums N D := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  exact ⟨u,v,hu.trans hle,hv.trans hle,he⟩

theorem PowerSums.add (h : PowerSums N B) (h' : PowerSums M D) :
    PowerSums (fun n => N n + M n) (B+D) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨w,z,hw,hz,he'⟩ := h'
  refine ⟨u++w,v++z,by simpa using Nat.add_le_add hu hw,by simpa using Nat.add_le_add hv hz,?_⟩
  intro n hn
  rw [Nat.cast_add, he n hn, he' n hn]
  simp only [sums,List.map_append,List.sum_append]
  ring

theorem power_sum_total (T : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i, PowerSums (f i) B) : PowerSums (fun n => ∑ i ∈ T, f i n) (T.card * B) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[],[],by simp,by simp,by simp [sums]⟩
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    rw [Nat.add_comm (T.card*B)]
    exact (h i).add ih

end DeterminantZeta

namespace DeterminantZeta

open Matrix

variable {R : Type} [CommRing R] {p M N : ℕ}

def tri (N : ℕ) (a : R) : Matrix (Fin N) (Fin (N+1)) R :=
  Matrix.of fun i j => (if i.castSucc = j then 1 else 0) - (if i.succ = j then a else 0)

def rightTri (N : ℕ) (a : R) : Matrix (Fin (N+1)) (Fin N) R :=
  Matrix.of fun i j => if i.val ≤ j.val then a^(j.val-i.val) else 0

def kernelVec (N : ℕ) (a : R) (i : Fin (N+1)) := a^(N-i.val)

theorem tri_mul {ι : Type} (a : R) (T : Matrix (Fin (N+1)) ι R)
    (i : Fin N) (j : ι) : (tri N a * T) i j = T i.castSucc j - a * T i.succ j := by
  simp [Matrix.mul_apply,tri,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem tri_right (N : ℕ) (a : R) : tri N a * rightTri N a = 1 := by
  ext i j
  rw [tri_mul,Matrix.one_apply]
  rcases lt_trichotomy i j with h|h|h
  · have hl : i.val < j.val := h
    simp [rightTri,hl.le,hl,h.ne,show j.val-i.val = j.val-(i.val+1)+1 by omega,pow_succ']
  · subst i
    simp [rightTri]
  · have hl : j.val < i.val := h
    simp [rightTri,hl.not_ge,h.ne',show ¬i.val+1 ≤ j.val by omega]

theorem kernelVec_step (a : R) (i : Fin N) :
    kernelVec N a i.castSucc = a * kernelVec N a i.succ := by
  simp only [kernelVec, Fin.val_castSucc, Fin.val_succ]
  rw [show N - i.val = N - (i.val+1) + 1 by omega,pow_succ']

theorem tri_ker (N : ℕ) (a : R) : (tri N a).mulVec (kernelVec N a) = 0 := by
  funext i
  simp [Matrix.mulVec,dotProduct,tri,sub_mul,ite_mul,Finset.sum_sub_distrib,kernelVec_step]

theorem ker_tri (a : R) (v : Fin (N+1) → R) (h : (tri N a).mulVec v = 0) :
    v = v (Fin.last N) • kernelVec N a := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp [kernelVec]
  | cast i ih =>
    have he := congrFun h i
    simp [Matrix.mulVec,dotProduct,tri,sub_mul,ite_mul,Finset.sum_sub_distrib] at he
    rw [sub_eq_zero.mp he, ih, Pi.smul_apply, Pi.smul_apply, kernelVec_step]
    simp only [smul_eq_mul]
    ring

theorem trace_kernel (a : R) (T : Matrix (Fin (N+1)) (Fin (N+1)) R)
    (U : Matrix (Fin N) (Fin N) R) (h : tri N a * T = U * tri N a) :
    T.trace - U.trace = T.mulVec (kernelVec N a) (Fin.last N) := by
  let V := T - rightTri N a * U * tri N a
  have hv : tri N a * V = 0 := by
    unfold V
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,tri_right,one_mul,h,sub_self]
  have he (i : Fin (N+1)) : V i i = T (Fin.last N) i * kernelVec N a i := by
    have hc : (tri N a).mulVec (fun k => V k i) = 0 := by
      funext j
      exact congrArg (fun A => A j i) hv
    have hl : V (Fin.last N) i = T (Fin.last N) i := by
      simp [V,Matrix.mul_apply,rightTri,show ∀ j : Fin N, ¬N ≤ j.val from fun j => j.isLt.not_ge]
    exact (congrFun (ker_tri a _ hc) i).trans (by simp only [Pi.smul_apply,smul_eq_mul,hl])
  have ht : V.trace = T.trace - U.trace := by
    rw [show V = _ from rfl, Matrix.trace_sub, Matrix.trace_mul_cycle,tri_right,one_mul]
  rw [← ht]
  exact Finset.sum_congr rfl fun i _ => he i

def stepT (p : ℕ) (a b : R) (i j : ℕ) :=
  a^(p-1-i%p) * (j.choose (i/p) : R) * (b-a^p)^(j-i/p)

def stepU (p : ℕ) (a b : R) (i j : ℕ) :=
  if p ∣ i+1 then ((j+1).choose (i/p+1) : R) * (b-a^p)^(j-i/p) else 0

def transT (N p : ℕ) (a b : R) : Matrix (Fin (N+1)) (Fin (N+1)) R :=
  Matrix.of fun i j => stepT p a b i.val j.val

def transU (N p : ℕ) (a b : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => stepU p a b i.val j.val

theorem div_step (hp : 2 ≤ p) (i : ℕ) : i/p + i/p ≤ i :=
  (by simpa [two_mul] using (Nat.mul_le_mul_right (i/p) hp).trans (Nat.mul_div_le i p))

theorem mod_step (hp : 2 ≤ p) (i : ℕ) :
    (p ∣ i+1 → i%p = p-1 ∧ (i+1)%p = 0) ∧
    (¬p ∣ i+1 → (i+1)%p = i%p+1) := by
  have h := Nat.mod_add_div i p
  have h' := Nat.mod_add_div (i+1) p
  constructor
  · intro hd
    rw [Nat.succ_div_of_dvd hd,Nat.mod_eq_zero_of_dvd hd,mul_add,mul_one] at h'
    exact ⟨by omega,Nat.mod_eq_zero_of_dvd hd⟩
  · intro hd
    rw [Nat.succ_div_of_not_dvd hd] at h'
    omega

theorem step_identity (hp : 2 ≤ p) (a b : R) (i j : ℕ) :
    stepT p a b i j - a * stepT p a b (i+1) j =
      stepU p a b i j - (if j = 0 then 0 else stepU p a b i (j-1) * b) := by
  unfold stepT stepU
  by_cases hd : p ∣ i+1
  · obtain ⟨h₁,h₂⟩ := (mod_step hp i).1 hd
    rw [h₁,h₂,Nat.succ_div_of_dvd hd,Nat.sub_self,pow_zero,Nat.sub_zero,
      one_mul,if_pos hd,← mul_assoc,← mul_assoc,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
    cases j with
    | zero => simp [Nat.choose_succ_succ]
    | succ j =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_pos hd]
      rw [Nat.choose_succ_succ (j+1),Nat.cast_add]
      by_cases hj : i/p ≤ j
      · rw [show j+1-i/p = j-i/p+1 by omega, pow_succ, Nat.add_sub_add_right]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : j+1 < i/p+1)]
        ring
  · have h₁ := (mod_step hp i).2 hd
    have h₂ := Nat.mod_lt (i+1) (show 0 < p by omega)
    rw [Nat.succ_div_of_not_dvd hd,if_neg hd,if_neg hd,h₁,
      show p-1-i%p = p-1-(i%p+1)+1 by omega,pow_succ']
    simp [mul_assoc]

end DeterminantZeta

namespace DeterminantZeta

open Matrix

variable {R : Type} [CommRing R] {p M N : ℕ}

theorem tri_step (hp : 2 ≤ p) (hN : M+M ≤ N) (a b : R) (he : (b-a^p)^M = 0) :
    tri N a * transT N p a b = transU N p a b * tri N b := by
  ext i j
  rw [tri_mul,transT,of_apply,of_apply,Fin.val_castSucc,Fin.val_succ,step_identity hp]
  rw [Matrix.mul_apply]
  simp only [tri,of_apply,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
  congr 1
  · cases j using Fin.lastCases with
    | last =>
      have h := div_step hp i.val
      have h0 := pow_eq_zero_of_le (show M ≤ N-i.val/p by omega) he
      simp [stepU,h0]
    | cast k => simp [transU]
  · cases j using Fin.cases with
    | zero => simp
    | succ k => simp [transU]

theorem transport_line (hp : 2 ≤ p) (hN : M+M ≤ N) (a b : R) (he : (b-a^p)^M = 0) :
    a^(N+1) • ((transT N p a b).mulVec (kernelVec N b)) = b^(N+1) • kernelVec N a := by
  let v := (transT N p a b).mulVec (kernelVec N b)
  have hv : (tri N a).mulVec v = 0 := by
    rw [show v = _ from rfl, mulVec_mulVec, tri_step hp hN a b he, ← mulVec_mulVec,
      tri_ker, mulVec_zero]
  have h0 : a * v 0 = b^(N+1) := by
    have hs := geom_sum₂_mul (b-a^p) b (N+1)
    rw [sub_right_comm, sub_self,zero_sub, pow_eq_zero_of_le (by omega : M ≤ N+1) he,
      zero_sub, mul_neg, neg_inj] at hs
    simp only [v,Matrix.mulVec,dotProduct,transT,of_apply,stepT,kernelVec,Fin.val_zero,
      Nat.zero_mod,Nat.zero_div,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    rw [← hs, Fin.sum_univ_eq_sum_range (fun j =>
      a^(p-1) * (b-a^p)^j * b^(N-j)) (N+1)]
    simp only [Nat.add_sub_cancel,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)]
    ring
  have hh : a^(N+1) * v (Fin.last N) = b^(N+1) := by
    conv at h0 => lhs; arg 2; rw [ker_tri a v hv]
    simp only [Pi.smul_apply,smul_eq_mul,kernelVec,Fin.val_zero,Nat.sub_zero] at h0
    rw [← h0,pow_succ]
    ring
  change a^(N+1) • v = _
  conv_lhs => arg 2; rw [ker_tri a v hv]
  rw [smul_smul,hh]

theorem kill_line (hp : 2 ≤ p) (hN : M+M+M+M ≤ N) (a b : R) (he : (b-a^p)^M = 0)
    (hb : b^M = 0) : (transT N p a b).mulVec (kernelVec N b) = 0 := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  change stepT p a b i.val j.val * b^(N-j.val) = 0
  by_cases hj : M ≤ N-j.val
  · rw [pow_eq_zero_of_le hj hb,mul_zero]
  · have h := div_step hp i.val
    rw [stepT,pow_eq_zero_of_le (show M ≤ j.val-i.val/p by omega) he,mul_zero,zero_mul]

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

def walk (σ : α → α) (A : α → Matrix ι ι R) : ℕ → α → Matrix ι ι R
  | 0, _ => 1
  | n+1,x => A x * walk σ A n (σ x)

theorem walk_tri (hp : 2 ≤ p) (hN : M+M ≤ N) (σ : α → α) (a : α → R)
    (he : ∀ x, (a (σ x)-a x^p)^M = 0) (n : ℕ) (x : α) :
    tri N (a x) * walk σ (fun y => transT N p (a y) (a (σ y))) n x =
    walk σ (fun y => transU N p (a y) (a (σ y))) n x * tri N (a (σ^[n] x)) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,walk,← Matrix.mul_assoc,tri_step hp hN _ _ (he x),Matrix.mul_assoc,
      ih,← Matrix.mul_assoc,Function.iterate_succ_apply]


theorem walk_unit (hp : 2 ≤ p) (hN : M+M ≤ N) (σ : α → α) (a : α → R)
    (he : ∀ x, (a (σ x)-a x^p)^M = 0) (hu : ∀ x, IsUnit (a x) → IsUnit (a (σ x)))
    (n : ℕ) (x : α) (hx : IsUnit (a x)) :
    (a x)^(N+1) • (walk σ (fun y => transT N p (a y) (a (σ y))) n x).mulVec
      (kernelVec N (a (σ^[n] x))) = (a (σ^[n] x))^(N+1) • kernelVec N (a x) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,Function.iterate_succ_apply,← mulVec_mulVec]
    apply ((hu x hx).pow (N+1)).smul_left_cancel.mp
    rw [smul_comm,← Matrix.mulVec_smul,ih _ (hu x hx),Matrix.mulVec_smul,
      smul_comm ((a x)^(N+1)),transport_line hp hN _ _ (he x),smul_comm]

theorem walk_kill (hp : 2 ≤ p) (hN : M+M+M+M ≤ N) (σ : α → α) (a : α → R)
    (he : ∀ x, (a (σ x)-a x^p)^M = 0) (n : ℕ) (x : α) (hx : a (σ^[n+1] x)^M = 0) :
    (walk σ (fun y => transT N p (a y) (a (σ y))) (n+1) x).mulVec
      (kernelVec N (a (σ^[n+1] x))) = 0 := by
  induction n generalizing x with
  | zero =>
    simp only [walk,mul_one]
    exact kill_line hp hN _ _ (he x) hx
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    rw [walk,Function.iterate_succ_apply,← mulVec_mulVec,ih _ hx,mulVec_zero]

theorem local_trace (hp : 2 ≤ p) (hN : M+M+M+M ≤ N) (σ : α → α) (a : α → R)
    (he : ∀ x, (a (σ x)-a x^p)^M = 0) (hu : ∀ x, IsUnit (a x) → IsUnit (a (σ x)))
    (n : ℕ) (hn : 0 < n) (x : α) (hx : σ^[n] x = x)
    (c : Prop) [Decidable c] (h1 : c → IsUnit (a x)) (h0 : ¬c → a x ^ M = 0) :
    (walk σ (fun y => transT N p (a y) (a (σ y))) n x).trace -
      (walk σ (fun y => transU N p (a y) (a (σ y))) n x).trace = if c then 1 else 0 := by
  have ht := walk_tri hp (show M+M ≤ N by omega) σ a he n x
  rw [hx] at ht
  rw [trace_kernel _ _ _ ht]
  split_ifs with h
  · have hw := walk_unit hp (show M+M ≤ N by omega) σ a he hu n x (h1 h)
    rw [hx] at hw
    rw [((h1 h).pow _).smul_left_cancel.mp hw]
    simp [kernelVec]
  · cases n with
    | zero => omega
    | succ n =>
      have hw := walk_kill hp hN σ a he n x (by rw [hx]; exact h0 h)
      rw [hx] at hw
      rw [hw,Pi.zero_apply]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι R : Type} [Fintype σ] [CommRing R] {B p q : ℕ}

abbrev Box (σ : Type) (B : ℕ) := σ → Fin (B+1)

noncomputable def indexExp (a : Box σ B) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

theorem indexExp_inj : Function.Injective (indexExp (σ := σ) (B := B)) :=
  fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)

theorem in_box (hp : 0 < p) (m : σ →₀ ℕ) (hm : ∀ i, (p • m) i ≤ p*B) :
    ∃ a : Box σ B, indexExp a = m := by
  have h (i : σ) : m i ≤ B := Nat.le_of_mul_le_mul_left (by simpa using hm i) hp
  exact ⟨fun i => ⟨m i,Nat.lt_succ_of_le (h i)⟩,Finsupp.ext (fun _ => rfl)⟩

variable [DecidableEq σ]

theorem expansion_coeff (hp : 0 < p) (P Q : MvPolynomial σ R)
    (hP : ∀ d ∈ P.support, ∀ i, d i ≤ p * B) (b : σ →₀ ℕ) :
    coeff (p • b) (P * expand p Q) =
      ∑ a : Box σ B, coeff (p • indexExp a) P * coeff b (monomial (indexExp a) 1 * Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | add f g h k =>
    simp only [map_add,mul_add,coeff_add,h,k,Finset.sum_add_distrib]
  | monomial c r =>
    rw [expand_monomial]
    by_cases hc : c ≤ b
    · obtain ⟨d,rfl⟩ := exists_add_of_le hc
      rw [smul_add,add_comm (p • c),coeff_mul_monomial]
      have h (a : Box σ B) (ha : indexExp a ≠ d) :
          coeff (c+d) (monomial (indexExp a) 1 * monomial c r) = 0 := by
        rw [monomial_mul,coeff_monomial,if_neg (by
          intro he
          apply ha
          exact add_right_cancel (he.trans (add_comm _ _)))]
      by_cases hd : coeff (p • d) P = 0
      · rw [hd,zero_mul]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : indexExp a = d
        · rw [ha,hd,zero_mul]
        · rw [h a ha,mul_zero]
      · obtain ⟨a,ha⟩ := in_box hp d (hP _ (mem_support_iff.mpr hd))
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · rw [ha,
          add_comm c,coeff_monomial_mul,one_mul,coeff_monomial,if_pos rfl]
        · intro i _ hi
          rw [h i (fun he => hi (indexExp_inj (he.trans ha.symm))),mul_zero]
    · have hnc : ¬ p • c ≤ p • b := by
        intro he
        apply hc
        intro i
        exact Nat.le_of_mul_le_mul_left (by simpa using he i) hp
      rw [coeff_mul_monomial',if_neg hnc]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_mul_monomial',if_neg hc,mul_zero]

noncomputable def lifted (p : ℕ) (w : ι → ℕ) (A : Matrix ι ι (MvPolynomial σ R)) :
    Matrix (Σ i, Box σ (w i)) (Σ i, Box σ (w i)) R :=
  Matrix.of fun u v => coeff (p • indexExp v.2) (monomial (indexExp u.2) 1 * A u.1 v.1)

def Fits (p : ℕ) (w : ι → ℕ) (A : Matrix ι ι (MvPolynomial σ R)) : Prop :=
  ∀ i j, A i j ≠ 0 → (A i j).totalDegree + w i ≤ p * w j

omit [DecidableEq σ] in
theorem Fits.box {w : ι → ℕ} {A : Matrix ι ι (MvPolynomial σ R)} (h : Fits p w A)
    (i j : ι) (a : Box σ (w i)) (d : σ →₀ ℕ)
    (hd : d ∈ (monomial (indexExp a) 1 * A i j).support) (k : σ) : d k ≤ p*w j := by
  have hn : A i j ≠ 0 := by intro hz; simp [hz] at hd
  rw [mem_support_iff,coeff_monomial_mul'] at hd
  split_ifs at hd with hd'
  · rw [one_mul,← mem_support_iff] at hd
    have hh := (le_degreeOf_of_mem_support k hd).trans (degreeOf_le_totalDegree _ k)
    change d k - (a k).val ≤ _ at hh
    have h' := h i j hn
    have hk := (a k).isLt
    omega
  · exact (hd rfl).elim

variable [Fintype ι] [DecidableEq ι]

noncomputable def iteratePoly (p : ℕ) (A : Matrix ι ι (MvPolynomial σ R)) :
    ℕ → Matrix ι ι (MvPolynomial σ R)
  | 0 => 1
  | n+1 => A * (iteratePoly p A n).map (expand p)

omit [Fintype σ] in
theorem Fits.iterate {w : ι → ℕ} {A : Matrix ι ι (MvPolynomial σ R)} (h : Fits p w A)
    (n : ℕ) : Fits (p^n) w (iteratePoly p A n) := by
  induction n with
  | zero =>
    intro i j hne
    by_cases he : i = j
    · subst j; simp [iteratePoly]
    · simp [iteratePoly,he] at hne
  | succ n ih =>
    intro i j hne
    rw [iteratePoly,Matrix.mul_apply] at hne ⊢
    have hk (k : ι) (hk : A i k * expand p (iteratePoly p A n k j) ≠ 0) :
        (A i k * expand p (iteratePoly p A n k j)).totalDegree + w i ≤ p^(n+1) * w j := by
      have h1 := h i k (left_ne_zero_of_mul hk)
      have h2 := ih k j (fun e => right_ne_zero_of_mul hk (by rw [e,map_zero]))
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_expand, pow_succ',mul_assoc]
      have h3 := Nat.mul_le_mul_left p h2
      rw [mul_add, mul_comm p (iteratePoly _ _ _ _ _).totalDegree] at h3
      omega
    obtain ⟨k,_,h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hl : w i ≤ p^(n+1) * w j := (Nat.le_add_left _ _).trans (hk k h0)
    refine (Nat.add_le_add_right (totalDegree_finsetSum_le ?_) _).trans
      (Nat.sub_add_cancel hl).le
    intro l _
    by_cases hz : A i l * expand p (iteratePoly p A n l j) = 0
    · simp [Matrix.map_apply,hz]
    · exact Nat.le_sub_of_add_le (hk l hz)

theorem lifted_pow {w : ι → ℕ} {A : Matrix ι ι (MvPolynomial σ R)} (hp : 0 < p)
    (h : Fits p w A) (n : ℕ) : lifted p w A ^ n = lifted (p^n) w (iteratePoly p A n) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,iteratePoly]
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases he : i = j
    · subst j
      simp [lifted,Matrix.one_apply,coeff_monomial,indexExp_inj.eq_iff]
    · simp [lifted,Matrix.one_apply,he]
  | succ n ih =>
    rw [pow_succ',ih,iteratePoly,pow_succ']
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.mul_apply,Fintype.sum_sigma,lifted,Matrix.of_apply,Matrix.map_apply,
      Finset.mul_sum,coeff_sum,mul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc,expansion_coeff hp _ _ (h.box i k a)]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι R K W : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
  [Field K] [Fintype K] [DecidableEq K] [CommRing W] [IsDomain W] {B p q : ℕ}

theorem unit_moment (t : K →* W) (ht : Function.Injective t) (n : ℕ) :
    (∑ x : Kˣ, t x ^ n) = if Fintype.card K - 1 ∣ n then (↑(Fintype.card Kˣ) : W) else 0 := by
  classical
  let φ : Kˣ →* W :=
    { toFun := fun x => t x ^ n
      map_one' := by simp
      map_mul' := by simp [mul_pow] }
  have he : φ = 1 ↔ Fintype.card K - 1 ∣ n := by
    rw [← FiniteField.forall_pow_eq_one_iff,DFunLike.ext_iff]
    refine forall_congr' fun x => ?_
    change t (x : K) ^ n = 1 ↔ x ^ n = 1
    rw [← map_pow,← map_one t,ht.eq_iff,← Units.val_pow_eq_pow_val,← Units.val_one,Units.val_inj]
  change (∑ x, φ x) = _
  simp only [sum_hom_units,he]
  split <;> simp

theorem moment_monomial (f : R →+* W) (t : K →* W) (ht : Function.Injective t)
    (d : σ →₀ ℕ) (r : R) (hd : ∀ i, d i ≤ (Fintype.card K - 1)*B) :
    (∑ x : σ → Kˣ, eval₂Hom f (fun i => t (x i)) (monomial d r)) =
      (↑(Fintype.card Kˣ) : W)^Fintype.card σ *
        f (∑ a : Box σ B, coeff ((Fintype.card K - 1) • indexExp a) (monomial d r)) := by
  classical
  simp only [eval₂Hom_monomial,Finsupp.prod_fintype _ (fun i n => t ((_ : σ → Kˣ) i) ^ n) (fun _ => pow_zero _),← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : σ) (x : Kˣ) => t x ^ d i)]
  simp only [unit_moment t ht,Finset.prod_ite_zero,Finset.mem_univ,forall_const,Finset.prod_const,
    Finset.card_univ]
  have hp : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  split_ifs with h
  · choose g hg using h
    let m := Finsupp.equivFunOnFinite.symm g
    have hm : (Fintype.card K - 1) • m = d := Finsupp.ext fun i => (hg i).symm
    obtain ⟨a,ha⟩ := in_box hp m (by rw [hm]; exact hd)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [ha,hm,coeff_monomial,if_pos rfl,mul_comm]
    · intro b _ hb
      rw [coeff_monomial,if_neg]
      intro he
      apply hb
      apply indexExp_inj
      rw [ha]
      exact (nsmul_right_inj hp.ne').mp (he.symm.trans hm.symm)
  · rw [mul_zero,Finset.sum_eq_zero,map_zero,mul_zero]
    intro a _
    rw [coeff_monomial,if_neg]
    intro he
    apply h
    intro i
    exact ⟨indexExp a i,DFunLike.congr_fun he i⟩

theorem moment_poly (f : R →+* W) (t : K →* W) (ht : Function.Injective t)
    (P : MvPolynomial σ R) (hd : P.totalDegree ≤ (Fintype.card K - 1)*B) :
    (∑ x : σ → Kˣ, eval₂Hom f (fun i => t (x i)) P) =
      (↑(Fintype.card Kˣ) : W)^Fintype.card σ *
        f (∑ a : Box σ B, coeff ((Fintype.card K - 1) • indexExp a) P) := by
  rw [P.as_sum]
  simp only [map_sum,coeff_sum,Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Box σ B))]
  refine Finset.sum_congr rfl fun d hd' => ?_
  simpa only [map_sum,Finset.mul_sum] using moment_monomial (B := B) f t ht d (coeff d P)
    (fun i => (le_degreeOf_of_mem_support i hd').trans ((degreeOf_le_totalDegree _ i).trans hd))

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mean_trace (f : R →+* W) (t : K →* W) (ht : Function.Injective t)
    {w : ι → ℕ} {A : Matrix ι ι (MvPolynomial σ R)} (h : Fits (Fintype.card K) w A) :
    (∑ x : σ → Kˣ, eval₂Hom f (fun i => t (x i)) A.trace) =
      (↑(Fintype.card Kˣ) : W)^Fintype.card σ * f (lifted (Fintype.card K) w A).trace := by
  have hc : Fintype.card K = Fintype.card K - 1 + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,Fintype.sum_sigma,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (A i i).totalDegree ≤ (Fintype.card K - 1)*w i := by
    by_cases ha : A i i = 0
    · simp [ha]
    · have hi := h i i ha
      conv_rhs at hi => lhs; rw [hc]
      rw [add_mul,one_mul] at hi
      omega
  rw [moment_poly f t ht _ hd,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [lifted,Matrix.of_apply]
  rw [show Fintype.card K • indexExp a = (Fintype.card K - 1 + 1) • indexExp a from congrArg (· • indexExp a) hc]
  rw [add_smul,one_smul,add_comm _ (indexExp a),coeff_monomial_mul,one_mul]

omit [Fintype σ] [DecidableEq σ] in
theorem iterate_eval {S : Type} [CommRing S] (p : ℕ) (A : Matrix ι ι (MvPolynomial σ R))
    (f : R →+* S) (n : ℕ) (x : σ → S) :
    (eval₂Hom f x).mapMatrix (iteratePoly p A n) =
      walk (fun y : σ → S => y^p) (fun y => (eval₂Hom f y).mapMatrix A) n x := by
  induction n generalizing x with
  | zero => simp [iteratePoly,walk]
  | succ n ih =>
    rw [iteratePoly,map_mul,walk,← ih]
    congr 1
    ext i j
    exact eval₂_expand _ _ _ _

theorem mean_power (f : R →+* W) (t : K →* W) (ht : Function.Injective t)
    {w : ι → ℕ} {A : Matrix ι ι (MvPolynomial σ R)} (hp : 0 < p) (h : Fits p w A)
    (n : ℕ) (hc : Fintype.card K = p^n) :
    (∑ x : σ → Kˣ, eval₂Hom f (fun i => t (x i)) (iteratePoly p A n).trace) =
      (↑(Fintype.card Kˣ) : W)^Fintype.card σ * f ((lifted p w A)^n).trace := by
  rw [lifted_pow hp h]
  have hi := h.iterate n
  rw [← hc] at hi ⊢
  exact mean_trace f t ht hi

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ : Type} {D p N : ℕ}

theorem frob_defect (p : ℕ) [Fact p.Prime] (F : MvPolynomial σ ℤ) :
    C (p : ℤ) ∣ expand p F - F ^ p := by
  rw [C_dvd_iff_zmod,map_sub,map_expand,map_pow,expand_zmod,sub_self]

theorem defect_degree (p : ℕ) {F : MvPolynomial σ ℤ} (h : F.totalDegree ≤ D) :
    (expand p F - F ^ p).totalDegree ≤ p*D := by
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_expand,mul_comm _ p]
  exact max_le (Nat.mul_le_mul_left _ h) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h))

def weight (D : ℕ) {N : ℕ} (i : Fin N) := (i.val+1)*D

theorem fit_T {F : MvPolynomial σ ℤ} (h : F.totalDegree ≤ D) (hp : 2 ≤ p) (N : ℕ) :
    Fits p (weight D) (transT N p F (expand p F)) := by
  intro i j hne
  simp only [transT,Matrix.of_apply,stepT,weight] at *
  have hj : i.val/p ≤ j.val := by
    by_contra! he
    simp [Nat.choose_eq_zero_of_lt he] at hne
  have h1 : (F^(p-1-i.val%p) * (↑(j.val.choose (i.val/p)) : MvPolynomial σ ℤ)).totalDegree ≤
      (p-1-i.val%p)*D := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h)
  have h2 := (totalDegree_pow (expand p F-F^p) (j.val-i.val/p)).trans
    (Nat.mul_le_mul_left _ (defect_degree p h))
  apply (Nat.add_le_add_right ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)) _).trans
  rw [← mul_assoc, ← add_mul, ← add_mul, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have hm := Nat.mod_add_div i.val p
  have hl := Nat.mod_lt i.val (by omega : 0 < p)
  have h3 := Nat.mul_le_mul_left p hj
  rw [Nat.sub_mul, mul_comm (i.val/p) p, mul_comm j.val p,mul_add,mul_one]
  omega

theorem fit_U {F : MvPolynomial σ ℤ} (h : F.totalDegree ≤ D) (hp : 2 ≤ p) (N : ℕ) :
    Fits p (weight D) (transU N p F (expand p F)) := by
  intro i j hne
  simp only [transU,Matrix.of_apply,stepU,weight] at *
  split_ifs at hne ⊢ with hi
  · have hj : i.val/p ≤ j.val := by
      by_contra! he
      simp [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ he)] at hne
    rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
    apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
    rw [totalDegree_C,zero_add]
    have h2 := (totalDegree_pow (expand p F-F^p) (j.val-i.val/p)).trans
      (Nat.mul_le_mul_left _ (defect_degree p h))
    apply (Nat.add_le_add_right h2 _).trans
    rw [← mul_assoc, ← add_mul, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hm := Nat.mod_add_div i.val p
    have hl := Nat.mod_lt i.val (by omega : 0 < p)
    have h3 := Nat.mul_le_mul_left p hj
    rw [Nat.sub_mul, mul_comm (i.val/p) p, mul_comm j.val p,mul_add,mul_one]
    omega
  · exact (hne rfl).elim

def Weighted (p : ℕ) {ι : Type} (k : ι → ℕ) (A : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (p : ℤ) ^ (k j - k i / p) ∣ A i j

abbrev Slots (σ : Type) (N D : ℕ) := Σ i : Fin N, Box σ (weight D i)

def level (x : Slots σ N D) := x.1.val

variable [Fintype σ] [Fact p.Prime]

theorem weighted_T (N D : ℕ) (F : MvPolynomial σ ℤ) :
    Weighted p level (lifted p (weight D) (transT N p F (expand p F))) := by
  intro i j
  apply (C_dvd_iff_dvd_coeff _ _).mp
  rw [map_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (frob_defect p F) _) _) _

theorem weighted_U (N D : ℕ) (F : MvPolynomial σ ℤ) :
    Weighted p level (lifted p (weight D) (transU N p F (expand p F))) := by
  intro i j
  simp only [lifted,transU,Matrix.of_apply,stepU]
  split_ifs
  · apply (C_dvd_iff_dvd_coeff _ _).mp
    rw [map_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (frob_defect p F) _) _) _
  · simp

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} {p M N n : ℕ} [Fact p.Prime]

theorem iter_pow {R : Type} [Monoid R] (p n : ℕ) (x : R) :
    (fun z : R => z^p)^[n] x = x^(p^n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply,ih,← pow_mul,pow_succ']

theorem eval_transfer {S : Type} [CommRing S] (f : ℤ →+* S)
    (F : MvPolynomial σ ℤ) (hN : M+M+M+M ≤ N) (hp : f (p : ℤ)^M = 0)
    (x : σ → S) (hx : x^(p^n) = x) (hn : 0 < n) (c : Prop) [Decidable c]
    (h1 : c → IsUnit (eval₂Hom f x F)) (h0 : ¬c → (eval₂Hom f x F)^M = 0) :
    eval₂Hom f x (iteratePoly p (transT N p F (expand p F)) n).trace -
    eval₂Hom f x (iteratePoly p (transU N p F (expand p F)) n).trace =
      if c then 1 else 0 := by
  let a := fun y : σ → S => eval₂Hom f y F
  have he (y : σ → S) : (a (y^p) - a y^p)^M = 0 := by
    obtain ⟨G,hG⟩ := frob_defect p F
    have h := congrArg (eval₂Hom f y) hG
    rw [map_sub,map_pow,map_mul,eval₂Hom_C] at h
    rw [show eval₂Hom f y (expand p F) = a (y^p) from eval₂_expand _ _ _ _] at h
    change a (y^p) - a y^p = _ at h
    rw [h,mul_pow,hp,zero_mul]
  have hu (y : σ → S) (hy : IsUnit (a y)) : IsUnit (a (y^p)) := by
    have h : IsNilpotent (a (y^p)-a y^p) := ⟨M,he y⟩
    simpa using h.isUnit_add_left_of_commute (hy.pow p) (Commute.all _ _)
  have ht := local_trace (Fact.out : p.Prime).two_le hN (fun y : σ → S => y^p) a
    he hu n hn x ((iter_pow p n x).trans hx) c h1 h0
  have hm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ)) :
      eval₂Hom f x (iteratePoly p A n).trace =
      (walk (fun y : σ → S => y^p) (fun y => (eval₂Hom f y).mapMatrix A) n x).trace := by
    rw [← iterate_eval]
    simp [Matrix.trace]
  have hT : (fun y => (eval₂Hom f y).mapMatrix (transT N p F (expand p F))) =
      fun y => transT N p (a y) (a (y^p)) := by
    funext y
    ext i j
    simp [transT,stepT,a]
  have hU : (fun y => (eval₂Hom f y).mapMatrix (transU N p F (expand p F))) =
      fun y => transU N p (a y) (a (y^p)) := by
    funext y
    ext i j
    by_cases h : p ∣ i.val+1 <;> simp [transU,stepU,a,h]
  rw [hm,hm,hT,hU]
  exact ht

variable [Field K] [CharP K p] [PerfectRing K p]

theorem witt_dvd (x : WittVector p K) (hx : WittVector.constantCoeff x = 0) :
    (p : WittVector p K) ∣ x := by
  by_cases hz : x = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨m,b,hb,rfl⟩ := WittVector.exists_eq_pow_p_mul x hz
  cases m with
  | zero => rw [pow_zero,one_mul] at hx; exact (hb hx).elim
  | succ m => rw [pow_succ',mul_assoc]; exact dvd_mul_right _ _

theorem witt_int (K : Type) [Field K] [CharP K p] [PerfectRing K p] (z : ℤ)
    (h : (p : WittVector p K)^M ∣ (z : WittVector p K)) : (p : ℤ)^M ∣ z := by
  induction M generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨b,hb⟩ := h
    have hz := congrArg WittVector.constantCoeff hb
    rw [map_intCast,map_mul,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,zero_mul] at hz
    obtain ⟨t,rfl⟩ := (CharP.intCast_eq_zero_iff K p z).mp hz
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc] at hb
    exact mul_dvd_mul_left _ (ih t ⟨b,mul_left_cancel₀ (WittVector.p_nonzero p K) hb⟩)

noncomputable def polyAt (F : MvPolynomial σ ℤ) (x : σ → K) :=
  eval₂Hom (Int.castRingHom K) x F

abbrev TorusPoints (K : Type) [Field K] (F : MvPolynomial σ ℤ) :=
  {x : σ → Kˣ // polyAt F (fun i => (x i : K)) ≠ 0}

theorem witt_trace (F : MvPolynomial σ ℤ) (hN : M+M+M+M ≤ N)
    (x : σ → Kˣ) (hx : ∀ i, (x i : K)^(p^n) = x i) (hn : 0 < n)
    [Decidable (polyAt F (fun i => (x i : K)) ≠ 0)] :
    let W := WittVector p K
    let y := fun i => WittVector.teichmuller p (x i : K)
    let ev := eval₂Hom (Int.castRingHom W) y
    (p : W)^M ∣ ev (iteratePoly p (transT N p F (expand p F)) n).trace -
      ev (iteratePoly p (transU N p F (expand p F)) n).trace -
        (if polyAt F (fun i => (x i : K)) ≠ 0 then 1 else 0) := by
  intro W y ev
  let I := Ideal.span ({(p : W)^M} : Set W)
  let π := Ideal.Quotient.mk I
  have hw : WittVector.constantCoeff (ev F) = polyAt F (fun i => (x i : K)) := by
    unfold ev y polyAt
    rw [map_eval₂Hom]
    simp only [WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero]
    rw [show (WittVector.constantCoeff : W →+* K).comp (Int.castRingHom W) = Int.castRingHom K from Subsingleton.elim _ _]
  have hp : (π.comp (Int.castRingHom W)) (p : ℤ)^M = 0 := by
    change π ((↑(p : ℤ)) : W)^M = 0
    rw [Int.cast_natCast,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hy : (fun i => π (y i))^(p^n) = (fun i => π (y i)) := by
    funext i
    rw [Pi.pow_apply,← map_pow]
    simp only [y,← map_pow,hx]
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  rw [map_sub,apply_ite π,map_one,map_zero]
  unfold ev
  rw [map_eval₂Hom,map_eval₂Hom]
  apply eval_transfer _ _ hN hp _ hy hn
  · intro hc
    rw [← map_eval₂Hom]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero (ev F) (fun h => hc (hw.symm.trans h))).map π
  · intro hc
    rw [← map_eval₂Hom,← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact pow_dvd_pow_of_dvd (witt_dvd _ (hw.trans (not_ne_iff.mp hc))) _

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ K : Type} [Fintype σ] [DecidableEq σ] {p M N n D : ℕ} [Fact p.Prime]

theorem torus_approx (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ D) (hN : M+M+M+M ≤ N)
    (hn : 0 < n) (hc : Fintype.card K = p^n) :
    (p : ℤ)^M ∣ ((p:ℤ)^n-1)^Fintype.card σ *
      (((lifted p (weight D) (transT N p F (expand p F)))^n).trace -
       ((lifted p (weight D) (transU N p F (expand p F)))^n).trace) -
        (Nat.card (TorusPoints K F) : ℤ) := by
  classical
  let W := WittVector p K
  let t := WittVector.teichmuller p (R := K)
  have ht : Function.Injective t := by
    intro x y h
    simpa [t] using congrArg (fun v : W => v.coeff 0) h
  have hp := (Fact.out : p.Prime).two_le
  have hT := mean_power (Int.castRingHom W) t ht (by omega : 0 < p) (fit_T hF hp N) n hc
  have hU := mean_power (Int.castRingHom W) t ht (by omega : 0 < p) (fit_U hF hp N) n hc
  have hu : (Fintype.card Kˣ : W) = (p : W)^n - 1 := by
    rw [Fintype.card_units,Nat.cast_sub (Fintype.card_pos),hc,Nat.cast_pow,Nat.cast_one]
  apply witt_int K
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one,← hu,mul_sub]
  simp only [Int.coe_castRingHom] at hT hU
  rw [← hT,← hU]
  have hcount : (Nat.card (TorusPoints K F) : W) =
      ∑ x : σ → Kˣ, if polyAt F (fun i => (x i : K)) ≠ 0 then (1 : W) else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
    simp
  rw [hcount,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro x _
  exact witt_trace F hN x (fun i => by rw [← hc,FiniteField.pow_card]) hn

end DeterminantZeta

namespace DeterminantZeta

variable {σ ι : Type} {p D N h B E : ℕ}

def Decay (p h B : ℕ) (P : Polynomial ℤ) : Prop :=
  P.coeff 0 = 1 ∧ ∀ n, (p : ℤ)^(h*(n-B)) ∣ P.coeff n

theorem Decay.mul {P Q : Polynomial ℤ} (hp : Decay p h B P) (hq : Decay p h E Q) :
    Decay p h (B+E) (P*Q) := by
  constructor
  · rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero, hp.1,hq.1,one_mul]
  · intro n
    rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum fun ⟨i,j⟩ hij => ?_
    have he : i+j = n := by simpa using hij
    have h1 := mul_dvd_mul (hp.2 i) (hq.2 j)
    rw [← pow_add,← mul_add] at h1
    exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ (by omega : n-(B+E) ≤ i-B+(j-E)))) h1

theorem dvd_det_of_weights [DecidableEq ι] [Fintype ι] (hp : 2 ≤ p) (k : ι → ℕ)
    (A : Matrix ι ι ℤ) (hw : Weighted p k A) (b : ℕ)
    (hb : b+b ≤ ∑ i, k i) : (p : ℤ)^b ∣ A.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro e _
  have hd : (p : ℤ)^b ∣ ∏ i, A (e i) i := by
    have h1 : ∑ i, k i ≤ (∑ i, (k i - k (e i)/p)) + ∑ i, k (e i)/p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by omega
    have h2 : (∑ i, k (e i)/p) + (∑ i, k (e i)/p) ≤ ∑ i, k i := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum (fun i _ => div_step hp (k (e i)))).trans_eq (Equiv.sum_comp e k)
    refine dvd_trans (pow_dvd_pow (p : ℤ)
      (show b ≤ ∑ i, (k i - k (e i)/p) by omega)) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hw (e i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h'|h'
  · rwa [h',one_smul]
  · rwa [h',Units.neg_smul,one_smul,dvd_neg]

def budget (s D h : ℕ) := 2*h * (2*h*D+1)^s

variable [Fintype σ] [DecidableEq σ]

theorem slot_count (S : Finset (Slots σ N D)) (h : ℕ) :
    2*(h*(S.card-budget (Fintype.card σ) D h)) ≤ ∑ i : S, level i.val := by
  classical
  let low := {i : S // level i.val < 2*h}
  let f : low → Slots σ (2*h) D := fun i => ⟨⟨i.val.val.1.val,i.property⟩,i.val.val.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨⟨i,hi⟩,a⟩,ha⟩,hl⟩ ⟨⟨⟨⟨j,hj⟩,b⟩,hb⟩,hm⟩ e
    have he : i = j := congrArg (fun z => z.1.val) e
    subst j
    have : a = b := eq_of_heq (Sigma.mk.inj e).2
    subst b
    rfl
  have hc : Fintype.card low ≤ budget (Fintype.card σ) D h := by
    refine (Fintype.card_le_of_injective f hf).trans ?_
    unfold Slots budget
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin (2*h), (2*h*D+1)^Fintype.card σ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fintype.card_fun,Fintype.card_fin]
        exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ i.isLt)) _
      _ = _ := by simp
  let T := Finset.univ.filter (fun i : S => 2*h ≤ level i.val)
  have hb : S.card - budget (Fintype.card σ) D h ≤ T.card := by
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : S => 2*h ≤ level i.val)
    simp only [not_le,Finset.card_univ,Fintype.card_coe] at he
    unfold low at hc
    rw [Fintype.card_subtype] at hc
    unfold T
    omega
  rw [← mul_assoc,mul_comm]
  calc
    _ ≤ T.card * (2*h) := Nat.mul_le_mul_right _ hb
    _ = ∑ _i ∈ T, 2*h := by simp
    _ ≤ ∑ i ∈ T, level i.val := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem weighted_decay (hp : 2 ≤ p) (A : Matrix (Slots σ N D) (Slots σ N D) ℤ)
    (hw : Weighted p level A) (h : ℕ) :
    Decay p h (budget (Fintype.card σ) D h) A.charpolyRev := by
  classical
  constructor
  · rw [Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  · intro n
    have he : A.charpolyRev = (1 + (Polynomial.X : Polynomial ℤ) • (-A).map Polynomial.C).det := by
      rw [Matrix.charpolyRev,Matrix.map_neg Polynomial.C (map_neg _) A,smul_neg,sub_eq_add_neg]
    rw [he,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    apply Finset.dvd_sum
    intro S hS
    rw [← (Finset.mem_powersetCard.mp hS).2]
    apply dvd_det_of_weights hp (fun i : S => level i.val)
    · intro i j
      exact dvd_neg.mpr (hw _ _)
    · rw [← two_mul]
      exact slot_count S h

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

noncomputable def shiftPoly : Polynomial ℤ →+* Polynomial (PowerSeries ℤ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp C) (Polynomial.X + Polynomial.C X)

theorem shift_C (a : ℤ) : shiftPoly (Polynomial.C a) = Polynomial.C (C a) :=
  Polynomial.eval₂_C _ _

theorem shift_X : shiftPoly Polynomial.X = Polynomial.X + Polynomial.C X :=
  Polynomial.eval₂_X _ _

theorem shift_one (P : Polynomial ℤ) :
    (shiftPoly P).coeff 0 = (P : PowerSeries ℤ) ∧
    (shiftPoly P).coeff 1 = derivative ℤ (P : PowerSeries ℤ) := by
  induction P using Polynomial.induction_on with
  | C a => rw [shift_C,Polynomial.coe_C,derivative_C]; simp only [Polynomial.coeff_C, if_true, one_ne_zero, if_false]; simp
  | add P Q hp hq => simp [hp.1,hp.2,hq.1,hq.2]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,shift_X,mul_add,Polynomial.coe_mul,Polynomial.coe_X]
    constructor
    · rw [Polynomial.coeff_add,Polynomial.coeff_mul_C,ih.1]
      simp
    · rw [Polynomial.coeff_add,Polynomial.coeff_mul_C,show 1 = 0+1 from rfl,
        Polynomial.coeff_mul_X,ih.1,ih.2,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul]
      ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def resolvent (A : Matrix ι ι ℤ) : Matrix ι ι (PowerSeries ℤ) :=
  Matrix.of fun i j => mk (fun n => (A^(n+1)) i j)

theorem resolvent_spec (A : Matrix ι ι ℤ) :
    (1 - (X : PowerSeries ℤ) • A.map C) * resolvent A = A.map C := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  ext i j n
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,Matrix.map_apply]
  cases n with
  | zero => simp [resolvent]
  | succ n =>
    rw [coeff_succ_X_mul,Matrix.mul_apply,map_sum]
    simp only [resolvent,Matrix.of_apply,coeff_mk,Matrix.map_apply,coeff_C_mul,coeff_C,
      Nat.succ_ne_zero,if_false]
    rw [pow_succ' A (n+1),Matrix.mul_apply,sub_self]

theorem resolvent_trace (A : Matrix ι ι ℤ) :
    (resolvent A).trace = mk (fun n => (A^(n+1)).trace) := by
  ext n
  simp [resolvent,Matrix.trace]

theorem shift_det (A : Matrix ι ι ℤ) :
    shiftPoly A.charpolyRev =
      Polynomial.C (A.charpolyRev : PowerSeries ℤ) * (resolvent A).charpolyRev := by
  let j : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  let V := 1 - (X : PowerSeries ℤ) • A.map C
  have hv : (A.charpolyRev : PowerSeries ℤ) = V.det := by
    change j A.charpolyRev = _
    rw [Matrix.charpolyRev,RingHom.map_det,map_sub,map_one]
    congr 2
    apply Matrix.ext; intro i k
    change j (Polynomial.X * Polynomial.C (A i k)) = X * C (A i k)
    rw [map_mul]
    exact congrArg₂ (· * ·) Polynomial.coe_X (Polynomial.coe_C _)
  rw [hv, Matrix.charpolyRev, RingHom.map_det, map_sub,map_one,
    Matrix.charpolyRev, RingHom.map_det, ← Matrix.det_mul, Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_smul]
  have hv' : Polynomial.C.mapMatrix V * (resolvent A).map Polynomial.C =
      Polynomial.C.mapMatrix (A.map C) := by
    rw [← resolvent_spec A]
    exact (map_mul Polynomial.C.mapMatrix V (resolvent A)).symm
  rw [hv']
  congr 1
  unfold V
  rw [map_sub,map_one]
  apply Matrix.ext; intro i k
  simp only [Matrix.sub_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
    Matrix.smul_apply,smul_eq_mul,map_mul,shift_X,shift_C]
  ring

theorem det_log (A : Matrix ι ι ℤ) :
    derivative ℤ (A.charpolyRev : PowerSeries ℤ) =
      -(A.charpolyRev : PowerSeries ℤ) * mk (fun n => (A^(n+1)).trace) := by
  rw [← (shift_one _).2,shift_det,Polynomial.coeff_C_mul,
    Matrix.coeff_charpolyRev_eq_neg_trace,resolvent_trace]
  ring

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

variable {σ ι τ : Type} {p D N h B E : ℕ}

def SpectrumData (p h B : ℕ) (f : PowerSeries ℤ) : Prop :=
  ∃ P : Polynomial ℤ, Decay p h B P ∧ derivative ℤ (P : PowerSeries ℤ) = -(P : PowerSeries ℤ) * f

theorem SpectrumData.add {f g : PowerSeries ℤ} (hf : SpectrumData p h B f)
    (hg : SpectrumData p h E g) : SpectrumData p h (B+E) (f+g) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  refine ⟨P*Q,hP.mul hQ,?_⟩
  rw [Polynomial.coe_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,eP,eQ]
  ring

def PairData (p h B : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ a b : PowerSeries ℤ, SpectrumData p h B a ∧ SpectrumData p h B b ∧
    ∀ n, coeff n b - coeff n a = f (n+1)

theorem PairData.sub {f g : ℕ → ℤ} (hf : PairData p h B f) (hg : PairData p h B g) :
    PairData p h (B+B) (fun n => f n - g n) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,he'⟩ := hg
  refine ⟨a+d,b+c,ha.add hd,hb.add hc,?_⟩
  intro n
  dsimp only
  rw [map_add,map_add,← he,← he']
  ring

theorem weighted_scale (k : ι → ℕ) (A : Matrix ι ι ℤ) (hw : Weighted p k A) :
    Weighted p k ((p:ℤ) • A) := by
  intro i j
  exact dvd_mul_of_dvd_right (hw i j) _

variable [Fintype σ] [DecidableEq σ]

theorem pair_matrix (hp : 2 ≤ p)
    (A : Matrix (Slots σ (N+1) D) (Slots σ (N+1) D) ℤ)
    (B : Matrix (Slots σ N D) (Slots σ N D) ℤ)
    (ha : Weighted p level A) (hb : Weighted p level B) (s h : ℕ) :
    PairData p h (2^s * budget (Fintype.card σ) D h)
      (fun n => ((p:ℤ)^n-1)^s * ((A^n).trace - (B^n).trace)) := by
  induction s generalizing A B with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨_,_,⟨_,weighted_decay hp B hb _,det_log B⟩,
      ⟨_,weighted_decay hp A ha _,det_log A⟩,fun n => by simp⟩
  | succ s ih =>
    have h1 := ih _ _ (weighted_scale _ _ ha) (weighted_scale _ _ hb)
    have h2 := h1.sub (ih A B ha hb)
    rw [pow_succ',mul_assoc,two_mul]
    convert h2 using 1
    funext n
    rw [smul_pow,smul_pow,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,pow_succ]
    ring

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

variable {p h B E : ℕ}

theorem cancel_integer (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) (k : ℕ) :
    ∃ m ≥ k, ∀ z : ℤ, (p : ℤ)^m ∣ z*n → (p : ℤ)^k ∣ z := by
  have hf : FiniteMultiplicity (p:ℤ) n := Int.finiteMultiplicity_iff.mpr
    ⟨by simpa using hp.ne_one,hn⟩
  obtain ⟨c,hc,hnc⟩ := hf.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity (p:ℤ) n+k,Nat.le_add_left _ _,?_⟩
  intro z hz
  conv at hz => rhs; rw [hc]
  rw [mul_left_comm,pow_add,mul_dvd_mul_iff_left
    (pow_ne_zero _ (Nat.prime_iff_prime_int.mp hp).ne_zero)] at hz
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right k hnc hz

theorem precision (hp : p.Prime) (n k : ℕ) :
    ∃ m ≥ k, ∀ u v a b : PowerSeries ℤ, constantCoeff u = constantCoeff v →
      derivative ℤ u = u * a → derivative ℤ v = v * b →
      (∀ j, (p:ℤ)^m ∣ coeff j a - coeff j b) →
      ∀ i ≤ n, (p:ℤ)^k ∣ coeff i u - coeff i v := by
  induction n generalizing k with
  | zero =>
    refine ⟨k,le_rfl,?_⟩
    intro u v a b hc _ _ _ i hi
    rw [Nat.eq_zero_of_le_zero hi,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,hc,sub_self]
    exact dvd_zero _
  | succ n ih =>
    obtain ⟨l,hl,hcancel⟩ := cancel_integer hp ((n:ℤ)+1) (by positivity) k
    obtain ⟨m,hm,hprec⟩ := ih l
    refine ⟨m,hl.trans hm,?_⟩
    intro u v a b hc hu hv he i hi
    have h := hprec u v a b hc hu hv he
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · apply hcancel
      rw [sub_mul,← coeff_derivative,← coeff_derivative,hu,hv,coeff_mul,coeff_mul,
        ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro ij hij
      have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have h1 := dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) hm).trans (he ij.2)) (coeff ij.1 u)
      have h2 := dvd_mul_of_dvd_left (h ij.1 (by omega)) (coeff ij.2 b)
      convert dvd_add h1 h2 using 1
      ring
    · exact (pow_dvd_pow _ hl).trans (h _ (by omega))

def Approx (p h B : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ f : ℕ → ℤ, PairData p h B f ∧
    ∀ n, 0 < n → (p:ℤ)^m ∣ f n - T n

def IntegralZ (T : ℕ → ℕ) (Z : PowerSeries ℤ) : Prop :=
  constantCoeff Z = 1 ∧ derivative ℤ Z = Z * mk (fun n => (T (n+1) : ℤ))

theorem Approx.jet {T : ℕ → ℕ} {Z : PowerSeries ℤ} (hp : p.Prime) (hc : IntegralZ T Z)
    (ha : Approx p h B T) (n : ℕ) :
    ∃ Q : Polynomial ℤ, Decay p h B Q ∧
      ∀ i ≤ n, (p:ℤ)^(h*(i-B)) ∣ coeff i ((Q : PowerSeries ℤ) * Z) := by
  obtain ⟨m,_,hm⟩ := precision hp n (h*n)
  obtain ⟨f,⟨a,b,⟨P,hP,ep⟩,⟨Q,hQ,eq⟩,he⟩,hd⟩ := ha m
  let g := mk (fun n => (T (n+1) : ℤ))
  have hu : derivative ℤ (P : PowerSeries ℤ) = (P : PowerSeries ℤ) * -a := by rw [ep]; ring
  have hv : derivative ℤ ((Q : PowerSeries ℤ) * Z) = (Q : PowerSeries ℤ) * Z * (g-b) := by
    rw [Derivation.leibniz,eq,hc.2,smul_eq_mul,smul_eq_mul]
    unfold g
    ring
  have h0 : constantCoeff (P : PowerSeries ℤ) = constantCoeff ((Q : PowerSeries ℤ)*Z) := by
    rw [map_mul,Polynomial.constantCoeff_coe,Polynomial.constantCoeff_coe,hc.1,hP.1,hQ.1,mul_one]
  have hdiff (i) : (p:ℤ)^m ∣ coeff i (-a) - coeff i (g-b) := by
    rw [map_neg,map_sub,show coeff i g = _ from coeff_mk _ _]
    have hi := hd (i+1) (Nat.succ_pos _)
    rw [← he] at hi
    convert hi using 1
    ring
  refine ⟨Q,hQ,fun i hi => ?_⟩
  have h1 := (pow_dvd_pow (p:ℤ) (Nat.mul_le_mul_left h
    (show i-B ≤ n by omega))).trans (hm _ _ _ _ h0 hu hv hdiff i hi)
  rw [Polynomial.coeff_coe] at h1
  exact (dvd_sub_right (hP.2 i)).mp h1

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

variable {R : Type} [CommRing R] {p h n B s : ℕ}

def hankel (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => a (i.val+j.val+1)

noncomputable def triangular (Q : Polynomial ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val ≤ j.val then Q.coeff (j.val-i.val) else 0

theorem tri_det {Q : Polynomial ℤ} (hQ : Q.coeff 0 = 1) (n : ℕ) :
    (triangular Q n).det = 1 := by
  have ht : (triangular Q n).IsUpperTriangular := by
    intro i j hij
    exact if_neg (not_le_of_gt (show j.val < i.val from hij))
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [triangular,hQ]

theorem tri_entry (Z : PowerSeries ℤ) (Q : Polynomial ℤ) (i j : Fin n) :
    (hankel (fun k => coeff k Z) n * triangular Q n) i j =
      coeff (i.val+j.val+1) ((Q : PowerSeries ℤ) * Z) -
        ∑ k ∈ Finset.range (i.val+1), coeff k Z * Q.coeff (i.val+j.val+1-k) := by
  rw [mul_comm (Q : PowerSeries ℤ),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  rw [show (i.val+j.val+1).succ = i.val+1+(j.val+1) by omega,Finset.sum_range_add,
    add_sub_cancel_left,Matrix.mul_apply,Finset.sum_fin_eq_sum_range,
    ← Finset.sum_subset (Finset.range_mono j.isLt : Finset.range (j.val+1) ⊆ Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [dif_pos (by omega : k < n)]
    simp only [hankel,triangular,Matrix.of_apply, if_pos (by omega : k ≤ j.val),
      show i.val+k+1 = i.val+1+k by omega,show i.val+j.val+1-(i.val+1+k) = j.val-k by omega]
  · intro k hk hkj
    rw [dif_pos (Finset.mem_range.mp hk)]
    simp only [triangular,Matrix.of_apply,if_neg
      (show ¬k ≤ j.val from fun h => hkj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),mul_zero]

theorem hankel_divisible {T : ℕ → ℕ} {Z : PowerSeries ℤ} (hp : p.Prime)
    (hc : IntegralZ T Z) (ha : Approx p h B T) (n : ℕ) :
    (p:ℤ)^(h * ∑ j ∈ Finset.range n, (j-B)) ∣ (hankel (fun k => coeff k Z) n).det := by
  obtain ⟨Q,hQ,hjet⟩ := ha.jet hp hc (n+n)
  let H := hankel (fun k => coeff k Z) n
  have hd (i j : Fin n) : (p:ℤ)^(h * (j.val-B)) ∣ (H * triangular Q n) i j := by
    rw [show H = _ from rfl,tri_entry]
    apply dvd_sub
    · exact (pow_dvd_pow _ (Nat.mul_le_mul_left h (by omega : j.val-B ≤ i.val+j.val+1-B))).trans
        (hjet _ (by omega))
    · apply Finset.dvd_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.mul_le_mul_left h
        (by omega : j.val-B ≤ i.val+j.val+1-k-B))).trans (hQ.2 _)) _
  have he : H.det = (H * triangular Q n).det := by
    rw [Matrix.det_mul,tri_det hQ.1,mul_one]
  rw [he, Matrix.det_apply,← Fin.sum_univ_eq_sum_range,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
  apply Finset.dvd_sum
  intro e _
  have h' : (∏ i : Fin n, (p:ℤ)^(h*(i.val-B))) ∣ ∏ i, (H * triangular Q n) (e i) i := Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hd (e i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he'|he'
  · rwa [he',one_smul]
  · rwa [he',Units.neg_smul,one_smul,dvd_neg]

theorem IntegralZ.bound {T : ℕ → ℕ} {Z : PowerSeries ℤ} (hc : IntegralZ T Z)
    (a : ℕ) (h : ∀ k : ℕ, 0 < k → T k ≤ a^k) (n : ℕ) : |coeff n Z| ≤ (a:ℤ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,hc.1,abs_one,pow_zero]
    | succ n =>
      have he := congrArg (coeff n) hc.2
      rw [coeff_derivative,coeff_mul] at he
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < n+1)
      rw [← abs_of_pos (by positivity : (0:ℤ) < n+1)]
      rw [← abs_mul,he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal n, (a:ℤ)^(n+1) := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          rw [abs_mul,coeff_mk,abs_of_nonneg (by positivity : 0 ≤ (T (ij.2+1) : ℤ))]
          have h2 : (T (ij.2+1):ℤ) ≤ (a:ℤ)^(ij.2+1) := by exact_mod_cast h _ (Nat.succ_pos _)
          have h1 := ih ij.1 (by omega)
          exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
            (by rw [← pow_add,← add_assoc,hsum])
        _ = _ := by simp [Finset.Nat.card_antidiagonal,mul_comm,abs_of_nonneg (by positivity : (0:ℤ) ≤ n+1)]

def slope (s : ℕ) := 16*(s+1)

theorem hankel_growth (s n B : ℕ) (hn : 4*(B+1) ≤ n) :
    n*n+(s*(n+n))*n < slope s * ∑ j ∈ Finset.range n, (j-B) := by
  have h1 : ∑ j ∈ Finset.range n, j ≤ (∑ j ∈ Finset.range n, (j-B)) + n*B := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((j-B)+B) := Finset.sum_le_sum fun _ _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have h2 := Finset.sum_range_id_mul_two n
  have h3 := Nat.mul_le_mul_left n hn
  rw [Nat.mul_sub,Nat.mul_one] at h2
  have h4 : n*n < 4 * ∑ j ∈ Finset.range n, (j-B) := by
    rw [mul_left_comm,mul_add, mul_one] at h3
    have : 0 < n := by omega
    omega
  unfold slope
  nlinarith [Nat.mul_le_mul_left s h4.le]

theorem hankel_zero {T : ℕ → ℕ} {Z : PowerSeries ℤ} (hp : p.Prime)
    (hc : IntegralZ T Z) (ha : Approx p (slope s) B T)
    (hg : ∀ k : ℕ, 0 < k → T k ≤ (p^s)^k) (hn : 4*(B+1) ≤ n) :
    (hankel (fun k => coeff k Z) n).det = 0 := by
  let H := hankel (fun k => coeff k Z) n
  have hd : |H.det| ≤ (p:ℤ)^(n*n+(s*(n+n))*n) := by
    have he (i j : Fin n) : AbsoluteValue.abs (H i j) ≤ (p:ℤ)^(s*(n+n)) := by
      rw [AbsoluteValue.abs_apply,pow_mul]
      have h := hc.bound _ hg (i.val+j.val+1)
      rw [Nat.cast_pow] at h
      exact h.trans (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le)) (by omega))
    refine (Matrix.det_le he).trans ?_
    rw [Fintype.card_fin,nsmul_eq_mul,pow_add,pow_mul _ _ n,pow_mul _ (s*(n+n))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left
      ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hp.two_le _)) n)
  by_contra hz
  have hl := Int.natAbs_le_of_dvd_ne_zero (hankel_divisible hp hc ha n) hz
  have hl' : (p:ℤ)^(slope s * ∑ j ∈ Finset.range n, (j-B)) ≤ |H.det| := by
    simpa [H,Int.natAbs_pow] using (Int.ofNat_le.mpr hl)
  exact (not_lt_of_ge (hl'.trans hd)) (pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt)
    (hankel_growth s n B hn))

end DeterminantZeta

namespace DeterminantZeta

variable {n r : ℕ}

theorem restrict_kernel (a : ℕ → ℚ) (hr : r ≤ n) (hu : (hankel a r).det ≠ 0)
    (v : Fin n → ℚ) (hne : v ≠ 0) (hv : (hankel a n).mulVec v = 0) :
    ∃ m : Fin n, r ≤ m.val ∧ v m ≠ 0 ∧ ∀ j : Fin n, m < j → v j = 0 := by
  classical
  let S := Finset.univ.filter fun i => v i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let m := S.max' hS
  have hm : v m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have ht (j : Fin n) (hj : m < j) : v j = 0 := by
    by_contra h
    exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨m,?_,hm,ht⟩
  by_contra! h
  let w : Fin r → ℚ := fun i => v (i.castLE hr)
  have hw : (hankel a r).mulVec w = 0 := by
    funext i
    have he := congrFun hv (i.castLE hr)
    simp only [Matrix.mulVec,dotProduct,hankel,Matrix.of_apply,Fin.val_castLE,Pi.zero_apply,
      Finset.sum_fin_eq_sum_range] at he ⊢
    rw [← he]
    rw [← Finset.sum_subset (Finset.range_mono hr)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [dif_pos (Finset.mem_range.mp hj),dif_pos ((Finset.mem_range.mp hj).trans_le hr)]
      rfl
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [Finset.mem_range] at hj'
      rw [dif_pos hj,ht _ (show m.val < j by omega),mul_zero]
  have hw0 : w = 0 := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu.isUnit) (hw.trans (Matrix.mulVec_zero _).symm)
  exact hm (congrFun hw0 ⟨m.val,h⟩)

theorem hankel_recurrence (a : ℕ → ℚ) (hu : (hankel a r).det ≠ 0)
    (hs : ∀ n, r < n → (hankel a n).det = 0) :
    ∃ c : Fin r → ℚ, ∀ i, a (i+r+1) = ∑ j, a (i+j.val+1) * c j := by
  have hh := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu.isUnit)
  obtain ⟨c,hc⟩ := hh (fun i : Fin r => a (i.val+r+1))
  refine ⟨c,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < r
    · exact (congrFun hc ⟨i,hi⟩).symm
    obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hs (i+1) (by omega))
    obtain ⟨m,hm,hne,ht⟩ := restrict_kernel a (by omega) hu v hv hk
    let l := i-m.val
    have he (d : ℕ) (hd : d ≤ r) :
        ∑ k : Fin (i+1), a (l+k.val+d+1) * v k = 0 := by
      have hz := congrFun hk ⟨l+d,by unfold l; omega⟩
      change ∑ k : Fin (i+1), a (l+d+k.val+1) * v k = 0 at hz
      simpa only [add_right_comm l d] using hz
    let E := fun t => a (t+r+1) - ∑ j : Fin r, a (t+j.val+1) * c j
    have hz : ∑ k : Fin (i+1), E (l+k.val) * v k = 0 := by
      unfold E
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [he r le_rfl,Finset.sum_comm]
      have hz' (j : Fin r) : ∑ k : Fin (i+1), a (l+k.val+j.val+1) * c j * v k = 0 := by
        simp_rw [mul_right_comm _ (c j),← Finset.sum_mul,he j.val j.isLt.le,zero_mul]
      rw [Finset.sum_eq_zero (fun j _ => hz' j),sub_zero]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)] at hz
    · rw [show l+m.val = i by unfold l; omega] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · have hh : j.val < m.val := h
        dsimp only [E]
        rw [ih _ (by unfold l; omega : l+j.val < i),sub_self,zero_mul]
      · rw [ht j h,mul_zero]

theorem recurrence_bound (a : ℕ → ℚ) (b : ℕ)
    (hb : ∀ n, b < n → (hankel a n).det = 0) :
    ∃ r ≤ b, ∃ c : Fin r → ℚ, ∀ i, a (i+r+1) = ∑ j, a (i+j.val+1) * c j := by
  classical
  let S := (Finset.range (b+1)).filter (fun n => (hankel a n).det ≠ 0)
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  let r := S.max' hS
  obtain ⟨hr,hu⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨r,Nat.le_of_lt_succ (Finset.mem_range.mp hr),hankel_recurrence a hu ?_⟩
  intro n hn
  by_cases h : b < n
  · exact hb n h
  by_contra h0
  exact hn.not_ge (Finset.le_max' S n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),h0⟩))

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

variable {T : ℕ → ℕ} {Z : PowerSeries ℤ} {p b n s : ℕ}

theorem recurrence_fraction (a : PowerSeries ℚ) (c : Fin n → ℚ)
    (he : ∀ i : ℕ, coeff (i+n+1) a = ∑ j, coeff (i+j.val+1) a * c j) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
      (Q : PowerSeries ℚ) * a = (P : PowerSeries ℚ) := by
  let Q : Polynomial ℚ := 1 - ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X^(n-j.val)
  let f := (Q : PowerSeries ℚ) * a
  have h0 : Q.coeff 0 = 1 := by
    rw [show Q = _ from rfl,Polynomial.coeff_sub,Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero,sub_zero,Polynomial.coeff_one_zero]
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
  have hd : Q.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow];omega)
  refine ⟨trunc (n+1) f,Q,h0,Nat.le_of_lt_succ (natDegree_trunc_lt _ _),hd,?_⟩
  ext k
  rw [Polynomial.coeff_coe,coeff_trunc]
  split_ifs with hk
  · rfl
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
    rw [show k = i+n+1 by omega]
    change coeff _ (Polynomial.coeToPowerSeries.ringHom Q * a) = _
    unfold Q
    rw [map_sub,map_one,map_sum,sub_mul,one_mul,map_sub,Finset.sum_mul,map_sum,
      he,sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,coeff_C_mul,
      show i+n+1 = (i+j.val+1)+(n-j.val) by omega,coeff_X_pow_mul,mul_comm]

theorem IntegralZ.rational (hc : IntegralZ T Z) :
    PowerSeries.map (Int.castRingHom ℚ) Z = pointZeta T := by
  apply equation_unique (a := mk fun n => (T (n+1) : ℚ))
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hc.1,map_one]
  · exact pointZeta_constant _
  · have hm : derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) Z) =
        PowerSeries.map (Int.castRingHom ℚ) (derivative ℤ Z) := by
      ext n
      simp only [coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]
    rw [hm,hc.2,map_mul]
    congr 1
  · exact pointZeta_derivative _

theorem from_approx (hp : p.Prime) (hc : IntegralZ T Z) (ha : Approx p (slope s) b T)
    (hg : ∀ k : ℕ, 0 < k → T k ≤ (p^s)^k) : Bounded T (4*(b+1)) := by
  have hh (n : ℕ) (hn : 4*(b+1) < n) :
      (hankel (fun k => coeff k (pointZeta T)) n).det = 0 := by
    have he := congrArg (Int.castRingHom ℚ) (hankel_zero hp hc ha hg hn.le)
    rw [RingHom.map_det,map_zero] at he
    rw [← hc.rational]
    simp only [coeff_map]
    exact he
  obtain ⟨r,hr,c,he⟩ := recurrence_bound _ _ hh
  obtain ⟨P,Q,hQ,hP,hq,hz⟩ := recurrence_fraction _ c he
  exact ⟨P,Q,hQ,hP.trans hr,hq.trans hr,hz⟩

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

theorem factor_normalized (P : Polynomial ℂ) (h : P.coeff 0 = 1) :
    ∃ u : List ℂ, u.length ≤ P.natDegree ∧ P = factors u := by
  induction P using WellFounded.induction (measure (fun f : Polynomial ℂ => f.natDegree)).wf with
  | h P ih =>
    by_cases he : P.natDegree = 0
    · refine ⟨[],by simp,?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero he,h,map_one,factors]
    have hg : P.degree ≠ 0 := fun h => he (by rw [Polynomial.natDegree,h];rfl)
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hg
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [Polynomial.coeff_zero_eq_eval_zero,hx] at h
      exact zero_ne_one h
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    have hne : P ≠ 0 := by intro hz; simp [hz] at h
    have hne' : Q ≠ 0 := by intro hz; simp [hz,hQ] at hne
    have hdeg : P.natDegree = 1 + Q.natDegree := by
      rw [hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',
        Polynomial.natDegree_X_sub_C]
    let R := Polynomial.C (-x) * Q
    have hr : R.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero,hQ,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_X,Polynomial.eval_C,zero_sub] at h
      rw [show R = _ from rfl,Polynomial.coeff_C_mul,Polynomial.coeff_zero_eq_eval_zero,h]
    have hd : R.natDegree < P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
    obtain ⟨u,hu,he⟩ := ih R hd hr
    refine ⟨x⁻¹ :: u,by rw [List.length_cons];omega,?_⟩
    rw [factors,← he,show R = _ from rfl,← mul_assoc,hQ]
    congr 1
    rw [sub_mul,one_mul,mul_right_comm,← map_mul, mul_neg,inv_mul_cancel₀ h0,map_neg,map_neg,map_one]
    ring

theorem Bounded.powers {T : ℕ → ℕ} {b : ℕ} (h : Bounded T b) : PowerSums T b := by
  obtain ⟨P,Q,hQ,hP',hQ',he⟩ := h
  have hP := congrArg constantCoeff he
  rw [map_mul,Polynomial.constantCoeff_coe,hQ,pointZeta_constant,mul_one,
    Polynomial.constantCoeff_coe] at hP
  let j := algebraMap ℚ ℂ
  obtain ⟨u,hu,eu⟩ := factor_normalized (P.map j) (by rw [Polynomial.coeff_map,← hP,map_one])
  obtain ⟨v,hv,ev⟩ := factor_normalized (Q.map j) (by rw [Polynomial.coeff_map,hQ,map_one])
  refine ⟨u,v,hu.trans (Polynomial.natDegree_map_le.trans hP'),
    hv.trans (Polynomial.natDegree_map_le.trans hQ'),?_⟩
  have hz := congrArg (PowerSeries.map j) he
  rw [map_mul,← Polynomial.polynomial_map_coe,← Polynomial.polynomial_map_coe,eu,ev] at hz
  have hd := congrArg (derivative ℂ) hz
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,factors_derivative,factors_derivative,
    map_pointZeta_derivative] at hd
  let W : PowerSeries ℂ := mk (fun k => (T (k+1) : ℂ))
  have hm : (factors u : PowerSeries ℂ) * W =
      (factors u : PowerSeries ℂ) * (series v - series u) := by
    rw [← hz]
    rw [← hz] at hd
    unfold W
    linear_combination hd
  have hn : (factors u : PowerSeries ℂ) ≠ 0 :=
    fun h => one_ne_zero ((factors_constant u).symm.trans (by rw [h,map_zero]))
  intro n hn'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  have hh := congrArg (coeff k) (mul_left_cancel₀ hn hm)
  simpa only [W,series,coeff_mk,map_sub] using hh

theorem PowerSums.iterate {T : ℕ → ℕ} {b : ℕ} (h : PowerSums T b) (r : ℕ) (hr : 0 < r) :
    PowerSums (fun n => T (r*n)) b := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨u.map (·^r),v.map (·^r),by simpa,by simpa,?_⟩
  intro n hn
  simp only [he _ (Nat.mul_pos hr hn),sums,List.map_map,Function.comp_def,pow_mul]

end DeterminantZeta

namespace DeterminantZeta

open PowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ → ℕ}

theorem zeta_matrix (A : Matrix ι ι ℤ) :
    ∃ Z : PowerSeries ℤ, constantCoeff Z = 1 ∧
      derivative ℤ Z = Z * mk (fun k => (A^(k+1)).trace) := by
  let P := (A.charpolyRev : PowerSeries ℤ)
  have h : constantCoeff P = (1 : ℤˣ) := by
    rw [show P = _ from rfl,Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
    rfl
  let Z := invOfUnit P 1
  have he : P * Z = 1 := mul_invOfUnit P _ h
  refine ⟨Z,by simp [Z],?_⟩
  have hu := congrArg (derivative ℤ) he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_one] at hu
  have hp : derivative ℤ P = -P * mk (fun k => (A^(k+1)).trace) := det_log A
  rw [hp] at hu
  have hn : P ≠ 0 := left_ne_zero_of_mul (he.symm ▸ one_ne_zero)
  apply mul_left_cancel₀ hn
  linear_combination hu

def LocalInteger (T : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℤ),
    ∀ n, 0 < n → n ≤ L → (A^n).trace = (T n : ℤ)

theorem local_series (h : LocalInteger T) (L : ℕ) :
    ∃ Z : PowerSeries ℤ, constantCoeff Z = 1 ∧
      ∀ i < L, coeff i (derivative ℤ Z) = coeff i (Z * mk fun k => (T (k+1) : ℤ)) := by
  obtain ⟨ι,hι,hd,A,hA⟩ := h L
  obtain ⟨Z,hz,he⟩ := zeta_matrix A
  refine ⟨Z,hz,fun i hi => ?_⟩
  rw [he,coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_mk,coeff_mk,hA _ (Nat.succ_pos _) (by omega)]

theorem LocalInteger.integral (h : LocalInteger T) : ∃ Z, IntegralZ T Z := by
  choose u hu he using local_series h
  let Z : PowerSeries ℤ := mk fun n => coeff n (u n)
  have hh (n l : ℕ) (hl : n ≤ l) : coeff n (u n) = coeff n (u l) := by
    induction n using Nat.strong_induction_on generalizing l with
    | h n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hu,hu]
      | succ n =>
        apply mul_right_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
        rw [← coeff_derivative,← coeff_derivative,he _ _ (by omega),he _ _ (by omega),
          coeff_mul,coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [← ih ij.1 (by omega) (n+1) (by omega),← ih ij.1 (by omega) l (by omega)]
  refine ⟨Z,?_,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,show Z = _ from rfl,coeff_mk,
      coeff_zero_eq_constantCoeff_apply,hu]
  · ext n
    rw [coeff_derivative]
    unfold Z
    rw [coeff_mk,← coeff_derivative,he _ n (by omega),coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_mk ij.1,hh _ (n+1) (by omega)]

theorem perm_trace (e : Equiv.Perm ι) (n : ℕ) :
    (e.permMatrix ℤ ^ n).trace = (Nat.card {x : ι // e^[n] x = x} : ℤ) := by
  have he : e.permMatrix ℤ ^ n = (e^n).permMatrix ℤ := by
    induction n with
    | zero => simp [Matrix.permMatrix_one]
    | succ n ih => rw [pow_succ,pow_succ' e,Matrix.permMatrix_mul,ih]
  rw [he,Matrix.trace_permutation,Set.ncard_def]
  rfl

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ : Type} {p n : ℕ} [Fact p.Prime]

def torus (K : Type) [Field K] (F : MvPolynomial σ ℤ) : Set (σ → K) :=
  {x | (∀ i, x i ≠ 0) ∧ polyAt F x ≠ 0}

theorem map_polyAt {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (F : MvPolynomial σ ℤ) (x : σ → K) : φ (polyAt F x) = polyAt F (φ ∘ x) := by
  rw [polyAt,polyAt,map_eval₂Hom]
  rw [show φ.comp (Int.castRingHom K) = Int.castRingHom L from Subsingleton.elim _ _]
  rfl

theorem torus_card (E : Subfield (Closure p)) [Finite E] (F : MvPolynomial σ ℤ) :
    affineCount (torus (Closure p) F) (Nat.card E) = Nat.card (TorusPoints E F) := by
  rw [affine_card]
  let f : TorusPoints E F → Points E (torus (Closure p) F) := fun x =>
    ⟨fun i => (x.val i : E),fun i => (map_ne_zero_iff E.subtype E.subtype.injective).mpr
      (x.val i).ne_zero,by
        rw [← map_polyAt]
        exact (map_ne_zero_iff E.subtype E.subtype.injective).mpr x.property⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i => Units.ext (congrFun (congrArg Subtype.val h) i))
  · rintro ⟨y,hy,hf⟩
    have hn (i) : y i ≠ 0 :=
      (map_ne_zero_iff E.subtype E.subtype.injective).mp (hy i)
    rw [← map_polyAt] at hf
    exact ⟨⟨fun i => Units.mk0 (y i) (hn i),
      (map_ne_zero_iff E.subtype E.subtype.injective).mp hf⟩,rfl⟩

abbrev AffineFixed (X : Set (σ → Closure p)) (n : ℕ) :=
  {x : σ → Closure p // x ∈ X ∧ ∀ i, x i ^ p^n = x i}

variable [Fintype σ]

theorem affine_finite (X : Set (σ → Closure p)) (hn : 0 < n) : Finite (AffineFixed X n) := by
  obtain ⟨E,hE⟩ := finite_subfield p n hn.ne'
  have hp := (Fact.out : p.Prime).pos
  let : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hs (x : AffineFixed X n) (i : σ) : ∃ y, E.subtype y = x.val i :=
    (pow_fixed_iff E.subtype _).mp (by rw [hE];exact x.property.2 i)
  choose f hf using hs
  exact Finite.of_injective f (fun x y h => Subtype.ext (funext fun i =>
    (hf x i).symm.trans ((congrArg E.subtype (congrFun h i)).trans (hf y i))))

theorem affine_bound (X : Set (σ → Closure p)) (hn : 0 < n) :
    affineCount X (p^n) ≤ (p^Fintype.card σ)^n := by
  obtain ⟨E,hE⟩ := finite_subfield p n hn.ne'
  have hp := (Fact.out : p.Prime).pos
  let : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  rw [← hE,affine_card]
  refine (Nat.card_le_card_of_injective (fun x : Points E X => x.val) Subtype.val_injective).trans ?_
  rw [Nat.card_fun,hE,Nat.card_eq_fintype_card,← pow_mul,← pow_mul,mul_comm]

theorem affine_integral (X : Set (σ → Closure p)) (hs : ∀ x ∈ X, x^p ∈ X) :
    ∃ Z, IntegralZ (fun k => affineCount X (p^k)) Z := by
  classical
  apply LocalInteger.integral
  intro L
  let l := Nat.factorial L
  let Y := AffineFixed X l
  have : Finite Y := affine_finite X (Nat.factorial_pos _)
  let : Fintype Y := Fintype.ofFinite Y
  let f : Y → Y := fun x => ⟨x.val^p,hs _ x.property.1,fun i => by
    rw [Pi.pow_apply,← pow_mul,mul_comm,pow_mul,x.property.2]⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => (frobeniusEquiv (Closure p) p).injective
      (congrFun (congrArg Subtype.val h) i))
  let e : Equiv.Perm Y := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨Y,inferInstance,inferInstance,e.permMatrix ℤ,?_⟩
  intro k hk hkl
  rw [perm_trace]
  apply congrArg (Nat.cast : ℕ → ℤ)
  have he (x : Y) (k : ℕ) : (e^[k] x).val = x.val^(p^k) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply,ih,pow_succ',pow_mul]
      rfl
  let g : {x : Y // e^[k] x = x} → AffineFixed X k := fun z =>
    ⟨z.val.val,z.val.property.1,fun i => congrFun ((he z.val k).symm.trans
      (congrArg Subtype.val z.property)) i⟩
  apply Nat.card_eq_of_bijective g
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : AffineFixed X k => z.val) h))
  · rintro ⟨x,hx,hk'⟩
    have hf : x^(p^k) = x := funext hk'
    have hl : x^(p^l) = x := by
      obtain ⟨r,hr⟩ := Nat.dvd_factorial hk hkl
      unfold l
      rw [hr,← iter_pow,Function.iterate_mul]
      exact Function.iterate_fixed ((iter_pow p k x).trans hf) _
    let z : Y := ⟨x,hx,fun i => congrFun hl i⟩
    exact ⟨⟨z,Subtype.ext ((he z k).trans hf)⟩,rfl⟩

omit [Fintype σ] in
theorem stable_torus (F : MvPolynomial σ ℤ) :
    ∀ x ∈ torus (Closure p) F, x^p ∈ torus (Closure p) F := by
  intro x hx
  refine ⟨fun i => pow_ne_zero _ (hx.1 i),?_⟩
  change polyAt F (frobenius (Closure p) p ∘ x) ≠ 0
  rw [← map_polyAt]
  exact (map_ne_zero_iff _ (frobenius (Closure p) p).injective).mpr hx.2

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

def torusBound (s D : ℕ) := 4*(2^s * budget s D (slope s)+1)

theorem torus_mono {s d t D : ℕ} (hs : s ≤ t) (hd : d ≤ D) :
    torusBound s d ≤ torusBound t D := by
  unfold torusBound budget slope
  gcongr <;> omega

variable {σ : Type} [Fintype σ] {p s D : ℕ} [Fact p.Prime]

theorem torus_powers (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ D)
    (hs : Fintype.card σ ≤ s) :
    PowerSums (fun n => affineCount (torus (Closure p) F) (p^n)) (torusBound s D) := by
  classical
  let X := torus (Closure p) F
  let t := Fintype.card σ
  have hp := (Fact.out : p.Prime)
  have ha : Approx p (slope t) (2^t * budget t D (slope t))
      (fun k => affineCount X (p^k)) := by
    intro m
    let N := m+m+m+m
    have h := pair_matrix hp.two_le _ _ (weighted_T (p := p) N D F)
      (weighted_U (p := p) N D F) t (slope t)
    refine ⟨_,h,?_⟩
    intro n hn
    obtain ⟨E,hE⟩ := finite_subfield p n hn.ne'
    let : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; exact pow_ne_zero _ hp.ne_zero)
    let : Fintype E := Fintype.ofFinite E
    have he : affineCount X (p^n) = Nat.card (TorusPoints E F) := by
      rw [← hE]; exact torus_card _ _
    dsimp only
    rw [he]
    exact torus_approx E F hF (le_refl _) hn ((Nat.card_eq_fintype_card).symm.trans hE)
  obtain ⟨Z,hZ⟩ := affine_integral X (stable_torus F)
  exact (from_approx hp hZ ha (fun _ hn => affine_bound X hn)).powers.mono (torus_mono hs le_rfl)

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι K : Type} [Field K] {D n p : ℕ}

theorem fixed_separator (φ : K ≃+* K) (S : Set (σ → K)) (hs : Stable S) (x : σ → K)
    (hx : ∃ P : MvPolynomial σ K, P.IsHomogeneous D ∧
      (∀ y ∈ S, eval y P = 0) ∧ eval x P ≠ 0) :
    ∃ P : MvPolynomial σ K, P.IsHomogeneous D ∧ MvPolynomial.map φ.toRingHom P = P ∧
      (∀ y ∈ S, eval y P = 0) ∧ eval x P ≠ 0 := by
  classical
  let good := fun P : MvPolynomial σ K => P.IsHomogeneous D ∧
    (∀ y ∈ S, eval y P = 0) ∧ eval x P ≠ 0
  have h : ∃ k, ∃ P, good P ∧ P.support.card = k := by
    obtain ⟨P,hP⟩ := hx
    exact ⟨_,P,hP,rfl⟩
  obtain ⟨P,⟨hp,hz,hn⟩,hmin⟩ := Nat.find_spec h
  let Q := MvPolynomial.map φ.toRingHom P
  have hq (y : σ → K) (hy : y ∈ S) : eval y Q = 0 := by
    have he := congrArg φ.toRingHom (hz _ (hs φ.symm y hy))
    rw [map_eval,map_zero,show φ.toRingHom ∘ (φ.symm ∘ y) = y by ext; simp] at he
    exact he
  have hrel (d : σ →₀ ℕ) :
      φ (coeff d P) * eval x P = coeff d P * eval x Q := by
    by_cases hd : d ∈ P.support
    · let R := C (φ (coeff d P)) * P - C (coeff d P) * Q
      have he : eval x R = 0 := by
        by_contra he
        have hr : good R := by
          refine ⟨(hp.C_mul _).sub ((hp.map φ.toRingHom).C_mul _),?_,he⟩
          intro y hy
          rw [show R = _ from rfl,map_sub,map_mul,map_mul,hz y hy,hq y hy,mul_zero,mul_zero,sub_zero]
        have hsub : R.support ⊆ P.support := by
          intro e hh
          rw [mem_support_iff] at hh ⊢
          intro he
          simp [R,Q,coeff_C_mul,coeff_map,he] at hh
        have hlt : R.support ⊂ P.support := by
          refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨d,hd,?_⟩
          simp [R,Q,coeff_C_mul,coeff_map]
          ring
        have hb := Nat.find_min' h ⟨R,hr,rfl⟩
        exact (Finset.card_lt_card hlt).not_ge (hmin.trans_le hb)
      simpa only [R,map_sub,map_mul,eval_C,sub_eq_zero] using he
    · rw [mem_support_iff,not_ne_iff] at hd
      rw [hd,map_zero,zero_mul,zero_mul]
  have hne : P.support.Nonempty := by
    by_contra! hem
    exact hn (by rw [show P = 0 from support_eq_empty.mp hem,map_zero])
  obtain ⟨d,hd⟩ := hne
  let a := coeff d P
  have ha : a ≠ 0 := mem_support_iff.mp hd
  refine ⟨C a⁻¹ * P,hp.C_mul _,?_,?_,?_⟩
  · ext e
    rw [coeff_map,coeff_C_mul,map_mul,map_inv₀]
    change (φ a)⁻¹ * φ (coeff e P) = a⁻¹ * coeff e P
    have ha' := (map_ne_zero_iff φ φ.injective).mpr ha
    have hd' : φ a * eval x P = a * eval x Q := hrel d
    have hh : φ (coeff e P) * a = coeff e P * φ a := by
      apply mul_right_cancel₀ hn
      linear_combination a * hrel e - coeff e P * hd'
    field_simp
    exact hh.trans (mul_comm _ _)
  · intro y hy
    rw [map_mul,hz y hy,mul_zero]
  · rw [map_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero ha) hn

theorem fixed_family [Fintype σ] (φ : K ≃+* K) (F : ι → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsHomogeneous D) (hs : Stable (commonZeros F)) :
    ∃ t ≤ (D+1)^Fintype.card σ, ∃ G : Fin t → MvPolynomial σ K,
      (∀ i, (G i).IsHomogeneous D) ∧ (∀ i, MvPolynomial.map φ.toRingHom (G i) = G i) ∧
      commonZeros G = commonZeros F := by
  classical
  let V := restrictDegree σ K D
  let S := {P : V | P.val.IsHomogeneous D ∧ MvPolynomial.map φ.toRingHom P.val = P.val ∧
    ∀ x ∈ commonZeros F, eval x P.val = 0}
  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent K S
  have : Finite B := hi.finite
  let _ := Fintype.ofFinite B
  have hcard := hi.fintype_card_le_finrank
  rw [rank_box] at hcard
  let e := (Fintype.equivFin B).symm
  refine ⟨_,hcard,fun i => (e i).val.val,fun i => (hB (e i).property).1,
    fun i => (hB (e i).property).2.1,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    have hh : ∃ i, eval x (F i) ≠ 0 := not_forall.mp hn
    obtain ⟨i,hi'⟩ := hh
    obtain ⟨P,hp,hfix,hz,he⟩ := fixed_separator φ _ hs x
      ⟨F i,hF i,fun y hy => hy i,hi'⟩
    have hmem : P ∈ V := restrictTotalDegree_le_restrictDegree σ K D
      ((mem_restrictTotalDegree _ _ _).mpr hp.totalDegree_le)
    let v : V := ⟨P,hmem⟩
    have hm : v ∈ Submodule.span K B := by
      rw [hspan]
      exact Submodule.subset_span (show v ∈ S from ⟨hp,hfix,hz⟩)
    let L : V →ₗ[K] K := (aeval x).toLinearMap.comp V.subtype
    have hl : Submodule.span K B ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      intro b hb
      obtain ⟨j,hj⟩ := e.surjective ⟨b,hb⟩
      have hj' := hx j
      change eval x (e j).val.val = 0 at hj'
      rw [hj] at hj'
      exact hj'
    exact he (hl hm)
  · intro hx j
    exact (hB (e j).property).2.2 x hx

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι τ K : Type} [Field K] {D n p : ℕ}

theorem lift_integer [Fact p.Prime] (F : MvPolynomial σ (Closure p)) (h : F.totalDegree ≤ D)
    (hf : MvPolynomial.map (frobeniusEquiv (Closure p) p).toRingHom F = F) :
    ∃ G : MvPolynomial σ ℤ, G.totalDegree ≤ D ∧ ∀ x, polyAt G x = eval x F := by
  classical
  let j := algebraMap (ZMod p) (Closure p)
  have hcoeff (d : σ →₀ ℕ) : ∃ z : ℤ, Int.castRingHom (Closure p) z = coeff d F := by
    have hh : (coeff d F)^p = coeff d F := by
      have hh := congrArg (coeff d) hf
      rw [coeff_map] at hh
      exact hh
    have hh' : (coeff d F)^Nat.card (ZMod p) = coeff d F := by rw [Nat.card_zmod]; exact hh
    obtain ⟨a,ha⟩ := (pow_fixed_iff j _).mp hh'
    refine ⟨a.val,?_⟩
    change (↑(a.val : ℤ) : Closure p) = _
    rw [Int.cast_natCast,← map_natCast j,ZMod.natCast_zmod_val,ha]
  choose c hc using hcoeff
  let G := ∑ d ∈ F.support, monomial d (c d)
  refine ⟨G,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro d hd
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hd).trans h)
  · intro x
    have he : MvPolynomial.map (Int.castRingHom (Closure p)) G = F := by
      unfold G
      simp only [map_sum,map_monomial,hc]
      exact F.as_sum.symm
    exact (eval₂_eq_eval_map _ _ _).trans (congrArg (eval x) he)

theorem linear_equations [Fintype ι] [DecidableEq ι] (φ : K ≃+* K)
    (F : ι → MvPolynomial σ K) (hF : ∀ i, (F i).IsHomogeneous D)
    (hφ : ∀ i, MvPolynomial.map φ.toRingHom (F i) = F i) (hd : 0 < D)
    (L : (ι → K) →ₗ[K] (τ → K)) (hl : OverPrime L) (hi : Set.InjOn L (locus F)) :
    ∃ G : τ → MvPolynomial σ K, (∀ j, (G j).totalDegree ≤ D) ∧
      (∀ j, MvPolynomial.map φ.toRingHom (G j) = G j) ∧ commonZeros G = commonZeros F := by
  let c := fun i j => L (Pi.single i 1) j
  let G : τ → MvPolynomial σ K := fun j => ∑ i, C (c i j) * F i
  have hfixed (i : ι) (j : τ) : φ (c i j) = c i j := by
    have he : φ ∘ (Pi.single i 1 : ι → K) = Pi.single i 1 := by
      ext k
      simp [Pi.single_apply,apply_ite]
    exact (congrFun (hl φ (Pi.single i 1)) j).symm.trans (by rw [he])
  have hev (x : σ → K) (j : τ) : eval x (G j) = L (fun i => eval x (F i)) j := by
    have he : (fun i => eval x (F i)) =
        ∑ i, eval x (F i) • (Pi.single i 1 : ι → K) := by
      ext k
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    rw [he,map_sum L,Finset.sum_apply]
    unfold G
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,eval_C,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨G,fun j => (IsHomogeneous.sum _ _ _ (fun i _ => (hF i).C_mul (c i j))).totalDegree_le,?_,?_⟩
  · intro j
    unfold G
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,hφ,map_C,show φ.toRingHom (c i j) = c i j from hfixed i j]
  · ext x
    have hmem (y : σ → K) : (fun i => eval y (F i)) ∈ locus F := fun _ h => h y
    have h0 : (fun i => eval (0 : σ → K) (F i)) = 0 := by
      funext i
      have hz := homogeneous_scale (0 : σ → K) 0 (hF i)
      simpa only [zero_smul,zero_pow hd.ne',zero_mul,Pi.zero_apply] using hz
    constructor
    · intro hx
      have he : L (fun i => eval x (F i)) = L (fun i => eval 0 (F i)) := by
        funext j
        rw [← hev,hx j,h0,map_zero,Pi.zero_apply]
      exact fun i => congrFun ((hi (hmem _) (hmem _) he).trans h0) i
    · intro hx j
      rw [hev,show (fun i => eval x (F i)) = 0 from funext hx,map_zero,Pi.zero_apply]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {p m t s D d : ℕ} [Fact p.Prime]

theorem grid_estimate_log {t b p D d : ℕ} (ht : t ≤ 2^b) (hp : 2 ≤ p)
    (hd : D ≤ 2^d) (s : ℕ) : gridBound t s D < p ^ gridExponent b s d := by
  have h : t*D + 1 ≤ 2^(b+d+1) := by
    rw [pow_succ,pow_add]
    have htd := Nat.mul_le_mul ht hd
    have hpos : 0 < 2^b * 2^d := by positivity
    omega
  have hle := Nat.mul_le_mul ht (Nat.pow_le_pow_left h (s+s))
  rw [← pow_mul,← pow_add] at hle
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp _)
  unfold gridBound relationBound gridExponent
  rw [pow_add _ _ 2]
  have hpos : 0 < 2^(b + (b+d+1)*(s+s)) := by positivity
  omega

def eqGrid (s d : ℕ) := gridExponent ((d+1)*s) s d

def eqLimit (s d : ℕ) := eqGrid s d * (s+s)

def integerZeros {σ ι : Type} (K : Type) [Field K] (G : ι → MvPolynomial σ ℤ) : Set (σ → K) :=
  {x | ∀ i, polyAt (G i) x = 0}

theorem prime_equations (F : Fin t → MvPolynomial (Fin s) (Closure p))
    (hF : ∀ i, (F i).IsHomogeneous D) (hs : Stable (commonZeros F))
    (hd : 0 < D) (hD : D ≤ 2^d) :
    ∃ r ≤ eqLimit s d, ∃ H : Fin r → MvPolynomial (Fin s) ℤ,
      (∀ i, (H i).totalDegree ≤ D) ∧ integerZeros (Closure p) H = commonZeros F := by
  let φ := frobeniusEquiv (Closure p) p
  obtain ⟨u,hu,G,hg,hfix,hz⟩ := fixed_family φ F hF hs
  rw [Fintype.card_fin] at hu
  have hub : u ≤ 2^((d+1)*s) := by
    rw [pow_mul,pow_succ]
    have hp : 0 < 2^d := by positivity
    exact hu.trans (Nat.pow_le_pow_left (by omega) _)
  have hgrid : gridBound u (Fintype.card (Fin s)) D < p ^ eqGrid s d := by
    rw [Fintype.card_fin]
    exact grid_estimate_log hub (Fact.out : p.Prime).two_le hD s
  obtain ⟨E,hE⟩ := finite_subfield p (eqGrid s d) (by unfold eqGrid gridExponent;omega)
  obtain ⟨r,hr,_,L,_,hi,hL⟩ := prime_projection p E hE hd hgrid G hg
  rw [Fintype.card_fin] at hr
  obtain ⟨J,hJ,hφ,hzero⟩ := linear_equations φ G hg hfix hd L hL hi.injOn
  choose H hh he using (fun i => lift_integer (J i) (hJ i) (hφ i))
  refine ⟨r,hr,H,hh,?_⟩
  rw [← hz,← hzero]
  ext x
  simp only [integerZeros,commonZeros,Set.mem_ofPred_eq,he]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι K : Type} [Field K] {p s D : ℕ} [Fact p.Prime]

def principal (K : Type) [Field K] (F : MvPolynomial σ ℤ) : Set (σ → K) :=
  {x | polyAt F x ≠ 0}

variable [DecidableEq σ]

noncomputable def toFace (S : Finset σ) (i : σ) : MvPolynomial S ℤ :=
  if hi : i ∈ S then X (⟨i,hi⟩ : S) else 0

noncomputable def extendZero (S : Finset σ) (x : S → K) (i : σ) : K :=
  if hi : i ∈ S then x ⟨i,hi⟩ else 0

theorem face_degree (S : Finset σ) (F : MvPolynomial σ ℤ) :
    (bind₁ (toFace S) F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hd))
  intro i _
  apply (totalDegree_pow _ _).trans
  simp only [toFace]
  split_ifs <;> simp

theorem eval_face (S : Finset σ) (F : MvPolynomial σ ℤ) (x : S → K) :
    polyAt (bind₁ (toFace S) F) x = polyAt F (extendZero S x) := by
  unfold polyAt
  rw [eval₂Hom_bind₁]
  congr 2
  funext i
  unfold toFace extendZero
  split_ifs <;> simp

variable [Fintype σ]

theorem faces (F : MvPolynomial σ ℤ) {n : ℕ} (hn : 0 < n) :
    affineCount (principal (Closure p) F) (p^n) =
      ∑ S : Finset σ, affineCount (torus (Closure p) (bind₁ (toFace S) F)) (p^n) := by
  classical
  let K := Closure p
  let u := fun S : Finset σ => torus K (bind₁ (toFace S) F)
  let V := fun S => AffineFixed (u S) n
  let W := AffineFixed (principal K F) n
  have hp := (Fact.out : p.Prime).pos
  let g : (Σ S, V S) → W := fun z => ⟨extendZero z.1 z.2.val,by
    change polyAt F (extendZero _ _) ≠ 0
    rw [← eval_face]
    exact z.2.property.1.2,by
    intro i
    unfold extendZero
    split_ifs
    · exact z.2.property.2 _
    · exact zero_pow (by positivity)⟩
  let supp := fun x : σ → K => Finset.univ.filter fun i => x i ≠ 0
  have hs (S : Finset σ) (x : V S) : supp (extendZero S x.val) = S := by
    ext i
    unfold supp
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
    unfold extendZero
    split_ifs with hi
    · exact iff_of_true (x.property.1.1 _) hi
    · simp [hi]
  have hb : Function.Bijective g := by
    constructor
    · rintro ⟨S,x⟩ ⟨T,y⟩ h
      have he : extendZero S x.val = extendZero T y.val := congrArg Subtype.val h
      have hS : S = T := (hs S x).symm.trans ((congrArg supp he).trans (hs T y))
      subst T
      congr 1
      apply Subtype.ext
      funext i
      simpa only [extendZero,dif_pos i.property] using congrFun he i.val
    · rintro ⟨x,hx,hq⟩
      let S := supp x
      let y := fun i : S => x i.val
      have he : extendZero S y = x := by
        funext i
        unfold extendZero
        split_ifs with hi
        · rfl
        · by_contra h
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm h⟩)
      have hy : y ∈ u S := by
        refine ⟨fun i => (Finset.mem_filter.mp i.property).2,?_⟩
        rw [eval_face,he]
        exact hx
      exact ⟨⟨S,⟨y,hy,fun i => hq i.val⟩⟩,Subtype.ext he⟩
  have hfin (S : Finset σ) : Finite (V S) := affine_finite (u S) hn
  exact (Nat.card_eq_of_bijective g hb).symm.trans Nat.card_sigma

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {σ ι : Type} [Fintype σ] {p n : ℕ} [Fact p.Prime]

theorem partition_count (A B C : Set (σ → Closure p)) (hn : 0 < n)
    (h : ∀ x, x ∈ A ↔ x ∈ B ∨ x ∈ C) (hd : ∀ x, x ∈ B → x ∈ C → False) :
    affineCount B (p^n) + affineCount C (p^n) = affineCount A (p^n) := by
  have : Finite (AffineFixed B n) := affine_finite B hn
  have : Finite (AffineFixed C n) := affine_finite C hn
  let f : AffineFixed B n ⊕ AffineFixed C n → AffineFixed A n := Sum.elim
    (fun x => ⟨x.val,(h _).mpr (.inl x.property.1),x.property.2⟩)
    (fun x => ⟨x.val,(h _).mpr (.inr x.property.1),x.property.2⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : AffineFixed A n => z.val) he))
      · have e : x.val = y.val := congrArg Subtype.val he
        exact False.elim (hd _ x.property.1 (e.symm ▸ y.property.1))
      · have e : x.val = y.val := congrArg Subtype.val he
        exact False.elim (hd _ y.property.1 (e ▸ x.property.1))
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : AffineFixed A n => z.val) he))
    · rintro ⟨x,hx,hq⟩
      rcases (h _).mp hx with hb|hc
      · exact ⟨.inl ⟨x,hb,hq⟩,rfl⟩
      · exact ⟨.inr ⟨x,hc,hq⟩,rfl⟩
  exact Nat.card_sum.symm.trans (Nat.card_eq_of_bijective f hf)

def basic (K : Type) [Field K] (F : MvPolynomial σ ℤ)
    (G : ι → MvPolynomial σ ℤ) (S : Finset ι) : Set (σ → K) :=
  {x | polyAt F x ≠ 0 ∧ ∀ i ∈ S, polyAt (G i) x = 0}

theorem basic_count [DecidableEq ι] (F : MvPolynomial σ ℤ)
    (G : ι → MvPolynomial σ ℤ) (S : Finset ι) (i : ι) (hn : 0 < n) :
    affineCount (basic (Closure p) F G (insert i S)) (p^n) +
      affineCount (basic (Closure p) (F * G i) G S) (p^n) =
      affineCount (basic (Closure p) F G S) (p^n) := by
  apply partition_count _ _ _ hn
  · intro x
    simp only [basic,Set.mem_ofPred_eq,Finset.forall_mem_insert,polyAt,map_mul,mul_ne_zero_iff]
    by_cases hi : eval₂ (Int.castRingHom (Closure p)) x (G i) = 0 <;> simp [hi]
  · intro x hx hy
    have h : polyAt (F * G i) x ≠ 0 := hy.1
    apply h
    have e := hx.2 i (Finset.mem_insert_self _ _)
    unfold polyAt at e ⊢
    rw [map_mul,e,mul_zero]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

theorem PowerSums.diff {N M T : ℕ → ℕ} {B D : ℕ} (h : PowerSums N B)
    (h' : PowerSums M D) (ht : ∀ n, 0 < n → T n + M n = N n) :
    PowerSums T (B+D) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨w,z,hw,hz,he'⟩ := h'
  refine ⟨u++z,v++w,by simpa using Nat.add_le_add hu hz,by simpa using Nat.add_le_add hv hw,?_⟩
  intro n hn
  have heq := congrArg (Nat.cast : ℕ → ℂ) (ht n hn)
  rw [Nat.cast_add,he n hn,he' n hn] at heq
  rw [eq_sub_of_add_eq heq]
  simp only [sums,List.map_append,List.sum_append]
  ring

variable {σ ι : Type} [Fintype σ] {p s D E : ℕ} [Fact p.Prime]

theorem principal_powers (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ D) :
    PowerSums (fun n => affineCount (principal (Closure p) F) (p^n))
      (2^Fintype.card σ * torusBound (Fintype.card σ) D) := by
  classical
  have h (S : Finset σ) := torus_powers (p := p) (s := Fintype.card σ) (bind₁ (toFace S) F)
    ((face_degree S F).trans hF) (by rw [Fintype.card_coe]; exact Finset.card_le_univ S)
  have hu := power_sum_total Finset.univ _ h
  rw [Finset.card_univ,Fintype.card_finset] at hu
  exact hu.congr fun n hn => faces F hn

theorem basic_powers (G : ι → MvPolynomial σ ℤ) (hG : ∀ i, (G i).totalDegree ≤ D)
    (S : Finset ι) (F : MvPolynomial σ ℤ) (hF : F.totalDegree + S.card * D ≤ E) :
    PowerSums (fun n => affineCount (basic (Closure p) F G S) (p^n))
      (2^S.card * (2^Fintype.card σ * torusBound (Fintype.card σ) E)) := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    have h : F.totalDegree ≤ E := (Nat.le_add_right _ _).trans hF
    apply (principal_powers (p := p) F h).congr
    intro n _
    simp [basic,principal]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul] at hF
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc,two_mul]
    have hmul := totalDegree_mul F (G i)
    have hg := hG i
    exact (ih F (by omega)).diff (ih (F * G i) (by omega)) fun _ hn => basic_count F G S i hn

theorem integer_powers [Fintype ι] (G : ι → MvPolynomial σ ℤ)
    (hG : ∀ i, (G i).totalDegree ≤ D) :
    PowerSums (fun n => affineCount (integerZeros (Closure p) G) (p^n))
      (2^Fintype.card ι * (2^Fintype.card σ * torusBound (Fintype.card σ) (Fintype.card ι*D))) := by
  have h := basic_powers (p := p) (E := Fintype.card ι * D) G hG Finset.univ 1 (by simp)
  rw [Finset.card_univ] at h
  apply h.congr
  intro n _
  simp [integerZeros,basic,polyAt]

end DeterminantZeta

namespace DeterminantZeta

open MvPolynomial

variable {K ι : Type} [Field K] {p s t d D : ℕ} [Fact p.Prime]

theorem integer_chart (K : Type) [Field K] (hD : 0 < D)
    (F : ι → MvPolynomial (Fin s) ℤ) (hf : ∀ i, (F i).totalDegree ≤ D) (j : Fin s) :
    ∃ G : ι ⊕ Fin s → MvPolynomial (Fin s) ℤ,
      (∀ i, (G i).totalDegree ≤ D) ∧ integerZeros K G = chart (integerZeros K F) j := by
  let g : Fin s → MvPolynomial (Fin s) ℤ :=
    fun i => if i = j then X i - 1 else if i < j then X i else 0
  refine ⟨Sum.elim F g,?_,?_⟩
  · rintro (i|i)
    · exact hf i
    · change (g i).totalDegree ≤ D
      unfold g
      split_ifs
      · exact (totalDegree_sub _ _).trans (by simp; exact hD)
      · rw [totalDegree_X]; exact hD
      · simp
  · ext x
    constructor
    · intro h
      refine ⟨fun i => h (.inl i),?_,?_⟩
      · have hj : polyAt (g j) x = 0 := h (.inr j)
        simpa [polyAt,g,sub_eq_zero] using hj
      · intro i hi
        have hh : polyAt (g i) x = 0 := h (.inr i)
        simpa [polyAt,g,hi.ne,hi] using hh
    · rintro ⟨hx,hj,hi⟩ (i|i)
      · exact hx i
      · change polyAt (g i) x = 0
        unfold g polyAt
        split_ifs with he hl
        · simp [he,hj]
        · simp [hi i hl]
        · simp

def affineCost (s t D : ℕ) := 2^t * (2^s * torusBound s (t*D))

def modelCost (s d D : ℕ) := s * affineCost s (eqLimit s d + s) D

theorem affineCost_mono {s' t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    affineCost s t D ≤ affineCost s' t' D :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
      (torus_mono hs (Nat.mul_le_mul_right _ ht)))

theorem modelCost_mono {s' : ℕ} (hs : s ≤ s') :
    modelCost s d D ≤ modelCost s' d D := by
  apply Nat.mul_le_mul hs
  apply affineCost_mono hs
  unfold eqLimit eqGrid gridExponent
  gcongr

theorem model_powers (F : Fin t → MvPolynomial (Fin s) (Closure p))
    (hF : ∀ i, (F i).IsHomogeneous D) (hs : Stable (commonZeros F))
    (hd : 0 < D) (hD : D ≤ 2^d) :
    PowerSums (fun n => fixedCount (commonZeros F) (p^n)) (modelCost s d D) := by
  obtain ⟨r,hr,H,hH,hz⟩ := prime_equations F hF hs hd hD
  have hj (j : Fin s) : PowerSums (fun n => affineCount (chart (commonZeros F) j) (p^n))
      (affineCost s (eqLimit s d + s) D) := by
    obtain ⟨G,hG,he⟩ := integer_chart (Closure p) hd H hH j
    rw [← hz,← he]
    have hu := integer_powers (p := p) G hG
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hu
    exact hu.mono (affineCost_mono le_rfl (Nat.add_le_add_right hr _))
  have h := power_sum_total Finset.univ _ hj
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h.congr fun n hn => fixed_sum_charts p n hn _ (common_conic F hF)

end DeterminantZeta

namespace DeterminantZeta

def ExpSize (f : ℕ → ℕ) := ∃ g : ℕ → ℕ, PolySize g ∧ ∀ m : ℕ, f m ≤ 2^(g m)

variable {f g : ℕ → ℕ}

theorem PolySize.exp (hf : PolySize f) : ExpSize f :=
  ⟨f,hf,fun _ => Nat.lt_two_pow_self.le⟩

namespace ExpSize

theorem add (hf : ExpSize f) (hg : ExpSize g) : ExpSize (fun m => f m + g m) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨_,(ha.add hb).add (PolySize.const 1),fun m => ?_⟩
  rw [pow_succ,mul_two]
  exact Nat.add_le_add ((h m).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    ((k m).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem mul (hf : ExpSize f) (hg : ExpSize g) : ExpSize (fun m => f m * g m) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  exact ⟨_,ha.add hb,fun m => by rw [pow_add]; exact Nat.mul_le_mul (h m) (k m)⟩

theorem pow (hf : ExpSize f) (hg : PolySize g) : ExpSize (fun m => f m ^ g m) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_,ha.mul hg,fun m => by rw [pow_mul]; exact Nat.pow_le_pow_left (h m) _⟩

theorem bound (hf : ExpSize f) :
    ∃ c k : ℕ, 0 < c ∧ ∀ m : ℕ, f m ≤ 2^(c * (m+1)^k) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨c,k,hc,hk⟩ := ha.bound
  exact ⟨c,k,hc,fun m => (h m).trans (Nat.pow_le_pow_right (by decide) (hk m))⟩

end ExpSize

open PolySize in
theorem equations_poly : PolySize (fun m => eqLimit (ambient m) (degreeExponent m) + ambient m) := by
  have hb := (degree_poly.add (const 1)).mul ambient_poly
  have hn := ambient_poly.add ambient_poly
  have he := (hb.add (((hb.add degree_poly).add (const 1)).mul hn)).add (const 2)
  exact (he.mul hn).add ambient_poly

open PolySize in
theorem model_growth :
    ExpSize (fun m => modelCost (ambient m) (degreeExponent m) (definingDegree m)) := by
  have hD : ExpSize definingDegree := ⟨_,degree_poly,defining_le⟩
  have htwo := (const 2).exp
  have h1 := (const 1).exp
  have hs := htwo.pow ambient_poly
  have ht := htwo.pow equations_poly
  have hd := equations_poly.exp.mul hD
  have hh := htwo.mul ((const 16).mul (ambient_poly.add (const 1))).exp
  have hb := hh.mul (((hh.mul hd).add h1).pow ambient_poly)
  have htori := (const 4).exp.mul ((hs.mul hb).add h1)
  exact ambient_poly.exp.mul (ht.mul (hs.mul htori))

end DeterminantZeta

open DeterminantZeta

theorem OMA.solution : type_of% @OMA.S_mo_263760.main := by
  obtain ⟨C,k,hC,h⟩ := model_growth.bound
  refine ⟨C,k,hC,?_⟩
  intro m p r hp hm hr
  obtain ⟨s,hs,t,_,F,hF,hst,he⟩ := small_model m p hm
  have hx := (model_powers F hF hst (defining_pos m) (defining_le m)).iterate r hr
  have ht : PowerSums (fun n => projectivePointCount m p r n)
      (modelCost s (degreeExponent m) (definingDegree m)) := hx.congr (he r · hr)
  exact ht.bound ((modelCost_mono hs).trans (h m))
