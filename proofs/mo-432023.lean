import OMAStatements.S_mo_432023

/-
Crux: For every n : ℕ, f : PowerSums, a : SchurCoeffs and
g : MvPolynomial (Fin n) ℤ, if f is the sum of the power-sum Jacobi–Trudi
lifts indexed by a, then the substitution X k ↦ g(x₁^(k+1), …, xₙ^(k+1))
in f has integral coefficients. Moreover, for every r : ℝ with 0 ≤ r, if
every exponent vector m in the support of g satisfies
∀ i : Fin n, (m i : ℝ) ≤ r * ∑ j : Fin n, (m j : ℝ), then every exponent
vector in the resulting polynomial satisfies the same inequalities.
-/

namespace OMA.S_mo_432023

open MvPolynomial Finset

noncomputable section


open scoped PowerSeries

private def signedEval (n : ℕ) : PowerSums →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval fun k => -psum (Fin n) ℚ (k + 1)

private def powerEval (n k : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval fun i => X i ^ k

private theorem signedEval_rename (n k : ℕ) (g : PowerSums) :
    signedEval n (rename (fun j : ℕ => (k + 1) * (j + 1) - 1) g) =
      powerEval n (k + 1) (signedEval n g) := by
  let u : ℕ → ℕ := fun j => (k + 1) * (j + 1) - 1
  have he : (signedEval n).comp (rename u) = (powerEval n (k + 1)).comp (signedEval n) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, rename_X, signedEval, aeval_X, map_neg, psum,
      map_sum, map_pow, powerEval, ← pow_mul]
    have h : 0 < (k + 1) * (j + 1) := Nat.mul_pos (by omega) (by omega)
    simp only [u, Nat.sub_add_cancel h]
  exact DFunLike.congr_fun he g

private theorem signedEval_plethysm (n : ℕ) (f g : PowerSums) :
    signedEval n (plethysm f g) = aeval (fun k => powerEval n (k + 1) (signedEval n g)) f := by
  let v : ℕ → PowerSums := fun k => rename (fun j : ℕ => (k + 1) * (j + 1) - 1) g
  have he : (signedEval n).comp (aeval v) =
      aeval (fun k => powerEval n (k + 1) (signedEval n g)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simpa only [AlgHom.comp_apply, aeval_X, v] using signedEval_rename n k g
  exact DFunLike.congr_fun he f

private def Good {n : ℕ} (r : ℝ) (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, (m i : ℝ) ≤ r * ∑ j : Fin n, (m j : ℝ)

private theorem good_zero {n : ℕ} (r : ℝ) : Good r (0 : MvPolynomial (Fin n) ℚ) := by
  simp [Good]

private theorem good_mono {n : ℕ} {r s : ℝ} {p : MvPolynomial (Fin n) ℚ}
    (h : Good r p) (hrs : r ≤ s) : Good s p := by
  intro m hm i
  exact (h m hm i).trans (mul_le_mul_of_nonneg_right hrs (sum_nonneg fun _ _ => Nat.cast_nonneg _))

private theorem good_add {n : ℕ} {r : ℝ} {p q : MvPolynomial (Fin n) ℚ}
    (hp : Good r p) (hq : Good r q) : Good r (p + q) := by
  intro m hm i
  rw [mem_support_iff, coeff_add] at hm
  by_cases h : coeff m p = 0
  · exact hq m (mem_support_iff.mpr (by simpa [h] using hm)) i
  · exact hp m (mem_support_iff.mpr h) i

private theorem good_monomial {n : ℕ} {r : ℝ} (m : Fin n →₀ ℕ) (a : ℚ)
    (h : ∀ i : Fin n, (m i : ℝ) ≤ r * ∑ j : Fin n, (m j : ℝ)) :
    Good r (monomial m a) := by
  intro t ht
  have he : t = m := by
    by_contra hn
    exact (mem_support_iff.mp ht) (by simp [coeff_monomial, Ne.symm hn])
  simpa [he] using h

private theorem good_C {n : ℕ} (r : ℝ) (a : ℚ) : Good r (C a : MvPolynomial (Fin n) ℚ) := by
  rw [← monomial_zero']
  exact good_monomial 0 a (by simp)

private theorem good_mul {n : ℕ} {r : ℝ} {p q : MvPolynomial (Fin n) ℚ}
    (hp : Good r p) (hq : Good r q) : Good r (p * q) := by
  intro m hm i
  rw [mem_support_iff, coeff_mul] at hm
  obtain ⟨⟨u,v⟩, huv, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hu := hp u (mem_support_iff.mpr (left_ne_zero_of_mul hn)) i
  have hv := hq v (mem_support_iff.mpr (right_ne_zero_of_mul hn)) i
  simpa only [Finsupp.add_apply, Nat.cast_add, sum_add_distrib, mul_add] using add_le_add hu hv

private theorem good_sum {ι : Type*} {n : ℕ} {r : ℝ} (s : Finset ι)
    (p : ι → MvPolynomial (Fin n) ℚ) (h : ∀ i ∈ s, Good r (p i)) :
    Good r (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero (n := n) r
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact good_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem good_aeval {ι : Type*} {n : ℕ} {r : ℝ}
    {v : ι → MvPolynomial (Fin n) ℚ} (hv : ∀ i, Good r (v i))
    (p : MvPolynomial ι ℚ) : Good r (aeval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using good_C (n := n) r a
  | add a b ha hb => simpa only [map_add] using good_add ha hb
  | mul_X p i hp => simpa only [map_mul, aeval_X] using good_mul hp (hv i)

private theorem powerEval_monomial {n : ℕ} (k : ℕ) (m : Fin n →₀ ℕ) (a : ℚ) :
    powerEval n k (monomial m a) = monomial (k • m) a := by
  rw [powerEval, aeval_monomial, algebraMap_eq, monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  apply prod_congr rfl
  intro i _
  simp [← pow_mul, Finsupp.smul_apply, nsmul_eq_mul]

private theorem good_powerEval {n : ℕ} {r : ℝ} {p : MvPolynomial (Fin n) ℚ}
    (hp : Good r p) (k : ℕ) : Good r (powerEval n k p) := by
  rw [p.as_sum, map_sum]
  apply good_sum
  intro m hm
  rw [powerEval_monomial]
  apply good_monomial
  intro i
  simpa only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_id, ← mul_sum, mul_left_comm r] using
    mul_le_mul_of_nonneg_left (hp m hm i) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)

private theorem good_plethysm {n : ℕ} {r : ℝ} (f : PowerSums) {g : PowerSums}
    (hg : Good r (signedEval n g)) : Good r (signedEval n (plethysm f g)) := by
  rw [signedEval_plethysm]
  exact good_aeval (fun k => good_powerEval hg (k + 1)) f

private def H : ℕ → PowerSums
  | 0 => 1
  | d + 1 => C ((d + 1 : ℚ)⁻¹) * ∑ k ∈ range (d + 1), X k * H (d - k)
termination_by d => d
decreasing_by omega

private theorem H_zero : H 0 = 1 := by rw [H]

private theorem H_rec (d : ℕ) :
    H (d + 1) * C (d + 1 : ℚ) = ∑ k ∈ range (d + 1), X k * H (d - k) := by
  rw [H, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]

section Series

variable {R : Type*} [CommRing R]

private def alphabetSeries (v : ℕ → R) : PowerSeries R := PowerSeries.mk v

private def geometric (x : R) : PowerSeries R := PowerSeries.mk (fun d => x ^ d)

private def linearFactor (x : R) : PowerSeries R := 1 - PowerSeries.C x * PowerSeries.X

private theorem ode_geom (x : R) :
    PowerSeries.derivative R (geometric x) = alphabetSeries (fun k => x ^ (k + 1)) * geometric x := by
  ext d
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  simp only [geometric, alphabetSeries, PowerSeries.coeff_mk]
  calc
    x ^ (d + 1) * (d + 1 : R) = ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal d, x ^ (d + 1) := by
      simp [Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_comm]
    _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal d, x ^ (a.1 + 1) * x ^ a.2 := by
      apply sum_congr rfl
      intro a ha
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      rw [← pow_add, show a.1 + 1 + a.2 = d + 1 by omega]

private theorem geom_linear (x : R) : geometric x * linearFactor x = 1 := by
  ext (_ | d)
  · simp [geometric, linearFactor]
  · simp only [linearFactor, mul_sub, mul_one, map_sub, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      mul_comm (geometric x) (PowerSeries.C x), PowerSeries.coeff_C_mul,
      geometric, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, mul_comm (x ^ d) x, pow_succ', sub_self]

private theorem ode_linear (x : R) :
    PowerSeries.derivative R (linearFactor x) =
      alphabetSeries (fun k => -(x ^ (k + 1))) * linearFactor x := by
  have h : alphabetSeries (fun k => -(x ^ (k + 1))) =
      -(PowerSeries.C x * geometric x) := by
    ext d
    simp [alphabetSeries, geometric, PowerSeries.coeff_C_mul, pow_succ']
  rw [h, neg_mul, mul_assoc, geom_linear]
  simp [linearFactor, Derivation.leibniz, PowerSeries.derivative_one]

private theorem ode_mul {v w : ℕ → R} {p q : PowerSeries R}
    (hp : PowerSeries.derivative R p = alphabetSeries v * p)
    (hq : PowerSeries.derivative R q = alphabetSeries w * q) :
    PowerSeries.derivative R (p * q) = alphabetSeries (fun k => v k + w k) * (p * q) := by
  have h : alphabetSeries (fun k => v k + w k) = alphabetSeries v + alphabetSeries w := by
    ext k
    simp [alphabetSeries]
  rw [h, Derivation.leibniz, hp, hq]
  simp only [smul_eq_mul]
  ring

private theorem ode_one :
    PowerSeries.derivative R (1 : PowerSeries R) = alphabetSeries (fun _ => (0 : R)) * 1 := by
  rw [PowerSeries.derivative_one, mul_one]
  ext k
  simp [alphabetSeries]

private theorem ode_prod {ι : Type*} (s : Finset ι) (v : ι → ℕ → R)
    (p : ι → PowerSeries R)
    (h : ∀ i ∈ s, PowerSeries.derivative R (p i) = alphabetSeries (v i) * p i) :
    PowerSeries.derivative R (∏ i ∈ s, p i) =
      alphabetSeries (fun k => ∑ i ∈ s, v i k) * ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ode_one (R := R))
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact ode_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable [Algebra ℚ R]

private def completeSeries (v : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (fun d => aeval v (H d))

private theorem completeSeries_constant (v : ℕ → R) :
    PowerSeries.constantCoeff (completeSeries v) = 1 := by
  simp [completeSeries, H_zero]

private theorem ode_complete (v : ℕ → R) :
    PowerSeries.derivative R (completeSeries v) = alphabetSeries v * completeSeries v := by
  ext d
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa [alphabetSeries, completeSeries, algebraMap_eq, Nat.cast_succ, Function.Embedding.coeFn_mk] using
    congrArg (aeval v) (H_rec d)

private theorem ode_unique (v : ℕ → R) (p : PowerSeries R)
    (h0 : PowerSeries.constantCoeff p = 1)
    (hd : PowerSeries.derivative R p = alphabetSeries v * p) : p = completeSeries v := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using h0.trans (completeSeries_constant v).symm
    | succ d =>
      have hl := congrArg (PowerSeries.coeff d) hd
      have hr := congrArg (PowerSeries.coeff d) (ode_complete v)
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hl hr
      have he : PowerSeries.coeff (d + 1) p * (d + 1 : R) =
          PowerSeries.coeff (d + 1) (completeSeries v) * (d + 1 : R) := by
        rw [hl, hr]
        refine sum_congr rfl fun a ha => ?_
        have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        rw [ih a.2 (by omega)]
      have hu : IsUnit (d + 1 : R) := by
        have hq : IsUnit (d + 1 : ℚ) := (isUnit_iff_ne_zero.mpr (by positivity))
        simpa using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

end Series

private theorem H_eval (n d : ℕ) : inVariables n (H d) = hpoly n (d : ℤ) := by
  let v : ℕ → MvPolynomial (Fin n) ℚ := fun k => ∑ i : Fin n, X i ^ (k + 1)
  have he : (∏ i : Fin n, geometric (X i : MvPolynomial (Fin n) ℚ)) = completeSeries v := by
    apply ode_unique
    · simp [geometric]
    · exact ode_prod univ (fun i k => X i ^ (k + 1)) (fun i => geometric (X i))
        (fun i _ => ode_geom (X i))
  have hc := congrArg (PowerSeries.coeff d) he
  simp only [PowerSeries.coeff_prod, geometric, completeSeries, PowerSeries.coeff_mk] at hc
  change aeval v (H d) = _
  rw [← hc, hpoly, if_neg (not_lt_of_ge (Int.natCast_nonneg d)), Int.toNat_natCast]
  classical
  apply Finset.sum_bij (fun f hf i => (⟨f i, by
    have h : (∑ j : Fin n, f j) = d := (Finset.mem_finsuppAntidiag.mp hf).1
    have := Finset.single_le_sum (f := fun i => f i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega⟩ : Fin (d + 1)))
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _, (Finset.mem_finsuppAntidiag.mp hf).1⟩
  · intro a ha b hb hab
    ext i
    exact congrArg Fin.val (congrFun hab i)
  · intro a ha
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (a i).val), ?_, ?_⟩
    · exact Finset.mem_finsuppAntidiag.mpr ⟨by simpa using (mem_filter.mp ha).2, subset_univ _⟩
    · funext i
      apply Fin.ext
      simp
  · intros
    rfl

private theorem H_signed (n d : ℕ) :
    signedEval n (H d) = (-1 : MvPolynomial (Fin n) ℚ) ^ d * esymm (Fin n) ℚ d := by
  classical
  let x : Fin n → MvPolynomial (Fin n) ℚ := fun i => X i
  have he : (∏ i : Fin n, linearFactor (x i)) =
      completeSeries (fun k => -psum (Fin n) ℚ (k + 1)) := by
    apply ode_unique
    · simp [linearFactor]
    · simpa only [psum, sum_neg_distrib] using
        ode_prod univ (fun i k => -(x i ^ (k + 1))) (fun i => linearFactor (x i))
          (fun i _ => ode_linear (x i))
  have hc := congrArg (PowerSeries.coeff d) he
  rw [completeSeries, PowerSeries.coeff_mk] at hc
  change _ = signedEval n (H d) at hc
  rw [← hc]
  unfold linearFactor
  rw [Finset.prod_sub (fun _ => 1) (fun i => PowerSeries.C (x i) * PowerSeries.X)]
  simp only [prod_const_one, mul_one, prod_mul_distrib, ← map_prod, prod_const, map_sum]
  have hsign (j : ℕ) :
      (-1 : PowerSeries (MvPolynomial (Fin n) ℚ)) ^ j =
        PowerSeries.C ((-1 : MvPolynomial (Fin n) ℚ) ^ j) := by simp
  simp_rw [hsign, ← mul_assoc, ← map_mul PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
    eq_comm (a := d), ← sum_filter, ← Finset.powersetCard_eq_filter, esymm, mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [(mem_powersetCard.mp ht).2]

private def HI (d : ℤ) : PowerSums := if d < 0 then 0 else H d.toNat

private def liftSchur (shape : Partition) : PowerSums :=
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  Matrix.det (Matrix.of fun i j : Fin parts.length =>
    HI ((parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ)))

private theorem HI_eval (n : ℕ) (d : ℤ) : inVariables n (HI d) = hpoly n d := by
  by_cases hd : d < 0
  · simp [HI, hpoly, hd, inVariables]
  · rw [HI, if_neg hd, H_eval, Int.toNat_of_nonneg (le_of_not_gt hd)]

private theorem liftSchur_eval (n : ℕ) (shape : Partition) :
    inVariables n (liftSchur shape) = schur n shape := by
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  let z (i j : Fin parts.length) : ℤ := (parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ)
  let e : PowerSums →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    aeval fun k => ∑ i : Fin n, X i ^ (k + 1)
  change e.toRingHom (Matrix.det (Matrix.of fun i j => HI (z i j))) =
    Matrix.det (Matrix.of fun i j => hpoly n (z i j))
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  exact Matrix.ext fun i j => HI_eval n (z i j)

private def liftCoeffs (c : SchurCoeffs) : PowerSums :=
  c.sum (fun shape a => (a : PowerSums) * liftSchur shape)

private theorem liftCoeffs_expands (c : SchurCoeffs) : Expands (liftCoeffs c) c := by
  apply Filter.Eventually.of_forall
  intro n
  let e : PowerSums →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    aeval fun k => ∑ i : Fin n, X i ^ (k + 1)
  change e (liftCoeffs c) = _
  unfold liftCoeffs Finsupp.sum
  rw [map_sum]
  refine sum_congr rfl fun shape _ => ?_
  rw [map_mul, map_intCast]
  exact congrArg ((c shape : MvPolynomial (Fin n) ℚ) * ·) (liftSchur_eval n shape)


private def castPoly (n : ℕ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

private def Integral {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : Prop :=
  p ∈ (castPoly n).range

private def IntegralSeries {n : ℕ} (v : ℕ → MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ p : PowerSeries (MvPolynomial (Fin n) ℤ),
    PowerSeries.constantCoeff p = 1 ∧
    PowerSeries.derivative _ (PowerSeries.map (castPoly n) p) =
      alphabetSeries v * PowerSeries.map (castPoly n) p

private theorem integralSeries_zero (n : ℕ) :
    IntegralSeries (fun _ => (0 : MvPolynomial (Fin n) ℚ)) := by
  refine ⟨1, map_one _, ?_⟩
  simpa only [map_one] using (ode_one (R := MvPolynomial (Fin n) ℚ))

private theorem integralSeries_add {n : ℕ} {v w : ℕ → MvPolynomial (Fin n) ℚ}
    (hv : IntegralSeries v) (hw : IntegralSeries w) : IntegralSeries (fun k => v k + w k) := by
  obtain ⟨p, hp, hp'⟩ := hv
  obtain ⟨q, hq, hq'⟩ := hw
  refine ⟨p * q, by simp [hp, hq], ?_⟩
  simpa only [map_mul] using ode_mul hp' hq'

private theorem integralSeries_pos {n : ℕ} (x : MvPolynomial (Fin n) ℤ) :
    IntegralSeries (fun k => castPoly n x ^ (k + 1)) := by
  refine ⟨geometric x, by simp [geometric], ?_⟩
  have h : PowerSeries.map (castPoly n) (geometric x) = geometric (castPoly n x) := by
    ext k
    simp [geometric, PowerSeries.coeff_map]
  rw [h]
  exact ode_geom _

private theorem integralSeries_neg {n : ℕ} (x : MvPolynomial (Fin n) ℤ) :
    IntegralSeries (fun k => -(castPoly n x ^ (k + 1))) := by
  refine ⟨linearFactor x, by simp [linearFactor], ?_⟩
  have h : PowerSeries.map (castPoly n) (linearFactor x) = linearFactor (castPoly n x) := by
    simp [linearFactor]
  rw [h]
  exact ode_linear _

private theorem integralSeries_int {n : ℕ} (x : MvPolynomial (Fin n) ℤ) (z : ℤ) :
    IntegralSeries (fun k => (z : MvPolynomial (Fin n) ℚ) * castPoly n x ^ (k + 1)) := by
  induction z using Int.induction_on with
  | zero => simpa only [Int.cast_zero, zero_mul] using integralSeries_zero n
  | succ z ih =>
    convert integralSeries_add ih (integralSeries_pos x) using 1
    funext k
    push_cast
    ring
  | pred z ih =>
    convert integralSeries_add ih (integralSeries_neg x) using 1
    funext k
    push_cast
    ring

private theorem powerEval_integralSeries {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    IntegralSeries (fun k => powerEval n (k + 1) (castPoly n p)) := by
  classical
  rw [p.as_sum]
  generalize p.support = s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, map_zero] using integralSeries_zero n
  | @insert m s hm ih =>
    simp only [sum_insert hm, map_add]
    refine integralSeries_add ?_ ih
    have h : (fun k => powerEval n (k + 1) (castPoly n (monomial m (coeff m p)))) =
        fun k => ((coeff m p : ℤ) : MvPolynomial (Fin n) ℚ) *
          castPoly n (monomial m 1) ^ (k + 1) := by
      funext k
      have hc : C ((coeff m p : ℤ) : ℚ) = ((coeff m p : ℤ) : MvPolynomial (Fin n) ℚ) := by
        exact map_intCast C _
      simp only [castPoly, map_monomial, map_one, powerEval_monomial,
        monomial_pow, one_pow, ← hc, C_mul_monomial, mul_one]
      rfl
    rw [h]
    exact integralSeries_int (monomial m 1) (coeff m p)

private theorem aeval_H_integral {n : ℕ} {v : ℕ → MvPolynomial (Fin n) ℚ}
    (hv : IntegralSeries v) (d : ℕ) : Integral (aeval v (H d)) := by
  obtain ⟨p, hp, hpd⟩ := hv
  have h := ode_unique v (PowerSeries.map (castPoly n) p) (by
    change castPoly n (PowerSeries.constantCoeff p) = 1
    rw [hp, map_one]) hpd
  refine ⟨PowerSeries.coeff d p, ?_⟩
  simpa only [PowerSeries.coeff_map, completeSeries, PowerSeries.coeff_mk] using
    congrArg (PowerSeries.coeff d) h

private theorem aeval_liftSchur_integral {n : ℕ} {v : ℕ → MvPolynomial (Fin n) ℚ}
    (hv : IntegralSeries v) (shape : Partition) : Integral (aeval v (liftSchur shape)) := by
  classical
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  let s : Fin parts.length → Fin parts.length → ℤ :=
    fun i j => (parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ)
  have h : ∀ i j, Integral (aeval v (HI (s i j))) := by
    intro i j
    unfold HI
    split
    · rw [map_zero]
      exact Subring.zero_mem _
    · exact aeval_H_integral hv _
  choose z hz using h
  refine ⟨Matrix.det (Matrix.of z), ?_⟩
  change castPoly n (Matrix.det (Matrix.of z)) =
    (aeval v).toRingHom (Matrix.det (Matrix.of fun i j => HI (s i j)))
  calc
    _ = ((castPoly n).mapMatrix (Matrix.of z)).det := RingHom.map_det _ _
    _ = ((aeval v).toRingHom.mapMatrix (Matrix.of fun i j => HI (s i j))).det :=
      congrArg Matrix.det (Matrix.ext fun i j => hz i j)
    _ = _ := (RingHom.map_det _ _).symm

private theorem aeval_liftCoeffs_integral {n : ℕ} {v : ℕ → MvPolynomial (Fin n) ℚ}
    (hv : IntegralSeries v) (c : SchurCoeffs) : Integral (aeval v (liftCoeffs c)) := by
  unfold liftCoeffs Finsupp.sum
  rw [map_sum]
  apply Subring.sum_mem
  intro shape _
  rw [map_mul, map_intCast]
  exact Subring.mul_mem _ ⟨(c shape : MvPolynomial (Fin n) ℤ), map_intCast _ _⟩
    (aeval_liftSchur_integral hv shape)

private theorem signedEval_integral (n : ℕ) (c : SchurCoeffs) :
    Integral (signedEval n (liftCoeffs c)) := by
  apply aeval_liftCoeffs_integral
  have h : IntegralSeries (fun k => ∑ i : Fin n, -(castPoly n (X i) ^ (k + 1))) := by
    classical
    generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using integralSeries_zero n
    | @insert i s hi ih =>
      simpa only [sum_insert hi] using integralSeries_add (integralSeries_neg (X i)) ih
  simpa only [psum, castPoly, map_X, sum_neg_distrib] using h

private theorem signedEval_plethysm_integral (n : ℕ) (a b : SchurCoeffs) :
    Integral (signedEval n (plethysm (liftCoeffs a) (liftCoeffs b))) := by
  rw [signedEval_plethysm]
  obtain ⟨p, hp⟩ := signedEval_integral n b
  rw [← hp]
  exact aeval_liftCoeffs_integral (powerEval_integralSeries p) a


private def HasBounds {n : ℕ} (d l : ℕ) (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ m ∈ p.support, (∑ i : Fin n, m i) = d ∧ ∀ i : Fin n, m i ≤ l

private theorem bounds_zero {n : ℕ} (d l : ℕ) :
    HasBounds d l (0 : MvPolynomial (Fin n) ℚ) := by simp [HasBounds]

private theorem bounds_add {n d l : ℕ} {p q : MvPolynomial (Fin n) ℚ}
    (hp : HasBounds d l p) (hq : HasBounds d l q) : HasBounds d l (p + q) := by
  intro m hm
  rw [mem_support_iff, coeff_add] at hm
  by_cases h : coeff m p = 0
  · exact hq m (mem_support_iff.mpr (by simpa [h] using hm))
  · exact hp m (mem_support_iff.mpr h)

private theorem bounds_mul {n d l e k : ℕ} {p q : MvPolynomial (Fin n) ℚ}
    (hp : HasBounds d l p) (hq : HasBounds e k q) : HasBounds (d + e) (l + k) (p * q) := by
  intro m hm
  rw [mem_support_iff, coeff_mul] at hm
  obtain ⟨⟨u,v⟩, huv, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  obtain ⟨hu, h'u⟩ := hp u (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  obtain ⟨hv, h'v⟩ := hq v (mem_support_iff.mpr (right_ne_zero_of_mul hn))
  simp only [Finsupp.add_apply, sum_add_distrib, hu, hv, true_and]
  exact fun i => add_le_add (h'u i) (h'v i)

private theorem bounds_C {n : ℕ} (a : ℚ) : HasBounds 0 0 (C a : MvPolynomial (Fin n) ℚ) := by
  intro m hm
  have h : m = 0 := by
    by_contra hn
    exact (mem_support_iff.mp hm) (by simp [coeff_C, Ne.symm hn])
  subst m
  simp

private theorem bounds_sum {ι : Type*} {n d l : ℕ} (s : Finset ι)
    (p : ι → MvPolynomial (Fin n) ℚ) (h : ∀ i ∈ s, HasBounds d l (p i)) :
    HasBounds d l (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounds_zero (n := n) d l
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact bounds_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem bounds_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    (d l : ι → ℕ) (p : ι → MvPolynomial (Fin n) ℚ)
    (h : ∀ i ∈ s, HasBounds (d i) (l i) (p i)) :
    HasBounds (∑ i ∈ s, d i) (∑ i ∈ s, l i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounds_C (n := n) 1
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact bounds_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem bounds_esymm (n d : ℕ) :
    HasBounds d 1 (esymm (Fin n) ℚ d) := by
  classical
  intro m hm
  rw [support_esymm] at hm
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hm
  have hc := (mem_powersetCard.mp hs).2
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  constructor
  · rw [sum_comm]
    simp [hc]
  · intro i
    simp only [sum_ite_eq']
    split <;> omega

private theorem bounds_H_signed (n d : ℕ) : HasBounds d 1 (signedEval n (H d)) := by
  rw [H_signed, ← (show C ((-1 : ℚ) ^ d) = (-1 : MvPolynomial (Fin n) ℚ) ^ d by simp)]
  simpa using bounds_mul (bounds_C (n := n) ((-1 : ℚ) ^ d)) (bounds_esymm n d)

private theorem parts_sum (shape : Partition) :
    ∑ i : Fin (shape.2.parts.sort (fun a b => b ≤ a)).length,
      (shape.2.parts.sort (fun a b => b ≤ a)).get i = shape.1 := by
  rw [← List.sum_ofFn, List.ofFn_get]
  exact congrArg Multiset.sum (Multiset.sort_eq _ _) |>.trans shape.2.parts_sum

private theorem bounds_liftSchur (n : ℕ) (shape : Partition) :
    HasBounds shape.1 shape.2.parts.card (signedEval n (liftSchur shape)) := by
  classical
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  let z (σ : Equiv.Perm (Fin parts.length)) (i : Fin parts.length) : ℤ :=
    (parts.get (σ i) : ℤ) - ((σ i).val : ℤ) + (i.val : ℤ)
  change HasBounds shape.1 shape.2.parts.card
    ((signedEval n).toRingHom (Matrix.det (Matrix.of fun i j =>
      HI ((parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ)))))
  rw [RingHom.map_det, Matrix.det_apply']
  apply bounds_sum
  intro σ _
  change HasBounds shape.1 shape.2.parts.card
     ((↑(↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial (Fin n) ℚ) *
      ∏ i : Fin parts.length, signedEval n (HI (z σ i)))
  have he : ∑ i, z σ i = (shape.1 : ℤ) := by
    dsimp only [z]
    rw [sum_add_distrib, sum_sub_distrib,
      Equiv.sum_comp σ (fun j => (parts.get j : ℤ)),
      Equiv.sum_comp σ (fun j => (j.val : ℤ)), sub_add_cancel]
    exact_mod_cast parts_sum shape
  by_cases h : ∃ i, z σ i < 0
  · obtain ⟨i, hi⟩ := h
    have hz : ∏ j : Fin parts.length, signedEval n (HI (z σ j)) = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [HI, hi]
    rw [hz, mul_zero]
    exact bounds_zero _ _
  · push_neg at h
    have hnat : ∑ i, (z σ i).toNat = shape.1 := by
      exact_mod_cast (show (↑(∑ i, (z σ i).toNat) : ℤ) = ↑shape.1 by
        rw [Nat.cast_sum]
        simp_rw [Int.toNat_of_nonneg (h _)]
        exact he)
    have hh := bounds_prod (n := n) (univ : Finset (Fin parts.length))
        (fun i => (z σ i).toNat) (fun _ => 1) (fun i => signedEval n (HI (z σ i))) (by
          intro i _
          rw [HI, if_neg (not_lt_of_ge (h i))]
          exact bounds_H_signed n _)
    have hcard : parts.length = shape.2.parts.card := Multiset.length_sort _
    have hs := bounds_C (n := n) ((Equiv.Perm.sign σ : ℤ) : ℚ)
    simpa [hnat, hcard] using bounds_mul hs hh

private theorem supportSlope_nonneg (c : SchurCoeffs) : 0 ≤ supportSlope c := by
  apply le_csSup
  · exact ((c.support.finite_toSet.image slope).insert 0).bddAbove
  · exact Set.mem_insert _ _

private theorem slope_le_supportSlope {c : SchurCoeffs} {shape : Partition}
    (h : shape ∈ c.support) : slope shape ≤ supportSlope c := by
  apply le_csSup
  · exact ((c.support.finite_toSet.image slope).insert 0).bddAbove
  · exact Set.mem_insert_of_mem _ ⟨shape, h, rfl⟩

private theorem good_liftSchur (n : ℕ) (shape : Partition) :
    Good (slope shape) (signedEval n (liftSchur shape)) := by
  intro m hm i
  obtain ⟨hd, hl⟩ := bounds_liftSchur n shape m hm
  rw [← Nat.cast_sum, hd]
  by_cases hz : shape.1 = 0
  · have hs : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
    rw [hd, hz] at hs
    simp [hz, Nat.eq_zero_of_le_zero hs]
  · have hq : (shape.1 : ℝ) ≠ 0 := by exact_mod_cast hz
    rw [slope, div_mul_cancel₀ _ hq]
    exact_mod_cast hl i

private theorem good_liftCoeffs (n : ℕ) (c : SchurCoeffs) :
    Good (supportSlope c) (signedEval n (liftCoeffs c)) := by
  unfold liftCoeffs Finsupp.sum
  rw [map_sum]
  apply good_sum
  intro shape hs
  rw [map_mul, map_intCast]
  exact good_mul (by simpa using good_C (n := n) (supportSlope c) (c shape : ℚ))
    (good_mono (good_liftSchur n shape) (slope_le_supportSlope hs))

private def schurSpan (r : ℝ) : Submodule ℤ PowerSums :=
  Submodule.span ℤ (liftSchur '' {shape : Partition | slope shape ≤ r})

private theorem liftCoeffs_linearCombination (c : SchurCoeffs) :
    Finsupp.linearCombination ℤ liftSchur c = liftCoeffs c := by
  simp only [Finsupp.linearCombination_apply, liftCoeffs, zsmul_eq_mul]

private theorem schurSpan_expansion (r : ℝ) (hr : 0 ≤ r) {p : PowerSums}
    (hp : p ∈ schurSpan r) : ∃ c : SchurCoeffs, liftCoeffs c = p ∧ supportSlope c ≤ r := by
  rw [schurSpan, Finsupp.mem_span_image_iff_linearCombination] at hp
  obtain ⟨c, hc, hcp⟩ := hp
  refine ⟨c, (liftCoeffs_linearCombination c).symm.trans hcp, ?_⟩
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  rintro x (hx | ⟨shape, hs, rfl⟩)
  · exact hx.le.trans hr
  · exact (Finsupp.mem_supported ℤ c).mp hc hs

private def shapeFrom (m : Multiset ℕ) : Partition := ⟨m.sum, Nat.Partition.ofMultiset m⟩

private def completeProd (shape : Partition) : PowerSums := (shape.2.parts.map H).prod

private def squareSum (shape : Partition) : ℕ := (shape.2.parts.map fun j => j ^ 2).sum

private theorem map_prod_remove_zeros {M : Type*} [CommMonoid M] (f : ℕ → M)
    (hf : f 0 = 1) (s : Multiset ℕ) : ((s.filter (· ≠ 0)).map f).prod = (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases he : a = 0
    · subst a
      simp [hf, ih]
    · simp [he, ih]

private theorem squareSum_shapeFrom (s : Multiset ℕ) :
    squareSum (shapeFrom s) = (s.map fun j => j ^ 2).sum := by
  change ((s.filter (· ≠ 0)).map (fun j => j ^ 2)).sum = _
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases he : a = 0
    · subst a
      simp [ih]
    · simp [he, ih]

private theorem completeProd_shapeFrom (s : Multiset ℕ) :
    completeProd (shapeFrom s) = (s.map H).prod :=
  map_prod_remove_zeros H H_zero s

private theorem completeProd_sort (shape : Partition) :
    completeProd shape =
      ∏ i : Fin (shape.2.parts.sort (fun a b => b ≤ a)).length,
        H ((shape.2.parts.sort (fun a b => b ≤ a)).get i) := by
  let l := shape.2.parts.sort (fun a b => b ≤ a)
  change _ = ∏ i : Fin l.length, H (l.get i)
  calc
    _ = (l.map H).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
      rfl
    _ = _ := by rw [← List.prod_ofFn, List.ofFn_comp', List.ofFn_get]

private theorem squareSum_sort (shape : Partition) :
    squareSum shape =
      ∑ i : Fin (shape.2.parts.sort (fun a b => b ≤ a)).length,
        ((shape.2.parts.sort (fun a b => b ≤ a)).get i) ^ 2 := by
  let l := shape.2.parts.sort (fun a b => b ≤ a)
  change _ = ∑ i : Fin l.length, (l.get i) ^ 2
  calc
    _ = (l.map (fun j => j ^ 2)).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
      rfl
    _ = _ := by rw [← List.sum_ofFn, List.ofFn_comp' l.get (fun j : ℕ => j ^ 2), List.ofFn_get]

private theorem shift_squares {l : ℕ} (v : Fin l → ℤ) (hv : Antitone v)
    (σ : Equiv.Perm (Fin l)) (hσ : σ ≠ 1) :
    (∑ i, v i ^ 2) < ∑ i, (v (σ i) - ((σ i).val : ℤ) + (i.val : ℤ)) ^ 2 := by
  let t : Fin l → ℤ := fun i => i.val
  have ht : Monotone t := by
    intro i j hij
    exact Int.ofNat_le.mpr (show i.val ≤ j.val from hij)
  have hcross : (∑ i, v i * t i) ≤ ∑ i, v (σ i) * t i :=
    (hv.antivary ht).sum_mul_le_sum_comp_perm_mul
  have hc' : (∑ i, v (σ i) * t (σ i)) ≤ ∑ i, v (σ i) * t i := by
    rwa [Equiv.sum_comp σ (fun i => v i * t i)]
  have hz : 0 < ∑ i, (t i - t (σ i)) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! hn
      exact hσ (Equiv.ext hn)
    refine sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero ?_⟩
    intro he
    exact hi (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp he).symm))
  have hsplit : (∑ i, (v (σ i) - t (σ i) + t i) ^ 2) =
      (∑ i, v (σ i) ^ 2) + (∑ i, (t i - t (σ i)) ^ 2) +
      2 * ((∑ i, v (σ i) * t i) - ∑ i, v (σ i) * t (σ i)) := by
    simp only [mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [Equiv.sum_comp σ (fun i => v i ^ 2)] at hsplit
  change _ < ∑ i, (v (σ i) - t (σ i) + t i) ^ 2
  rw [hsplit]
  linarith

private theorem completeProd_mem_schurSpan (r : ℝ) (shape : Partition)
    (hs : slope shape ≤ r) : completeProd shape ∈ schurSpan r := by
  classical
  suffices h : ∀ k : ℕ, ∀ shape : Partition, shape.1 ^ 2 - squareSum shape = k →
      slope shape ≤ r → completeProd shape ∈ schurSpan r from h _ shape rfl hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro shape hk hs
    let parts := shape.2.parts.sort (fun a b => b ≤ a)
    let v : Fin parts.length → ℤ := fun i => parts.get i
    let z (σ : Equiv.Perm (Fin parts.length)) (i : Fin parts.length) : ℤ :=
      v (σ i) - ((σ i).val : ℤ) + (i.val : ℤ)
    let term (σ : Equiv.Perm (Fin parts.length)) : PowerSums :=
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : PowerSums) * ∏ i, HI (z σ i)
    have hdiag : term 1 = completeProd shape := by
      rw [completeProd_sort]
      simp only [term, z, v, Equiv.Perm.one_apply, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul, sub_add_cancel, HI, Int.natCast_nonneg, not_false_eq_true,
        if_neg, Int.toNat_natCast]
      apply prod_congr rfl
      intro i _
      exact if_neg (not_lt.mpr (Int.natCast_nonneg _))
    have hdet : liftSchur shape = ∑ σ, term σ := Matrix.det_apply' _
    have hschur : liftSchur shape ∈ schurSpan r :=
      Submodule.subset_span ⟨shape, hs, rfl⟩
    have hle (sh : Partition) : squareSum sh ≤ sh.1 ^ 2 := by
      let pp := sh.2.parts.sort (fun a b => b ≤ a)
      rw [squareSum_sort]
      calc
        _ ≤ (∑ i : Fin pp.length, pp.get i) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
        _ = _ := congrArg (fun a : ℕ => a ^ 2) (parts_sum sh)
    have hv : Antitone v := by
      intro i j hij
      refine Int.ofNat_le.mpr ?_
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp (Multiset.pairwise_sort _ _) i j hlt
    have hrest : ∀ σ : Equiv.Perm (Fin parts.length), σ ≠ 1 → term σ ∈ schurSpan r := by
      intro σ hσ
      by_cases h : ∃ i, z σ i < 0
      · obtain ⟨i, hi⟩ := h
        have hz : ∏ j, HI (z σ j) = 0 := prod_eq_zero (mem_univ i) (by simp [HI, hi])
        simp [term, hz]
      · push Not at h
        let w : Fin parts.length → ℕ := fun i => (z σ i).toNat
        let sh := shapeFrom ((univ : Finset (Fin parts.length)).val.map w)
        have hweight : sh.1 = shape.1 := by
          change (∑ i, w i) = shape.1
          have he : ∑ i, z σ i = (shape.1 : ℤ) := by
            dsimp only [z]
            rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp σ v,
              Equiv.sum_comp σ (fun j => (j.val : ℤ)), sub_add_cancel]
            change (∑ i : Fin parts.length, (parts.get i : ℤ)) = _
            exact_mod_cast parts_sum shape
          exact Int.ofNat_inj.mp (by
            rw [Nat.cast_sum]
            simpa only [w, Int.toNat_of_nonneg (h _)] using he)
        have hlen : sh.2.parts.card ≤ shape.2.parts.card := by
          change (((univ : Finset (Fin parts.length)).val.map w).filter (· ≠ 0)).card ≤ _
          exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [parts])
        have hs' : slope sh ≤ r := by
          apply le_trans _ hs
          unfold slope
          calc
            _ = (sh.2.parts.card : ℝ) / (shape.1 : ℝ) := by simp only [hweight]
            _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (Nat.cast_nonneg _)
        have hsq : squareSum shape < squareSum sh := by
          rw [squareSum_sort, squareSum_shapeFrom, Multiset.map_map]
          change (∑ i : Fin parts.length, parts.get i ^ 2) < ∑ i, w i ^ 2
          apply Int.ofNat_lt.mp
          push_cast
          simpa only [v, w, Int.toNat_of_nonneg (h _)] using shift_squares v hv σ hσ
        have hsmall : sh.1 ^ 2 - squareSum sh < k := by
          have hh := hle sh
          rw [hweight] at hh
          rw [hweight, ← hk]
          omega
        have hb := ih _ hsmall sh rfl hs'
        have hterm : term σ = (Equiv.Perm.sign σ : ℤ) • completeProd sh := by
          rw [zsmul_eq_mul, completeProd_shapeFrom, Multiset.map_map]
          change _ = _ * ∏ i, H (w i)
          simp only [term, HI, if_neg (not_lt.mpr (h _)), w]
        rw [hterm]
        exact Submodule.smul_mem _ _ hb
    let s := (univ : Finset (Equiv.Perm (Fin parts.length))).erase 1
    have hsum : (∑ σ ∈ s, term σ) ∈ schurSpan r :=
      Submodule.sum_mem _ fun σ hσ => hrest σ (mem_erase.mp hσ).1
    have he : completeProd shape + ∑ σ ∈ s, term σ = liftSchur shape := by
      rw [← hdiag, hdet]
      exact add_sum_erase _ _ (mem_univ 1)
    rw [eq_sub_of_add_eq he]
    exact Submodule.sub_mem _ hschur hsum

private def signedH (k : ℕ) : PowerSums := (-1 : PowerSums) ^ (k + 1) * H (k + 1)

private theorem signedH_surjective : Function.Surjective (aeval (R := ℚ) signedH) := by
  let A := (aeval (R := ℚ) signedH).range
  have hc (q : ℚ) : C q ∈ A := ⟨C q, aeval_C _ _⟩
  have hh (k : ℕ) : H k ∈ A := by
    cases k with
    | zero => rw [H_zero]; exact A.one_mem
    | succ k =>
      have hs : signedH k ∈ A := ⟨X k, aeval_X _ _⟩
      have hp : (-1 : PowerSums) ^ (k + 1) ∈ A := by
        simpa using hc ((-1 : ℚ) ^ (k + 1))
      have he := A.mul_mem hp hs
      rw [signedH, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at he
      exact he
  have hx (k : ℕ) : X k ∈ A := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have he := A.mul_mem (hh (k + 1)) (hc ((k : ℚ) + 1))
      rw [H_rec, sum_range_succ, Nat.sub_self, H_zero, mul_one] at he
      have hs : (∑ j ∈ range k, X j * H (k - j)) ∈ A :=
        A.sum_mem fun j hj => A.mul_mem (ih j (mem_range.mp hj)) (hh _)
      simpa using A.sub_mem he hs
  intro p
  change p ∈ A
  induction p using MvPolynomial.induction_on with
  | C q => exact hc q
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p k hp => exact A.mul_mem hp (hx k)

private def finiteH (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] PowerSums :=
  aeval (fun i : Fin n => signedH i.val)

private theorem finiteH_exhausts (p : PowerSums) :
    ∃ n : ℕ, ∃ q : MvPolynomial (Fin (n + 1)) ℚ, finiteH (n + 1) q = p := by
  classical
  obtain ⟨q, rfl⟩ := signedH_surjective p
  let n := q.vars.sup id
  obtain ⟨q', hq'⟩ := exists_rename_eq_of_vars_subset_range q
    (fun i : Fin (n + 1) => i.val) Fin.val_injective (by
      intro i hi
      exact ⟨⟨i, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩, rfl⟩)
  exact ⟨n, q', by rw [← hq', aeval_rename]; rfl⟩

private theorem signedEval_finiteH (n : ℕ) (q : MvPolynomial (Fin n) ℚ) :
    signedEval n (finiteH n q) = (esymmAlgHom (Fin n) ℚ n q).val := by
  have he : (signedEval n).comp (finiteH n) =
      (symmetricSubalgebra (Fin n) ℚ).val.comp (esymmAlgHom (Fin n) ℚ n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, finiteH, aeval_X, Subalgebra.val_apply, esymmAlgHom_apply,
      signedH, map_mul, map_pow, map_neg, map_one, H_signed]
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  exact DFunLike.congr_fun he q

private theorem finiteH_integral {n : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (h : Integral (signedEval n (finiteH n q))) :
    ∃ z : MvPolynomial (Fin n) ℤ, castPoly n z = q := by
  obtain ⟨p, hp⟩ := h
  rw [signedEval_finiteH] at hp
  have hinj : Function.Injective (castPoly n) :=
    MvPolynomial.map_injective _ Int.cast_injective
  have hs : p.IsSymmetric := by
    intro e
    apply hinj
    change MvPolynomial.map (Int.castRingHom ℚ) (rename e p) = castPoly n p
    rw [map_rename]
    change rename e (castPoly n p) = castPoly n p
    rw [hp]
    exact (esymmAlgHom (Fin n) ℚ n q).property e
  obtain ⟨z, hz⟩ := (esymmAlgHom_fin_bijective ℤ n).2 ⟨p, hs⟩
  refine ⟨z, esymmAlgHom_fin_injective ℚ le_rfl (Subtype.ext ?_)⟩
  have hn : castPoly n ((esymmAlgHom (Fin n) ℤ n z).val) =
      (esymmAlgHom (Fin n) ℚ n (castPoly n z)).val := by
    simp only [esymmAlgHom_apply, castPoly]
    let f := Int.castRingHom ℚ
    let eZ := aeval (R := ℤ) (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1))
    let eQ := aeval (R := ℚ) (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1))
    have he : (MvPolynomial.map f).comp eZ.toRingHom =
        eQ.toRingHom.comp (MvPolynomial.map f) := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [eZ, eQ, f]
      · intro i
        simp [eZ, eQ, map_esymm]
    exact DFunLike.congr_fun he z
  exact hn.symm.trans ((congrArg (fun x : symmetricSubalgebra (Fin n) ℤ => castPoly n x.val) hz).trans hp)

private def expWeight {n : ℕ} (t : Fin n →₀ ℕ) : ℕ := ∑ i, (i.val + 1) * t i

private def expLength {n : ℕ} (t : Fin n →₀ ℕ) : ℕ := ∑ i, t i

private theorem aeval_monomial_univ {n : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (g : Fin n → S) (t : Fin n →₀ ℕ) (a : R) :
    aeval g (monomial t a) = algebraMap R S a * ∏ i, g i ^ t i := by
  classical
  rw [aeval_monomial, Finsupp.prod_of_support_subset t (subset_univ _) _ (by simp)]

private theorem good_esymmMonomial {n : ℕ} {r : ℝ} (t : Fin n →₀ ℕ) (a : ℚ)
    (ht : (expLength t : ℝ) ≤ r * expWeight t) :
    Good r (esymmAlgHomMonomial (Fin n) t a) := by
  rw [esymmAlgHomMonomial, esymmAlgHom_apply, aeval_monomial_univ, algebraMap_eq]
  have hpow (d k : ℕ) : HasBounds (d * k) k (esymm (Fin n) ℚ d ^ k) := by
    induction k with
    | zero => simpa using bounds_C (n := n) 1
    | succ k ih =>
      simpa only [pow_succ, Nat.mul_succ] using bounds_mul ih (bounds_esymm n d)
  have hb : HasBounds (expWeight t) (expLength t)
      (C a * ∏ i : Fin n, esymm (Fin n) ℚ (i.val + 1) ^ t i) := by
    simpa only [zero_add, expWeight, expLength] using
      bounds_mul (bounds_C (n := n) a) (bounds_prod univ (fun i : Fin n => (i.val + 1) * t i)
        t (fun i => esymm (Fin n) ℚ (i.val + 1) ^ t i) (fun i _ => hpow _ _))
  intro m hm i
  obtain ⟨hd, hl⟩ := hb m hm
  rw [← Nat.cast_sum, hd]
  exact (Nat.cast_le.mpr (hl i)).trans ht

private theorem accumulate_weight {n : ℕ} (t : Fin n →₀ ℕ) :
    (∑ j, Fin.accumulate n n t j) = expWeight t := by
  classical
  simp only [expWeight, Fin.accumulate_apply, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have he : (univ.filter fun j : Fin n => j.val ≤ i.val) = Iic i := by ext; simp
  rw [he, sum_const, Fin.card_Iic, nsmul_eq_mul]
  rfl

private theorem good_esymm_support {n : ℕ} (r : ℝ)
    (q : MvPolynomial (Fin (n + 1)) ℚ)
    (hq : Good r (esymmAlgHom (Fin (n + 1)) ℚ (n + 1) q).val) :
    ∀ t ∈ q.support, (expLength t : ℝ) ≤ r * expWeight t := by
  classical
  let M := n + 1
  let f (t : Fin M →₀ ℕ) := esymmAlgHomMonomial (Fin M) t (q.coeff t)
  let ok (t : Fin M →₀ ℕ) : Prop := (expLength t : ℝ) ≤ r * expWeight t
  let s := q.support.filter (fun t => ¬ ok t)
  have he : (∑ t ∈ q.support, f t) = (esymmAlgHom (Fin M) ℚ M q).val := by
    conv_rhs => rw [q.as_sum]
    simp only [map_sum, AddSubmonoidClass.coe_finsetSum, f, esymmAlgHomMonomial]
  have hb : Good r (∑ t ∈ s, f t) := by
    have hg : Good r (∑ t ∈ q.support.filter ok, f t) :=
      good_sum _ _ (fun t ht => good_esymmMonomial t _ (mem_filter.mp ht).2)
    have hd := sum_filter_add_sum_filter_not q.support ok f
    change (∑ t ∈ q.support.filter ok, f t) + (∑ t ∈ s, f t) = _ at hd
    rw [eq_sub_of_add_eq' hd, he]
    intro t ht i
    rw [mem_support_iff, coeff_sub] at ht
    by_cases ht' : coeff t ((esymmAlgHom (Fin M) ℚ M q).val) = 0
    · exact hg t (mem_support_iff.mpr (by intro hz; simp [ht', hz] at ht)) i
    · exact hq t (mem_support_iff.mpr ht') i
  intro t ht
  by_contra hn
  have hne : s.Nonempty := ⟨t, mem_filter.mpr ⟨ht, hn⟩⟩
  let deg (u : Fin M →₀ ℕ) := AddMonoidAlgebra.supDegree toLex (f u)
  obtain ⟨u, hu, hmax⟩ := exists_mem_eq_sup s hne deg
  let m : Fin M →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.accumulate M M u)
  have hq' (v : Fin M →₀ ℕ) (hv : v ∈ s) : q.coeff v ≠ 0 :=
    mem_support_iff.mp (mem_filter.mp hv).1
  have hd (v : Fin M →₀ ℕ) (hv : v ∈ s) :
      ofLex (deg v) = Finsupp.equivFunOnFinite.symm (Fin.accumulate M M v) := by
    apply DFunLike.ext'
    exact supDegree_esymmAlgHomMonomial (hq' v hv) v le_rfl
  have ham : ∀ v ∈ s, v ≠ u → deg v < deg u := by
    intro v hv hne'
    apply ((le_sup (f := deg) hv).trans_eq hmax).lt_of_ne
    intro h
    apply hne'
    apply DFunLike.ext'
    apply Fin.accumulate_injective le_rfl
    apply Finsupp.equivFunOnFinite.symm.injective
    rw [← hd v hv, ← hd u hu, h]
  obtain ⟨hm, hc⟩ := AddMonoidAlgebra.supDegree_leadingCoeff_sum_eq
    (D := toLex) (f := f) hu ham
  have hc' : coeff m (∑ v ∈ s, f v) = q.coeff u := by
    have hcu : AddMonoidAlgebra.leadingCoeff toLex (f u) = q.coeff u :=
      leadingCoeff_esymmAlgHomMonomial u le_rfl
    rw [hcu, leadingCoeff_toLex, hm, hd u hu] at hc
    exact hc
  have hh := hb m (mem_support_iff.mpr (hc'.trans_ne (hq' u hu))) (0 : Fin (n + 1))
  have hmc (i : Fin M) : m i = Fin.accumulate M M u i := by
    change Finsupp.equivFunOnFinite m i = _
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (Fin.accumulate M M u)) i
  have hzero : m 0 = expLength u := by
    simp [hmc, Fin.accumulate_apply, expLength]
  have htotal : ∑ i, m i = expWeight u := by simp only [hmc, accumulate_weight]
  rw [hzero, ← Nat.cast_sum, htotal] at hh
  exact (mem_filter.mp hu).2 hh

private theorem finiteH_monomial_mem (r : ℝ) (hr : 0 ≤ r) {n : ℕ}
    (t : Fin n →₀ ℕ) (c : ℤ) (ht : (expLength t : ℝ) ≤ r * expWeight t) :
    finiteH n (monomial t (c : ℚ)) ∈ schurSpan r := by
  classical
  let m : Multiset ℕ := (univ : Finset (Fin n)).val.bind
    (fun i => Multiset.replicate (t i) (i.val + 1))
  let sh := shapeFrom m
  have hf : m.filter (· ≠ 0) = m := by
    apply Multiset.filter_eq_self.mpr
    intro j hj
    obtain ⟨i, _, hi⟩ := Multiset.mem_bind.mp hj
    rw [Multiset.eq_of_mem_replicate hi]
    omega
  have hcard : sh.2.parts.card = expLength t := by
    change (m.filter (· ≠ 0)).card = _
    rw [hf]
    simp [m, expLength, Finset.sum]
  have hweight : sh.1 = expWeight t := by
    change m.sum = _
    simp [m, expWeight, Finset.sum, Nat.mul_comm]
  have hs : slope sh ≤ r := by
    change (sh.2.parts.card : ℝ) / (sh.1 : ℝ) ≤ r
    simp only [hcard, hweight]
    by_cases hz : expWeight t = 0
    · simpa [hz] using hr
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr ht
  have hprod : completeProd sh = ∏ i : Fin n, H (i.val + 1) ^ t i := by
    rw [completeProd_shapeFrom]
    simp [m, Multiset.map_bind, Finset.prod]
  let sign : ℤ := ∏ i : Fin n, ((-1 : ℤ) ^ (i.val + 1)) ^ t i
  have he : finiteH n (monomial t (c : ℚ)) = (c * sign) • completeProd sh := by
    unfold finiteH
    rw [aeval_monomial_univ, algebraMap_eq, zsmul_eq_mul, hprod]
    simp only [signedH, mul_pow, prod_mul_distrib, sign, Int.cast_mul, Int.cast_prod,
      Int.cast_pow, Int.cast_neg, Int.cast_one, map_intCast, mul_assoc]
  rw [he]
  exact Submodule.smul_mem _ _ (completeProd_mem_schurSpan r sh hs)

private theorem recover_filtered (p : PowerSums) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ n, Integral (signedEval n p) ∧ Good r (signedEval n p)) :
    ∃ c : SchurCoeffs, liftCoeffs c = p ∧ supportSlope c ≤ r := by
  classical
  obtain ⟨n, q, rfl⟩ := finiteH_exhausts p
  obtain ⟨z, hz⟩ := finiteH_integral q (h (n + 1)).1
  have hg := (h (n + 1)).2
  rw [signedEval_finiteH] at hg
  have hs := good_esymm_support r q hg
  apply schurSpan_expansion r hr
  rw [q.as_sum, map_sum]
  apply Submodule.sum_mem
  intro t ht
  have he : q.coeff t = ((z.coeff t : ℤ) : ℚ) := by
    rw [← hz]
    exact coeff_map _ _ _
  rw [he]
  exact finiteH_monomial_mem r hr t (z.coeff t) (hs t ht)


end

end OMA.S_mo_432023

open OMA.S_mo_432023 in
theorem OMA.solution : type_of% @OMA.S_mo_432023.main := by
  intro a b
  let f := liftCoeffs a
  let g := liftCoeffs b
  refine ⟨f, g, liftCoeffs_expands a, liftCoeffs_expands b, ?_⟩
  obtain ⟨c, hc, hc'⟩ := recover_filtered (f * g) (max (supportSlope a) (supportSlope b))
    ((supportSlope_nonneg a).trans (le_max_left _ _)) (by
      intro n
      rw [map_mul]
      exact ⟨Subring.mul_mem _ (signedEval_integral n a) (signedEval_integral n b),
        good_mul (good_mono (good_liftCoeffs n a) (le_max_left _ _))
          (good_mono (good_liftCoeffs n b) (le_max_right _ _))⟩)
  obtain ⟨d, hd, hd'⟩ := recover_filtered (plethysm f g) (supportSlope b)
    (supportSlope_nonneg b) (fun n => ⟨signedEval_plethysm_integral n a b,
      good_plethysm f (good_liftCoeffs n b)⟩)
  exact ⟨c, d, hc ▸ liftCoeffs_expands c, hd ▸ liftCoeffs_expands d, hc', hd'⟩
