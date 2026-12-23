import OMAStatements.S_mo_457722

open MeasureTheory
open scoped Quaternion
namespace OMA.S_mo_457722.Helper
noncomputable section

local instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
local instance : haar.IsMulLeftInvariant := by unfold haar; infer_instance
local instance : haar.IsMulRightInvariant := by
  refine ⟨fun u => ?_⟩
  have hm := (continuous_mul_const u).measurable
  have : IsProbabilityMeasure (Measure.map (· * u) haar) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have : Measure.IsMulLeftInvariant (Measure.map (· * u) haar) := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (continuous_const_mul g).measurable hm]
    have he : (g * ·) ∘ (· * u) = (· * u) ∘ (g * ·) := by
      funext x
      exact (mul_assoc g x u).symm
    rw [he, ← Measure.map_map hm (continuous_const_mul g).measurable,
      map_mul_left_eq_self]
  symm
  apply (Measure.haarMeasure_eq_iff _ (Measure.map (· * u) haar)).mpr
  exact measure_univ

def A : C(K, ℂ) := ⟨α, Complex.equivRealProdCLM.symm.continuous.comp
  ((Quaternion.continuous_re.comp continuous_subtype_val).prodMk
    (Quaternion.continuous_imI.comp continuous_subtype_val))⟩
def B : C(K, ℂ) := ⟨β, Complex.equivRealProdCLM.symm.continuous.comp
  ((Quaternion.continuous_imJ.comp continuous_subtype_val).prodMk
    (Quaternion.continuous_imK.comp continuous_subtype_val))⟩

lemma integ (f : C(K, ℂ)) : Integrable f haar :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg : C(K, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ q, f q ∂haar
      map_add' := fun f g => integral_add (integ f) (integ g)
      map_smul' := fun c f => integral_const_mul c f }
    1 (by
      intro f
      simpa using norm_integral_le_of_norm_le_const (μ := haar) (f := fun q => f q)
        (ae_of_all _ fun q => f.norm_coe_le_norm q))

lemma vanish (F : ℝ → C(K, ℂ)) (d : C(K, ℂ)) (h : HasDerivAt F d 0)
    (hc : ∀ t, avg (F t) = avg (F 0)) : avg d = 0 := by
  have hh := (avg.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => avg (F t)) (avg d) 0 at hh
  rw [funext hc] at hh
  exact hh.unique (hasDerivAt_const _ _)

def mix (X Y : C(K, ℂ)) (t : ℝ) : C(K, ℂ) :=
  Real.cos t • X + Real.sin t • Y

lemma mix_zero (X Y : C(K, ℂ)) : mix X Y 0 = X := by simp [mix]

lemma dmix (X Y : C(K, ℂ)) : HasDerivAt (mix X Y) Y 0 := by
  simpa using! (((Real.hasDerivAt_cos 0).smul_const X).add
    ((Real.hasDerivAt_sin 0).smul_const Y))

lemma unit (q : ℍ) (h : Quaternion.normSq q = 1) : q ∈ unitary ℍ := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  simp

def quat (a b c d : ℝ) : ℍ := ⟨a,b,c,d⟩

def rot (t : ℝ) : K :=
  ⟨quat (Real.cos t) (Real.sin t) 0 0, by
    apply unit
    rw [Quaternion.normSq_def']
    simp [quat, Real.cos_sq_add_sin_sq]⟩

def turn (t : ℝ) : K :=
  ⟨quat (Real.cos t) 0 (Real.sin t) 0, by
    apply unit
    rw [Quaternion.normSq_def']
    simp [quat, Real.cos_sq_add_sin_sq]⟩

def mon (a b c d : ℕ) (X Y : C(K, ℂ)) :=
  X ^ a * star X ^ b * Y ^ c * star Y ^ d

def invRot (U V : C(K, ℂ)) : Prop :=
  ∀ (a b c d : ℕ) (t : ℝ),
    avg (mon a b c d (mix A U t) (mix B V t)) = avg (mon a b c d A B)

open Complex (I)

lemma invL : invRot (I • A) (I • B) := by
  intro a b c d t
  have ha (q : K) : mix A (I • A) t q = A (rot t * q) := by
    change Real.cos t • α q + Real.sin t • (I * α q) = α (rot t * q)
    apply Complex.ext <;>
      simp [α, rot, Quaternion.re_mul, Quaternion.imI_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat]
    ring
  have hb (q : K) : mix B (I • B) t q = B (rot t * q) := by
    change Real.cos t • β q + Real.sin t • (I * β q) = β (rot t * q)
    apply Complex.ext <;>
      simp [β, rot, Quaternion.imJ_mul, Quaternion.imK_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat]
    ring
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := haar) (mon a b c d A B) (rot t))
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp [mon, ha, hb, -neg_smul]

lemma invR : invRot (I • A) ((-I) • B) := by
  intro a b c d t
  have ha (q : K) : mix A (I • A) t q = A (q * rot t) := by
    change Real.cos t • α q + Real.sin t • (I * α q) = α (q * rot t)
    apply Complex.ext <;>
      simp [α, rot, Quaternion.re_mul, Quaternion.imI_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat] <;> ring
  have hb (q : K) : mix B ((-I) • B) t q = B (q * rot t) := by
    change Real.cos t • β q + Real.sin t • (-I * β q) = β (q * rot t)
    apply Complex.ext <;>
      simp [β, rot, Quaternion.imJ_mul, Quaternion.imK_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat] <;> ring
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := haar) (mon a b c d A B) (rot t))
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp [mon, ha, hb, -neg_smul]

lemma invJ : invRot (-B) A := by
  intro a b c d t
  have ha (q : K) : mix A (-B) t q = A (q * turn t) := by
    change Real.cos t • α q + Real.sin t • (-β q) = α (q * turn t)
    apply Complex.ext <;>
      simp [α, β, turn, Quaternion.re_mul, Quaternion.imI_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat] <;> ring
  have hb (q : K) : mix B A t q = B (q * turn t) := by
    change Real.cos t • β q + Real.sin t • α q = β (q * turn t)
    apply Complex.ext <;>
      simp [α, β, turn, Quaternion.imJ_mul, Quaternion.imK_mul,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> simp [quat] <;> ring
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := haar) (mon a b c d A B) (turn t))
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp [mon, ha, hb, -neg_smul]

def eig (f : ℝ → C(K, ℂ)) (w : ℂ) : Prop :=
  HasDerivAt f (w • f 0) 0

lemma eig.mul {f g : ℝ → C(K, ℂ)} {w v : ℂ} (h : eig f w) (k : eig g v) :
    eig (fun t => f t * g t) (w + v) := by
  unfold eig at *
  simpa only [smul_mul_assoc, mul_smul_comm, add_smul] using! h.mul k

lemma eig.pow {f : ℝ → C(K, ℂ)} {w : ℂ} (h : eig f w) (n : ℕ) :
    eig (fun t => f t ^ n) (n * w) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, eig, zero_smul]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma eig.conj {f : ℝ → C(K, ℂ)} {w : ℂ} (h : eig f w) :
    eig (fun t => star (f t)) (star w) := by
  unfold eig at *
  simpa only [star_smul] using! h.star

lemma emix (X : C(K, ℂ)) (w : ℂ) : eig (mix X (w • X)) w := by
  unfold eig
  rw [mix_zero]
  exact dmix _ _

lemma phase (a b c d : ℕ) (u v : ℂ) (h : invRot (u • A) (v • B)) :
    (a * u + b * star u + c * v + d * star v) * avg (mon a b c d A B) = 0 := by
  have ha := emix A u
  have hb := emix B v
  have he := (((ha.pow a).mul (ha.conj.pow b)).mul (hb.pow c)).mul (hb.conj.pow d)
  unfold eig at he
  have hv := vanish _ _ he (fun t => (h a b c d t).trans (h a b c d 0).symm)
  simp only [mix_zero, map_smul, smul_eq_mul] at hv
  exact hv

lemma off (a b c d : ℕ) (h : ¬ (a = b ∧ c = d)) : avg (mon a b c d A B) = 0 := by
  by_contra hn
  have h₁ := (mul_eq_zero.mp (phase a b c d I I invL)).resolve_right hn
  have h₂ := (mul_eq_zero.mp (phase a b c d I (-I) invR)).resolve_right hn
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h₁ h₂
  apply h
  constructor
  · have hh : (a : ℂ) * I = b * I := by
      linear_combination (norm := ring_nf) (1 / 2) * h₁ + (1 / 2) * h₂
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hh
  · have hh : (c : ℂ) * I = d * I := by
      linear_combination (norm := ring_nf) (1 / 2) * h₁ - (1 / 2) * h₂
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hh

def M (a c : ℕ) := avg (mon a a c c A B)

lemma step (a c : ℕ) :
    (c + 1 : ℂ) * M (a+1) c = (a + 1 : ℂ) * M a (c+1) := by
  have x := dmix A (-B)
  have y := dmix B A
  have he := (((x.pow (a+1)).mul (x.star.pow a)).mul (y.pow c)).mul (y.star.pow (c+1))
  have hv := vanish _ _ he (fun t =>
    (invJ (a+1) a c (c+1) t).trans (invJ (a+1) a c (c+1) 0).symm)
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.star_apply, mix_zero, Nat.add_sub_cancel,
    star_neg] at hv
  have hz : avg (
      ((c : ℂ) + 1) • mon (a+1) (a+1) c c A B -
      ((a : ℂ) + 1) • mon a a (c+1) (c+1) A B -
      (a : ℂ) • mon (a+1) (a-1) c (c+2) A B +
      (c : ℂ) • mon (a+2) a (c-1) (c+1) A B) = 0 := by
    refine Eq.trans (congrArg avg ?_) hv
    simp only [mon, add_smul, one_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  simp only [map_add, map_sub, map_smul, smul_eq_mul,
    off (a+1) (a-1) c (c+2) (by omega), off (a+2) a (c-1) (c+1) (by omega),
    mul_zero, sub_zero, add_zero] at hz
  exact sub_eq_zero.mp hz

lemma sphere : A * star A + B * star B = 1 := by
  apply ContinuousMap.ext
  intro q
  have h := (Unitary.mem_iff.mp q.2).1
  rw [Quaternion.star_mul_self] at h
  have hs : Quaternion.normSq (q : ℍ) = 1 := congrArg (fun x : ℍ => x.re) h
  rw [Quaternion.normSq_def'] at hs
  change α q * star (α q) + β q * star (β q) = 1
  apply Complex.ext <;> simp [α, β, Complex.star_def] <;> nlinarith

lemma splitM (a c : ℕ) : M (a+1) c + M a (c+1) = M a c := by
  unfold M
  rw [← map_add]
  apply congrArg avg
  calc
    _ = mon a a c c A B * (A * star A + B * star B) := by
      simp only [mon, pow_succ]
      ring
    _ = _ := by rw [sphere, mul_one]

lemma factorialM (a c : ℕ) :
    ((a+c+1).factorial : ℂ) * M a c = (a.factorial : ℂ) * c.factorial := by
  induction a generalizing c with
  | zero =>
    induction c with
    | zero =>
      have h : avg 1 = 1 := by
        change (∫ _ : K, (1 : ℂ) ∂haar) = 1
        simp
      simp [M, mon, h]
    | succ c ih =>
      have he : (c + 1 + 1 : ℂ) * M 0 (c+1) = (c + 1 : ℂ) * M 0 c := by
        have h := step 0 c
        push_cast at h
        linear_combination (c + 1 : ℂ) * splitM 0 c - h
      rw [Nat.zero_add] at ih
      rw [Nat.zero_add, Nat.factorial_succ (c+1), Nat.factorial_succ c]
      push_cast
      rw [Nat.factorial_succ c] at ih
      push_cast at ih
      linear_combination ((c + 1 : ℂ) * c.factorial) * he + (c + 1 : ℂ) * ih
  | succ a ih =>
    have he : ((a : ℂ) + c + 1 + 1) * M (a+1) c = (a + 1 : ℂ) * M a c := by
      linear_combination (a + 1 : ℂ) * splitM a c + step a c
    rw [show a.succ + c + 1 = a + c + 1 + 1 by omega, Nat.factorial_succ (a+c+1),
      Nat.factorial_succ a]
    push_cast
    linear_combination ((a+c+1).factorial : ℂ) * he + (a + 1 : ℂ) * ih c

def coords (q : K) : Fin 4 → ℂ := ![α q, star (α q), β q, star (β q)]

lemma evalPhi {n : ℕ} (i j : Fin (n+1)) (q : K) :
    MvPolynomial.eval (coords q) (formalPhi i j) = phi i j q := by
  unfold formalPhi phi
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add, coords]

lemma moment (e : Fin 4 →₀ ℕ) :
    avg (mon (e 0) (e 1) (e 2) (e 3) A B) = weight e := by
  unfold weight
  split_ifs with h
  · rw [← h.1, ← h.2]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    rw [mul_comm]
    exact factorialM _ _
  · exact off _ _ _ _ h

lemma poly (P : MvPolynomial (Fin 4) ℂ) :
    (∫ q, MvPolynomial.eval (coords q) P ∂haar) =
      ∑ e ∈ P.support, P.coeff e * weight e := by
  let f (e : Fin 4 →₀ ℕ) := mon (e 0) (e 1) (e 2) (e 3) A B
  have he (q : K) : MvPolynomial.eval (coords q) P =
      ∑ e ∈ P.support, P.coeff e * f e q := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro e _
    rw [Fin.prod_univ_four]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun e _ => (integ (f e)).const_mul (P.coeff e))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, ← moment]
  rfl

end
end OMA.S_mo_457722.Helper

open OMA.S_mo_457722 OMA.S_mo_457722.Helper

theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  intro n₀ n₁ n₂ i₀ j₀ i₁ j₁ i₂ j₂
  simpa only [map_mul, evalPhi] using
    poly (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂)
