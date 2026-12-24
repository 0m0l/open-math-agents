import OMAStatements.S_mo_288165

namespace OMA_Helpers
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_288165
open scoped RealInnerProductSpace Topology Matrix
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev M (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
abbrev G := gaussianReal 0 1
variable {n : ℕ}

-- Write the quadratic form as an inner product in the Gaussian space.
def ten (v w : V n) : M n := WithLp.toLp 2 fun ij => v ij.1 * w ij.2

lemma ten_inner (a b c d : V n) : ⟪ten a b, ten c d⟫ = ⟪a,c⟫ * ⟪b,d⟫ := by
  simp only [PiLp.inner_apply, ten, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

lemma rotate (e : V n ≃ₗᵢ[ℝ] V n) :
    ∃ U : M n ≃ₗᵢ[ℝ] M n, ∀ (x : M n) (v : V n),
      ⟪U x, ten (e v) (e v)⟫ = ⟪x, ten v v⟫ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map e
  let t := fun i : Fin n × Fin n => ten (b i.1) (b i.2)
  have ht : Orthonormal ℝ t := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [t, ten_inner, b.inner_eq_ite, Prod.mk.injEq, ite_and]
    split_ifs <;> simp_all
  let B := OrthonormalBasis.mk ht (ht.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [M])).ge
  refine ⟨B.repr.symm, fun x v => ?_⟩
  have he : B.repr (ten (e v) (e v)) = ten v v := by
    ext i
    rw [B.repr_apply_apply, OrthonormalBasis.coe_mk]
    simp only [t, ten_inner, b, OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]
    simp [ten, PiLp.inner_apply]
  conv_lhs => rhs; rw [← B.repr.symm_apply_apply (ten (e v) (e v)), he]
  exact B.repr.symm.inner_map_map _ _

-- The symmetric part of the first row uses only the first Gaussian vector.
def joinV (a : ℝ) (v : V n) : V (n+1) := WithLp.toLp 2 (Fin.cons a v.ofLp)

def block (p : ℝ × V n × V n × M n) : M (n+1) :=
  WithLp.toLp 2 fun ij => Fin.cases
    (Fin.cases p.1 (fun j => (p.2.1 j + p.2.2.1 j) / √2) ij.2)
    (fun i => Fin.cases ((p.2.1 i - p.2.2.1 i) / √2)
      (fun j => p.2.2.2 (i,j)) ij.2) ij.1

def row (x : M (n+1)) : V n := WithLp.toLp 2 fun i => (x (0,i.succ) + x (i.succ,0)) / √2
def col (x : M (n+1)) : V n := WithLp.toLp 2 fun i => (x (0,i.succ) - x (i.succ,0)) / √2
def tail (x : M (n+1)) : M n := WithLp.toLp 2 fun ij => x (ij.1.succ,ij.2.succ)

lemma bInner (a : ℝ) (r s : V n) (d : M n) (x : M (n+1)) :
    ⟪block (a,r,s,d),x⟫ = ⟪a,x (0,0)⟫ + (⟪r,row x⟫ + (⟪s,col x⟫ + ⟪d,tail x⟫)) := by
  simp only [PiLp.inner_apply, block, row, col, tail,
    RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
  simp only [add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma bNorm (x : M (n+1)) :
    ‖x‖^2 = (x (0,0))^2 + (‖row x‖^2 + (‖col x‖^2 + ‖tail x‖^2)) := by
  simp only [EuclideanSpace.norm_sq_eq, row, col, tail, Real.norm_eq_abs,
    sq_abs, Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.sum_add_distrib]
  simp only [add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma blockMP : MeasurePreserving (@block n)
    (G.prod ((stdGaussian (V n)).prod ((stdGaussian (V n)).prod (stdGaussian (M n)))))
    (stdGaussian (M (n+1))) := by
  have hm : Measurable (@block n) := by
    unfold block
    refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_lambda _ ?_)
    rintro ⟨i,j⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,
      Fin.cases_succ] <;> fun_prop
  refine ⟨hm, Measure.ext_of_charFun (funext fun x => ?_)⟩
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [show ∀ p : ℝ × V n × V n × M n, ⟪block p,x⟫ =
    ⟪p.1,x (0,0)⟫ + (⟪p.2.1,row x⟫ + (⟪p.2.2.1,col x⟫ + ⟪p.2.2.2,tail x⟫)) from
    fun p => bInner _ _ _ _ _, Complex.ofReal_add, add_mul, Complex.exp_add]
  let f := fun a : ℝ => Complex.exp (↑⟪a,x (0,0)⟫ * Complex.I)
  let g := fun r : V n => Complex.exp (↑⟪r,row x⟫ * Complex.I)
  let h := fun r : V n => Complex.exp (↑⟪r,col x⟫ * Complex.I)
  let k := fun d : M n => Complex.exp (↑⟪d,tail x⟫ * Complex.I)
  rw [integral_prod_mul f (fun p : V n × V n × M n => g p.1 * (h p.2.1 * k p.2.2)),
    integral_prod_mul g (fun p : V n × M n => h p.1 * k p.2), integral_prod_mul h k]
  change charFun G (x (0,0)) * (charFun (stdGaussian _) (row x) *
    (charFun (stdGaussian _) (col x) * charFun (stdGaussian _) (tail x))) = _
  rw [charFun_gaussianReal, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_pow ‖x‖, bNorm]
  push_cast
  ring_nf

-- A dimension independent bound on the variance of the Gaussian radius.
def B : ℝ := Var[fun x : ℝ => x^2; G]
def m (n : ℕ) := ∫ x, ‖x‖ ∂stdGaussian (V n)
def u := ∫ x, |x| ∂G

lemma sqG : (∫ x, x^2 ∂G) = 1 := by
  have h := variance_eq_sub (IsGaussian.memLp_id G 2 (by simp))
  rw [variance_id_gaussianReal] at h
  change _ = (∫ x, x^2 ∂G) - (∫ x, x ∂G)^2 at h
  simpa [integral_id_gaussianReal] using h.symm

lemma upos : 0 < u := by
  refine lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg x) ?_
  intro h
  have hi : Integrable (fun x : ℝ => |x|) G := IsGaussian.integrable_id.abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).mp h.symm
  have he : (∫ x, x^2 ∂G) = ∫ _ : ℝ, (0:ℝ) ∂G := by
    refine integral_congr_ae (hz.mono fun x hx => ?_)
    change |x| = 0 at hx
    simp [abs_eq_zero.mp hx]
  simp [sqG] at he

lemma chi (n : ℕ) : (∫ x, ‖x‖^2 ∂stdGaussian (V n)) = n ∧
    (n:ℝ) - m n ^ 2 ≤ B := by
  let P := Measure.pi fun _ : Fin n => G
  let X := fun i : Fin n => fun x : Fin n → ℝ => x i ^ 2
  have hmp : MeasurePreserving (WithLp.toLp 2) P (stdGaussian (V n)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have ev := measurePreserving_eval (fun _ : Fin n => G)
  have hl : MemLp (fun x : ℝ => x^2) 2 G := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [Real.norm_eq_abs, show ∀ x : ℝ, |x|^4 = (x^2)^2 from fun x => by rw [← sq_abs x]; ring] using
      (IsGaussian.memLp_id G (↑(4:ℕ)) (by simp)).integrable_norm_pow'
  have H (i : Fin n) : MemLp (X i) 2 P := hl.comp_measurePreserving (ev i)
  have eq : (fun x : V n => ‖x‖^2) ∘ WithLp.toLp 2 = ∑ i, X i := by
    ext x
    simp [X, EuclideanSpace.norm_sq_eq]
  have h2 : (∫ x, ‖x‖^2 ∂stdGaussian (V n)) = n := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    change ∫ x, ((fun x : V n => ‖x‖^2) ∘ WithLp.toLp 2) x ∂P = _
    rw [eq]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (H i).integrable (by norm_num)]
    have hi (i : Fin n) : (∫ x, X i x ∂P) = 1 := by
      rw [← sqG, ← (ev i).map_eq, integral_map (ev i).measurable.aemeasurable (by fun_prop)]
    simp [hi]
  refine ⟨h2, ?_⟩
  have hv : Var[fun x => ‖x‖^2; stdGaussian (V n)] = (n:ℝ)*B := by
    rw [← hmp.map_eq, variance_map (by fun_prop) hmp.measurable.aemeasurable, eq,
      IndepFun.variance_sum (fun i _ => H i)]
    · have h (i : Fin n) : Var[X i; P] = B := by
        unfold B
        rw [← (ev i).map_eq, variance_map (by fun_prop) (ev i).measurable.aemeasurable]
        rfl
      simp [h]
    · have hi : iIndepFun X P := iIndepFun_pi (X := fun _ : Fin n => fun x : ℝ => x^2)
        (μ := fun _ => G) (fun _ => by fun_prop)
      exact fun _ _ _ _ h => hi.indepFun h
  rw [variance_eq_integral (by fun_prop), h2] at hv
  have L : MemLp (fun x : V n => ‖x‖) 2 (stdGaussian (V n)) :=
    (IsGaussian.memLp_id _ _ (by simp)).norm
  have L' : MemLp (fun x : V n => ‖x‖^2) 2 (stdGaussian (V n)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [← pow_mul] using (IsGaussian.memLp_id (stdGaussian (V n)) (↑(4:ℕ))
      (by simp)).integrable_norm_pow'
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  by_cases hn0 : n = 0
  · rw [hn0, Nat.cast_zero]
    exact (sub_nonpos.mpr (sq_nonneg _)).trans (show 0 ≤ B from variance_nonneg _ _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0) : (0:ℝ) < n)
  rw [← hv]
  calc
    _ ≤ ∫ x, (n:ℝ) * (‖x‖^2 - 2*√n*‖x‖ + n) ∂stdGaussian (V n) := by
      rw [integral_const_mul, integral_add _ (integrable_const _),
        integral_sub L.integrable_sq ((L.integrable (by norm_num)).const_mul _),
        integral_const_mul, h2, integral_const, probReal_univ, one_smul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      · change _ ≤ (n:ℝ) - 2*√n*m n + n
        nlinarith [sq_nonneg (√(n:ℝ) - m n)]
      · exact L.integrable_sq.sub ((L.integrable (by norm_num)).const_mul _) 
    _ ≤ _ := by
      refine integral_mono (((L.integrable_sq.sub ((L.integrable (by norm_num)).const_mul
        (2*√n))).add (integrable_const _)).const_mul _) 
        ((L'.sub (memLp_const _)).integrable_sq) fun x => ?_
      change _ ≤ (‖x‖^2 - (n:ℝ))^2
      have hh : (n:ℝ) ≤ (‖x‖ + √n)^2 := by nlinarith [show 0 ≤ ‖x‖ * √n by positivity]
      calc
        _ = (n:ℝ) * (‖x‖ - √n)^2 := by
          congr 1
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
        _ = _ := by rw [← mul_pow, show (‖x‖ + √n)*(‖x‖ - √n) = ‖x‖^2 - n by nlinarith]

-- A quadratic lower bound on the success probability, valid for every t ≥ 0.
-- The two signs of a diagonal entry receive weights 1+s and 1-s.
def pay (D K y t : ℝ) := t * (D - y^2) - t^2*K

lemma quad {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : Integrable g μ) (a b c : ℝ)
    (h : ∀ x, a + b*f x + c*f x^2 ≤ g x) :
    a + b*(∫ x, f x ∂μ) + c*(∫ x, f x^2 ∂μ) ≤ ∫ x, g x ∂μ := by
  have hb := (hf.integrable (by norm_num)).const_mul b
  have hc := hf.integrable_sq.const_mul c
  have H := integral_mono (((integrable_const a).add hb).add hc) hg h
  change (∫ x, a + b*f x + c*f x^2 ∂μ) ≤ _ at H
  rw [integral_add _ hc, integral_add (integrable_const _) hb, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at H
  · exact H
  · exact (integrable_const _).add hb

lemma radial {g : V n → ℝ} (hg : Integrable g (stdGaussian (V n)))
    (D K y t c : ℝ) (ht : 0 ≤ t)
    (h : ∀ r, pay D K (y - c*(‖r‖ - m n)) t ≤ g r) :
    pay (D - c^2*B) K y t ≤ ∫ r, g r ∂stdGaussian (V n) := by
  have H := quad (IsGaussian.memLp_id _ 2 (by simp)).norm hg
    (pay D K (y+c*m n) t) (2*t*c*(y+c*m n)) (-t*c^2)
    (fun r => le_trans (le_of_eq (by simp only [id_eq, pay]; ring)) (h r))
  simp only [id_eq, (chi n).1, ← show (∫ x, ‖x‖ ∂stdGaussian (V n)) = m n from rfl] at H
  apply le_trans _ H
  unfold pay
  have hh := mul_le_mul_of_nonneg_left (chi n).2 (show 0 ≤ t*c^2 by positivity)
  unfold m at hh
  linarith

lemma tilt {g : ℝ → ℝ} (hg : Integrable g G) (D K y t c s : ℝ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : ∀ x b, 0 ≤ b → pay D K (y - c*(x - s*u)) b ≤ g x) :
    pay (D - c^2) (K*(1+s^2)) y t ≤ ∫ x, g x ∂G := by
  have hn : MeasurePreserving (fun x : ℝ => -x) G G :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hg' := hn.integrable_comp_of_integrable hg
  have H := quad (IsGaussian.memLp_id G 2 (by simp)).norm (hg.add hg')
    (2 * pay D (K*(1+s^2)) (y+c*s*u) t) (4*t*c*s*(y+c*s*u)) (-2*t*c^2) (by
      intro x
      simp only [Real.norm_eq_abs, id_eq, Pi.add_apply, Function.comp_apply]
      have hp := mul_nonneg ht (show 0 ≤ 1+s by positivity)
      have hm := mul_nonneg ht (sub_nonneg.mpr hs')
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]
        exact le_trans (le_of_eq (by unfold pay; ring)) (add_le_add (h x _ hp) (h (-x) _ hm))
      · rw [abs_of_nonpos hx]
        exact le_trans (le_of_eq (by unfold pay; ring)) (add_le_add (h x _ hm) (h (-x) _ hp)))
  rw [integral_add' hg hg'] at H
  have hh : ∫ x, (g ∘ fun a => -a) x ∂G = ∫ x, g x ∂G :=
    hn.integral_comp (Homeomorph.neg ℝ).measurableEmbedding g
  rw [hh] at H
  simp only [id_eq, Real.norm_eq_abs, sq_abs, sqG] at H
  unfold pay u at H
  unfold pay
  linarith [show 0 ≤ t*c^2*s^2*(∫ x, |x| ∂G)^2 by positivity]

-- The trial vector has prescribed projection a and squared norm A.
-- We test against any measurable majorant of the event that it beats q+y.
def Good (n : ℕ) (a A q D K : ℝ) : Prop :=
  ∀ (z : V n), ‖z‖ = 1 → ∀ y t : ℝ, 0 ≤ t →
    ∀ g : M n → ℝ, Measurable g → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x v, ⟪z,v⟫ = a → ‖v‖^2 = A → q + y < ⟪x,ten v v⟫ → 1 ≤ g x) →
    pay D K y t ≤ ∫ x, g x ∂stdGaussian (M n)

lemma start (n : ℕ) {R : ℝ} (hr : 0 ≤ R) : Good n 0 0 (-R) (R^2) (R^4) := by
  intro z hz y t ht g hg h h1
  have hn : 0 ≤ ∫ x, g x ∂stdGaussian (M n) := integral_nonneg (μ := stdGaussian (M n)) (fun x => (h x).1)
  unfold pay
  by_cases hy : y < R
  · have he : g = fun _ => 1 := funext fun x => le_antisymm (h x).2
      (h1 x 0 (by simp) (by simp) (by simp [ten, show (WithLp.toLp 2
        (fun _ : Fin n × Fin n => (0:ℝ))) = (0:M n) by rfl]; linarith))
    rw [he, integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (t*R^2 - 1/2), mul_nonneg ht (sq_nonneg y)]
  · exact le_trans (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos ht
      (by nlinarith)) (by positivity))) hn

lemma bTest (x : ℝ) (r s : V n) (d : M n) (a : ℝ) (v : V n) :
    ⟪block (x,r,s,d),ten (joinV a v) (joinV a v)⟫ =
      a^2*x + √2*a*⟪r,v⟫ + ⟪d,ten v v⟫ := by
  have h : row (ten (joinV a v) (joinV a v)) = (√2*a) • v := by
    ext i
    simp [row, ten, joinV]
    field_simp
    nlinarith [congrArg (fun y : ℝ => y*a*v i) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  have h' : col (ten (joinV a v) (joinV a v)) = 0 := by
    ext i
    simp [col, ten, joinV, mul_comm]
  have h'' : tail (ten (joinV a v) (joinV a v)) = ten v v := by
    ext i
    simp [tail,ten,joinV]
  rw [bInner,h,h',h'',inner_zero_right,real_inner_smul_right]
  simp [ten,joinV]
  ring

lemma bounded {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (h x).1] using (h x).2)

lemma direction (hn : 0 < n) (r : V n) : ∃ z : V n, ‖z‖ = 1 ∧ r = ‖r‖ • z := by
  by_cases hr : r = 0
  · exact ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, by simp [hr]⟩
  exact ⟨‖r‖⁻¹ • r, by simp [norm_smul, hr], (smul_inv_smul₀ (norm_ne_zero_iff.mpr hr) r).symm⟩

lemma advance {b A q D K : ℝ} (hn : 0 < n) (H : Good n b A q D K)
    (a s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Good (n+1) a (a^2+A) (q + a^2*s*u + √2*a*b*m n)
      (D - (√2*a*b)^2*B - (a^2)^2) (K*(1+s^2)) := by
  intro z hz y t ht g hg h h1
  let e₀ : V (n+1) := EuclideanSpace.single 0 1
  have he : ‖e₀‖ = ‖z‖ := by simp [e₀,hz]
  obtain ⟨U,hU⟩ := rotate (ℝ ∙ (e₀ - z))ᗮ.reflection
  let F := fun p : ℝ × V n × V n × M n => g (U (block p))
  have hF : Measurable F := hg.comp (U.continuous.measurable.comp blockMP.measurable)
  have fB (p) : F p ∈ Set.Icc (0:ℝ) 1 := h _
  rw [← stdGaussian_map U, integral_map U.continuous.measurable.aemeasurable
    hg.aestronglyMeasurable, ← blockMP.map_eq, integral_map blockMP.measurable.aemeasurable
    (f := fun x => g (U x)) (hg.comp U.continuous.measurable).aestronglyMeasurable]
  have fi : Integrable F (G.prod ((stdGaussian (V n)).prod ((stdGaussian (V n)).prod
      (stdGaussian (M n))))) := bounded hF fB
  rw [integral_prod F fi]
  apply tilt fi.integral_prod_left _ _ _ _ _ _ ht hs hs'
  intro x t' ht'
  have fx : Integrable (fun p => F (x,p))
      ((stdGaussian (V n)).prod ((stdGaussian (V n)).prod (stdGaussian (M n)))) :=
    bounded (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => fB _)
  rw [integral_prod _ fx]
  apply radial fx.integral_prod_left _ _ _ _ _ ht'
  intro r
  have fr : Integrable (fun p => F (x,r,p))
      ((stdGaussian (V n)).prod (stdGaussian (M n))) :=
    bounded (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun _ => fB _)
  rw [integral_prod _ fr]
  refine le_trans (le_of_eq (integral_const (μ := stdGaussian (V n)) _ |>.trans
    (by rw [probReal_univ, one_smul])).symm) (integral_mono (integrable_const _)
      fr.integral_prod_left fun w => ?_)
  obtain ⟨z', hz',hr⟩ := direction hn r
  refine H z' hz' _ _ ht' _ (hF.comp (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) (fun _ => fB _) ?_
  intro d v hv hv' hq
  refine h1 _ ((ℝ ∙ (e₀-z))ᗮ.reflection (joinV a v)) ?_ ?_ ?_
  · conv_lhs => lhs; rw [← Submodule.reflection_sub he]
    rw [LinearIsometryEquiv.inner_map_map]
    simp [e₀, PiLp.inner_apply, joinV]
  · rw [LinearIsometryEquiv.norm_map, ← hv']
    simp [EuclideanSpace.norm_sq_eq, joinV, Fin.sum_univ_succ]
  · rw [hU, bTest, show ⟪r,v⟫ = ‖r‖*b by
      conv_lhs => lhs; rw [hr]
      rw [real_inner_smul_left, hv]]
    linarith

lemma B0 : 0 ≤ B := variance_nonneg _ _

lemma weaken {a A q D K q' D' K' : ℝ} (H : Good n a A q D K)
    (hq : q' ≤ q) (hd : D' ≤ D) (hk : K ≤ K') : Good n a A q' D' K' := by
  intro z hz y t ht g hg h h1
  refine le_trans ?_ (H z hz y t ht g hg h (fun x v hv hv' hq' =>
    h1 x v hv hv' (lt_of_le_of_lt (by linarith) hq')))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub hd le_rfl) ht)
    (mul_le_mul_of_nonneg_left hk (sq_nonneg _))

-- The parabolic profile vanishes at both ends. Its squared mass telescopes.
def p (k j : ℝ) := j*(k-j)
def mass (k j : ℝ) :=
  k^2*j*(j+1)*(2*j+1)/6 - k*j^2*(j+1)^2/2 +
    j*(j+1)*(2*j+1)*(3*j^2+3*j-1)/30

lemma stepMass (k j : ℝ) : mass k (j+1) = p k (j+1)^2 + mass k j := by
  unfold mass p
  ring

lemma pbound {k j : ℝ} (h : 0 ≤ j) (hj : j ≤ k) :
    0 ≤ p k j ∧ p k j ≤ k^2 := by
  unfold p
  constructor
  · exact mul_nonneg h (by linarith)
  · nlinarith [sq_nonneg (k-j)]

lemma stepCost {k a b : ℝ} (ha : 0 ≤ a ∧ a ≤ k^2) (hb : 0 ≤ b ∧ b ≤ k^2) :
    (√2*a*b)^2*B + (a^2)^2 ≤ (1+2*B)*k^8 := by
  have ha' := pow_le_pow_left₀ ha.1 ha.2 2
  have hb' := pow_le_pow_left₀ hb.1 hb.2 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul ha' hb' (sq_nonneg b) (sq_nonneg _)) B0,
    pow_le_pow_left₀ (sq_nonneg a) ha' 2]

def center (k R s r j : ℝ) := -R + (s*u + r)*mass k j - r/2*(p k j ^ 2+j*k^2)

lemma stepCenter {k j R s r : ℝ} (hj : 0 ≤ j) (hj' : j+1 ≤ k)
    (hr : 0 ≤ r) (h : r ≤ √2*m n) :
    center k R s r (j+1) ≤ center k R s r j + p k (j+1)^2*s*u +
      √2*p k (j+1)*p k j*m n := by
  have ha := (pbound (by linarith : 0 ≤ j+1) hj').1
  have hb := (pbound hj (by linarith : j ≤ k)).1
  have hd : (p k (j+1) - p k j)^2 ≤ k^2 := by
    rw [sq_le_sq]
    exact abs_le.mpr ⟨by unfold p; linarith [le_abs_self k],
      by unfold p; linarith [le_abs_self k]⟩
  unfold center
  rw [stepMass]
  linarith only [mul_le_mul_of_nonneg_left hd hr,
    mul_le_mul_of_nonneg_right h (mul_nonneg ha hb)]

lemma build {k R s r : ℝ} (hn : 0 < n) (hr : 0 ≤ R) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hr' : 0 ≤ r) (hm : ∀ i : ℕ, n ≤ i → r ≤ √2*m i)
    (j : ℕ) (hj : (j:ℝ) ≤ k) :
    Good (n+j) (p k j) (mass k j) (center k R s r j)
      (R^2 - j*((1+2*B)*k^8)) (R^4*(1+s^2)^j) := by
  induction j with
  | zero => simpa [p, mass, center] using start n hr
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    rw [Nat.cast_succ, stepMass, pow_succ (1+s^2) j, ← mul_assoc (R^4)]
    have ha := pbound (by positivity : 0 ≤ (j:ℝ)+1) hj
    have hb := pbound (by positivity : 0 ≤ (j:ℝ)) (by linarith : (j:ℝ) ≤ k)
    exact weaken (advance (by omega) (ih (by linarith)) _ s hs hs')
      (stepCenter (by positivity) hj hr' (hm _ (by omega)))
      (by linarith only [stepCost ha hb]) le_rfl

def W := 2+2*B
def C := (4+60*(1+W))/u

lemma Wpos : 0 < W := by unfold W; linarith [B0]

lemma Cpos : 0 < C := div_pos (by linarith [Wpos]) upos

lemma radius {L : ℝ} (hl : 2 ≤ L) (hb : B ≤ L^2) (hn : L^6-L^2 ≤ (n:ℝ)) :
    L^3 - 2/L ≤ m n := by
  have hm : 0 ≤ m n := integral_nonneg (fun _ => norm_nonneg _)
  have hp : 0 < L := by linarith
  by_contra! h
  have h1 : m n < L^3 := by linarith [show 0 < 2/L by positivity]
  have h2 := mul_lt_mul_of_pos_right h (show 0 < L^3 by positivity)
  rw [sub_mul, show 2/L*L^3 = 2*L^2 by field_simp] at h2
  linarith [mul_le_mul_of_nonneg_left h1.le hm, (chi n).2]

lemma target {L : ℝ} (hl : 2 ≤ L) :
    √2 * L^3 * mass (L^2) (L^2) ≤
      center (L^2) (W*L^9) (C/L) (√2*(L^3-2/L)) (L^2) := by
  have hp : 0 < L := by linarith
  have h2 : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ha : L^10/60 ≤ mass (L^2) (L^2) := by
    unfold mass
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 8
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg L), sq_nonneg L]
  have hh : 60*(1+W)/L ≤ C/L*u - √2*(2/L) := by
    have e : C*u = 4+60*(1+W) := div_mul_cancel₀ _ upos.ne'
    field_simp
    linarith
  have ht := mul_le_mul hh ha (by positivity) ((div_nonneg (by linarith [Wpos]) hp.le).trans hh)
  rw [show 60*(1+W)/L*(L^10/60) = (1+W)*L^9 by field_simp] at ht
  have hv : √2*(L^3-2/L) ≤ 2*L^3 :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  unfold center
  rw [show p (L^2) (L^2) = 0 by simp [p]]
  linarith only [ht, mul_le_mul_of_nonneg_right hv (show 0 ≤ L^6 by positivity)]

lemma cost {L : ℝ} (hl : 2 ≤ L) :
    (W*L^9)^2/2 ≤ (W*L^9)^2 - L^2*((1+2*B)*(L^2)^8) := by
  unfold W
  linarith only [mul_nonneg (sq_nonneg B) (show 0 ≤ L^18 by positivity),
    mul_nonneg B0 (show 0 ≤ L^18 by positivity), show 0 ≤ L^18 by positivity]

lemma expBound (l : ℕ) (hl : 2 ≤ (l:ℝ)) :
    (1+(C/l)^2)^(l^2) ≤ Real.exp (C^2) := by
  have hp : (0:ℝ) < l := by linarith
  calc
    _ ≤ (Real.exp ((C/l)^2))^(l^2) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((C/l)^2)]) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      field_simp

-- In dimension l^6 use l^2 coordinates and a bias C/l on each diagonal.
lemma uniform (l : ℕ) (hl : 2 ≤ (l:ℝ)) (hb : B ≤ (l:ℝ)^2) (hc : C ≤ (l:ℝ)) :
    let L : ℝ := l
    let R := W*L^9
    Good (l^6) 0 (mass (L^2) (L^2)) (√2*L^3*mass (L^2) (L^2))
      (R^2/2) (R^4*Real.exp (C^2)) := by
  intro L R
  have hp : 0 < L := by unfold L; linarith
  have hh : L^2 < L^6 := by
    have hu : 1 < L := by unfold L; linarith
    exact pow_lt_pow_right₀ hu (by decide)
  have hh' : l^2 < l^6 := by unfold L at hh; exact_mod_cast hh
  have hm (i : ℕ) (hi : l^6-l^2 ≤ i) : √2*(L^3-2/L) ≤ √2*m i := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply radius hl hb
    have hi' : l^6 ≤ i+l^2 := by omega
    rw [sub_le_iff_le_add]
    exact_mod_cast hi'
  have hr : 0 ≤ √2*(L^3-2/L) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_iff₀ hp]
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 4
    unfold L
    linarith
  have H := build (show 0 < l^6-l^2 by omega) (show 0 ≤ R by
    exact mul_nonneg Wpos.le (by positivity)) (div_nonneg Cpos.le hp.le)
    ((div_le_one hp).mpr hc) hr hm (l^2) (k := L^2) (by simp [L])
  rw [Nat.sub_add_cancel hh'.le, Nat.cast_pow, show p (l^2:ℝ) (l^2) = 0 by simp [p]] at H
  exact weaken H (target hl) (cost hl) (mul_le_mul_of_nonneg_left (expBound l hl) (by positivity))

lemma spectral (x : M (n+1)) (h : -2 < goeSmallestEigenvalue n x) :
    (goeMatrix (n+1) x + (1 + 1)).PosSemidef := by
  let A := goeMatrix (n+1) x
  have H : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (goeMatrix_isSymm _ _)
  have he (i : Fin (n+1)) : -2 ≤ H.eigenvalues i :=
    h.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues : Fin (n+1) → ℝ) +
      (1+1)).PosSemidef := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_add]
    apply Matrix.PosSemidef.diagonal
    intro i
    simp
    linarith [he i]
  change (A + (1+1)).PosSemidef
  conv => arg 1; lhs; rw [H.spectral_theorem]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary),
    ← map_add, ← map_add, Unitary.conjStarAlgAut_apply]
  exact hd.mul_mul_conjTranspose_same _

lemma matrixDot (x : M n) (v : V n) :
    v.ofLp ⬝ᵥ (matrixOfCoords n x) *ᵥ v.ofLp = ⟪x,ten v v⟫ := by
  simp only [Matrix.mulVec, dotProduct, matrixOfCoords, Matrix.of_apply, PiLp.inner_apply,
    ten, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

lemma bound (x : M (n+1)) (h : -2 < goeSmallestEigenvalue n x) (v : V (n+1)) :
    ⟪-x,ten v v⟫ ≤ √(2*((n+1:ℕ):ℝ))*‖v‖^2 := by
  have hh := (spectral x h).dotProduct_mulVec_nonneg v.ofLp
  have hv : star v.ofLp = v.ofLp := by ext; simp
  rw [hv, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_add, goeMatrix, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
    dotProduct_add, Matrix.mulVec_transpose, dotProduct_comm v.ofLp (_ ᵥ* _),
    ← Matrix.dotProduct_mulVec, matrixDot] at hh
  have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ← sq]
  rw [hvv] at hh
  rw [inner_neg_left]
  have hp : 0 < √(2*((n+1:ℕ):ℝ)) := by positivity
  rw [smul_eq_mul, ← div_eq_inv_mul, ← neg_le_iff_add_nonneg', ← neg_div, div_le_iff₀ hp] at hh
  linarith

lemma circle : semicircleIntegral (fun _ => 1) = 1 := by
  unfold semicircleIntegral semicircleDensity
  simp only [one_mul]
  have e : (fun t : ℝ => if |t| ≤ 2 then √(4-t^2)/(2*Real.pi) else 0) =
      Set.indicator (Set.Icc (-2) 2) (fun t : ℝ => (1/Real.pi)*√(1-(t/2)^2)) := by
    ext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
    split
    · rw [show 4-t^2 = 2^2*(1-(t/2)^2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    · rfl
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x : ℝ => √(1-x^2)) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [integral_sqrt_one_sub_sq]
  field_simp [Real.pi_pos]

def bad (n : ℕ) : Set (M n) := ⋃ v : V n, {x : M n | √(2*(n:ℝ))*‖v‖^2 < ⟪x,ten v v⟫}
def test (n : ℕ) := (bad n).indicator (fun _ => (1:ℝ))

lemma testM (n : ℕ) : Measurable (test n) := by
  have ho : IsOpen (bad n) := isOpen_iUnion (fun v =>
    isOpen_lt continuous_const (continuous_id.inner continuous_const))
  exact measurable_const.indicator ho.measurableSet

lemma testB (n : ℕ) (x : M n) : test n x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ bad n <;> simp [test, hx]

lemma cap (n : ℕ) : thresholdedSpectralExpectation n (-2) (fun _ => 1) ≤
    1 - ∫ x, test (n+1) x ∂stdGaussian (M (n+1)) := by
  let μ := stdGaussian (M (n+1))
  have hi : Integrable (fun x => test (n+1) (-x)) μ :=
    bounded ((testM _).comp measurable_neg) (fun _ => testB _ _)
  have he : (∫ x, test (n+1) (-x) ∂μ) = ∫ x, test (n+1) x ∂μ := by
    conv_rhs => rw [show μ = μ.map (LinearIsometryEquiv.neg ℝ) from (stdGaussian_map _).symm]
    rw [integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
      (testM _).aestronglyMeasurable]
    rfl
  have hI : Integrable (fun x => ((n:ℝ)+1)*(1-test (n+1) (-x))) μ :=
    ((integrable_const _).sub hi).const_mul _
  unfold thresholdedSpectralExpectation
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ hI ?_)
    (by positivity)) ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.zero_apply, goeSpectralSum]
    split <;> simp
    positivity
  · refine Eventually.of_forall fun x => ?_
    dsimp only
    split
    · next hx =>
      have hh : -x ∉ bad (n+1) := by
        intro hbad
        obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hbad
        exact (bound x hx v).not_gt hv
      simp [goeSpectralSum,test,hh]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (testB _ _).2)
  · rw [integral_const_mul, integral_sub (integrable_const _) hi, he, integral_const,
      probReal_univ, one_smul, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

def gap := 1/(16*Real.exp (C^2))

lemma payoff {R : ℝ} (hR : 0 < R) :
    pay (R^2/2) (R^4*Real.exp (C^2)) 0 (1/(4*R^2*Real.exp (C^2))) = gap := by
  unfold pay gap
  field_simp
  ring

lemma fail (l : ℕ) (hl : 2 ≤ (l:ℝ)) (hb : B ≤ (l:ℝ)^2) (hc : C ≤ (l:ℝ)) :
    gap ≤ ∫ x, test (l^6) x ∂stdGaussian (M (l^6)) := by
  have hp : (0:ℝ) < l := by linarith
  have hp' : 0 < l^6 := pow_pos (Nat.cast_pos.mp hp) _
  let R := W*(l:ℝ)^9
  have hR : 0 < R := mul_pos Wpos (by positivity)
  rw [← payoff hR]
  refine uniform l hl hb hc (EuclideanSpace.single ⟨0,hp'⟩ 1) (by simp)
    _ _ (by positivity) _ (testM _) (testB _) ?_
  intro x v _ hv hq
  have h : x ∈ bad (l^6) := by
    refine Set.mem_iUnion.mpr ⟨v, ?_⟩
    change √(2*((l^6:ℕ):ℝ))*‖v‖^2 < _
    rw [hv, Nat.cast_pow, Real.sqrt_mul (by norm_num),
      show (l:ℝ)^6 = ((l:ℝ)^3)^2 by ring, Real.sqrt_sq (by positivity)]
    simpa using hq
  simp [test,h]

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_288165 Filter MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288165.main) := by
  intro h
  have ht := h (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩ (-2)
  rw [if_pos le_rfl, circle] at ht
  have hg : 0 < gap := by unfold gap; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (lt_mem_nhds (show 1-gap < 1 by linarith)))
  obtain ⟨l,hl⟩ := exists_nat_gt (2 + B + C + N)
  have hc := Cpos
  have hb := B0
  have h1 : 2 ≤ (l:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have h2 : N < l := by exact_mod_cast (show (N:ℝ) < l by linarith)
  have h3 : l ≤ l^6 := Nat.le_self_pow (by decide) _
  have hh := hN (l^6-1) (by omega)
  change 1-gap < thresholdedSpectralExpectation _ _ _ at hh
  have hd := hh.trans_le (cap (l^6-1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l^6)] at hd
  linarith [fail l h1 (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    (by linarith [Nat.cast_nonneg (α := ℝ) N])]
