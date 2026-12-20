import OMAStatements.S_mo_184325
open OMA.S_mo_184325 MeasureTheory Filter Set ComplexConjugate
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OMA_Helpers
variable {n : ℕ}

open Complex
abbrev J (b : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 b)

lemma shear (d : X n) (b : ℝ) :
    MeasurePreserving (fun p : ℝ × X n => (p.1, p.2 + p.1 • d))
      ((J b).prod volume) ((J b).prod volume) :=
  (MeasurePreserving.id (J b)).skew_product (g := fun t x => x + t • d)
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun t => (measurePreserving_add_right volume (t • d)).map_eq)

lemma liftInt {f : X n → ℂ} (hf : LocallyIntegrable f) (d : X n) (b : ℝ)
    {K : Set (X n)} (hk : IsCompact K) :
    Integrable (fun p : ℝ × X n => f (p.2 + p.1 • d)) ((J b).prod (volume.restrict K)) := by
  let L := (fun p : ℝ × X n => p.2 + p.1 • d) '' (Icc 0 b ×ˢ K)
  have hl : IsCompact L := (isCompact_Icc.prod hk).image (by fun_prop)
  have h := (hf.integrableOn_isCompact hl).integrable_indicator hl.measurableSet
  have g := h.comp_snd (J b)
  have m := ((shear d b).integrable_comp g.aestronglyMeasurable).mpr g
  refine (m.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hk.measurableSet)] with p hp
  exact indicator_of_mem (mem_image_of_mem _ (show p ∈ Icc 0 b ×ˢ K from
    ⟨Ioc_subset_Icc_self hp.1, hp.2⟩)) _

lemma pathInt {f : X n → ℂ} (hf : LocallyIntegrable f) (d : X n) :
    ∀ᵐ x, Integrable (fun t => f (x + t • d)) (J 1) := by
  have h (m : ℕ) := (liftInt hf d 1 (isCompact_closedBall (0 : X n) m)).prod_left_ae
  have g := ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_closedBall).mp (h m)
  filter_upwards [g] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x 0)
  exact hx m (Metric.mem_closedBall.mpr hm.le)

lemma testInt {f g : X n → ℂ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun x => f x * g x) := by
  apply ((hf.mul_continuous hg).integrableOn_isCompact hs).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

lemma transInt {f g : X n → ℂ} (hf : LocallyIntegrable f) (d : X n) (b : ℝ)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun p : ℝ × X n => f (p.2 + p.1 • d) * g p.2) ((J b).prod volume) := by
  have h := liftInt hf d b (show IsCompact (tsupport g) from hs)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  have l := h.mul_bdd (hg.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun p => hC p.2)
  rw [← Measure.restrict_univ (μ := J b), Measure.prod_restrict] at l
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero l
  intro p hp
  have hh : p.2 ∉ tsupport g := fun e => hp ⟨mem_univ _,e⟩
  simp [image_eq_zero_of_notMem_tsupport hh]

lemma shiftLI {f : X n → ℂ} (hf : LocallyIntegrable f) (z : X n) :
    LocallyIntegrable (fun x => f (x + z)) := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have h := hk.image (continuous_id.add (continuous_const (y := z)))
  have g := (hf.integrableOn_isCompact h).integrable_indicator h.measurableSet
  apply (((measurePreserving_add_right volume z).integrable_comp g.1).mpr g).integrableOn.congr
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact indicator_of_mem (mem_image_of_mem _ hx) _

def D (d : X n) (g : X n → ℂ) (x : X n) := fderiv ℝ g x d

lemma dc {g : X n → ℂ} (hg : ContDiff ℝ ∞ g) (d : X n) : Continuous (D d g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

lemma weakShift {u f : X n → ℂ} (hu : LocallyIntegrable u) (hf : LocallyIntegrable f)
    (d : X n) (hw : ∀ g : X n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, f x * g x = - ∫ x, u x * D d g x)
    {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ x, u (x + b • d) = u x + ∫ t, f (x + t • d) ∂J b := by
  have li : LocallyIntegrable (fun x => ∫ t, f (x + t • d) ∂J b) :=
    locallyIntegrable_iff.mpr fun K hk => (liftInt hf d b hk).integral_prod_right
  apply ae_eq_of_integral_contDiff_smul_eq (shiftLI hu _) (hu.add li)
  intro φ hφ sφ
  let g := fun x => (φ x : ℂ)
  have hg : ContDiff ℝ ∞ g := ofRealCLM.contDiff.comp hφ
  have hs : HasCompactSupport g := sφ.comp_left (g := Complex.ofReal) (by simp)
  have hD := dc hg d
  have sD : HasCompactSupport (D d g) := hs.fderiv_apply ℝ d
  have tr (t : ℝ) : ∫ x, f (x + t • d) * g x = - ∫ x, u x * D d g (x - t • d) := by
    have e := hw (fun x => g (x - t • d)) (hg.comp (contDiff_id.sub contDiff_const))
      (hs.comp_homeomorph (Homeomorph.subRight (t • d)))
    rw [← integral_add_right_eq_self (fun x => f x * g (x - t • d)) (t • d)] at e
    simpa [D, sub_eq_add_neg, fderiv_comp_add_right] using e
  have hi : Integrable (fun p : ℝ × X n => u p.2 * D d g (p.2 - p.1 • d))
      ((J b).prod volume) := by
    have m := transInt hu d b hD sD
    have r := ((shear (-d) b).integrable_comp m.1).mpr m
    simpa [Function.comp_def, sub_eq_add_neg] using r
  have ft (x : X n) : ∫ t, D d g (x - t • d) ∂J b = g x - g (x - b • d) := by
    have der (t : ℝ) : HasDerivAt (fun s : ℝ => g (x - s • d)) (-D d g (x - t • d)) t := by
      simpa [Function.comp_def,D] using ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id' t).smul_const d).const_sub x))
    have r := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
      (fun t _ => der t) (by exact (show Continuous (fun t : ℝ => -D d g (x - t • d)) by fun_prop).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hb, integral_neg] at r
    simp only [zero_smul,sub_zero] at r
    unfold J
    linear_combination -r
  simp only [Complex.real_smul, mul_comm (φ _ : ℂ), Pi.add_apply, add_mul]
  change ∫ x, u (x + b • d) * g x = ∫ x, u x * g x + (∫ t, f (x + t • d) ∂J b) * g x
  rw [integral_add (testInt hu hg.continuous hs) (testInt li hg.continuous hs)]
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (transInt hf d b hg.continuous hs)]
  simp_rw [tr, integral_neg]
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul, ft, mul_sub]
  have z := testInt (shiftLI hu (b • d)) hg.continuous hs
  have r := ((measurePreserving_add_right volume (-(b • d))).integrable_comp z.1).mpr z
  simp only [Function.comp_def, sub_add_cancel, ← sub_eq_add_neg] at r
  rw [integral_sub (testInt hu hg.continuous hs) r]
  rw [← integral_add_right_eq_self (fun x => u x * g (x - b • d)) (b • d)]
  simp

lemma trunc (f : ℝ → ℂ) {t : ℝ} (ht : t ≤ 1) :
    (∫ s, (Iic t).indicator f s ∂J 1) = ∫ s, f s ∂J t := by
  rw [integral_indicator measurableSet_Iic, J, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, inf_eq_right.mpr ht]

lemma paths {u f : X n → ℂ} (hu : LocallyIntegrable u) (hf : LocallyIntegrable f)
    (d : X n) (hw : ∀ g : X n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, f x * g x = - ∫ x, u x * D d g x) :
    ∀ᵐ x, ∀ᵐ t ∂J 1, u (x + t • d) = u x + ∫ s, f (x + s • d) ∂J t := by
  let F := fun p : ℝ × X n => f (p.2 + p.1 • d)
  let U := fun p : ℝ × X n => u (p.2 + p.1 • d) - u p.2
  have hm : AEStronglyMeasurable F ((J 1).prod volume) :=
    hf.aestronglyMeasurable.comp_snd.comp_quasiMeasurePreserving (shear d 1).quasiMeasurePreserving
  have um : AEStronglyMeasurable U ((J 1).prod volume) :=
    (hu.aestronglyMeasurable.comp_snd.comp_quasiMeasurePreserving
      (shear d 1).quasiMeasurePreserving).sub hu.aestronglyMeasurable.comp_snd
  let G := fun p : ℝ × X n => ∫ s, (Iic p.1).indicator (fun r => hm.mk F (r,p.2)) s ∂J 1
  have mg : Measurable G := by
    apply StronglyMeasurable.measurable
    exact StronglyMeasurable.integral_prod_right' (ν := J 1) ((hm.stronglyMeasurable_mk.comp_measurable
      (show Measurable (fun z : (ℝ × X n) × ℝ => (z.2,z.1.2)) by fun_prop)).indicator
        (measurableSet_le measurable_snd measurable_fst.fst))
  have fe : ∀ᵐ x, ∀ᵐ t ∂J 1, F (t,x) = hm.mk F (t,x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hm.ae_eq_mk)
  have eg : ∀ᵐ x, ∀ t : ℝ, t ≤ 1 → G (t,x) = ∫ s, f (x + s • d) ∂J t := by
    filter_upwards [fe] with x hx
    intro t ht
    unfold G
    rw [trunc _ ht]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)
      (EventuallyEq.symm hx))
  have e : ∀ᵐ p ∂(J 1).prod (volume : Measure (X n)), U p = G p := by
    apply um.ae_eq_mk.trans
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun um.stronglyMeasurable_mk.measurable mg)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod um.ae_eq_mk] with t ht he
    filter_upwards [eg, he, weakShift hu hf d hw ht.1.le] with x hg heq h
    rw [← heq, hg t ht.2]
    exact sub_eq_iff_eq_add'.mpr h
  have r : ∀ᵐ x, ∀ᵐ t ∂J 1, U (t,x) = G (t,x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae e)
  filter_upwards [eg,r] with x hg hr
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with t h ht
  exact sub_eq_iff_eq_add'.mp (h.trans (hg t ht.2))

lemma prodRule {u v f g : ℝ → ℂ} (hf : Integrable f (J 1)) (hg : Integrable g (J 1))
    (hu : ∀ᵐ t ∂J 1, u t = u 0 + ∫ s, f s ∂J t)
    (hv : ∀ᵐ t ∂J 1, v t = v 0 + ∫ s, g s ∂J t)
    (eu : u 1 = u 0 + ∫ s, f s ∂J 1) (ev : v 1 = v 0 + ∫ s, g s ∂J 1) :
    (∫ t, f t * v t + u t * g t ∂J 1) = u 1 * v 1 - u 0 * v 0 := by
  let k := fun p : ℝ × ℝ => f p.1 * g p.2
  let S := {p : ℝ × ℝ | p.1 ≤ p.2}
  have ms : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have a := (hf.mul_prod hg).indicator ms
  have b := (hf.mul_prod hg).indicator ms.compl
  have e : (∫ p, S.indicator k p ∂(J 1).prod (J 1)) +
      (∫ p, Sᶜ.indicator k p ∂(J 1).prod (J 1)) = (∫ t, f t ∂J 1) * ∫ t, g t ∂J 1 := by
    have eq : ∀ p, S.indicator k p + Sᶜ.indicator k p = k p := by
      intro p; by_cases h : p ∈ S <;> simp [h]
    rw [← integral_add a b]
    change (∫ p, S.indicator k p + Sᶜ.indicator k p ∂(J 1).prod (J 1)) = _
    simp_rw [eq]
    rw [integral_prod _ (hf.mul_prod hg)]
    simp [integral_const_mul, integral_mul_const]
  rw [integral_prod_symm _ a, integral_prod _ b] at e
  have r : (∫ t, f t * v t + u t * g t ∂J 1) =
      ∫ t, (f t * v 0 + u 0 * g t) + ((∫ s, S.indicator k (s,t) ∂J 1) +
        ∫ s, Sᶜ.indicator k (t,s) ∂J 1) ∂J 1 := by
    apply integral_congr_ae
    filter_upwards [hu,hv,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ ht
    have q : (∫ s, S.indicator k (s,t) ∂J 1) = (∫ s, f s ∂J t) * g t := by
      rw [← trunc f ht.2, ← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun s => by simp [S,k,indicator,ite_mul]
    have w : (∫ s, Sᶜ.indicator k (t,s) ∂J 1) = f t * ∫ s, g s ∂J t := by
      rw [← trunc g ht.2, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ s ∂J 1, s ≠ t by rw [ae_iff]; simp] with s h
      simp [S,k,indicator, mul_ite, lt_iff_le_and_ne, h]
    rw [q,w,h₁,h₂]
    ring
  erw [r, integral_add ((hf.mul_const (v 0)).add (hg.const_mul (u 0)))
    (a.integral_prod_right.add b.integral_prod_left), integral_add a.integral_prod_right b.integral_prod_left,
    e, integral_add (hf.mul_const _) (hg.const_mul _), integral_mul_const, integral_const_mul, eu, ev]
  ring

lemma balance {P Q : X n → ℂ} (hp : Integrable P) (hq : Integrable Q) (d : X n)
    (h : ∀ᵐ x, (∫ t, Q (x + t • d) ∂J 1) = P (x + d) - P x) : ∫ x, Q x = 0 := by
  have g := hq.comp_snd (J 1)
  have m := ((shear d 1).integrable_comp g.1).mpr g
  have r := integral_congr_ae h
  erw [← integral_integral_swap (f := fun t x => Q (x + t • d)) m, integral_sub
    (((measurePreserving_add_right volume d).integrable_comp hp.1).mpr hp) hp] at r
  simp [integral_add_right_eq_self,J] at r
  exact r

variable {A : X n → ℝ} {j : Fin n}
abbrev Good (A : X n → ℝ) := ∀ K, IsCompact K → MemLp A 2 (volume.restrict K)
abbrev dir (j : Fin n) : X n := EuclideanSpace.single j 1
def F (A : X n → ℝ) (u v : H n) (x : X n) := I * (v x + A x * u x)
lemma li (u : H n) : LocallyIntegrable (fun x => u x) :=
  (Lp.memLp u).locallyIntegrable (by norm_num)
lemma pot (ha : Good A) (u : H n) : LocallyIntegrable (fun x => (A x : ℂ) * u x) :=
  locallyIntegrable_iff.mpr fun K hk =>
    ((ha K hk).ofReal (K := ℂ)).integrable_mul ((Lp.memLp u).restrict K)
lemma lf (ha : Good A) (u v : H n) : LocallyIntegrable (F A u v) :=
  locallyIntegrable_iff.mpr fun _ hk =>
    (((li v).add (pot ha u)).integrableOn_isCompact hk).integrable.const_mul I

lemma weak (ha : Good A) {u v : H n} (h : magneticGraph j A u v)
    (g : X n → ℂ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∫ x, F A u v x * g x = -∫ x, u x * D (dir j) g x := by
  simp only [F,mul_assoc I,add_mul]
  rw [integral_const_mul, integral_add (testInt (li v) hg.continuous hs)
    (testInt (pot ha u) hg.continuous hs), h g hg hs, sub_add_cancel, ← mul_assoc, I_mul_I, neg_one_mul]
  rfl

lemma symmG (ha : Good A) {u v w z : H n} (h : magneticGraph j A u v)
    (l : magneticGraph j A w z) : ⟪v,w⟫_ℂ = ⟪u,z⟫_ℂ := by
  let d := dir j
  let P := fun x => w x * conj (u x)
  let Q := fun x => I * (z x * conj (u x) - w x * conj (v x))
  have ip (a b : H n) : Integrable (fun x => a x * conj (b x)) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b).star
  have iq : Integrable Q := ((ip z u).sub (ip w v)).const_mul I
  have eq : ∀ᵐ x, (∫ t, Q (x + t • d) ∂J 1) = P (x + d) - P x := by
    have lu := lf ha u v
    have lw := lf ha w z
    filter_upwards [paths (li u) lu d (weak ha h), paths (li w) lw d (weak ha l),
      weakShift (li u) lu d (weak ha h) zero_le_one,
      weakShift (li w) lw d (weak ha l) zero_le_one,
      pathInt lu d, pathInt lw d] with x hu hw eu ew iu iw
    have ic : Integrable (fun t => conj (F A u v (x + t • d))) (J 1) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp iu
    have r := prodRule (u := fun t => w (x + t • d)) (v := fun t => conj (u (x + t • d)))
      iw ic (by simpa using hw)
      (by filter_upwards [hu] with t ht; simp [ht,integral_conj])
      (by simpa using ew) (by simp only [zero_smul,add_zero,integral_conj, eu, map_add])
    simp only [one_smul,zero_smul,add_zero] at r
    refine Eq.trans (integral_congr_ae ?_) r
    exact ae_of_all _ fun t => by simp [Q,F]; ring
  have r := balance (P := P) (ip w u) iq d eq
  unfold Q at r
  rw [integral_const_mul, integral_sub (ip z u) (ip w v), mul_eq_zero] at r
  simp only [L2.inner_def,RCLike.inner_apply]
  exact (sub_eq_zero.mp (r.resolve_left I_ne_zero)).symm

lemma maximal (ha : Good A) (u v : H n)
    (h : ∀ a b, magneticGraph j A a b → ⟪b,u⟫_ℂ = ⟪a,v⟫_ℂ) : magneticGraph j A u v := by
  intro g hg hs
  let d := dir j
  let f := fun x => star (g x)
  have hc : ContDiff ℝ ∞ f := conjCLE.contDiff.comp hg
  have hf : HasCompactSupport f := hs.comp_left (g := star) (by simp)
  have hm : MemLp f 2 := hc.continuous.memLp_of_hasCompactSupport hf
  have hd : MemLp (D d f) 2 := (dc hc d).memLp_of_hasCompactSupport (hf.fderiv_apply ℝ d)
  have hp : MemLp (fun x => (A x : ℂ) * f x) 2 := by
    have hk : IsCompact (tsupport f) := hf
    have hh := (memLp_indicator_iff_restrict hk.measurableSet).mpr
      ((ha _ hk).ofReal (K := ℂ))
    have ht : MemLp f ⊤ := hc.continuous.memLp_of_hasCompactSupport hf
    refine (ht.mul' hh (r := 2)).ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport f
    · simp [hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let B := fun x => -I * D d f x - A x * f x
  have mb : MemLp B 2 := (hd.const_mul (-I)).sub hp
  let a := hm.toLp f
  let b := mb.toLp B
  have ea : ∀ᵐ x, a x = f x := hm.coeFn_toLp
  have eb : ∀ᵐ x, b x = B x := mb.coeFn_toLp
  have hab : magneticGraph j A a b := by
    intro k hk sk
    have mk : MemLp k 2 := hk.continuous.memLp_of_hasCompactSupport sk
    have md : MemLp (D d k) 2 := (dc hk d).memLp_of_hasCompactSupport (sk.fderiv_apply ℝ d)
    have ib : ∫ x, f x * D d k x = -∫ x, D d f x * k x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hd.integrable_mul mk)
        (hm.integrable_mul md) (hm.integrable_mul mk)
        (fun x _ => hc.differentiable (by simp) x) (fun x _ => hk.differentiable (by simp) x)
    change (∫ x, b x * k x) = I * (∫ x, a x * D d k x) - _
    rw [integral_congr_ae (show (fun x => b x * k x) =ᵐ[volume] fun x => B x * k x from
      eb.mono fun x e => by simp [e]),
      integral_congr_ae (show (fun x => a x * D d k x) =ᵐ[volume] fun x => f x * D d k x from
      ea.mono fun x e => by simp [e]), ib]
    simp only [B,sub_mul,mul_assoc (-I)]
    erw [integral_sub ((hd.integrable_mul mk).const_mul (-I)) (hp.integrable_mul mk),
      integral_const_mul, neg_mul, mul_neg]
    congr 1
    exact integral_congr_ae (ea.mono fun x e => by simp [e])
  have r := (h a b hab).symm
  simp only [L2.inner_def,RCLike.inner_apply] at r
  have de (x) : D d f x = conj (D d g x) := by
    unfold D f
    rw [fderiv_star]
    rfl
  change (∫ x, v x * g x) = I * (∫ x, u x * D d g x) - _
  refine Eq.trans (integral_congr_ae ?_) (r.trans ?_)
  · filter_upwards [ea] with x e
    simp [e,f]
  rw [← integral_const_mul, ← integral_sub ((testInt (li u) (dc hg d)
    (hs.fderiv_apply ℝ d)).const_mul I) (testInt (pot ha u) hg.continuous hs)]
  apply integral_congr_ae
  filter_upwards [eb] with x e
  rw [e]
  simp only [B,de]
  simp [f]
  ring

lemma unique {v : H n} (h : magneticGraph j A 0 v) : v = 0 := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq (li v) (li 0)
  intro g hg hs
  have r := h (fun x => (g x : ℂ)) (ofRealCLM.contDiff.comp hg)
    (hs.comp_left (g := Complex.ofReal) (by simp))
  have z (f : X n → ℂ) : (∫ x, (0 : H n) x * f x) = 0 := by
    simp
  have z' : (∫ x, (A x : ℂ) * (0 : H n) x * g x) = 0 := by
    simp
  rw [z,z',mul_zero,sub_zero] at r
  simp only [Complex.real_smul, mul_comm (g _ : ℂ), z, r]

def G (j : Fin n) (A : X n → ℝ) : Submodule ℂ (H n × H n) where
  carrier := {p | ∀ a b, magneticGraph j A a b → ⟪b,p.1⟫_ℂ = ⟪a,p.2⟫_ℂ}
  zero_mem' := by intro a b _; simp
  add_mem' := by
    intro x y hx hy a b hab
    simp [inner_add_right,hx a b hab,hy a b hab]
  smul_mem' := by
    intro c x hx a b hab
    simp [inner_smul_right,hx a b hab]

end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_184325.main := by
  intro n j A ha
  have mem (u v : H n) : (u,v) ∈ G j A ↔ magneticGraph j A u v :=
    ⟨maximal ha u v, fun h _ _ h' => symmG ha h' h⟩
  let T := (G j A).toLinearPMap
  have gt : T.graph = G j A := by
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨u,v⟩ h (rfl : u = 0)
    exact unique ((mem _ _).mp h)
  refine ⟨T, ?_, fun u v => gt ▸ mem u v⟩
  have dense : Dense (T.domain : Set (H n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    apply unique (j := j) (A := A)
    apply (mem _ _).mp
    intro a b hab
    have h : (a,b) ∈ T.graph := by rw [gt]; exact (mem _ _).mpr hab
    obtain ⟨x,hx,_⟩ := T.mem_graph_iff.mp h
    change (x : H n) = a at hx
    have ha' : a ∈ T.domain := hx ▸ x.property
    exact (inner_zero_right _).trans ((T.domain.mem_orthogonal v).mp hv a ha').symm
  change T.adjoint = T
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint dense, gt]
  ext ⟨u,v⟩
  rw [Submodule.mem_adjoint_iff]
  simp only [mem, sub_eq_zero]
  exact ⟨maximal ha u v, fun h _ _ h' => symmG ha h' h⟩
