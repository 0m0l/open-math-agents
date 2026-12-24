import OMAStatements.S_mo_471978

open OMA.S_mo_471978 MeasureTheory Matrix Set
open scoped ContDiff
noncomputable section
namespace OMA_Helpers
abbrev V := Fin 3
abbrev D := E 3
abbrev B := E 2
def U := {x : D | x 0 < 1}
def H := {x : D | 0 < x 0}
lemma op : IsOpen U := isOpen_lt (continuous_apply _) continuous_const

lemma hm : MeasurableSet H :=
  (isOpen_lt continuous_const (continuous_apply (0 : V))).measurableSet

def ins (i : V) (y : B) (t : ℝ) : D := i.insertNth (α := fun _ => ℝ) t y
-- Integrate the restriction of a test function to the plane x 0 = 0.
def tr (ψ : D → ℝ) := ∫ y : B, ψ (ins 0 y 0)

variable {ψ : D → ℝ}

lemma dt (h : Test U ψ) (i : V) : Test U (partialAt i ψ) := by
  refine ⟨(h.1.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

lemma cut (h : Test U ψ) (f : D → ℝ) :
    (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun m => hx (h.2.2 m)), mul_zero]

lemma splitInt (i : V) {f : D → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ y : B, ∫ t : ℝ, f (ins i y t) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : V => ℝ) i).symm
  rw [← e.integral_comp' f]
  exact integral_prod_symm (μ := volume) (ν := volume)
    (fun z : ℝ × B => f (ins i z.2 z.1)) (e.integrable_comp_of_integrable hf)

lemma lineC (i : V) (y : B) : ContDiff ℝ ∞ (ins i y) := by
  apply contDiff_pi.mpr
  intro j
  by_cases e : j = i
  · subst j
    simp [ins]
    exact contDiff_id
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    simp [ins]
    exact contDiff_const

lemma lineK (h : Test U ψ) (i : V) (y : B) : HasCompactSupport (ψ ∘ ins i y) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport ψ) from h.2.1).image (continuous_apply i))
  intro t ht
  exact ⟨ins i y t, subset_tsupport ψ ht, by simp [ins]⟩

lemma lineD (h : Test U ψ) (i : V) (y : B) (t : ℝ) :
    HasDerivAt (ψ ∘ ins i y) (partialAt i ψ (ins i y t)) t := by
  apply (h.1.differentiable (by simp) (ins i y t)).hasFDerivAt.comp_hasDerivAt t
    (f' := (Pi.single i 1 : D))
  apply hasDerivAt_pi.mpr
  intro j
  by_cases e : j = i
  · subst j
    simpa [ins] using hasDerivAt_id' t
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    simpa [ins, Pi.single_apply, Fin.succAbove_ne] using hasDerivAt_const t (y k)

lemma lineZ (h : Test U ψ) (i : V) (y : B) :
    (∫ t, partialAt i ψ (ins i y t)) = 0 := by
  apply integral_eq_zero_of_hasDerivAt_of_integrable (lineD h i y)
  · exact ((dt h i).1.continuous.comp (lineC i y).continuous).integrable_of_hasCompactSupport
      (lineK (dt h i) i y)
  · exact (h.1.continuous.comp (lineC i y).continuous).integrable_of_hasCompactSupport (lineK h i y)

lemma full (h : Test U ψ) (i : V) : (∫ x, partialAt i ψ x) = 0 := by
  rw [splitInt i ((dt h i).1.continuous.integrable_of_hasCompactSupport (dt h i).2.1)]
  simp [lineZ h]

lemma half (h : Test U ψ) (i : V) :
    (∫ x in H, partialAt i ψ x) = if i = 0 then -tr ψ else 0 := by
  have hi : Integrable (partialAt i ψ) :=
    (dt h i).1.continuous.integrable_of_hasCompactSupport (dt h i).2.1
  rw [← integral_indicator hm, splitInt i (hi.indicator hm)]
  by_cases e : i = 0
  · subst i
    rw [if_pos rfl, tr, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    have d : deriv (ψ ∘ ins 0 y) = fun t => partialAt 0 ψ (ins 0 y t) :=
      funext fun t => (lineD h 0 y t).deriv
    have a := (lineK h 0 y).integral_Ioi_deriv_eq
      ((h.1.comp (lineC 0 y)).of_le (by simp)) 0
    rw [d, ← integral_indicator measurableSet_Ioi] at a
    simpa [indicator,H,ins] using a
  · rw [if_neg e]
    suffices ∀ y : B, (∫ t, H.indicator (partialAt i ψ) (ins i y t)) = 0 by
      simp [this]
    intro y
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm e)
    have z (t : ℝ) : ins i y t 0 = y k := by
      rw [← hk]
      simp [ins]
    by_cases v : 0 < y k <;> simp [indicator, H, z, v, lineZ h]

def P (c : ℝ) (f : ℝ → ℝ) (x : D) := c + H.indicator (fun x : D => f (x 0)) x
def d (i : V) (f : ℝ → ℝ) (t : ℝ) : ℝ := if i = 0 then f t else 0

lemma ll (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ) : Lloc U p (P c f) := by
  intro K _ hk
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  have hc : Continuous (fun x : D => f (x 0)) := hf.comp (continuous_apply _)
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have m : MemLp (fun x : D => f (x 0)) (ENNReal.ofReal p) (volume.restrict K) :=
    MemLp.of_bound hc.aestronglyMeasurable b (by
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hb x hx)
  exact (memLp_const c).add (m.indicator hm)

lemma expandP (h : Test U ψ) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in U, P c f x * ψ x) =
    c * (∫ x, ψ x) + ∫ x in H, f (x 0) * ψ x := by
  rw [cut h, ← integral_indicator hm, ← integral_const_mul]
  have hi : Integrable (fun x : D => f (x 0) * ψ x) :=
    ((hf.comp (continuous_apply _)).mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left
  rw [← integral_add ((h.1.continuous.integrable_of_hasCompactSupport h.2.1).const_mul c)
    (hi.indicator hm)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ H <;> simp [P,hx,add_mul]

lemma dc (i : V) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (d i f) := by
  unfold d
  by_cases e : i = 0
  · simpa only [if_pos e] using hf
  · simp only [if_neg e]
    exact contDiff_const

lemma wp (c : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : f 0 = 0) (der : ∀ t, HasDerivAt f (g t) t) (i : V) :
    Weak U i (P c f) (P 0 (d i g)) := by
  intro ψ h
  have F : Test U (fun x => f (x 0) * ψ x) :=
    ⟨(hf.comp (contDiff_apply ℝ ℝ 0)).mul h.1, h.2.1.mul_left,
      (tsupport_mul_subset_right (f := fun x : D => f (x 0)) (g := ψ)).trans h.2.2⟩
  have e := half F i
  have E : partialAt i (fun x => f (x 0) * ψ x) =
      fun x => d i g (x 0) * ψ x + f (x 0) * partialAt i ψ x := by
    funext x
    have l := (der (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
    unfold partialAt
    change fderiv ℝ ((f ∘ fun x : D => x 0) * ψ) x _ = _
    rw [(l.mul (h.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    by_cases e : i = 0 <;> simp [e, d, Ne.symm, smul_eq_mul]
    ring
  rw [E, integral_add] at e
  · rw [expandP h _ (dc i hg).continuous, expandP (dt h i) _ hf.continuous, full h]
    simp [tr, ins, z] at e
    simpa using eq_neg_of_add_eq_zero_left e
  · exact (((dc i hg).continuous.comp (continuous_apply _)).mul h.1.continuous).integrable_of_hasCompactSupport
      h.2.1.mul_left |>.integrableOn
  · exact ((hf.continuous.comp (continuous_apply _)).mul (dt h i).1.continuous).integrable_of_hasCompactSupport
      (dt h i).2.1.mul_left |>.integrableOn

def ρ := P 1 (fun t => t^2)
lemma dz (f : ℝ → ℝ) : d 0 f = f := by ext; simp [d]

-- The third derivative in coordinate zero acts by twice the integral on the plane.
-- A locally integrable representative would vanish almost everywhere off that plane.
lemma bad (w : Wloc U 1 3 ρ) : False := by
  obtain ⟨a,ha,wa⟩ := w.2 0
  obtain ⟨b,hb,wb⟩ := wa.2 0
  obtain ⟨c,hc,wc⟩ := wb.2 0
  have h1 : Weak U 0 ρ (P 0 (fun t => 2*t)) := by
    simpa [dz, ρ] using wp 1 (f := fun t => t^2) (g := fun t => 2*t)
      (by fun_prop) (by fun_prop) (by norm_num) (fun t => by simpa using (hasDerivAt_pow 2 t)) 0
  have h2 : Weak U 0 (P 0 (fun t => 2*t)) (P 0 (fun _ => 2)) := by
    simpa [dz] using wp 0 (f := fun t => 2*t) (g := fun _ => 2)
      (by fun_prop) (by fun_prop) (by norm_num) (fun t => by simpa using (hasDerivAt_id' t).const_mul 2) 0
  have eq (ψ) (h : Test U ψ) : (∫ x in U, c x * ψ x) = 2 * tr ψ := by
    have j := dt h 0
    rw [hc ψ h, hb _ j, ha _ (dt j 0), ← h1 _ (dt j 0), ← h2 _ j,
      expandP j _ continuous_const, integral_const_mul, half h]
    simp
  let S := U ∩ {x : D | x 0 ≠ 0}
  have os : IsOpen S := op.inter (isOpen_ne_fun (continuous_apply _) continuous_const)
  have lc : LocallyIntegrableOn c S volume := by
    apply (locallyIntegrableOn_iff os.isLocallyClosed).2
    intro K k hk
    have m : Lloc U 1 c := wc
    simpa [IntegrableOn, ← memLp_one_iff_integrable] using m K (k.trans inter_subset_left) hk
  have ac := os.ae_eq_zero_of_integral_contDiff_smul_eq_zero lc (by
    intro ψ hd hk hs
    have v := eq ψ ⟨hd,hk,hs.trans inter_subset_left⟩
    have e (y : B) : ψ (ins 0 y 0) = 0 :=
      image_eq_zero_of_notMem_tsupport fun m => (hs m).2 (by simp [ins])
    simp [tr,e] at v
    simpa [smul_eq_mul, mul_comm] using (cut ⟨hd,hk,hs.trans inter_subset_left⟩ c).symm.trans v)
  have av : ∀ᵐ x ∂volume.restrict U, c x = 0 := by
    rw [ae_restrict_iff' op.measurableSet]
    have hy : ∀ᵐ x : D, x 0 ≠ 0 :=
      compl_mem_ae_iff.mpr (Measure.pi_hyperplane (fun _ : V => (volume : Measure ℝ)) 0 0)
    filter_upwards [ac,hy] with x hx h0 hu using hx ⟨hu,h0⟩
  obtain ⟨ψ,hs,hk,hd,hr,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (op.mem_nhds (show (0 : D) ∈ U by simp [U]))
  have pos : 0 < tr ψ := by
    have co : Continuous (fun y : B => ψ (ins 0 y 0)) :=
      hd.continuous.comp (continuous_const.finInsertNth 0 continuous_id)
    apply co.integral_pos_of_hasCompactSupport_nonneg_nonzero
    · apply HasCompactSupport.of_support_subset_isCompact
        ((show IsCompact (tsupport ψ) from hk).image (show Continuous (fun x : D => fun j : Fin 2 => x j.succ) by fun_prop))
      intro y hy
      exact ⟨ins 0 y 0, subset_tsupport ψ hy, by ext j; simp [ins]⟩
    · intro y
      exact (hr (mem_range_self _)).1
    · have ez : ins 0 0 0 = 0 := by ext j; cases j using Fin.cases <;> simp [ins]
      exact (show ψ (ins 0 0 0) ≠ 0 by rw [ez,h0]; norm_num)
  have z := eq ψ ⟨hd,hk,hs⟩
  have ze : (∫ x in U, c x * ψ x) = 0 := by
    exact integral_eq_zero_of_ae (av.mono fun x hx => by simp [hx])
  linarith

-- The top form A is the metric volume form, with density ρ.
def G (x : D) : Matrix V V ℝ := diagonal fun i => if i = 0 then ρ x ^ 2 else 1
def A : Form 3 3 := fun x => ρ x • detRowAlternating

lemma rho_pos (x : D) : 1 ≤ ρ x := by
  simp only [ρ, P, indicator]
  split <;> nlinarith

lemma detG (x : D) : (G x).det = ρ x ^ 2 := by
  simp [G, det_diagonal]

lemma bd : ∃ L : ℝ, 1 < L ∧ ∀ᵐ x ∂volume.restrict U, (G x).IsSymm ∧ ∀ v : D,
    L⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((G x) *ᵥ v) ∧ v ⬝ᵥ ((G x) *ᵥ v) ≤ L * (v ⬝ᵥ v) := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [ae_restrict_mem op.measurableSet] with x hx
  refine ⟨isSymm_diagonal _, fun v => ?_⟩
  have h : ρ x ≤ 2 := by
    change x 0 < 1 at hx
    by_cases h0 : 0 < x 0
    · rw [ρ, P, indicator_of_mem (show x ∈ H from h0)]
      nlinarith
    · rw [ρ, P, indicator_of_notMem (show x ∉ H from h0)]
      norm_num
  have lo : 1 ≤ ρ x ^ 2 := by nlinarith [rho_pos x]
  have up : ρ x ^ 2 ≤ 4 := by nlinarith [rho_pos x]
  simp [G, dotProduct, mulVec_diagonal, Fin.sum_univ_succ]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right lo (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right up (sq_nonneg (v 0)),sq_nonneg (v 1),sq_nonneg (v 2)]

lemma reg (c : ℝ) (f g r : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hr : ContDiff ℝ ∞ r) (z : f 0 = 0) (z' : g 0 = 0)
    (a : ∀ t, HasDerivAt f (g t) t) (b : ∀ t, HasDerivAt g (r t) t) (p : ℝ) :
    Wloc U p 2 (P c f) := by
  refine ⟨ll _ hf.continuous _, fun i => ⟨_, wp c hf hg z a i, ll _ (dc i hg).continuous _,
    fun j => ⟨_, wp 0 (dc i hg) (dc i hr) (by simp [d,z']) ?_ j, ?_⟩⟩⟩
  · intro t
    by_cases e : i = 0
    · simpa [e,dz] using b t
    · unfold d
      simp only [if_neg e]
      exact hasDerivAt_const _ _
  · exact ll _ (dc j (dc i hr)).continuous _

lemma wg (p : ℝ) (i j : V) : Wloc U p 2 (fun x => G x i j) := by
  have ct (c : ℝ) : Wloc U p 2 (fun _ => c) := by
    rw [show (fun _ : D => c) = P c (fun _ => 0) by ext; simp [P, indicator]]
    exact reg c (fun _ => 0) (fun _ => 0) (fun _ => 0)
      contDiff_const contDiff_const contDiff_const rfl rfl
      (fun t => hasDerivAt_const _ _) (fun t => hasDerivAt_const _ _) p
  by_cases e : i = j
  · subst j
    by_cases e : i = 0
    · simp only [G,diagonal_apply_eq,if_pos e]
      rw [show (fun x => ρ x ^ 2) = P 1 (fun t => (1+t^2)^2-1) by
        ext x; simp [ρ,P,indicator]; split <;> ring]
      apply reg _ _ (fun t => 4*t*(1+t^2)) (fun t => 4+12*t^2) (by fun_prop)
        (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
      · intro t
        apply ((((hasDerivAt_pow 2 t).const_add 1).pow 2).sub_const 1).congr_deriv
        norm_num
        ring
      · intro t
        apply (((hasDerivAt_id' t).const_mul 4).mul ((hasDerivAt_pow 2 t).const_add 1)).congr_deriv
        norm_num
        ring
    · simpa only [G,diagonal_apply_eq,if_neg e] using ct 1
  · simpa only [G, diagonal_apply_ne _ e] using ct 0

abbrev M := Matrix V V ℝ
def R (J : Idx 3 3) := ((1 : M).submatrix J id).det
lemma cf (J : Idx 3 3) (x : D) : coeff A J x = ρ x * R J := by
  change ρ x * (Matrix.of (fun i : V => (Pi.single (J i) 1 : D))).det = _
  unfold R
  congr 2
  ext i j
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

lemma sub (N : M) (J L : Idx 3 3) :
    (N.submatrix J L).det = R J * N.det * ((1 : M).submatrix id L).det := by
  have eq : N.submatrix J L = (1 : M).submatrix J id * N * (1 : M).submatrix id L := by
    have e := Matrix.submatrix_mul (1 : M) N J id id Function.bijective_id
    have f := Matrix.submatrix_mul N (1 : M) J id L Function.bijective_id
    simp only [one_mul, mul_one, submatrix_id_id] at e f
    rw [← e, ← f]
  rw [eq, det_mul, det_mul]
  rfl

lemma z4 (N : M) (J L : Idx 3 4) : (N.submatrix J L).det = 0 := by
  have u := Fintype.not_injective_of_card_lt J (by simp)
  unfold Function.Injective at u
  push Not at u
  obtain ⟨i,j,h,ne⟩ := u
  exact det_zero_of_row_eq ne (by ext k; simp [h])

lemma ca (J : Idx 3 3) : Lloc U 2 (coeff A J) := by
  rw [show coeff A J = (fun x => ρ x * R J) from funext (cf J)]
  intro K h k
  exact (ll 1 (f := fun t => t^2) (by fun_prop) 2 K h k).mul_const _

-- In degree three the density factors cancel in the first equation.
-- All minors in the second equation have four rows and hence vanish.
lemma equations : Equations U G A := by
  intro ψ h
  constructor
  · intro I
    apply Finset.sum_eq_zero
    intro J _
    let C := fun j : V => R J * R J * ((1 : M).submatrix id (vecCons j I)).det
    have e (x : D) : coeff A J x * flux G I ψ J x =
        ∑ j : V, C j * partialAt j ψ x := by
      have hp : 0 < ρ x := lt_of_lt_of_le zero_lt_one (rho_pos x)
      rw [cf, flux, detG, Real.sqrt_sq hp.le, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [sub, det_nonsing_inv, detG, Ring.inverse_eq_inv]
      unfold C
      field_simp
    simp_rw [e]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro j _
      rw [cut (dt h j) (fun _ => C j), integral_const_mul, full h, mul_zero]
    · intro j _
      exact (((dt h j).1.continuous.integrable_of_hasCompactSupport
        (μ := volume) (dt h j).2.1).const_mul _).integrableOn
  · intro I
    refine ⟨fun _ _ _ => 0, fun i J => ⟨MemLp.zero, ?_⟩, by simp⟩
    intro φ _
    have hz (x : D) : flux G I ψ (vecCons i J) x = 0 := by
      unfold flux
      refine mul_eq_zero.mpr (Or.inr ?_)
      apply Finset.sum_eq_zero
      intro j _
      rw [z4, zero_mul]
    simp only [hz, zero_mul, integral_zero, neg_zero]

end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471978.main) := by
  intro h
  have t := (h 3 2 (by decide) (by decide) U op G A (wg _) bd ca equations id).2
    1 le_rfl (by norm_num)
  rw [show coeff A id = ρ by ext x; rw [cf]; simp [R]] at t
  exact bad t
