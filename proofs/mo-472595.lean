import OMAStatements.S_mo_472595
import Mathlib

open OMA.S_mo_472595 MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise NNReal
noncomputable section
variable {d m : ℕ}
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private lemma energy_pos {z : Vec d} (hz : z ≠ 0) : 0 < energy z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private lemma norm_sq_energy (z : Vec d) : ‖z‖ ^ 2 ≤ energy z := by
  have he : 0 ≤ energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) he).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) he, sq_abs]
  exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private def region (d : ℕ) (C R : ℝ) : Set (Mat d) :=
  {A | ‖A‖ ≤ R ∧ Aᵀ = A ∧ ∀ v, C⁻¹ * energy v ≤ quad A v}

private lemma region_compact (C R : ℝ) : IsCompact (region d C R) := by
  refine (isCompact_closedBall (0 : Mat d) R).of_isClosed_subset ?_
    (fun A h => by simpa using h.1)
  refine (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_id).inter ?_)
  change IsClosed {A : Mat d | ∀ v, C⁻¹ * energy v ≤ quad A v}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  unfold quad mulVec dotProduct
  fun_prop

private lemma region_pd {A : Mat d} {C R : ℝ} (hc : 0 < C) (ha : A ∈ region d C R) :
    A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz => ?_⟩
  · simpa [IsHermitian] using ha.2.1
  · simpa [quad] using lt_of_lt_of_le (mul_pos (inv_pos.mpr hc) (energy_pos hz)) (ha.2.2 z)

private def amp (A : Mat d) := ((2 * Real.pi) ^ d * A.det).sqrt⁻¹
private def rate (p : Mat d × Vec d) := quad p.1⁻¹ p.2 / 2

private lemma diff_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (A : E → Mat d) (h : ∀ i j, ContDiffAt ℝ 1 (fun p => A p i j) x) :
    ContDiffAt ℝ 1 (fun p => (A p).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.mul (contDiffAt_prod fun _ _ => h _ _)

private lemma entry_diff (i j : Fin d) :
    ContDiff ℝ 1 (fun A : Mat d => A i j) := by
  let L : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma amp_diff {A : Mat d} (ha : A.PosDef) : ContDiffAt ℝ 1 amp A := by
  have h := ha.det_pos
  exact ((contDiffAt_const.mul (diff_det (fun B => B) fun i j =>
    (entry_diff i j).contDiffAt)).sqrt (by positivity)).inv (by positivity)

private lemma rate_diff {p : Mat d × Vec d} (ha : p.1.PosDef) : ContDiffAt ℝ 1 rate p := by
  have he (i j : Fin d) : ContDiffAt ℝ 1 (fun q : Mat d × Vec d => q.1 i j) p :=
    ((entry_diff i j).comp contDiff_fst).contDiffAt
  have hi (i j : Fin d) : ContDiffAt ℝ 1 (fun q : Mat d × Vec d => q.1⁻¹ i j) p := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine ((diff_det Prod.fst he).inv ha.det_pos.ne').mul
      (diff_det (fun q : Mat d × Vec d => q.1.updateRow j (Pi.single i 1)) fun k l => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffAt_const
    · exact he k l
  have hv (i : Fin d) : ContDiffAt ℝ 1 (fun q : Mat d × Vec d => q.2 i) p := by fun_prop
  unfold rate quad mulVec dotProduct
  exact (ContDiffAt.sum fun i _ => (hv i).mul
    (ContDiffAt.sum fun j _ => (hi i j).mul (hv j))).div_const _

private lemma compact_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsCompact s) {f : E → ℝ} (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨L, t, ht, hL⟩ := (h x hx).exists_lipschitzOnWith
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

private lemma unit_compact (d : ℕ) : IsCompact {z : Vec d | energy z = 1} := by
  refine (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset
    (isClosed_eq (by unfold energy; fun_prop) continuous_const) ?_
  intro z hz
  have h := norm_sq_energy z
  change energy z = 1 at hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  nlinarith

private lemma exp_control {a b c u D : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (ha : 2*c ≤ a) (hd : b - a ≤ D) (hD : 0 ≤ D) :
    Real.exp (-a*u) - Real.exp (-b*u) ≤ D * c⁻¹ * Real.exp (-c*u) := by
  have h : u * Real.exp (-a*u) ≤ c⁻¹ * Real.exp (-c*u) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    calc
      _ = c*u * Real.exp (-a*u) := by ring
      _ ≤ Real.exp (c*u) * Real.exp (-a*u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c*u)]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  calc
    _ ≤ (b-a)*u * Real.exp (-a*u) := by
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((a-b)*u))
        (Real.exp_pos (-a*u)).le
      rw [← Real.exp_add, show (a-b)*u + -a*u = -b*u by ring] at hh
      linarith
    _ ≤ D * (u * Real.exp (-a*u)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hD

private lemma diff_mul {x y a b P Q R S : ℝ} (hx : |x| ≤ P) (hb : |b| ≤ Q)
    (hxy : |x - y| ≤ R) (hab : |a - b| ≤ S) :
    |x*a - y*b| ≤ P*S + R*Q := by
  rw [show x*a - y*b = x*(a-b)+(x-y)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hab (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hxy hb (abs_nonneg _) ((abs_nonneg _).trans hxy))

private lemma scale_rate (A : Mat d) (z : Vec d) (hz : z ≠ 0) :
    rate (A, (lengthE z)⁻¹ • z) * energy z = quad A⁻¹ z / 2 := by
  have h := energy_pos hz
  have he : lengthE z ^ 2 = energy z := Real.sq_sqrt h.le
  have hl : 0 < lengthE z := Real.sqrt_pos.mpr h
  simp only [rate, quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← he]
  field_simp

private lemma weight_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Vec d => Real.exp (-c * energy z)) := by
  simp only [energy, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun _ x => Real.exp (-c*x^2)) (fun _ => integrable_exp_neg_mul_sq hc)

private lemma envelope (d : ℕ) {C : ℝ} (hc : 0 < C) (R : ℝ) :
    ∃ c P L : ℝ, 0 < c ∧ 0 ≤ P ∧ 0 ≤ L ∧
      ∀ A ∈ region d C R, ∀ B ∈ region d C R, ∀ z : Vec d,
        |gaussian A z| ≤ P * Real.exp (-c * energy z) ∧
        |gaussian A z - gaussian B z| ≤ L * ‖A-B‖ * Real.exp (-c * energy z) := by
  have hk := region_compact (d := d) C R
  have hd : ∀ A ∈ region d C R, ContDiffAt ℝ 1 amp A :=
    fun _ h => amp_diff (region_pd hc h)
  obtain ⟨P, hp⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn amp (region d C R) from fun A h => (hd A h).continuousAt.continuousWithinAt)
  obtain ⟨J,hj⟩ := compact_lip hk hd
  have hs := hk.prod (unit_compact d)
  have hr : ∀ p ∈ region d C R ×ˢ {z : Vec d | energy z = 1}, ContDiffAt ℝ 1 rate p :=
    fun _ h => rate_diff (region_pd hc h.1)
  obtain ⟨F,hf⟩ := compact_lip hs hr
  obtain ⟨r,hr0,hrb⟩ := hs.exists_forall_le'
    (show ContinuousOn rate _ from fun p h => (hr p h).continuousAt.continuousWithinAt)
    (a := 0) (by
      rintro ⟨A,z⟩ ⟨ha,hz⟩
      have hn : z ≠ 0 := by
        change energy z = 1 at hz
        intro e
        simp [e,energy] at hz
      have h := (posDef_iff_dotProduct_mulVec.mp (region_pd hc ha).inv).2 hn
      exact div_pos (by simpa [quad] using h) (by norm_num))
  let c := r/2
  have hc' : 0 < c := by unfold c; positivity
  refine ⟨c, |P|, |P| * F * c⁻¹ + J, hc', abs_nonneg _, by positivity, ?_⟩
  intro A ha B hb z
  have hp' : |amp A| ≤ |P| := (Real.norm_eq_abs _ ▸ hp A ha : |amp A| ≤ P).trans (le_abs_self _)
  have hj' := hj.dist_le_mul A ha B hb
  rw [Real.dist_eq, dist_eq_norm] at hj'
  let W := Real.exp (-c * energy z)
  suffices he : |Real.exp (-quad A⁻¹ z / 2)| ≤ W ∧ |Real.exp (-quad B⁻¹ z / 2)| ≤ W ∧
      |Real.exp (-quad A⁻¹ z / 2) - Real.exp (-quad B⁻¹ z / 2)| ≤
        F * ‖A-B‖ * c⁻¹ * W by
    constructor
    · unfold gaussian
      rw [abs_mul]
      exact mul_le_mul hp' he.1 (abs_nonneg _) (abs_nonneg _)
    · exact (diff_mul hp' he.2.1 hj' he.2.2).trans (by unfold W; apply le_of_eq; ring)
  by_cases hz : z = 0
  · simp [hz,W,quad,energy]
    positivity
  let w := (lengthE z)⁻¹ • z
  have hu := energy_pos hz
  have hw : energy w = 1 := by
    have hl : lengthE z ^ 2 = energy z := Real.sq_sqrt hu.le
    simp only [energy,w,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,hl]
    exact inv_mul_cancel₀ hu.ne'
  have hA : 2*c ≤ rate (A,w) := by
    have hh := hrb (A,w) ⟨ha,hw⟩
    unfold c
    linarith
  have hB : 2*c ≤ rate (B,w) := by
    have hh := hrb (B,w) ⟨hb,hw⟩
    unfold c
    linarith
  have hF := hf.dist_le_mul (A,w) ⟨ha,hw⟩ (B,w) ⟨hb,hw⟩
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
    abs_le] at hF
  rw [neg_div, neg_div, ← scale_rate A z hz, ← scale_rate B z hz, ← neg_mul, ← neg_mul]
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  · exact neg_le.mp (by rw [neg_sub]; exact exp_control hc' hu.le hB hF.2 (by positivity))
  · exact exp_control hc' hu.le hA (by linarith) (by positivity)

private lemma sum_int {t : ℝ} {g : Fin d → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (g i) volume 0 t) :
    IntervalIntegrable (fun s => ∑ i, g i s) volume 0 t := by
  rw [show (fun s => ∑ i, g i s) = ∑ i, g i by ext; simp only [Finset.sum_apply]]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => h i)

private lemma quad_average {t C : ℝ} (ht : 0 < t) (A : ℝ → Mat d)
    (hi : ∀ i j, IntervalIntegrable (fun s => A s i j) volume 0 t)
    (v : Vec d) (hl : ∀ s ∈ Set.Icc 0 t, C⁻¹ * energy v ≤ quad (A s) v) :
    C⁻¹ * energy v ≤ quad (fun i j => t⁻¹ * ∫ s in (0 : ℝ)..t, A s i j) v := by
  have hrow (i : Fin d) : IntervalIntegrable (fun s => ∑ j, A s i j * v j) volume 0 t :=
    sum_int fun j => (hi i j).mul_const _
  have hq : IntervalIntegrable (fun s => quad (A s) v) volume 0 t :=
    sum_int fun i => (hrow i).const_mul _
  have hu := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hq hl
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu
  calc
    _ ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, quad (A s) v := (le_inv_mul_iff₀ ht).mpr hu
    _ = _ := by
      unfold quad mulVec dotProduct
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hrow i).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun j _ => (hi i j).mul_const _), mul_left_comm,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const, mul_assoc]

private lemma avg_bound {t B : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc 0 t, |g s| ≤ B) :
    |t⁻¹ * ∫ s in (0 : ℝ)..t, g s| ≤ B := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := g) (C := B) (by
      intro s hs
      rw [Set.uIoc_of_le ht.le] at hs
      rw [Real.norm_eq_abs]
      exact h s (Set.Ioc_subset_Icc_self hs))
  simpa [Real.norm_eq_abs, abs_of_pos ht, mul_comm] using hh

private lemma sigma_bound (S : Matrix (Fin d) (Fin m) ℝ) {C : ℝ} (hc : 0 < C)
    (h : ∀ y : Vec d, quad (S * Sᵀ) y ≤ C * energy y) (i : Fin d) (j : Fin m) :
    |S i j| ≤ C + 1 := by
  have hu := h (Pi.single i 1)
  have he : energy (Pi.single i 1) = 1 := by
    simp [energy, Pi.single_apply]
  rw [he, mul_one, quad, mulVec_single_one, single_one_dotProduct] at hu
  change (S * Sᵀ) i i ≤ C at hu
  simp only [Matrix.mul_apply, transpose_apply, ← sq] at hu
  have hj := Finset.single_le_sum (f := fun k => S i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_abs (S i j)]

private lemma cov_control {T C β : ℝ} (hc : 0 < C)
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ i j, Measurable (fun p => σ p i j))
    (hell : ∀ s ∈ Set.Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)
    (hspace : ∀ s ∈ Set.Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β) :
    ∃ R D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      (∀ x, averageCov σ t x ∈ region d C R) ∧
      ∀ x y, ‖averageCov σ t x - averageCov σ t y‖ ≤ D * lengthE (x-y) ^ β := by
  let U := C+1
  have hU : 0 < U := by unfold U; positivity
  refine ⟨m * (U*U), m * (U*C + C*U), by positivity, ?_⟩
  intro t ht htT
  let A := fun (x : Vec d) (s : ℝ) => σ (s,x) * (σ (s,x))ᵀ
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right htT
  have hS (s) (hs : s ∈ Set.Icc 0 t) (x : Vec d) (i j) : |σ (s,x) i j| ≤ U :=
    sigma_bound _ hc (fun y => (hell s (sub hs) x y).2) i j
  have hA (x : Vec d) (i j) (s) (hs : s ∈ Set.Icc 0 t) : |A x s i j| ≤ m * (U*U) := by
    simp only [A, Matrix.mul_apply, transpose_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      show |σ (s,x) i k * σ (s,x) j k| ≤ U*U by
        rw [abs_mul]; exact mul_le_mul (hS s hs x i k) (hS s hs x j k) (abs_nonneg _) hU.le)
  have hi (x : Vec d) (i j) : IntervalIntegrable (fun s => A x s i j) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
    have hm (k l) : Measurable (fun s : ℝ => σ (s,x) k l) :=
      (hσ k l).comp (measurable_id.prodMk measurable_const)
    have hm' : Measurable (fun s => A x s i j) := by
      simp only [A, Matrix.mul_apply, transpose_apply]
      exact Finset.measurable_fun_sum _ fun k _ => (hm i k).mul (hm j k)
    refine (integrableOn_const (C := (m : ℝ) * (U*U)) measure_Icc_lt_top.ne).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact hA x i j s hs
  constructor
  · intro x
    refine ⟨(Matrix.norm_le_iff (by positivity)).mpr ?_, ?_, fun v =>
      quad_average ht (A x) (hi x) v (fun s hs => (hell s (sub hs) x v).1)⟩
    · intro i j
      rw [Real.norm_eq_abs]
      exact avg_bound ht (hA x i j)
    · ext i j
      have he (s) : A x s j i = A x s i j :=
        congrArg (fun B : Mat d => B i j) (show (A x s)ᵀ = A x s by simp [A])
      change t⁻¹ * (∫ s in (0 : ℝ)..t, A x s j i) = t⁻¹ * ∫ s in (0 : ℝ)..t, A x s i j
      simp only [he]
  · intro x y
    have hn : 0 ≤ lengthE (x-y) := Real.sqrt_nonneg _
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
    rw [Real.norm_eq_abs, Matrix.sub_apply]
    change |t⁻¹ * (∫ s in (0 : ℝ)..t, A x s i j) - t⁻¹ * (∫ s in (0 : ℝ)..t, A y s i j)| ≤ _
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi x i j) (hi y i j)]
    apply avg_bound ht
    intro s hs
    have hd (a b) : |σ (s,x) a b - σ (s,y) a b| ≤ C * lengthE (x-y) ^ β := by
      rw [← Real.norm_eq_abs]
      exact (Matrix.norm_entry_le_entrywise_sup_norm (σ (s,x) - σ (s,y)) (i := a) (j := b)).trans
        (hspace s (sub hs) x y)
    simp only [A, Matrix.mul_apply, transpose_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      diff_mul (hS s hs x i k) (hS s hs y j k) (hd i k) (hd j k)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

private lemma cov_cont {β D : ℝ} {a : Vec d → Mat d} (hb : 0 < β)
    (ha : ∀ x y, ‖a x - a y‖ ≤ D * lengthE (x-y) ^ β) : Continuous a := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hh : Continuous (fun x : Vec d => D * lengthE (x-y) ^ β) := by
    apply continuous_const.mul
    apply Continuous.rpow_const _ (fun _ => Or.inr hb.le)
    unfold lengthE energy
    fun_prop
  exact squeeze_zero (fun x => norm_nonneg _) (fun x => ha x y)
    (by simpa [lengthE, energy, Real.zero_rpow hb.ne'] using hh.tendsto y)

private lemma gauss_cont {a : Vec d → Mat d} (ha : Continuous a)
    (hp : ∀ z, (a z).PosDef) : Continuous (fun z => gaussian (a z) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h1 := (amp_diff (hp z)).continuousAt.comp (ha.continuousAt (x := z))
  have h2 := (rate_diff (p := (a z,z)) (hp z)).continuousAt.comp
    (f := fun x => (a x,x)) ((ha.prodMk continuous_id).continuousAt (x := z))
  simpa only [Function.comp_def, rate, amp, gaussian, neg_div, Pi.mul_def, Pi.neg_def] using h1.mul h2.neg.rexp

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_472595.main := by
  intro d m hd hm T α β hT hα hαβ hβ σ hσ C hC hell hspace f hf hfint hfnonneg hfmass M H hM hH
  obtain ⟨R,D,hD,hs⟩ := cov_control hC σ hσ hell hspace
  obtain ⟨c,P,L,hc,hP,hL,he⟩ := envelope d hC R
  let W := fun z : Vec d => Real.exp (-c * energy z)
  have hw : Integrable W := weight_int hc
  let B := M * (L*D) + H*P
  refine ⟨max H (B * ∫ z, W z), ?_⟩
  intro t ht x y hxy h1
  have hα' : 0 ≤ lengthE (x-y) ^ α := by positivity
  by_cases ht0 : t = 0
  · simp only [density, ht0, if_true]
    exact (hH x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hα')
  obtain ⟨hreg,hl⟩ := hs t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2
  let X := fun (u z : Vec d) => u - Real.sqrt t • z
  let G := fun (u z : Vec d) => gaussian (averageCov σ t (X u z)) z
  let F := fun (u z : Vec d) => f (X u z) * G u z
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg (u z : Vec d) : |G u z| ≤ P * W z :=
    (he _ (hreg (X u z)) _ (hreg (X u z)) z).1
  have hi (u : Vec d) : Integrable (F u) := by
    have hx : Continuous (X u) := by unfold X; fun_prop
    have hh : Continuous (G u) := gauss_cont ((cov_cont (hα.trans hαβ) hl).comp hx)
      (fun z => region_pd hC (hreg (X u z)))
    refine ((hw.const_mul P).const_mul M).mono'
      (((hf.comp hx.measurable).mul hh.measurable).aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [F,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM _) (hg u z) (abs_nonneg _) hM0
  simp only [density, if_neg ht0]
  change |(∫ z, F x z) - ∫ z, F y z| ≤ _
  rw [← integral_sub (hi x) (hi y)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hi x).sub (hi y)).abs
    (hw.const_mul (B * lengthE (x-y) ^ α)) ?_).trans ?_)
  · intro z
    have eq : X x z - X y z = x-y := sub_sub_sub_cancel_right _ _ _
    have hh := hH (X x z) (X y z)
    have hd' := hl (X x z) (X y z)
    rw [eq] at hh hd'
    have hb := hd'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hxy h1 hαβ.le) hD)
    have hg' : |G x z - G y z| ≤ L * (D * lengthE (x-y) ^ α) * W z :=
      (he _ (hreg (X x z)) _ (hreg (X y z)) z).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hL) (Real.exp_pos _).le)
    exact (diff_mul (hM (X x z)) (hg y z) hh hg').trans (by unfold B; apply le_of_eq; ring)
  · rw [integral_const_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hα'
