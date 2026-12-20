import OMAStatements.S_mo_248227

-- Random-scale walk from #80450, following Anthony Quas (https://mathoverflow.net/a/248253).
-- Both possible values of the predictable variation occur with probability 1/2.
-- No deterministic normalization can make both close to 1, so we need no moment formula.

namespace MO248227
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_248227

abbrev Ω := ℕ → Bool

noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

noncomputable def P : Measure Ω := Measure.infinitePi (fun _ : ℕ => μB)
instance : IsProbabilityMeasure P := by unfold P; infer_instance

def sg (b : Bool) : ℝ := if b then 1 else -1
def zf (b : Bool) : ℝ := if b then 2 else 1
def Wf (i : ℕ) (ω : Ω) : ℝ := if i = 0 then 1 else zf (ω 0)
def Sf (i : ℕ) (ω : Ω) : ℝ := sg (ω i)
def Y (i : ℕ) (ω : Ω) : ℝ := Wf i ω * Sf i ω
def M (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, Y i ω

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]
lemma M_succ (n : ℕ) (ω : Ω) : M (n + 1) ω = M n ω + Y n ω := Finset.sum_range_succ _ _
lemma abs_Y (i : ℕ) (ω : Ω) : |Y i ω| ≤ 2 := by
  unfold Y Wf Sf sg zf; split_ifs <;> norm_num
lemma abs_M (n : ℕ) (ω : Ω) : |M n ω| ≤ 2 * n := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ]; push_cast
    linarith [abs_add_le (M n ω) (Y n ω), abs_Y n ω]

/-! measurability -/
lemma meas_coord (k : ℕ) : Measurable (fun ω : Ω => ω k) := measurable_pi_apply k

lemma meas_Wf {m : MeasurableSpace Ω} (i : ℕ) (h0 : i ≠ 0 → Measurable[m] (fun ω : Ω => ω 0)) :
    Measurable[m] (Wf i) := by
  by_cases hi : i = 0
  · have : Wf i = fun _ => 1 := by funext ω; simp [Wf, hi]
    rw [this]; exact measurable_const
  · have : Wf i = fun ω => zf (ω 0) := by funext ω; simp [Wf, hi]
    rw [this]; exact (Measurable.of_discrete (f := zf)).comp (h0 hi)

lemma meas_Sf {m : MeasurableSpace Ω} (i : ℕ) (h : Measurable[m] (fun ω : Ω => ω i)) :
    Measurable[m] (Sf i) := (Measurable.of_discrete (f := sg)).comp h

/-- the σ-algebra of the first `n` coordinates -/
abbrev G (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (k : Finset.range n) => ω k) inferInstance

lemma coord_meas_G {n k : ℕ} (hk : k < n) : Measurable[G n] (fun ω : Ω => ω k) := by
  have h : Measurable[G n] (fun ω (k : Finset.range n) => ω k) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range n)).comp h

lemma G_le (n : ℕ) : G n ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_pi_lambda (fun (ω : Ω) (k : Finset.range n) => ω k) (fun k => meas_coord k)).comap_le

lemma meas_M_G {n j : ℕ} (hj : j ≤ n) : Measurable[G n] (M j) := by
  unfold M
  refine Finset.measurable_sum _ fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact (meas_Wf i (fun _ => coord_meas_G (by omega))).mul (meas_Sf i (coord_meas_G (by omega)))

lemma meas_M (j : ℕ) : Measurable (M j) := (meas_M_G (le_refl j)).mono (G_le j) le_rfl
lemma meas_Y (i : ℕ) : Measurable (Y i) := (meas_Wf i (fun _ => meas_coord 0)).mul (meas_Sf i (meas_coord i))

lemma hMs : ∀ n, StronglyMeasurable (M n) := fun n => (meas_M n).stronglyMeasurable

noncomputable abbrev F := Filtration.natural M hMs

lemma comap_le_F {j n : ℕ} (hj : j ≤ n) :
    MeasurableSpace.comap (M j) inferInstance ≤ F n :=
  le_iSup₂ (f := fun j (_ : j ≤ n) => MeasurableSpace.comap (M j) inferInstance) j hj

lemma F_le_G (n : ℕ) : F n ≤ G n :=
  iSup₂_le fun _ hj => (meas_M_G hj).comap_le

lemma adapted : StronglyAdapted F M := fun n =>
  (Measurable.of_comap_le (comap_le_F (le_refl n))).stronglyMeasurable

/-! integrability -/
lemma integrable_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using h ω)

lemma int_M (n : ℕ) : Integrable (M n) P := integrable_bdd (meas_M n) _ (abs_M n)
lemma int_Y (n : ℕ) : Integrable (Y n) P := integrable_bdd (meas_Y n) _ (abs_Y n)

/-! independence -/
lemma iindep : iIndepFun (fun (i : ℕ) (ω : Ω) => ω i) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => μB) (X := fun _ (b : Bool) => b) (fun _ => measurable_id)

lemma indep_G (n : ℕ) :
    Indep (G n) (MeasurableSpace.comap (fun ω : Ω => ω n) inferInstance) P := by
  have h := iindep.indepFun_finset (Finset.range n) {n} (by simp) (fun i => meas_coord i)
  have h' : Indep (G n) (MeasurableSpace.comap (fun ω (i : ({n} : Finset ℕ)) => ω i) inferInstance) P := h
  refine indep_of_indep_of_le_right h' ?_
  have ht : Measurable[MeasurableSpace.comap (fun (ω : Ω) (i : ({n} : Finset ℕ)) => ω i) inferInstance]
      (fun (ω : Ω) (i : ({n} : Finset ℕ)) => ω i) := Measurable.of_comap_le le_rfl
  have hm : Measurable[MeasurableSpace.comap (fun (ω : Ω) (i : ({n} : Finset ℕ)) => ω i) inferInstance]
      (fun ω : Ω => ω n) :=
    (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))).comp ht
  exact hm.comap_le

lemma int_bool (f : Bool → ℝ) (k : ℕ) : ∫ ω, f (ω k) ∂P = (f true + f false) / 2 := by
  have hmap : Measure.map (fun ω : Ω => ω k) P = μB := Measure.infinitePi_map_eval _ k
  have h := integral_map (μ := P) (meas_coord k).aemeasurable
    (f := f) (Measurable.of_discrete.aestronglyMeasurable)
  rw [hmap] at h
  rw [← h, integral_fintype Integrable.of_finite]
  simp [μB, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  ring

lemma int_Sf (n : ℕ) : ∫ ω, Sf n ω ∂P = 0 := by
  simp only [Sf]; rw [int_bool]; simp [sg]

lemma ce_Sf_G (n : ℕ) : condExp (G n) P (Sf n) =ᵐ[P] 0 := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : Ω => ω n) inferInstance] (Sf n) :=
    (meas_Sf n (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h := condExp_indep_eq (μ := P) (m₂ := G n) (meas_coord n).comap_le (G_le n) hsm
    (indep_G n).symm
  filter_upwards [h] with ω hω
  rw [hω, int_Sf]; rfl

lemma ce_Y_G (n : ℕ) : condExp (G n) P (Y n) =ᵐ[P] 0 := by
  have hW : StronglyMeasurable[G n] (Wf n) :=
    (meas_Wf n (fun hn => coord_meas_G (Nat.pos_of_ne_zero hn))).stronglyMeasurable
  have hY : Y n = Wf n * Sf n := rfl
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hW (hY ▸ int_Y n)
    (integrable_bdd (meas_Sf n (meas_coord n)) 1 (fun ω => by unfold Sf sg; split_ifs <;> norm_num))
  rw [← hY] at h
  filter_upwards [h, ce_Sf_G n] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]; simp

lemma mart : Martingale M F P := by
  refine martingale_nat adapted int_M (fun i => ?_)
  have hsplit : M (i + 1) = M i + Y i := funext (M_succ i)
  rw [hsplit]
  have h1 := condExp_add (int_M i) (int_Y i) (F i)
  have h2 : condExp (F i) P (M i) = M i :=
    condExp_of_stronglyMeasurable (F.le i) (adapted i) (int_M i)
  have h3 : condExp (F i) P (Y i) =ᵐ[P] 0 := by
    have t := condExp_condExp_of_le (μ := P) (f := Y i) (F_le_G i) (G_le i)
    have t2 : condExp (F i) P (condExp (G i) P (Y i)) =ᵐ[P] condExp (F i) P (0 : Ω → ℝ) :=
      condExp_congr_ae (ce_Y_G i)
    rw [condExp_zero] at t2
    exact t.symm.trans t2
  filter_upwards [h1, h3] with ω h1ω h3ω
  rw [h1ω, Pi.add_apply, h2, h3ω]; simp

lemma Ysq (n : ℕ) (ω : Ω) : Y n ω ^ 2 = (if n = 0 then 1 else zf (ω 0) ^ 2) := by
  unfold Y Sf
  rw [mul_pow, sg_sq, mul_one]
  unfold Wf; split_ifs <;> simp

/-! the predictable quadratic variation -/
lemma term_eq (j : ℕ) (hj : 1 ≤ j) (ω : Ω) :
    condExp (F (j - 1)) P (fun ω => (M j ω - M (j - 1) ω) ^ 2) ω =
      (if j = 1 then 1 else zf (ω 0) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hfun : (fun ω => (M (k + 1) ω - M k ω) ^ 2) = fun ω => Y k ω ^ 2 := by
    funext ω; rw [M_succ]; ring
  rw [hfun]
  by_cases h1 : k = 0
  · subst h1
    have : (fun ω => Y 0 ω ^ 2) = fun _ => (1 : ℝ) := by
      funext ω; rw [Ysq]; simp
    rw [this, condExp_const (F.le _)]; simp
  · have hZ : (fun ω => Y k ω ^ 2) = fun ω => zf (ω 0) ^ 2 := by
      funext ω; rw [Ysq]; simp [h1]
    rw [hZ]
    -- `zf (ω 0)^2` is a function of `M 1`, hence `F k`-measurable
    have hg : (fun ω : Ω => zf (ω 0) ^ 2) = (fun x : ℝ => if x = 1 then (4 : ℝ) else 1) ∘ M 1 := by
      funext ω
      simp only [Function.comp, M, Finset.sum_range_one, Y, Wf, Sf, if_true, one_mul]
      cases ω 0 <;> simp [zf, sg] <;> norm_num
    have hmeas : Measurable[F k] (fun ω : Ω => zf (ω 0) ^ 2) := by
      rw [hg]
      refine (Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const
        measurable_const).comp ?_
      exact Measurable.of_comap_le ((comap_le_F (le_refl 1)).trans (F.mono (by omega)))
    have hint : Integrable (fun ω : Ω => zf (ω 0) ^ 2) P :=
      integrable_bdd ((Measurable.of_discrete (f := fun b => zf b ^ 2)).comp (meas_coord 0)) 4
        (fun ω => by cases ω 0 <;> norm_num [zf])
    rw [condExp_of_stronglyMeasurable (F.le _) hmeas.stronglyMeasurable hint]
    simp [h1]

lemma V_eq (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    ∑ j ∈ Finset.Icc 1 n, condExp (F (j - 1)) P (fun ω => (M j ω - M (j - 1) ω) ^ 2) ω =
      1 + ((n : ℝ) - 1) * zf (ω 0) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton, term_eq 1 le_rfl]; simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, term_eq (n + 1) (by omega)]
    simp [show n ≠ 0 by omega]; ring

lemma coin (b : Bool) : P {ω | ω 0 = b} = (2 : ENNReal)⁻¹ := by
  change P ((fun ω : Ω => ω 0) ⁻¹' {b}) = _
  rw [← Measure.map_apply (meas_coord 0) (measurableSet_singleton _),
    show P.map (fun ω => ω 0) = μB from Measure.infinitePi_map_eval _ 0]
  simp [μB, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

end MO248227

open MO248227 MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248227.main) := by
  intro h
  have ht := h Ω P M hMs (fun ω => by simp [M])
    ⟨2, fun n ω => by rw [M_succ, add_sub_cancel_left]; exact abs_Y n ω⟩ mart (1 / 4) (by norm_num)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (show (0 : ENNReal) < 2⁻¹ from ENNReal.inv_pos.mpr (by norm_num))))).exists
  let x := (n : ℝ) - 1
  let D := ∫ ω, M n ω ^ 2 ∂P
  -- Each first-coin event must contain an outcome outside the exceptional set.
  have good (b : Bool) : |(1 + x * zf b ^ 2) / D - 1| ≤ 1 / 4 := by
    by_contra! he
    apply hsmall.not_ge
    rw [← coin b]
    apply measure_mono
    intro ω hω
    change ω 0 = b at hω
    simp only [Set.mem_ofPred_eq]
    rw [V_eq n (by omega) ω, hω]
    exact he
  have lo := (abs_le.mp (good false)).1
  have hi := (abs_le.mp (good true)).2
  norm_num [zf, div_eq_mul_inv] at lo hi
  have hx : 1 ≤ x := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold x
    linarith
  have hD : 0 ≤ D⁻¹ := inv_nonneg.mpr (integral_nonneg fun _ => sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hx hD]
