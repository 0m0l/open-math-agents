import OMAStatements.S_mo_510702

section
/-! Local observables for the heat bath in MathOverflow 510702. -/

open MeasureTheory hiding cylinder
open Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {S : Finset (Site d)} {i : Site d} {β : ℝ}
  {f : Configuration d → ℝ} {σ τ : Configuration d}

def LocalOn (S : Finset (Site d)) (f : Configuration d → ℝ) : Prop :=
  ∀ ⦃σ τ⦄, (∀ j ∈ S, σ j = τ j) → f σ = f τ

theorem cyl_local (g : (↥S → Bool) → ℝ) : LocalOn S (cylinder S g) := by
  intro σ τ h
  exact congrArg g (funext fun j => h j j.property)

theorem LocalOn.rep (hf : LocalOn S f) : ∃ g, f = cylinder S g := by
  refine ⟨fun η => f (fun i => if h : i ∈ S then η ⟨i, h⟩ else false), ?_⟩
  funext σ
  apply hf
  intro i hi
  simp [hi]

theorem LocalOn.cts (hf : LocalOn S f) : Continuous f := by
  obtain ⟨g, rfl⟩ := hf.rep
  exact (continuous_of_discreteTopology (f := g)).comp
    (continuous_pi fun i : ↥S => continuous_apply (i : Site d))

theorem LocalOn.intg (hf : LocalOn S f) (ν : Measure (Configuration d))
    [IsFiniteMeasure ν] : Integrable f ν :=
  hf.cts.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def nbr (i : Site d) : Finset (Site d) :=
  Finset.univ.image (fun j : Fin d => i + Pi.single j 1) ∪
  Finset.univ.image (fun j : Fin d => i - Pi.single j 1)

theorem nbr_size (i : Site d) : (nbr i).card ≤ 2 * d := by
  unfold nbr
  refine (Finset.card_union_le ..).trans ?_
  simpa [two_mul] using Nat.add_le_add
    (Finset.card_image_le (s := Finset.univ) (f := fun j : Fin d => i + Pi.single j 1))
    (Finset.card_image_le (s := Finset.univ) (f := fun j : Fin d => i - Pi.single j 1))

theorem prob_local (β : ℝ) (i : Site d) : LocalOn (nbr i) (fun σ => plusProb β σ i) := by
  intro σ τ h
  have he : field σ i = field τ i := by
    apply Finset.sum_congr rfl
    intro j _
    rw [h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
        (fun k : Fin d => i + Pi.single k 1) (Finset.mem_univ j))),
      h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun k : Fin d => i - Pi.single k 1) (Finset.mem_univ j)))]
  simp only [plusProb, he]

theorem LocalOn.step (hf : LocalOn S f) (β : ℝ) (i : Site d) :
    LocalOn (S ∪ nbr i) (resample β i f) := by
  intro σ τ h
  have he (b : Bool) : f (Function.update σ i b) = f (Function.update τ i b) := by
    apply hf
    intro j hj
    simp only [Function.update_apply, h j (Finset.mem_union_left _ hj)]
  unfold resample
  have hprob : plusProb β σ i = plusProb β τ i := prob_local β i (σ := σ) (τ := τ)
    (fun j hj => h j (Finset.mem_union_right _ hj))
  rw [he, he, hprob]

theorem prob_bounds (β : ℝ) (σ : Configuration d) (i : Site d) :
    0 < plusProb β σ i ∧ plusProb β σ i < 1 := by
  unfold plusProb
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ (Real.exp_pos _))

theorem step_bound (β : ℝ) (i : Site d) (h : ∀ σ, |f σ| ≤ 1) (σ : Configuration d) :
    |resample β i f σ| ≤ 1 := by
  obtain ⟨hp, hq⟩ := prob_bounds β σ i
  unfold resample
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sub_pos.mpr hq)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h _) hp.le)
    (mul_le_mul_of_nonneg_left (h _) (sub_pos.mpr hq).le)).trans (by ring_nf; exact le_rfl)

def tr (a : Site d) (σ : Configuration d) : Configuration d := fun j => σ (j + a)

theorem LocalOn.tr (hf : LocalOn S f) (a : Site d) :
    LocalOn (S.image (· + a)) (f ∘ Bath.tr a) := by
  intro σ τ h
  exact hf fun j hj => h _ (Finset.mem_image_of_mem _ hj)

theorem step_tr (β : ℝ) (a i : Site d) (f : Configuration d → ℝ) :
    resample β (i + a) (f ∘ tr a) = resample β i f ∘ tr a := by
  funext σ
  have hu (b : Bool) : tr a (Function.update σ (i + a) b) =
      Function.update (tr a σ) i b := by
    funext j
    simp [tr, Function.update_apply]
  have he : field (tr a σ) i = field σ (i + a) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [tr, sub_eq_add_neg, add_right_comm i _ a]
  simp only [resample, Function.comp_apply, plusProb, he, hu]

variable {μ : ℝ → Measure (Configuration d)} {t : ℝ}

theorem forward (hm : isGlauberEvolution β μ) (ht : 0 ≤ t) (hf : LocalOn S f) :
    HasDerivWithinAt (fun s => ∫ σ, f σ ∂μ s)
      (∑ i ∈ S, ((∫ σ, resample β i f σ ∂μ t) - ∫ σ, f σ ∂μ t)) (Ici 0) t := by
  have := hm.1 t ht
  obtain ⟨g, hg⟩ := hf.rep
  have H := hm.2 t ht S g
  rw [← hg, integral_finsetSum S (f := fun i σ => resample β i f σ - f σ) (fun i _ => ((hf.step β i).intg _).sub (hf.intg _))] at H
  convert H using 1
  exact Finset.sum_congr rfl fun i _ =>
    (integral_sub ((hf.step β i).intg _) (hf.intg _)).symm

end Bath

end
end

section
/-! Short-time uniqueness by iterating a derivative estimate. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {μ : ℝ → Measure (Configuration d)}
  {a : Site d} {u t : ℝ}

def gap (μ : ℝ → Measure (Configuration d)) (a : Site d)
    (f : Configuration d → ℝ) (t : ℝ) : ℝ :=
  (∫ σ, f (tr a σ) ∂μ t) - ∫ σ, f σ ∂μ t

def SymAt (μ : ℝ → Measure (Configuration d)) (a : Site d) (u : ℝ) : Prop :=
  ∀ ⦃S : Finset (Site d)⦄ ⦃f⦄, LocalOn S f → (∀ σ, |f σ| ≤ 1) → gap μ a f u = 0

theorem gap_deriv (hm : isGlauberEvolution β μ) (ht : 0 ≤ t)
    {S : Finset (Site d)} {f} (hf : LocalOn S f) (a : Site d) :
    HasDerivWithinAt (gap μ a f)
      (∑ i ∈ S, (gap μ a (resample β i f) t - gap μ a f t)) (Ici 0) t := by
  have H := (forward hm ht (hf.tr a)).sub (forward hm ht hf)
  rw [Finset.sum_image (add_left_injective a).injOn, ← Finset.sum_sub_distrib] at H
  convert H using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  simp only [step_tr, gap, Function.comp_apply]
  ring

def major (L k : ℕ) (r : ℝ) := 2 * (2 * (L : ℝ) * r) ^ k / k.factorial

theorem major_deriv (L k : ℕ) (u x : ℝ) :
    HasDerivAt (fun s => major L (k+1) (s-u)) (2 * L * major L k (x-u)) x := by
  have h := (((((hasDerivAt_id' x).sub_const u).const_mul (2 * (L : ℝ))).pow
    (k+1)).const_mul 2).div_const ((k+1).factorial : ℝ)
  unfold major
  convert h using 1 <;> try rfl
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem gap_bound (hm : isGlauberEvolution β μ) (hu : 0 ≤ u) (hs : SymAt μ a u)
    (L k : ℕ) {S : Finset (Site d)} {f} (hf : LocalOn S f) (hb : ∀ σ, |f σ| ≤ 1)
    (hL : S.card + 2*d*k ≤ L) (ht : u ≤ t) :
    ‖gap μ a f t‖ ≤ major L k (t-u) := by
  induction k generalizing S f t with
  | zero =>
    have := hm.1 t (hu.trans ht)
    have hh (g : Configuration d → ℝ) (hg : ∀ σ, |g σ| ≤ 1) :
        ‖∫ σ, g σ ∂μ t‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ t) (f := g) (C := 1)
        (Eventually.of_forall fun σ => by simpa using hg σ)
    unfold gap
    exact (norm_sub_le ..).trans ((add_le_add (hh (f ∘ tr a) (fun _ => hb _)) (hh f hb)).trans
      (by norm_num [major]))
  | succ k ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := gap μ a f) (a := u) (b := t)
      (f' := fun x => ∑ i ∈ S, (gap μ a (resample β i f) x - gap μ a f x))
      (fun x hx => ((gap_deriv hm (hu.trans hx.1) hf a).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu))).continuousWithinAt)
      (fun x hx => (gap_deriv hm (hu.trans hx.1) hf a).mono
        (Ici_subset_Ici.mpr (hu.trans hx.1)))
      (by simp [hs hf hb, major]) (major_deriv L k u) ?_ (right_mem_Icc.mpr ht)
    intro x hx
    rw [Nat.mul_succ] at hL
    have hpos : 0 ≤ major L k (x-u) := by
      have := sub_nonneg.mpr hx.1
      unfold major
      positivity
    calc
      _ ≤ ∑ _i ∈ S, (major L k (x-u) + major L k (x-u)) := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        have hc := (Finset.card_union_le S (nbr i)).trans (Nat.add_le_add_left (nbr_size i) _)
        exact (norm_sub_le ..).trans (add_le_add
          (ih (hf.step β i) (step_bound β i hb) (by omega) hx.1)
          (ih hf hb (by omega) hx.1))
      _ = 2 * (S.card : ℝ) * major L k (x-u) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hc : (S.card : ℝ) ≤ L := by exact_mod_cast (show S.card ≤ L by omega)
        gcongr

def speed (d : ℕ) := 2 * ((2*d+1 : ℕ) : ℝ) * Real.exp 1

theorem major_small (d k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    major ((2*d+1)*k) k r ≤ 2 * (speed d * r)^k := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  rw [show Real.exp (k : ℝ) = (Real.exp 1)^k by simp] at h
  calc
    _ = 2 * (2 * ((2*d+1 : ℕ) : ℝ) * r)^k * ((k : ℝ)^k / k.factorial) := by
      unfold major
      rw [Nat.cast_mul, show 2 * (((2*d+1 : ℕ) : ℝ) * k) * r =
          2 * ((2*d+1 : ℕ) : ℝ) * r * k by ring, mul_pow]
      ring
    _ ≤ 2 * (2 * ((2*d+1 : ℕ) : ℝ) * r)^k * (Real.exp 1)^k := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; unfold speed; ring

theorem propagate (hm : isGlauberEvolution β μ) (hu : 0 ≤ u) (hs : SymAt μ a u)
    (ht : u ≤ t) (hr : speed d * (t-u) < 1) : SymAt μ a t := by
  intro S f hf hb
  have hp : 0 ≤ speed d * (t-u) := by
    have := sub_nonneg.mpr ht
    unfold speed
    positivity
  have hlim : Tendsto (fun k : ℕ => 2 * (speed d * (t-u))^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).const_mul 2
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [eventually_ge_atTop S.card] with k hk
  exact (gap_bound hm hu hs ((2*d+1)*k) k hf hb (by rw [add_mul, one_mul]; omega) ht).trans
    (major_small d k (sub_nonneg.mpr ht))

theorem tr_cts (a : Site d) : Continuous (tr a) :=
  continuous_pi fun j => continuous_apply (j+a)

theorem sym_all (hm : isGlauberEvolution β μ) (h0 : shiftInvariant (μ 0))
    (ht : 0 ≤ t) (a : Site d) : SymAt μ a t := by
  have hinit : SymAt μ a 0 := by
    intro S f hf _
    apply sub_eq_zero.mpr
    have h := integral_map (μ := μ 0) (tr_cts a).measurable.aemeasurable hf.cts.aestronglyMeasurable
    rw [show (μ 0).map (tr a) = μ 0 from h0 a] at h
    exact h.symm
  obtain ⟨n, hn⟩ := exists_nat_gt (speed d * t)
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by unfold speed; positivity) hn
  have hr : speed d * (t/n) < 1 := by rw [← mul_div_assoc, div_lt_iff₀ hp, one_mul]; exact hn
  have h (k : ℕ) : SymAt μ a (k * (t/n)) := by
    induction k with
    | zero => simpa using hinit
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact propagate hm (by positivity) ih (le_add_of_nonneg_right (by positivity))
        (by rwa [add_sub_cancel_left])
  simpa [mul_div_cancel₀ _ hp.ne'] using h n

end Bath

end
end

section
/-! From local tests to translation invariance on the full product. -/

open MeasureTheory hiding cylinder
open Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {μ : ℝ → Measure (Configuration d)} {t : ℝ}

theorem shift_evolved (hm : isGlauberEvolution β μ) (h0 : shiftInvariant (μ 0))
    (ht : 0 ≤ t) : shiftInvariant (μ t) := by
  intro a
  have := hm.1 t ht
  let P : ∀ S : Finset (Site d), Measure (↥S → Bool) := fun S =>
    (μ t).map (fun σ => fun i : ↥S => σ i)
  have hP : ∀ S, IsFiniteMeasure (P S) := fun _ => by unfold P; infer_instance
  change (μ t).map (tr a) = μ t
  refine IsProjectiveLimit.unique (α := fun _ : Site d => Bool) (P := P) ?_ (fun _ => rfl)
  intro S
  ext A hA
  have hr : Measurable (fun σ : Configuration d => fun i : ↥S => σ i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  let g := A.indicator (fun _ => (1 : ℝ))
  have hh := sym_all hm h0 ht a (cyl_local (S := S) g) (by
    intro σ
    simp only [cylinder, g, indicator]
    split <;> norm_num)
  let R := fun σ : Configuration d => fun i : ↥S => σ i
  have H : ∫ x, g x ∂((μ t).map (tr a)).map R = ∫ x, g x ∂P S := by
    have hg : Measurable g := measurable_const.indicator hA
    unfold P
    rw [integral_map hr.aemeasurable hg.aestronglyMeasurable,
      integral_map hr.aemeasurable hg.aestronglyMeasurable,
      integral_map (f := fun x => g (R x)) (tr_cts a).measurable.aemeasurable (hg.comp hr).aestronglyMeasurable]
    exact sub_eq_zero.mp hh
  unfold g at H
  rw [integral_indicator hA, integral_indicator hA, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at H
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp H

end Bath

end
end

section
/-! Strict positivity on cylinders for Gibbs states and at all positive times. -/

open MeasureTheory hiding cylinder
open Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν : Measure (Configuration d)}
    {μ : ℝ → Measure (Configuration d)} {t : ℝ}
    {S : Finset (Site d)} {f : Configuration d → ℝ}

def ZeroClosed (β : ℝ) (ν : Measure (Configuration d)) : Prop :=
  ∀ ⦃S : Finset (Site d)⦄ ⦃f⦄, LocalOn S f → 0 ≤ f → (∫ σ, f σ ∂ν) = 0 →
    ∀ i ∈ S, (∫ σ, resample β i f σ ∂ν) = 0

theorem gibbs_step (hν : isGibbs β ν) (hf : LocalOn S f) (i : Site d) :
    (∫ σ, resample β i f σ ∂ν) = ∫ σ, f σ ∂ν := by
  obtain ⟨g, rfl⟩ := hf.rep
  exact hν.2 i S g

theorem gibbs_closed (hν : isGibbs β ν) : ZeroClosed β ν := by
  intro S f hf _ hz i _
  exact (gibbs_step hν hf i).trans hz

theorem step_nonneg (β : ℝ) (i : Site d) (hn : 0 ≤ f) : 0 ≤ resample β i f := by
  intro σ
  obtain ⟨hp, hq⟩ := prob_bounds β σ i
  exact add_nonneg (mul_nonneg hp.le (hn _)) (mul_nonneg (sub_nonneg.mpr hq.le) (hn _))

theorem evolution_closed (hm : isGlauberEvolution β μ) (ht : 0 < t) :
    ZeroClosed β (μ t) := by
  intro S f hf hn hz i hi
  have hmin : IsLocalMin (fun s => ∫ σ, f σ ∂μ s) t := by
    exact Eventually.of_forall fun s => hz.le.trans (integral_nonneg hn)
  have he := hmin.hasDerivAt_eq_zero ((forward hm ht.le hf).hasDerivAt (Ici_mem_nhds ht))
  simp only [hz, sub_zero] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => integral_nonneg (step_nonneg β j hn))).mp he i hi

theorem LocalOn.fixSpin (hf : LocalOn S f) (i : Site d) (b : Bool) :
    LocalOn (S.erase i) (fun σ => f (Function.update σ i b)) := by
  intro σ τ h
  apply hf
  intro j hj
  by_cases he : j = i
  · simp [he]
  · simp [he, h j (Finset.mem_erase.mpr ⟨he, hj⟩)]

theorem strict_local [IsProbabilityMeasure ν] (hc : ZeroClosed β ν)
    (hf : LocalOn S f) (hn : 0 ≤ f) (σ : Configuration d) (hp : 0 < f σ) :
    0 < ∫ τ, f τ ∂ν := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f σ := funext fun _ => hf (by simp)
    rw [he, integral_const]
    simpa using hp
  | @insert i S hi ih =>
    apply lt_of_le_of_ne (integral_nonneg hn)
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg (step_nonneg β i hn)
      ((hf.step β i).intg ν)).mp (hc hf hn hz.symm i (Finset.mem_insert_self ..))
    have hfix := hf.fixSpin i (σ i)
    rw [Finset.erase_insert hi] at hfix
    have hpos := ih hfix (fun τ => hn (Function.update τ i (σ i))) (by simpa using hp)
    apply hpos.ne'
    refine (integral_eq_zero_iff_of_nonneg (fun τ => hn (Function.update τ i (σ i)))
      (hfix.intg ν)).mpr ?_
    filter_upwards [he] with τ hτ
    change resample β i f τ = 0 at hτ
    obtain ⟨ha, hb⟩ := prob_bounds β τ i
    have ht := hn (Function.update τ i true)
    have hf' := hn (Function.update τ i false)
    unfold resample at hτ
    have hh := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le ht)
      (mul_nonneg (sub_nonneg.mpr hb.le) hf')).mp hτ
    cases σ i
    · exact (mul_eq_zero.mp hh.2).resolve_left (sub_pos.mpr hb).ne'
    · exact (mul_eq_zero.mp hh.1).resolve_left ha.ne'

def atom (S : Finset (Site d)) (η : ↥S → Bool) : Configuration d → ℝ :=
  cylinder S (fun x => if x = η then 1 else 0)

theorem atom_local (η : ↥S → Bool) : LocalOn S (atom S η) := cyl_local _

theorem atom_integral (ν : Measure (Configuration d)) (η : ↥S → Bool) :
    (∫ σ, atom S η σ ∂ν) = marginalMass ν S η := by
  let A := {σ : Configuration d | ∀ i : ↥S, σ i = η i}
  have ha : MeasurableSet A := by
    have h : Measurable (fun σ : Configuration d => fun i : ↥S => σ i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    simpa [A, Set.preimage, funext_iff] using h (measurableSet_singleton η)
  have he : atom S η = A.indicator (fun _ => (1 : ℝ)) := by
    funext σ
    simp [atom, cylinder, A, indicator, funext_iff]
  rw [he, integral_indicator ha, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem mass_pos [IsProbabilityMeasure ν] (hc : ZeroClosed β ν) (η : ↥S → Bool) :
    0 < marginalMass ν S η := by
  rw [← atom_integral]
  refine strict_local hc (atom_local η) (fun σ => ?_)
    (fun i => if h : i ∈ S then η ⟨i,h⟩ else false) ?_
  · simp only [Pi.zero_apply, atom, cylinder]
    split <;> norm_num
  · simp [atom, cylinder]

theorem mass_evolved (hm : isGlauberEvolution β μ) (ht : 0 < t) (η : ↥S → Bool) :
    0 < marginalMass (μ t) S η := by
  have := hm.1 t ht.le
  exact mass_pos (evolution_closed hm ht) η

theorem mass_gibbs (hν : isGibbs β ν) (η : ↥S → Bool) :
    0 < marginalMass ν S η := by
  have := hν.1
  exact mass_pos (gibbs_closed hν) η

end Bath

end
end

section
/-! Relative entropy on an arbitrary finite set and its derivative. -/

open MeasureTheory hiding cylinder
open Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {μ : ℝ → Measure (Configuration d)} {t : ℝ}
    {S : Finset (Site d)}

def after (β : ℝ) (ρ : Measure (Configuration d)) (i : Site d)
    (S : Finset (Site d)) (η : ↥S → Bool) : ℝ :=
  ∫ σ, resample β i (atom S η) σ ∂ρ

theorem decompose (S : Finset (Site d)) (g : (↥S → Bool) → ℝ) (σ : Configuration d) :
    ∑ η, atom S η σ * g η = cylinder S g σ := by
  simp [atom, cylinder, ite_mul]

theorem expect [IsProbabilityMeasure ρ] (g : (↥S → Bool) → ℝ) :
    ∑ η, marginalMass ρ S η * g η = ∫ σ, cylinder S g σ ∂ρ := by
  simp_rw [← decompose S g]
  rw [integral_finsetSum _ (fun η _ => ((atom_local η).intg ρ).mul_const (g η))]
  simp_rw [integral_mul_const, atom_integral]

theorem expect_after [IsProbabilityMeasure ρ] (β : ℝ) (i : Site d) (g : (↥S → Bool) → ℝ) :
    ∑ η, after β ρ i S η * g η = ∫ σ, resample β i (cylinder S g) σ ∂ρ := by
  unfold after
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun η _ => (((atom_local η).step β i).intg ρ).mul_const (g η))]
  congr 1
  funext σ
  simp only [resample, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    decompose]

theorem sum_mass [IsProbabilityMeasure ρ] (S : Finset (Site d)) :
    ∑ η, marginalMass ρ S η = 1 := by
  simpa [cylinder] using expect (ρ := ρ) (S := S) (fun _ => 1)

theorem sum_after [IsProbabilityMeasure ρ] (β : ℝ) (i : Site d) (S : Finset (Site d)) :
    ∑ η, after β ρ i S η = 1 := by
  simpa [resample, cylinder] using expect_after (ρ := ρ) β i (S := S) (fun _ => 1)

def rel (ρ ν : Measure (Configuration d)) (S : Finset (Site d)) : ℝ :=
  ∑ η, marginalMass ρ S η * Real.log (marginalMass ρ S η / marginalMass ν S η)

theorem scalar_kl {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p/q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]; simp [hq.le]
  have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos h hq)) hp
  rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at H
  exact H

theorem rel_nonneg [IsProbabilityMeasure ρ] (hν : isGibbs β ν) (S : Finset (Site d)) :
    0 ≤ rel ρ ν S := by
  have := hν.1
  calc
    0 = ∑ η, (marginalMass ρ S η - marginalMass ν S η) := by
      rw [Finset.sum_sub_distrib, sum_mass, sum_mass, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun η _ => scalar_kl ENNReal.toReal_nonneg (mass_gibbs hν η)

theorem box_nonneg [IsProbabilityMeasure ρ] (hν : isGibbs β ν) (n : ℕ) :
    0 ≤ boxEntropy ρ ν n :=
  div_nonneg (rel_nonneg hν _) (Nat.cast_nonneg _)

def cost (β : ℝ) (ρ ν : Measure (Configuration d)) (S : Finset (Site d)) (i : Site d) :=
  ∑ η, (after β ρ i S η - marginalMass ρ S η) *
    Real.log (marginalMass ρ S η / marginalMass ν S η)

theorem mass_deriv (hm : isGlauberEvolution β μ) (ht : 0 < t) (η : ↥S → Bool) :
    HasDerivAt (fun s => marginalMass (μ s) S η)
      (∑ i ∈ S, (after β (μ t) i S η - marginalMass (μ t) S η)) t := by
  have h := (forward hm ht.le (atom_local η)).hasDerivAt (Ici_mem_nhds ht)
  simp_rw [atom_integral] at h
  exact h

theorem kl_deriv {p : ℝ → ℝ} {p' q : ℝ} (hp : HasDerivAt p p' t)
    (h : 0 < p t) (hq : 0 < q) :
    HasDerivAt (fun s => p s * Real.log (p s / q)) (p' * (Real.log (p t / q) + 1)) t := by
  convert hp.mul ((hp.div_const q).log (div_pos h hq).ne') using 1 <;> try rfl
  field_simp

theorem rel_deriv (hm : isGlauberEvolution β μ) (hν : isGibbs β ν) (ht : 0 < t)
    (S : Finset (Site d)) :
    HasDerivAt (fun s => rel (μ s) ν S) (∑ i ∈ S, cost β (μ t) ν S i) t := by
  have := hm.1 t ht.le
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun (η : ↥S → Bool) _ =>
    kl_deriv (mass_deriv hm ht η) (mass_evolved hm ht η) (mass_gibbs hν η))
  convert h using 1 <;> try rfl
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cost, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_after, sum_mass, sub_self, add_zero]

theorem box_deriv (hm : isGlauberEvolution β μ) (hν : isGibbs β ν) (ht : 0 < t)
    (n : ℕ) :
    HasDerivAt (fun s => boxEntropy (μ s) ν n)
      ((∑ i ∈ box d n, cost β (μ t) ν (box d n) i) / (box d n).card) t :=
  (rel_deriv hm hν ht _).div_const _

end Bath

end
end

section
/-! Bounds on conditional probabilities and exact interior resampling. -/

open MeasureTheory hiding cylinder
open Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S : Finset (Site d)} {i : Site d}

def rate (β : ℝ) (i : Site d) (b : Bool) (σ : Configuration d) :=
  if b then plusProb β σ i else 1 - plusProb β σ i

def floorRate (d : ℕ) (β : ℝ) := 1 / (1 + Real.exp (4 * |β| * d))

theorem floor_pos (d : ℕ) (β : ℝ) : 0 < floorRate d β := by
  unfold floorRate
  positivity

theorem field_bound (σ : Configuration d) (i : Site d) :
    |field σ i| ≤ 2 * d := by
  have hs (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]
  unfold field
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, (1 + 1 : ℝ) := Finset.sum_le_sum fun j _ =>
      (abs_add_le ..).trans (by rw [hs, hs])
    _ = _ := by simp [mul_comm, one_add_one_eq_two]

theorem rate_bounds (β : ℝ) (i : Site d) (b : Bool) (σ : Configuration d) :
    floorRate d β ≤ rate β i b σ ∧ rate β i b σ ≤ 1 := by
  have hb : |-2 * β * field σ i| ≤ 4 * |β| * d := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (field_bound σ i) (by positivity :
      0 ≤ 2 * |β|)).trans (by ring_nf; exact le_rfl)
  have h (x : ℝ) (hx : x ≤ 4 * |β| * d) :
      floorRate d β ≤ 1 / (1 + Real.exp x) := by
    unfold floorRate
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨hp,hq⟩ := prob_bounds β σ i
  cases b
  · refine ⟨?_, sub_le_self _ hp.le⟩
    have e := h _ (neg_le.mp (abs_le.mp hb).1)
    rw [Real.exp_neg] at e
    unfold rate plusProb
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert e using 1
    field_simp
    ring
  · exact ⟨h _ (abs_le.mp hb).2, hq.le⟩

def dropSpin (i : Site d) (η : ↥S → Bool) (j : ↥(S.erase i)) : Bool :=
  η ⟨j, (Finset.mem_erase.mp j.property).2⟩

def extendSpin (η : ↥S → Bool) (j : Site d) : Bool :=
  if h : j ∈ S then η ⟨j,h⟩ else false

theorem drop_match (hi : i ∈ S) (η : ↥S → Bool) (σ : Configuration d) (b : Bool) :
    (fun j : ↥S => Function.update σ i b j) = η ↔
      b = η ⟨i,hi⟩ ∧ (fun j : ↥(S.erase i) => σ j) = dropSpin i η := by
  constructor
  · intro he
    constructor
    · simpa using congrFun he ⟨i,hi⟩
    · funext j
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp j.property
      simpa [hne, dropSpin] using congrFun he ⟨j,hj⟩
  · rintro ⟨rfl,he⟩
    funext ⟨j,hj⟩
    by_cases h : j = i
    · subst j; simp
    · simpa [h, dropSpin] using congrFun he ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩⟩

theorem step_atom (β : ℝ) (hi : i ∈ S) (η : ↥S → Bool) (σ : Configuration d) :
    resample β i (atom S η) σ =
      rate β i (η ⟨i,hi⟩) σ * atom (S.erase i) (dropSpin i η) σ := by
  simp only [resample, atom, cylinder, drop_match hi, rate]
  cases η ⟨i,hi⟩ <;> simp

theorem after_bounds [IsProbabilityMeasure ρ] (β : ℝ) (hi : i ∈ S) (η : ↥S → Bool) :
    floorRate d β * marginalMass ρ (S.erase i) (dropSpin i η) ≤ after β ρ i S η ∧
    after β ρ i S η ≤ marginalMass ρ (S.erase i) (dropSpin i η) := by
  have ha := (atom_local (dropSpin i η)).intg ρ
  have hb := ((atom_local η).step β i).intg ρ
  have hn (σ : Configuration d) : 0 ≤ atom (S.erase i) (dropSpin i η) σ := by
    simp [atom, cylinder]
    split <;> norm_num
  rw [← atom_integral, ← integral_const_mul]
  constructor
  · refine integral_mono (ha.const_mul _) hb ?_
    intro σ
    change _ * _ ≤ resample β i (atom S η) σ
    rw [step_atom β hi]
    exact mul_le_mul_of_nonneg_right (rate_bounds ..).1 (hn σ)
  · refine integral_mono hb ha ?_
    intro σ
    rw [step_atom β hi]
    exact mul_le_of_le_one_left (hn σ) (rate_bounds ..).2

theorem nbr_ne (hj : i ∈ nbr i) : False := by
  rcases Finset.mem_union.mp hj with h | h <;>
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h <;>
    have hh := congrFun he j <;> simp at hh

theorem after_interior [IsProbabilityMeasure ρ] (β : ℝ) (hi : i ∈ S) (hn : nbr i ⊆ S)
    (η : ↥S → Bool) :
    after β ρ i S η = rate β i (η ⟨i,hi⟩) (extendSpin η) *
      marginalMass ρ (S.erase i) (dropSpin i η) := by
  rw [← atom_integral, ← integral_const_mul]
  unfold after
  congr 1
  funext σ
  rw [step_atom β hi]
  by_cases he : (fun j : ↥(S.erase i) => σ j) = dropSpin i η
  · have hp : plusProb β σ i = plusProb β (extendSpin η) i := by
      apply prob_local β i
      intro j hj
      have hne : j ≠ i := fun h => nbr_ne (h ▸ hj)
      simpa [extendSpin, hn hj, dropSpin] using
        congrFun he ⟨j,Finset.mem_erase.mpr ⟨hne,hn hj⟩⟩
    simp only [rate, hp]
  · simp [atom, cylinder, he]

theorem after_gibbs (hν : isGibbs β ν) (i : Site d) (η : ↥S → Bool) :
    after β ν i S η = marginalMass ν S η :=
  (gibbs_step hν (atom_local η) i).trans (atom_integral ν η)

end Bath

end
end

section
/-! Exact interior dissipation and a uniform bound for boundary contributions. -/

open MeasureTheory hiding cylinder
open Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S : Finset (Site d)} {i : Site d}

theorem unchanged [IsProbabilityMeasure ρ] (β : ℝ) (i : Site d)
    (g : (↥(S.erase i) → Bool) → ℝ) :
    ∑ η, (after β ρ i S η - marginalMass ρ S η) * g (dropSpin i η) = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [expect_after β i (fun η => g (dropSpin i η)), expect (fun η => g (dropSpin i η))]
  apply sub_eq_zero.mpr
  congr 1
  funext σ
  have he (b : Bool) : dropSpin i (S := S) (fun j => Function.update σ i b j) =
      dropSpin i (S := S) (fun j => σ j) := by
    funext j
    simp [dropSpin, (Finset.mem_erase.mp j.property).1]
  simp only [resample, cylinder, he]
  ring

def production (β : ℝ) (ρ : Measure (Configuration d)) (S : Finset (Site d)) (i : Site d) :=
  ∑ η, (marginalMass ρ S η - after β ρ i S η) *
    (Real.log (marginalMass ρ S η) - Real.log (after β ρ i S η))

def residual (β : ℝ) (ρ ν : Measure (Configuration d)) (S : Finset (Site d))
    (i : Site d) (η : ↥S → Bool) :=
  Real.log (after β ρ i S η / marginalMass ρ (S.erase i) (dropSpin i η)) -
  Real.log (after β ν i S η / marginalMass ν (S.erase i) (dropSpin i η))

variable [IsProbabilityMeasure ρ]

theorem after_pos (hc : ZeroClosed β ρ) (hi : i ∈ S) (η : ↥S → Bool) :
    0 < after β ρ i S η :=
  (mul_pos (floor_pos ..) (mass_pos hc _)).trans_le (after_bounds β hi η).1

theorem production_nonneg (hc : ZeroClosed β ρ) (hi : i ∈ S) :
    0 ≤ production β ρ S i := by
  apply Finset.sum_nonneg
  intro η _
  rcases le_total (after β ρ i S η) (marginalMass ρ S η) with h | h
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.log_le_log (after_pos hc hi η) h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log (mass_pos hc η) h))

theorem split_cost (hc : ZeroClosed β ρ) (hν : isGibbs β ν) (hi : i ∈ S) :
    cost β ρ ν S i + production β ρ S i =
    ∑ η, (after β ρ i S η - marginalMass ρ S η) * residual β ρ ν S i η := by
  have := hν.1
  have hz := unchanged (ρ := ρ) (S := S) β i (fun ξ =>
    Real.log (marginalMass ρ (S.erase i) ξ) - Real.log (marginalMass ν (S.erase i) ξ))
  unfold cost production
  rw [← Finset.sum_add_distrib, ← add_zero (∑ η, (after β ρ i S η - marginalMass ρ S η) * residual β ρ ν S i η), ← hz,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _
  unfold residual
  rw [after_gibbs hν, Real.log_div (mass_pos hc η).ne' (mass_gibbs hν η).ne',
    Real.log_div (after_pos hc hi η).ne' (mass_pos hc _).ne',
    Real.log_div (mass_gibbs hν η).ne' (mass_gibbs hν _).ne']
  ring

theorem cost_interior (hc : ZeroClosed β ρ) (hν : isGibbs β ν) (hi : i ∈ S)
    (hn : nbr i ⊆ S) : cost β ρ ν S i = -production β ρ S i := by
  have := hν.1
  apply eq_neg_of_add_eq_zero_left
  rw [split_cost hc hν hi]
  apply Finset.sum_eq_zero
  intro η _
  unfold residual
  rw [after_interior β hi hn, after_interior β hi hn,
    mul_div_cancel_right₀ _ (mass_pos hc _).ne',
    mul_div_cancel_right₀ _ (mass_gibbs hν _).ne', sub_self, mul_zero]

theorem log_bounds (hc : ZeroClosed β ρ) (hi : i ∈ S) (η : ↥S → Bool) :
    Real.log (floorRate d β) ≤
      Real.log (after β ρ i S η / marginalMass ρ (S.erase i) (dropSpin i η)) ∧
      Real.log (after β ρ i S η / marginalMass ρ (S.erase i) (dropSpin i η)) ≤ 0 := by
  have hp := mass_pos hc (dropSpin i η)
  exact ⟨Real.log_le_log (floor_pos ..) ((le_div_iff₀ hp).mpr (after_bounds β hi η).1),
    Real.log_nonpos (div_pos (after_pos hc hi η) hp).le
      ((div_le_one hp).mpr (after_bounds β hi η).2)⟩

theorem cost_boundary (hc : ZeroClosed β ρ) (hν : isGibbs β ν) (hi : i ∈ S) :
    cost β ρ ν S i + production β ρ S i ≤ 2 * (-Real.log (floorRate d β)) := by
  have := hν.1
  rw [split_cost hc hν hi]
  calc
    _ ≤ ∑ η, (after β ρ i S η + marginalMass ρ S η) * (-Real.log (floorRate d β)) := by
      apply Finset.sum_le_sum
      intro η _
      have hr : |residual β ρ ν S i η| ≤ -Real.log (floorRate d β) := by
        unfold residual
        obtain ⟨h₁,h₂⟩ := log_bounds hc hi η
        obtain ⟨h₃,h₄⟩ := log_bounds (gibbs_closed hν) hi η
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((abs_sub ..).trans (by rw [abs_of_pos (after_pos hc hi η),
          abs_of_pos (mass_pos hc η)])) hr (abs_nonneg _) (add_pos (after_pos hc hi η) (mass_pos hc η)).le
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_after, sum_mass, one_add_one_eq_two]

end Bath

end
end

section
/-! Inner cubes and their asymptotic density. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d n : ℕ} {i : Site d}

theorem in_box : i ∈ box d n ↔ ∀ j, -(n : ℤ) ≤ i j ∧ i j ≤ n := by
  simp [box, Fintype.mem_piFinset]

theorem box_mono {m : ℕ} (h : n ≤ m) : box d n ⊆ box d m := by
  intro i hi
  apply in_box.mpr
  intro j
  have := in_box.mp hi j
  omega

theorem nbr_inside (hi : i ∈ box d n) : nbr i ⊆ box d (n+1) := by
  intro k hk
  apply in_box.mpr
  intro j
  have := in_box.mp hi j
  rcases Finset.mem_union.mp hk with h | h <;>
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h <;>
    by_cases he : j = l <;> simp [he] at * <;> omega

theorem box_size (d n : ℕ) : (box d n).card = (2*n+1)^d := by
  have h : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp [box, Fintype.card_piFinset, h]

theorem box_pos (d n : ℕ) : 0 < ((box d n).card : ℝ) := by
  rw [box_size]
  positivity

def rim (d n : ℕ) := box d (n+1) \ box d n

def fraction (d n : ℕ) : ℝ := (rim d n).card / ((box d (n+1)).card : ℝ)

theorem fraction_limit (d : ℕ) : Tendsto (fraction d) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) * (n+1) + 1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hl : Tendsto (fun n : ℕ => 1 - 2 / ((2 : ℝ) * (n+1) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
      (a := (2 : ℝ)) ht)
  have he : fraction d = fun n : ℕ => 1 - (1 - 2 / ((2 : ℝ) * (n+1) + 1))^d := by
    funext n
    have hs : box d n ⊆ box d (n+1) := box_mono (Nat.le_succ _)
    unfold fraction rim
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), sub_div,
      div_self (box_pos d (n+1)).ne', box_size, box_size]
    push_cast
    rw [← div_pow]
    congr 2
    field_simp
    ring
  rw [he]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hl.pow d)

end Bath

end
end

section
/-! Uniform comparison at two positive times. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {μ : ℝ → Measure (Configuration d)} {u t : ℝ}

def meanProd (β : ℝ) (ρ : Measure (Configuration d)) (n : ℕ) : ℝ :=
  (∑ i ∈ box d n, production β ρ (box d n) i) / (box d n).card

def errorRate (β : ℝ) (d n : ℕ) : ℝ :=
  fraction d n * (2 * (-Real.log (floorRate d β)))

theorem error_limit (β : ℝ) (d : ℕ) : Tendsto (errorRate β d) atTop (𝓝 0) := by
  unfold errorRate
  simpa only [zero_mul] using (fraction_limit d).mul_const (2 * (-Real.log (floorRate d β)))

theorem box_cost [IsProbabilityMeasure ρ] (hc : ZeroClosed β ρ) (hν : isGibbs β ν)
    (n : ℕ) :
    (∑ i ∈ box d (n+1), cost β ρ ν (box d (n+1)) i) / (box d (n+1)).card +
      meanProd β ρ (n+1) ≤ errorRate β d n := by
  unfold meanProd errorRate fraction
  rw [← add_div, ← Finset.sum_add_distrib, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (box_pos ..).le
  have hs : box d n ⊆ box d (n+1) := box_mono (Nat.le_succ _)
  rw [← Finset.sum_sdiff hs]
  have he : ∑ i ∈ box d n, (cost β ρ ν (box d (n+1)) i +
      production β ρ (box d (n+1)) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [cost_interior hc hν (hs hi) (nbr_inside hi), neg_add_cancel]
  rw [he, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => cost_boundary hc hν (Finset.mem_sdiff.mp hi).1

theorem meanProd_nonneg [IsProbabilityMeasure ρ] (hc : ZeroClosed β ρ) (n : ℕ) :
    0 ≤ meanProd β ρ n :=
  div_nonneg (Finset.sum_nonneg fun _ hi => production_nonneg hc hi) (box_pos ..).le

theorem box_compare (hm : isGlauberEvolution β μ) (hν : isGibbs β ν)
    (hu : 0 < u) (ht : u ≤ t) (n : ℕ) (c : ℝ)
    (hc : ∀ x ∈ Ico u t, c ≤ meanProd β (μ x) (n+1)) :
    boxEntropy (μ t) ν (n+1) ≤
      boxEntropy (μ u) ν (n+1) + (t-u) * (errorRate β d n - c) := by
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun x => boxEntropy (μ x) ν (n+1))
    (f' := fun x => (∑ i ∈ box d (n+1), cost β (μ x) ν (box d (n+1)) i) /
      (box d (n+1)).card)
    (B := fun x => boxEntropy (μ u) ν (n+1) + (x-u) * (errorRate β d n - c))
    (B' := fun _ => errorRate β d n - c) (a := u) (b := t)
    (fun x hx => (box_deriv hm hν (hu.trans_le hx.1) _).continuousAt.continuousWithinAt)
    (fun x hx => (box_deriv hm hν (hu.trans_le hx.1) _).hasDerivWithinAt)
    (by simp) (by fun_prop) ?_ ?_ (right_mem_Icc.mpr ht)
  · intro x _
    simpa using ((((hasDerivAt_id' x).sub_const u).mul_const
      (errorRate β d n - c)).const_add (boxEntropy (μ u) ν (n+1))).hasDerivWithinAt (s := Ici x)
  · intro x hx
    have := hm.1 x (hu.trans_le hx.1).le
    exact le_sub_iff_add_le.mpr ((add_le_add_right (hc x hx) _).trans
      (box_cost (evolution_closed hm (hu.trans_le hx.1)) hν n))

theorem limit_compare (hm : isGlauberEvolution β μ) (hν : isGibbs β ν)
    (hu : 0 < u) (ht : u ≤ t) {a b c : ℝ}
    (ha : Tendsto (boxEntropy (μ u) ν) atTop (𝓝 a))
    (hb : Tendsto (boxEntropy (μ t) ν) atTop (𝓝 b))
    (hc : ∀ᶠ n in atTop, ∀ x ∈ Ico u t, c ≤ meanProd β (μ x) (n+1)) :
    b ≤ a + (t-u) * (0-c) := by
  refine le_of_tendsto_of_tendsto (hb.comp (tendsto_add_atTop_nat 1))
    ((ha.comp (tendsto_add_atTop_nat 1)).add
      (((error_limit β d).sub_const c).const_mul (t-u))) ?_
  exact hc.mono fun n hn => box_compare hm hν hu ht n c hn

theorem limit_antitone (hm : isGlauberEvolution β μ) (hν : isGibbs β ν)
    {I : ℝ → ℝ} (hI : ∀ x ≥ 0, Tendsto (boxEntropy (μ x) ν) atTop (𝓝 (I x))) :
    AntitoneOn I (Ioi 0) := by
  intro u hu t ht hut
  have hc : ∀ᶠ n in atTop, ∀ x ∈ Ico u t, 0 ≤ meanProd β (μ x) (n+1) := by
    refine Eventually.of_forall fun n x hx => ?_
    have hp := lt_of_lt_of_le (mem_Ioi.mp hu) hx.1
    have := hm.1 x hp.le
    exact meanProd_nonneg (evolution_closed hm hp) _
  simpa using limit_compare hm hν hu hut (hI u (mem_Ioi.mp hu).le) (hI t (mem_Ioi.mp ht).le) hc

end Bath

end
end

section
/-! Controlling the change of a marginal under a single update. -/

open MeasureTheory Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ρ : Measure (Configuration d)}
    {S : Finset (Site d)} {i : Site d}

def variation (β : ℝ) (ρ : Measure (Configuration d)) (S : Finset (Site d)) (i : Site d) :=
  ∑ η, |marginalMass ρ S η - after β ρ i S η|

theorem scalar_control_aux {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x)
    (hδ : 0 < δ) :
    δ * |x-y| ≤ δ^2 * (x+y) + (x-y) * (Real.log x - Real.log y) := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [inv_div, Real.log_div hx.ne' hy.ne'] at hl
  by_cases hh : δ ≤ 1 - y / x
  · exact (mul_comm δ (x-y)).le.trans ((mul_le_mul_of_nonneg_left (hh.trans hl)
      (sub_nonneg.mpr h)).trans (le_add_of_nonneg_left (by positivity)))
  · have h₁ : x - y ≤ δ * x := by
      have hm := mul_le_mul_of_nonneg_right (le_of_not_ge hh) hx.le
      rw [sub_mul, div_mul_cancel₀ _ hx.ne'] at hm
      linarith
    have h₂ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hy h))
    nlinarith [mul_le_mul_of_nonneg_left h₁ hδ.le, mul_nonneg (sq_nonneg δ) hy.le]

theorem scalar_control {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ) :
    δ * |x-y| ≤ δ^2 * (x+y) + (x-y) * (Real.log x - Real.log y) := by
  rcases le_total y x with h | h
  · exact scalar_control_aux hx hy h hδ
  · rw [abs_sub_comm]
    linarith [scalar_control_aux hy hx h hδ]

theorem variation_control [IsProbabilityMeasure ρ] (hc : ZeroClosed β ρ)
    (hi : i ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    δ * variation β ρ S i ≤ 2 * δ^2 + production β ρ S i := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun (η : ↥S → Bool) _ =>
    scalar_control (mass_pos hc η) (after_pos hc hi η) hδ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_mass, sum_after, one_add_one_eq_two, mul_comm (δ^2)] at h
  exact h

theorem restrict_after [IsProbabilityMeasure ρ] {T : Finset (Site d)} (h : T ⊆ S)
    (β : ℝ) (i : Site d) : variation β ρ T i ≤ variation β ρ S i := by
  let g (η : ↥T → Bool) := if marginalMass ρ T η ≥ after β ρ i T η then (1 : ℝ) else -1
  let G (η : ↥S → Bool) := g (fun j => η ⟨j,h j.property⟩)
  have he : ∑ η, (marginalMass ρ T η - after β ρ i T η) * g η =
      ∑ η, (marginalMass ρ S η - after β ρ i S η) * G η := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [expect g, expect_after β i g, expect G, expect_after β i G]
    rfl
  calc
    _ = ∑ η, (marginalMass ρ T η - after β ρ i T η) * g η := by
      apply Finset.sum_congr rfl
      intro η _
      unfold g
      split
      · next h => rw [abs_of_nonneg (sub_nonneg.mpr h), mul_one]
      · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), mul_neg_one]
    _ ≤ _ := by
      rw [he]
      apply Finset.sum_le_sum
      intro η _
      unfold G g
      split
      · rw [mul_one]; exact le_abs_self _
      · rw [mul_neg_one]; exact neg_le_abs _

end Bath

end
end

section
/-! Reduction of the time limit to a uniform finite-volume entropy estimate. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν : Measure (Configuration d)}
    {μ : ℝ → Measure (Configuration d)}

/-- Positive entropy density forces positive mean production, uniformly in large boxes. -/
def CoerciveBoxes (β : ℝ) (ν : Measure (Configuration d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    ∀ ρ : Measure (Configuration d), IsProbabilityMeasure ρ → ZeroClosed β ρ →
    ε ≤ boxEntropy ρ ν (n+1) → c ≤ meanProd β ρ (n+1)

theorem density_nonneg (hm : isGlauberEvolution β μ) (hν : isGibbs β ν)
    {t a : ℝ} (ht : 0 ≤ t) (ha : Tendsto (boxEntropy (μ t) ν) atTop (𝓝 a)) :
    0 ≤ a := by
  have := hm.1 t ht
  exact ge_of_tendsto ha (Eventually.of_forall fun _ => box_nonneg hν _)

theorem decay (hm : isGlauberEvolution β μ) (hν : isGibbs β ν)
    (hC : CoerciveBoxes β ν) {I : ℝ → ℝ}
    (hI : ∀ x ≥ 0, Tendsto (boxEntropy (μ x) ν) atTop (𝓝 (I x))) :
    Tendsto I atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hlarge⟩ := hC (ε/2) (by positivity)
  have h1 := hI 1 zero_le_one
  have he : 0 ≤ I 1 := density_nonneg hm hν zero_le_one h1
  let T := 2 + I 1 / c
  have hT : 1 ≤ T := by unfold T; linarith [div_nonneg he hc.le]
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hl := hI T hT'.le
  have hsmall : I T < ε := by
    by_contra! hbig
    have hprod : ∀ᶠ n in atTop, ∀ x ∈ Ico (1 : ℝ) T, c ≤ meanProd β (μ x) (n+1) := by
      have hb : Tendsto (fun n : ℕ => boxEntropy (μ T) ν (n+1) -
          (T-1) * errorRate β d n) atTop (𝓝 (I T)) := by
        simpa only [mul_zero, sub_zero, Function.comp_def] using
          (hl.comp (tendsto_add_atTop_nat 1)).sub ((error_limit β d).const_mul (T-1))
      filter_upwards [hlarge, hb.eventually (Ioi_mem_nhds (half_lt_self hε |>.trans_le hbig))]
        with n hn hh
      intro x hx
      have hx' := zero_lt_one.trans_le hx.1
      apply hn _ (hm.1 _ hx'.le) (evolution_closed hm hx')
      have hs := box_compare hm hν hx' hx.2.le n 0 (by
        intro s hs
        have hs' := hx'.trans_le hs.1
        have := hm.1 s hs'.le
        exact meanProd_nonneg (evolution_closed hm hs') _)
      have hr : 0 ≤ errorRate β d n := by
        have hp := floor_pos d β
        have hq : floorRate d β ≤ 1 := by
          unfold floorRate
          exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hp.le hq)))
      change ε / 2 < boxEntropy (μ T) ν (n+1) - (T-1) * errorRate β d n at hh
      nlinarith [hx.1]
    have hh := limit_compare hm hν zero_lt_one hT h1 hl hprod
    unfold T at hh
    nlinarith [div_mul_cancel₀ (I 1) hc.ne']
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht' := hT'.trans_le ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (density_nonneg hm hν ht'.le (hI t ht'.le))]
  exact lt_of_le_of_lt (limit_antitone hm hν hI hT' ht' ht) hsmall

def HasDensity (ν : Measure (Configuration d)) : Prop :=
  ∀ ρ : Measure (Configuration d), IsProbabilityMeasure ρ → shiftInvariant ρ →
    ∃ a : ℝ, Tendsto (boxEntropy ρ ν) atTop (𝓝 a)

theorem reduction (h0 : shiftInvariant (μ 0)) (hm : isGlauberEvolution β μ)
    (hν : isGibbs β ν) (hd : HasDensity ν) (hc : CoerciveBoxes β ν) :
    ∃ I : ℝ → ℝ, (∀ t ≥ 0, Tendsto (boxEntropy (μ t) ν) atTop (𝓝 (I t))) ∧
      Tendsto I atTop (𝓝 0) := by
  have h (t : ℝ) : ∃ a : ℝ, 0 ≤ t → Tendsto (boxEntropy (μ t) ν) atTop (𝓝 a) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨a, ha⟩ := hd _ (hm.1 t ht) (shift_evolved hm h0 ht)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose I hI using h
  exact ⟨I, hI, decay hm hν hc hI⟩

end Bath

end
end

section
/-! Finite projections of the two laws. -/

open MeasureTheory hiding cylinder
open Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S T : Finset (Site d)}

def proj (h : T ⊆ S) (η : ↥S → Bool) (j : ↥T) := η ⟨j, h j.property⟩

def fiber (h : T ⊆ S) (ξ : ↥T → Bool) :=
  Finset.univ.filter (fun η : ↥S → Bool => proj h η = ξ)

theorem mem_fiber (h : T ⊆ S) (ξ : ↥T → Bool) (η : ↥S → Bool) :
    η ∈ fiber h ξ ↔ proj h η = ξ := by simp [fiber]

theorem fiber_mass [IsProbabilityMeasure ρ] (h : T ⊆ S) (ξ : ↥T → Bool) :
    ∑ η ∈ fiber h ξ, marginalMass ρ S η = marginalMass ρ T ξ := by
  have he := expect (ρ := ρ) (S := S) (fun η => if proj h η = ξ then 1 else 0)
  rw [← atom_integral]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at he
  exact he

theorem mass_mono [IsProbabilityMeasure ρ] (h : T ⊆ S) (η : ↥S → Bool) :
    marginalMass ρ S η ≤ marginalMass ρ T (proj h η) := by
  rw [← fiber_mass h]
  exact Finset.single_le_sum (f := marginalMass ρ S)
    (fun _ _ => ENNReal.toReal_nonneg) ((mem_fiber ..).mpr rfl)

theorem gibbs_lower (hν : isGibbs β ν) (h : T ⊆ S) (η : ↥S → Bool) :
    floorRate d β ^ (S \ T).card * marginalMass ν T (proj h η) ≤ marginalMass ν S η := by
  have := hν.1
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hst : S ⊆ T
    · obtain rfl := Finset.Subset.antisymm h hst
      have hp : proj h η = η := rfl
      simp [hp]
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hst
    have he : T ⊆ S.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, h hj⟩
    have hstep := ih _ (Finset.erase_ssubset hi) he (dropSpin i η)
    have hm := (after_bounds (ρ := ν) β hi η).1
    rw [after_gibbs hν] at hm
    have hk : (S \ T).card = (S.erase i \ T).card + 1 := by
      have h₁ : S.erase i \ T = (S \ T).erase i := by ext; simp; tauto
      rw [h₁, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)]
    rw [hk, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (floor_pos ..).le).trans hm

theorem fiber_sum (h : T ⊆ S) (f : (↥S → Bool) → ℝ) :
    ∑ ξ, ∑ η ∈ fiber h ξ, f η = ∑ η, f η :=
  Finset.sum_fiberwise Finset.univ (proj h) f

theorem fiber_weight [IsProbabilityMeasure ρ] (h : T ⊆ S) (g : (↥T → Bool) → ℝ) :
    ∑ η, marginalMass ρ S η * g (proj h η) = ∑ ξ, marginalMass ρ T ξ * g ξ := by
  rw [expect (fun η => g (proj h η)), expect g]
  rfl

theorem rel_diff [IsProbabilityMeasure ρ] (h : T ⊆ S) (ν : Measure (Configuration d)) :
    rel ρ ν S - rel ρ ν T =
      ∑ η, marginalMass ρ S η * (Real.log (marginalMass ρ S η / marginalMass ν S η) -
        Real.log (marginalMass ρ T (proj h η) / marginalMass ν T (proj h η))) := by
  unfold rel
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [fiber_weight h (fun ξ => Real.log (marginalMass ρ T ξ / marginalMass ν T ξ))]

theorem rel_growth [IsProbabilityMeasure ρ] (hν : isGibbs β ν) (h : T ⊆ S) :
    rel ρ ν S - rel ρ ν T ≤ ((S \ T).card : ℝ) * (-Real.log (floorRate d β)) := by
  let C := ((S \ T).card : ℝ) * (-Real.log (floorRate d β))
  rw [rel_diff h]
  calc
    _ ≤ ∑ η, marginalMass ρ S η * C := by
      refine Finset.sum_le_sum fun η _ => ?_
      have hp : 0 ≤ marginalMass ρ S η := ENNReal.toReal_nonneg
      rcases hp.eq_or_lt with hz | hp'
      · rw [← hz, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ hp
      have hm := mass_mono (ρ := ρ) h η
      have hq := mass_gibbs hν (proj h η)
      have hc := floor_pos d β
      have hl := Real.log_le_log (mul_pos (pow_pos hc _) hq) (gibbs_lower hν h η)
      rw [Real.log_mul (pow_pos hc _).ne' hq.ne', Real.log_pow] at hl
      rw [Real.log_div hp'.ne' (mass_gibbs hν η).ne',
        Real.log_div (hp'.trans_le hm).ne' hq.ne']
      unfold C
      linarith [Real.log_le_log hp' hm]
    _ = _ := by rw [← Finset.sum_mul, sum_mass, one_mul]

theorem rel_empty [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    rel ρ ν ∅ = 0 := by
  simp [rel, marginalMass]

end Bath

end
end

section
/-! Telescoping across finite fibers. -/

open MeasureTheory Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S T : Finset (Site d)} {i : Site d}

theorem path_bound (h : T ⊆ S) (ξ : ↥T → Bool) (u : (↥S → Bool) → ℝ)
    (K : Site d → ℝ)
    (step : ∀ i ∈ S \ T, ∀ η ∈ fiber h ξ, ∀ ζ ∈ fiber h ξ,
      dropSpin i η = dropSpin i ζ → u η - u ζ ≤ K i)
    (η : ↥S → Bool) (hη : η ∈ fiber h ξ) (ζ : ↥S → Bool) (hζ : ζ ∈ fiber h ξ) :
    u η - u ζ ≤ ∑ i ∈ S \ T, K i := by
  have aux (W : Finset (Site d)) (hw : W ⊆ S \ T) (x : ↥S → Bool) (hx : x ∈ fiber h ξ)
      (he : ∀ j : ↥S, (j : Site d) ∉ W → x j = ζ j) :
      u x - u ζ ≤ ∑ i ∈ W, K i := by
    induction W using Finset.induction_on generalizing x with
    | empty =>
      have : x = ζ := funext fun j => he j (by simp)
      simp [this]
    | @insert i W hi ih =>
      let y (j : ↥S) := if (j : Site d) = i then ζ j else x j
      have hi' := hw (Finset.mem_insert_self i W)
      have hy : y ∈ fiber h ξ := by
        rw [mem_fiber, ← (mem_fiber ..).mp hx]
        funext j
        have hn : (j : Site d) ≠ i := by
          intro e
          exact (Finset.mem_sdiff.mp hi').2 (e ▸ j.property)
        simp [proj, y, hn]
      have hs := step i hi' x hx y hy (by
        funext j
        simp [dropSpin, y, (Finset.mem_erase.mp j.property).1])
      have hk := ih (Finset.Subset.trans (Finset.subset_insert ..) hw) y hy (by
        intro j hj
        unfold y
        split
        · rfl
        · next hn => exact he j (by simp [hn,hj]))
      rw [Finset.sum_insert hi]
      linarith
  apply aux _ (Finset.Subset.refl _) _ hη
  intro j hj
  have hj' : (j : Site d) ∈ T := by
    by_contra hh
    exact hj (Finset.mem_sdiff.mpr ⟨j.property, hh⟩)
  exact congrFun (((mem_fiber ..).mp hη).trans ((mem_fiber ..).mp hζ).symm) ⟨j,hj'⟩

theorem interior_ratio [IsProbabilityMeasure ρ] (hν : isGibbs β ν)
    (hi : i ∈ S) (hn : nbr i ⊆ S) (η : ↥S → Bool) :
    after β ρ i S η / marginalMass ν S η =
    marginalMass ρ (S.erase i) (dropSpin i η) / marginalMass ν (S.erase i) (dropSpin i η) := by
  have := hν.1
  rw [← after_gibbs hν, after_interior β hi hn, after_interior β hi hn]
  exact mul_div_mul_left _ _ ((floor_pos d β).trans_le (rate_bounds ..).1).ne'

def err (β : ℝ) (ρ : Measure (Configuration d)) (h : T ⊆ S) (ξ : ↥T → Bool)
    (i : Site d) := ∑ η ∈ fiber h ξ, |marginalMass ρ S η - after β ρ i S η|

theorem err_sum (β : ℝ) (ρ : Measure (Configuration d)) (h : T ⊆ S) (i : Site d) :
    ∑ ξ, err β ρ h ξ i = variation β ρ S i := fiber_sum h _

theorem density_path [IsProbabilityMeasure ρ] (hν : isGibbs β ν) (h : T ⊆ S)
    (hn : ∀ i ∈ S \ T, nbr i ⊆ S) (ξ : ↥T → Bool)
    (η : ↥S → Bool) (hη : η ∈ fiber h ξ) (ζ : ↥S → Bool) (hζ : ζ ∈ fiber h ξ) :
    marginalMass ρ S η / marginalMass ν S η - marginalMass ρ S ζ / marginalMass ν S ζ ≤
      ∑ i ∈ S \ T, 2 * err β ρ h ξ i /
        (floorRate d β ^ (S \ T).card * marginalMass ν T ξ) := by
  apply path_bound h ξ (fun x => marginalMass ρ S x / marginalMass ν S x) _ _ η hη ζ hζ
  intro i hi x hx y hy he
  have hi' := (Finset.mem_sdiff.mp hi).1
  let L := floorRate d β ^ (S \ T).card * marginalMass ν T ξ
  have hL : 0 < L := mul_pos (pow_pos (floor_pos ..) _) (mass_gibbs hν _)
  have hb (z : ↥S → Bool) (hz : z ∈ fiber h ξ) :
      |marginalMass ρ S z / marginalMass ν S z -
        after β ρ i S z / marginalMass ν S z| ≤ err β ρ h ξ i / L := by
    have hq := gibbs_lower hν h z
    rw [(mem_fiber ..).mp hz] at hq
    rw [← sub_div, abs_div, abs_of_pos (mass_gibbs hν _)]
    exact div_le_div₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.single_le_sum (f := fun w =>
      |marginalMass ρ S w - after β ρ i S w|) (fun _ _ => abs_nonneg _) hz)
      hL hq
  have hx' := (abs_le.mp (hb x hx)).2
  have hy' := (abs_le.mp (hb y hy)).1
  rw [interior_ratio hν hi' (hn i hi), he] at hx'
  rw [interior_ratio hν hi' (hn i hi)] at hy'
  rw [mul_div_assoc]
  change _ ≤ 2 * (err β ρ h ξ i / L)
  linarith

end Bath

end
end

section
/-! Relative entropy lost on deleting a block, controlled by update errors. -/

open MeasureTheory Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S T : Finset (Site d)} [IsProbabilityMeasure ρ]

theorem path_average (hν : isGibbs β ν) (h : T ⊆ S)
    (hn : ∀ i ∈ S \ T, nbr i ⊆ S) (ξ : ↥T → Bool)
    (η : ↥S → Bool) (hη : η ∈ fiber h ξ) :
    marginalMass ρ S η / marginalMass ν S η * marginalMass ν T ξ -
      marginalMass ρ T ξ ≤
        (2 / floorRate d β ^ (S \ T).card) * ∑ i ∈ S \ T, err β ρ h ξ i := by
  have := hν.1
  let L := floorRate d β ^ (S \ T).card
  let E := ∑ i ∈ S \ T, err β ρ h ξ i
  have hq := mass_gibbs hν ξ
  have hf : 0 < L := pow_pos (floor_pos ..) _
  calc
    _ = ∑ ζ ∈ fiber h ξ, (marginalMass ρ S η / marginalMass ν S η *
        marginalMass ν S ζ - marginalMass ρ S ζ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, fiber_mass, fiber_mass]
    _ ≤ ∑ ζ ∈ fiber h ξ, (2 * E / (L * marginalMass ν T ξ)) * marginalMass ν S ζ := by
      apply Finset.sum_le_sum
      intro ζ hζ
      have hp := density_path (ρ := ρ) hν h hn ξ η hη ζ hζ
      rw [← Finset.sum_div, ← Finset.mul_sum] at hp
      have hc := mul_le_mul_of_nonneg_right hp (mass_gibbs hν ζ).le
      rw [sub_mul, div_mul_cancel₀ _ (mass_gibbs hν ζ).ne'] at hc
      exact hc
    _ = 2 / L * E := by
      rw [← Finset.mul_sum, fiber_mass]
      field_simp

theorem scalar_upper {p q P Q E : ℝ} (hp : 0 < p) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (h : p / q * Q - P ≤ E) :
    p * (Real.log (p/q) - Real.log (P/Q)) ≤ p * (E/P) := by
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [← Real.log_div (div_pos hp hq).ne' (div_pos hP hQ).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hp hq) (div_pos hP hQ))).trans ?_
  rw [div_div_eq_mul_div, show p / q * Q / P - 1 = (p / q * Q - P) / P by rw [sub_div, div_self hP.ne']]
  exact (div_le_div_iff_of_pos_right hP).mpr h

theorem block_estimate (hc : ZeroClosed β ρ) (hν : isGibbs β ν) (h : T ⊆ S)
    (hn : ∀ i ∈ S \ T, nbr i ⊆ S) :
    rel ρ ν S - rel ρ ν T ≤ (2 / floorRate d β ^ (S \ T).card) *
      ∑ i ∈ S \ T, variation β ρ S i := by
  let C := 2 / floorRate d β ^ (S \ T).card
  rw [rel_diff h, ← fiber_sum h]
  calc
    _ ≤ ∑ ξ, C * ∑ i ∈ S \ T, err β ρ h ξ i := by
      apply Finset.sum_le_sum
      intro ξ _
      let E := C * ∑ i ∈ S \ T, err β ρ h ξ i
      calc
        _ ≤ ∑ η ∈ fiber h ξ, marginalMass ρ S η * (E / marginalMass ρ T ξ) := by
          apply Finset.sum_le_sum
          intro η hη
          rw [(mem_fiber ..).mp hη]
          exact scalar_upper (mass_pos hc η) (mass_gibbs hν η) (mass_pos hc ξ)
            (mass_gibbs hν ξ) (path_average hν h hn ξ η hη)
        _ = E := by
          rw [← Finset.sum_mul, fiber_mass, mul_div_cancel₀ _ (mass_pos hc ξ).ne']
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [err_sum]
      rfl

end Bath

end
end

section
/-! Restricting a fiber to a window which contains all its varying spins. -/

open MeasureTheory Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S T W : Finset (Site d)}

theorem fiber_project (h : T ⊆ S) (w : W ⊆ S) (hw : S \ T ⊆ W)
    (ξ : ↥T → Bool) (g : (↥W → Bool) → ℝ) :
    ∑ η ∈ fiber h ξ, g (proj w η) =
      ∑ ζ ∈ fiber (Finset.inter_subset_left : W ∩ T ⊆ W)
        (proj Finset.inter_subset_right ξ), g ζ := by
  refine Finset.sum_bij (fun η _ => proj w η) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro η hη
    rw [mem_fiber, ← (mem_fiber ..).mp hη]
    rfl
  · intro η hη ζ hζ he
    have ht := ((mem_fiber ..).mp hη).trans ((mem_fiber ..).mp hζ).symm
    funext j
    by_cases hj : (j : Site d) ∈ T
    · exact congrFun ht ⟨j,hj⟩
    · exact congrFun he ⟨j,hw (Finset.mem_sdiff.mpr ⟨j.property,hj⟩)⟩
  · intro ζ hζ
    let η (j : ↥S) := if hj : (j : Site d) ∈ W then ζ ⟨j,hj⟩ else extendSpin ξ j
    refine ⟨η,(mem_fiber ..).mpr ?_,?_⟩
    · funext j
      by_cases hj : (j : Site d) ∈ W
      · simpa [η, proj, hj] using congrFun ((mem_fiber ..).mp hζ)
          ⟨j,Finset.mem_inter.mpr ⟨hj,j.property⟩⟩
      · simp [η, proj, hj, extendSpin]
    · funext j
      simp [proj, η]

theorem ratio_const (hν : isGibbs β ν) (h : T ⊆ S) (w : W ⊆ S)
    (hw : S \ T ⊆ W) (hn : ∀ i ∈ S \ T, nbr i ⊆ W)
    (ξ : ↥T → Bool) (η : ↥S → Bool) (hη : η ∈ fiber h ξ)
    (ζ : ↥S → Bool) (hζ : ζ ∈ fiber h ξ) :
    marginalMass ν S η / marginalMass ν W (proj w η) ≤
      marginalMass ν S ζ / marginalMass ν W (proj w ζ) := by
  have := hν.1
  apply sub_nonpos.mp
  have hz : (0 : ℝ) = ∑ _i ∈ S \ T, (0 : ℝ) := by simp
  rw [hz]
  apply path_bound h ξ (fun x => marginalMass ν S x / marginalMass ν W (proj w x))
    (fun _ => 0) _ η hη ζ hζ
  intro i hi x _ y _ he
  have hiW := hw hi
  have hiS := (Finset.mem_sdiff.mp hi).1
  have hw' : W.erase i ⊆ S.erase i := Finset.erase_subset_erase i w
  have ratio (z : ↥S → Bool) :
      marginalMass ν S z / marginalMass ν W (proj w z) =
        marginalMass ν (S.erase i) (dropSpin i z) /
          marginalMass ν (W.erase i) (proj hw' (dropSpin i z)) := by
    have hp : plusProb β (extendSpin (proj w z)) i = plusProb β (extendSpin z) i := by
      apply prob_local β i
      intro j hj
      simp [extendSpin, hn i hi hj, w (hn i hi hj), proj]
    have hr : rate β i (proj w z ⟨i,hiW⟩) (extendSpin (proj w z)) =
        rate β i (z ⟨i,hiS⟩) (extendSpin z) := by simp [rate, proj, hp]
    rw [← after_gibbs hν i z, ← after_gibbs hν i (proj w z),
      after_interior β hiS ((hn i hi).trans w), after_interior β hiW (hn i hi), hr]
    exact mul_div_mul_left _ _ ((floor_pos d β).trans_le (rate_bounds ..).1).ne'
  rw [ratio, ratio, he, sub_self]

theorem gibbs_split (hν : isGibbs β ν) (h : T ⊆ S) (w : W ⊆ S)
    (hw : S \ T ⊆ W) (hn : ∀ i ∈ S \ T, nbr i ⊆ W)
    (η : ↥S → Bool) :
    marginalMass ν S η * marginalMass ν (W ∩ T) (proj Finset.inter_subset_right (proj h η)) =
      marginalMass ν W (proj w η) * marginalMass ν T (proj h η) := by
  have := hν.1
  rw [← fiber_mass (Finset.inter_subset_left : W ∩ T ⊆ W), ← fiber_project h w hw,
      ← fiber_mass h, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ζ hζ
  have hη := (mem_fiber h (proj h η) η).mpr rfl
  have he := le_antisymm (ratio_const hν h w hw hn _ _ hη _ hζ)
    (ratio_const hν h w hw hn _ _ hζ _ hη)
  rw [div_eq_div_iff (mass_gibbs hν _).ne' (mass_gibbs hν _).ne'] at he
  rw [he, mul_comm]

end Bath

end
end

section
/-! Disjoint translated boxes in a larger cube. -/

open Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d m n : ℕ}

def move (a : Site d) (S : Finset (Site d)) := S.image (· + a)

theorem move_size (a : Site d) (S : Finset (Site d)) : (move a S).card = S.card :=
  Finset.card_image_of_injective _ (add_left_injective a)

theorem in_move {a i : Site d} {S : Finset (Site d)} :
    i ∈ move a S ↔ i - a ∈ S := by
  simp [move, sub_eq_add_neg]

theorem move_mono (a : Site d) {S T : Finset (Site d)} (h : S ⊆ T) : move a S ⊆ move a T :=
  Finset.image_mono _ h

theorem nbr_move {a i : Site d} (hi : i ∈ move a (box d m)) :
    nbr i ⊆ move a (box d (m+1)) := by
  intro k hk
  rw [in_move]
  apply nbr_inside (in_move.mp hi)
  rcases Finset.mem_union.mp hk with h | h <;> obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by abel⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by abel⟩

def width (m : ℕ) := 2*m+1
def center (m : ℕ) (a : Site d) : Site d := fun j => (width m : ℤ) * a j
def countRad (m n : ℕ) := (n-m) / width m

theorem grid_disjoint {a b : Site d} (hne : a ≠ b) (m : ℕ) :
    Disjoint (move (center m a) (box d m)) (move (center m b) (box d m)) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  apply hne
  funext j
  have h₁ := in_box.mp (in_move.mp ha) j
  have h₂ := in_box.mp (in_move.mp hb) j
  simp only [Pi.sub_apply, center] at h₁ h₂
  have hw : 0 < (width m : ℤ) := by unfold width; positivity
  rcases lt_trichotomy (a j) (b j) with hl | he | hl
  · have h := mul_le_mul_of_nonneg_left (show a j + 1 ≤ b j by omega) hw.le
    rw [mul_add, mul_one] at h
    unfold width at *
    omega
  · exact he
  · have h := mul_le_mul_of_nonneg_left (show b j + 1 ≤ a j by omega) hw.le
    rw [mul_add, mul_one] at h
    unfold width at *
    omega

theorem grid_subset (hm : m ≤ n) {a : Site d} (ha : a ∈ box d (countRad m n)) :
    move (center m a) (box d m) ⊆ box d n := by
  intro i hi
  apply in_box.mpr
  intro j
  have h₁ := in_box.mp (in_move.mp hi) j
  simp only [Pi.sub_apply, center] at h₁
  obtain ⟨hl, hu⟩ := in_box.mp ha j
  have hw : 0 ≤ (width m : ℤ) := by positivity
  have h₂ := mul_le_mul_of_nonneg_left hl hw
  have h₃ := mul_le_mul_of_nonneg_left hu hw
  rw [mul_neg] at h₂
  have h₄ : (width m : ℤ) * countRad m n ≤ ((n-m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_div_le (n-m) (width m)
  omega

theorem count_bounds (hm : m ≤ n) :
    width n - 2 * width m ≤ width m * width (countRad m n) ∧
    width m * width (countRad m n) ≤ width n := by
  have h₁ : width m * countRad m n ≤ n - m := Nat.mul_div_le _ _
  have h₂ : n - m < width m * countRad m n + width m := by
    have he := Nat.mod_add_div (n-m) (width m)
    have hl := Nat.mod_lt (n-m) (show 0 < width m by unfold width; omega)
    unfold countRad
    omega
  rw [show width m * width (countRad m n) = 2 * (width m * countRad m n) + width m by
    unfold width; ring]
  have he : width n = 2*n+1 := rfl
  have he' : width m = 2*m+1 := rfl
  omega

theorem grid_limit (d m : ℕ) :
    Tendsto (fun n => ((box d (countRad m n)).card : ℝ) / (box d n).card)
      atTop (𝓝 (1 / ((box d m).card : ℝ))) := by
  have htop : Tendsto (fun n => (width n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast (show n ≤ width n by unfold width; omega)
  have hw (n : ℕ) : 0 < (width n : ℝ) := by unfold width; positivity
  have hlim : Tendsto (fun n => (width m : ℝ) * width (countRad m n) / width n)
      atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.const_div_atTop (2 * (width m : ℝ)))
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop m] with n hn
      have he : (width n : ℝ) ≤ (width m : ℝ) * width (countRad m n) + 2 * width m := by
        exact_mod_cast (Nat.sub_le_iff_le_add.mp (count_bounds hn).1)
      rw [show 1 - 2 * (width m : ℝ) / width n = ((width n : ℝ) - 2 * width m) / width n by rw [sub_div, div_self (hw n).ne']]
      exact (div_le_div_iff_of_pos_right (hw n)).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop m] with n hn
      exact (div_le_one (hw n)).mpr (by exact_mod_cast (count_bounds hn).2)
  have H := (hlim.pow d).div_const ((width m : ℝ)^d)
  simp only [one_pow] at H
  simp only [box_size, Nat.cast_pow]
  change Tendsto (fun n => (width (countRad m n) : ℝ)^d / (width n : ℝ)^d)
    atTop (𝓝 (1 / (width m : ℝ)^d))
  refine H.congr' (Eventually.of_forall fun n => ?_)
  rw [div_pow, mul_pow]
  field_simp [hw m, hw n]
  exact mul_div_mul_left _ _ (pow_pos (hw m) d).ne'

end Bath

end
end

section
/-! A common packing argument for the two entropy inequalities. -/

open Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d m n : ℕ}

theorem packing (F : Finset (Site d) → ℝ) (b : ℝ)
    (hF : ∀ S ⊆ box d n, 0 ≤ F S)
    (hinc : ∀ (a : Site d) (S : Finset (Site d)), S ⊆ box d n →
      move a (box d (m+1)) ⊆ S → b ≤ F S - F (S \ move a (box d m)))
    (hn : m+1 ≤ n) :
    ((box d (countRad (m+1) n)).card : ℝ) * b ≤ F (box d n) := by
  let W (a : Site d) := move (center (m+1) a) (box d (m+1))
  have aux (A : Finset (Site d)) (S : Finset (Site d)) (hs : S ⊆ box d n)
      (ha : ∀ a ∈ A, W a ⊆ S) : (A.card : ℝ) * b ≤ F S := by
    induction A using Finset.induction_on generalizing S with
    | empty => simpa using hF S hs
    | @insert a A hA ih =>
      let B := move (center (m+1) a) (box d m)
      have hb : B ⊆ W a := move_mono _ (box_mono (Nat.le_succ _))
      have hsub : ∀ c ∈ A, W c ⊆ S \ B := by
        intro c hc j hj
        refine Finset.mem_sdiff.mpr ⟨ha c (Finset.mem_insert_of_mem hc) hj, ?_⟩
        have hne : c ≠ a := by rintro rfl; contradiction
        exact fun h => Finset.disjoint_left.mp (grid_disjoint hne (m+1)) hj (hb h)
      have hi := ih (S \ B) (Finset.sdiff_subset.trans hs) hsub
      have he : b ≤ F S - F (S \ B) :=
        hinc _ S hs (ha a (Finset.mem_insert_self ..))
      rw [Finset.card_insert_of_notMem hA, Nat.cast_add, Nat.cast_one]
      linarith
  exact aux _ _ (Finset.Subset.refl _) fun _ ha => grid_subset hn ha

def shellRatio (d m : ℕ) : ℝ := ((box d m).card : ℝ) / (box d (m+1)).card

theorem shell_eq (d m : ℕ) : shellRatio d m = 1 - fraction d m := by
  have hs : box d m ⊆ box d (m+1) := box_mono (Nat.le_succ _)
  unfold shellRatio fraction rim
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), sub_div,
    div_self (box_pos ..).ne', sub_sub_cancel]

theorem pack_limit (d m : ℕ) (K : ℝ) :
    Tendsto (fun n => K - ((box d (countRad (m+1) n)).card : ℝ) / (box d n).card *
      (K * (box d m).card)) atTop (𝓝 (K * fraction d m)) := by
  have he : K * fraction d m =
      K - 1 / ((box d (m+1)).card : ℝ) * (K * (box d m).card) := by
    have hh := shell_eq d m
    unfold shellRatio at hh
    rw [show fraction d m = 1 - ((box d m).card : ℝ) / (box d (m+1)).card by linarith]
    ring
  rw [he]
  exact tendsto_const_nhds.sub ((grid_limit d (m+1)).mul_const _)

end Bath

end
end

section
/-! Translation of local probabilities and relative entropy. -/

open MeasureTheory hiding cylinder
open Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {ν ρ : Measure (Configuration d)}

theorem int_shift (hs : shiftInvariant ρ) (a : Site d)
    {f : Configuration d → ℝ} (hf : Continuous f) :
    (∫ σ, f (tr a σ) ∂ρ) = ∫ σ, f σ ∂ρ := by
  have h := integral_map (μ := ρ) (tr_cts a).measurable.aemeasurable hf.aestronglyMeasurable
  rw [show ρ.map (tr a) = ρ from hs a] at h
  exact h.symm

theorem mass_move (hs : shiftInvariant ρ) (a : Site d) (S : Finset (Site d))
    (σ : Configuration d) :
    marginalMass ρ (move a S) (fun i => σ i) = marginalMass ρ S (fun i => tr a σ i) := by
  rw [← atom_integral, ← atom_integral, ← int_shift hs a (atom_local (S := S) (fun i => tr a σ i)).cts]
  congr 1
  funext τ
  have he : (fun i : ↥(move a S) => τ i) = (fun i : ↥(move a S) => σ i) ↔
      (fun i : ↥S => tr a τ i) = (fun i : ↥S => tr a σ i) := by
    constructor
    · intro h
      funext i
      exact congrFun h ⟨i.val + a, Finset.mem_image_of_mem _ i.property⟩
    · intro h
      funext ⟨j,hj⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact congrFun h ⟨i,hi⟩
  simp only [atom, cylinder, he]

theorem rel_move [IsProbabilityMeasure ρ] (hs : shiftInvariant ρ) (hv : shiftInvariant ν)
    (a : Site d) (S : Finset (Site d)) :
    rel ρ ν (move a S) = rel ρ ν S := by
  unfold rel
  rw [expect (S := move a S) (fun η => Real.log
    (marginalMass ρ (move a S) η / marginalMass ν (move a S) η)),
    expect (S := S) (fun η => Real.log (marginalMass ρ S η / marginalMass ν S η)),
    ← int_shift hs a (cyl_local (S := S) _).cts]
  congr 1
  funext σ
  simp only [cylinder, mass_move hs, mass_move hv]

end Bath

end
end

section
/-! A lower bound on entropy increments from a smaller window. -/

open MeasureTheory Set Filter
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {S T W : Finset (Site d)} [IsProbabilityMeasure ρ]

theorem mixed_sum (h : T ⊆ S) (w : W ⊆ S) (hw : S \ T ⊆ W) :
    ∑ η, marginalMass ρ T (proj h η) * marginalMass ρ W (proj w η) /
      marginalMass ρ (W ∩ T) (proj Finset.inter_subset_right (proj h η)) ≤ 1 := by
  rw [← fiber_sum h, ← sum_mass (ρ := ρ) T]
  apply Finset.sum_le_sum
  intro ξ _
  let p := marginalMass ρ (W ∩ T) (proj Finset.inter_subset_right ξ)
  calc
    _ = ∑ η ∈ fiber h ξ, marginalMass ρ T ξ * marginalMass ρ W (proj w η) / p := by
      apply Finset.sum_congr rfl
      intro η hη
      rw [(mem_fiber ..).mp hη]
    _ = marginalMass ρ T ξ * p / p := by
      rw [← Finset.sum_div, ← Finset.mul_sum, fiber_project h w hw, fiber_mass]
    _ ≤ _ := by
      by_cases hp : p = 0
      · rw [hp, div_zero]; exact ENNReal.toReal_nonneg
      · rw [mul_div_cancel_right₀ _ hp]

def ll (ρ ν : Measure (Configuration d)) (S : Finset (Site d)) (η : ↥S → Bool) :=
  Real.log (marginalMass ρ S η / marginalMass ν S η)

theorem ll_weight (h : T ⊆ S) (ν : Measure (Configuration d)) :
    ∑ η, marginalMass ρ S η * ll ρ ν T (proj h η) = rel ρ ν T :=
  fiber_weight h _

theorem rel_increment (hν : isGibbs β ν) (h : T ⊆ S) (w : W ⊆ S)
    (hw : S \ T ⊆ W) (hn : ∀ i ∈ S \ T, nbr i ⊆ W) :
    rel ρ ν W - rel ρ ν (W ∩ T) ≤ rel ρ ν S - rel ρ ν T := by
  have hwT : W ∩ T ⊆ T := Finset.inter_subset_right
  have hs := hwT.trans h
  suffices 0 ≤ rel ρ ν S - rel ρ ν T - rel ρ ν W + rel ρ ν (W ∩ T) by linarith
  rw [← ll_weight h, ← ll_weight w, ← ll_weight hs]
  change 0 ≤ (∑ η, marginalMass ρ S η * ll ρ ν S η) - _ - _ + _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    0 ≤ ∑ η, (marginalMass ρ S η - marginalMass ρ T (proj h η) *
        marginalMass ρ W (proj w η) / marginalMass ρ (W ∩ T) (proj hwT (proj h η))) := by
      rw [Finset.sum_sub_distrib, sum_mass]
      exact sub_nonneg.mpr (mixed_sum h w hw)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro η _
      have hp : 0 ≤ marginalMass ρ S η := ENNReal.toReal_nonneg
      rcases hp.eq_or_lt with hz | hp'
      · rw [← hz, zero_mul, zero_mul, zero_mul, zero_mul]
        have h₁ : 0 ≤ marginalMass ρ T (proj h η) := ENNReal.toReal_nonneg
        have h₂ : 0 ≤ marginalMass ρ W (proj w η) := ENNReal.toReal_nonneg
        have h₃ : 0 ≤ marginalMass ρ (W ∩ T) (proj hwT (proj h η)) := ENNReal.toReal_nonneg
        linarith [div_nonneg (mul_nonneg h₁ h₂) h₃]
      have ht := hp'.trans_le (mass_mono h η)
      have hu := ht.trans_le (mass_mono hwT (proj h η))
      have hW := hp'.trans_le (mass_mono w η)
      have hk := scalar_kl hp (div_pos (mul_pos ht hW) hu)
      rw [Real.log_div hp'.ne' (div_pos (mul_pos ht hW) hu).ne',
        Real.log_div (mul_pos ht hW).ne' hu.ne', Real.log_mul ht.ne' hW.ne'] at hk
      have he := congrArg Real.log (gibbs_split hν h w hw hn η)
      rw [Real.log_mul (mass_gibbs hν _).ne' (mass_gibbs hν _).ne',
          Real.log_mul (mass_gibbs hν _).ne' (mass_gibbs hν _).ne'] at he
      unfold ll
      change _ ≤ _ - _ - _ + marginalMass ρ S η *
        Real.log (marginalMass ρ (W ∩ T) (proj hwT (proj h η)) /
          marginalMass ν (W ∩ T) (proj hwT (proj h η)))
      rw [Real.log_div hp'.ne' (mass_gibbs hν _).ne', Real.log_div ht.ne' (mass_gibbs hν _).ne',
        Real.log_div hW.ne' (mass_gibbs hν _).ne', Real.log_div hu.ne' (mass_gibbs hν _).ne']
      linarith [congrArg (fun x => marginalMass ρ S η * x) he]

end Bath

end
end

section
/-! Existence of the relative entropy density by packing inner cubes. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}

def penalty (d : ℕ) (β : ℝ) := -Real.log (floorRate d β)

theorem penalty_nn (d : ℕ) (β : ℝ) : 0 ≤ penalty d β := by
  apply neg_nonneg.mpr
  refine Real.log_nonpos (floor_pos ..).le ?_
  unfold floorRate
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem rel_max [IsProbabilityMeasure ρ] (hν : isGibbs β ν) (S : Finset (Site d)) :
    rel ρ ν S ≤ penalty d β * S.card := by
  have := hν.1
  have hh := rel_growth (ρ := ρ) hν (Finset.empty_subset S)
  rw [rel_empty, sub_zero, Finset.sdiff_empty, mul_comm] at hh
  exact hh

theorem window_lower [IsProbabilityMeasure ρ] (hν : isGibbs β ν)
    (hs : shiftInvariant ρ) (hv : shiftInvariant ν) (m n : ℕ) (hn : m+1 ≤ n) :
    ((box d (countRad (m+1) n)).card : ℝ) *
      (rel ρ ν (box d (m+1)) - penalty d β * (rim d m).card) ≤ rel ρ ν (box d n) := by
  refine packing (rel ρ ν) _ (fun S _ => rel_nonneg hν S) ?_ hn
  intro a S _ hw
  let B := move a (box d m)
  let W := move a (box d (m+1))
  have hb : B ⊆ W := move_mono a (box_mono (Nat.le_succ _))
  have he : S \ (S \ B) = B := by
    ext j
    have ht : j ∈ B → j ∈ S := fun hj => hw (hb hj)
    simp only [Finset.mem_sdiff]
    tauto
  have hsub : S \ (S \ B) ⊆ W := by rw [he]; exact hb
  have hii : ∀ i ∈ S \ (S \ B), nbr i ⊆ W := by
    rw [he]
    exact fun _ hi => nbr_move hi
  have h := rel_increment (ρ := ρ) hν Finset.sdiff_subset hw hsub hii
  rw [rel_move hs hv] at h
  have hr : (W ∩ (S \ B)).card = (rim d m).card := by
    have eq : W ∩ (S \ B) = W \ B := by
      ext j
      have ht : j ∈ W → j ∈ S := fun hj => hw hj
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [eq, Finset.card_sdiff_of_subset hb]
    unfold W B rim
    rw [move_size, move_size, Finset.card_sdiff_of_subset (box_mono (Nat.le_succ _))]
  have hg := rel_max (ρ := ρ) hν (W ∩ (S \ B))
  rw [hr] at hg
  exact (sub_le_sub_left hg _).trans h

theorem density (hν : isGibbs β ν) (hv : shiftInvariant ν) : HasDensity ν := by
  intro ρ hρ hs
  let A (m : ℕ) := boxEntropy ρ ν (m+1) - penalty d β * fraction d m
  have hb : BddAbove (range A) := by
    refine ⟨penalty d β, ?_⟩
    rintro _ ⟨m,rfl⟩
    have hp : 0 ≤ fraction d m := div_nonneg (Nat.cast_nonneg _) (box_pos ..).le
    exact (sub_le_self _ (mul_nonneg (penalty_nn ..) hp)).trans
      ((div_le_iff₀ (box_pos ..)).mpr (rel_max hν _))
  refine ⟨sSup (range A), ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := (lt_csSup_iff hb (range_nonempty A)).mp hx
    let R := rel ρ ν (box d (m+1)) - penalty d β * (rim d m).card
    have hl : Tendsto (fun n => ((box d (countRad (m+1) n)).card : ℝ) /
        (box d n).card * R) atTop (𝓝 (A m)) := by
      have he : A m = 1 / ((box d (m+1)).card : ℝ) * R := by
        change rel ρ ν (box d (m+1)) / _ - _ = _
        unfold R fraction
        ring
      rw [he]
      exact (grid_limit d (m+1)).mul_const R
    filter_upwards [((hl.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds hm)),
      eventually_ge_atTop m] with n hn hmn
    apply lt_of_lt_of_le (mem_Ioi.mp hn)
    change ((box d (countRad (m+1) (n+1))).card : ℝ) / (box d (n+1)).card * R ≤
      rel ρ ν (box d (n+1)) / (box d (n+1)).card
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (window_lower hν hs hv _ _ (by omega)) (box_pos ..).le
  · intro x hx
    have hh := (fraction_limit d).const_mul (penalty d β)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually (Iio_mem_nhds (sub_pos.mpr hx))] with n hn
    have h := le_csSup hb (mem_range_self (f := A) n)
    change boxEntropy ρ ν (n+1) - penalty d β * fraction d n ≤ sSup (range A) at h
    change boxEntropy ρ ν (n+1) < x
    linarith

end Bath

end
end

section
/-! A uniform lower bound on production when box entropy density is positive. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Bath
open OMA.S_mo_510702

variable {d : ℕ} {β : ℝ} {ν ρ : Measure (Configuration d)}
    {m n : ℕ} [IsProbabilityMeasure ρ]

def factor (β : ℝ) (d m : ℕ) := 2 / floorRate d β ^ (box d m).card

theorem factor_pos (β : ℝ) (d m : ℕ) : 0 < factor β d m :=
  div_pos (by norm_num) (pow_pos (floor_pos ..) _)

theorem window_upper (hν : isGibbs β ν) (hc : ZeroClosed β ρ) (hn : m+1 ≤ n) :
    ((box d (countRad (m+1) n)).card : ℝ) * (penalty d β * (box d m).card) ≤
      penalty d β * (box d n).card +
      factor β d m * (∑ i ∈ box d n, variation β ρ (box d n) i) - rel ρ ν (box d n) := by
  let V := variation β ρ (box d n)
  let C := factor β d m
  let F := fun S : Finset (Site d) =>
    penalty d β * S.card + C * (∑ i ∈ S, V i) - rel ρ ν S
  have hp : 0 ≤ C := (factor_pos ..).le
  refine packing F _ ?_ ?_ hn
  · intro S _
    refine sub_nonneg.mpr ((rel_max hν S).trans (le_add_of_nonneg_right
      (mul_nonneg hp (Finset.sum_nonneg fun _ _ => ?_))))
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  intro a S hs hw
  let B := move a (box d m)
  have hb : B ⊆ S := (move_mono a (box_mono (Nat.le_succ _))).trans hw
  have he : S \ (S \ B) = B := by
    ext j
    have ht : j ∈ B → j ∈ S := fun hj => hb hj
    simp only [Finset.mem_sdiff]
    tauto
  have hii : ∀ i ∈ S \ (S \ B), nbr i ⊆ S := by
    rw [he]
    exact fun _ hi => (nbr_move hi).trans hw
  have hblk := block_estimate hc hν Finset.sdiff_subset hii
  have hcard : B.card = (box d m).card := move_size ..
  rw [he, hcard] at hblk
  have hstep : rel ρ ν S - rel ρ ν (S \ B) ≤ C * ∑ i ∈ B, V i :=
    hblk.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => restrict_after hs β i) hp)
  have hsz : ((S \ B).card : ℝ) + (box d m).card = S.card := by
    rw [← hcard, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card hb]
  have hsum := Finset.sum_sdiff hb (f := V)
  change _ ≤ F S - F (S \ B)
  unfold F
  linarith [congrArg (fun x : ℝ => penalty d β * x) hsz, congrArg (fun x : ℝ => C * x) hsum]

theorem upper_prod (hν : isGibbs β ν) (hc : ZeroClosed β ρ) (hn : m+1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    boxEntropy ρ ν n ≤
      penalty d β - ((box d (countRad (m+1) n)).card : ℝ) / (box d n).card *
        (penalty d β * (box d m).card) +
      factor β d m * (2 * δ + meanProd β ρ n / δ) := by
  have h := window_upper hν hc hn
  have hp := box_pos d n
  have hv : δ * (∑ i ∈ box d n, variation β ρ (box d n) i) ≤
      (box d n).card * (2 * δ^2) + ∑ i ∈ box d n, production β ρ (box d n) i := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => variation_control hc hi hδ
  have hb : (∑ i ∈ box d n, variation β ρ (box d n) i) / (box d n).card ≤
      2 * δ + meanProd β ρ n / δ := by
    unfold meanProd
    field_simp
    linarith
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hb (factor_pos ..).le) _)
  change rel ρ ν (box d n) / (box d n).card ≤ _
  field_simp
  linarith

theorem coercivity (hν : isGibbs β ν) : CoerciveBoxes β ν := by
  intro ε hε
  have hl := (fraction_limit d).const_mul (penalty d β)
  rw [mul_zero] at hl
  obtain ⟨m, hm⟩ := (hl.eventually (Iio_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  have hp := factor_pos β d m
  let C := factor β d m
  let δ := ε / (8*C)
  have hC : 0 < C := hp
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ^2, sq_pos_of_pos hδ, ?_⟩
  have he : C * δ = ε / 8 := by unfold δ; field_simp
  have ht := (pack_limit d m (penalty d β)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (Iio_mem_nhds (mem_Iio.mp hm)), eventually_ge_atTop m]
    with n hn hmn
  intro ρ hρ hc hlarge
  have hh := hlarge.trans (upper_prod hν hc (Nat.succ_le_succ hmn) hδ)
  by_contra! hsmall
  have hs : meanProd β ρ (n+1) / δ < δ := (div_lt_iff₀ hδ).mpr (by rwa [← sq])
  have h₁ := mul_lt_mul_of_pos_left hs hp
  have h₂ := hn
  simp only [Function.comp_apply] at h₂
  unfold C at he
  linarith

end Bath

end
end

section
/-! Entropy density along the heat bath evolution. -/

theorem OMA.solution : type_of% @OMA.S_mo_510702.main := by
  intro d _ β _ μ ν h0 hm hv hν
  exact Bath.reduction h0 hm hν (Bath.density hν hv) (Bath.coercivity hν)
end
