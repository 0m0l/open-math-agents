import OMAReductions.R_mo_324112_R1
/- Prescribed masses for Laguerre cells, following the finite-target transport dual
   discussed in MathOverflow 324112. The baseline envelope removes the need for moments. -/

noncomputable section
namespace LaguerreTransport
open OMA.S_mo_324112 MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {d n : ℕ} [Nonempty (Fin n)] (P : Instance d n)

def cost (w : W n) (x : E d) (i : Fin n) : ℝ := dist x (P.site i)^2-w i

theorem lower_le (w : W n) (x : E d) (i : Fin n) : lowerEnvelope P w x ≤ cost P w x i :=
  ciInf_le (Finite.bddBelow_range _) i

theorem lower_attained (w : W n) (x : E d) : ∃ i, cost P w x i=lowerEnvelope P w x :=
  exists_eq_ciInf_of_finite

theorem lower_of_cell {w : W n} {x : E d} {i : Fin n} (h : x ∈ cell P w i) :
    lowerEnvelope P w x=cost P w x i := le_antisymm (lower_le _ _ _ _) (le_ciInf h)

theorem cell_measurable (w : W n) (i : Fin n) : MeasurableSet (cell P w i) := by
  have eq : cell P w i = ⋂ j, {x | cost P w x i ≤ cost P w x j} := by ext x; simp [cell,cost]
  rw [eq];apply MeasurableSet.iInter;intro j
  apply measurableSet_le <;> unfold cost <;> fun_prop

theorem envelope_measurable (w : W n) : Measurable (lowerEnvelope P w) := by
  unfold lowerEnvelope
  apply Measurable.iInf
  intro i;fun_prop

theorem range_bound (w v : W n) (x : E d) (K : ℝ) (bound : ∀ i, |w i-v i|≤K) :
    |lowerEnvelope P w x-lowerEnvelope P v x| ≤ K := by
  obtain ⟨i,hi⟩ := lower_attained P w x
  obtain ⟨j,hj⟩ := lower_attained P v x
  have a := lower_le P v x i
  have b := lower_le P w x j
  unfold cost at hi hj a b
  obtain ⟨li,ui⟩ := abs_le.mp (bound i)
  obtain ⟨lj,uj⟩ := abs_le.mp (bound j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem envelope_lip (w v : W n) (x : E d) :
    |lowerEnvelope P w x-lowerEnvelope P v x|≤‖w-v‖ := by
  apply range_bound
  intro i
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (w-v) i

theorem increment_integrable (w v : W n) :
    Integrable (fun x => lowerEnvelope P w x-lowerEnvelope P v x) P.μ := by
  letI := P.prob
  exact Integrable.of_bound ((envelope_measurable P w).sub (envelope_measurable P v)).aestronglyMeasurable
    ‖w-v‖ (Eventually.of_forall (fun x => envelope_lip P w v x))
end LaguerreTransport

end

noncomputable section
namespace LaguerreTransport
open OMA.S_mo_324112 MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {d n : ℕ} (P : Instance d n)

theorem hyperplane_null (v : E d) (hv : v≠0) (c : ℝ) :
    volume {x : E d | ⟪x,v⟫=c}=0 := by
  let A : AffineSubspace ℝ (E d) :=
    { carrier := {x | ⟪x,v⟫=c}
      smul_vsub_vadd_mem' := by
        intro r a b z ha hb hz
        change ⟪a,v⟫=c at ha
        change ⟪b,v⟫=c at hb
        change ⟪z,v⟫=c at hz
        change ⟪r • (a-b) + z,v⟫=c
        simp [inner_add_left,real_inner_smul_left,inner_sub_left,ha,hb,hz] }
  apply Measure.addHaar_affineSubspace volume A
  intro top
  have allv (x : E d) : ⟪x,v⟫=c := by change x∈A;rw [top];trivial
  have c0 := allv 0
  simp at c0
  have z := allv v
  rw [←c0] at z
  exact hv (inner_self_eq_zero.mp z)

theorem no_ties (w : W n) : ∀ᵐ x ∂P.μ, ∀ i j : Fin n, i≠j → cost P w x i ≠ cost P w x j := by
  simp only [ae_all_iff]
  intro i j
  intro eq
  have neq : P.site i-P.site j ≠ 0 := sub_ne_zero.mpr (P.distinct.ne eq)
  let c := (‖P.site i‖^2-‖P.site j‖^2-w i+w j)/2
  have h := P.ac (hyperplane_null (P.site i-P.site j) neq c)
  have ev : ∀ᵐ x ∂P.μ, x ∉ {x : E d | ⟪x,P.site i-P.site j⟫=c} := by simpa only [ae_iff,not_not,mem_setOf_eq] using h
  filter_upwards [ev] with x hx
  intro tie
  apply hx
  change ⟪x,P.site i-P.site j⟫=c
  rw [inner_sub_right]
  simp only [cost,dist_eq_norm,norm_sub_sq_real] at tie
  dsimp [c];linarith

theorem coord (w : W n) (i j : Fin n) : Continuous (fun s => Function.update w i s j) := by
  by_cases e : j=i
  · subst j;simp only [Function.update_self];fun_prop
  · simpa [Function.update_of_ne e] using (continuous_const : Continuous (fun _ : ℝ => w j))

theorem moveCost (w : W n) (i j : Fin n) (x : E d) : Continuous (fun s => cost P (Function.update w i s) x j) :=
  continuous_const.sub (coord _ _ _)

theorem stable [Nonempty (Fin n)] (w : W n) (i : Fin n) (x : E d)
    (tie : ∀ j k : Fin n, j≠k → cost P w x j ≠ cost P w x k) :
    ∃ k : Fin n, ∀ᶠ s in 𝓝 (w i), x ∈ cell P (Function.update w i s) k ∧
      (x ∈ cell P (Function.update w i s) i ↔ i=k) := by
  obtain ⟨k,hk⟩ := lower_attained P w x
  have strict (j : Fin n) (h : k≠j) : cost P w x k < cost P w x j :=
    lt_of_le_of_ne (hk.le.trans (lower_le _ _ _ _)) (tie k j h)
  have ev : ∀ᶠ s in 𝓝 (w i), ∀ j : Fin n, k≠j → cost P (Function.update w i s) x k < cost P (Function.update w i s) x j := by
    rw [Filter.eventually_all]
    intro j
    by_cases kj : k=j
    · exact Eventually.of_forall (fun _ a => (a kj).elim)
    have st : cost P (Function.update w i (w i)) x k < cost P (Function.update w i (w i)) x j := by simpa using strict j kj
    exact ((moveCost P w i k x).continuousAt.eventually_lt (moveCost P w i j x).continuousAt st).mono (fun _ lt _ => lt)
  refine ⟨k,ev.mono (fun s hs => ?_)⟩
  have hc : x ∈ cell P (Function.update w i s) k := by
    intro j;by_cases eq : k=j
    · subst j;exact le_rfl
    · exact (hs j eq).le
  refine ⟨hc,fun h => ?_,fun eq => eq ▸ hc⟩
  by_contra ne
  exact (hs i (Ne.symm ne)).not_ge (h k)
end LaguerreTransport

end

noncomputable section
namespace LaguerreTransport
open OMA.S_mo_324112 MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {d n : ℕ} [Nonempty (Fin n)] (P : Instance d n)

def mark (w : W n) (i : Fin n) : E d → ℝ := (cell P w i).indicator (fun _ => 1)

theorem markInt (w : W n) (i : Fin n) : ∫ x, mark P w i x ∂P.μ = mass P w i := by
  rw [mark, integral_indicator_const _ (cell_measurable P w i)]
  simp [mass]

theorem markMeas (w : W n) (i : Fin n) : Measurable (mark P w i) :=
  measurable_const.indicator (cell_measurable P w i)

theorem continuousProfile (w : W n) (i : Fin n) : Continuous (profile P w i) := by
  classical
  letI := P.prob
  apply continuous_iff_continuousAt.mpr
  intro u
  let A (s : ℝ) := Function.update w i s
  have conv : ∀ᵐ x ∂P.μ, Tendsto (fun s => mark P (A s) i x) (𝓝 u) (𝓝 (mark P (A u) i x)) := by
    filter_upwards [no_ties P (A u)] with x tie
    obtain ⟨k,hloc⟩ := stable P (A u) i x tie
    have ev : ∀ᶠ s in 𝓝 u, x ∈ cell P (A s) i ↔ i=k := by
      simpa [A] using hloc.mono (fun _ hx => hx.2)
    have base := ev.self_of_nhds
    apply tendsto_const_nhds.congr' _
    filter_upwards [ev] with s h
    simp only [mark,indicator_apply,base,h]
  have bd (s : ℝ) (x : E d) : ‖mark P (A s) i x‖ ≤ 1 := by
    by_cases mem : x∈cell P (A s) i <;> simp [mark,mem]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := P.μ) (fun _ => (1:ℝ))
    (Eventually.of_forall (fun s => (markMeas P (A s) i).aestronglyMeasurable))
    (Eventually.of_forall (fun s => Eventually.of_forall (bd s)))
    (integrable_const _) conv
  change Tendsto (fun s => mass P (A s) i) (𝓝 u) (𝓝 (mass P (A u) i))
  simpa only [markInt] using lim

theorem vary (w : W n) (i : Fin n) : HasDerivAt (fun s => dual P (Function.update w i s))
    (P.α i-mass P w i) (w i) := by
  classical
  letI := P.prob
  let A (s : ℝ) := Function.update w i s
  let F (s : ℝ) (x : E d) := lowerEnvelope P (A s) x-lowerEnvelope P 0 x
  have lip (x : E d) : LipschitzOnWith 1 (fun s => F s x) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [F,Real.dist_eq,sub_sub_sub_cancel_right,NNReal.coe_one,one_mul]
    apply range_bound
    intro j
    by_cases eq : j=i
    · subst j;simp [A]
    · simp [A,Function.update_of_ne eq]
  have deriv : ∀ᵐ x ∂P.μ, HasDerivAt (fun s => F s x) (-mark P w i x) (w i) := by
    filter_upwards [no_ties P w] with x tie
    obtain ⟨k,ev⟩ := stable P w i x tie
    have base : x ∈ cell P w i ↔ i=k := by simpa using ev.self_of_nhds.2
    have agree : (fun s => F s x) =ᶠ[𝓝 (w i)] (fun s => cost P (A s) x k - lowerEnvelope P 0 x) :=
      ev.mono (fun s hs => congrArg (· - lowerEnvelope P 0 x) (lower_of_cell P hs.1))
    apply HasDerivAt.congr_of_eventuallyEq _ agree
    by_cases eq : i=k
    · subst k
      simpa [A,cost,mark,indicator_apply,base] using ((hasDerivAt_id (w i)).const_sub (dist x (P.site i)^2)).sub_const (lowerEnvelope P 0 x)
    · simp [A,cost,mark,indicator_apply,base,eq,Function.update_of_ne (Ne.symm eq)]
      exact hasDerivAt_const _ _
  have D := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := P.μ) (F := F) (s := univ) (bound := fun _ => (1:ℝ)) univ_mem
    (Eventually.of_forall (fun s => ((envelope_measurable P (A s)).sub (envelope_measurable P 0)).aestronglyMeasurable))
    (increment_integrable P (A (w i)) 0) (markMeas P w i).neg.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa using lip x)) (integrable_const _) deriv).2
  have wt (j : Fin n) : HasDerivAt (fun s => P.α j*A s j) (if j=i then P.α i else 0) (w i) := by
    by_cases eq : j=i
    · subst j; simpa [A] using (hasDerivAt_id (w i)).const_mul (P.α i)
    · simpa [A,Function.update_of_ne eq,eq] using hasDerivAt_const (w i) (P.α j*w j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => wt j)
  simpa [dual,A,F,integral_neg,markInt,sub_eq_add_neg,Pi.add_def] using hsum.add D
end LaguerreTransport

end

theorem OMA.solution : OMA.R_mo_324112_R1.H2 := by
  intro d n _ hn P w i
  letI : Nonempty (Fin n) := ⟨i⟩
  exact ⟨LaguerreTransport.continuousProfile P w i,LaguerreTransport.vary P w i⟩
