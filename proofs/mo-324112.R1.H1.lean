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
variable {d n : ℕ} [Nonempty (Fin n)] (P : Instance d n)

theorem lowerShift (w : W n) (b : ℝ) (x : E d) :
    lowerEnvelope P (fun i => w i-b) x = lowerEnvelope P w x + b := by
  obtain ⟨i,hi⟩ := lower_attained P w x
  obtain ⟨j,hj⟩ := lower_attained P (fun i => w i-b) x
  have a := lower_le P (fun i => w i-b) x i
  have g := lower_le P w x j
  simp only [cost] at hi hj a g
  linarith

theorem dualShift (w : W n) (b : ℝ) : dual P (fun i => w i-b) = dual P w := by
  letI := P.prob
  have h (x : E d) : lowerEnvelope P (fun i => w i-b) x-lowerEnvelope P 0 x =
      (lowerEnvelope P w x-lowerEnvelope P 0 x)+b := by rw [lowerShift];ring
  simp only [dual,h,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,P.total,one_mul]
  rw [integral_add (increment_integrable P w 0) (integrable_const b)]
  simp

theorem continuousDual : Continuous (dual P) := by
  letI := P.prob
  have a : Continuous (fun w : W n => ∑ i, P.α i*w i) := by fun_prop
  have b : LipschitzWith 1 (fun w : W n => ∫ x, lowerEnvelope P w x -lowerEnvelope P 0 x ∂P.μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro w v
    simp only [dist_eq_norm,NNReal.coe_one,one_mul]
    rw [←integral_sub (increment_integrable P w 0) (increment_integrable P v 0)]
    simp only [sub_sub_sub_cancel_right]
    calc
      _ ≤ ∫ x, ‖lowerEnvelope P w x-lowerEnvelope P v x‖ ∂P.μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖w-v‖ ∂P.μ := integral_mono (increment_integrable P w v).norm (integrable_const _) (fun x => envelope_lip P w v x)
      _ = _ := by simp
  exact a.add b.continuous

theorem tailCompact {δ : ℝ} (hd : 0<δ) : ∃ K : Set (E d), IsCompact K ∧ P.μ.real Kᶜ < δ := by
  letI := P.prob
  obtain ⟨K,_,hk,_,small⟩ := (MeasurableSet.univ : MeasurableSet (univ : Set (E d))).exists_isCompact_isClosed_sdiff_lt
    (μ := P.μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨K,hk,?_⟩
  have hh : (univ \ K) = Kᶜ := by ext x; simp
  rw [hh] at small
  simpa [Measure.real,ENNReal.toReal_ofReal hd.le] using (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top small)
end LaguerreTransport

end

noncomputable section
namespace LaguerreTransport
open OMA.S_mo_324112 MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {d n : ℕ} [Nonempty (Fin n)] (P : Instance d n)

theorem boundCosts (K : Set (E d)) (hk : IsCompact K) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈K, ∀ j, dist x (P.site j)^2 ≤ C := by
  let S (x : E d) := ∑ i, dist x (P.site i)^2
  have cont : Continuous S := by dsimp [S];fun_prop
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun x hx j => ?_⟩
  have sub : dist x (P.site j)^2 ≤ S x := Finset.single_le_sum (f := fun i => dist x (P.site i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact sub.trans ((le_abs_self _).trans ((hm x hx).trans (le_max_right _ _)))

theorem integralUpper (K : Set (E d)) (hk : IsCompact K) (C : ℝ) (hc : 0≤C)
    (bounded : ∀ x∈K, ∀ j, dist x (P.site j)^2 ≤ C) (v : W n) (j k : Fin n)
    (minim : ∀ i, v j ≤ v i) (neg : ∀ i, v i≤0) (zero : v k=0) :
    (∫ x, lowerEnvelope P v x-lowerEnvelope P 0 x ∂P.μ) ≤ C+P.μ.real Kᶜ*(-v j) := by
  classical
  letI := P.prob
  have nn (x : E d) : 0≤lowerEnvelope P 0 x := le_ciInf (fun i => by simp)
  have mom := (integrable_const (-v j) : Integrable (fun _ : E d => -v j) P.μ).indicator hk.isClosed.measurableSet.compl
  calc
    _ ≤ ∫ x, C+Kᶜ.indicator (fun _ => -v j) x ∂P.μ := by
      apply integral_mono (increment_integrable P v 0) ((integrable_const C).add mom)
      intro x
      by_cases hx : x∈K
      · have a := lower_le P v x k
        simp [hx]
        simp only [cost,zero,sub_zero] at a
        linarith [bounded x hx k,nn x]
      · have h := range_bound P v 0 x (-v j) (fun i => by simp [abs_of_nonpos (neg i)]; exact minim i)
        simp [hx]
        linarith [(abs_le.mp h).2]
    _ = _ := by rw [integral_add (integrable_const _) mom,integral_indicator_const _ hk.isClosed.measurableSet.compl];simp [smul_eq_mul]

theorem attained : ∃ w, optimum P w := by
  classical
  letI := P.prob
  obtain ⟨jα,hα⟩ := exists_eq_ciInf_of_finite (f := P.α)
  let δ := P.α jα
  have dpos : 0<δ := P.positive _
  have dmin (j : Fin n) : δ ≤ P.α j := hα.le.trans (ciInf_le (Finite.bddBelow_range _) j)
  obtain ⟨K,hK,small⟩ := tailCompact P (half_pos dpos)
  obtain ⟨C,c0,bounded⟩ := boundCosts P K hK
  let B := 2*(C+1)/δ
  have bpos : 0 < B := by dsimp [B];positivity
  let box : Set (W n) := Icc (fun _ => -B) 0
  have zbox : (0 : W n)∈box := ⟨fun _ => neg_nonpos.mpr bpos.le,le_rfl⟩
  obtain ⟨w,_,best⟩ := (isCompact_Icc : IsCompact box).exists_isMaxOn ⟨0,zbox⟩ (continuousDual P).continuousOn
  refine ⟨w,fun u => ?_⟩
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := u)
  let v (i : Fin n) := u i-u k
  have shift : dual P v=dual P u := dualShift _ _ _
  rw [←shift]
  have neg (i : Fin n) : v i ≤ 0 := sub_nonpos.mpr ((le_ciSup (Finite.bddAbove_range _) i).trans hk.ge)
  have zero : v k=0 := sub_self _
  obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := v)
  have minim (i : Fin n) : v j ≤ v i := hj.le.trans (ciInf_le (Finite.bddBelow_range _) i)
  by_cases inside : -B ≤ v j
  · exact best ⟨fun i => inside.trans (minim i),neg⟩
  have low : 0≤dual P w := by simpa [dual] using best zbox
  have lin : (∑ i, P.α i*v i) ≤ P.α j*v j := by
    have s := Finset.single_le_sum (f := fun i => -(P.α i*v i))
      (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (P.positive i).le (neg i))) (Finset.mem_univ j)
    simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using s
  have lin' := lin.trans (mul_le_mul_of_nonpos_right (dmin j) (neg j))
  have ints := integralUpper P K hK C c0 bounded v j k minim neg zero
  have tail := mul_le_mul_of_nonneg_right small.le (neg_nonneg.mpr (neg j))
  have gap : B < -v j := by linarith only [not_le.mp inside]
  have prod := (div_lt_iff₀ dpos).mp gap
  apply le_trans _ low
  dsimp only [dual]
  linarith only [lin',ints,tail,prod]
end LaguerreTransport

end

theorem OMA.solution : OMA.R_mo_324112_R1.H1 := by
  intro d n _ hn P
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact LaguerreTransport.attained P
