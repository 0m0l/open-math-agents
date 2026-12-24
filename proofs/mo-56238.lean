import OMAStatements.S_mo_56238

open OMA.S_mo_56238 Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace DrivenMathieu

theorem propDeriv (A : Op) (t : ℝ) : HasDerivAt (prop A) (A * prop A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem propCont (A : Op) : Continuous (prop A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (propDeriv A t).continuousAt

theorem propInv (A : Op) (t : ℝ) : prop A t * prop A (-t) = 1 := by
  letI : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℝ Op
  change NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1
  rw [neg_smul t A]
  exact (NormedSpace.exp_add_of_commute (Commute.refl (t • A)).neg_right).symm.trans (by simp)

theorem propBound (A : Op) (t : ℝ) : ‖prop A t‖ ≤ Real.exp (|t| *‖A‖) := by
  rw [prop,NormedSpace.exp_eq_tsum ℝ]
  apply tsum_of_norm_bounded
    (show HasSum (fun n : ℕ ↦ (|t| *‖A‖)^n/(n.factorial:ℝ)) _ from
      by simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (|t| *‖A‖))
  intro n
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simpa [div_eq_mul_inv,mul_comm,norm_smul] using
    (mul_le_mul_of_nonneg_left (norm_pow_le (t • A) n) (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹))

theorem pulseApply (q Ω t : ℝ) (s : State) : pulse q Ω t s = (0,q*Ω^2/2*Real.cos (Ω*t)*s.1) := rfl

theorem pulseNorm (q Ω t : ℝ) : ‖pulse q Ω t‖ ≤ |q| *Ω^2/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [pulseApply]
  have zf : |z.1| ≤ ‖z‖ := norm_fst_le z
  change max |(0:ℝ)| |q*Ω^2/2*Real.cos (Ω*t)*z.1| ≤ _
  rw [abs_zero,max_eq_right (abs_nonneg _),abs_mul,abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg Ω)]
  norm_num
  calc
    _ ≤ (|q| *Ω^2/2)*1*‖z‖ := by gcongr; exact Real.abs_cos_le_one _
    _ = _ := by ring

theorem pulseCont (q Ω : ℝ) : Continuous (pulse q Ω) := by
  let B : Op := (0 : State →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have he (t : ℝ) : pulse q Ω t = (q*Ω^2/2*Real.cos (Ω*t)) • B := by ext x <;> simp [pulse,B]
  change Continuous (fun t ↦ pulse q Ω t)
  simp_rw [he]
  fun_prop

theorem intCont (A : Op) (q Ω : ℝ) : Continuous (interaction A q Ω) :=
  (((propCont A).comp continuous_neg).mul (pulseCont q Ω)).mul (propCont A)

theorem intBound {A : Op} {q Ω T s : ℝ} (hs : |s| ≤ T) :
    ‖interaction A q Ω s‖ ≤ (Real.exp (T*‖A‖))^2*(|q| *Ω^2/2) := by
  have one (u : ℝ) (hu : |u| ≤ T) : ‖prop A u‖ ≤ Real.exp (T*‖A‖) :=
    (propBound A u).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
  calc
    _ ≤ (‖prop A (-s)‖*‖pulse q Ω s‖)*‖prop A s‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.exp (T*‖A‖)*(|q| *Ω^2/2))*Real.exp (T*‖A‖) := by
      gcongr
      · exact one _ (by simpa using hs)
      · exact pulseNorm .. 
      · exact one _ hs
    _ = _ := by ring

theorem rhsEq (β a q Ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : State) :
    rhs β a q Ω f t z = base β a Ω z + pulse q Ω t z + (0,f t) := by
  ext <;> simp [rhs,base,pulseApply,smul_eq_mul] <;> ring

theorem ansatz (q Ω ω t : ℝ) :
    let m := fun s ↦ 1-q/2*Real.cos (Ω*s)
    let u := fun s ↦ Real.cos (ω*s)*m s
    let v := fun s ↦ Real.sin (ω*s)*m s
    u t*deriv v t-deriv u t*v t = ω*(m t)^2 := by
  dsimp only
  let m := fun s ↦ 1-q/2*Real.cos (Ω*s)
  let m' := -(q/2)*(-Real.sin (Ω*t)*Ω)
  have dm : HasDerivAt m m' t := by
    simpa [m,m',mul_assoc] using ((((hasDerivAt_id t).const_mul Ω).cos.const_mul (q/2)).const_sub 1)
  have d1 := ((((hasDerivAt_id t).const_mul ω).cos).mul dm).deriv
  have d2 := ((((hasDerivAt_id t).const_mul ω).sin).mul dm).deriv
  change Real.cos (ω*t)*m t*deriv (fun s ↦ Real.sin (ω*s)*m s) t -
    deriv (fun s ↦ Real.cos (ω*s)*m s) t*(Real.sin (ω*t)*m t) = _
  simp only [Pi.mul_def,id_eq,mul_one] at d1 d2
  rw [d1,d2]
  change _ = ω*(m t)^2
  linear_combination ω*(m t)^2*Real.sin_sq_add_cos_sq (ω*t)

end DrivenMathieu


open OMA.S_mo_56238 Set Filter MeasureTheory
open scoped Interval Topology
namespace DrivenMathieu

theorem integralMajorant {f : ℝ → State} (n : ℕ) (t C K : ℝ)
    (hf : ∀ s ∈ Set.uIcc 0 t, ‖f s‖ ≤ K*((K*|s|)^n / (n.factorial:ℝ)*C)) :
    ‖∫ s in 0..t, f s‖ ≤ (K*|t|)^(n+1) / ((n+1).factorial:ℝ)*C := by
  rw [intervalIntegral.norm_intervalIntegral_eq]
  let B : ℝ := K^(n+1)/n.factorial*C
  calc
    _ ≤ ∫ s in Ι (0:ℝ) t, B * |s-0|^n := by
      apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
      filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (Ι (0:ℝ) t))] with s hs
      calc
        ‖f s‖ ≤ _ := hf s (uIoc_subset_uIcc hs)
        _ = _ := by dsimp [B]; rw [mul_pow,pow_succ]; simp; ring
    _ = _ := by
      rw [MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc]
      dsimp [B]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
      simp only [sub_zero,div_eq_mul_inv,mul_inv_rev]
      ring

variable {A : Op} {q Ω : ℝ} {f : ℝ → ℝ} {z : State}

theorem forceCont (A : Op) (hf : Continuous f) :
    Continuous (fun t ↦ prop A (-t) (0,f t)) :=
  ((propCont A).comp continuous_neg).clm_apply (continuous_const.prodMk hf)

theorem termCont (hf : Continuous f) (n : ℕ) : Continuous (term A q Ω f z n) := by
  induction n with
  | zero => exact continuous_const.add (continuous_iff_continuousAt.mpr fun t ↦ ((forceCont A hf).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  | succ n ih => exact continuous_iff_continuousAt.mpr fun t ↦ (((intCont A q Ω).clm_apply ih).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem termBound {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H) (bh : ∀ s, |s| ≤ T → |f s| ≤ H)
    (n : ℕ) (t : ℝ) (ht : |t| ≤ T) :
    let E := Real.exp (T*‖A‖)
    let K := E^2*(|q| *Ω^2/2)
    ‖term A q Ω f z n t‖ ≤ (K*|t|)^n/(n.factorial:ℝ)*(‖z‖+T*E*H) := by
  dsimp only
  let E := Real.exp (T*‖A‖)
  let K := E^2*(|q| *Ω^2/2)
  let C := ‖z‖+T*E*H
  change _ ≤ (K*|t|)^n/(n.factorial:ℝ)*C
  have Epos : 0 ≤ E := (Real.exp_pos _).le
  have Kpos : 0 ≤ K := by dsimp [K]; positivity
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
  induction n generalizing t with
  | zero =>
    simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    apply (norm_add_le _ _).trans
    dsimp only [C]
    apply add_le_add_right
    calc
      _ ≤ E*H*|t-0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        apply ((prop A (-s)).le_opNorm _).trans
        apply mul_le_mul _ _ (norm_nonneg _) Epos
        · apply (propBound A (-s)).trans
          rw [abs_neg]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hst.trans ht) (norm_nonneg _))
        · simpa [Prod.norm_def,Real.norm_eq_abs] using bh s (hst.trans ht)
      _ ≤ T*E*H := by rw [sub_zero]; calc
                        _ ≤ E*H*T := mul_le_mul_of_nonneg_left ht (mul_nonneg Epos hH)
                        _ = _ := by ring
  | succ n ih =>
    apply integralMajorant
    intro s hs
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    exact ((interaction A q Ω s).le_opNorm _).trans
      (mul_le_mul (intBound (hst.trans ht)) (ih s (hst.trans ht)) (norm_nonneg _) Kpos)

theorem localForcing (hf : Continuous f) (T : ℝ) :
    ∃ H, 0 ≤ H ∧ ∀ s, |s| ≤ T → |f s| ≤ H := by
  obtain ⟨B,hB⟩ := (@isCompact_Icc ℝ _ _ _ (-T) T).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 0 B,le_max_left ..,fun s hs ↦ (hB s (abs_le.mp hs)).trans (le_max_right ..)⟩

theorem sumTerm (hf : Continuous f) (t : ℝ) : Summable (fun n ↦ term A q Ω f z n t) := by
  obtain ⟨H,hH,bh⟩ := localForcing hf |t|
  exact ((Real.summable_pow_div_factorial _).mul_right _).of_norm_bounded
    (fun n ↦ termBound (abs_nonneg t) hH bh n t le_rfl)

theorem transformedDeriv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑' n, term A q Ω f z n s)
      (prop A (-t) (0,f t)+interaction A q Ω t (∑' n, term A q Ω f z n t)) t := by
  let R := |t|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht : t ∈ Ioo (-R) R := by
    dsimp [R]; constructor <;> linarith [le_abs_self t,neg_abs_le t]
  obtain ⟨H,hH,bh⟩ := localForcing hf R
  let E := Real.exp (R*‖A‖)
  let K := E^2*(|q| *Ω^2/2)
  let C := ‖z‖+R*E*H
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C,E]; positivity
  have tail : HasDerivAt (fun s ↦ ∑' n, term A q Ω f z (n+1) s)
      (∑' n, interaction A q Ω t (term A q Ω f z n t)) t := by
    apply hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ K*((K*R)^n/(n.factorial:ℝ)*C))
      (t := Ioo (-R) R) (y₀ := t) (y := t)
      (g := fun n s ↦ term A q Ω f z (n+1) s)
      (g' := fun n s ↦ interaction A q Ω s (term A q Ω f z n s))
    · exact ((Real.summable_pow_div_factorial _).mul_right C).mul_left K
    · exact isOpen_Ioo
    · exact isPreconnected_Ioo
    · intro n s _
      exact (((intCont A q Ω).clm_apply (termCont hf n)).integral_hasStrictDerivAt 0 s).hasDerivAt
    · intro n s hs
      have lim : |s| ≤ R := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
      apply ((interaction A q Ω s).le_opNorm _).trans
      apply mul_le_mul (intBound lim) _ (norm_nonneg _) hK
      calc
        ‖term A q Ω f z n s‖ ≤ (K*|s|)^n/(n.factorial:ℝ)*C := termBound hR hH bh n s lim
        _ ≤ _ := by gcongr
    · exact ht
    · exact (summable_nat_add_iff 1).2 (sumTerm hf t)
    · exact ht
  have zero : HasDerivAt (term A q Ω f z 0) (prop A (-t) (0,f t)) t :=
    ((forceCont A hf).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z
  have full := zero.add tail
  rw [← (interaction A q Ω t).map_tsum (sumTerm hf t)] at full
  have eq : (fun s ↦ ∑' n, term A q Ω f z n s) = (term A q Ω f z 0 + fun s ↦ ∑' n, term A q Ω f z (n+1) s) :=
    funext fun s ↦ (sumTerm hf s).tsum_eq_zero_add
  rw [eq]
  exact full

end DrivenMathieu


open OMA.S_mo_56238 Set Filter MeasureTheory
open scoped Interval Topology NNReal
namespace DrivenMathieu

theorem initVal (A : Op) (q Ω : ℝ) (f : ℝ → ℝ) (z : State) :
    solution A q Ω f z 0 = z := by
  letI : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℝ Op
  unfold solution
  rw [tsum_eq_single 0]
  · simp [prop,term]
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [term]

theorem solDeriv (β a q Ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (z : State) (t : ℝ) :
    let A := base β a Ω
    let V := solution A q Ω f z
    HasDerivAt V (rhs β a q Ω f t (V t)) t := by
  let A := base β a Ω
  have inv (u : State) : prop A t (prop A (-t) u) = u :=
    congrArg (fun (B : Op) ↦ B u) (propInv A t)
  apply ((propDeriv A t).clm_apply (transformedDeriv (z:=z) (q:=q) (Ω:=Ω) hf t)).congr_deriv
  rw [rhsEq,map_add]
  dsimp only [A] at inv ⊢
  simp only [solution,interaction,ContinuousLinearMap.mul_apply,inv,add_comm,add_assoc,add_left_comm]

theorem errorBound (A : Op) (q Ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (z : State)
    (T H : ℝ) (hT : 0 ≤ T) (hH : 0 ≤ H) (bh : ∀ s, |s| ≤ T → |f s| ≤ H) :
    let E := Real.exp (T*‖A‖)
    let K := E^2*(|q| *Ω^2/2)
    let C := ‖z‖+T*E*H
    ∀ N : ℕ, ∀ t : ℝ, |t| ≤ T →
      ‖solution A q Ω f z t-prop A t (∑ n ∈ Finset.range N, term A q Ω f z n t)‖ ≤
      E*C*(Real.exp (K*|t|)-∑ n ∈ Finset.range N, (K*|t|)^n/(n.factorial:ℝ)) := by
  intro E K C N t ht
  let b := fun n : ℕ ↦ (K*|t|)^n/(n.factorial:ℝ)
  let v := fun n ↦ term A q Ω f z n t
  have vs : Summable v := sumTerm hf t
  have bs : HasSum b (Real.exp (K*|t|)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (K*|t|)
  have a1 := vs.sum_add_tsum_nat_add N
  have a2 := bs.summable.sum_add_tsum_nat_add N
  have tv : (∑' n, v n) - ∑ n ∈ Finset.range N, v n = ∑' n, v (n+N) := by
    rw [← a1]; abel
  have tb : (∑' n, b (n+N)) = Real.exp (K*|t|)-∑ n ∈ Finset.range N,b n := by
    rw [← bs.tsum_eq,← a2]; abel
  change ‖prop A t (∑' n, v n)-prop A t (∑ n ∈ Finset.range N, v n)‖ ≤ _
  rw [← map_sub,tv]
  calc
    _ ≤ ‖prop A t‖*‖∑' n, v (n+N)‖ := (prop A t).le_opNorm _
    _ ≤ E*((∑' n, b (n+N))*C) := by
      apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
      · exact (propBound A t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
      · apply tsum_of_norm_bounded (((summable_nat_add_iff N).2 bs.summable).hasSum.mul_right C)
        exact fun n ↦ termBound hT hH bh (n+N) t ht
    _ = _ := by rw [tb]; ring

theorem residual (β a q Ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (z : State)
    (T δ ε : ℝ) (Z Z' : ℝ → State) (_hT : 0 ≤ T) (hz : ‖Z 0-z‖ ≤ δ)
    (hZ : ∀ s ∈ Icc 0 T, HasDerivAt Z (Z' s) s ∧ ‖Z' s-rhs β a q Ω f s (Z s)‖ ≤ ε) :
    let A := base β a Ω
    let V := solution A q Ω f z
    ∀ t ∈ Icc 0 T, ‖Z t-V t‖ ≤ gronwallBound δ (‖A‖+|q| *Ω^2/2) ε t := by
  intro A V
  let K : ℝ≥0 := ⟨‖A‖+|q| *Ω^2/2, by positivity⟩
  have lip (s : ℝ) : LipschitzWith K (rhs β a q Ω f s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,rhsEq,rhsEq]
    have eq : A x + pulse q Ω s x + (0,f s) - (A y + pulse q Ω s y + (0,f s)) =
      (A+pulse q Ω s) (x-y) := by simp only [map_sub,ContinuousLinearMap.add_apply]; abel
    rw [eq]
    exact ((A+pulse q Ω s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add_right (pulseNorm q Ω s) _)) (norm_nonneg _))
  have dv := solDeriv β a q Ω hf z
  have h := dist_le_of_approx_trajectories_ODE (f:=Z) (g:=V) (a:=0) (b:=T)
    (εf:=ε) (εg:=0) lip
    (fun s hs ↦ (hZ s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hZ s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs ↦ by simpa only [dist_eq_norm] using (hZ s (Ico_subset_Icc_self hs)).2)
    (fun s _ ↦ (dv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (dv s).hasDerivWithinAt)
    (fun s _ ↦ by simp [V,A])
    (show dist (Z 0) (V 0) ≤ δ by simpa [V,initVal,dist_eq_norm] using hz)
  intro t ht
  have := h t ht
  rw [dist_eq_norm,add_zero,sub_zero] at this
  exact this

theorem harmonicError (β a q Ω F t : ℝ) :
    let A := base β a Ω
    let κ := a*Ω^2/4
    let d := κ-Ω^2
    let b := β*Ω
    let D := d^2+b^2
    let c := F/κ
    let U := (Ω^2*c/2)*d/D
    let S := (Ω^2*c/2)*b/D
    let Z := harmonic q Ω c U S
    κ ≠ 0 → D ≠ 0 → 0 ≤ t →
      ‖Z t-solution A q Ω (fun _ ↦ F) (Z 0) t‖ ≤
        gronwallBound 0 (‖A‖+|q| *Ω^2/2) (q^2*Ω^2/2*(|U|+|S|)) t := by
  intro A κ d b D c U S Z hk hD ht
  have one : κ*c=F := by dsimp [c]; field_simp
  have two : d*U+b*S=Ω^2*c/2 := by dsimp [U,S]; field_simp <;> dsimp only [D] <;> ring
  have three : d*S-b*U=0 := by dsimp [U,S]; ring
  let Z' : ℝ → State := fun s ↦ ((Z s).2,-q*Ω^2*(U*Real.cos (Ω*s)+S*Real.sin (Ω*s)))
  apply residual β a q Ω (f:=fun _ ↦ F) continuous_const (Z 0) t 0 _ Z Z' ht (by simp) _ t ⟨ht,le_rfl⟩
  intro s _
  have cs := ((hasDerivAt_id s).const_mul Ω).cos
  have sn := ((hasDerivAt_id s).const_mul Ω).sin
  constructor
  · have x := (((cs.const_mul U).add (sn.const_mul S)).const_mul q).const_add c
    have v := (((sn.const_mul (-U)).add (cs.const_mul S)).const_mul (q*Ω))
    apply (x.prodMk v).congr_deriv
    ext <;> dsimp [Z',Z,OMA.S_mo_56238.harmonic] <;> ring
  · have eq : Z' s-rhs β a q Ω (fun _ ↦ F) s (Z s) =
        (0,-q^2*Ω^2/2*Real.cos (Ω*s)*(U*Real.cos (Ω*s)+S*Real.sin (Ω*s))) := by
      ext
      · simp [Z',rhs]
      · dsimp [Z',Z,OMA.S_mo_56238.harmonic,rhs]
        dsimp only [d,b,κ] at one two three
        linear_combination one + q*Real.cos (Ω*s)*two + q*Real.sin (Ω*s)*three
    rw [eq]
    change max |(0:ℝ)| |-q^2*Ω^2/2*Real.cos (Ω*s)*(U*Real.cos (Ω*s)+S*Real.sin (Ω*s))| ≤ _
    rw [abs_zero,max_eq_right (abs_nonneg _),abs_mul,abs_mul,abs_div,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg q),abs_of_nonneg (sq_nonneg Ω)]
    norm_num
    have amp : |U*Real.cos (Ω*s)+S*Real.sin (Ω*s)| ≤ |U|+|S| := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      amp (abs_nonneg _) (by positivity)

end DrivenMathieu

theorem OMA.solution : type_of% @OMA.S_mo_56238.main := by
  intro β a q Ω f z hf
  dsimp only
  exact ⟨DrivenMathieu.initVal ..,fun t ↦ DrivenMathieu.sumTerm hf t,
    DrivenMathieu.solDeriv β a q Ω hf z,DrivenMathieu.errorBound _ q Ω hf z,
    DrivenMathieu.residual β a q Ω hf z, DrivenMathieu.ansatz q Ω,DrivenMathieu.harmonicError β a q Ω⟩
