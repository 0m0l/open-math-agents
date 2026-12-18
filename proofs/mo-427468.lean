import OMAStatements.S_mo_427468

namespace OMA.OrthogonalDecay

open OMA.S_mo_427468 Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace

private abbrev G (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev γ := gaussianReal 0 1
private instance (d : ℕ) : IsProbabilityMeasure (normal d) := by unfold normal; infer_instance
private noncomputable abbrev μ (d k : ℕ) := Measure.pi (fun _ : Fin k => normal d)
private noncomputable def w (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
private theorem wp (i : ℕ) : 0<w i := by unfold w; positivity
private theorem Hsum (d : ℕ) : ∑ i : Fin d, w i.val=H d := by rw [Fin.sum_univ_eq_sum_range]; rfl
private theorem wtSum (d m : ℕ) (hm : m≤d) :
    ∑ i : Fin d, (if i.val < m then w i.val else 0)=H m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then w i else 0)]
  change (∑ i ∈ range d, (if i < m then w i else 0))=∑ i ∈ range m, w i
  rw [←sum_filter]
  congr 1; ext i; simp; omega
private theorem countCut (d m : ℕ) (hm : m≤d) : (∑ i : Fin d, if i.val < m then (1:ℝ) else 0)=m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (1:ℝ) else 0),←sum_filter]
  have e : (range d).filter (fun i => i < m)=range m := by ext i; simp; omega
  simp [e]

private theorem squareSum (d : ℕ) : ∑ j : Fin d, (w j.val)^2 ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (w i)^2)]
  suffices h : ∀ n : ℕ, ∑ j ∈ range (n+1), (w j)^2 ≤ 2-w n by
    cases d with
    | zero => simp
    | succ d => linarith [h d,wp d]
  intro n; induction n with
  | zero => norm_num [w]
  | succ n ih =>
    rw [sum_range_succ]
    have e : (w (n+1))^2≤w n-w (n+1) := by
      unfold w; push_cast; field_simp; nlinarith
    linarith

private theorem g2 : ∫ z : ℝ, z^2 ∂γ = 1 := by
  have h:=variance_eq_sub (show MemLp id 2 γ from memLp_id_gaussianReal 2)
  simpa [variance_id_gaussianReal,integral_id_gaussianReal] using h.symm

private theorem g4 : ∫ z : ℝ, z^4 ∂γ = 3 := by
  let f := fun t : ℝ => Real.exp (t^2/2)
  have f' (t : ℝ) : HasDerivAt f (t*f t) t := by
    dsimp [f]; convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;> simp <;> ring
  have D1 : deriv f = fun t => t*f t := funext (fun t => (f' t).deriv)
  have D2 : deriv (fun t : ℝ => t*f t) = fun t => (1+t^2)*f t := by
    funext t; convert ((hasDerivAt_id t).mul (f' t)).deriv using 1 <;> first | rfl | (simp only [id_eq,Pi.add_apply,Pi.pow_apply]; ring)
  have D3 : deriv (fun t : ℝ => (1+t^2)*f t) = fun t => (3*t+t^3)*f t := by
    funext t; convert (((hasDerivAt_const t 1).add ((hasDerivAt_id t).pow 2)).mul (f' t)).deriv using 1 <;> first | rfl | (simp only [id_eq,Pi.add_apply,Pi.pow_apply]; ring)
  have D4 : deriv (fun t : ℝ => (3*t+t^3)*f t) 0=3 := by
    convert ((((hasDerivAt_id (0:ℝ)).const_mul 3).add ((hasDerivAt_id 0).pow 3)).mul (f' 0)).deriv using 1 <;> norm_num [f] <;> rfl
  have a := iteratedDeriv_mgf_zero (X:=id) (μ:=γ) (by simp [integrableExpSet_id_gaussianReal]) 4
  rw [mgf_id_gaussianReal] at a
  change iteratedDeriv 4 (fun t : ℝ => Real.exp (0*t+(1:ℝ≥0)*t^2/2)) 0=_ at a
  simp only [zero_mul,zero_add,NNReal.coe_one,one_mul] at a
  change iteratedDeriv 4 f 0=∫ z : ℝ, z^4 ∂γ at a
  rw [show (4:ℕ)=0+1+1+1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,
    iteratedDeriv_succ,iteratedDeriv_zero,D1,D2,D3,D4] at a; exact a.symm

private theorem lpCoord {d} (i : Fin d) (p : ℝ≥0) : MemLp (fun g : G d => g i) (p:ℝ≥0∞) (normal d) :=
  (memLp_id_gaussianReal p).comp_measurePreserving (measurePreserving_eval _ i)

private theorem coordMean {d} (i : Fin d) (n : ℕ) :
    ∫ g : G d, (g i)^n ∂normal d = ∫ z : ℝ, z^n ∂γ :=
  integral_comp_eval (μ:=fun _ : Fin d => γ) (i:=i) (f:=fun z : ℝ => z^n) (by fun_prop)

private theorem mixMean {d} {i j : Fin d} (h : i≠j) (n : ℕ) :
    ∫ g : G d, (g i)^n*(g j)^n ∂normal d = (∫ z : ℝ, z^n ∂γ)^2 := by
  have ind := (iIndepFun_pi (μ:=fun _ : Fin d => γ) (X:=fun _ => fun z : ℝ => z^n) (fun _ => by fun_prop)).indepFun h
  calc
    _ = (∫ g : G d, (g i)^n ∂normal d)*(∫ g : G d, (g j)^n ∂normal d) := ind.integral_mul_eq_mul_integral
      (show AEStronglyMeasurable (fun g : G d => (g i)^n) (normal d) from ((measurable_pi_apply i).pow_const n).aestronglyMeasurable)
      (show AEStronglyMeasurable (fun g : G d => (g j)^n) (normal d) from ((measurable_pi_apply j).pow_const n).aestronglyMeasurable)
    _ = _ := by rw [coordMean,coordMean,pow_two]

private def prodC {d} (i j : Fin d) (g : G d) := g i*g j
private theorem prodLp {d} (i j : Fin d) : MemLp (prodC i j) 2 (normal d) := by
  haveI : ((4:ℝ≥0):ℝ≥0∞).HolderTriple ((4:ℝ≥0):ℝ≥0∞) 2 := ⟨by norm_num; apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp; simp [ENNReal.toReal_add] <;> norm_num⟩
  exact (lpCoord j 4).mul (lpCoord i 4)
private theorem prodMean {d} (i j : Fin d) : ∫ g, prodC i j g ∂normal d = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simpa [prodC,←pow_two,coordMean,g2]
  · simpa [prodC,h,integral_id_gaussianReal] using mixMean h 1
private theorem prodVar {d} (i j : Fin d) : variance (prodC i j) (normal d)=if i=j then 2 else 1 := by
  rw [variance_eq_sub (prodLp _ _),prodMean]
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl,Pi.pow_apply,prodC,show ∀ a : ℝ, (a*a)^2=a^4 from fun a => by ring,coordMean,g4]
    norm_num
  · simp only [if_neg h,Pi.pow_apply,prodC,mul_pow,mixMean h,g2]; norm_num


private theorem sumMean {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) :
    ∫ g : ι → Ω, (∑ i, f i (g i)) ∂Measure.pi (fun _ => P) = ∑ i, ∫ z, f i z ∂P := by
  rw [integral_finsetSum (f:=fun i (g : ι → Ω) => f i (g i)) univ (fun i _ => ((hf i).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num))]
  apply sum_congr rfl; intro i _
  exact integral_comp_eval (μ:=fun _ : ι => P) (hf i).aestronglyMeasurable

private theorem sumDev {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) :
    ∫ g : ι → Ω, (∑ i, f i (g i) - ∑ i, ∫ z, f i z ∂P)^2 ∂Measure.pi (fun _ => P) =
      ∑ i, variance (f i) P := by
  have h := variance_sum_pi (μ:=fun _ : ι => P) hf
  have m := memLp_finsetSum univ (fun i _ => (hf i).comp_measurePreserving (measurePreserving_eval (fun _ : ι => P) i))
  have eq : (∑ i, fun g : ι → Ω => f i (g i))=(fun g => ∑ i, f i (g i)) := by ext g; simp
  rw [eq,variance_eq_integral (show AEMeasurable (fun g : ι → Ω => ∑ i, f i (g i)) _ from m.aemeasurable),
    sumMean P f hf] at h
  exact h

private theorem linearSecond {d} (c : Fin d → ℝ) :
    ∫ g : G d, (∑ i, c i*g i)^2 ∂normal d = ∑ i, (c i)^2 := by
  have h := sumDev γ (fun i (z : ℝ) => c i*z) (fun i => (show MemLp id 2 γ from memLp_id_gaussianReal 2).const_mul (c i))
  have a (i : Fin d) : ∫ z : ℝ, c i*z ∂γ = 0 := by rw [integral_const_mul,show (∫ z : ℝ, z ∂γ)=0 from integral_id_gaussianReal,mul_zero]
  have b (i : Fin d) : variance (fun z : ℝ => c i*z) γ=(c i)^2 := by rw [variance_const_mul,variance_fun_id_gaussianReal]; simp
  simp only [a,b,sum_const_zero,sub_zero] at h
  exact h

private theorem sqLp : MemLp (fun z : ℝ => z^2) 2 γ := by
  haveI : (4:ℝ≥0∞).HolderTriple 4 2 := ⟨by norm_num; apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp; simp [ENNReal.toReal_add] <;> norm_num⟩
  have h : MemLp id 4 γ := memLp_id_gaussianReal 4
  rw [show (fun z : ℝ => z^2)=id*id from funext (fun z => pow_two z)]
  exact h.mul h (r:=2)

private theorem energy {d} (g : G d) : ‖vector g‖^2=∑ i, w i.val*(g i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; apply sum_congr rfl; intro i _
  change (Real.sqrt (w i.val)*g i)^2=_
  rw [mul_pow,Real.sq_sqrt (wp _).le]

private theorem energyVar (d : ℕ) :
    ∫ g : G d, (‖vector g‖^2-H d)^2 ∂normal d = 2*∑ j : Fin d, (w j.val)^2 := by
  have h := sumDev γ (fun (i : Fin d) (z : ℝ) => w i.val*z^2) (fun i => sqLp.const_mul _)
  have var : variance (fun z : ℝ => z^2) γ=2 := by
    rw [variance_eq_sub sqLp,g2]
    change (∫ z : ℝ, (z^2)^2 ∂γ)-1^2=2
    simp only [←pow_mul]; norm_num [g4]
  simp only [integral_const_mul,g2,mul_one,variance_const_mul,var,Hsum] at h
  simp_rw [energy]; unfold normal; rw [h,Finset.mul_sum]; apply sum_congr rfl; intro i _; ring

private theorem energyLp (d : ℕ) : MemLp (fun g : G d => ‖vector g‖^2) 2 (normal d) := by
  simp_rw [energy]
  exact memLp_finsetSum _ (fun i _ => (sqLp.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _)

private theorem fluctuation (d : ℕ) :
    ∫ g : G d, |‖vector g‖^2-H d| ∂normal d ≤ 2 := by
  let z := fun g : G d => ‖vector g‖^2-H d
  have hz : MemLp z 2 (normal d) := (energyLp d).sub (memLp_const _)
  have step : ∀ g, |z g|≤1+(z g)^2/4 := fun g => by nlinarith [sq_nonneg (|z g|-2),sq_abs (z g)]
  calc
    _ ≤ ∫ g, 1+(z g)^2/4 ∂normal d := integral_mono (hz.integrable (by norm_num)).abs
      ((integrable_const _).add (hz.integrable_sq.div_const _)) step
    _ = 1+(2*∑ j : Fin d, (w j.val)^2)/4 := by
      rw [integral_add (integrable_const _) (hz.integrable_sq.div_const _),integral_const,integral_div,
        show (∫ g, (z g)^2 ∂normal d)=_ from energyVar d]; simp
    _ ≤ _ := by linarith [squareSum d]


private noncomputable def space {d k} (X : Fin k → G d) : Submodule ℝ (E d) :=
  (Fintype.linearCombination ℝ (fun h => vector (X h))).range
private noncomputable def P {d k} (X : Fin k → G d) := (space X)ᗮ.starProjection
private noncomputable def e {d} (i : Fin d) : E d := EuclideanSpace.single i 1
private theorem enorm {d} (i : Fin d) : ‖e i‖=1 := by simp [e]
private theorem contraction {d k} (X : Fin k → G d) (z : E d) : ‖P X z‖≤‖z‖ :=
  ((P X).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (space X)ᗮ.starProjection_norm_le)

private theorem distance {d k} (X : Fin k → G d) (z : E d) :
    (⨅ a : Fin k → ℝ, ‖z-∑ h, a h • vector (X h)‖)=‖P X z‖ := by
  let L := Fintype.linearCombination ℝ (fun h => vector (X h))
  have surj : Function.Surjective L.rangeRestrict := fun ⟨v,a,ha⟩ => ⟨a,Subtype.ext ha⟩
  rw [show P X z=z-(space X).starProjection z from Submodule.starProjection_orthogonal_val _,Submodule.starProjection_minimal]
  exact surj.iInf_comp (fun y => ‖z-(y:E d)‖)

private theorem resEq {d k} (X : Fin k → G d) (g : G d) :
    residual X g=‖P X (vector g)‖^2/‖vector g‖^2 := by rw [OMA.S_mo_427468.residual,distance]
private theorem resNonneg {d k} (X : Fin k → G d) (g : G d) : 0≤residual X g := by rw [resEq]; positivity
private theorem resOne {d k} (X : Fin k → G d) (g : G d) : residual X g≤1 := by
  rw [resEq]; by_cases z : vector g=0
  · simp [z]
  · apply (div_le_one (sq_pos_of_pos (norm_pos_iff.mpr z))).2
    exact pow_le_pow_left₀ (norm_nonneg _) (contraction X _) _
private theorem vecCont {d} : Continuous (@vector d) := (PiLp.continuous_toLp _ _).comp (continuous_pi (fun _ => continuous_const.mul (continuous_apply _)))

private theorem resMeas {d k} : Measurable (fun p : (Fin k → G d) × G d => residual p.1 p.2) := by
  unfold OMA.S_mo_427468.residual
  apply Measurable.div _ ((vecCont.comp continuous_snd).norm.pow 2).measurable
  apply Measurable.pow_const
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_ciInf (fun _ => ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩)
  intro a
  exact ((vecCont.comp continuous_snd).sub (continuous_finsetSum _ (fun i _ =>
    (vecCont.comp ((continuous_apply i).comp continuous_fst)).const_smul (a i)))).norm.upperSemicontinuous

private theorem resInt {d k} (X : Fin k → G d) : Integrable (residual X) (normal d) :=
  (integrable_const 1).mono' ((resMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ (fun g => by rw [Real.norm_eq_abs,abs_of_nonneg (resNonneg X g)]; exact resOne X g))

private theorem outerInt (d k : ℕ) : Integrable (fun X : Fin k → G d => ∫ g, residual X g ∂normal d) (μ d k) := by
  apply Integrable.integral_prod_left (f:=fun p => residual p.1 p.2)
  exact (integrable_const 1).mono' resMeas.aestronglyMeasurable (ae_of_all _ (fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (resNonneg _ _)]; exact resOne _ _))

private theorem rawExpand {d} (g : G d) : vector g=∑ j, (Real.sqrt (w j.val)*g j) • e j := by
  ext i; simp [vector,e,w,Pi.single_apply,mul_ite]

private theorem projected {d} (A : E d →L[ℝ] E d) (i : Fin d) (g : G d) :
    (A (vector g)) i=∑ j, (Real.sqrt (w j.val)*(A (e j)) i)*g j := by
  rw [rawExpand,map_sum,WithLp.ofLp_sum,Finset.sum_apply]; apply sum_congr rfl
  intro j _; simp [map_smul]; ring

private theorem projIntegrable {d} (A : E d →L[ℝ] E d) : Integrable (fun g : G d => ‖A (vector g)‖^2) (normal d) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,projected]
  apply integrable_finsetSum; intro i _
  exact (memLp_finsetSum univ (fun j _ => (lpCoord j 2).const_mul _)).integrable_sq

private theorem projEnergy {d} (A : E d →L[ℝ] E d) :
    ∫ g : G d, ‖A (vector g)‖^2 ∂normal d = ∑ j, w j.val*‖A (e j)‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,projected]
  rw [integral_finsetSum univ (fun i _ => (memLp_finsetSum univ (fun j _ => (lpCoord j 2).const_mul
    (Real.sqrt (w j.val)*(A (e j)) i))).integrable_sq)]
  simp_rw [linearSecond,mul_pow,Real.sq_sqrt (wp _).le]
  rw [sum_comm]; apply sum_congr rfl; intro i _; exact (mul_sum ..).symm

private theorem condApprox {d k} (X : Fin k → G d) :
    |H d*(∫ g, residual X g ∂normal d)-∑ j, w j.val*‖P X (e j)‖^2|≤2 := by
  have scale (g : G d) : residual X g*‖vector g‖^2=‖P X (vector g)‖^2 := by
    rw [resEq]; by_cases h : vector g=0
    · simp [h]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  have bound (g : G d) : |H d*residual X g-‖P X (vector g)‖^2|≤|‖vector g‖^2-H d| := by
    rw [←scale,show H d*residual X g-residual X g*‖vector g‖^2=residual X g*(H d-‖vector g‖^2) by ring,
      abs_mul,abs_of_nonneg (resNonneg _ _),abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (resOne _ _)
  rw [←projEnergy,←integral_const_mul,←integral_sub ((resInt X).const_mul _) (projIntegrable _)]
  apply (abs_integral_le_integral_abs ..).trans
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) _ (ae_of_all _ bound)).trans (fluctuation _)
  exact (((energyLp d).sub (memLp_const _)).integrable (by norm_num)).abs


private theorem projTrace {d} (V : Submodule ℝ (E d)) : ∑ i : Fin d, ‖V.starProjection (e i)‖^2=Module.finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  have term (i : Fin d) : ‖V.starProjection (e i)‖^2=∑ j, ((b j : E d) i)^2 := by
    change ‖V.orthogonalProjectionOnto (e i)‖^2=_
    rw [← b.sum_sq_inner_right]; apply sum_congr rfl; intro j _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp [e,EuclideanSpace.inner_single_right]
  simp_rw [term]; rw [sum_comm]
  have one (j) : (∑ i : Fin d, ((b j : E d) i)^2)=1 := by
    rw [←EuclideanSpace.real_norm_sq_eq]; change ‖b j‖^2=1; simp
  simp [one,b]

private theorem weightAnti {i j : ℕ} (h : i≤j) : w j≤w i := by
  unfold w; apply inv_anti₀ (by positivity); exact_mod_cast Nat.add_le_add_right h 1

private theorem lowTrace {d k} (hk : k≤d) (X : Fin k → G d) :
    H d-H k ≤ ∑ i, w i.val*‖P X (e i)‖^2 := by
  let a (i : Fin d) := ‖P X (e i)‖^2
  let b (i : Fin d) : ℝ := if i.val<k then 0 else 1
  have card : ∑ i, b i=(d:ℝ)-k := by
    have z (i : Fin d) : b i=1-(if i.val<k then (1:ℝ) else 0) := by simp [b]; split <;> norm_num
    simp_rw [z]; rw [sum_sub_distrib,countCut _ _ hk]; simp
  have val : ∑ i, w i.val*b i=H d-H k := by
    have z (i : Fin d) : w i.val*b i=w i.val-(if i.val<k then w i.val else 0) := by
      by_cases h : i.val<k <;> simp [b,h]
    simp_rw [z]; rw [sum_sub_distrib,Hsum,wtSum _ _ hk]
  have mass : (d:ℝ)-k≤∑ i, a i := by
    have dim := (space X).finrank_add_finrank_orthogonal
    have r := (Fintype.linearCombination ℝ (fun h => vector (X h))).finrank_range_le
    have r' : Module.finrank ℝ (space X)≤k := r.trans_eq (by simp)
    have eq : Module.finrank ℝ (space X)+Module.finrank ℝ (space X)ᗮ=d := by simpa [E] using dim
    change _≤∑ i : Fin d, ‖(space X)ᗮ.starProjection (e i)‖^2
    rw [projTrace]
    have h : (d:ℝ)≤(k:ℝ)+(Module.finrank ℝ (space X)ᗮ:ℕ) := by exact_mod_cast (show d≤k+Module.finrank ℝ (space X)ᗮ by omega)
    linarith
  have step (i : Fin d) : w k*(a i-b i)≤w i.val*a i-w i.val*b i := by
    by_cases h : i.val<k
    · simp only [b,if_pos h,sub_zero,mul_zero]; exact mul_le_mul_of_nonneg_right (weightAnti h.le) (sq_nonneg _)
    · have au : a i≤1 := by have z:‖P X (e i)‖≤1 := (contraction X _).trans_eq (enorm _); exact (pow_le_one₀ (norm_nonneg _) z)
      simp only [b,if_neg h,mul_one]; nlinarith [mul_nonneg (sub_nonneg.mpr (weightAnti (le_of_not_gt h))) (sub_nonneg.mpr au)]
  have q := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,val,card] at q
  change _≤∑ i, w i.val*a i
  linarith [mul_nonneg (wp k).le (sub_nonneg.mpr mass)]


private noncomputable def entry {d k} (i j : Fin d) (X : Fin k → G d) : ℝ :=
  (∑ h, prodC i j (X h))/k-(if i=j then 1 else 0)

private theorem entryLp {d k} (i j : Fin d) : MemLp (entry (k:=k) i j) 2 (μ d k) := by
  have z := memLp_finsetSum univ (fun h _ => (prodLp i j).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin k => normal d) h))
  unfold entry; simp only [div_eq_mul_inv]
  exact (z.mul_const _).sub (memLp_const _)

private theorem entrySecond {d k} (hk : 0<k) (i j : Fin d) :
    ∫ X, (entry (k:=k) i j X)^2 ∂μ d k = (if i=j then 2 else 1)/(k:ℝ) := by
  have h := sumDev (normal d) (fun _ : Fin k => prodC i j) (fun _ => prodLp i j)
  simp only [prodMean,prodVar,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have kp : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have form (X : Fin k → G d) : (entry i j X)^2 =
      ((∑ a, prodC i j (X a))-(k:ℝ)*(if i=j then 1 else 0))^2/(k:ℝ)^2 := by unfold entry; field_simp
  simp_rw [form]; rw [integral_div,h]; field_simp

private noncomputable def cost {d k} (i : Fin d) (X : Fin k → G d) :=
  ∑ j, w j.val*(entry i j X)^2

private theorem costInt {d k} (i : Fin d) : Integrable (cost (k:=k) i) (μ d k) :=
  integrable_finsetSum _ (fun j _ => (entryLp _ _).integrable_sq.const_mul (w j.val))

private theorem costMean {d k} (hk : 0<k) (i : Fin d) :
    ∫ X, cost (k:=k) i X ∂μ d k = (H d+w i.val)/k := by
  unfold cost
  rw [integral_finsetSum univ (fun j _ => (entryLp i j).integrable_sq.const_mul _)]
  simp_rw [integral_const_mul,entrySecond hk,←mul_div_assoc,←Finset.sum_div]
  congr 1
  have e (j : Fin d) : w j.val*(if i=j then 2 else 1)=w j.val+(if j=i then w j.val else 0) := by
    by_cases z : i=j <;> simp [z,Ne.symm,eq_comm] <;> ring
  simp_rw [e,sum_add_distrib,Hsum]; simp

private theorem competitor {d k} (i : Fin d) (X : Fin k → G d) :
    w i.val*‖P X (e i)‖^2≤cost i X := by
  let a := fun h : Fin k => X h i/(k:ℝ)
  let z := Real.sqrt (w i.val) • e i
  have bound : ‖P X z‖≤‖z-∑ h, a h • vector (X h)‖ := by
    rw [←distance]; exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ a
  have lhs : ‖P X z‖^2=w i.val*‖P X (e i)‖^2 := by
    simp [z,norm_smul,mul_pow,Real.sq_sqrt (wp _).le]
  have term (j : Fin d) :
      (z-∑ h, a h • vector (X h)) j = -(Real.sqrt (w j.val)*entry i j X) := by
    have zz : z j=Real.sqrt (w j.val)*(if i=j then 1 else 0) := by
      by_cases h : i=j <;> simp [z,e,Pi.single_apply,h,Ne.symm]
    have ss : (∑ h, a h • vector (X h) : E d) j = Real.sqrt (w j.val)*((∑ h, prodC i j (X h))/k) := by
      rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_div,Finset.mul_sum]
      apply sum_congr rfl; intro h _; change (X h i/k)*(Real.sqrt (w j.val)*X h j)=_
      unfold prodC; ring
    change z j-(∑ h, a h • vector (X h) : E d) j=_
    rw [zz,ss]; unfold entry; ring
  have rhs : ‖z-∑ h, a h • vector (X h)‖^2=cost i X := by
    rw [EuclideanSpace.real_norm_sq_eq]; apply sum_congr rfl; intro j _
    rw [term,neg_sq,mul_pow,Real.sq_sqrt (wp _).le]
  rw [←lhs,←rhs]; exact pow_le_pow_left₀ (norm_nonneg _) bound 2

private noncomputable def major {d k} (m : ℕ) (X : Fin k → G d) :=
  ∑ i : Fin d, if i.val < m then cost i X else w i.val

private theorem upperPoint {d k} (X : Fin k → G d) (m : ℕ) :
    ∑ i : Fin d, w i.val*‖P X (e i)‖^2 ≤ major m X := by
  apply sum_le_sum; intro i _
  by_cases h : i.val < m
  · simpa only [if_pos h] using competitor i X
  · rw [if_neg h]; exact mul_le_of_le_one_right (wp _).le (pow_le_one₀ (norm_nonneg _) ((contraction X _).trans_eq (enorm _)))

private theorem majorInt {d k} (m : ℕ) : Integrable (@major d k m) (μ d k) := by
  apply integrable_finsetSum; intro i _
  by_cases h : i.val < m
  · simpa only [if_pos h] using costInt (k:=k) i
  · simpa only [if_neg h] using (integrable_const (μ:=μ d k) (w i.val))

private theorem majorMean {d k} (m : ℕ) (hm : m≤d) (hk : 0<k) :
    ∫ X, major (k:=k) (d:=d) m X ∂μ d k=H d-H m+((m:ℝ)*H d+H m)/k := by
  unfold major
  rw [integral_finsetSum univ (fun i _ => by
    by_cases h : i.val < m <;> simp only [h,ite_true,ite_false]
    · exact costInt i
    · exact integrable_const _)]
  have term (i : Fin d) : (∫ X, (if i.val < m then cost i X else w i.val) ∂μ d k)=
      w i.val-(if i.val < m then w i.val else 0)+
        ((if i.val < m then (1:ℝ) else 0)*H d+(if i.val < m then w i.val else 0))/k := by
    by_cases h : i.val < m <;> simp [h,costMean hk]
  simp_rw [term]; rw [sum_add_distrib,sum_sub_distrib,←sum_div,sum_add_distrib,←sum_mul,Hsum,wtSum _ _ hm,countCut _ _ hm]

private theorem basicBounds {d k : ℕ} (hk : 0<k) (kd : k≤d) :
    H d-H k-2 ≤ H d*expected d k ∧ ∀ m : ℕ, m≤d → H d*expected d k ≤ H d-H m+((m:ℝ)*H d+H m)/k+2 := by
  have lhs : Integrable (fun X : Fin k → G d => H d*(∫ g, residual X g ∂normal d)) (μ d k) :=
    (outerInt _ _).const_mul _
  have eq : H d*expected d k = ∫ X, H d*(∫ g, residual X g ∂normal d) ∂μ d k := (integral_const_mul ..).symm
  rw [eq]
  constructor
  · calc
      _ = ∫ _X : Fin k → G d, H d-H k-2 ∂μ d k := by simp
      _ ≤ _ := integral_mono (integrable_const _) lhs (fun X => by linarith [(abs_le.mp (condApprox X)).1,lowTrace kd X])
  · intro m hm
    calc
      _ ≤ ∫ X : Fin k → G d, major m X+2 ∂μ d k := integral_mono lhs ((majorInt m).add (integrable_const _))
        (fun X => by linarith [(abs_le.mp (condApprox X)).2,upperPoint X m])
      _ = _ := by rw [integral_add (majorInt _) (integrable_const _),majorMean m hm hk]; simp


private theorem first (d : ℕ) (hd : 0<d) : expected d 0=1 := by
  let i : Fin d := ⟨0,hd⟩
  haveI : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num)
  have ae : ∀ᵐ g : G d ∂normal d, g i≠0 := (measurePreserving_eval (fun _ : Fin d => γ) i).quasiMeasurePreserving.ae
    (show ∀ᵐ z : ℝ ∂γ, z≠0 from by simp [ae_iff,measure_singleton])
  have eq (X : Fin 0 → G d) : ∫ g, residual X g ∂normal d = 1 := by
    calc
      _ = ∫ _g : G d, (1:ℝ) ∂normal d := by
        apply integral_congr_ae
        filter_upwards [ae] with g hg
        have vn : vector g≠0 := by
          intro z; have a:=congrArg (fun v : E d => v i) z
          change Real.sqrt (w i.val)*g i=0 at a
          exact (mul_ne_zero (Real.sqrt_pos.2 (wp _)).ne' hg) a
        simp [OMA.S_mo_427468.residual,vn]
      _ = 1 := by simp
  unfold expected; simp_rw [eq]; simp

private theorem harmonicH (n : ℕ) : H n=(harmonic n:ℝ) := by simp [H,harmonic]
private theorem Hbound (d : ℕ) : H d≤d := by
  rw [← Hsum]
  calc _ ≤ ∑ _i : Fin d, (1:ℝ) := sum_le_sum (fun i _ => by unfold w; apply inv_le_one_of_one_le₀; linarith [Nat.cast_nonneg (α:=ℝ) i.val])
       _ = _ := by simp

private theorem profile {d k : ℕ} (hd : 0<d) (hk : 0<k) (kd : k≤d) :
    |expected d k-(1-H k/H d)|≤(5+Real.log (H d))/H d := by
  obtain ⟨l,u⟩ := basicBounds hk kd
  have one : 1≤H d := by
    rw [← Hsum]
    let i : Fin d := ⟨0,hd⟩
    exact (show (1:ℝ)=w i.val by norm_num [i,w]).trans_le
      (single_le_sum (f:=fun j : Fin d => w j.val) (fun j _ => (wp _).le) (mem_univ i))
  have hp : 0<H d := by linarith
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  let m := ⌊(k:ℝ)/H d⌋₊
  have mreal : (m:ℝ)≤(k:ℝ)/H d := Nat.floor_le (div_nonneg kp.le hp.le)
  have mk : (m:ℝ)≤k := mreal.trans (div_le_self kp.le one)
  have md : m≤d := (show m≤k by exact_mod_cast mk).trans kd
  have err : ((m:ℝ)*H d+H m)/k≤2 := by
    apply (div_le_iff₀ kp).2
    linarith [(le_div_iff₀ hp).mp mreal,Hbound m]
  have Hk : H k≤1+Real.log k := by rw [harmonicH]; exact harmonic_le_one_add_log _
  have Hm : Real.log (k:ℝ)-Real.log (H d)≤H m := by
    rw [←Real.log_div kp.ne' hp.ne',harmonicH m]; exact log_le_harmonic_floor _ (div_nonneg kp.le hp.le)
  have z := u m md
  rw [abs_le]; constructor
  · apply (le_of_mul_le_mul_right (a:=H d) _ hp)
    field_simp [hp.ne']; nlinarith [Real.log_nonneg one]
  · apply (le_div_iff₀ hp).2
    rw [sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']; linarith

end OMA.OrthogonalDecay

theorem OMA.solution : type_of% @OMA.S_mo_427468.main := by
  refine ⟨OMA.OrthogonalDecay.first,?_⟩
  intro d k hd hk kd
  have b := OMA.OrthogonalDecay.basicBounds hk kd
  exact ⟨b.1,b.2,OMA.OrthogonalDecay.profile hd hk kd⟩

