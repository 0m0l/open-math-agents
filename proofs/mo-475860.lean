import OMAStatements.S_mo_475860
import Mathlib

/-!
# Exit times for moving sums of independent observations

Integrating out the fresh observation gives a transfer operator on the preceding
history. The starts spaced one whole window apart give independent trials, and
summing their geometric bound controls the error from truncating the expectation.

Two centered three-point distributions both have variance 1/2. For the first,
every window stays in the interval. For the second, an all-2 window exits with
positive probability, giving a finite expected exit time. The scaled-sum
martingale would force the first window sum to be almost surely constant,
because the window one register length later is independent of the first one.
-/

namespace OMA.MovingWindows

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_475860.WindowExamples
open scoped ENNReal BigOperators Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma nonoverlap (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (N : ℕ) :
    IndepFun (win X N N) (win X N 0) P := by
  classical
  let s := Finset.Ico N (N+N)
  let t := Finset.Ico 0 (0+N)
  have hd : Disjoint s t := Finset.disjoint_left.mpr (by
    intro i hs ht
    exact ((Finset.mem_Ico.mp ht).2.not_ge (by simpa using (Finset.mem_Ico.mp hs).1)))
  have h := hi.indepFun_finset s t hd hm
  let fs (z : (i : s) → ℝ) := ∑ i, z i
  let ft (z : (i : t) → ℝ) := ∑ i, z i
  have h' := h.comp (show Measurable fs by fun_prop) (show Measurable ft by fun_prop)
  have A : fs ∘ (fun w (i : s) => X i w) = win X N N := by
    funext w
    exact s.sum_attach (fun i => X i w)
  have B : ft ∘ (fun w (i : t) => X i w) = win X N 0 := by
    funext w
    exact t.sum_attach (fun i => X i w)
  rwa [A,B] at h'

omit [IsProbabilityMeasure P] in
private lemma first_variance (hi : iIndepFun X P) (hl : ∀ i, MemLp (X i) 2 P)
    (hv : 0 < variance (X 0) P) {N : ℕ} (hN : 0 < N) :
    0 < variance (win X N 0) P := by
  classical
  let s := Finset.Ico 0 (0+N)
  have he : win X N 0 = ∑ i ∈ s, X i := by ext w; simp [s,win,Finset.sum_apply]
  rw [he,IndepFun.variance_sum (fun i _ => hl i) (fun i _ j _ hij => hi.indepFun hij)]
  exact hv.trans_le (Finset.single_le_sum (fun i _ => variance_nonneg (X i) P)
    (show 0 ∈ s by simp [s,hN]))

/-- At time N the moving sum is independent of the entire initial window sum.
A martingale identity at times zero and N would make the initial sum constant,
contradicting its positive variance. -/
theorem scaled_not_martingale (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, MemLp (X i) 2 P) (hv : 0 < variance (X 0) P)
    (N : ℕ) (hN : 1 < N) (mean : ℝ) (hs : ∀ k, StronglyMeasurable (win X N k)) :
    ¬ Martingale (scaled X N mean) (Filtration.natural (win X N) hs) P := by
  classical
  intro h
  let Y := scaled X N mean N
  let W := win X N 0
  have h0 : Filtration.natural (win X N) hs 0 = MeasurableSpace.comap W inferInstance := by
    simp [Filtration.natural,W]
  have hY : Measurable Y := by
    dsimp [Y,scaled]
    exact ((hs N).measurable.mul_const _).sub_const _
  have hind : IndepFun Y W P := by
    let g (v : ℝ) := v * ((N:ℝ)/(N-1))^N - mean * ∑ j ∈ Finset.range N, ((N:ℝ)/(N-1))^(j+1)
    exact (nonoverlap hm hi N).comp (show Measurable g by fun_prop) measurable_id
  have hc := condExp_indep_eq hY.comap_le (hs 0).measurable.comap_le
    (f:=Y) (comap_measurable Y).stronglyMeasurable hind
  have he := h.condExp_ae_eq (show 0 ≤ N from Nat.zero_le _)
  rw [h0] at he
  have hW : W =ᵐ[P] fun _ => ∫ w, Y w ∂P := by
    have e : scaled X N mean 0 = W := by funext w; simp [scaled,W]
    exact e ▸ he.symm.trans hc
  have hvar := variance_congr hW
  have hz : variance W P = 0 := by rw [hvar,variance_eq_integral (by fun_prop)]; simp
  exact (first_variance hi hl hv (by omega : 0 < N)).ne' hz

open OMA.S_mo_475860.WindowBlocks OMA.S_mo_475860.WindowTransfer
open Classical in
private lemma meas_allowed (N : ℕ) (a b : ℝ) : MeasurableSet (allowed N a b) :=
  (show Measurable (fun x : Fin N → ℝ => ∑ i, x i) by fun_prop) measurableSet_Ioo

private lemma meas_slice (hm : ∀ i, Measurable (X i)) (N k : ℕ) :
    Measurable (slice X N k) := measurable_pi_lambda _ fun i => hm (k+i)

private lemma meas_survive (hm : ∀ i, Measurable (X i)) (N : ℕ) (a b : ℝ) (t : ℕ) :
    MeasurableSet (survive X N a b t) := by
  change MeasurableSet {w | ∀ k, ∀ _ : k < t, w ∈ good X N a b k}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => meas_slice hm N k (meas_allowed N a b)

omit [IsProbabilityMeasure P] in
private lemma slice_law {ν : Measure ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν) (N k : ℕ) :
    P.map (slice X N k) = Measure.pi (fun _ : Fin N => ν) := by
  have h : iIndepFun (fun i : Fin N => X (k+i)) P := hi.precomp (fun i j h => Fin.ext (Nat.add_left_cancel h))
  change P.map (fun w (i : Fin N) => X (k+i) w) = _
  simpa only [hlaw] using h.map_fun_eq_pi_map (fun i => (hm _).aemeasurable)

omit [IsProbabilityMeasure P] in
private lemma good_prob {ν : Measure ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν) (N k : ℕ) (a b : ℝ) :
    P (good X N a b k) = single ν N a b := by
  rw [single, ← slice_law hm hi hlaw N k, Measure.map_apply (meas_slice hm N k) (meas_allowed N a b)]
  rfl

omit [IsProbabilityMeasure P] in
/-- Adjacent disjoint registers are independent, even with different lengths. -/
private lemma split_register (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (l m : ℕ) :
    IndepFun (slice X l 0) (slice X m l) P := by
  let s := Finset.range l
  let t := Finset.Ico l (l+m)
  let left (z : (i : s) → ℝ) (i : Fin l) := z ⟨i,Finset.mem_range.mpr i.isLt⟩
  let right (z : (i : t) → ℝ) (i : Fin m) := z ⟨l+i,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have hd : Disjoint s t := Finset.disjoint_left.mpr (by
    intro i hs ht
    exact (Finset.mem_range.mp hs).not_ge (Finset.mem_Ico.mp ht).1)
  have h := (hi.indepFun_finset s t hd hm).comp (show Measurable left by fun_prop)
    (show Measurable right by fun_prop)
  change IndepFun (fun w (i : Fin l) => X (0+i) w) (fun w (i : Fin m) => X (l+i) w) P
  simpa [Function.comp_def,left,right] using h

omit [IsProbabilityMeasure P] in
/-- The expectation of the exit time equals its discrete survival tail sum. -/
theorem expectation_tail (hm : ∀ i, Measurable (X i)) (N : ℕ) (a b : ℝ) :
    ∫⁻ w, exitTime X N a b w ∂P = ∑' t : ℕ, P (survive X N a b (t+1)) := by
  rw [show (fun w => exitTime X N a b w) = (fun w => ∑' t : ℕ, (survive X N a b (t+1)).indicator 1 w) from rfl,
    lintegral_tsum]
  · exact tsum_congr fun t => lintegral_indicator_one (meas_survive hm N a b _)
  · exact fun t => (measurable_const.indicator (meas_survive hm N a b _)).aemeasurable

theorem certain_survival {ν : Measure ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν) (N : ℕ) (a b : ℝ)
    (hq : single ν N a b = 1) : ∀ᵐ w ∂P, exitTime X N a b w = ∞ := by
  have hg (k : ℕ) : ∀ᵐ w ∂P, w ∈ good X N a b k := by
    apply (ae_iff_prob_eq_one (measurableSet_setOfPred.mp (meas_slice hm N k (meas_allowed N a b)))).mpr
    exact (good_prob hm hi hlaw N k a b).trans hq
  filter_upwards [ae_all_iff.mpr hg] with w hw
  have ht (t : ℕ) : w ∈ survive X N a b t := fun k _ => hw k
  simp [exitTime,Set.indicator_of_mem (ht _)]

private def padded {l : ℕ} (k : ℕ) (z : Fin l → ℝ) : ℝ :=
  if h : k < l then z ⟨k,h⟩ else 0

private lemma meas_padded {l : ℕ} (k : ℕ) :
    Measurable (padded (l:=l) k) := by
  change Measurable (fun z : Fin l → ℝ => if h : k < l then z ⟨k,h⟩ else 0)
  by_cases h : k < l <;> simp only [h, dite_true,dite_false] <;> fun_prop

omit [MeasurableSpace Ω] in
private lemma padded_prefix {l k : ℕ} (h : k < l) (w : Ω) :
    padded k (slice X l 0 w) = X k w := by simp [padded,h,slice]

private lemma exact_blocks {ν : Measure ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν) (N : ℕ) (a b : ℝ) (m : ℕ) :
    P {w | ∀ j < m, w ∈ good X N a b (j*N)} = (single ν N a b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let l := m*N
    let B : Set (Fin l → ℝ) := {z | ∀ j < m, z ∈ good padded N a b (j*N)}
    have mB : MeasurableSet B := by
      dsimp [B]
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        meas_slice meas_padded N _ (meas_allowed N a b)
    have hB : slice X l 0 ⁻¹' B = {w | ∀ j < m, w ∈ good X N a b (j*N)} := by
      ext w
      change (∀ j < m, slice padded N (j*N) (slice X l 0 w) ∈ allowed N a b) ↔ (∀ j < m, slice X N (j*N) w ∈ allowed N a b)
      have hh (j : ℕ) (hj : j < m) : slice padded N (j*N) (slice X l 0 w) = slice X N (j*N) w := by
        funext i
        exact padded_prefix (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (j*N))
          (by simpa [Nat.succ_mul,l] using Nat.mul_le_mul_right N hj)) w
      exact ⟨fun h j hj => hh j hj ▸ h j hj, fun h j hj => (hh j hj).symm ▸ h j hj⟩
    have he := (split_register hm hi l N).measure_inter_preimage_eq_mul B (allowed N a b) mB (meas_allowed N a b)
    rw [hB] at he
    have hs : {w | ∀ j < m+1, w ∈ good X N a b (j*N)} =
        {w | ∀ j < m, w ∈ good X N a b (j*N)} ∩ good X N a b l := by
      ext w
      exact ⟨fun h => ⟨fun j hj => h j (by omega),h m (by omega)⟩,
        fun ⟨h,h'⟩ j hj => if e : j = m then e ▸ h' else h j (by omega)⟩
    change P (_ ∩ good X N a b l) = _ * P (good X N a b l) at he
    rw [hs,he,ih,good_prob hm hi hlaw N l a b,pow_succ]

/-- Testing only the starts 0,N,2N,... gives the geometric upper bound. -/
theorem block_bound {ν : Measure ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν) (N : ℕ) (hN : 0 < N) (a b : ℝ) (t : ℕ) :
    P (survive X N a b t) ≤ (single ν N a b)^(t ⌈/⌉ N) := by
  rw [← exact_blocks hm hi hlaw]
  apply measure_mono
  intro w hw j hj
  apply hw
  exact lt_of_not_ge fun h => hj.not_ge ((ceilDiv_le_iff_le_mul hN).mpr (by simpa [Nat.mul_comm] using h))

/-- Regroup the omitted tail in blocks of N terms. The formula also allows
q=1, using extended nonnegative real arithmetic. -/
theorem geometric_remainder {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : q ≤ 1)
    (s : ℕ → ℝ≥0∞) (hs : ∀ t, s t ≤ q^((t+1) ⌈/⌉ N)) (L : ℕ) :
    (∑ t ∈ Finset.range (L*N), s t) ≤ ∑' t, s t ∧
      (∑' t, s t) ≤ (∑ t ∈ Finset.range (L*N), s t) + N*q^(L+1)/(1-q) := by
  let : NeZero N := ⟨hN.ne'⟩
  have eq := Summable.sum_add_tsum_nat_add' (f:=s) (k:=L*N) ENNReal.summable
  rw [← eq]
  refine ⟨le_self_add, add_le_add le_rfl ?_⟩
  let e := (Nat.divModEquiv N).symm
  rw [← e.tsum_eq (fun t => s (t+L*N))]
  calc
    ∑' u : ℕ × Fin N, s (e u + L*N) ≤ ∑' u : ℕ × Fin N, q^(L+1+u.1) := by
      apply ENNReal.tsum_le_tsum
      intro u
      apply (hs _).trans
      apply pow_le_pow_of_le_one (zero_le : 0 ≤ q) hq
      have hlt : N*(L+u.1) < e u + L*N + 1 := by
        rw [Nat.mul_add,Nat.mul_comm N L,Nat.mul_comm N u.1]
        change L*N + u.1*N < u.1*N + ↑u.2 + L*N + 1
        omega
      have : L+u.1 < (e u + L*N + 1) ⌈/⌉ N :=
        lt_of_not_ge fun h => hlt.not_ge ((ceilDiv_le_iff_le_mul hN).mp h)
      omega
    _ = N*q^(L+1)/(1-q) := by
      rw [ENNReal.tsum_prod (f:=fun k (_ : Fin N) => q^(L+1+k))]
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add q (L+1)]
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,div_eq_mul_inv,mul_assoc]

private lemma fresh_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν)
    (l : ℕ) (F : (Fin l → ℝ) × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (slice X l 0 w,X l w) ∂P) = ∫⁻ w, ∫⁻ v, F (slice X l 0 w,v) ∂ν ∂P := by
  have hh := (split_register hm hi l 1).comp measurable_id (measurable_pi_apply (0 : Fin 1))
  have hr : (fun z : Fin 1 → ℝ => z 0) ∘ slice X 1 l = X l := by
    funext w; simp [slice]
  rw [hr,Function.id_comp] at hh
  rw [← lintegral_map hF ((meas_slice hm l 0).prodMk (hm l)),
    hh.map_prod_eq_prod_map_map (meas_slice hm l 0).aemeasurable (hm l).aemeasurable,hlaw,
    lintegral_prod F hF.aemeasurable,lintegral_map hF.lintegral_prod_right' (meas_slice hm l 0)]

private lemma meas_advance {n : ℕ} : Measurable (fun z : History n × ℝ => advance z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun z : History n × ℝ => if hi : i.val+1<n then z.1 ⟨i.val+1,hi⟩ else z.2)
  by_cases h : i.val+1<n <;> simp [h] <;> fun_prop

private lemma meas_kernel {n : ℕ} (a b : ℝ) (g : History n → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun z : History n × ℝ => if pass a b z.1 z.2 then g (advance z.1 z.2) else 0) := by
  apply Measurable.ite _ (hg.comp meas_advance) measurable_const
  exact (show Measurable (fun z : History n × ℝ => (∑ i, z.1 i) + z.2) by fun_prop) measurableSet_Ioo

omit [MeasurableSpace Ω] in
private lemma advance_slice (n t : ℕ) (w : Ω) :
    advance (slice X n t w) (X (t+n) w) = slice X n (t+1) w := by
  funext i
  dsimp [advance,slice]
  split <;> rename_i h
  · exact congrArg (fun j => X j w) (show t + (i.val+1) = t+1+i.val by omega)
  · exact congrArg (fun j => X j w) (show t+n = t+1+i.val by have := i.isLt; omega)

omit [MeasurableSpace Ω] in
private lemma good_pass (n t : ℕ) (a b : ℝ) (w : Ω) :
    w ∈ good X (n+1) a b t ↔ pass a b (slice X n t w) (X (t+n) w) := by
  change (∑ i : Fin (n+1), X (t+i) w) ∈ Ioo a b ↔ _
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma transfer_tick {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν)
    (n t : ℕ) (a b : ℝ) (g : History n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, if w ∈ survive X (n+1) a b (t+1) then g (slice X n (t+1) w) else 0 ∂P) =
    ∫⁻ w, if w ∈ survive X (n+1) a b t then step ν a b g (slice X n t w) else 0 ∂P := by
  let l := t+n
  let H := slice (padded (l:=l)) n t
  let B := survive (padded (l:=l)) (n+1) a b t
  let K (z : History n × ℝ) := if pass a b z.1 z.2 then g (advance z.1 z.2) else 0
  let F (z : (Fin l → ℝ) × ℝ) := if z.1 ∈ B then K (H z.1,z.2) else 0
  have mF : Measurable F := Measurable.ite (measurable_fst (meas_survive meas_padded _ _ _ _))
    ((meas_kernel a b g hg).comp (((meas_slice meas_padded n t).comp measurable_fst).prodMk measurable_snd))
    measurable_const
  have hH (w : Ω) : H (slice X l 0 w) = slice X n t w := by
    funext i
    exact padded_prefix (Nat.add_lt_add_left i.isLt t) w
  have hB (w : Ω) : slice X l 0 w ∈ B ↔ w ∈ survive X (n+1) a b t := by
    have he (k : ℕ) (hk : k < t) : slice padded (n+1) k (slice X l 0 w) = slice X (n+1) k w := by
      funext i
      exact padded_prefix (show k+i.val < t+n by have := i.isLt; omega) w
    change (∀ k < t, slice padded (n+1) k (slice X l 0 w) ∈ allowed _ a b) ↔
      (∀ k < t, slice X (n+1) k w ∈ allowed _ a b)
    exact ⟨fun h k hk => he k hk ▸ h k hk,fun h k hk => (he k hk).symm ▸ h k hk⟩
  have hS (w : Ω) : w ∈ survive X (n+1) a b (t+1) ↔
      w ∈ survive X (n+1) a b t ∧ pass a b (slice X n t w) (X l w) := by
    rw [← good_pass]
    exact ⟨fun h => ⟨fun k hk => h k (by omega),h t (by omega)⟩,
      fun ⟨h,ht⟩ k hk => if e : k = t then e ▸ ht else h k (by omega)⟩
  trans ∫⁻ w, F (slice X l 0 w,X l w) ∂P
  · apply lintegral_congr
    intro w
    simp only [F,K,hS,hH,hB]
    rw [show l = t+n from rfl,advance_slice]
    by_cases h : w ∈ survive X (n+1) a b t <;> simp [h]
  rw [fresh_integral hm hi hlaw l F mF]
  apply lintegral_congr
  intro w
  by_cases h : w ∈ survive X (n+1) a b t <;> simp [F,K,hH,hB,h,step]

theorem transfer_formula {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν)
    (n : ℕ) (a b : ℝ) (t : ℕ) :
    P (survive X (n+1) a b t) =
      ∫⁻ h, (step (n:=n) ν a b)^[t] (fun _ => 1) h ∂(Measure.pi fun _ : Fin n => ν) := by
  suffices aux : ∀ g : History n → ℝ≥0∞, Measurable g →
      (∫⁻ w, if w ∈ survive X (n+1) a b t then g (slice X n t w) else 0 ∂P) =
      ∫⁻ h, (step ν a b)^[t] g h ∂(Measure.pi fun _ : Fin n => ν) by
    have he := aux (fun _ => 1) measurable_const
    rwa [← lintegral_indicator_one (μ:=P) (meas_survive hm (n+1) a b t)]
  induction t with
  | zero =>
    intro g hg
    simp only [Function.iterate_zero, id_eq]
    rw [← slice_law hm hi hlaw n 0,lintegral_map hg (meas_slice hm _ _)]
    apply lintegral_congr
    intro w
    simp [survive]
  | succ t ih =>
    intro g hg
    rw [transfer_tick hm hi hlaw n t a b g hg,Function.iterate_succ_apply]
    exact ih _ (meas_kernel a b g hg).lintegral_prod_right'

private lemma finite_exit {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = ν)
    {N : ℕ} (hN : 0 < N) (a b : ℝ) (hq : single ν N a b < 1) :
    ∫⁻ w, exitTime X N a b w ∂P < ∞ := by
  have hh := (geometric_remainder hN hq.le _ (fun t => block_bound hm hi hlaw N hN a b (t+1)) 0).2
  rw [expectation_tail hm]
  apply lt_of_le_of_lt hh
  simp only [Nat.zero_mul,Finset.range_zero,Finset.sum_empty,zero_add,pow_one]
  apply ENNReal.div_lt_top _ (tsub_pos_iff_lt.mpr hq).ne'
  exact ENNReal.mul_ne_top (by simp) (hq.trans ENNReal.one_lt_top).ne

open OMA.S_mo_475860.WindowWitness

private lemma atomic_integral (p h : ℝ) (f : ℝ → ℝ) (hp : 0 ≤ p) (hp' : 0 ≤ 1-2*p) :
    ∫ x, f x ∂(threeAtom p h) = p*f h + p*f (-h) + (1-2*p)*f 0 := by
  have hi (v c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac v) :=
    (integrable_dirac (by simp : ‖f v‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  rw [threeAtom,integral_add_measure ((hi h p).add_measure (hi (-h) p)) (hi 0 _),
    integral_add_measure (hi h p) (hi (-h) p)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal hp']

private lemma atomic_mass (p : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) :
    ENNReal.ofReal p + ENNReal.ofReal p + ENNReal.ofReal (1-2*p) = 1 := by
  rw [← ENNReal.ofReal_add hp hp,← ENNReal.ofReal_add (add_nonneg hp hp) hr]
  ring_nf
  simp

private lemma atomic_prob (p h : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ 1-2*p) : IsProbabilityMeasure (threeAtom p h) := by
  constructor
  simpa only [threeAtom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one] using atomic_mass p hp hr

private lemma small_prob : IsProbabilityMeasure small := atomic_prob _ _ (by norm_num) (by norm_num)
private lemma large_prob : IsProbabilityMeasure large := atomic_prob _ _ (by norm_num) (by norm_num)

private lemma moments (p h : ℝ) (hp : 0 ≤ p) (hp' : 0 ≤ 1-2*p) :
    (∫ x, x ∂(threeAtom p h)) = 0 ∧ variance (fun x : ℝ => x) (threeAtom p h) = 2*p*h^2 := by
  have hm := atomic_integral p h id hp hp'
  simp only [id_eq] at hm
  have hz : (∫ x, x ∂(threeAtom p h)) = 0 := hm.trans (by ring)
  refine ⟨hz,?_⟩
  rw [variance_eq_integral (by fun_prop),hz,atomic_integral _ _ _ hp hp']
  ring

private lemma small_window (N : ℕ) : single small N (lower N) (upper N) = 1 := by
  let : IsProbabilityMeasure small := small_prob
  let J : Set ℝ := Icc (-1) 1
  have hJ : small J = 1 := by
    have hf (x : ℝ) (hx : x ∈ J) : Measure.dirac x J = 1 := Measure.dirac_apply_of_mem hx
    simpa only [small,threeAtom,Measure.add_apply,Measure.smul_apply,hf 1 (by norm_num [J]),
      hf (-1) (by norm_num [J]),hf 0 (by norm_num [J]),smul_eq_mul,mul_one] using
      atomic_mass (1/4) (by norm_num) (by norm_num)
  have hsub : Set.univ.pi (fun _ : Fin N => J) ⊆ allowed N (lower N) (upper N) := by
    intro z hz
    have h (i : Fin N) : -1 ≤ z i ∧ z i ≤ 1 := hz i (Set.mem_univ _)
    have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) => (h i).1)
    have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) => (h i).2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg,mul_one] at h1 h2
    change -(N:ℝ)-1/2 < _ ∧ _ < (N:ℝ)+1/2
    constructor <;> linarith
  apply le_antisymm (prob_le_one)
  have hl := measure_mono (μ:=Measure.pi fun _ : Fin N => small) hsub
  simpa [single,Measure.pi_pi,hJ] using hl

private lemma large_failure (N : ℕ) (hN : 0 < N) :
    (ENNReal.ofReal (1/16))^N ≤ (Measure.pi fun _ : Fin N => large) (allowed N (lower N) (upper N))ᶜ := by
  let : IsProbabilityMeasure large := large_prob
  have hJ : large ({2} : Set ℝ) = ENNReal.ofReal (1/16) := by
    norm_num [threeAtom,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator]
  have hsub : Set.univ.pi (fun _ : Fin N => ({2} : Set ℝ)) ⊆ (allowed N (lower N) (upper N))ᶜ := by
    intro z hz ha
    have hz' (i : Fin N) : z i = 2 := hz i (Set.mem_univ _)
    have hh := ha.2
    change (∑ i, z i) < (N:ℝ)+1/2 at hh
    simp [hz'] at hh
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simpa [Measure.pi_pi,hJ] using (measure_mono (μ:=Measure.pi fun _ : Fin N => large) hsub)

private lemma coords (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun coordinate (iid ν) ∧ ∀ k, (iid ν).map (coordinate k) = ν := by
  constructor
  · exact iIndepFun_infinitePi (P:=fun _ : ℕ => ν) (X:=fun _ => id) (fun _ => measurable_id)
  · exact fun k => Measure.infinitePi_map_eval _ k

private lemma exit_meas (hm : ∀ k, Measurable (X k)) (N : ℕ) (a b : ℝ) :
    Measurable (exitTime X N a b) :=
  Measurable.tsum fun t => measurable_const.indicator (meas_survive hm N a b (t+1))

private lemma twin_laws (N : ℕ) (hN : 0 < N) :
    let _ := small_prob
    let _ := large_prob
    (∀ᵐ w ∂iid small, tau N w = ∞) ∧ (∀ᵐ w ∂iid large, tau N w < ∞) ∧
      (∫⁻ w, tau N w ∂iid small) = ∞ ∧ (∫⁻ w, tau N w ∂iid large) < ∞ ∧
      (ENNReal.ofReal (1/16))^N ≤ iid large (good coordinate N (lower N) (upper N) 0)ᶜ := by
  let : IsProbabilityMeasure small := small_prob
  let : IsProbabilityMeasure large := large_prob
  let : IsProbabilityMeasure (iid small) := by unfold iid; infer_instance
  let : IsProbabilityMeasure (iid large) := by unfold iid; infer_instance
  let T := allowed N (lower N) (upper N)
  have Tm : MeasurableSet T := meas_allowed .. 
  have pos : 0 < (ENNReal.ofReal (1/16))^N := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) _
  have fail := large_failure N hN
  have hq : single large N (lower N) (upper N) < 1 := by
    refine lt_of_le_of_ne (prob_le_one (μ:=Measure.pi fun _ : Fin N => large)) ?_
    intro h
    exact (pos.trans_le fail).ne' ((prob_compl_eq_zero_iff Tm).mpr h)
  have hm (k : ℕ) : Measurable (coordinate k) := measurable_pi_apply k
  have hs := certain_survival hm (coords small).1 (coords small).2 N (lower N) (upper N) (small_window N)
  have hf := finite_exit hm (coords large).1 (coords large).2 hN (lower N) (upper N) hq
  refine ⟨hs,ae_lt_top' (exit_meas hm N _ _).aemeasurable hf.ne,?_,hf,?_⟩
  · exact (lintegral_congr_ae hs).trans (by simp)
  · change _ ≤ iid large (slice coordinate N 0 ⁻¹' Tᶜ)
    rw [← Measure.map_apply (meas_slice hm N 0) Tm.compl,slice_law hm (coords large).1 (coords large).2]
    exact fail

end OMA.MovingWindows

open OMA.MovingWindows MeasureTheory ProbabilityTheory
open OMA.S_mo_475860.WindowBlocks OMA.S_mo_475860.WindowExamples OMA.S_mo_475860.WindowWitness
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_475860.main := by
  refine ⟨?_,?_,?_⟩
  · intro Ω _ P _ ν _ X hm hi hlaw n a b
    refine ⟨transfer_formula hm hi hlaw n a b,block_bound hm hi hlaw _ (by omega) a b,
      expectation_tail hm _ a b,?_,finite_exit hm hi hlaw (by omega) a b,?_⟩
    · intro hq
      exact (lintegral_congr_ae (certain_survival hm hi hlaw _ a b hq)).trans (by simp)
    · intro L
      rw [expectation_tail hm]
      exact geometric_remainder (by omega) prob_le_one _
        (fun t => block_bound hm hi hlaw (n+1) (by omega) a b (t+1)) L
  · refine ⟨⟨small,small_prob⟩,⟨large,large_prob⟩,rfl,rfl,?_⟩
    intro N hN
    have m1 := moments (1/4) 1 (by norm_num) (by norm_num)
    have m2 := moments (1/16) 2 (by norm_num) (by norm_num)
    refine ⟨m1.1.trans m2.1.symm,m1.2.trans (Eq.trans (by norm_num) m2.2.symm),twin_laws N hN⟩
  · intro Ω _ P _ X hm hi hl hv N hN mean hs
    exact scaled_not_martingale hm hi hl hv N hN mean hs
