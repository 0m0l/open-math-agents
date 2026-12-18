import OMAStatements.S_mo_254378


open OMA.S_mo_254378 Set MeasureTheory Filter
open scoped Interval Topology
namespace CoupledTransport

variable {a p : ℝ} {A : Coeff} {g : Trace}

theorem flowCont (a p : ℝ) (i : I) : Continuous (fun z : ℝ × ℝ ↦ flow a p i z.1 z.2) := by
  unfold flow; split <;> fun_prop

theorem flowZero (a p : ℝ) (i : I) (x : ℝ) : flow a p i 0 x = x := by
  unfold flow; split <;> simp

theorem flowAdd (a p : ℝ) (i : I) (u v ξ : ℝ) :
    flow a p i u (flow a p i v ξ) = flow a p i (u+v) ξ := by
  by_cases h : i=0
  · simp [flow,h,mul_add,Real.exp_add]; ring
  · simp [flow,h,neg_add,Real.exp_add]; ring

theorem flowDeriv (a p : ℝ) (i : I) (t x : ℝ) :
    HasDerivAt (fun s ↦ flow a p i s x) (velo a p i (flow a p i t x)) t := by
  by_cases h : i=0
  · simp only [flow,velo,if_pos h]
    apply ((((hasDerivAt_id t).const_mul (-(1+a))).exp).mul_const x).congr_deriv
    dsimp; ring
  · simp only [flow,velo,if_neg h]
    apply ((((hasDerivAt_id t).neg.exp).mul_const (x-p)).const_add p).congr_deriv
    dsimp; ring

theorem rowContinuous (hA : ∀ i j, Continuous (A i j)) {U : Field} (hU : ∀ i, Continuous (U i))
    (i : I) : Continuous (row A U i) :=
  (((hA i 0).comp continuous_snd).mul (hU 0)).add (((hA i 1).comp continuous_snd).mul (hU 1))

theorem contTerm (hA : ∀ i j, Continuous (A i j)) (hg : ∀ i, Continuous (g i)) (n : ℕ) :
    ∀ i, Continuous (term a p A g n i) := by
  induction n with
  | zero =>
    intro i
    exact (hg i).comp ((flowCont a p i).comp (continuous_fst.neg.prodMk continuous_snd))
  | succ n ih =>
    intro i
    let f (z : ℝ × ℝ) (s : ℝ) := row A (term a p A g n) i (s,flow a p i (s-z.1) z.2)
    have hc : Continuous f.uncurry := (rowContinuous hA ih i).comp
      (continuous_snd.prodMk ((flowCont a p i).comp
        ((continuous_snd.sub (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_fst

theorem rowBound {U : Field} {K Q : ℝ} (i : I) (z : ℝ × ℝ)
    (hK : ‖A i 0 z.2‖ + ‖A i 1 z.2‖ ≤ K) (hQ : 0 ≤ Q) (hU : ∀ j, ‖U j z‖ ≤ Q) :
    ‖row A U i z‖ ≤ K*Q := by
  unfold row
  calc
    _ ≤ ‖A i 0 z.2 * U 0 z‖ + ‖A i 1 z.2 * U 1 z‖ := norm_add_le _ _
    _ ≤ ‖A i 0 z.2‖ * Q + ‖A i 1 z.2‖ * Q := by simp only [norm_mul]; gcongr <;> apply hU
    _ = (‖A i 0 z.2‖ + ‖A i 1 z.2‖)*Q := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hQ

theorem intBound {f : ℝ → ℝ} (n : ℕ) (t C K : ℝ)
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

theorem majorant {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖A i 0 x‖+‖A i 1 x‖ ≤ K) (data : ∀ i x, ‖g i x‖ ≤ C)
    (n : ℕ) (i : I) (t x : ℝ) :
    ‖term a p A g n i (t,x)‖ ≤ (K*|t|)^n / (n.factorial:ℝ)*C := by
  induction n generalizing i t x with
  | zero => simpa [term] using data i (flow a p i (-t) x)
  | succ n ih =>
    apply intBound
    intro s hs
    exact rowBound i _ (bound i _) (by positivity) (fun j ↦ ih j s _)

theorem sumTerm {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖A i 0 x‖+‖A i 1 x‖ ≤ K) (data : ∀ i x, ‖g i x‖ ≤ C)
    (i : I) (z : ℝ × ℝ) : Summable (fun n ↦ term a p A g n i z) :=
  ((Real.summable_pow_div_factorial (K*|z.1|)).mul_right C).of_norm_bounded
    (fun n ↦ majorant hK hC bound data n i z.1 z.2)

end CoupledTransport


open OMA.S_mo_254378 Set MeasureTheory Filter
open scoped Interval Topology
namespace CoupledTransport

variable {a p : ℝ} {A : Coeff} {g : Trace}

theorem initVal (i : I) (x : ℝ) : series a p A g i (0,x) = g i x := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [term,flowZero]
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [term]

theorem contSeries {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖A i 0 x‖+‖A i 1 x‖ ≤ K) (data : ∀ i x, ‖g i x‖ ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hg : ∀ i, Continuous (g i)) (i : I) :
    Continuous (series a p A g i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let R := |z.1|+1
  let U := {w : ℝ×ℝ | |w.1| < R}
  have op : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  have inside : z ∈ U := by dsimp [U,R]; linarith
  apply ContinuousWithinAt.continuousAt (s := U) _ (op.mem_nhds inside)
  apply (continuousOn_tsum (u := fun n : ℕ ↦ (K*R)^n / (n.factorial:ℝ)*C)
    (fun n ↦ (contTerm (a:=a) (p:=p) hA hg n i).continuousOn)
    ((Real.summable_pow_div_factorial _).mul_right C) _) z inside
  intro n w hw
  change |w.1| < R at hw
  calc
    _ ≤ _ := majorant hK hC bound data n i w.1 w.2
    _ ≤ _ := by gcongr

private theorem next (hA : ∀ i j, Continuous (A i j)) (hg : ∀ i, Continuous (g i))
    (n : ℕ) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s ↦ term a p A g (n+1) i (s,flow a p i s ξ))
      (row A (term a p A g n) i (t,flow a p i t ξ)) t := by
  have hc : Continuous (fun s : ℝ ↦ row A (term a p A g n) i (s,flow a p i s ξ)) :=
    (rowContinuous hA (contTerm hA hg n) i).comp
      (continuous_id.prodMk ((flowCont a p i).comp (continuous_id.prodMk continuous_const)))
  simpa only [term,flowAdd,sub_add_cancel] using (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem charDeriv {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖A i 0 x‖+‖A i 1 x‖ ≤ K) (data : ∀ i x, ‖g i x‖ ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hg : ∀ i, Continuous (g i)) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s ↦ series a p A g i (s,flow a p i s ξ))
      (row A (series a p A g) i (t,flow a p i t ξ)) t := by
  let R := |t|+1
  have ht : t ∈ Ioo (-R) R := by
    dsimp [R]; constructor <;> linarith [le_abs_self t,neg_abs_le t]
  have sums (i : I) (s : ℝ) := sumTerm (a:=a) (p:=p) hK hC bound data i (s,flow a p i s ξ)
  have tail : HasDerivAt (fun s ↦ ∑' n, term a p A g (n+1) i (s,flow a p i s ξ))
      (∑' n, row A (term a p A g n) i (t,flow a p i t ξ)) t := by
    apply hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ K*((K*R)^n/(n.factorial:ℝ)*C))
      (t := Ioo (-R) R) (y₀ := t) (y := t)
      (g := fun n s ↦ term a p A g (n+1) i (s,flow a p i s ξ))
      (g' := fun n s ↦ row A (term a p A g n) i (s,flow a p i s ξ))
    · exact ((Real.summable_pow_div_factorial _).mul_right C).mul_left K
    · exact isOpen_Ioo
    · exact isPreconnected_Ioo
    · exact fun n s _ ↦ next hA hg n i ξ s
    · intro n s hs
      have lim : |s| ≤ R := (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
      apply rowBound _ _ (bound i _) (by positivity)
      intro j
      calc
        _ ≤ _ := majorant hK hC bound data n j s (flow a p i s ξ)
        _ ≤ _ := by gcongr
    · exact ht
    · exact (summable_nat_add_iff 1).2 (sums i t)
    · exact ht
  have eq (s : ℝ) : series a p A g i (s,flow a p i s ξ) =
      g i ξ + ∑' n, term a p A g (n+1) i (s,flow a p i s ξ) := by
    simpa only [series,term,flowAdd,neg_add_cancel,flowZero] using (sums i s).tsum_eq_zero_add
  let z := (t,flow a p i t ξ)
  have s0 := sumTerm (a:=a) (p:=p) hK hC bound data 0 z
  have s1 := sumTerm (a:=a) (p:=p) hK hC bound data 1 z
  have add : (∑' n, row A (term a p A g n) i z) = row A (series a p A g) i z := by
    unfold row series
    rw [Summable.tsum_add (s0.mul_left _) (s1.mul_left _),tsum_mul_left,tsum_mul_left]
  simp_rw [eq]
  rw [← add]
  exact tail.const_add _

theorem charThrough {S : Field} (i : I) (t x : ℝ)
    (ch : ∀ ξ s, HasDerivAt (fun u ↦ S i (u,flow a p i u ξ))
      (row A S i (s,flow a p i s ξ)) s) (s : ℝ) :
    HasDerivAt (fun u ↦ S i (u,flow a p i (u-t) x)) (row A S i (s,flow a p i (s-t) x)) s := by
  simpa only [flowAdd,sub_eq_add_neg] using ch (flow a p i (-t) x) s

theorem pdeOn {S : Field} (i : I) (t x : ℝ) (hd : DifferentiableAt ℝ (S i) (t,x))
    (ch : ∀ ξ s, HasDerivAt (fun u ↦ S i (u,flow a p i u ξ))
      (row A S i (s,flow a p i s ξ)) s) :
    fderiv ℝ (S i) (t,x) (1,velo a p i x) = row A S i (t,x) := by
  let ξ := flow a p i (-t) x
  have spot : flow a p i t ξ = x := by simp [ξ,flowAdd,flowZero]
  have path := (hasDerivAt_id t).prodMk (flowDeriv a p i t ξ)
  have hf : DifferentiableAt ℝ (S i) (t,flow a p i t ξ) := spot.symm ▸ hd
  have d := hf.hasFDerivAt.comp_hasDerivAt t path
  have eq := d.unique (ch ξ t)
  simpa only [spot] using eq

end CoupledTransport


open OMA.S_mo_254378 Set MeasureTheory Filter
open scoped Interval Topology
namespace CoupledTransport

theorem commonBound {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsCompact D)
    {F : I → X → ℝ} (hc : ∀ i, ContinuousOn (F i) D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ D → ‖F i x‖ ≤ B := by
  obtain ⟨B0,h0⟩ := hD.exists_bound_of_continuousOn (hc 0)
  obtain ⟨B1,h1⟩ := hD.exists_bound_of_continuousOn (hc 1)
  refine ⟨max 0 (max B0 B1),le_max_left _ _,?_⟩
  intro i x hx
  fin_cases i
  · exact (h0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h1 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {a p : ℝ} {A : Coeff} {g : Trace}

private theorem zeroVolterra {D : Set (ℝ × ℝ)} (hD : IsCompact D) (time : ∀ z ∈ D, 0 ≤ z.1)
    (closed : ∀ z ∈ D, ∀ i s, s ∈ Icc 0 z.1 → (s,flow a p i (s-z.1) z.2) ∈ D)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ i x, ‖A i 0 x‖ + ‖A i 1 x‖ ≤ K)
    (V : Field) (hc : ∀ i, Continuous (V i))
    (eq : ∀ i (z : ℝ × ℝ), z ∈ D → V i z =
      ∫ s in 0..z.1, row A V i (s,flow a p i (s-z.1) z.2)) :
    ∀ i z, z ∈ D → V i z = 0 := by
  obtain ⟨B,hB,hv⟩ := commonBound hD (fun i ↦ (hc i).continuousOn)
  have bd (n : ℕ) (i : I) (z : ℝ × ℝ) (hz : z ∈ D) :
      ‖V i z‖ ≤ (K*|z.1|)^n/(n.factorial:ℝ)*B := by
    induction n generalizing i z with
    | zero => simpa using hv i z hz
    | succ n ih =>
      rw [eq i z hz]
      apply intBound
      intro s hs
      rw [uIcc_of_le (time z hz)] at hs
      exact rowBound i _ (bound i _) (by positivity) (fun j ↦ ih j _ (closed z hz i s hs))
  intro i z hz
  have limit := ((Real.summable_pow_div_factorial (K*|z.1|)).mul_right B).tendsto_atTop_zero
  have nonpos : ‖V i z‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds limit (fun n ↦ bd n i z hz)
  exact norm_le_zero_iff.mp nonpos

theorem uniqueOn {D : Set (ℝ × ℝ)} (hD : IsCompact D) (time : ∀ z ∈ D, 0 ≤ z.1)
    (closed : ∀ z ∈ D, ∀ i s, s ∈ Icc 0 z.1 → (s,flow a p i (s-z.1) z.2) ∈ D)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ i x, ‖A i 0 x‖ + ‖A i 1 x‖ ≤ K)
    (hA : ∀ i j, Continuous (A i j)) (S U : Field)
    (cs : ∀ i, Continuous (S i)) (cu : ∀ i, Continuous (U i))
    (initial : ∀ i x, (0,x) ∈ D → U i (0,x) = S i (0,x))
    (ch : ∀ i ξ t, HasDerivAt (fun s ↦ S i (s,flow a p i s ξ))
      (row A S i (t,flow a p i t ξ)) t)
    (pde : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
      fderiv ℝ (U i) z (1,velo a p i z.2) = row A U i z) :
    ∀ i z, z ∈ D → U i z = S i z := by
  let V : Field := fun i z ↦ U i z - S i z
  have cv (i : I) : Continuous (V i) := (cu i).sub (cs i)
  have eq (i : I) (z : ℝ × ℝ) (hz : z ∈ D) : V i z =
      ∫ s in 0..z.1, row A V i (s,flow a p i (s-z.1) z.2) := by
    let W (s : ℝ) := (s,flow a p i (s-z.1) z.2)
    have mem (s : ℝ) (hs : s ∈ Icc 0 z.1) : W s ∈ D := closed _ hz _ _ hs
    have dW (s : ℝ) : HasDerivAt W (1,velo a p i (W s).2) s := by
      have d := (flowDeriv a p i (s-z.1) z.2).comp s ((hasDerivAt_id s).sub_const z.1)
      simpa [W,Function.comp_def] using (hasDerivAt_id s).prodMk d
    have dv (s : ℝ) (hs : s ∈ uIcc 0 z.1) :
        HasDerivAt (fun u ↦ V i (W u)) (row A V i (W s)) s := by
      obtain ⟨hd,hval⟩ := pde _ (mem s (by simpa only [uIcc_of_le (time z hz)] using hs)) i
      have du := hd.hasFDerivAt.comp_hasDerivAt s (dW s)
      change HasDerivAt (fun u ↦ U i (W u)) (fderiv ℝ (U i) (W s) (1,velo a p i (W s).2)) s at du
      rw [hval] at du
      have ds := charThrough i z.1 z.2 (ch i) s
      apply (du.sub ds).congr_deriv
      dsimp [row,V,W]
      ring
    have cw : Continuous W := continuous_iff_continuousAt.mpr fun s ↦ (dW s).continuousAt
    have inte := intervalIntegral.integral_eq_sub_of_hasDerivAt dv
      (((rowContinuous hA cv i).comp cw).intervalIntegrable _ _)
    have w0 : (0,flow a p i (0-z.1) z.2) ∈ D := mem 0 ⟨le_rfl,time z hz⟩
    have van : V i (W 0) = 0 := sub_eq_zero.mpr (initial i _ w0)
    have wt : W z.1 = z := by simp [W,flowZero]
    rw [van,wt,sub_zero] at inte
    exact inte.symm
  have zero := zeroVolterra hD time closed hK bound V cv eq
  exact fun i z hz ↦ sub_eq_zero.mp (zero i z hz)

end CoupledTransport


open OMA.S_mo_254378 Set MeasureTheory Filter
open scoped Interval Topology
namespace CoupledTransport

variable {B : Coeff} {v : I → ℝ} {M C : ℝ}

private theorem contMode (hc : ∀ i j, Continuous (B i j)) (n : ℕ) :
    ∀ i, Continuous (modeTerm B v n i) := by
  induction n with
  | zero => exact fun _ ↦ continuous_const
  | succ n ih =>
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((((hc i 0).mul (ih 0)).add ((hc i 1).mul (ih 1))).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

private theorem modeBound (hM : 0 ≤ M) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖B i 0 x‖+‖B i 1 x‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ C)
    (n : ℕ) (i : I) (x : ℝ) :
    ‖modeTerm B v n i x‖ ≤ (M*|x|)^n/(n.factorial:ℝ)*C := by
  induction n generalizing i x with
  | zero => simpa [modeTerm] using hv i
  | succ n ih =>
    apply intBound
    intro s hs
    exact rowBound (A:=B) (U:=fun j z ↦ modeTerm B v n j z.2)
      i (0,s) (bound i s) (by positivity) (fun j ↦ ih j s)

theorem modeSum (hM : 0 ≤ M) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖B i 0 x‖+‖B i 1 x‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ C)
    (i : I) (x : ℝ) : Summable (fun n ↦ modeTerm B v n i x) :=
  ((Real.summable_pow_div_factorial (M*|x|)).mul_right C).of_norm_bounded
    (fun n ↦ modeBound hM hC bound hv n i x)

theorem modeAtZero (i : I) : (∑' n, modeTerm B v n i 0) = v i := by
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [modeTerm]

theorem modeDeriv (hM : 0 ≤ M) (hC : 0 ≤ C)
    (bound : ∀ i x, ‖B i 0 x‖+‖B i 1 x‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ C)
    (hc : ∀ i j, Continuous (B i j)) (i : I) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' n, modeTerm B v n i y)
      (B i 0 x * (∑' n, modeTerm B v n 0 x) + B i 1 x * (∑' n, modeTerm B v n 1 x)) x := by
  let R := |x|+1
  have hx : x ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [le_abs_self x,neg_abs_le x]
  let d (n : ℕ) (s : ℝ) := B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s
  have sums := modeSum hM hC bound hv
  have tail : HasDerivAt (fun y ↦ ∑' n, modeTerm B v (n+1) i y) (∑' n, d n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ M*((M*R)^n/(n.factorial:ℝ)*C))
      (t:= Ioo (-R) R) (y₀:=x) (y:=x) (g:=fun n ↦ modeTerm B v (n+1) i) (g':=d)
    · exact ((Real.summable_pow_div_factorial _).mul_right C).mul_left M
    · exact isOpen_Ioo
    · exact isPreconnected_Ioo
    · intro n s _
      exact ((((hc i 0).mul (contMode hc n 0)).add ((hc i 1).mul (contMode hc n 1))).integral_hasStrictDerivAt 0 s).hasDerivAt
    · intro n s hs
      have lim : |s| ≤ R := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
      apply rowBound (A:=B) (U:=fun j z ↦ modeTerm B v n j z.2) i (0,s) (bound i s) (by positivity)
      intro j
      calc
        _ ≤ _ := modeBound hM hC bound hv n j s
        _ ≤ _ := by gcongr
    · exact hx
    · exact (summable_nat_add_iff 1).2 (sums i x)
    · exact hx
  have sumd : (∑' n, d n x) = _ := Summable.tsum_add ((sums 0 x).mul_left _) ((sums 1 x).mul_left _)
  rw [tsum_mul_left,tsum_mul_left] at sumd
  rw [← sumd]
  have eq (y : ℝ) : (∑' n, modeTerm B v n i y) = v i + ∑' n,modeTerm B v (n+1) i y :=
    (sums i y).tsum_eq_zero_add
  simp_rw [eq]
  exact tail.const_add _

end CoupledTransport


open OMA.S_mo_254378 Set CoupledTransport
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_254378.main := by
  intro a p l r b c d e g lr poles gc
  let raw := rationalCoeff b c d e
  let A : Coeff := fun i j x ↦ raw i j (clip l r x)
  let G : Trace := fun i x ↦ g i (clip l r x)
  let S := series a p A G
  have mem (x : ℝ) : clip l r x ∈ Icc l r :=
    ⟨le_max_left _ _,max_le lr (min_le_left _ _)⟩
  have fixClip (x : ℝ) (hx : x ∈ Icc l r) : clip l r x = x := by
    simp [clip,min_eq_right hx.2,max_eq_right hx.1]
  have cc : Continuous (clip l r) := by unfold clip; fun_prop
  have rc (i j : I) : ContinuousOn (raw i j) (Icc l r) := by
    apply ContinuousOn.div _ _ (poles i j) <;> fun_prop
  have hA (i j : I) : Continuous (A i j) := (rc i j).comp_continuous cc mem
  have hG (i : I) : Continuous (G i) := (gc i).comp_continuous cc mem
  obtain ⟨K,hK,km⟩ := commonBound isCompact_Icc
    (F:=fun i x ↦ ‖raw i 0 x‖+‖raw i 1 x‖) (fun i ↦ (rc i 0).norm.add (rc i 1).norm)
  have bd (i : I) (x : ℝ) : ‖A i 0 x‖+‖A i 1 x‖ ≤ K :=
    (le_abs_self _).trans (km i _ (mem x))
  obtain ⟨C,hC,gm⟩ := commonBound isCompact_Icc gc
  have gb (i : I) (x : ℝ) : ‖G i x‖ ≤ C := gm i _ (mem x)
  have continuousS := contSeries (a:=a) (p:=p) hK hC bd gb hA hG
  have ch := charDeriv (a:=a) (p:=p) hK hC bd gb hA hG
  have roweq (U : Field) (i : I) (z : ℝ×ℝ) (hz : z.2 ∈ Icc l r) :
      row A U i z = row raw U i z := by simp [row,A,fixClip _ hz]
  refine ⟨⟨K,C,hK,hC,majorant hK hC bd gb⟩,sumTerm hK hC bd gb,
    continuousS,initVal,ch,?_,?_,?_⟩
  · intro i t x hx hd
    exact (pdeOn i t x hd (ch i)).trans (roweq S i (t,x) hx)
  · intro D hD bounds closed U cu hin pd
    apply uniqueOn hD (fun z hz ↦ (bounds z hz).1) closed hK bd hA S U continuousS cu _ ch
    · intro z hz i
      simpa only [roweq U i z (bounds z hz).2] using pd z hz i
    · intro i x hx
      rw [hin i x hx]
      simpa [S,G,fixClip x (bounds (0,x) hx).2] using
        (initVal (a:=a) (p:=p) (A:=A) (g:=G) i x).symm
  · intro σ ξ v hξ nonzero
    let B₀ : Coeff := fun i j x ↦ (raw i j x - (if i=j then σ else 0)) / velo a p i x
    let B : Coeff := fun i j s ↦ B₀ i j (clip l r (ξ+s))
    let Y (i : I) (x : ℝ) := ∑' n, modeTerm B v n i (x-ξ)
    let V : Field := fun i z ↦ Real.exp (σ*z.1)*Y i z.2
    have vc (i : I) : Continuous (velo a p i) := by unfold velo; split <;> fun_prop
    have bc (i j : I) : ContinuousOn (B₀ i j) (Icc l r) :=
      ((rc i j).sub continuousOn_const).div (vc i).continuousOn (nonzero i)
    have hB (i j : I) : Continuous (B i j) :=
      (bc i j).comp_continuous (cc.comp (continuous_const.add continuous_id)) (fun s ↦ mem (ξ+s))
    obtain ⟨M,hM,bm⟩ := commonBound isCompact_Icc
      (F:=fun i x ↦ ‖B₀ i 0 x‖+‖B₀ i 1 x‖) (fun i ↦ (bc i 0).norm.add (bc i 1).norm)
    have mb (i : I) (s : ℝ) : ‖B i 0 s‖+‖B i 1 s‖ ≤ M :=
      (le_abs_self _).trans (bm i _ (mem (ξ+s)))
    let L := max ‖v 0‖ ‖v 1‖
    have hL : 0 ≤ L := (norm_nonneg _).trans (le_max_left _ _)
    have vb (i : I) : ‖v i‖ ≤ L := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    refine ⟨fun i x ↦ modeSum hM hL mb vb i (x-ξ),?_,?_⟩
    · intro i
      change Real.exp (σ*0) * (∑' n, modeTerm B v n i (ξ-ξ)) = v i
      simp [modeAtZero]
    · intro i t x hx
      let q := B i 0 (x-ξ)*Y 0 x + B i 1 (x-ξ)*Y 1 x
      have dy : HasDerivAt (Y i) q x := by
        simpa [Y,q,Function.comp_def] using
          (modeDeriv hM hL mb vb hB i (x-ξ)).comp x ((hasDerivAt_id x).sub_const ξ)
      have ydiff : DifferentiableAt ℝ (Y i ∘ (Prod.snd : ℝ × ℝ → ℝ)) (t,x) :=
        DifferentiableAt.comp (f:=Prod.snd) (g:=Y i) (t,x) dy.differentiableAt differentiableAt_snd
      have hd : DifferentiableAt ℝ (V i) (t,x) :=
        (((differentiableAt_const (c:=σ)).mul differentiableAt_fst).exp).mul
          ydiff
      refine ⟨hd,?_⟩
      let w := velo a p i x
      let P (s : ℝ) := (t+s,x+w*s)
      have path : HasDerivAt P (1,w) 0 := by
        simpa [P] using (((hasDerivAt_id (0:ℝ)).const_add t).prodMk
          (((hasDerivAt_id (0:ℝ)).const_mul w).const_add x))
      have hdp : HasFDerivAt (V i) (fderiv ℝ (V i) (t,x)) (P 0) := by simpa [P] using hd.hasFDerivAt
      have d1 := hdp.comp_hasDerivAt 0 path
      have changeX : HasDerivAt (fun s : ℝ ↦ x+w*s) w 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).const_mul w).const_add x)
      have ypath := (show HasDerivAt (Y i) q (x+w*0) by simpa using dy).comp 0 changeX
      have d2 := (((((hasDerivAt_id (0:ℝ)).const_add t).const_mul σ).exp).mul ypath)
      have same := d1.unique d2
      have shift : ξ+(x-ξ) = x := by ring
      have recover : w*q = raw i 0 x*Y 0 x+raw i 1 x*Y 1 x - σ*Y i x := by
        dsimp only [q,w,B,B₀]
        rw [shift,fixClip x hx]
        fin_cases i <;> norm_num <;> field_simp [nonzero _ x hx] <;> ring
      change fderiv ℝ (V i) (t,x) (1,w) = row raw V i (t,x)
      simp only [Function.comp_apply,id_eq,mul_one,add_zero,mul_zero] at same
      rw [same]
      dsimp [row,V]
      linear_combination Real.exp (σ*t) * recover
