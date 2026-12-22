import OMAStatements.S_mo_322484

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace TapeProof
section Words
variable {S A B : Type*}

def run (f : S → A → S) (x : ℕ → A) (s : S) : ℕ → S
  | 0 => s
  | n+1 => f (run f x s n) (x n)

theorem run_dep (f : S → A → S) {x y : ℕ → A} (s : S) (n : ℕ)
    (h : ∀ i < n, x i = y i) : run f x s n = run f y s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem run_shift (f : S → A → S) (x : ℕ → A) (s : S) (k n : ℕ) :
    run f x s (k+n) = run f (fun i => x (k+i)) (run f x s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, run, ih]

theorem run_list (f : S → A → S) (a : B → A) (x : ℕ → A) (s : S) (l : List B)
    (h : ∀ i : Fin l.length, x i = a (l.get i)) :
    run f x s l.length = l.foldl (fun s b => f s (a b)) s := by
  induction l generalizing x s with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, Nat.add_comm, run_shift, List.foldl_cons]
    change run f (fun i => x (1+i)) (f s (x 0)) l.length = _
    rw [show x 0 = a b from h ⟨0,by simp⟩]
    apply ih
    intro i
    simpa [Nat.add_comm] using h ⟨i+1,by simp [i.isLt]⟩

noncomputable def fromWord [Nonempty A] {m : ℕ} (w : Fin m → A) (i : ℕ) : A :=
  if h : i < m then w ⟨i,h⟩ else Classical.choice inferInstance

def score (f : S → A → S) (g : S → A → ℝ) (x : ℕ → A) (s : S) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, g (run f x s i) (x i)

theorem score_shift (f : S → A → S) (g : S → A → ℝ) (x : ℕ → A) (s : S) (m n : ℕ) :
    score f g x s (m+n) = score f g x s m +
      score f g (fun i => x (m+i)) (run f x s m) n := by
  unfold score
  rw [Finset.sum_range_add]
  simp only [run_shift]

noncomputable def wordAvg [Nonempty A] (f : S → A → S) (g : S → A → ℝ) {m : ℕ} (s : S) (w : Fin m → A) : ℝ :=
  score f g (fromWord w) s m / (m : ℝ)

abbrev window {Ω : Type*} (X : ℕ → Ω → A) (k m : ℕ) (ω : Ω) : Fin m → A := fun i => X (k+i) ω

theorem fromWord_window {Ω : Type*} [Nonempty A] (X : ℕ → Ω → A) (k m : ℕ) (ω : Ω) (i : ℕ) (hi : i < m) :
    fromWord (window X k m ω) i = X (k+i) ω := dif_pos hi

theorem wordAvg_eq {Ω : Type*} [Nonempty A] {X : ℕ → Ω → A} (f : S → A → S)
    (g : S → A → ℝ) (s : S) (k m : ℕ) (ω : Ω) :
    wordAvg f g s (window X k m ω) = score f g (fun i => X (k+i) ω) s m / (m : ℝ) := by
  unfold wordAvg score
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  rw [fromWord_window X k m ω i him]
  congr 1
  exact run_dep f s i (fun j hj => fromWord_window X k m ω j (lt_trans hj him))

theorem wordAvg_bound [Nonempty A] (f : S → A → S) (g : S → A → ℝ)
    (h : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1) {m : ℕ} (s : S) (w : Fin m → A) :
    0 ≤ wordAvg f g s w ∧ wordAvg f g s w ≤ 1 := by
  unfold wordAvg score
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h _ _).1) (by positivity)
  · by_cases hm : m = 0
    · simp [hm]
    · apply (div_le_one (by positivity)).mpr
      simpa using Finset.sum_le_sum (s := Finset.range m) (fun i _ => (h (run f (fromWord w) s i) (fromWord w i)).2)
end Words

theorem interpolate (u : ℕ → ℝ) (h : ∀ n, 0 ≤ u n ∧ u n ≤ 1) (C : ℝ)
    (hm : ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
      |(∑ i ∈ Finset.range (k*m), u i) / ((k*m : ℕ) : ℝ) - C| < ε) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / (n : ℝ)) atTop (𝓝 C) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m,hm0,he⟩ := hm (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  have hlim : Tendsto (fun n : ℕ => (2 * (m : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * (m : ℝ))
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hlim _ (half_pos hε)
  refine ⟨max J ((K+1)*m), fun n hn => ?_⟩
  have hnJ : J ≤ n := le_trans (le_max_left _ _) hn
  let k := n/m
  have hnK : K+1 ≤ k := (Nat.le_div_iff_mul_le hm0).mpr (le_trans (le_max_right _ _) hn)
  have hk : 0 < k := by omega
  have hkm : k*m ≤ n := Nat.div_mul_le_self _ _
  have hnlt : n - k*m < m := by
    have hmod := Nat.mod_add_div n m
    rw [mul_comm m] at hmod
    change n % m + k*m = n at hmod
    have hml := Nat.mod_lt n hm0
    omega
  let U (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, u i
  have hU (j : ℕ) : 0 ≤ U j ∧ U j ≤ j := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (h i).1
    · simpa [U] using Finset.sum_le_sum (s := Finset.range j) (fun i _ => (h i).2)
  have hUn : U n = U (k*m) + ∑ i ∈ Finset.range (n-k*m), u (k*m+i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm]
    exact Finset.sum_range_add _ _ _
  have hres : 0 ≤ U n - U (k*m) ∧ U n - U (k*m) ≤ (n-k*m : ℕ) := by
    rw [hUn, add_sub_cancel_left]
    exact ⟨Finset.sum_nonneg fun i _ => (h _).1, by simpa using Finset.sum_le_sum (s := Finset.range (n-k*m)) (fun i _ => (h _).2)⟩
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hk hm0) hkm)
  have hkr : 0 < ((k*m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hm0
  have hg : |U n / (n : ℝ) - U (k*m) / ((k*m : ℕ) : ℝ)| ≤ 2 * (m : ℝ) / (n : ℝ) := by
    rw [show U n / (n : ℝ) - U (k*m) / ((k*m : ℕ) : ℝ) =
      ((U n - U (k*m)) - (U (k*m) / ((k*m : ℕ) : ℝ)) * ((n : ℝ) - ((k*m : ℕ) : ℝ))) / (n : ℝ) by
        field_simp; ring, abs_div, abs_of_pos hnr]
    apply div_le_div_of_nonneg_right _ hnr.le
    have h1 : 0 ≤ U (k*m) / ((k*m : ℕ) : ℝ) ∧ U (k*m) / ((k*m : ℕ) : ℝ) ≤ 1 :=
      ⟨div_nonneg (hU _).1 hkr.le, (div_le_one hkr).mpr (hU _).2⟩
    have h2 : 0 ≤ (n : ℝ) - ((k*m : ℕ) : ℝ) ∧ (n : ℝ) - ((k*m : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [← Nat.cast_sub hkm]
      exact ⟨by positivity, by exact_mod_cast hnlt.le⟩
    have hp := mul_le_mul h1.2 h2.2 h2.1 (zero_le_one : (0 : ℝ) ≤ 1)
    have hp' := mul_nonneg h1.1 h2.1
    have hr : (↑(n-k*m) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnlt.le
    exact abs_le.mpr ⟨by linarith [hres.1], by linarith [hres.2]⟩
  rw [Real.dist_eq]
  change |U n / (n : ℝ) - C| < ε
  have ht := abs_sub_le (U n / (n : ℝ)) (U (k*m) / ((k*m : ℕ) : ℝ)) C
  have hJ' := hJ n hnJ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hJ'
  have hb := hK k (by omega : K ≤ k)
  change |U (k*m) / ((k*m : ℕ) : ℝ) - C| < ε/2 at hb
  linarith

section Probability
variable {Ω A B S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_comp_int [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    [IsFiniteMeasure μ] {X : Ω → A} (hX : Measurable X) (F : A → ℝ) :
    Integrable (fun ω => F (X ω)) μ := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun a => ‖F a‖).bddAbove
  exact (integrable_const C).mono' ((Measurable.of_discrete (f := F)).comp hX).aestronglyMeasurable
    (.of_forall fun ω => hC ⟨X ω,rfl⟩)

theorem indicator_int {E : Set Ω} (hE : MeasurableSet E) :
    (∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂μ) = (μ E).toReal := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem bool_int {Y : Ω → Bool} (hY : Measurable Y) :
    (∫ ω, if Y ω = true then (1 : ℝ) else 0 ∂μ) = (μ {ω | Y ω = true}).toReal := by
  have hm : MeasurableSet {ω | Y ω = true} := hY (measurableSet_singleton true)
  rw [← indicator_int hm]
  congr 1
  funext ω
  simp [Set.indicator]

theorem coupling_prob [IsProbabilityMeasure μ] {D E : ℕ → Ω → Bool}
    (hD : ∀ n, Measurable (D n)) (hE : ∀ n, Measurable (E n))
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, D n ω = E n ω) :
    Tendsto (fun n => (μ {ω | D n ω = true}).toReal - (μ {ω | E n ω = true}).toReal) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) : ℝ := (if D n ω = true then 1 else 0) - (if E n ω = true then 1 else 0)
  let f (b : Bool) : ℝ := if b = true then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  have hF (n : ℕ) : Measurable (F n) := (hf.comp (hD n)).sub (hf.comp (hE n))
  have hF' (n : ℕ) : (∫ ω, F n ω ∂μ) = (μ {ω | D n ω = true}).toReal - (μ {ω | E n ω = true}).toReal := by
    unfold F
    rw [integral_sub (finite_comp_int (μ := μ) (hD n) f) (finite_comp_int (μ := μ) (hE n) f), bool_int (hD n), bool_int (hE n)]
  simp_rw [← hF']
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
    (fun _ => (1 : ℝ)) (fun n => (hF n).aestronglyMeasurable) (integrable_const 1)
    (fun n => .of_forall fun ω => by unfold F; split_ifs <;> norm_num)
    (by filter_upwards [hae] with ω hω
        exact tendsto_const_nhds.congr' (hω.mono fun n hn => by simp [F, hn]))

variable [MeasurableSpace A]

theorem win_meas {X : ℕ → Ω → A} (hm : ∀ n, Measurable (X n)) (k m : ℕ) :
    Measurable (window X k m) := measurable_pi_lambda _ fun i => hm (k+i)

theorem win_map {X : ℕ → Ω → A} {ν : Measure A}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    (k m : ℕ) : Measure.map (window X k m) μ = Measure.pi (fun _ : Fin m => ν) := by
  have hi' : Function.Injective (fun i : Fin m => k + (i : ℕ)) := fun a b h => Fin.ext (Nat.add_left_cancel h)
  have hip : iIndepFun (fun i : Fin m => X (k+i)) μ := hi.precomp hi'
  have h := iIndepFun.map_fun_eq_pi_map (fun i : Fin m => (hm (k+i)).aemeasurable) hip
  simpa only [window, hd] using h

theorem win_indep {X : ℕ → Ω → A} (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    {k l m n : ℕ} (h : k + m ≤ l ∨ l + n ≤ k) : IndepFun (window X k m) (window X l n) μ := by
  let U : Finset ℕ := Finset.Ico k (k+m)
  let W : Finset ℕ := Finset.Ico l (l+n)
  have hd : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro i hu hw
    simp only [U, W, Finset.mem_Ico] at hu hw
    omega
  let u (i : Fin m) : U := ⟨k+i, by simp [U, Finset.mem_Ico, i.isLt]⟩
  let w (i : Fin n) : W := ⟨l+i, by simp [W, Finset.mem_Ico, i.isLt]⟩
  exact (hi.indepFun_finset U W hd hm).comp
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (u i)))
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (w i)))

variable [Finite A] [MeasurableSingletonClass A]

theorem win_sll [IsProbabilityMeasure μ] {X : ℕ → Ω → A} {ν : Measure A}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    {m : ℕ} (F : (Fin m → A) → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, F (window X (i*m) m ω)) / (n : ℝ))
      atTop (𝓝 (∫ ω, F (window X 0 m ω) ∂μ)) := by
  have hF : Measurable F := Measurable.of_discrete
  have hY (i : ℕ) : Measurable (fun ω => F (window X (i*m) m ω)) := hF.comp (win_meas hm _ _)
  have h := strong_law_ae_real (μ := μ) (fun i ω => F (window X (i*m) m ω))
    (finite_comp_int (win_meas hm (0*m) m) F) (by
      intro i j hij
      have hh : i*m + m ≤ j*m ∨ j*m + m ≤ i*m := by
        rcases lt_or_gt_of_ne hij with h | h
        · left
          simpa [Nat.add_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
        · right
          simpa [Nat.add_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      exact (win_indep hm hi hh).comp hF hF) (by
      intro i
      refine ⟨(hY i).aemeasurable,(hY 0).aemeasurable,?_⟩
      change Measure.map (F ∘ window X (i*m) m) μ = Measure.map (F ∘ window X (0*m) m) μ
      simp only [← Measure.map_map hF (win_meas hm _ _), win_map hm hi hd])
  simpa only [zero_mul] using h

theorem reset_ae [Nonempty A] [IsProbabilityMeasure μ] {X : ℕ → Ω → A} {ν : Measure A}
    (f : S → A → S) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hd : ∀ n, Measure.map (X n) μ = ν) {m : ℕ} (w : Fin m → A) (a : S)
    (hw : ∀ s, run f (fromWord w) s m = a) (hp : 0 < μ (window X 0 m ⁻¹' {w})) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k := by
  classical
  let F : (Fin m → A) → ℝ := ({w} : Set (Fin m → A)).indicator (fun _ => 1)
  have hpos : 0 < (∫ ω, F (window X 0 m ω) ∂μ) := by
    change 0 < ∫ ω, (window X 0 m ⁻¹' {w}).indicator (fun _ => (1 : ℝ)) ω ∂μ
    rw [indicator_int (win_meas hm 0 m (measurableSet_singleton w))]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  filter_upwards [win_sll hm hi hd F] with ω hω
  have he : ∃ i : ℕ, window X (i*m) m ω = w := by
    by_contra! he
    have hz (i : ℕ) : F (window X (i*m) m ω) = 0 := by simp [F, he i]
    simp only [hz, Finset.sum_const_zero, zero_div] at hω
    exact hpos.ne' (tendsto_nhds_unique hω tendsto_const_nhds)
  obtain ⟨j,hj⟩ := he
  refine ⟨j*m+m, fun s t => ?_⟩
  have hr (z : S) : run f (fun i => X i ω) z (j*m+m) = a := by
    rw [run_shift, ← hw (run f (fun i => X i ω) z (j*m))]
    apply run_dep
    intro i hi'
    rw [← hj, fromWord_window X (j*m) m ω i hi']
  rw [hr, hr]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

theorem split_prob {D : Ω → S} {Y : Ω → A} (hD : Measurable D) (hY : Measurable Y)
    (hi : IndepFun D Y μ) (f : S → A → B) (T : Set B) :
    μ {ω | f (D ω) (Y ω) ∈ T} = ∑ s, μ {ω | D ω = s} * μ {ω | f s (Y ω) ∈ T} := by
  classical
  let U (s : S) : Set Ω := D ⁻¹' {s} ∩ Y ⁻¹' (f s ⁻¹' T)
  have hU : {ω | f (D ω) (Y ω) ∈ T} = ⋃ s, U s := by
    ext ω
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨D ω,rfl,h⟩, by rintro ⟨s,rfl,h⟩; exact h⟩
  have hsm (s : S) : MeasurableSet (f s ⁻¹' T) := (f s ⁻¹' T).to_countable.measurableSet
  rw [hU, measure_iUnion]
  · simp only [tsum_fintype]
    exact Finset.sum_congr rfl fun s _ => hi.measure_inter_preimage_eq_mul {s} (f s ⁻¹' T)
      (measurableSet_singleton s) (hsm s)
  · intro s t hst
    change Disjoint (U s) (U t)
    rw [Set.disjoint_left]
    intro ω hs ht
    exact hst (hs.1.symm.trans ht.1)
  · intro s
    exact (hD (measurableSet_singleton s)).inter (hY (hsm s))

noncomputable def iterate (P : S → PMF S) (π : PMF S) : ℕ → PMF S
  | 0 => π
  | n+1 => (iterate P π n).bind P

theorem iterate_bind (P : S → PMF S) (π : PMF S) (n : ℕ) :
    π.bind (fun s => iterate P (PMF.pure s) n) = iterate P π n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp only [iterate, ← PMF.bind_bind, ih]

theorem iterate_stationary (P : S → PMF S) {π : PMF S} (hπ : π.bind P = π) (n : ℕ) :
    iterate P π n = π := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih, hπ]

theorem marginals [Nonempty A] [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (f : S → A → S) (b : S → A → Bool) (P : S → PMF S) (R : S → PMF Bool)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hP : ∀ n s t, μ {ω | f s (X n ω) = t} = P s t)
    (hR : ∀ n s, μ {ω | b s (X n ω) = true} = R s true) (s : S) :
    (∀ n, Measurable (fun ω => b (run f (fun i => X i ω) s n) (X n ω))) ∧
    ∀ n, μ {ω | b (run f (fun i => X i ω) s n) (X n ω) = true} =
      ((iterate P (PMF.pure s) n).bind R) true := by
  classical
  let D (n : ℕ) (ω : Ω) := run f (fun i => X i ω) s n
  have hde (n : ℕ) : D n = (fun w : Fin n → A => run f (fromWord w) s n) ∘ window X 0 n := by
    funext ω
    apply run_dep
    intro i hi'
    rw [fromWord_window X 0 n ω i hi', zero_add]
  have hd (n : ℕ) : Measurable (D n) := by
    rw [hde n]
    exact Measurable.of_discrete.comp (win_meas hm _ _)
  have hI (n : ℕ) : IndepFun (D n) (X n) μ := by
    rw [hde n]
    exact (win_indep hm hi (k := 0) (l := n) (m := n) (n := 1) (Or.inl (by omega))).comp
      Measurable.of_discrete (measurable_pi_apply (0 : Fin 1))
  have hstates (n : ℕ) (t : S) : μ {ω | D n ω = t} = iterate P (PMF.pure s) n t := by
    induction n generalizing t with
    | zero =>
      by_cases h : t = s
      · subst t; simp [D, run, iterate, PMF.pure_apply]
      · simp [D, run, iterate, PMF.pure_apply, h, Ne.symm h]
    | succ n ih =>
      change μ {ω | f (D n ω) (X n ω) = t} = _
      have he := split_prob (hd n) (hm n) (hI n) f {t}
      simp only [Set.mem_singleton_iff, ih, hP] at he
      rw [he, iterate, PMF.bind_apply, tsum_fintype]
  constructor
  · intro n
    exact (Measurable.of_discrete (f := fun sa : S × A => b sa.1 sa.2)).comp ((hd n).prodMk (hm n))
  · intro n
    change μ {ω | b (D n ω) (X n ω) = true} = _
    have he := split_prob (hd n) (hm n) (hI n) b {true}
    simp only [Set.mem_singleton_iff, hstates, hR] at he
    rw [he, PMF.bind_apply, tsum_fintype]

theorem mean_limit {D : S → ℕ → Ω → Bool} {P : S → PMF S} {R : S → PMF Bool}
    {π : PMF S} (hπ : π.bind P = π)
    (hM : ∀ s n, μ {ω | D s n ω = true} = ((iterate P (PMF.pure s) n).bind R) true)
    (hC : ∀ s t, Tendsto (fun n => (μ {ω | D s n ω = true}).toReal - (μ {ω | D t n ω = true}).toReal) atTop (𝓝 0))
    (s : S) : Tendsto (fun n => (μ {ω | D s n ω = true}).toReal) atTop
      (𝓝 (∑ t, (π t).toReal * (R t true).toReal)) := by
  classical
  let p (t : S) (n : ℕ) := (μ {ω | D t n ω = true}).toReal
  have hw : ∑ t, (π t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ => π.apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal π.tsum_coe
  have hmix (n : ℕ) : ∑ t, (π t).toReal * p t n = ∑ t, (π t).toReal * (R t true).toReal := by
    simp only [p, hM, ← ENNReal.toReal_mul]
    rw [← ENNReal.toReal_sum (fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) (PMF.apply_ne_top _ _)),
      ← ENNReal.toReal_sum (fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) ((R t).apply_ne_top _))]
    have he : (π.bind (fun s => (iterate P (PMF.pure s) n).bind R)) true = (π.bind R) true := by
      rw [← PMF.bind_bind, iterate_bind, iterate_stationary P hπ]
    simpa only [PMF.bind_apply, tsum_fintype] using congrArg ENNReal.toReal he
  have ht : Tendsto (fun n => ∑ t, (π t).toReal * (p s n - p t n)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun t _ => (hC s t).const_mul (π t).toReal)
  have hh (n : ℕ) : (∑ t, (π t).toReal * (p s n - p t n)) + (∑ t, (π t).toReal * (R t true).toReal) = p s n := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    rw [hmix]
    ring
  simpa only [hh, zero_add] using ht.add_const (∑ t, (π t).toReal * (R t true).toReal)
end Probability

theorem stationary_exists {S : Type*} [Fintype S] [Nonempty S] (P : S → PMF S) : ∃ π : PMF S, π.bind P = π := by
  classical
  let p (n : ℕ) := iterate P (PMF.pure (Classical.choice inferInstance)) n
  let f (n : ℕ) (s : S) : ℝ := (p n s).toReal
  have hsum (n : ℕ) : ∑ s, f n s = 1 := by
    rw [show (∑ s, f n s) = (∑ s, p n s).toReal from
      (ENNReal.toReal_sum (fun s _ => (p n).apply_ne_top s)).symm]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (p n).tsum_coe
  have hf (n : ℕ) (s : S) : f n s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (p n).coe_le_one s)⟩
  have hrec (n : ℕ) (s : S) : f (n+1) s = ∑ t, f n t * (P t s).toReal := by
    change ((p n).bind P s).toReal = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp [f, ENNReal.toReal_mul]
    · exact fun t _ => ENNReal.mul_ne_top ((p n).apply_ne_top t) ((P t).apply_ne_top s)
  let a (n : ℕ) (s : S) := (∑ k ∈ Finset.range (n+1), f k s) / ((n+1 : ℕ) : ℝ)
  have ha (n : ℕ) (s : S) : a n s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (hf k s).1) (by positivity), ?_⟩
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using (Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ => (hf k s).2))
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : S => isCompact_Icc (α := ℝ) (a := 0) (b := 1)).tendsto_subseq (x := a)
    (fun n => Set.mem_univ_pi.mpr (ha n))
  have hvn (s : S) : 0 ≤ v s := (Set.mem_univ_pi.mp hv s).1
  have hc (s : S) : Tendsto (fun n => a (φ n) s) atTop (𝓝 (v s)) := tendsto_pi_nhds.mp hlim s
  have hvsum : ∑ s, v s = 1 := by
    have hh (n : ℕ) : ∑ s, a n s = (1 : ℝ) := by
      simp only [a, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp [hsum, show (↑n + 1 : ℝ) ≠ 0 by positivity]
    have ht := tendsto_finsetSum Finset.univ (fun s _ => hc s)
    simp only [hh] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hstat (s : S) : ∑ t, v t * (P t s).toReal = v s := by
    have he (n : ℕ) : (∑ t, a n t * (P t s).toReal) - a n s =
        (f (n+1) s - f 0 s) / ((n+1 : ℕ) : ℝ) := by
      simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, ← sub_div]
      rw [Finset.sum_comm]
      simp only [← hrec]
      rw [Finset.sum_range_succ (f := fun k => f (k+1) s), Finset.sum_range_succ' (f := fun k => f k s)]
      ring
    have hl : Tendsto (fun n => (∑ t, a (φ n) t * (P t s).toReal) - a (φ n) s) atTop
        (𝓝 ((∑ t, v t * (P t s).toReal) - v s)) :=
      (tendsto_finsetSum _ (fun t _ => (hc t).mul_const _)).sub (hc s)
    have hz : Tendsto (fun n => (f (n+1) s - f 0 s) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (strictMono_nat_of_lt_succ (by omega : ∀ n : ℕ, n+1 < n+1+1)).tendsto_atTop)
      apply squeeze_zero_norm (fun n => ?_) hi
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ)), div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hf (n+1) s).1,(hf 0 s).2], by linarith [(hf (n+1) s).2,(hf 0 s).1]⟩ : |f (n+1) s - f 0 s| ≤ 1) (by positivity : 0 ≤ (((n+1 : ℕ) : ℝ))⁻¹)
    exact sub_eq_zero.mp (tendsto_nhds_unique hl (by simpa only [Function.comp_def, he] using hz.comp hφ.tendsto_atTop))
  let π := PMF.ofFintype (fun s => ENNReal.ofReal (v s)) (by rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hvn s), hvsum, ENNReal.ofReal_one])
  refine ⟨π, PMF.ext fun s => ?_⟩
  have hp (s : S) : (π s).toReal = v s := ENNReal.toReal_ofReal (hvn s)
  apply (ENNReal.toReal_eq_toReal_iff' ((π.bind P).apply_ne_top s) (π.apply_ne_top s)).mp
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simpa only [ENNReal.toReal_mul, hp] using hstat s
  · exact fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) ((P t).apply_ne_top s)

section Blocks
variable {S A Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype S] [Nonempty A]

theorem block_error_ae {X : ℕ → Ω → A} (f : S → A → S) (g : S → A → ℝ) (s : S)
    (hae : ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k) :
    ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ t : S, |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)|)
      atTop (𝓝 0) := by
  filter_upwards [hae] with ω hω
  obtain ⟨k,hk⟩ := hω
  have hterm (t : S) : Tendsto (fun m => |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)|) atTop (𝓝 0) := by
    have he : (fun m => wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)) =ᶠ[atTop]
        (fun m => (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop k] with m hm
      simp only [wordAvg_eq, zero_add, ← sub_div]
      congr 1
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [score_shift, score_shift, hk t s]
      ring
    have hx : Tendsto (fun m : ℕ => (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k)
    simpa using (hx.congr' he.symm).abs
  simpa using tendsto_finsetSum Finset.univ (fun t _ => hterm t)

theorem block_approx {X : ℕ → Ω → A} (f : S → A → S) (g : S → A → ℝ) (s : S)
    (m k : ℕ) (ω : Ω) :
    |score f g (fun i => X i ω) s (k*m) / (m : ℝ) - ∑ i ∈ Finset.range k, wordAvg f g s (window X (i*m) m ω)| ≤
      ∑ i ∈ Finset.range k, ∑ t : S, |wordAvg f g t (window X (i*m) m ω) - wordAvg f g s (window X (i*m) m ω)| := by
  classical
  have he : score f g (fun i => X i ω) s (k*m) / (m : ℝ) =
      ∑ i ∈ Finset.range k, wordAvg f g (run f (fun j => X j ω) s (i*m)) (window X (i*m) m ω) := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [Nat.succ_mul, score_shift, add_div, ih, Finset.sum_range_succ, wordAvg_eq]
  rw [he, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun t => |wordAvg f g t (window X (i*m) m ω) - wordAvg f g s (window X (i*m) m ω)|)
    (fun t _ => abs_nonneg _) (Finset.mem_univ (run f (fun j => X j ω) s (i*m)))

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ]

theorem as_limit {X : ℕ → Ω → A} {ν : Measure A} (f : S → A → S) (g : S → A → ℝ)
    (h : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1) (s : S) (C : ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    (hae : ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k)
    (hint : ∀ n, Integrable (fun ω => g (run f (fun i => X i ω) s n) (X n ω)) μ)
    (hmean : Tendsto (fun n => ∫ ω, g (run f (fun i => X i ω) s n) (X n ω) ∂μ) atTop (𝓝 C)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => score f g (fun i => X i ω) s n / (n : ℝ)) atTop (𝓝 C) := by
  classical
  let W (m : ℕ) (w : Fin m → A) := wordAvg f g s w
  let E (m : ℕ) (w : Fin m → A) := ∑ t : S, |wordAvg f g t w - W m w|
  have he : Tendsto (fun m => ∫ ω, E m (window X 0 m ω) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (F := fun m ω => E m (window X 0 m ω)) (fun _ => (Fintype.card S : ℝ))
      (fun m => (Measurable.of_discrete (f := E m) |>.comp (win_meas hm 0 m)).aestronglyMeasurable) (integrable_const _)
      (fun m => .of_forall fun ω => by
        change ‖∑ t, |wordAvg f g t (window X 0 m ω) - W m (window X 0 m ω)|‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun t _ => abs_nonneg _)]
        have hb (t : S) : |wordAvg f g t (window X 0 m ω) - W m (window X 0 m ω)| ≤ (1 : ℝ) := by
          change |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)| ≤ 1
          have ht := wordAvg_bound f g h t (window X 0 m ω)
          have hs := wordAvg_bound f g h s (window X 0 m ω)
          exact abs_le.mpr ⟨by linarith [ht.1,hs.2], by linarith [ht.2,hs.1]⟩
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun t _ => hb t)) (block_error_ae f g s hae)
  have hw : Tendsto (fun m => ∫ ω, W m (window X 0 m ω) ∂μ) atTop (𝓝 C) := by
    have hh (m : ℕ) : (∫ ω, W m (window X 0 m ω) ∂μ) =
        (↑m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ∫ ω, g (run f (fun i => X i ω) s i) (X i ω) ∂μ := by
      simp only [W, wordAvg_eq, zero_add, score, div_eq_inv_mul, integral_const_mul]
      rw [integral_finsetSum _ (fun i _ => hint i)]
    simpa only [hh] using hmean.cesaro
  have hAll : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, W m (window X (i*m) m ω)) / (n : ℝ))
        atTop (𝓝 (∫ ω, W m (window X 0 m ω) ∂μ)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, E m (window X (i*m) m ω)) / (n : ℝ))
        atTop (𝓝 (∫ ω, E m (window X 0 m ω) ∂μ)) := by
    rw [ae_all_iff]
    intro m
    exact (win_sll hm hi hd (W m)).and (win_sll hm hi hd (E m))
  filter_upwards [hAll] with ω hω
  apply interpolate (fun n => g (run f (fun i => X i ω) s n) (X n ω)) (fun n => h _ _) C
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  have hw' := (Metric.tendsto_nhds.mp hw) _ hε'
  have he' := (Metric.tendsto_nhds.mp he) _ hε'
  obtain ⟨m,hm',hW,hE⟩ := (show ∀ᶠ m : ℕ in atTop, m ≥ 1 ∧ _ ∧ _ from (eventually_ge_atTop 1).and (hw'.and he')).exists
  refine ⟨m,hm',?_⟩
  have H := hω m
  filter_upwards [Metric.tendsto_nhds.mp H.1 _ hε', Metric.tendsto_nhds.mp H.2 _ hε', eventually_ge_atTop 1] with k hA hB hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let U := (∑ i ∈ Finset.range k, W m (window X (i*m) m ω)) / (k : ℝ)
  let D := (∑ i ∈ Finset.range k, E m (window X (i*m) m ω)) / (k : ℝ)
  let Z := score f g (fun i => X i ω) s (k*m) / ((k*m : ℕ) : ℝ)
  change |Z-C| < ε
  have hZ : |Z-U| ≤ D := by
    have hh := div_le_div_of_nonneg_right (block_approx (X := X) f g s m k ω) hk0.le
    rw [← abs_of_pos hk0, ← abs_div] at hh
    rw [sub_div, div_div, mul_comm (m : ℝ)] at hh
    simpa only [Z, U, D, E, W, Nat.cast_mul, abs_of_pos hk0] using hh
  have habs := abs_sub_le Z U C
  have htri := abs_sub_le U (∫ ω, W m (window X 0 m ω) ∂μ) C
  rw [Real.dist_eq] at hW hE hA hB
  simp only [sub_zero] at hE
  change |U - (∫ ω, W m (window X 0 m ω) ∂μ)| < ε/4 at hA
  change |D - (∫ ω, E m (window X 0 m ω) ∂μ)| < ε/4 at hB
  have h1 := le_abs_self (D - ∫ ω, E m (window X 0 m ω) ∂μ)
  have h2 := le_abs_self (∫ ω, E m (window X 0 m ω) ∂μ)
  linarith
end Blocks
end TapeProof

open OMA.S_mo_322484

namespace OrientationProof
variable {V : Type*} {G : SimpleGraph V}

theorem ext {d e : Orientation G} (h : ∀ u v, d.val.Adj u v ↔ e.val.Adj u v) : d = e := by
  refine Subtype.ext ?_
  have he : d.val.Adj = e.val.Adj := funext fun u => funext fun v => propext (h u v)
  cases d with
  | mk d hd =>
    cases e with
    | mk e h' =>
      cases d
      cases e
      cases he
      rfl

instance [Finite V] : Finite (Orientation G) :=
  Finite.of_injective (fun d : Orientation G => fun uv : V × V => d.val.Adj uv.1 uv.2)
    (fun _ _ h => ext fun u v => Iff.of_eq (congrFun h (u,v)))

noncomputable def base (G : SimpleGraph V) : Orientation G := by
  classical
  letI : LinearOrder V := Classical.choose (exists_wellFoundedLT V)
  exact ⟨⟨fun u v => G.Adj u v ∧ u < v⟩, fun u v => by
    constructor
    · constructor
      · intro h
        rcases lt_or_gt_of_ne h.ne with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h.symm, hlt⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1.symm
    · exact fun h => lt_asymm h.1.2 h.2.2⟩

instance : Nonempty (Orientation G) := ⟨base G⟩

theorem static [Fintype V] (G : SimpleGraph V) :
    (({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard : ℝ) /
        (Nat.card (Orientation G × (V × V)) : ℝ) =
      (∑' d : Orientation G, reachRate d) / (Nat.card (Orientation G) : ℝ) := by
  classical
  let := Fintype.ofFinite (Orientation G)
  let E : Orientation G → Set (V × V) := fun d => {ab | ∃ p, IsDirectedPath d ab p}
  let e : {x : Orientation G × (V × V) // x.2 ∈ E x.1} ≃ (Σ d : Orientation G, E d) :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨(x.1,x.2.1),x.2.2⟩,
      fun ⟨⟨_,_⟩,_⟩ => rfl, fun ⟨_,⟨_,_⟩⟩ => rfl⟩
  have h : ({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard =
      ∑ d : Orientation G, (E d).ncard := by
    change Nat.card {x : Orientation G × (V × V) // x.2 ∈ E x.1} = _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Set.fintypeCard_eq_ncard]
  rw [h, Nat.card_prod, Nat.card_eq_fintype_card (α := V × V), tsum_fintype]
  simp only [Nat.cast_sum, Nat.cast_mul, reachRate, ← Finset.sum_div]
  ring

theorem diagonal {d : Orientation G} (v : V) : IsDirectedPath d (v,v) [v] := by
  simp [IsDirectedPath]

theorem diag_unique {d : Orientation G} {v : V} {p : List V}
    (h : IsDirectedPath d (v,v) p) : p = [v] := by
  cases p with
  | nil => simp [IsDirectedPath] at h
  | cons x xs =>
    have hx : x = v := by simpa using h.1
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      exfalso
      have he : (y :: ys).getLast? = some v := by simpa using h.2.1
      rcases List.getLast?_eq_some_iff.mp he with ⟨l,hl⟩
      exact (List.nodup_cons.mp h.2.2.1).1 (by rw [hl]; simp)

theorem reverse_single (d : Orientation G) (v : V) : reversePath d [v] = d := by
  apply ext
  intro u w
  simp [reversePath]

theorem reverse_pair (d : Orientation G) (a b u v : V) :
    (reversePath d [a,b]).val.Adj u v ↔
    @ite Prop ((u = a ∧ v = b) ∨ (v = a ∧ u = b)) (Classical.propDecidable _)
      (d.val.Adj v u) (d.val.Adj u v) := by
  classical
  simp [reversePath, Prod.mk.injEq]

noncomputable def fixPair (e : Orientation G) (ab : V × V) (d : Orientation G) : Orientation G := by
  classical
  exact if d.val.Adj ab.1 ab.2 ↔ e.val.Adj ab.1 ab.2 then d else reversePath d [ab.1,ab.2]

theorem fix_spec (e d : Orientation G) (ab : V × V) :
    ((fixPair e ab d).val.Adj ab.1 ab.2 ↔ e.val.Adj ab.1 ab.2) ∧
    ∀ u v, (d.val.Adj u v ↔ e.val.Adj u v) → ((fixPair e ab d).val.Adj u v ↔ e.val.Adj u v) := by
  classical
  rcases ab with ⟨a,b⟩
  by_cases h : d.val.Adj a b ↔ e.val.Adj a b
  · simp only [fixPair, h, if_true]
    exact ⟨trivial,fun _ _ h => h⟩
  have hd := d.property a b
  have he := e.property a b
  have hrev : d.val.Adj b a ↔ e.val.Adj a b := by tauto
  have hrev' : d.val.Adj a b ↔ e.val.Adj b a := by tauto
  simp only [fixPair, h, if_false]
  refine ⟨by simpa [reverse_pair] using hrev, ?_⟩
  intro u v huv
  rw [reverse_pair]
  split_ifs with hu
  · rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hrev
    · exact hrev'
  · exact huv

theorem fix_fold (e : Orientation G) (l : List (V × V)) (u v : V) (d : Orientation G)
    (h : (u,v) ∈ l ∨ (d.val.Adj u v ↔ e.val.Adj u v)) :
    (l.foldl (fun s ab => fixPair e ab s) d).val.Adj u v ↔ e.val.Adj u v := by
  induction l generalizing d with
  | nil => simpa using h
  | cons ab l ih =>
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (fix_spec e d (u,v)).1
      · exact Or.inl h
    · exact Or.inr ((fix_spec e d ab).2 u v h)

variable [Fintype V] [Nonempty V]

theorem step_pos (q : PathRule G) {d : Orientation G}
    {ab : V × V} {p : List V} (h : 0 < q d ab (some p)) :
    0 < step q d (reversePath d p, true) := by
  classical
  rw [step, PMF.bind_apply]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum ab)
  apply ENNReal.mul_pos
  · rw [PMF.uniformOfFintype_apply]
    exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
  · apply ne_of_gt
    rw [PMF.map_apply]
    apply lt_of_lt_of_le _ (ENNReal.le_tsum (some p))
    simpa using h

theorem self_pos (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) : 0 < step q d (d,true) := by
  let v : V := Classical.choice inferInstance
  have h : q d (v,v) (some [v]) ≠ 0 := by
    obtain ⟨p,hp⟩ := (q d (v,v)).support_nonempty
    change q d (v,v) p ≠ 0 at hp
    have hp' := hq.1 d (v,v) p hp
    cases p with
    | none => exact (hp' ⟨[v],diagonal v⟩).elim
    | some l =>
      have hl := diag_unique hp'
      subst l
      exact hp
  simpa only [reverse_single] using step_pos q (pos_iff_ne_zero.mpr h)

theorem fix_pos (q : PathRule G) (hq : IsPathRule q)
    (e d : Orientation G) (ab : V × V) : 0 < step q d (fixPair e ab d,true) := by
  classical
  rcases ab with ⟨a,b⟩
  by_cases h : d.val.Adj a b ↔ e.val.Adj a b
  · simpa [fixPair, h] using self_pos q hq d
  simp only [fixPair, h, if_false]
  have hd := d.property a b
  have he := e.property a b
  have hab : d.val.Adj a b ∨ d.val.Adj b a := by tauto
  rcases hab with hab | hba
  · exact step_pos q (hq.2 d a b hab)
  · have hr : reversePath d [a,b] = reversePath d [b,a] := by
      apply ext
      intro u v
      simp only [reverse_pair]
      have hh : (u = a ∧ v = b) ∨ (v = a ∧ u = b) ↔
          (u = b ∧ v = a) ∨ (v = b ∧ u = a) := by tauto
      rw [propext hh]
    rw [hr]
    exact step_pos q (hq.2 d b a hba)

theorem bool_map (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) (ab : V × V) :
    ((q d ab).map Option.isSome) true = @ite ℝ≥0∞ (∃ p, IsDirectedPath d ab p) (Classical.propDecidable _) 1 0 := by
  classical
  rw [PMF.map_apply]
  split_ifs with h
  · have hn : q d ab none = 0 := by
      by_contra hn
      exact hq.1 d ab none hn h
    calc
      _ = ∑' p, q d ab p := tsum_congr fun p => by cases p <;> simp [hn]
      _ = 1 := (q d ab).tsum_coe
  · apply ENNReal.tsum_eq_zero.mpr
    intro p
    cases p with
    | none => simp
    | some l =>
      have hl : q d ab (some l) = 0 := by
        by_contra hl
        exact h ⟨l, hq.1 d ab (some l) hl⟩
      simp [hl]

theorem step_reward (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) :
    (((step q d).map Prod.snd) true).toReal = reachRate d := by
  classical
  unfold step
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hh (ab : V × V) :
      PMF.map Prod.snd ((q d ab).map (fun | none => (d, false) | some p => (reversePath d p, true))) =
        (q d ab).map Option.isSome := by
    rw [PMF.map_comp]
    congr 1
    funext p
    cases p <;> rfl
  have hs : (∑ ab : V × V, (PMF.uniformOfFintype (V × V)) ab *
        (PMF.map Prod.snd (PMF.map (fun | none => (d, false) | some p => (reversePath d p, true)) (q d ab))) true) =
      ∑ ab : V × V, if ∃ p, IsDirectedPath d ab p then (↑(Fintype.card (V × V)) : ℝ≥0∞)⁻¹ else 0 := by
    apply Finset.sum_congr rfl
    intro ab _
    rw [hh, bool_map q hq, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  erw [hs]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, reachRate, div_eq_mul_inv]
  congr 2
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext ab
  simp

instance : MeasurableSpace (Orientation G) := ⊤
instance : MeasurableSingletonClass (Orientation G) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Orientation G × Bool) := ⊤
instance : MeasurableSingletonClass (Orientation G × Bool) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Tape G) := tapeSpace G

abbrev Atom (G : SimpleGraph V) := Orientation G → Orientation G × Bool
abbrev samples (n : ℕ) (ω : Tape G) : Atom G := fun d => ω (n,d)

instance : Nonempty (Atom G) := ⟨fun d => (d,true)⟩
instance (q : PathRule G) : IsProbabilityMeasure (tapeLaw q) := by unfold tapeLaw; infer_instance

theorem samples_meas (n : ℕ) : Measurable (samples (G := G) n) :=
  measurable_pi_lambda _ fun d => measurable_pi_apply (n,d)

abbrev next (s : Orientation G) (a : Atom G) : Orientation G := (a s).1
abbrev good (s : Orientation G) (a : Atom G) : Bool := (a s).2

theorem state_run (s : Orientation G) (ω : Tape G) (n : ℕ) :
    TapeProof.run next (fun i => samples i ω) s n = state s ω n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [TapeProof.run, state, ih]

variable [Fintype (Orientation G)]

noncomputable def atomLaw (q : PathRule G) : Measure (Atom G) := Measure.pi (fun d => (step q d).toMeasure)
instance (q : PathRule G) : IsProbabilityMeasure (atomLaw q) := by unfold atomLaw; infer_instance

theorem samples_law (q : PathRule G) :
    Measure.map (fun ω : Tape G => fun n => samples n ω) (tapeLaw q) =
      Measure.infinitePi (fun _ : ℕ => atomLaw q) := by
  classical
  have h := Measure.infinitePi_map_curry (fun (_ : ℕ) (d : Orientation G) => (step q d).toMeasure)
  rw [MeasurableEquiv.coe_curry] at h
  change Measure.map (Function.curry : Tape G → ℕ → Atom G) (tapeLaw q) = _
  unfold tapeLaw atomLaw
  convert h using 2 <;> simp only [Measure.infinitePi_eq_pi]

theorem samples_iid (q : PathRule G) :
    iIndepFun (samples (G := G)) (tapeLaw q) ∧
      ∀ n, Measure.map (samples n) (tapeLaw q) = atomLaw q := by
  have hD (n : ℕ) : Measure.map (samples n) (tapeLaw q) = atomLaw q := by
    have hmeas : Measurable (fun ω : Tape G => fun n => samples n ω) :=
      measurable_pi_lambda _ samples_meas
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => atomLaw q) n
    rwa [← samples_law q, Measure.map_map (measurable_pi_apply n) hmeas] at h
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map samples_meas).mpr ?_, hD⟩
  simp only [hD, samples_law]

theorem sample_eval (q : PathRule G) (n : ℕ) (s : Orientation G) :
    Measure.map (fun ω => samples n ω s) (tapeLaw q) = (step q s).toMeasure := by
  change Measure.map (Function.eval s ∘ samples n) (tapeLaw q) = _
  rw [← Measure.map_map (measurable_pi_apply s) (samples_meas n), (samples_iid q).2 n]
  exact (measurePreserving_eval (fun d => (step q d).toMeasure) s).map_eq

theorem one_marginal (q : PathRule G) {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    (f : Orientation G × Bool → B) (n : ℕ) (s : Orientation G) (b : B) :
    tapeLaw q {ω | f (samples n ω s) = b} = ((step q s).map f) b := by
  have hf : Measurable f := Measurable.of_discrete
  have he : Measurable (fun ω : Tape G => samples n ω s) := measurable_pi_apply (n,s)
  have h := congrArg (fun μ : Measure B => μ {b}) (PMF.toMeasure_map f (step q s) hf)
  change Measure.map f (step q s).toMeasure {b} = ((step q s).map f).toMeasure {b} at h
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), ← sample_eval q n s, Measure.map_map hf he,
    Measure.map_apply (hf.comp he) (measurableSet_singleton b)] at h
  exact h

theorem state_map (k : PMF (Orientation G × Bool)) (e : Orientation G) :
    (k.map Prod.fst) e = k (e,false) + k (e,true) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← eq_comm (b := e)]
  simp [add_comm]

theorem tapes_merge (q : PathRule G) (hq : IsPathRule q) :
    ∀ᵐ ω ∂(tapeLaw q), ∃ k : ℕ, ∀ s t : Orientation G,
      TapeProof.run next (fun i => samples i ω) s k = TapeProof.run next (fun i => samples i ω) t k := by
  classical
  let e := base G
  let l := (Finset.univ : Finset (V × V)).toList
  let a (ab : V × V) : Atom G := fun d => (fixPair e ab d,true)
  let w : Fin l.length → Atom G := fun i => a (l.get i)
  have hRun (d : Orientation G) : TapeProof.run next (TapeProof.fromWord w) d l.length = e := by
    rw [TapeProof.run_list next a _ d l (fun i => dif_pos i.isLt)]
    apply ext
    intro u v
    exact fix_fold e l u v d (Or.inl (by simp [l]))
  apply TapeProof.reset_ae next samples_meas (samples_iid q).1 (samples_iid q).2 w e hRun
  rw [← Measure.map_apply (TapeProof.win_meas samples_meas 0 l.length) (measurableSet_singleton w),
    TapeProof.win_map samples_meas (samples_iid q).1 (samples_iid q).2, Measure.pi_singleton]
  apply pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  unfold atomLaw
  rw [Measure.pi_singleton]
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (fix_pos q hq e d (l.get i)).ne'

set_option maxHeartbeats 1200000 in
theorem dynamic (q : PathRule G) (hq : IsPathRule q) :
    (∃ π : PMF (Orientation G), Stationary q π) ∧
    ∀ π : PMF (Orientation G), Stationary q π → ∀ d : Orientation G,
      let L : ℝ := ∑' e : Orientation G, (π e).toReal * reachRate e
      Tendsto (fun n : ℕ => ((tapeLaw q) {ω | success d ω n = true}).toReal) atTop (𝓝 L) ∧
      (∀ᵐ ω ∂(tapeLaw q), Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, if success d ω i = true then (1 : ℝ) else 0) / (n : ℝ)) atTop (𝓝 L)) := by
  classical
  let P (s : Orientation G) := (step q s).map Prod.fst
  let R (s : Orientation G) := (step q s).map Prod.snd
  have hs (π : PMF (Orientation G)) : Stationary q π ↔ π.bind P = π := by
    unfold Stationary
    constructor
    · intro h
      apply PMF.ext
      intro e
      simp only [PMF.bind_apply, P, state_map]
      exact h e
    · intro h e
      have he := congrArg (fun p : PMF (Orientation G) => p e) h
      simpa only [PMF.bind_apply, P, state_map, transition] using he
  constructor
  · obtain ⟨π,hπ⟩ := TapeProof.stationary_exists P
    exact ⟨π,(hs π).mpr hπ⟩
  intro π hπ d
  dsimp only
  rw [tsum_fintype]
  let C := ∑ e, (π e).toReal * reachRate e
  have hC : ∑ e, (π e).toReal * (R e true).toReal = C := by
    simp only [C, R, step_reward q hq]
  let D (s : Orientation G) (n : ℕ) (ω : Tape G) := good (TapeProof.run next (fun i => samples i ω) s n) (samples n ω)
  have hD (s : Orientation G) := TapeProof.marginals next good P R samples_meas (samples_iid q).1
    (one_marginal q Prod.fst) (fun n s => one_marginal q Prod.snd n s true) s
  have hdEq (s : Orientation G) (n : ℕ) (ω : Tape G) : D s n ω = success s ω n := by
    simp only [D, state_run, success]
  have hae := tapes_merge q hq
  have hlim := TapeProof.mean_limit (D := D) ((hs π).mp hπ) (fun s => (hD s).2)
    (fun s t => TapeProof.coupling_prob (hD s).1 (hD t).1 (by
      filter_upwards [hae] with ω hω
      obtain ⟨k,hk⟩ := hω
      filter_upwards [eventually_ge_atTop k] with n hn
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [D, TapeProof.run_shift, hk s t])) d
  rw [hC] at hlim
  constructor
  · simpa only [hdEq] using hlim
  · let g (s : Orientation G) (a : Atom G) : ℝ := if good s a = true then 1 else 0
    have hg (s : Orientation G) (a : Atom G) : 0 ≤ g s a ∧ g s a ≤ 1 := by unfold g; split_ifs <;> norm_num
    have hInt (n : ℕ) := TapeProof.finite_comp_int (μ := tapeLaw q) ((hD d).1 n) (fun b : Bool => if b = true then (1 : ℝ) else 0)
    have hMean (n : ℕ) : (∫ ω, g (TapeProof.run next (fun i => samples i ω) d n) (samples n ω) ∂(tapeLaw q)) =
        (tapeLaw q {ω | D d n ω = true}).toReal := TapeProof.bool_int ((hD d).1 n)
    have hfreq := TapeProof.as_limit next g hg d C samples_meas (samples_iid q).1 (samples_iid q).2 hae hInt
      (by simpa only [hMean] using hlim)
    filter_upwards [hfreq] with ω hω
    refine hω.congr' (.of_forall fun n => ?_)
    simp only [TapeProof.score, g, state_run, good, samples, success]
    congr 1
end OrientationProof

theorem OMA.solution : type_of% @OMA.S_mo_322484.main := by
  intro V _ _ G
  classical
  let := Fintype.ofFinite (Orientation G)
  exact ⟨OrientationProof.static G, fun q hq => OrientationProof.dynamic q hq⟩
