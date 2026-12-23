import OMAStatements.S_mo_363298
import Mathlib

-- Problem: mo-363298
-- Upstream: https://mathoverflow.net/questions/363298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set ENNReal OMA.S_mo_363298
namespace OMA.Aux_mo_363298
noncomputable section

def D (a t : ℝ) := ENNReal.ofReal (Real.exp (a*t))
def K (k t s : ℝ) := D (-k) |t-s|
def F (k : ℝ) (N : ℝ → ℝ) (A : Set ℝ) (t : ℝ) :=
  ∫⁻ s in A, K k t s * ENNReal.ofReal |N s|

variable {k T M : ℝ}

lemma dm (a : ℝ) : Measurable (D a) := by unfold D; fun_prop

lemma fm {N : ℝ → ℝ} (h : Measurable N) (A : Set ℝ) : Measurable (F k N A) := by
  unfold F
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry K D
  fun_prop

lemma right (hk : 0 < k) (T : ℝ) :
    ∫⁻ s in Ioi T, D (-k) s = ENNReal.ofReal (Real.exp (-k*T)/k) := by
  unfold D
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) T)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos hk), neg_div_neg_eq]

lemma finiteExp (hT : 0 < T) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ t in Ioo 0 T, D a t = ENNReal.ofReal ((Real.exp (a*T)-1)/a) := by
  have hc : Continuous (fun t : ℝ => Real.exp (a*t)) := by fun_prop
  unfold D
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hT.le]
  have hd (x : ℝ) : HasDerivAt (fun y => Real.exp (a*y)/a) (Real.exp (a*x)) x := by
    simpa [ha] using (((hasDerivAt_id' x).const_mul a).exp.div_const a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), mul_zero, Real.exp_zero, sub_div]

lemma kr (hk : 0 < k) {t : ℝ} (ht : t ≤ T) :
    ∫⁻ s in Ioi T, K k t s = D k t * ENNReal.ofReal (Real.exp (-k*T)/k) := by
  rw [← right hk, ← lintegral_const_mul _ (dm _)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [K, D]
  rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans (le_of_lt hs))),
    ← ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

lemma whole (hk : 0 < k) (t : ℝ) :
    ∫⁻ s, K k t s = ENNReal.ofReal (2/k) := by
  have hl : ∫⁻ s in Iic t, D k s = ENNReal.ofReal (Real.exp (k*t)/k) := by
    unfold D
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hk t)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_mul_Iic hk]
  have he : ∫⁻ s in Iic t, K k t s = D (-k) t * ENNReal.ofReal (Real.exp (k*t)/k) := by
    rw [← hl, ← lintegral_const_mul _ (dm _)]
    apply setLIntegral_congr_fun measurableSet_Iic
    intro s hs
    simp only [K, D]
    rw [abs_of_nonneg (sub_nonneg.mpr hs), ← ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := t),
    lintegral_union (A := Iic t) measurableSet_Ioi (disjoint_left.mpr fun x h h' => (not_lt.mpr (show x ≤ t from h)) h'), he, kr hk le_rfl]
  unfold D
  rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
    ← ofReal_add (by positivity) (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

lemma splitF (hT : 0 < T) (N : ℝ → ℝ) (t : ℝ) :
    F k N (Ioi 0) t = F k N (Ioo 0 T) t + F k N (Ioi T) t := by
  unfold F
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi
    (disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma lp (N : ℝ → ℝ) (l t : ℝ) :
    lpMagnitude k l N t = D (-k) t *
      (ENNReal.ofReal |l| + ENNReal.ofReal (1/(2*k)) * F k N (Ioi 0) 0) +
      ENNReal.ofReal (1/(2*k)) * F k N (Ioi 0) t := by
  unfold lpMagnitude F K D
  simp only [ofReal_mul (Real.exp_pos _).le]
  congr 4
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [zero_sub, abs_neg, abs_of_pos (show 0 < s from hs)]

lemma kle (hk : 0 < k) (t s : ℝ) : K k t s ≤ 1 :=
  ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (abs_nonneg _)))

lemma headBound (hk : 0 < k) (N : ℝ → ℝ) (t : ℝ) :
    F k N (Ioo 0 T) t ≤ l1NormReal T N := by
  apply lintegral_mono
  intro s
  exact mul_le_of_le_one_left' (kle hk t s)

lemma headInt (hk : 0 < k) {N : ℝ → ℝ} (hn : Measurable N) :
    ∫⁻ t in Ioo 0 T, F k N (Ioo 0 T) t ≤ ENNReal.ofReal (2/k) * l1NormReal T N := by
  unfold F l1NormReal
  rw [lintegral_lintegral_swap (by unfold Function.uncurry K D; fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro s
  dsimp only
  rw [lintegral_mul_const _ (by unfold K D; fun_prop)]
  apply mul_le_mul_left
  simp_rw [K, abs_sub_comm _ s]
  rw [← whole hk s, ← setLIntegral_univ (f := K k s)]
  exact lintegral_mono_set (subset_univ _)

lemma tailBound {N : ℝ → ℝ} (hm : ∀ s, T < s → |N s| ≤ M)
    (t : ℝ) : F k N (Ioi T) t ≤ (∫⁻ s in Ioi T, K k t s) * ENNReal.ofReal M := by
  rw [← lintegral_mul_const _ (by unfold K D; fun_prop)]
  apply setLIntegral_mono (by unfold K D; fun_prop)
  intro s hs
  exact mul_le_mul_right (ofReal_le_ofReal (hm s hs)) _

def B (k T M t : ℝ) :=
  (D (-k) t + D k t) * (ENNReal.ofReal (1/(2*k)) *
    (ENNReal.ofReal (Real.exp (-k*T)/k) * ENNReal.ofReal M))

lemma bInt (hk : 0 < k) (hT : 0 < T) (_hm : 0 ≤ M) :
    ∫⁻ t in Ioo 0 T, B k T M t =
    ENNReal.ofReal (M * (1 - Real.exp (-2*k*T))/(2*k^3)) := by
  have hn : 0 ≤ (Real.exp (-k*T)-1)/(-k) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by linarith)
  have hp : 0 ≤ (Real.exp (k*T)-1)/k :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) hk.le
  unfold B
  rw [lintegral_mul_const _ (f := fun t => D (-k) t + D k t) ((dm _).add (dm _)), lintegral_add_left (dm _),
    finiteExp hT (neg_ne_zero.mpr hk.ne'), finiteExp hT hk.ne',
    ← ofReal_add hn hp, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
    ← ofReal_mul (add_nonneg hn hp)]
  congr 1
  rw [show -2*k*T = -k*T + -k*T by ring, Real.exp_add, neg_mul, Real.exp_neg]
  field_simp
  ring

lemma zeroBound (hk : 0 < k) (hT : 0 < T) {N : ℝ → ℝ}
    (hm : ∀ s, T < s → |N s| ≤ M) :
    F k N (Ioi 0) 0 ≤ l1NormReal T N +
    ENNReal.ofReal (Real.exp (-k*T)/k) * ENNReal.ofReal M := by
  rw [splitF hT]
  have h := tailBound (k := k) hm 0
  rw [kr hk hT.le, show D k 0 = 1 by simp [D], one_mul] at h
  exact add_le_add (headBound hk N 0) h

lemma boundInt (hk : 0 < k) (hT : 0 < T) (hM : 0 ≤ M) {N : ℝ → ℝ}
    (hn : Measurable N) (hm : ∀ s, T < s → |N s| ≤ M) (l : ℝ) :
    ∫⁻ t in Ioo 0 T, lpMagnitude k l N t ≤
      ENNReal.ofReal (1/k) * ENNReal.ofReal |l| +
      ENNReal.ofReal (3/(2*k^2)) * l1NormReal T N + ENNReal.ofReal (M/k^3) := by
  let c := ENNReal.ofReal (1/(2*k))
  let A := ENNReal.ofReal |l| + c * l1NormReal T N
  have hd : ∫⁻ t in Ioo 0 T, D (-k) t ≤ ENNReal.ofReal (1/k) := by
    have h := right hk 0
    rw [mul_zero, Real.exp_zero] at h
    rw [← h]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hb : ∫⁻ t in Ioo 0 T, B k T M t ≤ ENNReal.ofReal (M/k^3) := by
    rw [bInt hk hT hM]
    apply ofReal_le_ofReal
    field_simp
    nlinarith [mul_nonneg hM (Real.exp_pos (-(2*k*T))).le]
  calc
    _ ≤ ∫⁻ t in Ioo 0 T, D (-k) t * A + c * F k N (Ioo 0 T) t + B k T M t := by
      apply setLIntegral_mono (by
        have hf := fm (k := k) hn (Ioo 0 T)
        unfold B D
        fun_prop)
      intro t ht
      rw [lp, splitF hT N t]
      have h := tailBound (k := k) hm t
      rw [kr hk ht.2.le] at h
      refine le_trans (add_le_add (mul_le_mul_right (add_le_add le_rfl
        (mul_le_mul_right (zeroBound hk hT hm) _)) _)
        (mul_le_mul_right (add_le_add le_rfl h) _)) ?_
      unfold B A c
      exact le_of_eq (by ring)
    _ ≤ ENNReal.ofReal (1/k) * A + c * (ENNReal.ofReal (2/k) * l1NormReal T N) +
        ENNReal.ofReal (M/k^3) := by
      have hf := fm (k := k) hn (Ioo 0 T)
      have hd' := dm (-k)
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_mul_const _ hd', lintegral_const_mul _ hf]
      exact add_le_add (add_le_add (mul_le_mul_left hd _)
        (mul_le_mul_right (headInt hk hn) _)) hb
    _ = _ := by
      have he : ENNReal.ofReal (3/(2*k^2)) =
          ENNReal.ofReal (1/k)*c + c*ENNReal.ofReal (2/k) := by
        unfold c
        rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
          ← ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      rw [he]
      unfold A
      ring

lemma boundSup (hk : 0 < k) (hT : 0 < T) (_hM : 0 ≤ M) {N : ℝ → ℝ}
    (hm : ∀ s, T < s → |N s| ≤ M) (l t : ℝ) (ht : T < t) :
    lpMagnitude k l N t ≤ ENNReal.ofReal |l| +
      ENNReal.ofReal (1/k) * l1NormReal T N + ENNReal.ofReal (3*M/(2*k^2)) := by
  have hd : D (-k) t ≤ 1 :=
    ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hz := zeroBound hk hT hm
  have hu : ENNReal.ofReal (Real.exp (-k*T)/k) ≤ ENNReal.ofReal (1/k) :=
    ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith)) hk.le)
  have hz' := hz.trans (add_le_add le_rfl (mul_le_mul_left hu _))
  have hw : ∫⁻ s in Ioi T, K k t s ≤ ENNReal.ofReal (2/k) := by
    rw [← whole hk t, ← setLIntegral_univ (μ := volume) (f := K k t)]
    exact lintegral_mono_set (subset_univ _)
  have hf := (tailBound hm t).trans (mul_le_mul_left hw _)
  rw [lp, splitF hT N t]
  refine le_trans (add_le_add ((mul_le_of_le_one_left' hd).trans
    (add_le_add le_rfl (mul_le_mul_right hz' _)))
    (mul_le_mul_right (add_le_add (headBound hk N t) hf) _)) ?_
  let c := ENNReal.ofReal (1/(2*k))
  have he : ENNReal.ofReal (3*M/(2*k^2)) =
      c * ((ENNReal.ofReal (1/k) + ENNReal.ofReal (2/k))*ENNReal.ofReal M) := by
    unfold c
    rw [← ofReal_add (by positivity) (by positivity), ← ofReal_mul (by positivity),
      ← ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  have hc : ENNReal.ofReal (1/k) * l1NormReal T N = (c+c)*l1NormReal T N := by
    unfold c
    rw [← ofReal_add (by positivity) (by positivity)]
    congr 2
    field_simp
    ring
  rw [he, hc]
  unfold c
  exact le_of_eq (by ring)

lemma pureTail (hk : 0 < k) (hT : 0 < T) (hm : 0 < M) :
    let N := (Ioi T).indicator (fun _ => M)
    l1NormReal T N = 0 ∧
    ∫⁻ t in Ioo 0 T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2*k*T))/(2*k^3)) ∧
    0 < ∫⁻ t in Ioo 0 T, lpMagnitude k 0 N t := by
  intro N
  have hn (s : ℝ) (hs : s ∈ Ioo 0 T) : N s = 0 :=
    indicator_of_notMem (not_lt.mpr hs.2.le) _
  have hf (t : ℝ) (ht : t ≤ T) : F k N (Ioi 0) t =
      D k t * ENNReal.ofReal (Real.exp (-k*T)/k) * ENNReal.ofReal M := by
    have hz : F k N (Ioo 0 T) t = 0 := by
      unfold F
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0)
        (by intro s hs; simp [hn s hs])]
      simp
    rw [splitF hT, hz, zero_add, ← kr hk ht, ← lintegral_mul_const _ (by unfold K D; fun_prop)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp [N, indicator_of_mem hs, abs_of_pos hm]
  have hi : ∫⁻ t in Ioo 0 T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2*k*T))/(2*k^3)) := by
    rw [← bInt hk hT hm.le]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [lp, hf 0 hT.le, hf t ht.2.le, show D k 0 = 1 by simp [D], abs_zero,
      ofReal_zero, zero_add, one_mul]
    unfold B
    ring
  refine ⟨?_, hi, ?_⟩
  · unfold l1NormReal
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0)
      (by intro s hs; simp [hn s hs])]
    simp
  · rw [hi, ofReal_pos]
    have he : Real.exp (-2*k*T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_pos (mul_pos hm (sub_pos.mpr he)) (by positivity)

lemma cubic {a b C v : ℝ} (q : ℝ) (hc : 0 ≤ C) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : |a| ≤ C*v) (hb : |b| ≤ C*v) :
    |cubicNonlin q a b| ≤ (6*|q| * C + 4*C^2)*v*(|a|+|b|) := by
  have h : |a+b| ≤ 2*C*v := (abs_add_le a b).trans (by linarith)
  have hs : |a+b|^2 ≤ 4*C^2*v := by
    calc
      _ ≤ (2*C*v)^2 := by gcongr
      _ = 4*C^2*v^2 := by ring
      _ ≤ _ := by gcongr; nlinarith
  rw [show cubicNonlin q a b = (3*q*(a+b)+(a+b)^2)*(a+b) by unfold cubicNonlin; ring,
    abs_mul]
  apply mul_le_mul _ (abs_add_le a b) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg q)]

end
end OMA.Aux_mo_363298

open OMA.Aux_mo_363298

theorem OMA.solution : type_of% @OMA.S_mo_363298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k T l M N hk ht hm hn h
    exact ⟨boundInt hk ht hm hn h l, boundSup hk ht hm h l⟩
  · intro T q C v a b hc hv hv' ha hb ha' hb'
    unfold l1NormReal
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_mono
    intro t
    simp only
    rw [← ofReal_add (abs_nonneg _) (abs_nonneg _), ← ofReal_mul (by positivity)]
    exact ofReal_le_ofReal (cubic q hc hv hv' (ha' t) (hb' t))
  · intro X A B C D v hx _ ha _ _ _ hv h0 hs h T ht
    by_contra! hbad
    obtain ⟨s, hst, he⟩ := intermediate_value_Icc ht
      (hx.mono Icc_subset_Ici_self) (show 2*A*v ∈ Icc (X 0) (X T) from
        ⟨by nlinarith, hbad.le⟩)
    have hu := h s hst.1
    rw [he] at hu
    linarith [mul_lt_mul_of_pos_right hs (show 0 < 2*A*v by positivity)]
  · intro k T M hk ht hm
    exact pureTail hk ht hm
