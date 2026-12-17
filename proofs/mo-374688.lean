import OMAStatements.S_mo_374688

open OMA.S_mo_374688
open Set Filter Complex

namespace OMA.P_mo_374688

abbrev E := Fin 3 → ℂ

def a (x : E) := normSq (x 0)
def b (x : E) := normSq (x 1)
def d (x : E) := a x + b x ^ 3
def n (x : E) := a x * b x
noncomputable def h (x : E) := n x / d x
noncomputable def F (s : ℝ) (x : E) (i : Fin 3) := x i + (if i = 2 then ((s * h x : ℝ) : ℂ) else 0)

lemma an_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => normSq (f z)) x := by
  have hr := (reCLM.analyticAt (f x)).comp hf
  have hi := (imCLM.analyticAt (f x)).comp hf
  simp only [normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

lemma an_a (x : E) : AnalyticAt ℝ a x := an_sq ((ContinuousLinearMap.proj (R := ℝ) 0).analyticAt x)
lemma an_b (x : E) : AnalyticAt ℝ b x := an_sq ((ContinuousLinearMap.proj (R := ℝ) 1).analyticAt x)
lemma an_d (x : E) : AnalyticAt ℝ d x := (an_a x).add ((an_b x).pow 3)
lemma an_n (x : E) : AnalyticAt ℝ n x := (an_a x).mul (an_b x)

lemma d_nonneg (x : E) : 0 ≤ d x := by
  unfold d a b
  exact add_nonneg (normSq_nonneg _) (pow_nonneg (normSq_nonneg _) 3)
lemma h_nonneg (x : E) : 0 ≤ h x := by
  exact div_nonneg (mul_nonneg (normSq_nonneg _) (normSq_nonneg _)) (d_nonneg x)
lemma h_le (x : E) : h x ≤ b x := by
  by_cases hd : d x = 0
  · simp [h, hd, b, normSq_nonneg]
  have hp := lt_of_le_of_ne (d_nonneg x) (Ne.symm hd)
  apply (div_le_iff₀ hp).2
  unfold n d a b
  nlinarith [normSq_nonneg (x 0), normSq_nonneg (x 1), pow_nonneg (normSq_nonneg (x 1)) 4]

lemma cont_h : Continuous h := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hd : d x = 0
  · have hb : b x = 0 := by
      unfold d at hd
      have ha : 0 ≤ a x := normSq_nonneg _
      have hb : 0 ≤ b x := normSq_nonneg _
      by_contra hne
      have hp := pow_pos (lt_of_le_of_ne hb (Ne.symm hne)) 3
      linarith
    rw [ContinuousAt, show h x = 0 by simp [h, hd]]
    apply squeeze_zero h_nonneg h_le
    simpa [hb] using (an_b x).continuousAt.tendsto
  · exact ((an_n x).div (an_d x) hd).continuousAt

lemma F_inv (s : ℝ) (x : E) : F (-s) (F s x) = x := by
  have hh : h (F s x) = h x := by simp [h, n, d, a, b, F]
  funext i
  by_cases hi : i = 2 <;> simp [F, hi, hh]

lemma an_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => (f z : ℂ)) x :=
  AnalyticAt.comp (g := ofRealCLM) (f := f) (ofRealCLM.analyticAt (f x)) hf

lemma cont_F (s : ℝ) : Continuous (F s) := by
  apply continuous_pi
  intro i
  have hh : Continuous (fun x => s * h x) := continuous_const.mul cont_h
  have hc : Continuous (fun x => ((s * h x : ℝ) : ℂ)) :=
    Continuous.comp (g := ofRealCLM) ofRealCLM.continuous hh
  by_cases hi : i = 2
  · simp only [F, hi, if_true]
    exact (continuous_apply 2).add hc
  · simp only [F, hi, if_false, add_zero]
    exact continuous_apply i

lemma an_shear (s : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → E} {t : X} (hg : AnalyticAt ℝ γ t)
    (hq : AnalyticAt ℝ (fun t => h (γ t)) t) :
    AnalyticAt ℝ (fun t => F s (γ t)) t := by
  apply AnalyticAt.pi
  intro i
  have hi := analyticAt_pi_iff.mp hg i
  have hs : AnalyticAt ℝ (fun t => s * h (γ t)) t := analyticAt_const.mul hq
  by_cases he : i = 2
  · simp only [F, he, if_true]
    exact (analyticAt_pi_iff.mp hg 2).add (an_real hs)
  · simp only [F, he, if_false, add_zero]
    exact hi

lemma arc_F (s : ℝ) : IsArcAnalyticOn Set.univ (F s) := by
  intro γ t _ hg
  have hq : AnalyticAt ℝ (fun t => h (γ t)) t :=
    (((an_n (γ t)).comp hg).meromorphicAt.div ((an_d (γ t)).comp hg).meromorphicAt).analyticAt
      (cont_h.continuousAt.comp hg.continuousAt)
  exact an_shear s hg hq

def S (i : Bool) : Set E := if i then {x | x 0 ≠ 0} else {x | x 0 = 0}

lemma strata : IsComplexAnalyticStratification Set.univ Bool S := by
  have ho : IsOpen (S true) := isOpen_ne_fun (continuous_apply 0) continuous_const
  have hc : IsClosed (S false) := isClosed_eq (continuous_apply 0) continuous_const
  have hd : Dense (S true) := (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact ⟨0, by simp [S]⟩
    · exact ⟨fun _ => 1, by simp [S]⟩
  · intro i j hij
    cases i <;> cases j <;> simp_all [S, Set.disjoint_left]
  · ext x
    simp [S, Bool.exists_bool]
    tauto
  · intro x _
    exact ⟨univ, isOpen_univ, trivial, Set.toFinite _⟩
  · intro i
    cases i
    · exact hc.isLocallyClosed
    · exact ho.isLocallyClosed
  · intro i
    cases i
    · refine ⟨[fun x => x 0], [], ?_, by simp, ?_⟩ <;> simp [S]
      intro x _
      exact (ContinuousLinearMap.proj (R := ℂ) 0).analyticAt x
    · refine ⟨[], [fun x => x 0], by simp, ?_, ?_⟩ <;> simp [S]
      intro x _
      exact (ContinuousLinearMap.proj (R := ℂ) 0).analyticAt x
  · intro i j hij
    cases j
    · rw [hc.closure_eq] at *
      cases i
      · exact Subset.rfl
      · exfalso
        obtain ⟨x, hx⟩ := hij
        simpa [S] using hx
    · rw [hd.closure_eq]
      exact subset_univ _

lemma piece (s : ℝ) : IsPiecewiseRealAnalyticOn univ Bool S (F s) := by
  intro i
  cases i
  · refine ⟨univ, isOpen_univ, subset_univ _, Subset.rfl, id, fun x _ => analyticAt_id, ?_⟩
    intro x hx
    have hx0 : x 0 = 0 := hx
    funext j
    simp [F, h, n, a, hx0]
  · refine ⟨S true, isOpen_ne_fun (continuous_apply 0) continuous_const, Subset.rfl, subset_univ _, F s, ?_, eqOn_refl _ _⟩
    intro x hx
    have hx0 : x 0 ≠ 0 := hx
    have hp : 0 < d x := add_pos_of_pos_of_nonneg (normSq_pos.mpr hx0) (pow_nonneg (normSq_nonneg _) _)
    have hh : AnalyticAt ℝ h x := (an_n x).div (an_d x) hp.ne'
    exact an_shear s (γ := id) analyticAt_id hh

def err (s : ℝ) (p : E × E) (i : Fin 3) : ℂ :=
  (d p.1 : ℂ) * (p.2 i - p.1 i) - (if i = 2 then ((s * n p.1 : ℝ) : ℂ) else 0)

lemma semi (s : ℝ) : IsSemianalyticMap univ univ (F s) := by
  intro p
  refine ⟨univ, isOpen_univ, trivial, 2,
    fun i => if i = 0 then (fun p => d p.1) :: List.ofFn (fun j : Fin 3 => fun p : E × E => normSq (p.2 j - p.1 j))
      else List.ofFn (fun j : Fin 3 => fun p : E × E => normSq (err s p j)),
    fun i => if i = 0 then [] else [fun p => d p.1], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (∀ φ ∈ (fun p : E × E => d p.1) :: _, AnalyticOnNhd ℝ φ univ)
      rw [List.forall_mem_cons, List.forall_mem_ofFn_iff]
      constructor
      · intro x _
        exact (an_d x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x)
      · intro j x _
        apply an_sq
        exact ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt x.2).comp
          ((ContinuousLinearMap.snd ℝ E E).analyticAt x) |>.sub
          (((ContinuousLinearMap.proj (R := ℝ) j).analyticAt x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x))
    · change (∀ φ ∈ List.ofFn _, AnalyticOnNhd ℝ φ univ)
      rw [List.forall_mem_ofFn_iff]
      intro j x _
      apply an_sq
      unfold err
      have hD : AnalyticAt ℝ (fun p : E × E => d p.1) x := (an_d x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x)
      have hd : AnalyticAt ℝ (fun p : E × E => (d p.1 : ℂ)) x := an_real hD
      have hN : AnalyticAt ℝ (fun p : E × E => n p.1) x := (an_n x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x)
      have hs : AnalyticAt ℝ (fun p : E × E => s * n p.1) x := analyticAt_const.mul hN
      have hn : AnalyticAt ℝ (fun p : E × E => ((s * n p.1 : ℝ) : ℂ)) x := an_real hs
      have hdiff : AnalyticAt ℝ (fun p : E × E => p.2 j - p.1 j) x := (((ContinuousLinearMap.proj (R := ℝ) j).analyticAt x.2).comp
          ((ContinuousLinearMap.snd ℝ E E).analyticAt x)).sub
          (((ContinuousLinearMap.proj (R := ℝ) j).analyticAt x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x))
      by_cases hj : j = 2
      · simp only [hj, if_true]
        subst j
        exact (hd.mul hdiff).sub hn
      · simp only [hj, if_false, sub_zero]
        exact hd.mul hdiff
  · intro i
    fin_cases i <;> simp
    intro x _
    exact (an_d x.1).comp ((ContinuousLinearMap.fst ℝ E E).analyticAt x)
  · ext p
    simp only [mem_inter_iff, mem_setOf_eq, mem_univ, true_and, and_true, mem_iUnion,
      Fin.exists_fin_two, if_pos rfl, Fin.reduceEq, if_true, if_false, List.forall_mem_cons,
      List.forall_mem_ofFn_iff, List.not_mem_nil, false_implies, implies_true,
      normSq_eq_zero, sub_eq_zero, funext_iff]
    constructor
    · intro hp
      by_cases hd : d p.1 = 0
      · left
        exact ⟨hd, by simpa [F, h, hd] using hp⟩
      · right
        refine ⟨?_, lt_of_le_of_ne (d_nonneg _) (Ne.symm hd)⟩
        intro j
        unfold err
        rw [hp j]
        unfold F h
        have hdC : (d p.1 : ℂ) ≠ 0 := by exact_mod_cast hd
        split_ifs <;> push_cast <;> field_simp <;> ring
    · rintro (⟨hd, he⟩ | ⟨he, hd⟩) j
      · simpa [F, h, hd] using he j
      · have hj := he j
        unfold err at hj
        unfold F h
        have hdC : (d p.1 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        by_cases he : j = 2
        · simp [he] at hj ⊢
          push_cast
          field_simp
          <;> linear_combination hj
        · simp [he] at hj ⊢
          exact sub_eq_zero.mp (hj.resolve_left hd.ne')

lemma not_lip : ¬ IsLocallyLipschitzOn univ (F 1) := by
  intro hl
  obtain ⟨r, hr, K, hK⟩ := hl 0 trivial
  let t : ℝ := min (min (r/2) (1/2)) (1 / (4 * ((K : ℝ) + 1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t^3 ≤ t := by
    have hh : t * (1 - t^2) ≥ 0 := mul_nonneg ht.le (by nlinarith [sq_nonneg (t - 1/2)])
    nlinarith
  have htr : t ≤ r/2 := (min_le_left _ _).trans (min_le_left _ _)
  have htK : t ≤ 1 / (4 * ((K : ℝ) + 1)) := min_le_right _ _
  let p : E := ![(t^3 : ℝ), (t : ℂ), 0]
  let q : E := ![0, (t : ℂ), 0]
  have hp : p ∈ Metric.ball (0 : E) r ∩ univ := by
    simp only [inter_univ, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [p, abs_of_pos ht, abs_of_nonneg (pow_nonneg ht.le 3)] <;> nlinarith
  have hq : q ∈ Metric.ball (0 : E) r ∩ univ := by
    simp only [inter_univ, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [q, abs_of_pos ht] <;> linarith
  have hdist : dist p q ≤ t^3 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg ht.le 3)).2
    intro i
    fin_cases i <;> simp [p, q, abs_of_nonneg ht.le, abs_of_nonneg (pow_nonneg ht.le 3), pow_nonneg ht.le 3]
  have hh : h p = t^2 / 2 := by
    simp [h, n, d, a, b, p, normSq_ofReal]
    field_simp
    <;> ring
  have hq0 : h q = 0 := by simp [h, n, a, q]
  have hlow : t^2 / 2 ≤ dist (F 1 p) (F 1 q) := by
    rw [dist_eq_norm]
    have hh' := (pi_norm_le_iff_of_nonneg (norm_nonneg (F 1 p - F 1 q))).1 le_rfl (2 : Fin 3)
    simp only [Pi.sub_apply, F, if_pos rfl, one_mul, hh, hq0] at hh'
    simpa [p, q, abs_of_nonneg (by positivity : 0 ≤ t^2 / 2)] using hh'
  have H := hlow.trans ((hK.dist_le_mul p hp q hq).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
  have ht' := (le_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).1 htK
  have hfin : 1 / 2 ≤ (K : ℝ) * t := by
    apply (le_of_mul_le_mul_right _ (pow_pos ht 2))
    nlinarith only [H]
  nlinarith [mul_nonneg ht.le K.coe_nonneg]

end OMA.P_mo_374688

open OMA.P_mo_374688

theorem OMA.solution : type_of% @OMA.S_mo_374688.main := by
  intro H
  apply not_lip
  apply H 3 univ univ (F 1) (F (-1)) isOpen_univ isOpen_univ
  · refine ⟨by simp, ?_, ?_⟩
    · intro x _ y _ he
      simpa [F_inv] using congrArg (F (-1)) he
    · intro y _
      exact ⟨F (-1) y, trivial, by simpa using F_inv (-1) y⟩
  · simp
  · intro x _
    exact F_inv 1 x
  · intro x _
    simpa using F_inv (-1) x
  · exact (cont_F 1).continuousOn
  · exact (cont_F (-1)).continuousOn
  · exact arc_F 1
  · exact arc_F (-1)
  · exact semi 1
  · exact semi (-1)
  · exact ⟨Bool, S, strata, piece 1⟩
  · exact ⟨Bool, S, strata, piece (-1)⟩
