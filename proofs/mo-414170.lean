import OMAStatements.S_mo_414170
import Mathlib

-- Problem: mo-414170
-- Upstream: https://mathoverflow.net/questions/414170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_414170
open OMA.S_mo_414170
noncomputable section

def rot (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

lemma rotCont {z : ℂ} (h : z ≠ 0) : ContinuousAt rot z := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun w => (rot w : ℂ)) z
  exact (show ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z by
    fun_prop (disch := simp [h])).congr
      ((eventually_ne_nhds h).mono fun w hw => by simp [rot, hw])

def patch (i : Bool) (x : Base) : Prop :=
  (if i then 0 < x.val.1 else x.val.1 < 0) ∨ x.val.2 ≠ 0

def factor (t i : Bool) (x : Base) : Circle :=
  if t && i then rot x.val.2 else 1

def core (t : Bool) : FiberBundleCore Bool Base Circle where
  baseSet i := {x | patch i x}
  isOpen_baseSet i := by
    unfold patch; cases i <;> apply IsOpen.union
    all_goals first | exact isOpen_lt (show Continuous (fun x : Base => x.val.1) by fun_prop) (continuous_const (y := 0))
                    | exact isOpen_lt (continuous_const (y := 0)) (show Continuous (fun x : Base => x.val.1) by fun_prop)
                    | exact isOpen_ne_fun (f := fun x : Base => x.val.2) (g := fun _ => 0) (by fun_prop) continuous_const
  indexAt x := decide (0 < x.val.1)
  mem_baseSet_at x := by
    change patch _ x
    by_cases h : 0 < x.val.1
    · simp [patch, h]
    simp only [patch, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    by_cases e : x.val.2 = 0
    · have a := x.property
      simp [e, abs_of_nonpos (le_of_not_gt h)] at a
      left
      linarith
    exact Or.inr e
  coordChange i j x v := factor t j x / factor t i x * v
  coordChange_self := by intros; simp
  coordChange_comp := by intros; simp only [div_eq_mul_inv, ← mul_assoc]; simp [mul_comm]
  continuousOn_coordChange i j := by
    by_cases e : i = j
    · subst j
      simp only [div_self', one_mul]
      exact continuous_snd.continuousOn
    intro p hp
    have a : patch i p.1 := hp.1.1
    have b : patch j p.1 := hp.1.2
    have hn : p.1.val.2 ≠ 0 := by
      intro hz
      cases i <;> cases j <;> simp [patch, hz] at a b e <;> linarith
    have c : ContinuousAt (fun q : Base × Circle => rot q.1.val.2) p :=
      (rotCont hn).comp (f := fun q : Base × Circle => q.1.val.2) (by fun_prop)
    apply ContinuousAt.continuousWithinAt
    cases t <;> cases i <;> cases j <;> simp only [factor, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

def d (z : ℂ) := max 1 (|z.re| + |z.im|)

lemma dp (z : ℂ) : 0 < d z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma dc : Continuous d := by unfold d; fun_prop

def hemi (i : Bool) (z : ℂ) : Base :=
  ⟨(if i then 1 - (|z.re| + |z.im|) / d z else - (1 - (|z.re| + |z.im|) / d z),
    z / (d z : ℂ)), by
    have h : 0 ≤ 1 - (|z.re| + |z.im|) / d z :=
      sub_nonneg.mpr ((div_le_one (dp z)).mpr (le_max_right _ _))
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, Complex.div_ofReal_re, Complex.div_ofReal_im,
      abs_div, abs_of_nonneg h, abs_of_pos (dp z)] <;> ring⟩

lemma hc (i : Bool) : Continuous (hemi i) := by
  have cd := dc
  cases i <;> unfold hemi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop (disch := intro x; simp [(dp x).ne'])

lemma hm (i : Bool) (z : ℂ) : patch i (hemi i z) := by
  by_cases e : z = 0
  · cases i <;> simp [patch, hemi, e, d]
  exact Or.inr (div_ne_zero e (by simp [(dp z).ne']))

lemma equ (w : Circle) : hemi false w = hemi true w := by
  have h := Complex.norm_le_abs_re_add_abs_im (w : ℂ)
  rw [w.norm_coe] at h
  have a : |(w : ℂ).re| + |(w : ℂ).im| = d w := (max_eq_right h).symm
  apply Subtype.ext
  apply Prod.ext
  · simp [hemi, a, (dp w).ne']
  · rfl

lemma boundary (w : Circle) : rot (hemi true w).val.2 = w := by
  have hn : (d w : ℂ) ≠ 0 := by simp [(dp w).ne']
  change rot ((w : ℂ) / (d w : ℂ)) = _
  have rv (z : ℂ) (h : z ≠ 0) : (rot z : ℂ) = z / (‖z‖ : ℂ) := by simp [rot,h]
  apply Circle.ext
  rw [rv _ (div_ne_zero w.coe_ne_zero hn)]
  simp [w.norm_coe, abs_of_pos (dp w), hn]

lemma impossible (f : C(ℂ, Circle)) (h : ∀ w : Circle, f w = w) : False := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f 0 _ (Circle.exp_arg (f 0))
  let a : Circle → ℝ := fun w => g w
  have ca : Continuous a := by unfold a; fun_prop
  have e : ∃ w, a w = a (-w) := by
    rcases le_total (a 1) (a (-1)) with l | l
    · exact intermediate_value_univ₂ ca (ca.comp continuous_neg) l
        (b := -1) (by simpa using l)
    · exact intermediate_value_univ₂ ca (ca.comp continuous_neg)
        (a := -1) (by simpa using l) (b := 1) l
  obtain ⟨w, hw⟩ := e
  have k (v : Circle) : Circle.exp (a v) = v :=
    (congrFun hg (v : ℂ)).trans (h v)
  have q : (w : ℂ) = -(w : ℂ) := congrArg (fun v : Circle => (v : ℂ))
    ((k w).symm.trans ((congrArg Circle.exp hw).trans (k (-w))))
  exact w.coe_ne_zero (by linear_combination q / 2)

lemma distinct : ¬ Isomorphic ⟨Bool, core false⟩ ⟨Bool, core true⟩ := by
  rintro ⟨e, he⟩
  let s : Base → (core true).TotalSpace := fun x => e ⟨x, (1 : Circle)⟩
  have cs : Continuous s := e.continuous.comp
    ((core false).continuous_const_section 1 (by intros; simp [core, factor]))
  have hs (x : Base) : (s x).1 = x := he ⟨x, (1 : Circle)⟩
  let a (i : Bool) (x : Base) := ((core true).localTriv i (s x)).2
  have ca (i : Bool) : Continuous (fun z => a i (hemi i z)) := by
    refine Continuous.snd (ContinuousOn.comp_continuous
      ((core true).localTriv i).continuousOn (cs.comp (hc i)) ?_)
    intro z
    rw [FiberBundleCore.mem_localTriv_source]
    change patch i (s (hemi i z)).1
    rw [hs]
    exact hm i z
  apply impossible ⟨_, (ca true).div' (ca false)⟩
  intro w
  change a true (hemi true w) / a false (hemi false w) = w
  rw [equ]
  simp only [a, FiberBundleCore.localTriv_apply]
  have ratio (x : Base) (j : Bool) (v : Circle) :
      (core true).coordChange j true x v / (core true).coordChange j false x v = rot x.val.2 := by
    cases j <;> simp [core, factor]
  let y := s (hemi true w)
  exact (ratio y.1 ((core true).indexAt y.1) y.2).trans
    ((congrArg (fun x : Base => rot x.val.2) (hs (hemi true w))).trans (boundary w))

abbrev p : Vertex := (0, false)
abbrev q : Vertex := (0, true)
abbrev r : Vertex := (1, true)

lemma sym {i j : Vertex} (h : Together i j) : Together j i :=
  h.imp Ne.symm Eq.symm

lemma potential {G : Type*} [Group G] {f : Vertex → Vertex → G} (h : Valid f) :
    ∃ a : Vertex → G, ∀ i j, Together i j → a i * f i j = a j := by
  let a := fun i => if i = q then f p r * f r q else f p i
  have pq : ∀ i : Vertex, i ≠ q → Together p i := by unfold Together; decide
  have bridge : ∀ i : Vertex, i ≠ q → Together i q →
      ∃ k : Vertex, Together p k ∧ Together k q ∧ Together r k ∧ Together i k := by
    unfold Together
    decide
  have last (i : Vertex) (hi : i ≠ q) (e : Together i q) : a i * f i q = a q := by
    obtain ⟨k, pk, kq, rk, ik⟩ := bridge i hi e
    simp only [a, if_neg hi, if_pos]
    rw [← h i k q ik kq e, ← mul_assoc, h p i k (pq i hi) ik pk,
      ← h r k q rk kq (by unfold Together; decide), ← mul_assoc,
      h p r k (by unfold Together; decide) rk pk]
  refine ⟨a, fun i j e => ?_⟩
  by_cases hi : i = q
  · subst i
    by_cases hj : j = q
    · subst j
      have l := h q q q (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      rw [show f q q = 1 from mul_left_cancel (l.trans (mul_one _).symm), mul_one]
    rw [← last j hj (sym e), mul_assoc, h j q j (sym e) e (Or.inr rfl)]
    simp [a, hj, h p j j (pq j hj) (Or.inr rfl) (pq j hj)]
  by_cases hj : j = q
  · subst j; exact last i hi e
  simpa only [a, if_neg hi, if_neg hj] using h p i j (pq i hi) e (pq j hj)

end
end OMA.Aux_mo_414170

open OMA.Aux_mo_414170 in
theorem OMA.solution : type_of% @OMA.S_mo_414170.main := by
  rintro G _ ⟨f, hv, he⟩
  apply distinct
  apply he
  obtain ⟨a, ha⟩ := potential (hv ⟨Bool, core false⟩)
  obtain ⟨b, hb⟩ := potential (hv ⟨Bool, core true⟩)
  refine ⟨fun i => (a i)⁻¹ * b i, fun i j h => ?_⟩
  dsimp only
  rw [← ha i j h, ← hb i j h]
  group
