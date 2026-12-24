import OMAStatements.S_mo_471869

open OMA.S_mo_471869
open scoped unitInterval

namespace OMA.P_mo_471869

instance : Subsingleton (RP 0) := by
  constructor
  intro x y
  induction x using Quot.ind with | mk x =>
    induction y using Quot.ind with | mk y =>
      have hx : x.val 0 ^ 2 = 1 := by simpa using x.property.2
      have hy : y.val 0 ^ 2 = 1 := by simpa using y.property.2
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm)) with h | h
      · congr 1
        ext j
        obtain rfl | hj := eq_or_ne j 0
        · exact h
        · rw [x.property.1 j (by omega), y.property.1 j (by omega)]
      · apply Quot.sound
        intro j
        obtain rfl | hj := eq_or_ne j 0
        · exact h
        · rw [x.property.1 j (by omega), y.property.1 j (by omega), neg_zero]

def uncollapse : C(TopSphere 0, RP 1) :=
  ⟨Quot.lift id (by
    rintro _ _ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    rw [Subsingleton.elim x y]), continuous_quot_lift _ continuous_id⟩

def sign (j : ℕ) (r : ℝ) := if j = 1 then -r else r

def flipV (x : Vectors 1) : Vectors 1 :=
  ⟨fun j => sign j (x.val j), by
    constructor
    · intro j hj
      simp [sign, show j ≠ 1 by omega, x.property.1 j hj]
    · convert x.property.2 using 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = 1 <;> simp [sign, h]⟩

def flip : C(RP 1, RP 1) :=
  ⟨Quot.map flipV (by
    intro x y h j
    change sign j (x.val j) = -sign j (y.val j)
    rw [h j]
    by_cases h' : j = 1 <;> simp [sign, h']), continuous_quot_map _ (by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      unfold sign
      have hc := (continuous_apply j).comp (continuous_subtype_val : Continuous (Subtype.val : Vectors 1 → ℕ → ℝ))
      split
      · exact hc.neg
      · exact hc)⟩

theorem flip_flip (x : RP 1) : flip (flip x) = x := by
  induction x using Quot.ind with | mk x =>
    change Quot.mk _ (flipV (flipV x)) = Quot.mk _ x
    congr 1
    ext j
    change sign j (sign j (x.val j)) = x.val j
    by_cases h : j = 1 <;> simp [sign, h]

theorem flip_origin : flip (origin 1) = origin 1 := by
  change Quot.mk _ (flipV _) = Quot.mk _ _
  congr 1
  ext j
  change sign j (if j = 0 then 1 else 0) = _
  by_cases h : j = 1 <;> simp [sign, h]

def p : C(Q (origin 1), Q (pole 0)) :=
  Qmap (origin 1) (pole 0) ((collapse 0).comp flip) (by rw [ContinuousMap.comp_apply, flip_origin]; rfl)

def pinv : C(Q (pole 0), Q (origin 1)) :=
  Qmap (pole 0) (origin 1) (flip.comp uncollapse) (by
    change flip (origin 1) = _
    exact flip_origin)

theorem p_pinv (x : Q (pole 0)) : p (pinv x) = x := by
  induction x using Quot.ind with | mk x =>
    rcases x with ⟨dk, c, f⟩
    apply congrArg (fun g => Quot.mk (Insert (pole 0)) (⟨dk, c, g⟩ : Pieces _))
    funext i
    change collapse 0 (flip (flip (uncollapse (f i)))) = f i
    rw [flip_flip]
    induction f i using Quot.ind with | mk z => rfl

theorem pinv_p (x : Q (origin 1)) : pinv (p x) = x := by
  induction x using Quot.ind with | mk x =>
    rcases x with ⟨dk, c, f⟩
    exact congrArg (fun g => Quot.mk (Insert (origin 1)) (⟨dk, c, g⟩ : Pieces _))
      (funext fun i => flip_flip (f i))

theorem map_empty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (f : C(X, Y)) (hf : f x = y) : Qmap x y f hf (empty x) = empty y := by
  apply Quot.sound
  exact ⟨Function.Embedding.refl _, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem qzero (x : Q (origin 0)) : x = empty (origin 0) := by
  induction x using Quot.ind with | mk x =>
    symm
    apply Quot.sound
    refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact fun i _ => Subsingleton.elim _ _

def shrink (t s : I) : I :=
  ⟨(t : ℝ) + (1 - (t : ℝ)) * (s : ℝ), by
    have ht := t.2
    have hs := s.2
    constructor
    · exact add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) hs.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)]⟩

theorem p_fiber : FiberSequence (empty (origin 0)) (first 0) p (empty (pole 0)) := by
  let b := empty (pole 0)
  let z : Fiber p b := ⟨(empty (origin 1), ContinuousMap.const I b), (map_empty ..).symm, rfl⟩
  let k (t : I) (w : Fiber p b) : C(I, Q (pole 0)) :=
    w.val.2.comp ⟨shrink t, by unfold shrink; fun_prop⟩
  have hk : Continuous fun a : I × Fiber p b => k a.1 a.2 := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hw : Continuous fun a : (I × Fiber p b) × I => a.1.2.val.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have hs : Continuous fun a : (I × Fiber p b) × I => shrink a.1.1 a.2 := by
      unfold shrink
      fun_prop
    exact continuous_eval.comp (hw.prodMk hs)
  let h (a : I × Fiber p b) : Fiber p b :=
    ⟨(pinv (k a.1 a.2 0), k a.1 a.2), (p_pinv _).symm, by
      have e : shrink a.1 1 = 1 := Subtype.ext (by change _ + (1 - _) * 1 = 1; ring)
      exact (congrArg a.2.val.2 e).trans a.2.property.2⟩
  refine ⟨⟨ContinuousMap.const _ z, ContinuousMap.const _ (empty (origin 0)), ?_, ?_⟩, ?_, fun _ => rfl⟩
  · rw [show (ContinuousMap.const (Fiber p b) (empty (origin 0))).comp (ContinuousMap.const _ z) =
        ContinuousMap.id _ from ContinuousMap.ext fun x => (qzero x).symm]
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨h, ?_⟩, ?_, ?_⟩⟩
    · exact ((pinv.continuous.comp ((continuous_eval_const 0).comp hk)).prodMk hk).subtype_mk _
    · intro w
      have e (s : I) : shrink 0 s = s := Subtype.ext (by change 0 + (1 - 0) * _ = _; ring)
      apply Subtype.ext
      apply Prod.ext
      · change pinv (w.val.2 (shrink 0 0)) = w.val.1
        rw [e, w.property.1, pinv_p]
      · exact ContinuousMap.ext fun s => congrArg w.val.2 (e s)
    · intro w
      have e (s : I) : shrink 1 s = 1 := Subtype.ext (by change 1 + (1 - 1) * _ = 1; ring)
      apply Subtype.ext
      apply Prod.ext
      · change pinv (w.val.2 (shrink 1 0)) = empty (origin 1)
        rw [e, w.property.2]
        exact map_empty ..
      · exact ContinuousMap.ext fun s => (congrArg w.val.2 (e s)).trans w.property.2
  · intro x
    rw [qzero x]
    exact (map_empty ..).symm

def coords (x : Vectors 1) : ℂ := (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I

theorem normSq_coords (x : Vectors 1) : Complex.normSq (coords x) = 1 := by
  have h := x.property.2
  change (∑ j ∈ Finset.range 2, x.val j ^ 2) = 1 at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [coords, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, pow_two] using h

def circleV (x : Vectors 1) : Circle :=
  ⟨coords x, by
    change coords x ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    have h := normSq_coords x
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (coords x)]⟩

noncomputable def label : C(RP 1, Circle) :=
  ⟨Quot.lift (fun x => circleV x ^ 2) (by
    intro x y h
    apply Subtype.ext
    change coords x ^ 2 = coords y ^ 2
    unfold coords
    rw [h 0, h 1]
    push_cast
    ring), continuous_quot_lift _ (by
    apply Continuous.pow
    apply Continuous.subtype_mk
    have hc (j : ℕ) := (continuous_apply j).comp
      (continuous_subtype_val : Continuous (Subtype.val : Vectors 1 → ℕ → ℝ))
    exact (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const))⟩

theorem label_origin : label (origin 1) = 1 := by
  apply Subtype.ext
  simp [label, origin, Circle.coe_pow, circleV, coords]
  change (1 : ℂ) ^ 2 = 1
  exact one_pow 2

noncomputable def weight : C(Q (origin 1), Circle) :=
  ⟨Quot.lift (fun a => ∏ j, label (a.2.2 j)) (by
    rintro a b ⟨j, _, hl, he⟩
    classical
    simp_rw [hl]
    rw [← Finset.prod_map Finset.univ j (fun i => label (b.2.2 i))]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [he i (by simpa using hi), label_origin]), continuous_quot_lift _ (by
    apply continuous_sigma
    intro dk
    change Continuous fun a : Cubes dk.1 dk.2 × (Fin dk.2 → RP 1) =>
      ∏ j : Fin dk.2, label (a.2 j)
    apply continuous_finsetProd Finset.univ
    intro i _
    exact label.continuous.comp ((continuous_apply i).comp continuous_snd))⟩

def singletonCube : Cubes 0 1 :=
  ⟨fun _ _ => (0, 1), by
    refine ⟨fun _ _ => by norm_num, fun _ _ _ => rfl, ?_⟩
    intro i j h
    exact (h (Subsingleton.elim i j)).elim⟩

def single : C(RP 1, Q (origin 1)) :=
  ⟨fun x => Quot.mk _ (⟨(0, 1), singletonCube, fun _ => x⟩ : Pieces _),
    continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_const.prodMk (continuous_pi fun _ => continuous_id)))⟩

def vec (z : Circle) : Vectors 1 :=
  ⟨fun j => if j = 0 then (z : ℂ).re else if j = 1 then (z : ℂ).im else 0, by
    constructor
    · intro j hj
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
    · have hz := Circle.normSq_coe z
      simpa [Complex.normSq_apply, Finset.sum_range_succ, add_comm, pow_two] using hz⟩

noncomputable def loop : C(I, RP 1) :=
  ⟨fun s => Quot.mk _ (vec (Circle.exp (Real.pi * (s : ℝ)))), by
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    have hc : Continuous fun s : I => ((Circle.exp (Real.pi * (s : ℝ)) : Circle) : ℂ) :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
    change Continuous fun s : I => if j = 0 then _ else if j = 1 then _ else 0
    split
    · exact Complex.continuous_re.comp hc
    · split
      · exact Complex.continuous_im.comp hc
      · exact continuous_const⟩

theorem loop_ends : loop 1 = loop 0 := by
  apply Quot.sound
  intro j
  change (vec (Circle.exp (Real.pi * (1 : ℝ)))).val j =
    -(vec (Circle.exp (Real.pi * (0 : ℝ)))).val j
  rw [mul_one, mul_zero, Circle.exp_zero]
  rcases eq_or_ne j 0 with rfl | h
  · simp [vec, Circle.coe_exp, Complex.exp_pi_mul_I]
  rcases eq_or_ne j 1 with rfl | h'
  · simp [vec, Circle.coe_exp, Complex.exp_pi_mul_I]
  · simp [vec, h, h']

theorem coords_vec (z : Circle) : coords (vec z) = (z : ℂ) := by
  simpa [coords, vec] using Complex.re_add_im (z : ℂ)

theorem coords_flip_vec (z : Circle) : coords (flipV (vec z)) = star (z : ℂ) := by
  simpa [coords, flipV, sign, vec] using Complex.re_add_im (star (z : ℂ))

noncomputable def alpha : C(I, ℝ) := ⟨fun s => 2 * Real.pi * (s : ℝ), by fun_prop⟩

theorem weight_loop (s : I) : weight (single (loop s)) = Circle.exp (alpha s) := by
  change (∏ _ : Fin 1, circleV (vec (Circle.exp (Real.pi * (s : ℝ)))) ^ 2) = _
  rw [Fin.prod_univ_one]
  have hz : circleV (vec (Circle.exp (Real.pi * (s : ℝ)))) = Circle.exp (Real.pi * (s : ℝ)) :=
    Subtype.ext (coords_vec _)
  rw [hz, pow_two, ← Circle.exp_add]
  congr 1
  change _ = 2 * Real.pi * (s : ℝ)
  ring

theorem weight_loop_flip (s : I) : weight (single (flip (loop s))) = Circle.exp (-alpha s) := by
  change (∏ _ : Fin 1, circleV (flipV (vec (Circle.exp (Real.pi * (s : ℝ))))) ^ 2) = _
  rw [Fin.prod_univ_one]
  have hz : circleV (flipV (vec (Circle.exp (Real.pi * (s : ℝ))))) = (Circle.exp (Real.pi * (s : ℝ)))⁻¹ := by
    apply Subtype.ext
    rw [Circle.coe_inv_eq_conj]
    exact coords_flip_vec _
  rw [hz, inv_pow, pow_two, ← Circle.exp_add, ← Circle.exp_neg]
  congr 1
  change -(_ + _) = -(2 * Real.pi * (s : ℝ))
  ring

end OMA.P_mo_471869

open OMA.P_mo_471869

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471869.main) := by
  intro h
  obtain ⟨H⟩ := (h 0 p p_fiber).symm
  let w := weight.comp (Qmap (pole 0) (origin 1) uncollapse rfl)
  let v := single.comp loop
  let F : C(I × I, Circle) :=
    ⟨fun a => w (H (a.1, v a.2)) / w (H (a.1, v 0)), by
      apply Continuous.div' <;> apply w.continuous.comp <;> apply H.continuous.comp <;> fun_prop⟩
  have hv : v 1 = v 0 := congrArg single loop_ends
  have hz (t : I) : F (t, 0) = 1 := div_self' _
  have ho (t : I) : F (t, 1) = 1 := by
    change w (H (t, v 1)) / w (H (t, v 0)) = 1
    rw [hv]
    exact hz t
  have hc (s : I) : w (canonical 0 (v s)) = weight (single (loop s)) := rfl
  have hp (s : I) : w (p (v s)) = weight (single (flip (loop s))) := rfl
  let a := Circle.exp.comp alpha
  let negAlpha : C(I, ℝ) := ⟨fun s => -alpha s, alpha.continuous.neg⟩
  let b := Circle.exp.comp negAlpha
  have ha : alpha 0 = 0 := by change _ * (0 : ℝ) = 0; ring
  have hb : negAlpha 0 = 0 := by change -alpha 0 = 0; simp [ha]
  have HR : a.HomotopicRel b {0, 1} := by
    refine ⟨⟨⟨F, ?_, ?_⟩, ?_⟩⟩
    · intro s
      change w (H (0, v s)) / w (H (0, v 0)) = Circle.exp (alpha s)
      rw [H.apply_zero, H.apply_zero, hc, hc, weight_loop, weight_loop, ha, Circle.exp_zero, div_one]
    · intro s
      change w (H (1, v s)) / w (H (1, v 0)) = Circle.exp (-alpha s)
      rw [H.apply_one, H.apply_one, hp, hp, weight_loop_flip, weight_loop_flip, ha, neg_zero,
        Circle.exp_zero, div_one]
    · intro t s hs
      rcases hs with rfl | rfl
      · simpa [a, ha] using hz t
      · simpa [a, alpha] using ho t
  let cov := Circle.isCoveringMap_exp
  have h₀ : a 0 = Circle.exp 0 := congrArg Circle.exp ha
  have h₁ : b 0 = Circle.exp 0 := congrArg Circle.exp hb
  have e₀ : alpha = cov.liftPath a 0 h₀ :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, ha⟩
  have e₁ : negAlpha = cov.liftPath b 0 h₁ :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, hb⟩
  have e := cov.liftPath_apply_one_eq_of_homotopicRel HR 0 h₀ h₁
  rw [← e₀, ← e₁] at e
  change 2 * Real.pi * 1 = -(2 * Real.pi * 1) at e
  linarith [Real.pi_pos]
