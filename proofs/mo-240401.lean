import OMAStatements.S_mo_240401

-- Problem: Computer searches for the $g$-conjecture
-- Upstream: formal-conjectures statements/mo-240401.lean:0 (declaration OMA.S_mo_240401.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_240401

namespace OMA.P_mo_240401

open Polynomial in
lemma term_coeff (a : ℤ) (j k : ℕ) (q : Polynomial ℤ) :
    (C a * X ^ j * q).coeff k = if j ≤ k then a * q.coeff (k - j) else 0 := by
  rw [mul_assoc, coeff_C_mul, mul_comm (X ^ j) q, coeff_mul_X_pow']
  split_ifs <;> simp

open Polynomial in
lemma one_sub_X_pow_coeff_zero (e : ℕ) : (((1 : Polynomial ℤ) - X) ^ e).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp

open Polynomial in
lemma one_sub_X_pow_coeff_one (e : ℕ) :
    (((1 : Polynomial ℤ) - X) ^ e).coeff 1 = -(e : ℤ) := by
  induction e with
  | zero => simp [coeff_one]
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, ih, one_sub_X_pow_coeff_zero]
    push_cast
    ring

open Polynomial in
lemma hcoeff0 {m : ℕ} (X' : Complex m) (h0 : X' ∅) (d : ℕ) :
    (hPolynomial X' d).coeff 0 = 1 := by
  classical
  unfold hPolynomial
  rw [finset_sum_coeff, Finset.sum_eq_single 0]
  · rw [term_coeff]
    simp only [le_refl, if_true, Nat.sub_zero, one_sub_X_pow_coeff_zero, mul_one]
    have : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 0) = {∅} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨h0, rfl⟩
    rw [Finset.card_eq_one.mpr ⟨∅, by convert this⟩]
    simp
  · intro j _ hj
    rw [term_coeff, if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

open Polynomial in
lemma hcoeff1 {m : ℕ} (X' : Complex m) (h0 : X' ∅) (h1 : ∀ i, X' {i}) (d : ℕ) (hd : 1 ≤ d) :
    (hPolynomial X' d).coeff 1 = (m : ℤ) - d := by
  classical
  unfold hPolynomial
  rw [finset_sum_coeff, Finset.sum_eq_add (0 : ℕ) 1 (by norm_num)]
  · rw [term_coeff, term_coeff]
    simp only [zero_le, if_true, le_refl, Nat.sub_zero, Nat.sub_self,
      one_sub_X_pow_coeff_zero, one_sub_X_pow_coeff_one, mul_one]
    have e0 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 0) = {∅} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨h0, rfl⟩
    have e1 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 1) =
        Finset.powersetCard 1 Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        exact ⟨h1 i, rfl⟩
    have c0 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 0).card = 1 := by
      rw [e0]; rfl
    have c1 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 1).card = m := by
      rw [e1, Finset.card_powersetCard]; simp
    rw [c0, c1]
    push_cast
    ring
  · intro j _ hj
    rw [term_coeff, if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma gEntry_zero_eq {m : ℕ} (X' : Complex m) (h0 : X' ∅) (d : ℕ) :
    gEntry (hPolynomial X' d) 0 = 1 := by
  simp [gEntry, hcoeff0 X' h0 d]

lemma gEntry_one_eq {m : ℕ} (X' : Complex m) (h0 : X' ∅) (h1 : ∀ i, X' {i}) (d : ℕ)
    (hd : 1 ≤ d) : gEntry (hPolynomial X' d) 1 = (m : ℤ) - d - 1 := by
  simp only [gEntry, hcoeff0 X' h0 d, hcoeff1 X' h0 h1 d hd]

/-- The order ideal of monomials of degree at most one in `q` variables. -/
noncomputable def lowM (q : ℕ) : Finset (Fin q → ℕ) := by
  classical
  exact insert 0 (Finset.univ.image fun i : Fin q => Pi.single i 1)

lemma degree_single {q : ℕ} (i : Fin q) : degree (Pi.single i 1 : Fin q → ℕ) = 1 := by
  unfold degree
  simp

lemma degree_zero' {q : ℕ} : degree (0 : Fin q → ℕ) = 0 := by
  simp [degree]

lemma lowM_mem {q : ℕ} (a : Fin q → ℕ) :
    a ∈ lowM q ↔ a = 0 ∨ ∃ i, a = Pi.single i 1 := by
  classical
  unfold lowM
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩

lemma lowM_down {q : ℕ} : ∀ a ∈ lowM q, ∀ b, (∀ v, b v ≤ a v) → b ∈ lowM q := by
  classical
  intro a ha b hb
  rw [lowM_mem] at ha ⊢
  rcases ha with rfl | ⟨i, rfl⟩
  · left; funext v; have := hb v; simp at this; simp [this]
  · by_cases hbi : b i = 0
    · left
      funext v
      by_cases hv : v = i
      · subst hv; simpa using hbi
      · have := hb v; simp [Pi.single_apply, hv] at this; simp [this]
    · right
      refine ⟨i, ?_⟩
      funext v
      by_cases hv : v = i
      · subst hv; have := hb v; simp at this; simp; omega
      · have := hb v; simp [Pi.single_apply, hv] at this; simp [Pi.single_apply, hv, this]

lemma lowM_deg {q : ℕ} : ∀ a ∈ lowM q, degree a ≤ 1 := by
  intro a ha
  rw [lowM_mem] at ha
  rcases ha with rfl | ⟨i, rfl⟩
  · simp [degree_zero']
  · simp [degree_single]

lemma lowM_card0 {q : ℕ} : ((lowM q).filter fun a => degree a = 0).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_singleton, lowM_mem]
  constructor
  · rintro ⟨rfl | ⟨i, rfl⟩, h⟩
    · rfl
    · simp [degree_single] at h
  · rintro rfl; exact ⟨Or.inl rfl, degree_zero'⟩

lemma lowM_card1 {q : ℕ} : ((lowM q).filter fun a => degree a = 1).card = q := by
  classical
  have : ((lowM q).filter fun a => degree a = 1) =
      Finset.univ.image fun i : Fin q => (Pi.single i 1 : Fin q → ℕ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, lowM_mem]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, h⟩
      · simp [degree_zero'] at h
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, degree_single i⟩
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := congrFun hij i
    by_contra hne
    simp [Pi.single_apply, Ne.symm hne] at this

/-- The unit circle minus any point is preconnected (via stereographic projection). -/
lemma sphere1_compl_preconnected (y : Sphere 1) :
    IsPreconnected ({y}ᶜ : Set (Sphere 1)) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) := ⟨by simp⟩
  have h := (isPreconnected_univ : IsPreconnected (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))).image
    (stereographic' 1 y).symm ((stereographic' 1 y).symm.continuousOn.mono
      (by simp [stereographic'_target]))
  have key : (stereographic' 1 y).symm '' (stereographic' 1 y).target = {y}ᶜ := by
    simpa [stereographic'_source] using (stereographic' 1 y).symm_image_target_eq_source
  rw [stereographic'_target] at key
  rwa [key] at h

/-- A triangulated circle has at least `3` vertices: the segment is not homeomorphic
to the circle, since removing its midpoint disconnects it. -/
lemma vertices_ge_one {m : ℕ} (X' : Complex m) (hX : PureComplex X' 1)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere 1)) : 3 ≤ m := by
  obtain ⟨e⟩ := hhom
  obtain ⟨s, hs, hcard⟩ := hX.2.2.2.1
  have hm2 : 2 ≤ m := by
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    omega
  by_contra hlt
  have hm : m = 2 := by omega
  subst hm
  have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  have hall : ∀ t, X' t := fun t => hX.2.2.1 t s (hsu ▸ Finset.subset_univ t) hs
  have hmem : ∀ x : Fin 2 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → x 0 + x 1 = 1 → x ∈ realization X' := by
    intro x h0 h1 hx
    unfold realization
    refine ⟨fun v => by fin_cases v <;> assumption, by simpa [Fin.sum_univ_two] using hx, hall _⟩
  have hsum : ∀ r : ↥(realization X'), (r : Fin 2 → ℝ) 0 + (r : Fin 2 → ℝ) 1 = 1 := by
    intro r
    have := r.2
    unfold realization at this
    simpa [Fin.sum_univ_two] using this.2.1
  let p : ↥(realization X') := ⟨![1/2, 1/2], hmem _ (by norm_num) (by norm_num) (by norm_num)⟩
  let a : ↥(realization X') := ⟨![1, 0], hmem _ (by norm_num) (by norm_num) (by norm_num)⟩
  let b : ↥(realization X') := ⟨![0, 1], hmem _ (by norm_num) (by norm_num) (by norm_num)⟩
  have hconn : IsPreconnected (e.symm '' ({e p}ᶜ)) :=
    (sphere1_compl_preconnected (e p)).image _ e.symm.continuous.continuousOn
  have hap : a ≠ p := by
    intro h
    have := congrArg (fun r : ↥(realization X') => (r : Fin 2 → ℝ) 0) h
    norm_num [a, p] at this
  have hbp : b ≠ p := by
    intro h
    have := congrArg (fun r : ↥(realization X') => (r : Fin 2 → ℝ) 0) h
    simp [b, p] at this
  have ha : a ∈ e.symm '' ({e p}ᶜ) :=
    ⟨e a, fun h => hap (e.injective h), e.symm_apply_apply a⟩
  have hb : b ∈ e.symm '' ({e p}ᶜ) :=
    ⟨e b, fun h => hbp (e.injective h), e.symm_apply_apply b⟩
  have hf : ContinuousOn (fun r : ↥(realization X') => (r : Fin 2 → ℝ) 0)
      (e.symm '' ({e p}ᶜ)) :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousOn
  have hiv := hconn.intermediate_value hb ha hf
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc ((b : Fin 2 → ℝ) 0) ((a : Fin 2 → ℝ) 0) := by
    simp [a, b]
    norm_num
  obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := hiv hhalf
  apply hy
  have hrp : e.symm y = p := by
    apply Subtype.ext
    funext i
    have h2 := hsum (e.symm y)
    simp only at hr
    fin_cases i
    · simp [p, hr]
    · simp [p]
      linarith
  rw [← hrp, e.apply_symm_apply]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c371604fa4b62b0ac4535b01b72cca84ace9bd10/proofs/mo-362194.lean#L557-L583 (via LTS Wiki)
lemma moCircleObstruction : ¬ ContractibleSpace Circle := by
  intro hc
  obtain ⟨z, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Circle).mp hc
  obtain ⟨r, hr⟩ := Circle.exp_surjective z
  let G := H.symm
  have h0 (a : Circle) : G.toContinuousMap (0, a) = Circle.exp ((ContinuousMap.const Circle r) a) := by
    change G (0, a) = Circle.exp r
    rw [G.apply_zero, hr]
    rfl
  let s := Circle.isCoveringMap_exp.liftHomotopy G.toContinuousMap (ContinuousMap.const Circle r) h0
  let f : ℝ → ℝ := fun x => s (1, Circle.exp x)
  have hf : Continuous f := s.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
  have he (x : ℝ) : Circle.exp (f x) = Circle.exp x := by
    have hh := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G.toContinuousMap
      (ContinuousMap.const Circle r) h0) (1, Circle.exp x)
    exact hh.trans (G.apply_one (Circle.exp x))
  have ha (x : ℝ) : Circle.exp (x + f 0) = Circle.exp x := by
    rw [Circle.exp_add, he, Circle.exp_zero, mul_one]
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq hf (continuous_id.add continuous_const)
    (funext fun x => (he x).trans (ha x).symm) 0 (zero_add (f 0)).symm
  have hper : f (2 * Real.pi) = f 0 := by
    change s (1, Circle.exp (2 * Real.pi)) = s (1, Circle.exp 0)
    rw [Circle.exp_zero]
    simpa using congrArg (fun z : Circle => s (1, z)) (Circle.exp_int_mul_two_pi 1)
  have hh := congrFun h (2 * Real.pi)
  change f (2 * Real.pi) = 2 * Real.pi + f 0 at hh
  linarith [Real.pi_pos]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c371604fa4b62b0ac4535b01b72cca84ace9bd10/proofs/mo-362194.lean#L585-L601 (via LTS Wiki)
lemma moCircleRetraction {Y : Type*} [TopologicalSpace Y]
    (i : C(Circle, Y)) (r : C(Y, Circle)) (hr : ∀ z, r (i z) = z)
    (hy : ContractibleSpace Y) : False := by
  apply moCircleObstruction
  apply (contractible_iff_id_nullhomotopic Circle).mpr
  obtain ⟨y, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp hy
  refine ⟨r y, ⟨⟨⟨fun p => r (H (p.1, i p.2)), ?_⟩, ?_, ?_⟩⟩⟩
  · exact r.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (i.continuous.comp continuous_snd)))
  · intro z
    change r (H (0, i z)) = z
    rw [H.apply_zero]
    exact hr z
  · intro z
    change r (H (1, i z)) = r y
    rw [H.apply_one]
    rfl

/-- The unit-circle point in the direction of a nonzero complex number. -/
noncomputable def toCirc (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    show z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), div_self hn]⟩

/-- Planar coordinate of a point of the triangle, centred at the barycentre. -/
noncomputable def zc (x : Fin 3 → ℝ) : ℂ := ((x 0 - 1 / 3 : ℝ) : ℂ) + ((x 1 - x 2 : ℝ) : ℂ) * Complex.I

lemma zc_continuous : Continuous zc := by
  unfold zc
  fun_prop

lemma zc_eq_zero {x : Fin 3 → ℝ} (hs : x 0 + x 1 + x 2 = 1) (hz : zc x = 0) :
    x = fun _ => 1 / 3 := by
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [zc] at h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- A triangulated `2`-sphere has at least `4` vertices: otherwise its realization is the
full triangle `T`, and `T` minus its barycentre would be homeomorphic to the plane (the
sphere minus a point), hence contractible, while it retracts onto a circle. -/
lemma vertices_ge_two {m : ℕ} (X' : Complex m) (hX : PureComplex X' 2)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere 2)) : 4 ≤ m := by
  obtain ⟨e⟩ := hhom
  obtain ⟨s, hs, hcard⟩ := hX.2.2.2.1
  have hm3 : 3 ≤ m := by
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    omega
  by_contra hlt
  have hm : m = 3 := by omega
  subst hm
  have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  have hall : ∀ t, X' t := fun t => hX.2.2.1 t s (hsu ▸ Finset.subset_univ t) hs
  have hmem : ∀ x : Fin 3 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 → x 0 + x 1 + x 2 = 1 →
      x ∈ realization X' := by
    intro x h0 h1 h2 hx
    unfold realization
    refine ⟨fun v => by fin_cases v <;> assumption, by simpa [Fin.sum_univ_three] using hx,
      hall _⟩
  have hsum : ∀ r : ↥(realization X'),
      (r : Fin 3 → ℝ) 0 + (r : Fin 3 → ℝ) 1 + (r : Fin 3 → ℝ) 2 = 1 := by
    intro r
    have := r.2
    unfold realization at this
    simpa [Fin.sum_univ_three] using this.2.1
  let p : ↥(realization X') :=
    ⟨fun _ => 1 / 3, hmem _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  -- the punctured triangle
  let Y := {x : ↥(realization X') // x ≠ p}
  have hzY : ∀ y : Y, zc (y.1 : Fin 3 → ℝ) ≠ 0 := by
    intro y hz
    apply y.2
    apply Subtype.ext
    exact zc_eq_zero (hsum y.1) hz
  -- retraction onto the circle
  let r : C(Y, Circle) := ⟨fun y => toCirc (zc (y.1 : Fin 3 → ℝ)) (hzY y), by
    apply Continuous.subtype_mk
    have hc : Continuous fun y : Y => zc (y.1 : Fin 3 → ℝ) :=
      zc_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc))
      (fun y => by simpa using hzY y)⟩
  -- a small circle around the barycentre
  let pt : Circle → Fin 3 → ℝ := fun w =>
    ![1 / 3 + (w : ℂ).re / 6, 1 / 3 + (-(w : ℂ).re + (w : ℂ).im) / 12,
      1 / 3 + (-(w : ℂ).re - (w : ℂ).im) / 12]
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 ∧ |(w : ℂ).im| ≤ 1 := by
    intro w
    have hw : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    exact ⟨hw ▸ Complex.abs_re_le_norm _, hw ▸ Complex.abs_im_le_norm _⟩
  have hptmem : ∀ w, pt w ∈ realization X' := by
    intro w
    obtain ⟨h1, h2⟩ := hbd w
    rw [abs_le] at h1 h2
    apply hmem <;> simp [pt] <;> linarith
  have hptne : ∀ w, (⟨pt w, hptmem w⟩ : ↥(realization X')) ≠ p := by
    intro w h
    have h0 := congrArg (fun x : ↥(realization X') => (x : Fin 3 → ℝ) 0) h
    have h1 := congrArg (fun x : ↥(realization X') => (x : Fin 3 → ℝ) 1) h
    simp [pt, p] at h0 h1
    have hw : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hre : (w : ℂ).re = 0 := by linarith
    have him : (w : ℂ).im = 0 := by linarith
    have : (w : ℂ) = 0 := Complex.ext (by simpa using hre) (by simpa using him)
    rw [this, norm_zero] at hw
    norm_num at hw
  let i : C(Circle, Y) := ⟨fun w => ⟨⟨pt w, hptmem w⟩, hptne w⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hre : Continuous fun w : Circle => (w : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun w : Circle => (w : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    refine continuous_pi fun k => ?_
    fin_cases k
    · simp [pt]; fun_prop
    · simp [pt]; fun_prop
    · simp [pt]; fun_prop⟩
  have hri : ∀ w, r (i w) = w := by
    intro w
    have hz : zc (pt w) = (1 / 6 : ℂ) * (w : ℂ) := by
      apply Complex.ext <;> simp [zc, pt] <;> ring
    apply Subtype.ext
    show zc (pt w) / (‖zc (pt w)‖ : ℂ) = (w : ℂ)
    rw [hz, norm_mul]
    have hw : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [hw]
    norm_num
  -- the punctured triangle is contractible
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  let st := stereographic' 2 (e p)
  have e1 : Y ≃ₜ ↥({e p}ᶜ : Set (Sphere 2)) :=
    e.subtype (fun x => by simp [e.injective.eq_iff])
  have e2 : ↥({e p}ᶜ : Set (Sphere 2)) ≃ₜ ↥st.source :=
    Homeomorph.setCongr (stereographic'_source (e p)).symm
  have e3 : ↥st.target ≃ₜ ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Homeomorph.setCongr (stereographic'_target (e p))
  haveI : ContractibleSpace ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_univ.contractibleSpace ⟨0, trivial⟩
  have hY : ContractibleSpace Y :=
    (e1.trans (e2.trans (st.toHomeomorphSourceTarget.trans e3))).contractibleSpace
  exact moCircleRetraction i r hri hY

open Polynomial in
lemma one_sub_X_pow_coeff_two (e : ℕ) :
    (((1 : Polynomial ℤ) - X) ^ e).coeff 2 = (e.choose 2 : ℤ) := by
  induction e with
  | zero => simp [coeff_one]
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_X,
      ← show (2 : ℕ) = 1 + 1 from rfl, ih, one_sub_X_pow_coeff_one, Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast
    ring

/-- Number of edges of the complex. -/
noncomputable def edges {m : ℕ} (X' : Complex m) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 2).card

lemma edges_le {m : ℕ} (X' : Complex m) : edges X' ≤ m.choose 2 := by
  classical
  unfold edges
  calc _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp [Finset.mem_powersetCard, hs.2]
    _ = m.choose 2 := by simp [Finset.card_powersetCard]

open Polynomial in
lemma hcoeff2 {m : ℕ} (X' : Complex m) (h0 : X' ∅) (h1 : ∀ i, X' {i}) (d : ℕ) (hd : 2 ≤ d) :
    (hPolynomial X' d).coeff 2 = (d.choose 2 : ℤ) - ((d : ℤ) - 1) * m + edges X' := by
  classical
  unfold hPolynomial
  rw [finset_sum_coeff, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : 3 ≤ d + 1))]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, term_coeff, term_coeff,
      term_coeff, if_pos (by norm_num), if_pos (by norm_num), if_pos (by norm_num)]
    simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
      one_sub_X_pow_coeff_zero, one_sub_X_pow_coeff_one, one_sub_X_pow_coeff_two, mul_one]
    have e0 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 0) = {∅} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨h0, rfl⟩
    have e1 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 1) =
        Finset.powersetCard 1 Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        exact ⟨h1 i, rfl⟩
    have c0 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 0).card = 1 := by
      rw [e0]; rfl
    have c1 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 1).card = m := by
      rw [e1, Finset.card_powersetCard]; simp
    have c2 : (Finset.univ.filter fun s : Finset (Fin m) => X' s ∧ s.card = 2).card =
        edges X' := by
      unfold edges; rfl
    rw [c0, c1, c2]
    have : (((d - 1 : ℕ)) : ℤ) = (d : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
    rw [this]
    push_cast
    ring
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [term_coeff, if_neg (by omega)]

lemma choose_two_mul (k : ℕ) : ((k.choose 2 : ℕ) : ℤ) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast at ih ⊢
    linarith

/-- Degree-two monomials in `q` variables, as count vectors of size-two multisets. -/
noncomputable def deg2 (q : ℕ) : Finset (Fin q → ℕ) := by
  classical
  exact Finset.univ.image fun s : Sym (Fin q) 2 => fun v => (s : Multiset (Fin q)).count v

lemma deg2_degree {q : ℕ} : ∀ a ∈ deg2 q, OMA.S_mo_240401.degree a = 2 := by
  classical
  intro a ha
  unfold deg2 at ha
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
  obtain ⟨s, rfl⟩ := ha
  unfold OMA.S_mo_240401.degree
  rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
  exact s.2

lemma deg2_card (q : ℕ) : (deg2 q).card = (q + 1).choose 2 := by
  classical
  unfold deg2
  rw [Finset.card_image_of_injective, Finset.card_univ, Sym.card_sym_eq_choose]
  · simp
  · intro s t hst
    apply Sym.coe_injective
    ext v
    exact congrFun hst v

lemma mem_lowM_of_degree_le {q : ℕ} (b : Fin q → ℕ) (hb : OMA.S_mo_240401.degree b ≤ 1) :
    b ∈ lowM q := by
  classical
  rw [lowM_mem]
  by_cases h : ∀ v, b v = 0
  · left; funext v; exact h v
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hle : ∀ v, b v ≤ OMA.S_mo_240401.degree b := fun v =>
      Finset.single_le_sum (fun x _ => Nat.zero_le (b x)) (Finset.mem_univ v)
    right
    refine ⟨i, ?_⟩
    funext v
    by_cases hv : v = i
    · subst hv
      have := hle v
      simp; omega
    · have hpair : b i + b v ≤ OMA.S_mo_240401.degree b := by
        have := Finset.sum_le_sum_of_subset (f := b) (Finset.subset_univ {i, v})
        rw [Finset.sum_pair (Ne.symm hv)] at this
        exact this
      simp [Pi.single_apply, hv]
      omega

/- The mod-two coboundary on finite vertex sets. We evaluate a subdivided
simplex on a cochain by coning the subdivision of its boundary to its centre.
This keeps track of parity without choosing orientations or ordering vertices. -/
namespace Mesh

open Finset
noncomputable section
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B]

abbrev Co (V : Type) := Finset V → ZMod 2

def d (f : Co A) (s : Finset A) : ZMod 2 :=
  ∑ x ∈ s, f (s.erase x)

def cone (a : A) (f : Co A) (s : Finset A) : ZMod 2 :=
  if a ∈ s then 0 else f (insert a s)

lemma twice (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

lemma d_add (f g : Co A) : d (f + g) = d f + d g := by
  ext s
  simp [d, sum_add_distrib]

lemma d_insert (f : Co A) {x : A} {s : Finset A} (hx : x ∉ s) :
    d f (insert x s) = f s + d (cone x f) s := by
  unfold d
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h : i ≠ x := by rintro rfl; contradiction
  rw [show cone x f (s.erase i) = f (insert x (s.erase i)) by simp [cone, hx]]
  congr 1
  ext z
  simp only [mem_erase, mem_insert]
  grind

lemma cone_d (x : A) (f : Co A) : cone x (d f) = f + d (cone x f) := by
  funext s
  rw [Pi.add_apply]
  by_cases h : x ∈ s
  · rw [show cone x (d f) s = 0 by simp [cone, h]]
    have he : d (cone x f) s = f s := by
      unfold d
      rw [sum_eq_single_of_mem x h]
      · simp [cone, insert_erase h]
      · intro i _ hi
        simp [cone, h, Ne.symm hi]
    rw [he, twice]
  · simp only [cone, if_neg h, d_insert f h]

lemma dd (f : Co A) (s : Finset A) : d (d f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [d]
  | @insert x s hx ih =>
    rw [d_insert _ hx, cone_d, d_add, Pi.add_apply, ih, add_zero, twice]

def pullAux (p : Finset A → B) : ℕ → Co B → Co A
  | 0, f, _ => f ∅
  | n + 1, f, s => d (pullAux p n (cone (p s) f)) s

def pull (p : Finset A → B) (f : Co B) (s : Finset A) :=
  pullAux p s.card f s

lemma pull_empty (p : Finset A → B) (f : Co B) : pull p f ∅ = f ∅ := rfl

lemma pull_step (p : Finset A → B) (f : Co B) {s : Finset A} (hs : s.Nonempty) :
    pull p f s = d (pull p (cone (p s) f)) s := by
  have hc : s.card = (s.card - 1) + 1 := by have := card_pos.mpr hs; omega
  unfold pull
  rw [hc, pullAux]
  unfold d
  apply sum_congr rfl
  intro x hx
  change _ = pullAux p (s.erase x).card _ _
  rw [card_erase_of_mem hx]

lemma pull_add (p : Finset A → B) (f g : Co B) : pull p (f + g) = pull p f + pull p g := by
  funext s
  induction s using Finset.strongInductionOn generalizing f g with
  | _ s ih =>
    rw [Pi.add_apply]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rfl
    rw [pull_step _ _ hs, pull_step p f hs, pull_step p g hs]
    have e : cone (p s) (f + g) = cone (p s) f + cone (p s) g := by
      funext t
      simp only [cone, Pi.add_apply]
      split <;> simp
    rw [e]
    unfold d
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => ih _ (erase_ssubset hx) (cone (p s) f) (cone (p s) g)

lemma pull_d (p : Finset A → B) (f : Co B) : pull p (d f) = d (pull p f) := by
  funext s
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [pull_empty, d]
    rw [pull_step _ _ hs, cone_d, pull_add, d_add, Pi.add_apply]
    suffices d (pull p (d (cone (p s) f))) s = d (d (pull p (cone (p s) f))) s by
      rw [this, dd, add_zero]
    unfold d
    exact sum_congr rfl fun x hx => ih _ (erase_ssubset hx) _

/-- A nonzero value after subdivision comes from a flag of nonempty faces. -/
lemma flag_of_pull {p : Finset A → B} {f : Co B} {s : Finset A}
    (h : pull p f s ≠ 0) :
    ∃ t : Finset (Finset A), f (t.image p) ≠ 0 ∧ (t.image p).card = s.card ∧
      (∀ u ∈ t, u.Nonempty ∧ u ⊆ s) ∧ (∀ u ∈ t, ∀ v ∈ t, u ⊆ v ∨ v ⊆ u) := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simpa [pull_empty] using h, by simp, by simp, by simp⟩
    rw [pull_step _ _ hs, d] at h
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ s, pull p (cone (p s) f) (s.erase x) ≠ 0 := by
      by_contra! hn
      exact h (sum_eq_zero hn)
    obtain ⟨t, ht, hc, ha, hb⟩ := ih _ (erase_ssubset hx) hx'
    have hn : p s ∉ t.image p := by
      intro hin
      exact ht (if_pos hin)
    rw [cone, if_neg hn] at ht
    have lt (u) (hu : u ∈ t) : u ⊆ s := (ha u hu).2.trans (erase_subset _ _)
    refine ⟨insert s t, ?_, ?_, ?_, ?_⟩
    · rwa [image_insert]
    · rw [image_insert, card_insert_of_notMem hn, hc, card_erase_of_mem hx]
      have := card_pos.mpr hs
      omega
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hs, Subset.rfl⟩
      · exact ⟨(ha u hu).1, lt u hu⟩
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact Or.inl Subset.rfl
      · exact Or.inr (lt _ hv')
      · exact Or.inl (lt _ hu')
      · exact hb _ hu' _ hv'

/-- A map commuting with the coboundary and carried by the identity on faces
is the identity, by induction on dimension. -/
lemma carried (T : Co A → Co A) (hadd : ∀ f g, T (f + g) = T f + T g)
    (hd : ∀ f, T (d f) = d (T f)) (he : ∀ f, T f ∅ = f ∅)
    (s : Finset A) (hs : ∀ t ⊆ s, ∀ f, T f t ≠ 0 → f t ≠ 0) (f : Co A) :
    T f s = f s := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact he f
    have hc : d (cone x f) s = f s := by
      have h := congrFun (cone_d x f) s
      rw [Pi.add_apply, cone, if_pos hx] at h
      exact add_left_cancel (h.symm.trans (twice _).symm)
    have hzero : T (f + d (cone x f)) s = 0 := by
      by_contra h
      exact hs s Subset.rfl _ h (by rw [Pi.add_apply, hc, twice])
    have heq : d (T (cone x f)) s = d (cone x f) s := by
      apply sum_congr rfl
      intro i hi
      exact ih _ (erase_ssubset hi) (fun t ht => hs t (ht.trans (erase_subset i s))) _
    rw [hadd, hd, Pi.add_apply, heq, hc] at hzero
    exact add_right_cancel (hzero.trans (twice (f s)).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def center (s : Finset E) : E := (s.card : ℝ)⁻¹ • ∑ x ∈ s, x

lemma center_mem {K : Set E} (hK : Convex ℝ K) {s : Finset E} (hs : s.Nonempty)
    (h : ∀ x ∈ s, x ∈ K) : center s ∈ K := by
  have hp : 0 < s.card := card_pos.mpr hs
  simpa [Finset.centerMass, center] using
    hK.centerMass_mem (t := s) (w := fun _ => (1 : ℝ)) (z := fun x => x)
      (by intros; exact zero_le_one) (by simp [hp]) h

def ratio (m : ℕ) : ℝ := (m : ℝ) / (m + 1)

def small (s : Finset E) (r : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r

lemma center_dist {s : Finset E} {x : E} (hx : x ∈ s) {m : ℕ}
    (hc : s.card ≤ m + 1) {r : ℝ} (hr : 0 ≤ r) (hd : small s r) :
    dist (center s) x ≤ r * ratio m := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have he : center s - x = (s.card : ℝ)⁻¹ • ∑ y ∈ s.erase x, (y - x) := by
    have hsum : (∑ y ∈ s.erase x, (y - x)) = ∑ y ∈ s, (y - x) := by
      simpa using add_sum_erase s (fun y => y - x) hx
    rw [hsum]
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      inv_smul_smul₀ hp.ne']
    rfl
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hb : ‖∑ y ∈ s.erase x, (y - x)‖ ≤ ((s.erase x).card : ℝ) * r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ s.erase x, r := by
        apply sum_le_sum
        intro y hy
        rw [← dist_eq_norm]
        exact hd _ (erase_subset _ _ hy) _ hx
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (s.card : ℝ)⁻¹)).trans
  rw [cast_card_erase_of_mem hx]
  have hc' : (s.card : ℝ) ≤ m + 1 := by exact_mod_cast hc
  unfold ratio
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc' hr]

lemma center_nested {s t : Finset E} (ht : t.Nonempty) (hts : t ⊆ s) {m : ℕ}
    (hc : s.card ≤ m + 1) {r : ℝ} (hr : 0 ≤ r) (hd : small s r) :
    dist (center t) (center s) ≤ r * ratio m := by
  apply Metric.mem_closedBall.mp
  apply center_mem (convex_closedBall _ _) ht
  intro x hx
  rw [Metric.mem_closedBall, dist_comm]
  exact center_dist (hts hx) hc hr hd

variable [DecidableEq E]

def subdivide : ℕ → Co E → Co E
  | 0, f => f
  | k + 1, f => pull center (subdivide k f)

lemma subdivide_empty (k : ℕ) (f : Co E) : subdivide k f ∅ = f ∅ := by
  induction k <;> simp [subdivide, pull_empty, *]

lemma subdivide_d (k : ℕ) (f : Co E) : subdivide k (d f) = d (subdivide k f) := by
  induction k <;> simp [subdivide, pull_d, *]

lemma subdivide_add (k : ℕ) (f g : Co E) :
    subdivide k (f + g) = subdivide k f + subdivide k g := by
  induction k <;> simp [subdivide, pull_add, *]

lemma refine_small {K : Set E} (hK : Convex ℝ K) {s : Finset E}
    (hs : ∀ x ∈ s, x ∈ K) {m : ℕ} (hc : s.card ≤ m + 1) {r : ℝ} (hr : 0 ≤ r)
    (hd : small s r) {k : ℕ} {f : Co E} (h : subdivide k f s ≠ 0) :
    ∃ t, f t ≠ 0 ∧ t.card = s.card ∧ (∀ x ∈ t, x ∈ K) ∧ small t (r * ratio m ^ k) := by
  induction k generalizing r s with
  | zero => exact ⟨s, h, rfl, hs, by simpa using hd⟩
  | succ k ih =>
    rw [subdivide] at h
    obtain ⟨t, ht, he, ha, hb⟩ := flag_of_pull h
    have hm : ∀ x ∈ t.image center, x ∈ K := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact center_mem hK (ha _ hu).1 fun y hy => hs _ ((ha _ hu).2 hy)
    have hh : small (t.image center) (r * ratio m) := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      have hnest (a b : Finset E) (h₁ : a ∈ t) (h₂ : b ∈ t) (h₃ : a ⊆ b) :
          dist (center a) (center b) ≤ r * ratio m :=
        center_nested (ha _ h₁).1 h₃ ((card_le_card (ha _ h₂).2).trans hc) hr
          fun x hx y hy => hd _ ((ha _ h₂).2 hx) _ ((ha _ h₂).2 hy)
      rcases hb _ hu _ hv with h' | h'
      · exact hnest _ _ hu hv h'
      · rw [dist_comm]; exact hnest _ _ hv hu h'
    rw [pow_succ', ← mul_assoc]
    have hp : 0 ≤ ratio m := by unfold ratio; positivity
    obtain ⟨u, hu, hu', hu'', hu₀⟩ := ih hm (he.trans_le hc) (mul_nonneg hr hp) hh ht
    exact ⟨u, hu, hu'.trans he, hu'', hu₀⟩

variable {m : ℕ}

def face (s : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∀ i, i ∉ s → x i = 0}

lemma convex_face (s : Finset (Fin m)) : Convex ℝ (face s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_stdSimplex _ _ hx.1 hy.1 ha hb hab,
    fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩

lemma simplex_dist {x y : Fin m → ℝ} (hx : x ∈ stdSimplex ℝ (Fin m))
    (hy : y ∈ stdSimplex ℝ (Fin m)) : dist x y ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  have hxi : x i ≤ 1 := hx.2 ▸ single_le_sum (fun j _ => hx.1 j) (mem_univ i)
  have hyi : y i ≤ 1 := hy.2 ▸ single_le_sum (fun j _ => hy.1 j) (mem_univ i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i, hy.1 i]

def vertex (s : Finset (Fin m)) : Fin m → ℝ :=
  if h : s.Nonempty then Pi.single h.choose 1 else 0

def fine (k : ℕ) (f : Co (Fin m → ℝ)) : Co (Fin m) :=
  pull vertex (subdivide k f)

lemma fine_d (k : ℕ) (f : Co (Fin m → ℝ)) : fine k (d f) = d (fine k f) := by
  rw [fine, subdivide_d, pull_d]; rfl

lemma fine_add (k : ℕ) (f g : Co (Fin m → ℝ)) :
    fine k (f + g) = fine k f + fine k g := by
  unfold fine
  rw [subdivide_add, pull_add]

lemma fine_witness {k : ℕ} {s : Finset (Fin m)} {f : Co (Fin m → ℝ)}
    (h : fine k f s ≠ 0) :
    ∃ t, f t ≠ 0 ∧ t.card = s.card ∧ (∀ x ∈ t, x ∈ face s) ∧ small t (ratio m ^ k) := by
  obtain ⟨u, hu, he, ha, _⟩ := flag_of_pull h
  have hv : ∀ x ∈ u.image vertex, x ∈ face s := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨hn, hs⟩ := ha _ hv
    rw [vertex, dif_pos hn]
    refine ⟨single_mem_stdSimplex _ _, ?_⟩
    intro i hi
    have hne : i ≠ hn.choose := by rintro rfl; exact hi (hs hn.choose_spec)
    simp [hne]
  have hm := card_le_univ s
  rw [Fintype.card_fin] at hm
  obtain ⟨t, ht, ht', hsub, hd⟩ := refine_small (convex_face s) hv
    (m := m) (by omega) zero_le_one
    (fun _ hx _ hy => simplex_dist (hv _ hx).1 (hv _ hy).1) hu
  exact ⟨t, ht, ht'.trans he, hsub, by simpa using hd⟩

def pick (c : E → B) (t : Finset E) : B :=
  if h : t.Nonempty then c h.choose else c 0

omit [NormedSpace ℝ E] in
lemma pick_witness {c : E → B} {f : Co B} {s : Finset E}
    (h : pull (pick c) f s ≠ 0) :
    ∃ t, f t ≠ 0 ∧ t.card = s.card ∧ ∀ i ∈ t, ∃ x ∈ s, c x = i := by
  obtain ⟨t, ht, hc, ha, _⟩ := flag_of_pull h
  refine ⟨_, ht, hc, ?_⟩
  intro i hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨hne, hs⟩ := ha _ hu
  exact ⟨hne.choose, hs hne.choose_spec, by rw [pick, dif_pos hne]⟩

lemma fine_identity (c : (Fin m → ℝ) → Fin m) (k : ℕ) (s : Finset (Fin m))
    (hc : ∀ x ∈ face s, x (c x) ≠ 0) (f : Co (Fin m)) :
    fine k (pull (pick c) f) s = f s := by
  apply carried (fun g => fine k (pull (pick c) g)) _ _ _ s _ f
  · intro g h
    rw [pull_add, fine_add]
  · intro g
    rw [pull_d, fine_d]
  · intro g
    rw [fine, pull_empty, subdivide_empty, pull_empty]
  · intro t ht g hg
    obtain ⟨u, hu, hu', ha, _⟩ := fine_witness hg
    obtain ⟨v, hv, hv', hb⟩ := pick_witness hu
    have hsub : v ⊆ t := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := hb _ hi
      have hxs : x ∈ face s := ⟨(ha _ hx).1, fun j hj =>
        (ha _ hx).2 j (fun h => hj (ht h))⟩
      by_contra hn
      exact hc x hxs ((ha _ hx).2 _ hn)
    rwa [← eq_of_subset_of_card_le hsub (hv'.trans hu').ge]

lemma sperner (c : (Fin m → ℝ) → Fin m)
    (hc : ∀ x ∈ stdSimplex ℝ (Fin m), x (c x) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (Fin m → ℝ), (∀ x ∈ t, x ∈ stdSimplex ℝ (Fin m)) ∧
      (∀ i, ∃ x ∈ t, c x = i) ∧ ∀ x ∈ t, ∀ y ∈ t, dist x y < ε := by
  have hr : ratio m < 1 := by
    unfold ratio
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr
  let f : Co (Fin m) := fun s => if s = univ then 1 else 0
  have ht : fine k (pull (pick c) f) univ ≠ 0 := by
    rw [fine_identity c k _ (fun x hx => hc _ hx.1)]
    simp [f]
  obtain ⟨t, ht', _, ha, hb⟩ := fine_witness ht
  obtain ⟨s, hs, _, hcs⟩ := pick_witness ht'
  have he : s = univ := by simpa [f] using hs
  subst s
  exact ⟨t, fun _ hx => (ha _ hx).1, fun i => hcs _ (mem_univ i),
    fun _ hx _ hy => (hb _ hx _ hy).trans_lt hk⟩

/-- Fixed point theorem on the standard simplex. At every nonfixed point
choose a decreasing coordinate. An increasing coordinate on a whole small
ball rules out the fully labelled simplex supplied by the parity argument. -/
lemma fixed [Nonempty (Fin m)] (f : C(↥(stdSimplex ℝ (Fin m)), ↥(stdSimplex ℝ (Fin m)))) :
    ∃ x, f x = x := by
  let S := ↥(stdSimplex ℝ (Fin m))
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_stdSimplex _ _)
  by_contra! hn
  have move (x y : S) (h : x ≠ y) : ∃ i, x.val i < y.val i := by
    by_contra! hle
    apply h
    apply Subtype.ext
    funext i
    exact ((sum_eq_sum_iff_of_le (s := univ) (f := y.val) (g := x.val)
      (fun j _ => hle j)).mp (y.property.2.trans x.property.2.symm) i (mem_univ i)).symm
  choose label hlabel using fun x : S => move (f x) x (hn x)
  let c : (Fin m → ℝ) → Fin m := fun x =>
    if hx : x ∈ stdSimplex ℝ (Fin m) then label ⟨x, hx⟩ else Classical.arbitrary _
  let U : Fin m → Set S := fun i => {x | x.val i < (f x).val i}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_subtype_val)
      ((continuous_apply i).comp (continuous_subtype_val.comp f.continuous))
  have hcov : Set.univ ⊆ ⋃ i, U i := fun x _ =>
    Set.mem_iUnion.mpr (move x (f x) (hn x).symm)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hcov
  have hc : ∀ x ∈ stdSimplex ℝ (Fin m), x (c x) ≠ 0 := by
    intro x hx
    rw [show c x = label ⟨x, hx⟩ by simp [c, hx]]
    exact ((f ⟨x, hx⟩).property.1 _ |>.trans_lt (hlabel ⟨x, hx⟩)).ne'
  obtain ⟨t, ht, hall, hd⟩ := sperner c hc hε
  obtain ⟨x, hx, _⟩ := hall (Classical.arbitrary _)
  obtain ⟨i, hi⟩ := hball ⟨x, ht _ hx⟩ trivial
  obtain ⟨y, hy, hcy⟩ := hall i
  have hinc : y i < (f ⟨y, ht _ hy⟩).val i :=
    hi (show (⟨y, ht _ hy⟩ : S) ∈ Metric.ball _ ε from hd y hy x hx)
  have hdec := hlabel ⟨y, ht _ hy⟩
  rw [show label ⟨y, ht _ hy⟩ = i by simpa [c, ht _ hy] using hcy] at hdec
  exact (not_lt_of_ge hdec.le) hinc

lemma vertices {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) : n + 2 ≤ m := by
  obtain ⟨e⟩ := hhom
  obtain ⟨s, hs, hcard⟩ := hX.2.2.2.1
  have hm := card_le_univ s
  rw [Fintype.card_fin] at hm
  by_contra hlt
  have heq : s = univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
  have hall : ∀ t, X' t := fun t => hX.2.2.1 t s (heq ▸ subset_univ t) hs
  have hset : stdSimplex ℝ (Fin m) = realization X' := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2, hall _⟩, fun h => ⟨h.1, h.2.1⟩⟩
  let a := (Homeomorph.setCongr hset).trans e
  let antipode : Sphere n → Sphere n := fun z =>
    ⟨-z.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp z.2)⟩
  have hcont : Continuous antipode := continuous_subtype_val.neg.subtype_mk _
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx⟩ := fixed (m := m) ⟨fun y => a.symm (antipode (a y)),
    a.symm.continuous.comp (hcont.comp a.continuous)⟩
  have he : antipode (a x) = a x := a.symm.injective (hx.trans (a.symm_apply_apply x).symm)
  have hn : -(a x).val = (a x).val := congrArg Subtype.val he
  have hz : (2 : ℝ) • (a x).val = 0 := by
    rw [two_smul]
    simpa only [hn] using neg_add_cancel (a x).val
  have hzero : (a x).val = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hnorm := mem_sphere_zero_iff_norm.mp (a x).2
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

end

end Mesh

/-- Apply the fixed point argument in dimensions three and four. -/
lemma vertices_ge_mid {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    n + 2 ≤ m := by
  exact Mesh.vertices X' hX hhom

namespace Mesh

open Finset
noncomputable section
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- A cochain homotopy between two choices of vertices on the same flags. -/
def bridgeAux (p q : Finset A → B) : ℕ → Co B → Co A
  | 0, _, _ => 0
  | n+1, f, s => pull q (cone (p s) f) s + d (bridgeAux p q n (cone (p s) f)) s

def bridge (p q : Finset A → B) (f : Co B) (s : Finset A) :=
  bridgeAux p q s.card f s

lemma bridge_step (p q : Finset A → B) (f : Co B) {s : Finset A} (hs : s.Nonempty) :
    bridge p q f s = pull q (cone (p s) f) s + d (bridge p q (cone (p s) f)) s := by
  have hc : s.card = (s.card - 1) + 1 := by have := card_pos.mpr hs; omega
  unfold bridge
  rw [hc, bridgeAux]
  congr 1
  apply sum_congr rfl
  intro x hx
  change _ = bridgeAux p q (s.erase x).card _ _
  rw [card_erase_of_mem hx]

lemma bridge_add (p q : Finset A → B) (f g : Co B) :
    bridge p q (f + g) = bridge p q f + bridge p q g := by
  funext s
  induction s using Finset.strongInductionOn generalizing f g with
  | _ s ih =>
    rw [Pi.add_apply]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · change (0 : ZMod 2) = 0 + 0
      simp
    rw [bridge_step _ _ _ hs, bridge_step p q f hs, bridge_step p q g hs]
    have e : cone (p s) (f + g) = cone (p s) f + cone (p s) g := by
      funext t
      simp only [cone, Pi.add_apply]
      split <;> simp
    rw [e, pull_add, Pi.add_apply, add_add_add_comm
      (pull q (cone (p s) f) s) (d _ s) (pull q (cone (p s) g) s)]
    congr 1
    unfold d
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => ih _ (erase_ssubset hx) _ _

lemma bridge_d (p q : Finset A → B) (f : Co B) (s : Finset A) :
    bridge p q (d f) s = pull p f s + pull q f s + d (bridge p q f) s := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [pull_empty, pull_empty, twice, d, sum_empty, add_zero]
      rfl
    let g := cone (p s) f
    have h : d (bridge p q (d g)) s =
        d (pull p g + pull q g + d (bridge p q g)) s := by
      apply sum_congr rfl
      intro x hx
      exact ih _ (erase_ssubset hx) g
    rw [d_add, d_add, Pi.add_apply, Pi.add_apply, dd, add_zero] at h
    rw [bridge_step _ _ _ hs, cone_d, bridge_add, d_add, Pi.add_apply, pull_add,
      Pi.add_apply, pull_d, h, pull_step p f hs]
    change pull q f s + d (pull q g) s + (d (bridge p q f) s +
      (d (pull p g) s + d (pull q g) s)) = _
    rw [show ∀ a b c e : ZMod 2, a + b + (c + (e + b)) = e + a + c from
      fun a b c e => by
        calc
          _ = e + a + c + (b + b) := by ac_rfl
          _ = _ := by rw [twice, add_zero]]

lemma bridge_zero {E : Type} [NormedAddCommGroup E] [DecidableEq E]
    (p q : E → B) {s : Finset E} {f : Co B} {W : Finset B}
    (hp : ∀ x ∈ s, p x ∈ W) (hq : ∀ x ∈ s, q x ∈ W) (hf : ∀ u ⊆ W, f u = 0) :
    bridge (pick p) (pick q) f s = 0 := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rfl
    rw [bridge_step _ _ _ hs]
    have hcone : ∀ u ⊆ W, cone (pick p s) f u = 0 := by
      intro u hu
      rw [cone, pick, dif_pos hs]
      split
      · rfl
      · exact hf _ (insert_subset (hp _ hs.choose_spec) hu)
    have hq0 : pull (pick q) (cone (pick p s) f) s = 0 := by
      by_contra h
      obtain ⟨t, ht, _, ha⟩ := pick_witness h
      apply ht
      apply hcone
      intro i hi
      obtain ⟨x, hx, rfl⟩ := ha _ hi
      exact hq x hx
    rw [hq0, zero_add, d]
    apply sum_eq_zero
    intro i hi
    exact ih _ (erase_ssubset hi) (fun x hx => hp _ (erase_subset _ _ hx))
      (fun x hx => hq _ (erase_subset _ _ hx)) hcone

variable {m : ℕ}

def Down (K : Complex m) : Prop := ∀ ⦃s t⦄, s ⊆ t → K t → K s

def Acyclic (K : Complex m) : Prop :=
  ∀ f : Co (Fin m), (∀ s, K s → d f s = 0) →
    ∃ g : Co (Fin m), ∀ s, K s → d g s = f s

lemma face_real {K : Complex m} (hK : Down K) {s : Finset (Fin m)}
    (hs : K s) {x : Fin m → ℝ} (hx : x ∈ face s) : x ∈ realization K := by
  refine ⟨hx.1.1, hx.1.2, hK ?_ hs⟩
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (hx.2 i hn)

lemma compact_real {K : Complex m} (hK : Down K) : IsCompact (realization K) := by
  have he : realization K = ⋃ s : {s // K s}, face s.val := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨⟨_, h.2.2⟩, ⟨h.1, h.2.1⟩, ?_⟩
      intro i hi
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ i, hn⟩)
    · rintro ⟨s, hs⟩
      exact face_real hK s.2 hs
  rw [he]
  apply isCompact_iUnion
  intro s
  have he' : face s.val = stdSimplex ℝ (Fin m) ∩
      ⋂ i : {i // i ∉ s.val}, {x : Fin m → ℝ | x i.val = 0} := by
    ext x
    simp [face]
  rw [he']
  exact (isCompact_stdSimplex _ _).inter_right
    (isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const)

abbrev Lab (m : ℕ) := (Fin m → ℝ) → Fin m

def mapped (k : ℕ) (p : Lab m) (f : Co (Fin m)) := fine k (pull (pick p) f)

lemma mapped_add (k : ℕ) (p : Lab m) (f g : Co (Fin m)) :
    mapped k p (f + g) = mapped k p f + mapped k p g := by
  unfold mapped
  rw [pull_add, fine_add]

lemma mapped_d (k : ℕ) (p : Lab m) (f : Co (Fin m)) :
    mapped k p (d f) = d (mapped k p f) := by
  unfold mapped
  rw [pull_d, fine_d]

lemma mapped_constant {K : Complex m} (hK : Down K) {k : ℕ} {p : Lab m}
    {W : Finset (Fin m)} (hW : K W) (hne : W.Nonempty)
    (hp : ∀ x ∈ realization K, p x ∈ W) {f : Co (Fin m)} (hf : ∀ s, K s → d f s = 0) :
    ∃ g : Co (Fin m), ∀ s, K s → d g s = mapped k p f s := by
  obtain ⟨i, hi⟩ := hne
  refine ⟨mapped k p (cone i f), ?_⟩
  intro s hs
  have hz : mapped k p (cone i (d f)) s = 0 := by
    by_contra h
    obtain ⟨u, hu, _, ha, _⟩ := fine_witness h
    obtain ⟨v, hv, _, hb⟩ := pick_witness hu
    have hvw : v ⊆ W := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := hb _ hj
      exact hp _ (face_real hK hs (ha _ hx))
    apply hv
    rw [cone]
    split
    · rfl
    · exact hf _ (hK (insert_subset hi hvw) hW)
  rw [cone_d, mapped_add, mapped_d, Pi.add_apply] at hz
  exact add_left_cancel (hz.trans (twice _).symm)

lemma mapped_move {K : Complex m} (hK : Down K) {k : ℕ} {p q : Lab m}
    (hpq : ∀ u : Finset (Fin m → ℝ), u.Nonempty → (∀ x ∈ u, x ∈ realization K) →
      small u (ratio m ^ k) → ∃ W, K W ∧ (∀ x ∈ u, p x ∈ W) ∧ (∀ x ∈ u, q x ∈ W))
    {f : Co (Fin m)} (hf : ∀ s, K s → d f s = 0)
    (h : ∃ g : Co (Fin m), ∀ s, K s → d g s = mapped k p f s) :
    ∃ g : Co (Fin m), ∀ s, K s → d g s = mapped k q f s := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g + fine k (bridge (pick p) (pick q) f), ?_⟩
  intro s hs
  have hz : fine k (bridge (pick p) (pick q) (d f)) s = 0 := by
    by_contra h'
    obtain ⟨u, hu, _, ha, hb⟩ := fine_witness h'
    rcases u.eq_empty_or_nonempty with rfl | hn
    · exact hu rfl
    obtain ⟨W, hW, hp, hq⟩ := hpq u hn (fun _ hx => face_real hK hs (ha _ hx)) hb
    exact hu (bridge_zero p q hp hq (fun t ht => hf _ (hK ht hW)))
  rw [show bridge (pick p) (pick q) (d f) = _ from funext (bridge_d (pick p) (pick q) f)] at hz
  change fine k (pull (pick p) f + pull (pick q) f + d (bridge (pick p) (pick q) f)) s = 0 at hz
  rw [fine_add, fine_add, fine_d, Pi.add_apply, Pi.add_apply] at hz
  rw [d_add, Pi.add_apply, hg s hs]
  apply add_right_cancel (b := mapped k q f s)
  rw [add_right_comm]
  exact hz.trans (twice _).symm

open scoped unitInterval

/-- An open cover carried along a contraction gives a contraction on
simplicial cochains. A Lebesgue number works simultaneously at all times. -/
lemma acyclic_cover [Nonempty (Fin m)] {K : Complex m} (hK : Down K)
    (C : I × ↥(realization K) → Finset (Fin m))
    (hop : ∀ i, IsOpen {y | i ∈ C y}) (hne : ∀ y, (C y).Nonempty)
    (hface : ∀ y, K (C y))
    (hzero : ∀ x i, i ∈ C (0, x) → x.val i ≠ 0)
    (hone : ∃ W, K W ∧ W.Nonempty ∧ ∀ x, C (1, x) ⊆ W) : Acyclic K := by
  have : CompactSpace ↥(realization K) := isCompact_iff_compactSpace.mp (compact_real hK)
  let U := fun i => {y | i ∈ C y}
  have hcov : Set.univ ⊆ ⋃ i, U i := fun y _ => Set.mem_iUnion.mpr (hne y)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hop hcov
  choose label hlabel using fun y => hball y (Set.mem_univ _)
  let lab : I → Lab m := fun t x =>
    if hx : x ∈ realization K then label (t, ⟨x, hx⟩) else Classical.arbitrary _
  have close (t u : I) (htu : dist u t < ε) (x : Fin m → ℝ) (hx : x ∈ realization K)
      (y : ↥(realization K)) (hy : dist y.val x < ε) : lab t x ∈ C (u, y) := by
    simp only [lab, dif_pos hx]
    apply hlabel (t, ⟨x, hx⟩)
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt htu hy
  have self (t : I) (x) (hx : x ∈ realization K) : lab t x ∈ C (t, ⟨x, hx⟩) :=
    close t t (by simpa using hε) x hx ⟨x, hx⟩ (by simpa using hε)
  have hr : ratio m < 1 := by
    unfold ratio
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr
  intro f hf
  let G : Set I := {t | ∃ g : Co (Fin m), ∀ s, K s → d g s = mapped k (lab t) f s}
  have step (t u : I) (h : dist t u < ε) (ht : t ∈ G) : u ∈ G := by
    refine mapped_move hK ?_ hf ht
    intro b hne' hmem hd
    obtain ⟨y, hy⟩ := hne'
    let z : ↥(realization K) := ⟨y, hmem _ hy⟩
    exact ⟨C (t, z), hface _, fun x hx => close t t (by simpa using hε)
      x (hmem _ hx) z ((hd _ hy _ hx).trans_lt hk),
      fun x hx => close u t h x (hmem _ hx) z ((hd _ hy _ hx).trans_lt hk)⟩
  have hcl : IsClopen G := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro t ht
      exact ⟨ε, hε, fun u hu h' => ht (step u t hu h')⟩
    · apply Metric.isOpen_iff.mpr
      intro t ht
      exact ⟨ε, hε, fun u hu => step t u (by rw [dist_comm]; exact hu) ht⟩
  obtain ⟨W, hW, hw, hsub⟩ := hone
  have h1 : (1 : I) ∈ G :=
    mapped_constant hK hW hw (fun x hx => hsub _ (self 1 x hx)) hf
  have h0 : (0 : I) ∈ G := by rw [hcl.eq_univ ⟨1, h1⟩]; trivial
  obtain ⟨g, hg⟩ := h0
  refine ⟨g, fun s hs => (hg _ hs).trans (fine_identity (lab 0) k s ?_ f)⟩
  intro x hx
  have hx' := face_real hK hs hx
  exact hzero ⟨x, hx'⟩ _ (self 0 _ hx')

def costar (K : Complex m) (s : Finset (Fin m)) : Complex m :=
  fun t => K t ∧ ¬ s ⊆ t

lemma down_costar {K : Complex m} (hK : Down K) (s : Finset (Fin m)) :
    Down (costar K s) :=
  fun _ _ h ht => ⟨hK h ht.1, fun hs => ht.2 (hs.trans h)⟩

def bright (s : Finset (Fin m)) (x : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter fun i => 0 < x i ∧ (i ∉ s ∨ ∃ j ∈ s, x j < x i)

lemma bright_open {Y : Type} [TopologicalSpace Y] {g : Y → Fin m → ℝ}
    (hg : Continuous g) (s : Finset (Fin m)) (i : Fin m) :
    IsOpen {y | i ∈ bright s (g y)} := by
  have hi : Continuous fun y => g y i := (continuous_apply i).comp hg
  by_cases h : i ∈ s
  · have he : {y | i ∈ bright s (g y)} =
        {y | 0 < g y i} ∩ ⋃ j : {j // j ∈ s}, {y | g y j.val < g y i} := by
      ext y; simp [bright, h]
    rw [he]
    exact (isOpen_lt continuous_const hi).inter
      (isOpen_iUnion fun j => isOpen_lt ((continuous_apply j.val).comp hg) hi)
  · simpa [bright, h] using (isOpen_lt (continuous_const (y := (0 : ℝ))) hi)

lemma bright_face {K : Complex m} (hK : Down K) {s : Finset (Fin m)}
    (hs : s.Nonempty) (x : ↥(realization K)) : costar K s (bright s x.val) := by
  refine ⟨hK ?_ x.property.2.2, ?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.1.ne'⟩
  · intro hsub
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image x.val hs
    obtain ⟨j, hj, hlt⟩ := (mem_filter.mp (hsub hi)).2.2.resolve_left (not_not.mpr hi)
    exact not_lt_of_ge (hmin _ hj) hlt

def bary (s : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ s then (s.card : ℝ)⁻¹ else 0

lemma bary_simplex {s : Finset (Fin m)} (hs : s.Nonempty) : bary s ∈ face s := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [bary, hi]⟩
  · unfold bary
    split <;> positivity
  · unfold bary
    rw [← sum_filter]
    simpa [hp.ne']

lemma bright_nonempty {s : Finset (Fin m)} (hs : s.Nonempty)
    {x : Fin m → ℝ} (hx : x ∈ stdSimplex ℝ (Fin m)) (h : x ≠ bary s) :
    (bright s x).Nonempty := by
  by_contra hn
  have hmin (i j) (hj : j ∈ s) : x i ≤ x j := by
    by_contra! hlt
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, (hx.1 j).trans_lt hlt, Or.inr ⟨j, hj, hlt⟩⟩⟩
  obtain ⟨j, hj⟩ := hs
  have he (i) : x i = if i ∈ s then x j else 0 := by
    split
    next hi => exact le_antisymm (hmin i j hj) (hmin j i hi)
    next hi =>
      apply le_antisymm _ (hx.1 i)
      by_contra! hlt
      exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, hlt, Or.inl hi⟩⟩
  have hsum := hx.2
  change ∑ i, x i = 1 at hsum
  conv at hsum => lhs; arg 2; ext i; rw [he i]
  rw [← sum_filter] at hsum
  have hc : (s.card : ℝ) * x j = 1 := by simpa using hsum
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨j, hj⟩
  have hj' : x j = (s.card : ℝ)⁻¹ := by
    apply mul_left_cancel₀ hp.ne'
    rwa [mul_inv_cancel₀ hp.ne']
  apply h
  funext i
  rw [he i, hj']
  rfl

lemma punctured {n : ℕ} {K : Complex m}
    (e : ↥(realization K) ≃ₜ Sphere n) (p : ↥(realization K)) :
    ContractibleSpace {x : ↥(realization K) // x ≠ p} := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let st := stereographic' n (e p)
  have e1 : {x : ↥(realization K) // x ≠ p} ≃ₜ ↥({e p}ᶜ : Set (Sphere n)) :=
    e.subtype (fun x => by simp [e.injective.eq_iff])
  have e2 : ↥({e p}ᶜ : Set (Sphere n)) ≃ₜ ↥st.source :=
    Homeomorph.setCongr (stereographic'_source (e p)).symm
  have e3 : ↥st.target ≃ₜ ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    Homeomorph.setCongr (stereographic'_target (e p))
  haveI : ContractibleSpace ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    convex_univ.contractibleSpace ⟨0, trivial⟩
  exact (e1.trans (e2.trans (st.toHomeomorphSourceTarget.trans e3))).contractibleSpace

/-- Removing a face and all its cofaces gives an acyclic complex. The
contraction of the punctured sphere is covered by the positive coordinates,
omitting the minima on the removed face. -/
lemma costar_acyclic {n : ℕ} {K : Complex m} (hK : Down K)
    (e : ↥(realization K) ≃ₜ Sphere n) {s : Finset (Fin m)}
    (hs : K s) (hne : s.Nonempty) : Acyclic (costar K s) := by
  have : Nonempty (Fin m) := ⟨hne.choose⟩
  let p : ↥(realization K) := ⟨bary s, face_real hK hs (bary_simplex hne)⟩
  let Y := {x : ↥(realization K) // x ≠ p}
  have inc (x : ↥(realization (costar K s))) : x.val ∈ realization K :=
    ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
  have exc (x : ↥(realization (costar K s))) : (⟨x.val, inc x⟩ : ↥(realization K)) ≠ p := by
    intro h
    have hx : x.val = bary s := congrArg Subtype.val h
    apply x.2.2.2.2
    intro i hi
    have hp : 0 < s.card := card_pos.mpr hne
    exact mem_filter.mpr ⟨mem_univ _, by simp [hx, bary, hi, hp.ne']⟩
  let j : ↥(realization (costar K s)) → Y := fun x => ⟨⟨x.val, inc x⟩, exc x⟩
  have hj : Continuous j := (continuous_subtype_val.subtype_mk inc).subtype_mk exc
  obtain ⟨z, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp (punctured e p)
  let C : Y → Finset (Fin m) := fun y => bright s y.val.val
  have hne' (y : Y) : (C y).Nonempty :=
    bright_nonempty hne ⟨y.val.2.1, y.val.2.2.1⟩ (fun h => y.2 (Subtype.ext h))
  let F : I × ↥(realization (costar K s)) → Y := fun a => H (a.1, j a.2)
  have hF : Continuous F := H.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))
  apply acyclic_cover (down_costar hK s) (fun a => C (F a))
  · exact bright_open (continuous_subtype_val.comp (continuous_subtype_val.comp hF)) s
  · exact fun a => hne' (F a)
  · exact fun a => bright_face hK hne (F a).val
  · intro x i hi
    change i ∈ C (H (0, j x)) at hi
    rw [H.apply_zero] at hi
    exact (mem_filter.mp hi).2.1.ne'
  · refine ⟨C z, bright_face hK hne z.val, hne' z, ?_⟩
    intro x
    change C (H (1, j x)) ⊆ C z
    rw [H.apply_one]
    exact Subset.rfl

end

end Mesh

/- The face ring argument, in characteristic two.

We use the generic parameters and the idea of differentiating squares from
Papadakis and Petrotou (arXiv:2012.09815), as discussed by Katz
(arXiv:2508.15041). The proof below works directly with coefficients.

Grid entries are indexed by a face, a set of parameter rows and a Laurent
exponent. Legal permits negative exponents only on the face. Null enforces
the nonface relations. D is the simplicial coboundary and Q the Koszul
differential. The two exactness arguments give regularity and the socle
bound by descent. We then differentiate one row at a time to obtain weak
Lefschetz. Finally we count leading monomials to get the required order ideal.
-/
namespace Faces

noncomputable section
open Finset
open scoped Classical
variable {m r : ℕ} {k : Type} [Field k] [CharP k 2]

abbrev Ex (m : ℕ) := Fin m → ℤ
abbrev Series (m : ℕ) (k : Type) := Ex m → k
abbrev Grid (m r : ℕ) (k : Type) :=
  Finset (Fin m) → Finset (Fin r) → Series m k
abbrev Rows (m r : ℕ) (k : Type) := Fin r → Fin m → k

lemma dbl (x : k) : x + x = 0 := by
  rw [← two_mul, show (2 : k) = 0 by simpa using (CharP.cast_eq_zero k 2), zero_mul]

lemma pluszero {a b : k} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (dbl b).symm)

section
variable {A W : Type} [DecidableEq A] [AddCommGroup W]

def bd (L : A → W →+ W) (f : Finset A → W) (s : Finset A) : W :=
  ∑ x ∈ s, L x (f (s.erase x))

def cn (i : A) (f : Finset A → W) (s : Finset A) : W :=
  if i ∈ s then 0 else f (insert i s)

lemma bd_insert (L : A → W →+ W) (f : Finset A → W) {i : A} {s : Finset A} (hi : i ∉ s) :
    bd L f (insert i s) = L i (f s) + bd L (cn i f) s := by
  unfold bd
  rw [sum_insert hi, erase_insert hi]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  rw [cn, if_neg (fun h' => hi (erase_subset _ _ h'))]
  congr 2
  ext a
  simp only [mem_erase, mem_insert]
  grind

lemma cn_bd (L : A → W →+ W) (hw : ∀ z : W, z + z = 0) (f : Finset A → W) (i : A) :
    cn i (bd L f) = (fun s => L i (f s)) + bd L (cn i f) := by
  funext s
  rw [Pi.add_apply]
  by_cases h : i ∈ s
  · rw [cn, if_pos h]
    have he : bd L (cn i f) s = L i (f s) := by
      unfold bd
      rw [sum_eq_single_of_mem i h]
      · simp [cn, insert_erase h]
      · intro a _ ha
        simp [cn, h, Ne.symm ha]
    rw [he, hw]
  · rw [cn, if_neg h, bd_insert L f h]

lemma bd_add (L : A → W →+ W) (f g : Finset A → W) :
    bd L (f + g) = bd L f + bd L g := by
  funext s
  simp [bd, sum_add_distrib]

lemma bd_bd (L : A → W →+ W) (hw : ∀ z : W, z + z = 0)
    (hc : ∀ i j a, L i (L j a) = L j (L i a)) (f : Finset A → W) (s : Finset A) :
    bd L (bd L f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [bd]
  | @insert i s hi ih =>
    rw [bd_insert _ _ hi, cn_bd L hw, bd_add, Pi.add_apply, ih, add_zero]
    apply Eq.trans _ (hw (L i (bd L f s)))
    congr 1
    unfold bd
    rw [map_sum]
    exact sum_congr rfl fun j _ => hc _ _ _

end

def unit (v : Fin m) : Ex m := Pi.single v 1

lemma unit_at (v w : Fin m) : unit v w = if w = v then 1 else 0 := by
  simp [unit, Pi.single_apply]

def wt (a : Ex m) : ℤ := ∑ i, a i

lemma wt_add (a b : Ex m) : wt (a + b) = wt a + wt b := by
  simp [wt, sum_add_distrib]

lemma wt_sub (a b : Ex m) : wt (a - b) = wt a - wt b := by
  simp [wt, sum_sub_distrib]

lemma wt_unit (v : Fin m) : wt (unit v) = 1 := by simp [wt, unit]

def L (b : Fin m → k) : Series m k →+ Series m k where
  toFun f a := ∑ v, b v * f (a - unit v)
  map_zero' := by ext; simp
  map_add' := by intro f g; ext; simp [mul_add, sum_add_distrib]

lemma L_at (b : Fin m → k) (f : Series m k) (a : Ex m) :
    L b f a = ∑ v, b v * f (a - unit v) := rfl

lemma L_comm (b c : Fin m → k) (f : Series m k) : L b (L c f) = L c (L b f) := by
  funext a
  simp only [L_at, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sub_right_comm, mul_left_comm]

def δ (f : Finset (Fin m) → k) (s : Finset (Fin m)) :=
  ∑ v ∈ s, f (s.erase v)

def D (F : Grid m r k) : Grid m r k := fun s I a => δ (fun t => F t I a) s

def Q (b : Rows m r k) (F : Grid m r k) : Grid m r k :=
  fun s => bd (fun i => L (b i)) (F s)

def shift (v : Fin m) (F : Grid m r k) : Grid m r k :=
  fun s I a => F s I (a - unit v)

lemma D_at (F : Grid m r k) s I a : D F s I a = ∑ v ∈ s, F (s.erase v) I a := rfl
lemma Q_at (b : Rows m r k) (F : Grid m r k) s I a :
    Q b F s I a = ∑ i ∈ I, ∑ v, b i v * F s (I.erase i) (a - unit v) := by
  change (∑ i ∈ I, L (b i) (F s (I.erase i))) a = _
  rw [Finset.sum_apply]
  rfl

lemma DD (F : Grid m r k) : D (D F) = 0 := by
  funext s I a
  exact bd_bd (fun _ => AddMonoidHom.id k) dbl (fun _ _ _ => rfl) (fun t => F t I a) s

lemma QQ (b : Rows m r k) (F : Grid m r k) : Q b (Q b F) = 0 := by
  funext s I
  exact bd_bd (fun i => L (b i)) (fun z => funext fun a => dbl (z a))
    (fun _ _ => L_comm _ _) (F s) I

lemma DQ (b : Rows m r k) (F : Grid m r k) : D (Q b F) = Q b (D F) := by
  funext s I a
  simp only [D_at, Q_at, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma D_add (F G : Grid m r k) : D (F + G) = D F + D G := by
  funext s I a
  simp [D_at, sum_add_distrib]

lemma Q_add (b : Rows m r k) (F G : Grid m r k) : Q b (F + G) = Q b F + Q b G := by
  funext s
  exact bd_add _ (F s) (G s)

lemma shift_Q (b : Rows m r k) (v : Fin m) (F : Grid m r k) :
    shift v (Q b F) = Q b (shift v F) := by
  funext s I a
  simp only [shift, Q_at]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sub_right_comm]

lemma shift_D (v : Fin m) (F : Grid m r k) : shift v (D F) = D (shift v F) := rfl

def nz (a : Ex m) := univ.filter fun v => a v ≠ 0

lemma mem_nz {a : Ex m} {i : Fin m} : i ∈ nz a ↔ a i ≠ 0 := by simp [nz]

def allow (s : Finset (Fin m)) (a : Ex m) := ∀ i, i ∉ s → 0 ≤ a i

def Legal (F : Grid m r k) := ∀ ⦃s I a⦄, F s I a ≠ 0 → allow s a

def Null (X : Complex m) (F : Grid m r k) :=
  ∀ s I a, X (s ∪ nz a) → F s I a = 0

structure Fit (p t : ℕ) (z : ℤ) (F : Grid m r k) : Prop where
  legal : Legal F
  deg : ∀ ⦃s I a⦄, F s I a ≠ 0 → s.card = p ∧ I.card + p ≤ t ∧ wt a + p = z

def Bound (X : Complex m) (b : Rows m r k) (F : Grid m r k) :=
  ∃ U W, Legal U ∧ Legal W ∧ Null X (F + D U + Q b W)

variable {X : Complex m} {b : Rows m r k} {F G H : Grid m r k}
    {p t : ℕ} {z : ℤ}

lemma allow.mono {s u : Finset (Fin m)} {a} (h : allow s a) (hs : s ⊆ u) : allow u a :=
  fun i hi => h _ (fun e => hi (hs e))

lemma allow.step {s : Finset (Fin m)} {a : Ex m} {v : Fin m}
    (h : allow s (a - unit v)) : allow s a ∧ s ∪ nz (a - unit v) ⊆ s ∪ nz a := by
  constructor
  · intro i hi
    have hh := h i hi
    simp only [Pi.sub_apply, unit_at] at hh
    split at hh <;> omega
  · intro i hi
    simp only [mem_union, mem_nz, Pi.sub_apply, unit_at] at hi ⊢
    by_cases h' : i ∈ s
    · exact Or.inl h'
    have hh := h i h'
    simp only [Pi.sub_apply, unit_at] at hh
    right
    have hh' := hi.resolve_left h'
    split_ifs at hh hh' <;> omega

lemma Legal.zero : Legal (0 : Grid m r k) := by intro s I a h; exact (h rfl).elim
lemma Legal.add (hf : Legal F) (hg : Legal G) : Legal (F + G) := by
  intro s I a h
  by_cases h' : F s I a = 0
  · apply hg (s := s) (I := I) (a := a)
    simpa [h'] using h
  · exact hf h'

lemma Legal.d (hf : Legal F) : Legal (D F) := by
  intro s I a h
  by_contra hn
  apply h
  apply sum_eq_zero
  intro i hi
  by_contra he
  exact hn ((hf he).mono (erase_subset i s))

lemma Legal.q (hf : Legal F) (b : Rows m r k) : Legal (Q b F) := by
  intro s I a h
  by_contra hn
  apply h
  rw [Q_at]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  by_contra he
  exact hn (hf he).step.1

lemma Legal.shift (hf : Legal F) (v : Fin m) : Legal (Faces.shift v F) :=
  fun _ _ _ h => (hf h).step.1

lemma Null.add (hf : Null X F) (hg : Null X G) : Null X (F + G) := by
  intro s I a h
  change F s I a + G s I a = 0
  rw [hf _ _ _ h, hg _ _ _ h, add_zero]

lemma Null.d (hf : Null X F) (hX : Mesh.Down X) : Null X (D F) := by
  intro s I a h
  refine sum_eq_zero fun i hi => hf _ _ _ (hX ?_ h)
  exact union_subset_union (erase_subset _ _) Subset.rfl

lemma Null.q (hf : Null X F) (hX : Mesh.Down X) (hl : Legal F) (b : Rows m r k) :
    Null X (Q b F) := by
  intro s I a h
  rw [Q_at]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  by_contra hn
  exact hn (hf _ _ _ (hX (hl hn).step.2 h))

lemma Null.shift (hf : Null X F) (hX : Mesh.Down X) (hl : Legal F) (v : Fin m) :
    Null X (Faces.shift v F) := by
  intro s I a h
  by_contra hn
  exact hn (hf _ _ _ (hX (hl hn).step.2 h))

lemma double (F : Grid m r k) : F + F = 0 :=
  funext fun _ => funext fun _ => funext fun _ => dbl _

lemma Fit.d (hf : Fit p t z F) : Fit (p+1) (t+1) (z+1) (D F) := by
  refine ⟨hf.legal.d, ?_⟩
  intro s I a h
  by_contra hn
  apply h
  apply sum_eq_zero
  intro i hi
  by_contra he
  obtain ⟨h1,h2,h3⟩ := hf.deg he
  rw [card_erase_of_mem hi] at h1
  have : 0 < s.card := card_pos.mpr ⟨i, hi⟩
  omega

/-- Any coordinate in a face can be isolated by a combination of the rows. -/
def Frame (X : Complex m) (b : Rows m r k) :=
  ∀ u, X u → ∀ x ∈ u, ∃ c : Fin r → k, ∀ v ∈ u,
    (∑ i, c i * b i v) = if v = x then 1 else 0

def op (x : Fin m) (c : Fin r → k) (F : Grid m r k) : Grid m r k :=
  fun s I a => ∑ i, c i * cn i (F s) I (a + unit x)

lemma op_id (x : Fin m) (c : Fin r → k) (b : Rows m r k) (F : Grid m r k) s I a :
    op x c (Q b F) s I a + Q b (op x c F) s I a =
      ∑ v, (∑ i, c i * b i v) * F s I (a + unit x - unit v) := by
  have hc (i : Fin r) : cn i (Q b F s) I =
      L (b i) (F s I) + bd (fun j => L (b j)) (cn i (F s)) I :=
    congrFun (cn_bd (fun j => L (b j)) (fun f => funext fun y => dbl (f y)) (F s) i) I
  have he : op x c (Q b F) s I a =
      (∑ i, c i * L (b i) (F s I) (a + unit x)) + Q b (op x c F) s I a := by
    unfold op
    simp only [hc, Pi.add_apply, mul_add, sum_add_distrib]
    congr 1
    rw [Q_at]
    simp only [bd, Finset.sum_apply, L_at, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i _
    rw [show a - unit v + unit x = a + unit x - unit v by abel, mul_left_comm]
  rw [he, add_assoc, dbl, add_zero]
  simp only [L_at, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma op_zero {x : Fin m} {c : Fin r → k} {s I a}
    (h : ∀ J, F s J (a + unit x) = 0) : op x c F s I a = 0 := by
  apply sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  rw [cn]
  split
  · rfl
  · exact h _

lemma join_add {s : Finset (Fin m)} {x : Fin m} (hx : x ∈ s) (a : Ex m) :
    s ∪ nz (a + unit x) = s ∪ nz a := by
  ext i
  by_cases hi : i = x
  · subst i; simp [hx]
  · simp [mem_nz, unit_at, hi]

lemma allow_add {s : Finset (Fin m)} {x : Fin m} (hx : x ∈ s) (a : Ex m) :
    allow s (a + unit x) ↔ allow s a := by
  have h (v) (hv : v ∉ s) : (a + unit x) v = a v := by
    have hne : v ≠ x := by rintro rfl; contradiction
    simp [unit_at, hne]
  exact ⟨fun g i hi => (h i hi) ▸ g _ hi, fun g i hi => by rw [h i hi]; exact g _ hi⟩

lemma Legal.op {s : Finset (Fin m)} {x : Fin m} (hx : x ∈ s) (hf : Legal F)
    (c : Fin r → k) {I a} (h : Faces.op x c F s I a ≠ 0) : allow s a := by
  by_contra hn
  apply h
  apply op_zero
  intro J
  by_contra he
  exact hn ((allow_add hx a).mp (hf he))

/-- On a nonempty face isolate a vertex by a row combination. The error
terms involve strictly smaller supports, which have already been cleared. -/
lemma vert_step (hX : Mesh.Down X) (hb : Frame X b)
    (hf : Legal F) (h0 : ∀ I a, F ∅ I a = 0) (hq : Null X (Q b F))
    (N : ℕ) (hN : ∀ s I a, X (s ∪ nz a) → (s ∪ nz a).card < N → F s I a = 0) :
    ∃ G, Legal G ∧ (∀ I a, G ∅ I a = 0) ∧
      ∀ s I a, X (s ∪ nz a) → (s ∪ nz a).card ≤ N → (F + Q b G) s I a = 0 := by
  choose! c hc using hb
  let G : Grid m r k := fun s I a => if h : s.Nonempty then
    op h.choose (c (s ∪ nz a) h.choose) F s I a else 0
  have hg : Legal G := by
    intro s I a h
    dsimp only [G] at h
    split at h
    next hs => exact Legal.op hs.choose_spec hf _ h
    next => exact (h rfl).elim
  refine ⟨G, hg, by simp [G], ?_⟩
  intro s I a hs ha
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp [G, Q_at, h0]
  let x := hn.choose
  have hx : x ∈ s := hn.choose_spec
  let w := c (s ∪ nz a) x
  have hloc : Q b G s I a = Q b (op x w F) s I a := by
    rw [Q_at, Q_at]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro v _
    congr 1
    dsimp only [G]
    rw [dif_pos hn]
    by_cases he : s ∪ nz (a - unit v) = s ∪ nz a
    · rw [he]
    have hz : ∀ J, F s J (a - unit v + unit x) = 0 := by
      intro J
      by_contra h
      have hsub := ((allow_add hx _).mp (hf h)).step.2
      apply h
      apply hN
      · rw [join_add hx]; exact hX hsub hs
      · rw [join_add hx]
        exact lt_of_not_ge fun hle => he (eq_of_subset_of_card_le hsub (ha.trans hle))
    rw [op_zero (x := x) hz, op_zero (x := x) hz]
  have hq' : op x w (Q b F) s I a = 0 :=
    op_zero fun J => hq _ _ _ (by rwa [join_add hx])
  have he := op_id x w b F s I a
  rw [hq', zero_add] at he
  change F s I a + Q b G s I a = 0
  rw [hloc, he, sum_eq_single_of_mem x (mem_univ x)]
  · rw [show ∑ i, w i * b i x = 1 by
          simpa [w] using hc _ hs x (mem_union_left _ hx) x (mem_union_left _ hx),
        one_mul, add_sub_cancel_right, dbl]
  · intro v _ hv
    by_cases h' : v ∈ s ∪ nz a
    · dsimp only [w]
      rw [hc _ hs x (mem_union_left _ hx) v h', if_neg hv, zero_mul]
    · apply mul_eq_zero_of_right
      by_contra h
      have hm := hf h v (fun h => h' (mem_union_left _ h))
      have hz : a v = 0 := by
        by_contra hn'
        exact h' (mem_union_right _ (mem_nz.mpr hn'))
      simp [unit_at, hv, hz] at hm

lemma vertical (hX : Mesh.Down X) (hb : Frame X b) (hf : Legal F)
    (h0 : ∀ I a, F ∅ I a = 0) (hq : Null X (Q b F)) :
    ∃ G, Legal G ∧ Null X (F + Q b G) := by
  have aux (N : ℕ) : ∃ G, Legal G ∧ (∀ I a, G ∅ I a = 0) ∧
      ∀ s I a, X (s ∪ nz a) → (s ∪ nz a).card < N → (F + Q b G) s I a = 0 := by
    induction N with
    | zero => exact ⟨0, Legal.zero, fun _ _ => rfl, fun _ _ _ _ h => by omega⟩
    | succ N ih =>
      obtain ⟨G,hg,hg0,hN⟩ := ih
      have h0' : ∀ I a, (F + Q b G) ∅ I a = 0 := by simp [h0,Q_at,hg0]
      have hq' : Null X (Q b (F + Q b G)) := by rw [Q_add, QQ, add_zero]; exact hq
      obtain ⟨H,hh,hh0,h⟩ := vert_step hX hb (hf.add (hg.q b)) h0' hq' N hN
      refine ⟨G+H, hg.add hh, by simp [hg0, hh0], ?_⟩
      intro s I a hX' ha
      rw [Q_add, ← add_assoc]
      exact h _ _ _ hX' (by omega)
  obtain ⟨G,hg,_,h⟩ := aux (m+1)
  refine ⟨G,hg,fun s I a h' => h _ _ _ h' ?_⟩
  simpa using Nat.lt_succ_of_le (card_le_univ (s ∪ nz a))

structure SphereData (X : Complex m) (r : ℕ) : Prop where
  down : Mesh.Down X
  facet : ∃ s, X s ∧ s.card = r
  max : ∀ s, X s → s.card ≤ r
  ac : ∀ s, X s → s.Nonempty → Mesh.Acyclic (Mesh.costar X s)

lemma extend_scalars {K : Complex m} (h : Mesh.Acyclic K)
    (f : Finset (Fin m) → k) (hf : ∀ s, K s → δ f s = 0) :
    ∃ g : Finset (Fin m) → k, ∀ s, K s → δ g s = f s := by
  let : Module (ZMod 2) k := Module.compHom k (ZMod.castHom (dvd_refl 2) k)
  let a := Module.Free.chooseBasis (ZMod 2) k
  let U := univ.biUnion fun s => (a.repr (f s)).support
  have hco (i : Module.Free.ChooseBasisIndex (ZMod 2) k) :
      ∀ s, K s → Mesh.d (fun t => a.repr (f t) i) s = 0 := by
    intro s hs
    have hh := congrArg (fun x => a.repr x i) (hf s hs)
    simpa [Mesh.d, δ, map_sum, Finsupp.finsetSum_apply] using hh
  choose g hg using fun i => h _ (hco i)
  refine ⟨fun t => ∑ i ∈ U, g i t • a i, ?_⟩
  intro s hs
  unfold δ
  rw [sum_comm]
  calc
    _ = ∑ i ∈ U, (a.repr (f s) i) • a i := by
      apply sum_congr rfl
      intro i _
      rw [← sum_smul, ← hg i s hs]; rfl
    _ = ∑ i ∈ (a.repr (f s)).support, a.repr (f s) i • a i := by
      symm
      apply sum_subset
      · exact fun i hi => mem_biUnion.mpr ⟨s, mem_univ _, hi⟩
      · intro i _ hi
        simp [Finsupp.notMem_support_iff.mp hi]
    _ = f s := a.linearCombination_repr _

lemma δδ (f : Finset (Fin m) → k) (s : Finset (Fin m)) : δ (δ f) s = 0 :=
  bd_bd (fun _ => AddMonoidHom.id k) dbl (fun _ _ _ => rfl) f s

lemma low_exact (hX : SphereData X r) (hr : 0 < r)
    (f : Finset (Fin m) → k) (hf : ∀ s, X s → δ f s = 0)
    (hlo : ∀ s, r ≤ s.card → f s = 0) :
    ∃ g : Finset (Fin m) → k, ∀ s, X s → δ g s = f s := by
  obtain ⟨s, hs, he⟩ := hX.facet
  obtain ⟨g,hg⟩ := extend_scalars (hX.ac s hs (card_pos.mp (by omega))) f
    (fun u hu => hf _ hu.1)
  refine ⟨fun t => if t.card + 1 < r then g t else 0, ?_⟩
  intro u hu
  by_cases h : u.card < r
  · have hsu : ¬ s ⊆ u := fun h' => by have := card_le_card h'; omega
    rw [← hg _ ⟨hu, hsu⟩]
    apply sum_congr rfl
    intro i hi
    have hp : 0 < u.card := card_pos.mpr ⟨i, hi⟩
    dsimp only
    rw [card_erase_of_mem hi, if_pos (by omega)]
  · rw [hlo _ (by omega)]
    apply sum_eq_zero
    intro i hi
    dsimp only
    rw [card_erase_of_mem hi, if_neg (by omega)]

lemma relative (hX : SphereData X r) {T : Finset (Fin m)}
    (f g : Finset (Fin m) → k) (hf : ∀ s, ¬ T ⊆ s → f s = 0)
    (hg : ∀ s, X s → δ g s = f s) :
    ∃ w : Finset (Fin m) → k, (∀ s, ¬ T ⊆ s → w s = 0) ∧
      ∀ s, X s → δ w s = f s := by
  by_cases ht : X T
  · rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨g, fun s hs => (hs (empty_subset _)).elim, hg⟩
    obtain ⟨w,hw⟩ := extend_scalars (hX.ac T ht hn) g
      (fun s hs => (hg _ hs.1).trans (hf _ hs.2))
    let w' := fun s => if X s then g s + δ w s else 0
    refine ⟨w', ?_, ?_⟩
    · intro s hs
      dsimp [w']
      split
      next hx => rw [hw _ ⟨hx,hs⟩, dbl]
      next => rfl
    · intro s hs
      rw [← hg _ hs]
      calc
        δ w' s = δ g s + δ (δ w) s := by
          unfold δ
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          exact if_pos (hX.down (erase_subset i s) hs)
        _ = _ := by rw [δδ, add_zero]
  · exact ⟨0, fun _ _ => rfl, fun s hs => by
      rw [hf _ (fun h => ht (hX.down h hs))]; simp [δ]⟩

lemma hor_component (hX : SphereData X r) (hr : 0 < r) (hf : Fit p t z F)
    (hd : Null X (D F)) (ht : t ≤ r)
    (htop : p = r → z < r ∧ ∀ v, Bound X b (shift v F)) (I) (a) :
    ∃ g : Finset (Fin m) → k, (∀ s, g s ≠ 0 → allow s a) ∧
      ∀ s, X (s ∪ nz a) → δ g s = F s I a := by
  let f : Finset (Fin m) → k := fun s => F s I a
  by_cases hpos : ∃ v, 0 < a v
  · obtain ⟨v,hv⟩ := hpos
    refine ⟨cn v f, ?_, ?_⟩
    · intro s hs
      rw [cn] at hs
      split at hs
      next => contradiction
      next =>
        intro i hi
        by_cases h : i = v
        · subst i; exact hv.le
        · exact hf.legal hs _ (by simp [hi,h])
    · intro s hs
      have he := congrFun (cn_bd (fun _ => AddMonoidHom.id k) dbl f v) s
      change cn v (δ f) s = f s + δ (cn v f) s at he
      have hz : cn v (δ f) s = 0 := by
        rw [cn]
        split
        · rfl
        · apply hd _ I a
          have hm : v ∈ nz a := mem_nz.mpr hv.ne'
          rwa [insert_union, insert_eq_of_mem (mem_union_right _ hm)]
      exact (pluszero (he.symm.trans hz)).symm
  push Not at hpos
  have hsub (s) : allow s a ↔ nz a ⊆ s := by
    constructor
    · intro h i hi
      by_contra hn
      exact mem_nz.mp hi (le_antisymm (hpos _) (h i hn))
    · intro h i hi
      have : a i = 0 := by by_contra hn; exact hi (h (mem_nz.mpr hn))
      exact this.ge
  have hvan (s) (hs : ¬ nz a ⊆ s) : f s = 0 := by
    by_contra hn
    exact hs ((hsub _).mp (hf.legal hn))
  have hg : ∃ g : Finset (Fin m) → k, ∀ s, X s → δ g s = f s := by
    by_cases he : p = r
    · by_cases he' : ∃ u, f u ≠ 0
      · obtain ⟨u,hu⟩ := he'
        obtain ⟨h1,h2,h3⟩ := hf.deg (show F u I a ≠ 0 from hu)
        obtain ⟨hz,hb⟩ := htop he
        have hI : I = ∅ := card_eq_zero.mp (by omega)
        subst I
        have hn : ∃ v, a v < 0 := by
          by_contra! ha
          have hw : 0 ≤ wt a := sum_nonneg fun i _ => ha i
          omega
        obtain ⟨v,hv⟩ := hn
        obtain ⟨U,W,hu,hw,h⟩ := hb v
        refine ⟨fun s => U s ∅ (a + unit v), ?_⟩
        intro s hs
        by_cases hx : X (s ∪ nz (a + unit v))
        · have h' := h _ ∅ _ hx
          simp only [Pi.add_apply, Q_at, sum_empty, add_zero, shift, add_sub_cancel_right] at h'
          exact (pluszero h').symm
        · have hbad : ¬ nz a ⊆ s := by
            intro had
            have hv' : v ∈ s := had (mem_nz.mpr hv.ne)
            apply hx
            rwa [join_add hv', union_eq_left.mpr had]
          rw [hvan _ hbad]
          apply sum_eq_zero
          intro i hi
          by_contra hn
          have ha := (hu hn).mono (erase_subset i s)
          have hle : nz (a + unit v) ⊆ s := by
            intro j hj
            by_contra hjs
            have hvj : (a + unit v) j ≤ 0 := by
              simp only [Pi.add_apply, unit_at]
              split
              next e => subst j; omega
              next => simpa using hpos j
            exact mem_nz.mp hj (le_antisymm hvj (ha _ hjs))
          exact hx (by rwa [union_eq_left.mpr hle])
      · push Not at he'
        exact ⟨0, fun s _ => by rw [he' s]; simp [δ]⟩
    · apply low_exact hX hr
      · intro s hs
        by_cases had : nz a ⊆ s
        · exact hd s I a (by rwa [union_eq_left.mpr had])
        · apply sum_eq_zero
          intro i hi
          exact hvan _ (fun h => had (h.trans (erase_subset _ _)))
      · intro s hs
        by_contra hn
        have h1 := (hf.deg (show F s I a ≠ 0 from hn)).1
        have := (hf.deg (show F s I a ≠ 0 from hn)).2.1
        omega
  obtain ⟨g,hg⟩ := hg
  obtain ⟨w,hw,hw'⟩ := relative hX f g hvan hg
  exact ⟨w, fun s hs => (hsub _).mpr (by by_contra hn; exact hs (hw _ hn)),
    fun s hs => hw' s (hX.down subset_union_left hs)⟩

lemma horizontal (hX : SphereData X r) (hr : 0 < r) (hf : Fit p t z F)
    (hd : Null X (D F)) (ht : t ≤ r)
    (htop : p = r → z < r ∧ ∀ v, Bound X b (shift v F)) :
    ∃ U, Legal U ∧ Null X (F + D U) := by
  choose g hg he using hor_component hX hr hf hd ht htop
  refine ⟨fun s I a => g I a s, fun s I a h => hg I a s h, ?_⟩
  intro s I a h
  change F s I a + δ (g I a) s = 0
  rw [he _ _ _ h, dbl]

def cut (p t : ℕ) (z : ℤ) (F : Grid m r k) : Grid m r k :=
  fun s I a => if s.card = p ∧ I.card + p ≤ t ∧ wt a + p = z then F s I a else 0

lemma cut_fit (hf : Legal F) (p t : ℕ) (z : ℤ) : Fit p t z (cut p t z F) := by
  constructor
  · intro s I a h
    rw [cut] at h
    split at h
    next => exact hf h
    next => contradiction
  · intro s I a h
    rw [cut] at h
    split at h
    next hh => exact hh
    next => contradiction

lemma Fit.cut_eq (hf : Fit p t z F) : cut p t z F = F := by
  funext s I a
  unfold cut
  split
  · rfl
  next h => by_contra hn; exact h (hf.deg (Ne.symm hn))

lemma Null.cut (hf : Null X F) (p t : ℕ) (z : ℤ) : Null X (Faces.cut p t z F) := by
  intro s I a h
  simp [Faces.cut, hf _ _ _ h]

lemma cut_add (p t : ℕ) (z : ℤ) (F G : Grid m r k) :
    cut p t z (F + G) = cut p t z F + cut p t z G := by
  funext s I a
  simp only [cut, Pi.add_apply]
  split <;> simp

lemma cut_D (p t : ℕ) (z : ℤ) (F : Grid m r k) :
    cut (p+1) (t+1) (z+1) (D F) = D (cut p t z F) := by
  funext s I a
  rw [cut, D_at, D_at]
  split
  next h =>
    apply sum_congr rfl
    intro i hi
    rw [cut, if_pos (by rw [card_erase_of_mem hi]; omega)]
  next h =>
    symm
    apply sum_eq_zero
    intro i hi
    have hp : 0 < s.card := card_pos.mpr ⟨i,hi⟩
    rw [cut, if_neg (by rw [card_erase_of_mem hi]; omega)]

lemma cut_Q (p t : ℕ) (z : ℤ) (b : Rows m r k) (F : Grid m r k) :
    cut p (t+1) z (Q b F) = Q b (cut p t (z-1) F) := by
  funext s I a
  rw [cut, Q_at, Q_at]
  split
  next h =>
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro v _
    have hp : 0 < I.card := card_pos.mpr ⟨i,hi⟩
    rw [cut, if_pos (by rw [card_erase_of_mem hi, wt_sub, wt_unit]; omega)]
  next h =>
    symm
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro v _
    rw [cut, if_neg (by rw [card_erase_of_mem hi, wt_sub, wt_unit]; omega), mul_zero]

lemma lift_step (hX : SphereData X r) (hb : Frame X b) (hf : Fit p t z F)
    (hclosed : Null X (Q b (D F))) :
    ∃ G, Fit (p+1) t z G ∧ Null X (D F + Q b G) := by
  have h0 : ∀ I a, D F ∅ I a = 0 := by simp [D_at]
  obtain ⟨G,hg,he⟩ := vertical hX.down hb hf.legal.d h0 hclosed
  have h := he.cut (p+1) (t+1) (z+1)
  rw [cut_add, hf.d.cut_eq, cut_Q, add_sub_cancel_right] at h
  exact ⟨_,cut_fit hg _ _ _,h⟩

lemma lift_bound (hX : SphereData X r) (hb : Frame X b) (hf : Legal F)
    (hg : Fit (p+1) t z G) (he : Null X (D F + Q b G)) (v : Fin m)
    (hv : Bound X b (shift v F)) : Bound X b (shift v G) := by
  obtain ⟨A,B,ha,hb',h⟩ := hv
  have h1 := h.d hX.down
  rw [D_add, D_add, DD, add_zero, DQ] at h1
  have h2 := he.shift hX.down (hf.d.add (hg.legal.q b)) v
  have heq : shift v (D F + Q b G) = D (shift v F) + Q b (shift v G) := by
    rw [← shift_Q, ← shift_D]; rfl
  rw [heq] at h2
  have h3 := h1.add h2
  rw [add_add_add_comm, double, zero_add, add_comm, ← Q_add] at h3
  have h0 : ∀ I a, (shift v G + D B) ∅ I a = 0 := by
    intro I a
    change G ∅ I (a - unit v) + D B ∅ I a = 0
    rw [D_at, sum_empty, add_zero]
    by_contra hn
    have := (hg.deg hn).1
    simp at this
  obtain ⟨W,hw,h'⟩ := vertical hX.down hb ((hg.legal.shift v).add hb'.d) h0 h3
  exact ⟨B,W,hb',hw,h'⟩

lemma finish_step (hX : SphereData X r) (hr : 0 < r) (hf : Fit p t z F)
    (ht : t ≤ r) (hp : p < t) (he : Null X (D F + Q b G))
    (hl : Legal G) (hg : Bound X b G) : Bound X b F := by
  obtain ⟨A,B,ha,hb',h⟩ := hg
  have hq := h.q hX.down ((hl.add ha.d).add (hb'.q b)) b
  rw [Q_add, Q_add, QQ, add_zero, ← DQ] at hq
  have hd := he.add hq
  rw [add_assoc, ← add_assoc (Q b G), double, zero_add, ← D_add] at hd
  obtain ⟨t',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hd' := hd.cut (p+1) (t'+1+1) (z+1)
  rw [cut_D, cut_add, hf.cut_eq, cut_Q] at hd'
  have hfit := cut_fit (hf.legal.add (ha.q b)) p (t'+1) z
  rw [cut_add, hf.cut_eq, cut_Q] at hfit
  obtain ⟨U,hu,heq⟩ := horizontal (b := b) hX hr hfit hd' ht (by intro; omega)
  rw [add_right_comm] at heq
  exact ⟨U,_,hu,(cut_fit ha _ _ _).legal,heq⟩

/-- Descend through the two differentials. Below the last row there is no
cohomology. In the last row only the expected socle degree can survive. -/
lemma descend {p : ℕ} {F : Grid m r k} (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b) (hf : Fit p t z F)
    (hpt : p ≤ t) (ht : t ≤ r) (hclosed : Null X (Q b (D F)))
    (hsoc : t = r → z < r ∧ ∀ v, Bound X b (shift v F)) : Bound X b F := by
  obtain ⟨G,hg,he⟩ := lift_step hX hb hf hclosed
  by_cases hp : p < t
  · apply finish_step hX hr hf ht hp he hg.legal
    have h := he.d hX.down
    rw [D_add, DD, zero_add, DQ] at h
    apply descend hX hr hb hg (by omega) ht h
    intro htr
    obtain ⟨hz,hv⟩ := hsoc htr
    exact ⟨hz,fun v => lift_bound hX hb hf.legal hg he v (hv v)⟩
  · have hG : G = 0 := by
      funext s I a
      change G s I a = 0
      by_contra hn
      have := (hg.deg hn).2.1
      omega
    have hq : Q b G = 0 := by
      rw [hG]
      funext s I a
      simp [Q_at]
    rw [hq, add_zero] at he
    obtain ⟨U,hu,h⟩ := horizontal (b := b) hX hr hf he ht (fun h => hsoc (by omega))
    exact ⟨U,G,hu,hg.legal,by rwa [hq,add_zero]⟩
termination_by t - p
decreasing_by omega

def pos (f : Series m k) := ∀ ⦃a⦄, f a ≠ 0 → 0 ≤ a

def homogeneous (z : ℤ) (f : Series m k) :=
  ∀ ⦃a⦄, f a ≠ 0 → 0 ≤ a ∧ wt a = z

def slice (z : ℤ) (f : Series m k) : Series m k :=
  fun a => if wt a = z then f a else 0

def mult (v : Fin m) (f : Series m k) : Series m k := fun a => f (a - unit v)

def Eqv (X : Complex m) (f g : Series m k) := ∀ a, X (nz a) → f a = g a

def comb (b : Rows m r k) (J : Finset (Fin r)) (g : Fin r → Series m k) :=
  ∑ i ∈ J, L (b i) (g i)

def IdealMem (X : Complex m) (b : Rows m r k) (J : Finset (Fin r)) (f : Series m k) :=
  ∃ g : Fin r → Series m k, (∀ i, pos (g i)) ∧ Eqv X f (comb b J g)

variable {f g u : Series m k} {J : Finset (Fin r)}

lemma homogeneous.pos (hf : homogeneous z f) : pos f := fun _ h => (hf h).1

lemma pos_slice (hf : pos f) (z : ℤ) : homogeneous z (slice z f) := by
  intro a h
  rw [slice] at h
  split at h
  next hw => exact ⟨hf h, hw⟩
  next => contradiction

lemma homogeneous.slice_self (hf : homogeneous z f) : slice z f = f := by
  funext a
  rw [slice]
  split
  · rfl
  next h => by_contra hn; exact h (hf (Ne.symm hn)).2

lemma pos_zero : pos (0 : Series m k) := fun _ h => (h rfl).elim

lemma pos_add (hf : pos f) (hg : pos g) : pos (f+g) := by
  intro a h
  by_cases h' : f a = 0
  · exact hg (a := a) (by simpa [h'] using h)
  · exact hf h'

lemma pos_mult (hf : pos f) (v : Fin m) : pos (mult v f) := by
  intro a h i
  have h' := hf h i
  change 0 ≤ a i
  simp only [Pi.sub_apply, unit_at, Pi.zero_apply] at h'
  split at h' <;> omega

lemma pos_L (hf : pos f) (w : Fin m → k) : pos (L w f) := by
  intro a h
  by_contra hn
  apply h
  rw [L_at]
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  by_contra he
  exact hn (pos_mult hf v he)

lemma slice_L (b : Fin m → k) (f : Series m k) (z : ℤ) :
    slice z (L b f) = L b (slice (z-1) f) := by
  funext a
  simp only [slice, L_at, wt_sub, wt_unit, sub_left_inj]
  split <;> simp_all

lemma eqv_L (hX : Mesh.Down X) (he : Eqv X f g) (hf : pos f) (hg : pos g) (w : Fin m → k) :
    Eqv X (L w f) (L w g) := by
  intro a ha
  rw [L_at, L_at]
  apply sum_congr rfl
  intro v _
  by_cases h : 0 ≤ a - unit v
  · have hs : allow ∅ (a - unit v) := fun i _ => h i
    have hs' := hs.step.2
    rw [empty_union, empty_union] at hs'
    rw [he _ (hX hs' ha)]
  · have hf' : f (a - unit v) = 0 := by by_contra hn; exact h (hf hn)
    have hg' : g (a - unit v) = 0 := by by_contra hn; exact h (hg hn)
    rw [hf', hg']

lemma comb_at (b : Rows m r k) (J : Finset (Fin r)) (g : Fin r → Series m k) (a) :
    comb b J g a = ∑ i ∈ J, L (b i) (g i) a := by
  rw [comb, Finset.sum_apply]

lemma pos_comb (b : Rows m r k) (J : Finset (Fin r)) {g : Fin r → Series m k}
    (h : ∀ i, pos (g i)) : pos (comb b J g) := by
  intro a ha
  by_contra hn
  apply ha
  rw [comb_at]
  apply sum_eq_zero
  intro i hi
  by_contra he
  exact hn (pos_L (h i) _ he)

lemma slice_comb (b : Rows m r k) (J : Finset (Fin r)) (g : Fin r → Series m k) (z : ℤ) :
    slice z (comb b J g) = comb b J (fun i => slice (z-1) (g i)) := by
  funext a
  rw [comb_at b J (fun i => slice (z-1) (g i))]
  simp_rw [← slice_L]
  simp only [slice, comb_at]
  split <;> simp_all

def front (g : Finset (Fin r) → Series m k) : Grid m r k :=
  fun s I => if s = ∅ then g I else 0

lemma front_fit {g : Finset (Fin r) → Series m k}
    (h : ∀ I, homogeneous z (g I)) (ht : ∀ I, t < I.card → g I = 0) :
    Fit 0 t z (front g) := by
  constructor
  · intro s I a hn
    by_cases hs : s = ∅
    · subst s; exact fun i _ => (h I).pos hn i
    · simp [front,hs] at hn
  · intro s I a hn
    by_cases hs : s = ∅
    · subst s
      have : I.card ≤ t := by
        by_contra! hl
        simp [front, ht _ hl] at hn
      exact ⟨rfl, by omega, by simpa using (h I hn).2⟩
    · simp [front,hs] at hn

lemma front_closed {g : Finset (Fin r) → Series m k} (hX : Mesh.Down X)
    (h : ∀ I, Eqv X (comb b I (fun i => g (I.erase i))) 0) :
    Null X (Q b (D (front g))) := by
  rw [← DQ]
  apply Null.d _ hX
  intro s I a hs
  by_cases he : s = ∅
  · subst s
    rw [empty_union] at hs
    have hh := h I a hs
    rw [comb_at] at hh
    simp only [Q_at, front, if_true]
    exact hh
  · simp [Q_at,front,he]

lemma front_bound {g : Finset (Fin r) → Series m k}
    (h : Bound X b (front g)) :
    ∃ W : Finset (Fin r) → Series m k, (∀ I, pos (W I)) ∧
      ∀ I, Eqv X (g I) (comb b I (fun i => W (I.erase i))) := by
  obtain ⟨U,W,hu,hw,he⟩ := h
  refine ⟨W ∅, fun I a hn i => hw hn i (notMem_empty _), ?_⟩
  intro I a ha
  have hh := he ∅ I a (by simpa using ha)
  simp only [Pi.add_apply, D_at, sum_empty, add_zero, Q_at, front, if_true] at hh
  rw [comb_at]
  exact pluszero hh

lemma socle (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b) (hf : homogeneous z f)
    (hz : z < r) (hs : ∀ v, IdealMem X b univ (mult v f)) : IdealMem X b univ f := by
  let g : Finset (Fin r) → Series m k := fun I => if I = univ then f else 0
  have hfit : Fit 0 r z (front g) := by
    apply front_fit
    · intro I a h
      by_cases hI : I = univ
      · exact hf (by simpa [g,hI] using h)
      · simp [g,hI] at h
    · intro I h
      have := card_le_univ I
      simp at this
      omega
  have hcl : Null X (Q b (D (front g))) := by
    apply front_closed hX.down
    intro I a ha
    rw [comb_at]
    apply sum_eq_zero
    intro i hi
    have hn : I.erase i ≠ univ := fun he => notMem_erase i I (he ▸ mem_univ _)
    simp [g,hn]
  have hs' : ∀ v, Bound X b (shift v (front g)) := by
    intro v
    obtain ⟨w,hw,he⟩ := hs v
    let W : Grid m r k := front (fun I => ∑ i, if I = univ.erase i then w i else 0)
    have hW (i : Fin r) : W ∅ (univ.erase i) = w i := by
      change (∑ j, if (univ : Finset (Fin r)).erase i = univ.erase j then w j else 0) = _
      rw [sum_eq_single_of_mem i (mem_univ i), if_pos rfl]
      intro j _ hji
      apply if_neg
      intro h
      have : i ∈ (univ : Finset (Fin r)).erase j := mem_erase.mpr ⟨Ne.symm hji,mem_univ _⟩
      rw [← h] at this
      exact notMem_erase _ _ this
    have hl : Legal W := by
      intro s I a hn
      by_cases hs : s = ∅
      · subst s
        by_contra ha
        apply hn
        simp only [W, front, if_true, Finset.sum_apply]
        apply sum_eq_zero
        intro i _
        split
        next => by_contra he; exact ha (fun j _ => hw i he j)
        next => rfl
      · simp [W,front,hs] at hn
    refine ⟨0,W,Legal.zero,hl,?_⟩
    intro s I a ha
    by_cases hs : s = ∅
    · subst s
      rw [empty_union] at ha
      simp only [Pi.add_apply, D_at, sum_empty, add_zero, Q_at]
      by_cases hI : I = univ
      · subst I
        simp_rw [hW]
        have h' := he a ha
        rw [comb_at] at h'
        rw [show shift v (front g) ∅ univ a = mult v f a by simp [shift, front, g, mult]]
        change mult v f a + (∑ i, L (b i) (w i) a) = 0
        rw [← h',dbl]
      · have hz (i : Fin r) (hi : i ∈ I) : W ∅ (I.erase i) = 0 := by
          simp only [W,front, if_true]
          apply sum_eq_zero
          intro j _
          apply if_neg
          intro h
          have hc := congrArg Finset.card h
          rw [card_erase_of_mem hi, card_erase_of_mem (mem_univ j)] at hc
          have hp : 0 < I.card := card_pos.mpr ⟨i,hi⟩
          exact hI (Finset.eq_univ_of_card I (by rw [card_univ,Fintype.card_fin] at hc; rw [Fintype.card_fin]; omega))
        rw [show shift v (front g) ∅ I a = 0 by simp [shift,front,g,hI], zero_add]
        apply sum_eq_zero
        intro i hi
        simp [hz i hi]
    · simp [shift, front, g, W, hs, D_at, Q_at]
  obtain ⟨W, hw, he⟩ := front_bound
    (descend hX hr hb hfit (Nat.zero_le _) le_rfl hcl (fun _ => ⟨hz,hs'⟩))
  exact ⟨_, fun i => hw (univ.erase i), by simpa [g] using he univ⟩

def Syz (X : Complex m) (b : Rows m r k) (J : Finset (Fin r)) (z : ℤ) : Prop :=
  ∀ f : Fin r → Series m k, (∀ i, homogeneous z (f i)) → Eqv X (comb b J f) 0 →
    ∃ g : Fin r → Fin r → Series m k,
      (∀ i j, homogeneous (z-1) (g i j)) ∧ (∀ i j, g i j = g j i) ∧
        ∀ i ∈ J, Eqv X (f i) (comb b (J.erase i) (g i))

lemma erase_ne {i j : Fin r} (h : i ≠ j) :
    (univ : Finset (Fin r)).erase i ≠ univ.erase j := by
  intro e
  have : i ∈ (univ : Finset (Fin r)).erase j := mem_erase.mpr ⟨h,mem_univ _⟩
  rw [← e] at this
  exact notMem_erase _ _ this

lemma syz_full (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b) (z : ℤ) :
    Syz X b univ z := by
  intro f hf he
  let g := fun I : Finset (Fin r) => ∑ i, if I = univ.erase i then f i else 0
  have hger (i) : g (univ.erase i) = f i := by
    unfold g
    rw [sum_eq_single_of_mem i (mem_univ i), if_pos rfl]
    exact fun j _ h => if_neg (erase_ne (Ne.symm h))
  have hg0 (I : Finset (Fin r)) (h : I.card ≠ r-1) : g I = 0 := by
    apply sum_eq_zero
    intro i _
    apply if_neg
    rintro rfl
    exact h (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin])
  have hfit : Fit 0 (r-1) z (front g) := by
    apply front_fit
    · intro I a h
      by_cases hi : ∃ i, I = univ.erase i
      · obtain ⟨i,rfl⟩ := hi
        rw [hger] at h
        exact hf i h
      · push Not at hi
        simp [g,hi] at h
    · intro I h
      exact hg0 _ (by omega)
  have hcl : Null X (Q b (D (front g))) := by
    apply front_closed hX.down
    intro I a ha
    by_cases hI : I = univ
    · subst I
      simp_rw [hger]
      exact he _ ha
    rw [comb_at]
    apply sum_eq_zero
    intro i hi
    have hc : I.card ≤ r := by simpa using card_le_univ I
    have hn : I.card ≠ r := fun e => hI (Finset.eq_univ_of_card I (by simpa using e))
    rw [hg0 _ (by rw [card_erase_of_mem hi]; have : 0 < I.card := card_pos.mpr ⟨i,hi⟩; omega)]
    simp
  obtain ⟨W,hw,hw'⟩ := front_bound (descend hX hr hb hfit (Nat.zero_le _)
    (by omega) hcl (by intro; omega))
  let A := fun i j => slice (z-1) (W ((univ.erase i).erase j))
  refine ⟨A,fun i j => pos_slice (hw _) _,?_,?_⟩
  · intro i j
    unfold A
    rw [erase_right_comm]
  · intro i _ a ha
    have h := hw' (univ.erase i) a ha
    rw [hger] at h
    have h' : slice z (f i) a = slice z (comb b (univ.erase i)
        (fun j => W ((univ.erase i).erase j))) a := by simp only [slice, h]
    rw [(hf i).slice_self, slice_comb] at h'
    exact h'

lemma hom_zero (n : ℤ) : homogeneous n (0 : Series m k) := fun _ h => (h rfl).elim

lemma hom_add (hf : homogeneous z f) (hg : homogeneous z g) : homogeneous z (f+g) := by
  intro a h
  by_cases he : f a = 0
  · exact hg (a := a) (by simpa [he] using h)
  · exact hf he

lemma hom_L (hf : homogeneous z f) (b : Fin m → k) :
    homogeneous (z+1) (L b f) := by
  intro a h
  refine ⟨pos_L hf.pos _ h,?_⟩
  by_contra hn
  apply h
  rw [L_at]
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  by_contra he
  have := (hf he).2
  rw [wt_sub,wt_unit] at this
  omega

lemma hom_neg (hf : homogeneous z f) (hz : z < 0) : f = 0 := by
  funext a
  change f a = 0
  by_contra hn
  have h : 0 ≤ wt a := sum_nonneg fun i _ => (hf hn).1 i
  exact not_lt_of_ge h ((hf hn).2.trans_lt hz)

lemma comb_insert (b : Rows m r k) {J : Finset (Fin r)} {i : Fin r}
    (hi : i ∉ J) (g : Fin r → Series m k) :
    comb b (insert i J) g = L (b i) (g i) + comb b J g := by
  unfold comb
  rw [sum_insert hi]

lemma comb_rearrange (b : Rows m r k) (J : Finset (Fin r)) (g h : Fin r → Series m k)
    (i : Fin r) :
    comb b J (fun j => g j + L (b i) (h j)) =
      comb b J g + L (b i) (comb b J h) := by
  unfold comb
  rw [map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [map_add, L_comm]

lemma syz_remove (hX : Mesh.Down X) {i : Fin r} (hi : i ∉ J)
    (hall : ∀ z, Syz X b (insert i J) z) (z : ℤ) : Syz X b J z := by
  by_cases hn : z < 0
  · intro f hf _
    exact ⟨fun _ _ => 0,fun _ _ => hom_zero _,fun _ _ => rfl, fun j _ a _ => by
      simp [hom_neg (hf j) hn,comb]⟩
  intro f hf he
  let f' : Fin r → Series m k := fun j => if j = i then 0 else f j
  have hf' (j) : homogeneous z (f' j) := by
    unfold f'
    split
    · exact hom_zero _
    · exact hf j
  have he' : Eqv X (comb b (insert i J) f') 0 := by
    have h : comb b (insert i J) f' = comb b J f := by
      rw [comb_insert b hi, show f' i = 0 by simp [f'], map_zero, zero_add]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≠ i := by rintro rfl; contradiction
      simp [f',hj']
    rwa [h]
  obtain ⟨g,hg,hs,heq⟩ := hall z f' hf' he'
  have hrel : Eqv X (comb b J (g i)) 0 := by
    intro a ha
    have h := heq i (mem_insert_self _ _) a ha
    rw [erase_insert hi, show f' i = 0 by simp [f']] at h
    exact h.symm
  obtain ⟨w, hw, hw', hw''⟩ := syz_remove hX hi hall (z-1) (g i) (hg i) hrel
  refine ⟨fun j l => g j l + L (b i) (w j l), ?_, ?_, ?_⟩
  · intro j l
    apply hom_add (hg j l)
    simpa using hom_L (hw j l) (b i)
  · intro j l
    dsimp only
    rw [hs j l,hw' j l]
  · intro j hj a ha
    have h := heq j (mem_insert_of_mem hj) a ha
    have hji : j ≠ i := by rintro rfl; contradiction
    have he : (insert i J).erase j = insert i (J.erase j) := by
      ext l; simp only [mem_insert, mem_erase]; grind
    rw [he, comb_insert b (fun h => hi (erase_subset _ _ h)),
      show f' j = f j by simp [f',hji], hs j i] at h
    rw [h, comb_rearrange, add_comm]
    exact congrArg (fun y => comb b (J.erase j) (g j) a + y)
      (eqv_L hX (hw'' _ hj) (hg _ _).pos
        (pos_comb b _ (fun l => (hw _ l).pos)) (b i) a ha)
termination_by (z+1).toNat
decreasing_by omega

lemma syz_all (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b)
    (J : Finset (Fin r)) (z : ℤ) : Syz X b J z := by
  by_cases hj : J = univ
  · subst J; exact syz_full hX hr hb _
  obtain ⟨i,hi⟩ : ∃ i, i ∉ J := by
    by_contra! h
    exact hj (eq_univ_of_forall h)
  exact syz_remove hX.down hi (fun n => syz_all hX hr hb (insert i J) n) z
termination_by r - J.card
decreasing_by
  have hc := card_le_univ (insert i J)
  rw [Fintype.card_fin,card_insert_of_notMem hi] at hc
  rw [card_insert_of_notMem hi]
  omega

lemma regular (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b)
    {i : Fin r} (hi : i ∉ J) (hf : homogeneous z f)
    (h : IdealMem X b J (L (b i) f)) : IdealMem X b J f := by
  obtain ⟨g,hg,he⟩ := h
  let w : Fin r → Series m k := fun j => if j = i then f else slice z (g j)
  have hw (j) : homogeneous z (w j) := by
    unfold w
    split
    · exact hf
    · exact pos_slice (hg j) z
  have hrel : Eqv X (comb b (insert i J) w) 0 := by
    have hJ : comb b J w = slice (z+1) (comb b J g) := by
      rw [slice_comb,add_sub_cancel_right]
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [w,hji]
    rw [comb_insert b hi, hJ, show w i = f by simp [w]]
    intro a ha
    have h' : slice (z+1) (comb b J g) a = L (b i) f a := by
      calc
        _ = slice (z+1) (L (b i) f) a := by simp only [slice, he a ha]
        _ = _ := by rw [(hom_L hf _).slice_self]
    rw [Pi.add_apply,h',dbl]; rfl
  obtain ⟨u,hu,_,he'⟩ := syz_all hX hr hb _ _ w hw hrel
  have hh := he' i (mem_insert_self _ _)
  rw [erase_insert hi, show w i = f by simp [w]] at hh
  exact ⟨_, fun j => (hu i j).pos,hh⟩

def mons (m : ℕ) (z : ℤ) : Finset (Ex m) :=
  (Icc 0 (fun _ => z)).filter fun a => wt a = z

lemma mem_mons {a : Ex m} : a ∈ mons m z ↔ 0 ≤ a ∧ wt a = z := by
  simp only [mons,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h,fun i => single_le_sum (fun j _ => h j) (mem_univ i)⟩,rfl⟩

def times (z : ℤ) (f g : Series m k) : Series m k :=
  fun a => ∑ e ∈ mons m z, f e * g (a - e)

lemma nz_diff {a e : Ex m} (he : 0 ≤ e) (h : 0 ≤ a - e) :
    nz (a-e) ⊆ nz a := by
  intro i hi
  rw [mem_nz] at hi ⊢
  have h₁ : 0 ≤ e i := he i
  have h₂ : 0 ≤ a i - e i := h i
  rw [Pi.sub_apply] at hi
  omega

lemma times_pos (z : ℤ) (f : Series m k) (hg : pos g) : pos (times z f g) := by
  intro a h
  by_contra hn
  apply h
  apply sum_eq_zero
  intro e he
  apply mul_eq_zero_of_right
  by_contra hne
  exact hn ((mem_mons.mp he).1.trans (sub_nonneg.mp (hg hne)))

lemma times_L (z : ℤ) (b : Fin m → k) (f g : Series m k) :
    times z f (L b g) = L b (times z f g) := by
  funext a
  simp only [times,L_at,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,sub_right_comm]

lemma times_ideal (hX : Mesh.Down X) (z : ℤ) (f : Series m k) (hg : pos g)
    (h : IdealMem X b J g) : IdealMem X b J (times z f g) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨fun i => times z f (w i), fun i => times_pos _ _ (hw i), ?_⟩
  intro a ha
  calc
    _ = times z f (comb b J w) a := by
      apply sum_congr rfl
      intro e hmem
      by_cases h' : 0 ≤ a - e
      · rw [he _ (hX (nz_diff (mem_mons.mp hmem).1 h') ha)]
      · have h1 : g (a-e) = 0 := by by_contra hn; exact h' (hg hn)
        have h2 : comb b J w (a-e) = 0 := by by_contra hn; exact h' (pos_comb b J hw hn)
        rw [h1,h2]
    _ = _ := by
      rw [comb_at]
      simp_rw [← times_L]
      simp only [times, comb_at, mul_sum]
      exact sum_comm

lemma cancel_off (s : Finset (Ex m)) (f : Series m k) (a : Ex m)
    (hmem : ∀ e ∈ s, f (a-e) ≠ 0 → a-e ∈ s) (hfix : ∀ e ∈ s, a-e ≠ e) :
    ∑ e ∈ s, f e * f (a-e) = 0 := by
  let u := s.filter fun e => a-e ∈ s
  have h : ∑ e ∈ s, f e * f (a-e) = ∑ e ∈ u, f e * f (a-e) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro e he hn
    apply mul_eq_zero_of_right
    by_contra h'
    exact hn (mem_filter.mpr ⟨he,hmem _ he h'⟩)
  rw [h]
  apply sum_involution (fun e _ => a-e)
  · intro e he
    rw [sub_sub_cancel, mul_comm (f (a-e)), dbl]
  · intro e he _
    exact hfix e (mem_filter.mp he).1
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).2,by rw [sub_sub_cancel]; exact (mem_filter.mp he).1⟩
  · intro e _
    exact sub_sub_cancel _ _

lemma times_square (hf : homogeneous z f) (a : Ex m) :
    times z f f (a+a) = f a ^ 2 := by
  by_cases ha : a ∈ mons m z
  · unfold times
    rw [← add_sum_erase _ _ ha, add_sub_cancel_right, cancel_off _ _ _, add_zero,pow_two]
    · intro e he h
      rw [mem_erase]
      refine ⟨?_,mem_mons.mpr (hf h)⟩
      intro hh
      exact (mem_erase.mp he).1 (by simpa using (sub_eq_iff_eq_add.mp hh).symm)
    · intro e he h
      apply (mem_erase.mp he).1
      funext i
      have hi := congrFun h i
      simp only [Pi.add_apply,Pi.sub_apply] at hi
      omega
  · have hz : f a = 0 := by by_contra hn; exact ha (mem_mons.mpr (hf hn))
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    apply cancel_off
    · exact fun _ _ h => mem_mons.mpr (hf h)
    · intro e he h
      apply ha
      have : e = a := by
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply,Pi.sub_apply] at hi
        omega
      rwa [← this]

lemma dual_aux (k : Type) [Field k] (W : Type) [AddCommGroup W] [Module k W]
    (x : W) (hx : x ≠ 0) : ∃ R : W →+ k, R x = 1 ∧ ∀ (a : k) b, R (a • b) = a * R b := by
  obtain ⟨R,hr⟩ := Module.Projective.exists_dual_eq_one k hx
  exact ⟨R.toAddMonoidHom,hr,fun a b => R.map_smul a b⟩

lemma extract_exists (k : Type) [Field k] [CharP k 2] :
    ∃ R : k →+ k, R 1 = 1 ∧ ∀ a b, R (a^2 * b) = a * R b := by
  let : Module k k := (frobenius k 2).toModule
  exact dual_aux k k 1 one_ne_zero

def Differential (d : k →+ k) := ∀ a b, d (a*b) = d a * b + a * d b

def Generic (b : Rows m r k) (l : Fin m → k) :=
  (∀ v, ∃ d : k →+ k, Differential d ∧ (∀ i w, d (b i w) = 0) ∧
    ∀ w, d (l w) = if w = v then 1 else 0) ∧
  ∀ i v, ∃ d : k →+ k, Differential d ∧
    ∀ j w, d (b j w) = if j = i ∧ w = v then 1 else 0

def derivS (d : k →+ k) (f : Series m k) : Series m k := fun a => d (f a)

lemma derive_L {d : k →+ k} (hd : Differential d) (w : Fin m → k) (f : Series m k) :
    derivS d (L w f) = L (fun v => d (w v)) f + L w (derivS d f) := by
  funext a
  unfold Differential at hd
  simp only [derivS,L_at,map_sum,hd,sum_add_distrib,Pi.add_apply]

lemma L_square (w : Fin m → k) (f : Series m k) (a) :
    L w (L w f) a = ∑ v, w v ^ 2 * f (a - unit v - unit v) := by
  let P := fun i j => w i * (w j * f (a - unit i - unit j))
  have h (s : Finset (Fin m)) : ∑ i ∈ s, ∑ j ∈ s, P i j = ∑ i ∈ s, P i i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [sum_insert hi,sum_add_distrib,ih]
      have he : (∑ j ∈ s, P j i) = ∑ j ∈ s, P i j := by
        apply sum_congr rfl
        intro j _
        unfold P
        rw [sub_right_comm,mul_left_comm]
      rw [he,add_assoc,← add_assoc (∑ j ∈ s, P i j),dbl,zero_add]
  simp only [L_at,mul_sum,pow_two,mul_assoc]
  exact h univ

lemma derive_LL {d : k →+ k} (hd : Differential d) (w : Fin m → k) (f : Series m k) :
    derivS d (L w (L w f)) = L w (L w (derivS d f)) := by
  rw [derive_L hd,derive_L hd,map_add,L_comm (fun v => d (w v)),← add_assoc]
  have h : ∀ u : Series m k, u+u=0 := fun u => funext fun a => dbl (u a)
  rw [h,zero_add]

lemma constant_times {d : k →+ k} (hd : Differential d) (hf : homogeneous z f) :
    derivS d (times z f f) = 0 := by
  funext a
  change d (times z f f a) = 0
  by_cases h : ∃ e, a = e + e
  · obtain ⟨e,rfl⟩ := h
    rw [times_square hf, pow_two, hd, mul_comm (d _), dbl]
  · have he : times z f f a = 0 := by
      apply cancel_off
      · exact fun _ _ h' => mem_mons.mpr (hf h')
      · exact fun e _ he => h ⟨e,sub_eq_iff_eq_add.mp he⟩
    rw [he,map_zero]

def rowOp (b : Rows m r k) (J : Finset (Fin r)) (i : Fin r) (u : Series m k) :=
  if i ∈ J then L (b i) (L (b i) u) else L (b i) u

def InRows (X : Complex m) (b : Rows m r k) (J : Finset (Fin r)) (f : Series m k) :=
  ∃ g : Fin r → Series m k, (∀ i, pos (g i)) ∧
    Eqv X f (∑ i, rowOp b J i (g i))

lemma in_empty (h : IdealMem X b univ f) : InRows X b ∅ f := by
  simpa [InRows,IdealMem,comb,rowOp] using h

lemma row_pos (b : Rows m r k) (J) (i) (hf : pos f) : pos (rowOp b J i f) := by
  rw [rowOp]
  split
  · exact pos_L (pos_L hf _) _
  · exact pos_L hf _

lemma pos_sum {ι : Type} (s : Finset ι) (f : ι → Series m k)
    (h : ∀ i, pos (f i)) : pos (∑ i ∈ s, f i) := by
  intro a he
  by_contra hn
  apply he
  rw [Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  by_contra h'
  exact hn (h _ h')

lemma in_deriv {d : k →+ k} (hd : Differential d)
    (hb : ∀ i ∉ J, ∀ v, d (b i v) = 0) (h : InRows X b J f) :
    InRows X b J (derivS d f) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => derivS d (g i), ?_, ?_⟩
  · intro i a ha
    by_contra hn
    have hh : g i a = 0 := by by_contra h'; exact hn (hg _ h')
    simp [derivS,hh] at ha
  · intro a ha
    rw [derivS, he _ ha, Finset.sum_apply, Finset.sum_apply, map_sum]
    apply sum_congr rfl
    intro i _
    change derivS d (rowOp b J i (g i)) a = _
    by_cases hi : i ∈ J
    · simp only [rowOp, if_pos hi,derive_LL hd]
    · simp only [rowOp, if_neg hi,derive_L hd, hb i hi]
      simp [L_at]

lemma in_jump (hX : Mesh.Down X) (hf : pos f) (h : InRows X b J f)
    {i : Fin r} (hi : i ∉ J) : InRows X b (insert i J) (L (b i) f) := by
  obtain ⟨g,hg,he⟩ := h
  let w := fun j => if j = i then g i else L (b i) (g j)
  refine ⟨w,fun j => ?_,?_⟩
  · unfold w
    split
    · exact hg _
    · exact pos_L (hg _) _
  · have hh := eqv_L hX he hf (pos_sum _ _ fun j => row_pos _ _ _ (hg j)) (b i)
    rw [map_sum] at hh
    suffices (∑ j, L (b i) (rowOp b J j (g j))) = ∑ j, rowOp b (insert i J) j (w j) by
      rwa [← this]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [rowOp,w,hi]
    · simp only [w,hj,if_false,rowOp,mem_insert,false_or]
      split
      · rw [L_comm (b i) (b j), L_comm (b i) (b j)]
      · exact L_comm _ _ _

def Kill (X : Complex m) (b : Rows m r k) : ℕ → Series m k → Prop
  | 0, f => InRows X b univ f
  | n+1, f => ∀ v, Kill X b n (mult v f)

lemma derive_mult {d : k →+ k} (hd : Differential d) {w : Fin m → k} {v : Fin m}
    (hw : ∀ i, d (w i) = if i = v then 1 else 0) (h : derivS d f = 0) :
    derivS d (L w f) = mult v f := by
  rw [derive_L hd,h,map_zero,add_zero]
  funext a
  simp [L_at,hw, mult]

lemma kill_rows (hX : Mesh.Down X) {l : Fin m → k} (hb : Generic b l)
    (hf : pos f) (hc : ∀ d, Differential d → derivS d f = 0)
    (h : InRows X b J f) (n : ℕ) (hn : n + J.card = r) : Kill X b n f := by
  induction n generalizing f J with
  | zero =>
    have he : J = univ := Finset.eq_univ_of_card J (by rw [Fintype.card_fin]; omega)
    subst J
    exact h
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, i ∉ J := by
      by_contra! hh
      rw [eq_univ_of_forall hh,card_univ,Fintype.card_fin] at hn
      omega
    intro v
    obtain ⟨d,hd,hd'⟩ := hb.2 i v
    have he := in_deriv hd (J := insert i J) (fun j hj u => by
      have hji : j ≠ i := by rintro rfl; simp at hj
      simp [hd',hji]) (in_jump hX hf h hi)
    rw [derive_mult hd (v := v) (by simp [hd']) (hc d hd)] at he
    apply ih (pos_mult hf _) _ he (by rw [card_insert_of_notMem hi]; omega)
    intro D hD
    funext a
    exact congrFun (hc D hD) (a - unit v)

lemma full_extract (h : InRows X b univ u) (hsq : ∀ a, u (a+a) = f a ^ 2) :
    IdealMem X b univ f := by
  obtain ⟨R,h1,hR⟩ := extract_exists k
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i a => R (g i (a+a)),?_,?_⟩
  · intro i a ha j
    have h' : g i (a+a) ≠ 0 := fun h => ha (by dsimp; rw [h,map_zero])
    have := hg i h' j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    change 0 ≤ a j
    omega
  · intro a ha
    have heq : nz (a+a) = nz a := by
      ext i; rw [mem_nz,mem_nz,Pi.add_apply]; omega
    have h' := congrArg R (he (a+a) (by rwa [heq]))
    rw [hsq, show R (f a ^ 2) = f a by simpa [h1] using hR (f a) 1,
      Finset.sum_apply, map_sum] at h'
    rw [h',comb_at]
    apply sum_congr rfl
    intro i _
    rw [rowOp, if_pos (mem_univ _),L_square,map_sum,L_at]
    apply sum_congr rfl
    intro v _
    rw [hR,show a+a-unit v-unit v = (a-unit v)+(a-unit v) by abel]

lemma in_mult (hX : Mesh.Down X) (hf : pos f) (h : InRows X b univ f) (v : Fin m) :
    InRows X b univ (mult v f) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => mult v (g i),fun i => pos_mult (hg i) _,?_⟩
  intro a ha
  have hh : f (a-unit v) = (∑ i, rowOp b univ i (g i)) (a-unit v) := by
    by_cases hn : 0 ≤ a-unit v
    · exact he _ (hX (nz_diff (e := unit v) (by intro j; simp [unit_at]; split <;> norm_num) hn) ha)
    · have hp := pos_sum univ _ fun i => row_pos b univ i (hg i)
      have h1 : f (a-unit v) = 0 := by by_contra h; exact hn (hf h)
      have h2 := not_imp_comm.mp (@hp (a-unit v)) hn
      exact h1.trans h2.symm
  rw [mult,hh,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [rowOp,mem_univ,if_true,L_square,mult]
  apply sum_congr rfl
  intro j _
  rw [show a - unit v - unit j - unit j = a - unit j - unit j - unit v by abel]

lemma kill_down (hX : Mesh.Down X) (hu : pos u) (hs : ∀ {z : ℤ} {f : Series m k}, homogeneous z f → z < r →
      (∀ v, IdealMem X b univ (mult v f)) → IdealMem X b univ f)
    (hf : homogeneous z f) (hsq : ∀ a, u (a+a) = f a ^ 2)
    {n : ℕ} (h : Kill X b n u) (hn : (n : ℤ) + 2*z ≤ 2*r) :
    IdealMem X b univ f := by
  induction n using Nat.strong_induction_on generalizing f u z with
  | h n ih =>
    cases n with
    | zero => exact full_extract h hsq
    | succ n =>
      apply hs hf (by omega)
      intro v
      have hm : homogeneous (z+1) (mult v f) := by
        intro a ha
        have he := (hf (show f (a-unit v) ≠ 0 from ha)).2
        rw [wt_sub,wt_unit] at he
        exact ⟨pos_mult hf.pos v ha,by omega⟩
      have he (a) : mult v (mult v u) (a+a) = mult v f a ^ 2 := by
        rw [mult,mult,show a+a-unit v-unit v = (a-unit v)+(a-unit v) by abel]
        exact hsq _
      cases n with
      | zero =>
        apply full_extract _ he
        exact in_mult hX (pos_mult hu v) (h v) v
      | succ n => exact ih n (by omega) (pos_mult (pos_mult hu v) v) hm he (h v v) (by omega)

/-- In characteristic two, differentiating a square gives zero. After
multiplication by one parameter its derivative replaces that parameter by
a chosen variable and doubles the corresponding generator of the ideal. -/
lemma lefschetz_aux (hX : Mesh.Down X)
    (hs : ∀ {z : ℤ} {f : Series m k}, homogeneous z f → z < r →
      (∀ v, IdealMem X b univ (mult v f)) → IdealMem X b univ f)
    {l : Fin m → k} (hb : Generic b l) (hf : homogeneous z f) (hz : 2*z < r)
    (h : IdealMem X b univ (L l f)) : IdealMem X b univ f := by
  have hp := times_pos z f hf.pos
  have hh := times_ideal hX z f (pos_L hf.pos _) h
  rw [times_L] at hh
  apply kill_down hX hp hs hf (times_square hf) (n := r+1) _ (by omega)
  intro v
  obtain ⟨d,hd,hb',hl⟩ := hb.1 v
  have he := in_deriv hd (fun i _ => hb' i) (in_empty hh)
  rw [derive_mult hd hl (constant_times hd hf)] at he
  apply kill_rows hX hb (pos_mult hp v) _ he r (by simp)
  intro D hD
  funext a
  exact congrFun (constant_times hD hf) (a - unit v)

lemma extend_diff {R : Type} [CommRing R] (ι : R →+* k)
    (hin : Function.Injective ι)
    (hs : ∀ x : k, ∃ a b : R, ι b ≠ 0 ∧ x * (ι b)^2 = ι a)
    (D : R →+ R) (hd : ∀ a b, D (a*b) = D a*b + a*D b) :
    ∃ d : k →+ k, Differential d ∧ ∀ a, d (ι a) = ι (D a) := by
  have hsquare (a b : R) : ι (D (a * b^2)) = ι (D a) * (ι b)^2 := by
    rw [hd,map_add,map_mul,map_pow,map_mul, pow_two b,hd b b,map_add,map_mul,map_mul,
      mul_comm (ι (D b)),dbl,mul_zero,add_zero]
  choose A B hB hA using hs
  let g : k → k := fun x => ι (D (A x)) / (ι (B x))^2
  have law (x : k) (a b : R) (he : x * (ι b)^2 = ι a) :
      g x * (ι b)^2 = ι (D a) := by
    have h : A x * b^2 = a * B x ^ 2 := by
      apply hin
      rw [map_mul,map_mul,map_pow,map_pow,← he,← hA x]
      ring
    have hh := congrArg (fun y => ι (D y)) h
    rw [hsquare,hsquare] at hh
    unfold g
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ (hB _))]
    exact hh
  have add (x y) : g (x+y) = g x + g y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (hB x) (hB y)))
    rw [← map_mul, law (x+y) (A x * B y ^ 2 + A y * B x ^ 2) _ (by
      simp only [map_add,map_mul,map_pow,← hA x,← hA y]
      ring),map_add,map_add,hsquare,hsquare,map_mul,mul_pow]
    rw [← law x _ _ (hA x),← law y _ _ (hA y)]
    ring
  have mul (x y) : g (x*y) = g x * y + x * g y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (hB x) (hB y)))
    rw [← map_mul, law (x*y) (A x * A y) _ (by
      rw [map_mul,map_mul,← hA x,← hA y]; ring),hd,map_add,map_mul,map_mul,map_mul,mul_pow]
    rw [← law x _ _ (hA x),← law y _ _ (hA y),← hA x,← hA y]
    ring
  have gz : g 0 = 0 := by simpa [dbl] using add 0 0
  refine ⟨⟨⟨g,gz⟩,add⟩,mul,?_⟩
  intro a
  exact (show g (ι a) = _ by simpa using law (ι a) a 1 (by simp))

abbrev Params (m r : ℕ) := MvPolynomial (Option (Fin r) × Fin m) (ZMod 2)
abbrev FieldP (m r : ℕ) := FractionRing (Params m r)

def coeffP (i : Option (Fin r)) (v : Fin m) : FieldP m r :=
  algebraMap _ _ (MvPolynomial.X (i,v) : Params m r)

lemma exists_diff (i : Option (Fin r)) (v : Fin m) :
    ∃ d : FieldP m r →+ FieldP m r, Differential d ∧
    ∀ j w, d (coeffP j w) = if j = i ∧ w = v then 1 else 0 := by
  let ι := algebraMap (Params m r) (FieldP m r)
  have hi := IsFractionRing.injective (Params m r) (FieldP m r)
  have hs : ∀ x : FieldP m r, ∃ a b : Params m r, ι b ≠ 0 ∧ x * (ι b)^2 = ι a := by
    intro x
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (Params m r) x
    have h : ι b ≠ 0 := (map_ne_zero_iff ι hi).mpr (nonZeroDivisors.ne_zero hb)
    refine ⟨a*b,b,h,?_⟩
    rw [← he,map_mul]
    change ι a / ι b * (ι b)^2 = ι a * ι b
    field_simp
  let D := MvPolynomial.pderiv (R := ZMod 2) (i,v)
  have hD (a b : Params m r) : D (a*b) = D a*b + a*D b := by
    simp only [D, MvPolynomial.pderiv_mul]
  obtain ⟨d,hd,h⟩ := extend_diff ι hi hs D.toLinearMap.toAddMonoidHom hD
  refine ⟨d,hd,fun j w => ?_⟩
  unfold coeffP
  change d (ι _) = _
  rw [h]
  simp [D, MvPolynomial.pderiv_X,Pi.single_apply, apply_ite ι]

lemma generic_params (m r : ℕ) :
    Generic (fun (i : Fin r) (v : Fin m) => coeffP (some i) v) (coeffP none) := by
  constructor
  · intro v
    obtain ⟨d,hd,h⟩ := exists_diff (r := r) none v
    exact ⟨d,hd,by simp [h],by simp [h]⟩
  · intro i v
    obtain ⟨d,hd,h⟩ := exists_diff (some i) v
    exact ⟨d,hd,by simp [h]⟩

lemma frame_params (hX : SphereData X r) :
    Frame X (fun (i : Fin r) (v : Fin m) => coeffP (some i) v) := by
  intro u hu x hx
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥u ≤ Fintype.card (Fin r) by simpa using hX.max u hu)
  let A : Matrix ↥u ↥u (Params m r) :=
    Matrix.of fun a b => MvPolynomial.X (some (j a),b.val)
  let ev : (Option (Fin r) × Fin m) → ZMod 2 :=
    fun z => if ∃ i : ↥u, z = (some (j i),i.val) then 1 else 0
  have hid : A.map (MvPolynomial.eval ev) = 1 := by
    ext a b
    simp only [Matrix.map_apply,A,Matrix.of_apply,MvPolynomial.eval_X,ev,Matrix.one_apply]
    have h : (∃ i : ↥u, (some (j a),b.val) = (some (j i),i.val)) ↔ a = b := by
      simp only [Prod.mk.injEq,Option.some.injEq,j.injective.eq_iff]
      constructor
      · rintro ⟨i,rfl,h⟩; exact Subtype.ext h.symm
      · rintro rfl; exact ⟨a,rfl,rfl⟩
    split_ifs <;> first | rfl | tauto
  have hdet : A.det ≠ 0 := by
    intro he
    have h : MvPolynomial.eval ev A.det = (A.map (MvPolynomial.eval ev)).det := (MvPolynomial.eval ev).map_det A
    rw [he,map_zero,hid,Matrix.det_one] at h
    exact zero_ne_one h
  let ι := algebraMap (Params m r) (FieldP m r)
  let B := A.map ι
  have hB : IsUnit B.det := by
    have h : ι A.det = B.det := ι.map_det A
    rw [← h]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hdet)
  let a : ↥u := ⟨x,hx⟩
  refine ⟨fun i => ∑ y : ↥u, if i = j y then B⁻¹ a y else 0,?_⟩
  intro v hv
  let c : ↥u := ⟨v,hv⟩
  calc
    _ = (B⁻¹ * B) a c := by
      simp only [sum_mul]
      rw [sum_comm,Matrix.mul_apply]
      apply sum_congr rfl
      intro y _
      simp [ite_mul]
      exact Or.inl rfl
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ hB,Matrix.one_apply]
      simp [a,c,eq_comm]

open Module

def homogeneousSpace (m : ℕ) (k : Type) [Field k] (z : ℤ) : Submodule k (Series m k) where
  carrier := {f | homogeneous z f}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro f g h u a ha
    by_cases he : f a = 0
    · exact u (a := a) (by simpa [he] using ha)
    · exact h he
  smul_mem' c _ h := fun a ha => h (a := a) (fun e => ha (by simp [e]))

def lead (f : Series m k) (a : Ex m) :=
  f a ≠ 0 ∧ ∀ e, f e ≠ 0 → toLex e ≤ toLex a

def marked (P : Submodule k (Series m k)) (a : Ex m) :=
  ∃ f ∈ P, lead f a

lemma supported_finite (P : Submodule k (Series m k)) (s : Finset (Ex m))
    (hs : ∀ f ∈ P, ∀ a, f a ≠ 0 → a ∈ s) : FiniteDimensional k P := by
  let L : P →ₗ[k] (↥s → k) :=
    { toFun := fun f i => f.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective L
  intro f g h
  apply Subtype.ext
  funext a
  by_cases ha : a ∈ s
  · exact congrFun h ⟨a,ha⟩
  · have hz (u : P) : u.val a = 0 := by by_contra hn; exact ha (hs _ u.2 a hn)
    rw [hz f,hz g]

lemma rank_marked (s : Finset (Ex m)) (P : Submodule k (Series m k))
    (hs : ∀ f ∈ P, ∀ a, f a ≠ 0 → a ∈ s) :
    finrank k P = (s.filter (marked P)).card := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · have he : P = ⊥ := by
        apply bot_unique
        intro f hf
        change f = 0
        funext a
        change f a = 0
        by_contra h
        exact notMem_empty _ (hs _ hf _ h)
      rw [he]; simp
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image toLex hn
    by_cases hm : marked P a
    · let T : Submodule k (Series m k) :=
        { carrier := {f | f ∈ P ∧ f a = 0}
          zero_mem' := ⟨P.zero_mem,rfl⟩
          add_mem' := fun h g => ⟨P.add_mem h.1 g.1,by simp [h.2,g.2]⟩
          smul_mem' := fun c _ h => ⟨P.smul_mem c h.1,by simp [h.2]⟩ }
      have ht : ∀ f ∈ T, ∀ e, f e ≠ 0 → e ∈ s.erase a := by
        intro f hf e he
        exact mem_erase.mpr ⟨fun h => he (h.symm ▸ hf.2), hs f hf.1 e he⟩
      have hi := ih _ (erase_ssubset ha) T ht
      have heq : (s.erase a).filter (marked T) = (s.filter (marked P)).erase a := by
        ext e
        simp only [mem_filter,mem_erase]
        constructor
        · rintro ⟨⟨hne,h⟩,f,hf,hf'⟩
          exact ⟨hne,h,f,hf.1,hf'⟩
        · rintro ⟨hne,h,f,hf,hf'⟩
          refine ⟨⟨hne,h⟩,f,⟨hf,?_⟩,hf'⟩
          by_contra hh
          exact hne (toLex.injective (le_antisymm (hmax _ h) (hf'.2 _ hh)))
      have hma := mem_filter.mpr (show a ∈ s ∧ marked P a from ⟨ha,hm⟩)
      rw [heq,card_erase_of_mem hma] at hi
      let E : P →ₗ[k] k :=
        { toFun := fun f => f.val a
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      let iso : T ≃ₗ[k] LinearMap.ker E :=
        { toFun := fun f => ⟨⟨f.val,f.2.1⟩, f.2.2⟩
          invFun := fun f => ⟨f.val.val,f.val.2,f.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsur : Function.Surjective E := by
        obtain ⟨f,hf,hf'⟩ := hm
        intro y
        refine ⟨(y / f a) • (⟨f,hf⟩ : P),?_⟩
        exact div_mul_cancel₀ _ hf'.1
      have := supported_finite P s hs
      have hdim := E.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_self,← iso.finrank_eq] at hdim
      have hp : 0 < (s.filter (marked P)).card := card_pos.mpr ⟨_,hma⟩
      omega
    · have ht : ∀ f ∈ P, ∀ e, f e ≠ 0 → e ∈ s.erase a := by
        intro f hf e he
        refine mem_erase.mpr ⟨?_,hs _ hf _ he⟩
        rintro rfl
        exact hm ⟨f,hf,he,fun v hv => hmax v (hs _ hf _ hv)⟩
      have he : (s.erase a).filter (marked P) = s.filter (marked P) := by
        ext i; simp only [mem_filter, mem_erase]; grind
      rw [← he]
      exact ih _ (erase_ssubset ha) P ht

def piece (P : Submodule k (Series m k)) (z : ℤ) := homogeneousSpace m k z ⊓ P

lemma hsupp (P : Submodule k (Series m k)) (z : ℤ) :
    ∀ f ∈ piece P z, ∀ a, f a ≠ 0 → a ∈ mons m z :=
  fun f h _ he => mem_mons.mpr ((show homogeneous z f from h.1) he)

instance piece_finite (P : Submodule k (Series m k)) (z : ℤ) :
    FiniteDimensional k (piece P z) := supported_finite _ _ (hsupp P z)

def hilb (P : Submodule k (Series m k)) (z : ℤ) : ℤ :=
  ((mons m z).card : ℤ) - finrank k (piece P z)

lemma hilb_eq (P : Submodule k (Series m k)) (z : ℤ) :
    hilb P z = (((mons m z).filter fun a => ¬ marked (piece P z) a).card : ℤ) := by
  unfold hilb
  rw [rank_marked _ _ (hsupp P z)]
  have := card_filter_add_card_filter_not (s := mons m z) (marked (piece P z))
  omega

lemma all_rank (m : ℕ) (k : Type) [Field k] [CharP k 2] (z : ℤ) :
    finrank k (piece (⊤ : Submodule k (Series m k)) z) = (mons m z).card := by
  rw [rank_marked _ _ (hsupp _ _)]
  congr 1
  apply filter_true_of_mem
  intro a ha
  let f : Series m k := fun e => if e = a then 1 else 0
  refine ⟨f, ⟨?_, Submodule.mem_top⟩, by simp [f], ?_⟩
  · intro e he
    have : e = a := by by_contra h; simp [f,h] at he
    exact mem_mons.mp (this.symm ▸ ha)
  · intro e he
    have : e = a := by by_contra h; simp [f,h] at he
    rw [this]

lemma L_smul (w : Fin m → k) (c : k) (f : Series m k) :
    L w (c • f) = c • L w f := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, L_at, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def ideal (X : Complex m) (b : Rows m r k) (J : Finset (Fin r)) :
    Submodule k (Series m k) where
  carrier := {f | IdealMem X b J f}
  zero_mem' := ⟨0,fun _ => pos_zero,fun a _ => by simp [comb]⟩
  add_mem' := by
    rintro f g ⟨p,hp,h⟩ ⟨q,hq,h'⟩
    refine ⟨p+q,fun i => pos_add (hp _) (hq _),fun a ha => ?_⟩
    rw [Pi.add_apply,h _ ha,h' _ ha]
    simp only [comb,Pi.add_apply,map_add,sum_add_distrib]
  smul_mem' := by
    rintro c f ⟨p,hp,h⟩
    refine ⟨c • p,?_,?_⟩
    · intro i a ha
      exact hp i (a := a) (fun e => ha (by simp [e]))
    · intro a ha
      rw [Pi.smul_apply,h _ ha]
      simp only [comb,Pi.smul_apply,L_smul,← Finset.smul_sum]

lemma ideal_L (hX : Mesh.Down X) (hf : pos f) (h : f ∈ ideal X b J) (l : Fin m → k) :
    L l f ∈ ideal X b J := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => L l (g i),fun i => pos_L (hg i) _,?_⟩
  have hh := eqv_L hX he hf (pos_comb _ _ hg) l
  unfold comb at *
  rw [map_sum] at hh
  simp_rw [L_comm l] at hh
  exact hh

def augment (P : Submodule k (Series m k)) (l : Fin m → k) :
    Submodule k (Series m k) where
  carrier := {f | ∃ g, pos g ∧ f + L l g ∈ P}
  zero_mem' := ⟨0,pos_zero,by simp⟩
  add_mem' := by
    rintro f g ⟨u,hu,h⟩ ⟨w,hw,h'⟩
    exact ⟨_,pos_add hu hw,by rw [map_add,add_add_add_comm]; exact P.add_mem h h'⟩
  smul_mem' := by
    rintro c f ⟨u,hu,h⟩
    refine ⟨c • u,fun a ha => hu (a := a) (fun e => ha (by simp [e])),?_⟩
    rw [L_smul,← smul_add]
    exact P.smul_mem _ h

lemma dblS (f : Series m k) : f+f=0 := funext fun i => dbl (f i)

lemma ideal_step {i : Fin r} (hi : i ∉ J) :
    ideal X b (insert i J) = augment (ideal X b J) (b i) := by
  ext f
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨_,hg i,g,hg,fun a ha => ?_⟩
    rw [Pi.add_apply,he _ ha]
    unfold comb
    rw [sum_insert hi,Pi.add_apply,add_right_comm,dbl,zero_add]
  · rintro ⟨u,hu,g,hg,he⟩
    let p := fun j => if j = i then u else g j
    have hp (j) : pos (p j) := by unfold p; split; exact hu; exact hg j
    refine ⟨p,hp,fun a ha => ?_⟩
    have hc : comb b J p = comb b J g := by
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [p,hji]
    have hi' : comb b (insert i J) p = L (b i) u + comb b J g := by
      rw [← hc]
      unfold comb
      rw [sum_insert hi, show p i = u by simp [p]]
    rw [hi',Pi.add_apply,← he _ ha,Pi.add_apply,add_comm (f a),← add_assoc,dbl,zero_add]

lemma slice_ideal (h : f ∈ ideal X b J) (z : ℤ) : slice z f ∈ ideal X b J := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => slice (z-1) (g i),fun i => (pos_slice (hg i) _).pos,?_⟩
  intro a ha
  rw [← slice_comb]
  simp only [slice,he _ ha]

lemma slice_add (z : ℤ) (f g : Series m k) : slice z (f+g) = slice z f + slice z g := by
  funext a
  simp only [slice,Pi.add_apply]
  split <;> simp

lemma rank_step (hX : Mesh.Down X) (l : Fin m → k)
    (hreg : ∀ g, homogeneous (z-1) g → L l g ∈ ideal X b J → g ∈ ideal X b J) :
    hilb (augment (ideal X b J) l) z = hilb (ideal X b J) z - hilb (ideal X b J) (z-1) := by
  let P := ideal X b J
  let A := piece (⊤ : Submodule k (Series m k)) (z-1)
  let B := piece P z
  let C := piece (augment P l) z
  let U := piece P (z-1)
  have hom (g : A) : homogeneous (z-1) g.val := g.2.1
  have hl (g : A) : homogeneous z (L l g.val) := by simpa using hom_L (hom g) l
  let T : (A × B) →ₗ[k] C :=
    { toFun := fun p => ⟨L l p.1.val + p.2.val, hom_add (hl p.1) p.2.2.1,
        p.1.val,(hom p.1).pos, by rw [add_right_comm,dblS,zero_add]; exact p.2.2.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change L l (x.1.val + y.1.val) + (x.2.val + y.2.val) = _
        rw [map_add,add_add_add_comm]; rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        change L l (c • x.1.val) + c • x.2.val = _
        rw [L_smul,← smul_add]; rfl }
  have hsur : Function.Surjective T := by
    intro y
    obtain ⟨g,hg,hp⟩ := y.2.2
    let u : A := ⟨slice (z-1) g,pos_slice hg _,Submodule.mem_top⟩
    have he : y.val + L l u.val ∈ P := by
      have hh := slice_ideal hp z
      have hy : homogeneous z y.val := y.2.1
      have heq : slice z (y.val + L l g) = y.val + L l u.val := by
        rw [slice_add,hy.slice_self,slice_L]
      rwa [heq] at hh
    refine ⟨(u,⟨_,hom_add y.2.1 (hl u),he⟩),?_⟩
    apply Subtype.ext
    change L l u.val + (y.val + L l u.val) = y.val
    rw [add_comm y.val,← add_assoc,dblS,zero_add]
  have hker (x : LinearMap.ker T) : L l x.val.1.val = x.val.2.val := by
    have h : L l x.val.1.val + x.val.2.val = 0 := congrArg Subtype.val x.2
    exact add_right_cancel (h.trans (dblS _).symm)
  let e : LinearMap.ker T ≃ₗ[k] U :=
    { toFun := fun p => ⟨p.val.1.val,(hom p.val.1),hreg _ (hom _) (by rw [hker]; exact p.val.2.2.2)⟩
      invFun := fun x =>
        let a : A := ⟨x.val,x.2.1,Submodule.mem_top⟩
        let d : B := ⟨L l a.val,hl a,ideal_L hX (hom a).pos x.2.2 l⟩
        ⟨(a,d), by
          apply LinearMap.mem_ker.mpr
          apply Subtype.ext
          exact dblS (L l a.val)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext (hker x))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,e.finrank_eq,finrank_prod] at h
  change finrank k (piece (augment (ideal X b J) l) z) + finrank k (piece (ideal X b J) (z-1)) =
    finrank k (piece (⊤ : Submodule k (Series m k)) (z-1)) + finrank k (piece (ideal X b J) z) at h
  rw [all_rank] at h
  unfold hilb
  omega

lemma empty_count (X : Complex m) (b : Rows m r k) (z : ℤ) :
    hilb (ideal X b ∅) z = (((mons m z).filter (fun a => X (nz a))).card : ℤ) := by
  rw [hilb_eq]
  congr 2
  apply filter_congr
  intro a ha
  constructor
  · intro hn
    by_contra hx
    apply hn
    let f : Series m k := fun e => if e = a then 1 else 0
    refine ⟨f,⟨?_,?_⟩,by simp [f],?_⟩
    · intro e he
      have : e = a := by by_contra h; simp [f,h] at he
      exact mem_mons.mp (this.symm ▸ ha)
    · refine ⟨0,fun _ => pos_zero,fun e he => ?_⟩
      have h : e ≠ a := by rintro rfl; contradiction
      simp [comb,f,h]
    · intro e he
      have : e = a := by by_contra h; simp [f,h] at he
      rw [this]
  · rintro hx ⟨f,⟨_,g,hg,he⟩,h,_⟩
    exact h (by simpa [comb] using he _ hx)

def countFace (s : Finset (Fin m)) (z : ℤ) : ℤ :=
  ((mons m z).filter fun a => nz a = s).card

lemma empty_sum (X : Complex m) (b : Rows m r k) (z : ℤ) :
    hilb (ideal X b ∅) z = ∑ s ∈ univ.filter X, countFace s z := by
  rw [empty_count]
  simp only [countFace,← sum_boole]
  rw [sum_comm (s := univ.filter X)]
  apply sum_congr rfl
  intro a _
  simp

lemma nz_unit (a : Ex m) (ha : 0 ≤ a) (i : Fin m) :
    nz (a+unit i) = insert i (nz a) := by
  ext j
  rw [mem_nz,mem_insert,mem_nz,Pi.add_apply,unit_at]
  have hh : 0 ≤ a j := ha j
  split <;> simp_all <;> omega

lemma countFace_diff {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) (z : ℤ) :
    countFace (insert i s) z - countFace (insert i s) (z-1) = countFace s (z-1) := by
  let M := fun (s : Finset (Fin m)) (z : ℤ) => (mons m z).filter fun a => nz a = s
  have hd : Disjoint (M (insert i s) (z-1)) (M s (z-1)) := by
    rw [disjoint_left]
    intro a ha hb
    have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    exact hi (h ▸ mem_insert_self _ _)
  have he : ((M (insert i s) (z-1) ∪ M s (z-1)).image (fun a => a+unit i)) =
      M (insert i s) z := by
    ext a
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      have he' : e ∈ mons m (z-1) ∧ (nz e = insert i s ∨ nz e = s) := by
        simpa only [M,mem_union,mem_filter,←and_or_left] using he
      obtain ⟨hp,hw⟩ := mem_mons.mp he'.1
      refine mem_filter.mpr ⟨mem_mons.mpr ⟨add_nonneg hp ?_,?_⟩,?_⟩
      · intro j; simp [unit_at]; split <;> norm_num
      · rw [wt_add,wt_unit]; omega
      · rw [nz_unit e hp]
        rcases he'.2 with h|h <;> simp [h]
    · intro h
      obtain ⟨ha,he⟩ := mem_filter.mp h
      obtain ⟨hp,hw⟩ := mem_mons.mp ha
      have hp' : 0 ≤ a - unit i := by
        intro j
        have hx : a i ≠ 0 := mem_nz.mp (by rw [he]; simp)
        have h : 0 ≤ a j := hp j
        simp only [Pi.zero_apply,Pi.sub_apply,unit_at]
        split
        next e => subst j; omega
        next => omega
      refine mem_image.mpr ⟨a-unit i,?_,sub_add_cancel _ _⟩
      have hm : a-unit i ∈ mons m (z-1) := mem_mons.mpr ⟨hp',by rw [wt_sub,hw,wt_unit]⟩
      have h' := nz_unit _ hp' i
      rw [sub_add_cancel,he] at h'
      simp only [M,mem_union,mem_filter,hm,true_and]
      by_cases ha' : i ∈ nz (a-unit i)
      · exact Or.inl (by rw [h',insert_eq_of_mem ha'])
      · right
        have e := congrArg (fun u : Finset (Fin m) => u.erase i) h'
        simpa [erase_insert hi,erase_insert ha'] using e.symm
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ (fun a b h => add_right_cancel h),card_union_of_disjoint hd] at hc
  change ((M (insert i s) z).card : ℤ) - ((M (insert i s) (z-1)).card : ℤ) = ((M s (z-1)).card : ℤ)
  omega

def diff : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, h, z => h z
  | n+1, h, z => diff n h z - diff n h (z-1)

lemma diff_sum {ι : Type} (s : Finset ι) (h : ι → ℤ → ℤ) (n : ℕ) (z : ℤ) :
    diff n (fun y => ∑ i ∈ s, h i y) z = ∑ i ∈ s, diff n (h i) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [diff, ih, sum_sub_distrib]

lemma diff_insert {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) (n : ℕ) (z : ℤ) :
    diff (n+1) (countFace (insert i s)) z = diff n (countFace s) (z-1) := by
  induction n generalizing z with
  | zero => exact countFace_diff hi z
  | succ n ih => rw [diff,ih,ih,diff]

def coeffZ (p : Polynomial ℤ) (z : ℤ) := if 0 ≤ z then p.coeff z.toNat else 0

open Polynomial in
lemma coeffZ_mul (p : Polynomial ℤ) (z : ℤ) :
    coeffZ (Polynomial.X * p) z = coeffZ p (z-1) := by
  by_cases hn : z < 0
  · rw [coeffZ,coeffZ,if_neg (by omega),if_neg (by omega)]
  by_cases hz : z = 0
  · subst z; simp [coeffZ]
  rw [coeffZ,coeffZ,if_pos (by omega),if_pos (by omega),
    show z.toNat = (z-1).toNat + 1 by omega,coeff_X_mul]

lemma coeffZ_sub (p q : Polynomial ℤ) (z : ℤ) :
    coeffZ (p-q) z = coeffZ p z - coeffZ q z := by
  unfold coeffZ
  split <;> simp

lemma count_empty (m : ℕ) (z : ℤ) : countFace (∅ : Finset (Fin m)) z = coeffZ 1 z := by
  have hz (a : Ex m) : nz a = ∅ ↔ a = 0 := by
    constructor
    · intro h
      funext i
      change a i = 0
      by_contra hn
      exact notMem_empty i (h ▸ mem_nz.mpr hn)
    · rintro rfl; simp [nz]
  by_cases h : z = 0
  · subst z
    have he : ((mons m 0).filter fun a => nz a = ∅) = {0} := by
      ext a
      simp only [mem_filter,mem_mons,hz,mem_singleton]
      constructor
      · exact fun he => he.2
      · rintro rfl; simp [wt]
    rw [countFace,he]; simp [coeffZ]
  · have he : ((mons m z).filter fun a => nz a = ∅) = ∅ := by
      apply filter_false_of_mem
      intro a ha he
      rw [hz] at he
      subst a
      exact h (by simpa [wt] using (mem_mons.mp ha).2.symm)
    rw [countFace,he]
    simp only [card_empty,Nat.cast_zero,coeffZ,Polynomial.coeff_one]
    split_ifs <;> first | rfl | omega

def summand (n j : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ j * (1 - Polynomial.X) ^ (n-j)

lemma diff_count (n : ℕ) (s : Finset (Fin m)) (hs : s.card ≤ n) (z : ℤ) :
    diff n (countFace s) z = coeffZ (summand n s.card) z := by
  induction n generalizing s z with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    subst s; simpa [diff,summand] using count_empty m z
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · have he : summand (n+1) 0 = summand n 0 - Polynomial.X * summand n 0 := by
        simp only [summand,Nat.sub_zero,pow_zero,one_mul,pow_succ']
        ring
      rw [diff,card_empty,he,coeffZ_sub,coeffZ_mul,
        ih ∅ (by simp),ih ∅ (by simp)]
      simp
    · let u := s.erase i
      have hii : i ∉ u := notMem_erase _ _
      have he : insert i u = s := insert_erase hi
      have hu : u.card ≤ n := by rw [← he,card_insert_of_notMem hii] at hs; omega
      rw [← he,diff_insert hii,ih _ hu,card_insert_of_notMem hii]
      have heq : summand (n+1) (u.card+1) = Polynomial.X * summand n u.card := by
        simp only [summand,Nat.add_sub_add_right,pow_succ',mul_assoc]
      rw [heq,coeffZ_mul]

lemma hPoly_sum (hX : SphereData X r) :
    hPolynomial X r = ∑ s ∈ univ.filter X, summand r s.card := by
  unfold hPolynomial
  calc
    _ = ∑ j ∈ range (r+1), ∑ s ∈ univ.filter X,
        if s.card = j then summand r j else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_assoc]
      simp [summand]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have h := hX.max s (mem_filter.mp hs).2
      rw [sum_eq_single_of_mem s.card (mem_range.mpr (by omega)),if_pos rfl]
      intro j _ hj
      exact if_neg (Ne.symm hj)

lemma hPoly_diff (hX : SphereData X r) (z : ℤ) :
    diff r (fun y => ∑ s ∈ univ.filter X, countFace s y) z =
      coeffZ (hPolynomial X r) z := by
  rw [diff_sum, hPoly_sum hX]
  calc
    _ = ∑ s ∈ univ.filter X, coeffZ (summand r s.card) z := by
      exact sum_congr rfl fun s hs => diff_count _ s (hX.max _ (mem_filter.mp hs).2) z
    _ = _ := by
      by_cases h : 0 ≤ z <;> simp [coeffZ,h,Polynomial.finsetSum_coeff]

lemma hilb_rows (hX : Mesh.Down X)
    (hreg : ∀ (J : Finset (Fin r)) i, i ∉ J → ∀ (z : ℤ) f,
      homogeneous z f → L (b i) f ∈ ideal X b J → f ∈ ideal X b J)
    (J : Finset (Fin r)) (z : ℤ) :
    hilb (ideal X b J) z = diff J.card (fun y => ∑ s ∈ univ.filter X, countFace s y) z := by
  induction J using Finset.induction_on generalizing z with
  | empty => exact empty_sum X b z
  | @insert i J hi ih =>
    rw [ideal_step hi,rank_step hX (b i) (hreg J i hi (z-1)),ih,ih,
      card_insert_of_notMem hi,diff]

lemma hilb_g (hX : SphereData X r)
    (hreg : ∀ (J : Finset (Fin r)) i, i ∉ J → ∀ (z : ℤ) f,
      homogeneous z f → L (b i) f ∈ ideal X b J → f ∈ ideal X b J)
    (l : Fin m → k)
    (hlef : ∀ (z : ℤ) f, 2*z < r → homogeneous z f →
      L l f ∈ ideal X b univ → f ∈ ideal X b univ)
    (i : ℕ) (hi : i ≤ r/2) :
    hilb (augment (ideal X b univ) l) i = gEntry (hPolynomial X r) i := by
  rw [rank_step hX.down l (fun f => hlef _ f (by omega)),hilb_rows hX.down hreg,
    hilb_rows hX.down hreg,card_univ,Fintype.card_fin,hPoly_diff hX,hPoly_diff hX]
  cases i <;> simp [coeffZ,gEntry]
  omega

lemma mult_L (v : Fin m) (w : Fin m → k) (f : Series m k) :
    mult v (L w f) = L w (mult v f) := by
  funext a
  simp only [mult,L_at]
  apply sum_congr rfl
  intro i _
  rw [sub_right_comm]

lemma ideal_mult (hX : Mesh.Down X) (hf : pos f) (h : f ∈ ideal X b J) (v : Fin m) :
    mult v f ∈ ideal X b J := by
  have he : mult v f = L (fun i => if i = v then 1 else 0) f := by
    funext a
    simp [mult,L_at]
  rw [he]
  exact ideal_L hX hf h _

lemma aug_mult (hX : Mesh.Down X) {l : Fin m → k} (hf : pos f)
    (h : f ∈ augment (ideal X b J) l) (v : Fin m) :
    mult v f ∈ augment (ideal X b J) l := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨_,pos_mult hg v,?_⟩
  rw [← mult_L]
  exact ideal_mult hX (pos_add hf (pos_L hg _)) he v

lemma lead_shift {a : Ex m} (h : lead f a) (v : Fin m) :
    lead (mult v f) (a + unit v) := by
  refine ⟨by simpa [mult] using h.1,?_⟩
  intro e he
  have hh := h.2 (e - unit v) he
  change toLex e ≤ toLex a + toLex (unit v)
  exact sub_le_iff_le_add.mp hh

lemma marked_up {P : Submodule k (Series m k)}
    (hP : ∀ f, pos f → f ∈ P → ∀ v, mult v f ∈ P) {a : Ex m}
    (h : marked (piece P (wt a)) a) (v : Fin m) :
    marked (piece P (wt (a + unit v))) (a + unit v) := by
  obtain ⟨f,⟨hf,hf'⟩,he⟩ := h
  change homogeneous (wt a) f at hf
  refine ⟨_,⟨?_,hP f hf.pos hf' v⟩,lead_shift he v⟩
  intro e h
  refine ⟨pos_mult hf.pos v h, ?_⟩
  have hh := (hf (show f (e - unit v) ≠ 0 from h)).2
  rw [wt_sub] at hh
  rw [wt_add]
  omega

def expN (a : Fin m → ℕ) : Ex m := fun i => ↑(a i)

lemma expN_wt (a : Fin m → ℕ) : wt (expN a) = (OMA.S_mo_240401.degree a : ℤ) := by
  simp [wt,expN,OMA.S_mo_240401.degree]

lemma expN_inj : Function.Injective (expN (m := m)) := by
  intro a b h
  funext i
  simpa [expN] using congrFun h i

lemma expN_pos (a : Fin m → ℕ) : 0 ≤ expN a := fun _ => Nat.cast_nonneg _

lemma degree_bound (a : Fin m → ℕ) (i : Fin m) : a i ≤ OMA.S_mo_240401.degree a :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)

lemma marked_mono {P : Submodule k (Series m k)}
    (hP : ∀ f, pos f → f ∈ P → ∀ v, mult v f ∈ P) (a c : Fin m → ℕ)
    (hca : ∀ i, c i ≤ a i) (hc : marked (piece P (wt (expN c))) (expN c)) :
    marked (piece P (wt (expN a))) (expN a) := by
  suffices aux : ∀ n : ℕ, ∀ d : Fin m → ℕ, (∀ i, d i ≤ a i) →
      marked (piece P (wt (expN d))) (expN d) →
      OMA.S_mo_240401.degree a - OMA.S_mo_240401.degree d = n →
      marked (piece P (wt (expN a))) (expN a) from aux _ c hca hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hca hc hn
    by_cases he : c = a
    · rwa [← he]
    obtain ⟨v,hv⟩ : ∃ v, c v < a v := by
      by_contra! hn
      exact he (funext fun i => le_antisymm (hca i) (hn i))
    let w := c + (Pi.single v 1 : Fin m → ℕ)
    have hw : ∀ i, w i ≤ a i := by
      intro i
      by_cases hi : i = v
      · subst i; simpa [w] using hv
      · simpa [w,Pi.single_apply,hi] using hca i
    have hdeg : OMA.S_mo_240401.degree w = OMA.S_mo_240401.degree c + 1 := by
      simp [w,OMA.S_mo_240401.degree,sum_add_distrib]
    have hle : OMA.S_mo_240401.degree w ≤ OMA.S_mo_240401.degree a :=
      sum_le_sum fun i _ => hw i
    have heq : expN w = expN c + unit v := by
      funext i
      by_cases hi : i = v <;> simp [expN,w,unit_at,hi]
    refine ih _ ?_ w hw ?_ rfl
    · omega
    · rw [heq]
      exact marked_up hP hc v

def standard (P : Submodule k (Series m k)) (n : ℕ) : Finset (Fin m → ℕ) :=
  (Icc 0 (fun _ => n)).filter fun a => OMA.S_mo_240401.degree a ≤ n ∧
    ¬ marked (piece P (wt (expN a))) (expN a)

lemma mem_standard {P : Submodule k (Series m k)} {n : ℕ} {a : Fin m → ℕ} :
    a ∈ standard P n ↔ OMA.S_mo_240401.degree a ≤ n ∧
      ¬ marked (piece P (wt (expN a))) (expN a) := by
  rw [standard,mem_filter,mem_Icc]
  exact ⟨fun h => h.2,fun h => ⟨⟨fun _ => Nat.zero_le _,fun i =>
    (degree_bound a i).trans h.1⟩,h⟩⟩

lemma standard_card (P : Submodule k (Series m k)) (n i : ℕ) (hi : i ≤ n) :
    (↑((standard P n).filter fun a => OMA.S_mo_240401.degree a = i).card : ℤ) = hilb P i := by
  rw [hilb_eq]
  have he : (((standard P n).filter fun a => OMA.S_mo_240401.degree a = i).image expN) =
      (mons m i).filter fun e => ¬ marked (piece P i) e := by
    ext e
    simp only [mem_image,mem_filter,mem_standard,mem_mons]
    constructor
    · rintro ⟨a,⟨⟨_,h⟩,rfl⟩,rfl⟩
      rw [expN_wt] at h
      exact ⟨⟨expN_pos _, expN_wt a⟩,h⟩
    · rintro ⟨⟨hp,hw⟩,hn⟩
      let a : Fin m → ℕ := fun v => (e v).toNat
      have ha : expN a = e := funext fun v => Int.toNat_of_nonneg (hp v)
      have hd : OMA.S_mo_240401.degree a = i := by
        have := expN_wt a
        rw [ha,hw] at this
        omega
      exact ⟨a,⟨⟨hd.le.trans hi,by rwa [ha,hw]⟩,hd⟩,ha⟩
  rw [← he,card_image_of_injective _ expN_inj]

/-- The standard monomials of the reduction by the extra linear form
give the successive differences in the first half of the h-vector. -/
lemma order_ideal (hX : SphereData X r) (hr : 0 < r) (hb : Frame X b)
    (l : Fin m → k) (hg : Generic b l) :
    ∃ M : Finset (Fin m → ℕ),
      (∀ a ∈ M, ∀ c, (∀ v, c v ≤ a v) → c ∈ M) ∧
      (∀ a ∈ M, OMA.S_mo_240401.degree a ≤ r/2) ∧
      (∀ i ≤ r/2,
        (↑(M.filter fun a => OMA.S_mo_240401.degree a = i).card : ℤ) =
          gEntry (hPolynomial X r) i) := by
  let P := augment (ideal X b univ) l
  refine ⟨standard P (r/2),?_,fun _ ha => (mem_standard.mp ha).1,?_⟩
  · intro a ha c hc
    obtain ⟨hdeg,hn⟩ := mem_standard.mp ha
    rw [mem_standard]
    refine ⟨le_trans (sum_le_sum fun v _ => hc v) hdeg,fun h => hn ?_⟩
    exact marked_mono (P := P) (fun _ h1 h2 v => aug_mult hX.down h1 h2 v) a c hc h
  · intro i hi
    rw [standard_card P _ _ hi]
    exact hilb_g (b := b) hX (fun _ _ hj _ _ hf h => regular hX hr hb hj hf h)
      l (fun _ _ hz hf h => lefschetz_aux hX.down (fun hu hz' hs => socle hX hr hb hu hz' hs)
        hg hf hz h) i hi

lemma sphere_ideal {n : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hh : Nonempty (↥(realization X') ≃ₜ Sphere n)) :
    ∃ M : Finset (Fin m → ℕ),
      (∀ a ∈ M, ∀ c, (∀ v, c v ≤ a v) → c ∈ M) ∧
      (∀ a ∈ M, OMA.S_mo_240401.degree a ≤ (n+1)/2) ∧
      (∀ i ≤ (n+1)/2,
        (↑(M.filter fun a => OMA.S_mo_240401.degree a = i).card : ℤ) =
          gEntry (hPolynomial X' (n+1)) i) := by
  obtain ⟨e⟩ := hh
  have hd : Mesh.Down X' := fun s t => hX.2.2.1 s t
  have hdata : SphereData X' (n+1) := by
    refine ⟨hd,hX.2.2.2.1,?_,fun _ hs hn => Mesh.costar_acyclic hd e hs hn⟩
    intro s hs
    obtain ⟨t,_,he,hsub⟩ := hX.2.2.2.2 _ hs
    exact (card_le_card hsub).trans he.le
  exact order_ideal hdata (Nat.succ_pos _) (frame_params hdata) _ (generic_params _ _)

end

end Faces

/-- Rigidity input for `n = 3, 4`: the lower bound theorem (Barnette, Kalai) for
triangulated spheres, `g₂ ≥ 0`. -/
lemma lower_bound_theorem {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    0 ≤ gEntry (hPolynomial X' (n + 1)) 2 := by
  obtain ⟨M, _, _, hc⟩ := Faces.sphere_ideal X' hX hhom
  rw [← hc 2 (by omega)]
  exact Int.natCast_nonneg _

lemma vertices_lbt {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    n + 2 ≤ m ∧ 0 ≤ gEntry (hPolynomial X' (n + 1)) 2 :=
  ⟨vertices_ge_mid X' hX hhom hn3 hn4, lower_bound_theorem X' hX hhom hn3 hn4⟩

lemma g_theorem_mid {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    ∃ (q : ℕ) (M : Finset (Fin q → ℕ)),
      (∀ a ∈ M, ∀ b, (∀ v, b v ≤ a v) → b ∈ M) ∧
      (∀ a ∈ M, OMA.S_mo_240401.degree a ≤ (n + 1) / 2) ∧
      (∀ i ≤ (n + 1) / 2,
        (↑(M.filter fun a => OMA.S_mo_240401.degree a = i).card : ℤ) =
          gEntry (hPolynomial X' (n + 1)) i) := by
  classical
  obtain ⟨hm, hg2⟩ := vertices_lbt X' hX hhom hn3 hn4
  have h0 : X' ∅ := hX.1
  have h1 : ∀ i, X' {i} := hX.2.1
  have hhalf : (n + 1) / 2 = 2 := by omega
  have g1 := gEntry_one_eq X' h0 h1 (n + 1) (by omega)
  have g2 : gEntry (hPolynomial X' (n + 1)) 2 =
      (hPolynomial X' (n + 1)).coeff 2 - (hPolynomial X' (n + 1)).coeff 1 := rfl
  rw [hcoeff2 X' h0 h1 (n + 1) (by omega), hcoeff1 X' h0 h1 (n + 1) (by omega)] at g2
  set q := m - (n + 2) with hq
  have hmq : (m : ℤ) = q + n + 2 := by rw [hq]; push_cast [Nat.cast_sub hm]; ring
  have hE := edges_le X'
  have hupper : gEntry (hPolynomial X' (n + 1)) 2 ≤ (((q + 1).choose 2 : ℕ) : ℤ) := by
    have a1 := choose_two_mul m
    have a2 := choose_two_mul (n + 1)
    have a3 := choose_two_mul (q + 1)
    have hE' : ((edges X' : ℕ) : ℤ) ≤ ((m.choose 2 : ℕ) : ℤ) := by exact_mod_cast hE
    rw [g2]
    push_cast at a2 a3 ⊢
    rw [hmq] at a1
    rw [hmq]
    push_cast at a1
    nlinarith
  set k := (gEntry (hPolynomial X' (n + 1)) 2).toNat with hk
  have hkz : (k : ℤ) = gEntry (hPolynomial X' (n + 1)) 2 := Int.toNat_of_nonneg hg2
  have hkle : k ≤ (deg2 q).card := by
    rw [deg2_card]; exact_mod_cast (hkz ▸ hupper)
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hkle
  have hSdeg : ∀ a ∈ S, OMA.S_mo_240401.degree a = 2 := fun a ha => deg2_degree a (hS ha)
  refine ⟨q, lowM q ∪ S, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (lowM_down a ha b hb)
    · have hdb : OMA.S_mo_240401.degree b ≤ OMA.S_mo_240401.degree a :=
        Finset.sum_le_sum fun v _ => hb v
      rw [hSdeg a ha] at hdb
      by_cases h2 : OMA.S_mo_240401.degree b = 2
      · right
        have heq : b = a := by
          funext v
          have hsum : ∑ x, b x = ∑ x, a x := by
            have := hSdeg a ha
            unfold OMA.S_mo_240401.degree at h2 this
            rw [h2, this]
          exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hb x)).mp hsum v (Finset.mem_univ v)
        rw [heq]; exact ha
      · exact Or.inl (mem_lowM_of_degree_le b (by omega))
  · intro a ha
    rw [hhalf]
    rw [Finset.mem_union] at ha
    rcases ha with ha | ha
    · have := lowM_deg a ha; omega
    · rw [hSdeg a ha]
  · intro i hi
    rw [hhalf] at hi
    rw [Finset.filter_union]
    have hlow2 : ((lowM q).filter fun a => OMA.S_mo_240401.degree a = 2) = ∅ := by
      apply Finset.filter_false_of_mem
      intro a ha
      have := lowM_deg a ha; omega
    have hSi : ∀ j, j ≠ 2 → (S.filter fun a => OMA.S_mo_240401.degree a = j) = ∅ := by
      intro j hj
      apply Finset.filter_false_of_mem
      intro a ha
      rw [hSdeg a ha]; exact Ne.symm hj
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [hSi 0 (by norm_num), Finset.union_empty, lowM_card0, gEntry_zero_eq X' h0]
      rfl
    · rw [hSi 1 (by norm_num), Finset.union_empty, lowM_card1, g1, hmq]
      push_cast
      ring
    · rw [hlow2, Finset.empty_union, Finset.filter_true_of_mem hSdeg, hScard, hkz]

/-- The g-theorem (Adiprasito, arXiv:1812.10454) for triangulated spheres of
dimension at least `5`, combined with Macaulay's characterization of M-sequences. -/
lemma g_theorem_high {n m : ℕ} (X' : Complex m) (hX : PureComplex X' n)
    (hhom : Nonempty (↥(realization X') ≃ₜ Sphere n)) (hn : 5 ≤ n) :
    ∃ (q : ℕ) (M : Finset (Fin q → ℕ)),
      (∀ a ∈ M, ∀ b, (∀ v, b v ≤ a v) → b ∈ M) ∧
      (∀ a ∈ M, OMA.S_mo_240401.degree a ≤ (n + 1) / 2) ∧
      (∀ i ≤ (n + 1) / 2,
        (↑(M.filter fun a => OMA.S_mo_240401.degree a = i).card : ℤ) =
          gEntry (hPolynomial X' (n + 1)) i) := by
  exact ⟨m, Faces.sphere_ideal X' hX hhom⟩

end OMA.P_mo_240401

open OMA.P_mo_240401 in
theorem OMA.solution : type_of% @OMA.S_mo_240401.main := by
  intro n m X' hX hhom
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have h0 : X' ∅ := hX.1
    have h1 : ∀ i, X' {i} := hX.2.1
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · refine ⟨0, lowM 0, lowM_down, ?_, ?_⟩
      · intro a ha
        have : a = 0 := funext fun v => v.elim0
        subst this
        simp [OMA.S_mo_240401.degree]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [gEntry_zero_eq X' h0, lowM_card0]
        rfl
    · have hm : n + 2 ≤ m := by
        rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
        · exact vertices_ge_one X' hX hhom
        · exact vertices_ge_two X' hX hhom
      have hhalf : (n + 1) / 2 = 1 := by omega
      refine ⟨m - (n + 2), lowM _, lowM_down, ?_, ?_⟩
      · intro a ha
        rw [hhalf]
        exact lowM_deg a ha
      · intro i hi
        rw [hhalf] at hi
        rcases Nat.lt_or_ge i 1 with hi' | hi'
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [gEntry_zero_eq X' h0, lowM_card0]
          rfl
        · have hi1 : i = 1 := by omega
          subst hi1
          rw [gEntry_one_eq X' h0 h1 (n + 1) (by omega), lowM_card1]
          push_cast [hm]
          omega
  · rcases Nat.lt_or_ge n 5 with hn5 | hn5
    · exact g_theorem_mid X' hX hhom hn (by omega)
    · exact g_theorem_high X' hX hhom hn5
