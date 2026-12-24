import OMAStatements.S_mo_237664

-- Problem: Primitive ideal space and unitary dual of a [SIN] group - when are they Hausdorff?
-- Upstream: formal-conjectures statements/mo-237664.lean:0 (declaration OMA.S_mo_237664.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline. Necessity: if no finite list of translates works, compactness of the state space
gives a limit pair of vector states, one seeing a and the other seeing b but not a. Pure states
below them have different kernels, and disjoint basic open sets around these contradict the limit.
Sufficiency: two positive spectral cuts give disjoint basic open sets. The translates of a span
the right ideal a * full G densely, because right translation is norm continuous there.
The small invariant neighbourhood hypothesis is not needed.
-/

namespace OMA.Sol237664
open OMA.S_mo_237664 Set

section Abstract
variable {A : Type*} [CStarAlgebra A] {p q φ ψ : A → ℝ}

lemma st_add (hp : p ∈ states A) (x y : A) : p (x+y) = p x + p y := hp.2.1 x y
lemma st_smul (hp : p ∈ states A) (r : ℝ) (x : A) : p (r • x) = r * p x := hp.2.2.1 r x
lemma st_star (hp : p ∈ states A) (x : A) : p (star x) = p x := hp.2.2.2.1 x
lemma wt_nonneg (hp : p ∈ states A) (x : A) : 0 ≤ weightAt p x := hp.2.2.2.2.1 x
lemma st_bd (hp : p ∈ states A) (x a : A) : |atVec p x a| ≤ ‖a‖ * weightAt p x := hp.2.2.2.2.2.1 x a
lemma st_cs (hp : p ∈ states A) (x y : A) : p (star x * y) ^ 2 ≤ weightAt p x * weightAt p y :=
  hp.2.2.2.2.2.2 x y

lemma st_zero (hp : p ∈ states A) : p 0 = 0 := by
  have := st_smul hp 0 0
  simpa using this

lemma st_neg (hp : p ∈ states A) (x : A) : p (-x) = - p x := by
  have := st_smul hp (-1) x
  simpa using this

lemma st_sub (hp : p ∈ states A) (x y : A) : p (x-y) = p x - p y := by
  rw [sub_eq_add_neg, st_add hp, st_neg hp]; ring

lemma st_sum (hp : p ∈ states A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    p (∑ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [st_zero hp]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, st_add hp, ih]

lemma wt_one (hp : p ∈ states A) : weightAt p 1 = 1 := by
  simp [weightAt, hp.1]

lemma wt_eq_at (c x : A) : weightAt p (c * x) = atVec p x (star c * c) := by
  simp [weightAt, atVec, star_mul, mul_assoc]

lemma wt_zero_right (hp : p ∈ states A) {x : A} (h : weightAt p x = 0) (c : A) :
    weightAt p (c * x) = 0 := by
  have := st_bd hp x (star c * c)
  rw [h, mul_zero, ← wt_eq_at] at this
  exact abs_nonpos_iff.mp this

lemma at_zero_left (hp : p ∈ states A) {x : A} (h : weightAt p x = 0) (y : A) :
    p (star x * y) = 0 := by
  have := st_cs hp x y
  rw [h, zero_mul] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))

lemma at_zero_right (hp : p ∈ states A) {x : A} (h : weightAt p x = 0) (y : A) :
    p (star y * x) = 0 := by
  have := st_cs hp y x
  rw [h, mul_zero] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))

lemma not_sees (hp : p ∈ states A) {c : A} : ¬ sees p c ↔ ∀ x, weightAt p (c * x) = 0 := by
  unfold sees
  push Not
  exact ⟨fun h x => le_antisymm (h x) (wt_nonneg hp _), fun h x => (h x).le⟩

lemma wt_add_zero (hp : p ∈ states A) {x y : A} (hx : weightAt p x = 0) (hy : weightAt p y = 0) :
    weightAt p (x + y) = 0 := by
  have e : star (x+y) * (x+y) = star x * (x + y) + star y * (x + y) := by
    rw [star_add, add_mul]
  rw [weightAt, e, st_add hp, at_zero_left hp hx, at_zero_left hp hy, add_zero]

/-- normalized vector state -/
noncomputable def vs (p : A → ℝ) (x : A) : A → ℝ := fun c => atVec p x c / weightAt p x

lemma wt_vs (x c : A) : weightAt (vs p x) c = weightAt p (c * x) / weightAt p x := by
  rw [wt_eq_at]; rfl

lemma vs_mem (hp : p ∈ states A) {x : A} (hx : 0 < weightAt p x) : vs p x ∈ states A := by
  have hA : ∀ z c, atVec (vs p x) z c = atVec p (z * x) c / weightAt p x := by
    intro z c
    simp [vs, atVec, star_mul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vs, atVec, mul_one]
    exact div_self hx.ne'
  · intro a b
    simp only [vs, atVec, mul_add, add_mul, st_add hp, add_div]
  · intro r a
    simp only [vs, atVec, mul_smul_comm, smul_mul_assoc, st_smul hp, mul_div_assoc]
  · intro a
    simp only [vs, atVec]
    rw [← st_star hp (star x * a * x)]
    simp [star_mul, mul_assoc]
  · intro z
    rw [wt_vs]
    exact div_nonneg (wt_nonneg hp _) hx.le
  · intro z c
    rw [hA, wt_vs, abs_div, abs_of_pos hx, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (st_bd hp _ _) hx.le
  · intro u v
    rw [wt_vs, wt_vs]
    have h1 : vs p x (star u * v) = p (star (u * x) * (v * x)) / weightAt p x := by
      simp [vs, atVec, star_mul, mul_assoc]
    rw [h1, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (st_cs hp _ _) (sq_nonneg _)

lemma sees_vs {x : A} (hx : 0 < weightAt p x) {c : A}
    (h : sees (vs p x) c) : sees p c := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * x, ?_⟩
  rw [wt_vs] at hz
  have := (div_pos_iff_of_pos_right hx).mp hz
  rwa [mul_assoc] at this

/-! compactness -/

lemma isClosed_states : IsClosed (states A) := by
  have c : ∀ a : A, Continuous fun p : A → ℝ => p a := fun a => continuous_apply a
  simp only [states, weightAt, atVec, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_eq (c _) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (c _) ((c _).add (c _))) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (c _) (continuous_const.mul (c _))) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_eq (c _) (c _)) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const (c _)) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le (c _).abs (continuous_const.mul (c _))) ?_
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((c _).pow 2) ((c _).mul (c _))

lemma st_le (hp : p ∈ states A) (a : A) : |p a| ≤ ‖a‖ := by
  have := st_bd hp 1 a
  rw [wt_one hp] at this
  simpa [atVec] using this

lemma isCompact_states : IsCompact (states A) := by
  have h : IsCompact (Set.pi Set.univ fun a : A => Set.Icc (-‖a‖) ‖a‖) :=
    isCompact_univ_pi fun a => isCompact_Icc
  refine h.of_isClosed_subset isClosed_states ?_
  intro p hp a _
  exact abs_le.mp (st_le hp a)

/-- Every state that sees `a` dominates a pure state that sees `a`. -/
lemma pure_below (hφ : φ ∈ states A) {a : A} (ha : 0 < weightAt φ a) :
    ∃ p ∈ (states A).extremePoints ℝ, 0 < weightAt p a ∧ ∀ c, sees p c → sees φ c := by
  have cw : ∀ a : A, Continuous fun p : A → ℝ => weightAt p a := fun a => continuous_apply _
  let N : Set (A → ℝ) := {p | p ∈ states A ∧ ∀ c, ¬ sees φ c → weightAt p c = 0}
  have hNc : IsClosed N := by
    have : N = states A ∩ ⋂ c, ⋂ (_ : ¬ sees φ c), {p | weightAt p c = 0} := by
      ext p; simp [N]
    rw [this]
    exact isClosed_states.inter (isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_eq (cw c) continuous_const)
  have hNk : IsCompact N := isCompact_states.of_isClosed_subset hNc fun p hp => hp.1
  have hφN : φ ∈ N := by
    refine ⟨hφ, fun c hc => ?_⟩
    have := (not_sees hφ).mp hc 1
    simpa using this
  obtain ⟨m, hmN, hm⟩ := hNk.exists_isMaxOn ⟨φ, hφN⟩ (cw a).continuousOn
  let F : Set (A → ℝ) := N ∩ {p | weightAt p a = weightAt m a}
  have hFk : IsCompact F := hNk.inter_right (isClosed_eq (cw a) continuous_const)
  obtain ⟨p, hp⟩ := hFk.extremePoints_nonempty ⟨m, hmN, rfl⟩
  have hpF : p ∈ F := hp.1
  have hmpos : 0 < weightAt m a := lt_of_lt_of_le ha (hm hφN)
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [mem_extremePoints]
    refine ⟨hpF.1.1, ?_⟩
    intro p1 h1 p2 h2 hseg
    obtain ⟨s, r, hs, hr, hsr, e⟩ := hseg
    have ew : ∀ c, weightAt p c = s * weightAt p1 c + r * weightAt p2 c := by
      intro c
      rw [← e]; simp [weightAt]
    have k1 : p1 ∈ N := by
      refine ⟨h1, fun c hc => ?_⟩
      have h0 := hpF.1.2 c hc
      rw [ew] at h0
      have i1 := mul_nonneg hs.le (wt_nonneg h1 c)
      have i2 := mul_nonneg hr.le (wt_nonneg h2 c)
      have : s * weightAt p1 c = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs.ne'
    have k2 : p2 ∈ N := by
      refine ⟨h2, fun c hc => ?_⟩
      have h0 := hpF.1.2 c hc
      rw [ew] at h0
      have i1 := mul_nonneg hs.le (wt_nonneg h1 c)
      have i2 := mul_nonneg hr.le (wt_nonneg h2 c)
      have : r * weightAt p2 c = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr.ne'
    have l1 : weightAt p1 a ≤ weightAt m a := hm k1
    have l2 : weightAt p2 a ≤ weightAt m a := hm k2
    have hw : weightAt p a = weightAt m a := hpF.2
    rw [ew] at hw
    have hr' : r = 1 - s := by linarith
    have e1 : weightAt p1 a = weightAt m a := by
      apply le_antisymm l1
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hs
      have := mul_le_mul_of_nonneg_left l2 hr.le
      have : s * weightAt m a + r * weightAt m a = weightAt m a := by rw [hr']; ring
      linarith
    have e2 : weightAt p2 a = weightAt m a := by
      apply le_antisymm l2
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hr
      have := mul_le_mul_of_nonneg_left l1 hs.le
      have : s * weightAt m a + r * weightAt m a = weightAt m a := by rw [hr']; ring
      linarith
    exact (mem_extremePoints.mp hp).2 p1 ⟨k1, e1⟩ p2 ⟨k2, e2⟩ ⟨s, r, hs, hr, hsr, e⟩
  · have : weightAt p a = weightAt m a := hpF.2
    rw [this]; exact hmpos
  · intro c hc
    by_contra hn
    obtain ⟨x, hx⟩ := hc
    have : ¬ sees φ (c * x) := by
      rw [not_sees hφ] at hn ⊢
      intro z
      rw [mul_assoc]; exact hn _
    exact hx.ne' (hpF.1.2 _ this)

end Abstract

section Cut
variable {A : Type*} [CStarAlgebra A] {p q φ ψ : A → ℝ}

lemma cut (Z : A) (hZ : IsSelfAdjoint Z) : ∃ V U : A, IsSelfAdjoint V ∧ IsSelfAdjoint U ∧
    (V*V)*Z*(V*V) = (V*V*V)*(V*V*V) ∧ Z + U*U = V*V := by
  let f : ℝ → ℝ := fun s => Real.sqrt (max s 0)
  let g : ℝ → ℝ := fun s => Real.sqrt (max (-s) 0)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hff : ∀ s, f s * f s = max s 0 := fun s => Real.mul_self_sqrt (le_max_right _ _)
  have hgg : ∀ s, g s * g s = max (-s) 0 := fun s => Real.mul_self_sqrt (le_max_right _ _)
  have hid : cfc (fun s : ℝ => s) Z = Z := cfc_id' ℝ Z
  have hVV : cfc f Z * cfc f Z = cfc (fun s : ℝ => max s 0) Z := by
    rw [← cfc_mul f f Z hf.continuousOn hf.continuousOn]
    exact cfc_congr fun s _ => hff s
  have hUU : cfc g Z * cfc g Z = cfc (fun s : ℝ => max (-s) 0) Z := by
    rw [← cfc_mul g g Z hg.continuousOn hg.continuousOn]
    exact cfc_congr fun s _ => hgg s
  have cm : Continuous fun s : ℝ => max s 0 := by fun_prop
  have cn : Continuous fun s : ℝ => max (-s) 0 := by fun_prop
  refine ⟨cfc f Z, cfc g Z, cfc_predicate f Z, cfc_predicate g Z, ?_, ?_⟩
  · have e : (cfc f Z * cfc f Z * cfc f Z) * (cfc f Z * cfc f Z * cfc f Z)
        = (cfc f Z * cfc f Z) * (cfc f Z * cfc f Z) * (cfc f Z * cfc f Z) := by
      simp only [mul_assoc]
    rw [e, hVV]
    have e1 : cfc (fun s : ℝ => max s 0) Z * Z = cfc (fun s : ℝ => max s 0 * s) Z := by
      conv_lhs => rw [← hid]
      rw [hid]
      nth_rewrite 2 [← hid]
      rw [← cfc_mul (fun s : ℝ => max s 0) (fun s => s) Z cm.continuousOn continuousOn_id]
    have e2 : cfc (fun s : ℝ => max s 0) Z * cfc (fun s : ℝ => max s 0) Z
        = cfc (fun s : ℝ => max s 0 * s) Z := by
      rw [← cfc_mul _ _ Z cm.continuousOn cm.continuousOn]
      refine cfc_congr fun s _ => ?_
      rcases le_total s 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]
    rw [e1, e2]
  · rw [hVV, hUU]
    nth_rewrite 1 [← hid]
    rw [← cfc_add Z (fun s : ℝ => s) _ continuousOn_id cn.continuousOn]
    refine cfc_congr fun s _ => ?_
    rcases le_total s 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

lemma cut_sees (hp : p ∈ states A) {Z V U : A} (hV : IsSelfAdjoint V) (hU : IsSelfAdjoint U)
    (h1 : (V*V)*Z*(V*V) = (V*V*V)*(V*V*V)) (h2 : Z + U*U = V*V) :
    sees p (V*V) ↔ ∃ y, 0 < atVec p y Z := by
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    refine (not_sees hp).mpr ?_ hs
    intro x
    have e1 : atVec p (V*V*x) Z = weightAt p (V*V*V*x) := by
      have : star (V*V*x) * Z * (V*V*x) = star (V*V*V*x) * (V*V*V*x) := by
        simp only [star_mul, hV.star_eq]
        calc star x * (V * V) * Z * (V*V*x) = star x * ((V*V)*Z*(V*V)) * x := by
              simp only [mul_assoc]
          _ = _ := by rw [h1]; simp only [mul_assoc]
      rw [atVec, this]; rfl
    have e2 : weightAt p (V*V*V*x) = 0 :=
      le_antisymm (e1 ▸ hn _) (wt_nonneg hp _)
    have e3 : star (V*V*x) * (V*V*x) = star (V * x) * (V*V*V*x) := by
      simp only [star_mul, hV.star_eq, mul_assoc]
    rw [weightAt, e3]
    exact at_zero_right hp e2 _
  · rintro ⟨y, hy⟩
    by_contra hn
    have e1 := at_zero_right hp ((not_sees hp).mp hn y) y
    have e2 : star y * (V*V*y) = star y * Z * y + star (U*y) * (U*y) := by
      rw [← h2]
      simp only [star_mul, hU.star_eq, mul_assoc, mul_add, add_mul]
    rw [e2, st_add hp] at e1
    have := wt_nonneg hp (U*y)
    unfold atVec at hy
    unfold weightAt at this
    linarith

lemma chi_rsmul (χ : A →⋆ₐ[ℂ] ℂ) (t : ℝ) (x : A) : χ (t • x) = t * χ x := by
  rw [← Complex.coe_smul, map_smul, smul_eq_mul]

lemma cut_chi (χ : A →⋆ₐ[ℂ] ℂ) {Z V : A} (hV : IsSelfAdjoint V)
    (h1 : (V*V)*Z*(V*V) = (V*V*V)*(V*V*V)) {t : ℝ} (ht : 0 < t) (hZ : χ Z = -(t:ℂ)) :
    χ (V*V) = 0 := by
  have hv : star (χ V) = χ V := by rw [← map_star, hV.star_eq]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hv
  have := congrArg χ h1
  simp only [map_mul, hZ, hr] at this
  have h3 : r * r * (-t) * (r*r) = (r*r*r)*(r*r*r) := by exact_mod_cast this
  have h4 : (r*r)*(r*r)*(r*r + t) = 0 := by linear_combination -h3
  have h5 : r*r + t ≠ 0 := by nlinarith [mul_self_nonneg r]
  have h6 : r = 0 := by simpa [h5] using h4
  rw [map_mul, hr, h6]; simp

lemma at_sub (hp : p ∈ states A) (y a b : A) : atVec p y (a - b) = atVec p y a - atVec p y b := by
  simp only [atVec, mul_sub, sub_mul, st_sub hp]
lemma at_smul (hp : p ∈ states A) (y a : A) (r : ℝ) : atVec p y (r • a) = r * atVec p y a := by
  simp only [atVec, mul_smul_comm, smul_mul_assoc, st_smul hp]
lemma at_one (y : A) : atVec p y 1 = weightAt p y := by simp [atVec, weightAt]
lemma at_sum (hp : p ∈ states A) (y : A) (F : Finset A) (f : A → A) :
    atVec p y (∑ d ∈ F, f d) = ∑ d ∈ F, atVec p y (f d) := by
  simp only [atVec, Finset.mul_sum, Finset.sum_mul, st_sum hp]

lemma sees_star (hp : p ∈ states A) {a : A} (h : ¬ sees p a) : ¬ sees p (star a) := by
  rw [not_sees hp] at h ⊢
  intro x
  have : star (star a * x) * (star a * x) = star x * (a * (star a * x)) := by
    simp [star_mul, mul_assoc]
  rw [weightAt, this]
  exact at_zero_right hp (h _) _

lemma sees_translate (hp : p ∈ states A) {a d : A} (e : d * star d = a * star a)
    (h : ¬ sees p a) : ¬ sees p d := by
  have h1 := sees_star hp h
  have h2 : ¬ sees p (star d) := by
    rw [not_sees hp] at h1 ⊢
    intro x
    have e1 : star (star d * x) * (star d * x) = star x * (d * star d) * x := by
      simp [star_mul, mul_assoc]
    have e2 : star (star a * x) * (star a * x) = star x * (a * star a) * x := by
      simp [star_mul, mul_assoc]
    rw [weightAt, e1, e, ← e2]
    exact h1 x
  simpa using sees_star hp h2

lemma apart_symm {I : Set A} (h : apart I p q) : apart I q p := by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h
  exact ⟨b, hb, a, ha, h2, h1, fun r hr hrb hra => h3 r hr hra hrb⟩

lemma half (χ : A →⋆ₐ[ℂ] ℂ) (I : Set A) (hI : ∀ a, a ∈ I ↔ χ a = 0) (D : A → Set A)
    (hD : ∀ a ∈ I, ∀ d ∈ D a, d ∈ I ∧ d * star d = a * star a) (h : uniformTest I D)
    (hp : p ∈ points I) (hq : q ∈ points I) {c : A} (hc : c ∈ I) (hpc : sees p c)
    (hqc : ¬ sees q c) : apart I p q := by
  obtain ⟨y0, hy0⟩ := hpc
  obtain ⟨hqe, b, hb, hqb⟩ := hq
  have hps : p ∈ states A := hp.1.1
  have hqs : q ∈ states A := hqe.1
  have hb0 := wt_nonneg hps y0
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t * weightAt p y0 < weightAt p (c * y0) ∧
      t < weightAt q b := by
    refine ⟨min (weightAt p (c*y0) / (weightAt p y0 + 1)) (weightAt q b / 2),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨F, hF, e, he, H⟩ := h c hc b hb t ht
  let K : ℝ := ‖star b * b‖ / e
  have hK : 0 ≤ K := by positivity
  have hKe : K * e = ‖star b * b‖ := div_mul_cancel₀ _ he.ne'
  let T : A := ∑ d ∈ F, star d * d
  let Z1 : A := star c * c - t • (1 : A)
  let Z2 : A := star b * b - K • T - t • (1 : A)
  have a1 : ∀ r ∈ states A, ∀ y, atVec r y Z1 = weightAt r (c*y) - t * weightAt r y := by
    intro r hr y
    simp only [Z1, at_sub hr, at_smul hr, at_one, wt_eq_at]
  have a2 : ∀ r ∈ states A, ∀ y, atVec r y Z2 =
      weightAt r (b*y) - K * (∑ d ∈ F, weightAt r (d*y)) - t * weightAt r y := by
    intro r hr y
    simp only [Z2, T, at_sub hr, at_smul hr, at_one, wt_eq_at, at_sum hr]
  have rs : ∀ (r : ℝ) (x : A), IsSelfAdjoint x → IsSelfAdjoint (r • x) := by
    intro r x hx
    rw [IsSelfAdjoint, star_smul, hx.star_eq]; simp
  have sT : IsSelfAdjoint T := by
    simp [T, IsSelfAdjoint, star_sum]
  have s1 : IsSelfAdjoint Z1 := (IsSelfAdjoint.star_mul_self c).sub (rs _ _ (.one A))
  have s2 : IsSelfAdjoint Z2 :=
    ((IsSelfAdjoint.star_mul_self b).sub (rs _ _ sT)).sub (rs _ _ (.one A))
  have x1 : χ Z1 = -(t:ℂ) := by
    simp only [Z1, map_sub, map_mul, (hI c).mp hc, chi_rsmul, map_one]; simp
  have x2 : χ Z2 = -(t:ℂ) := by
    have xT : χ T = 0 := by
      simp only [T, map_sum, map_mul]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [(hI d).mp (hD c hc d (hF d hd)).1, mul_zero]
    simp only [Z2, map_sub, map_mul, (hI b).mp hb, chi_rsmul, map_one, xT]; simp
  obtain ⟨V1, U1, hV1, hU1, m1, n1⟩ := cut Z1 s1
  obtain ⟨V2, U2, hV2, hU2, m2, n2⟩ := cut Z2 s2
  refine ⟨V1*V1, (hI _).mpr (cut_chi χ hV1 m1 ht x1), V2*V2,
    (hI _).mpr (cut_chi χ hV2 m2 ht x2), ?_, ?_, ?_⟩
  · rw [cut_sees hps hV1 hU1 m1 n1]
    refine ⟨y0, ?_⟩
    rw [a1 p hps]; linarith
  · rw [cut_sees hqs hV2 hU2 m2 n2]
    refine ⟨1, ?_⟩
    rw [a2 q hqs, mul_one, wt_one hqs]
    have : ∑ d ∈ F, weightAt q (d * 1) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      exact (not_sees hqs).mp (sees_translate hqs (hD c hc d (hF d hd)).2 hqc) 1
    rw [this]; linarith
  · intro r hr h1 h2
    have hrs : r ∈ states A := hr.1.1
    rw [cut_sees hrs hV1 hU1 m1 n1] at h1
    rw [cut_sees hrs hV2 hU2 m2 n2] at h2
    obtain ⟨y, hy⟩ := h1
    obtain ⟨x, hx⟩ := h2
    rw [a1 r hrs] at hy
    rw [a2 r hrs] at hx
    have hS : 0 ≤ ∑ d ∈ F, weightAt r (d*x) := Finset.sum_nonneg fun d _ => wt_nonneg hrs _
    have hxx := wt_nonneg hrs x
    have hKS := mul_nonneg hK hS
    obtain ⟨d, hd, hlt⟩ := H r hr x y (by linarith) (by linarith)
    have g1 : weightAt r (d*x) ≤ ∑ d ∈ F, weightAt r (d*x) :=
      Finset.single_le_sum (f := fun d => weightAt r (d*x)) (fun d _ => wt_nonneg hrs _) hd
    have g2 : K * (e * weightAt r x) ≤ K * ∑ d ∈ F, weightAt r (d*x) :=
      mul_le_mul_of_nonneg_left (hlt.le.trans g1) hK
    have g3 : weightAt r (b*x) ≤ ‖star b * b‖ * weightAt r x := by
      rw [wt_eq_at]; exact (le_abs_self _).trans (st_bd hrs _ _)
    rw [← mul_assoc, hKe] at g2
    have g4 := mul_nonneg ht.le hxx
    linarith

lemma test_haus (χ : A →⋆ₐ[ℂ] ℂ) (I : Set A) (hI : ∀ a, a ∈ I ↔ χ a = 0) (D : A → Set A)
    (hD : ∀ a ∈ I, ∀ d ∈ D a, d ∈ I ∧ d * star d = a * star a) (h : uniformTest I D) :
    primHaus I := by
  intro p hp q hq hn
  unfold sameIdeal at hn
  push Not at hn
  obtain ⟨c, hc, h1 | h1⟩ := hn
  · exact half χ I hI D hD h hp hq hc h1.1 h1.2
  · exact apart_symm (half χ I hI D hD h hq hp hc h1.2 h1.1)

lemma haus_test (I : Set A) (D : A → Set A)
    (hD : ∀ a ∈ I, ∀ ψ ∈ states A, (∀ d ∈ D a, weightAt ψ d = 0) → ¬ sees ψ a)
    (h : primHaus I) : uniformTest I D := by
  classical
  intro a ha b hb t ht
  by_contra hcon
  push Not at hcon
  have cw : ∀ a : A, Continuous fun p : A → ℝ => weightAt p a := fun a => continuous_apply _
  let R : Set ((A → ℝ) × (A → ℝ)) := {z | ∃ p ∈ points I, ∃ x y, 0 < weightAt p x ∧
    0 < weightAt p y ∧ z = (vs p y, vs p x)}
  have hR : closure R ⊆ states A ×ˢ states A := by
    refine closure_minimal ?_ (isClosed_states.prod isClosed_states)
    rintro z ⟨p, hp, x, y, hx, hy, rfl⟩
    exact ⟨vs_mem hp.1.1 hy, vs_mem hp.1.1 hx⟩
  let K : Set ((A → ℝ) × (A → ℝ)) :=
    closure R ∩ ({z | t ≤ weightAt z.1 a} ∩ {z | t ≤ weightAt z.2 b})
  have hK : IsCompact K := by
    refine ((isCompact_states.prod isCompact_states).of_isClosed_subset isClosed_closure hR).inter_right ?_
    exact (isClosed_le continuous_const ((cw a).comp continuous_fst)).inter
      (isClosed_le continuous_const ((cw b).comp continuous_snd))
  let C : {d // d ∈ D a} × ℕ → Set ((A → ℝ) × (A → ℝ)) :=
    fun i => {z | weightAt z.2 i.1.1 ≤ 1 / ((i.2 : ℝ) + 1)}
  have hC : ∀ i, IsClosed (C i) := fun i =>
    isClosed_le ((cw _).comp continuous_snd) continuous_const
  obtain ⟨⟨φ, ψ⟩, ⟨hcl, hφa, hψb⟩, hz⟩ := hK.inter_iInter_nonempty C hC (by
    intro u
    obtain ⟨p, hp, x, y, hy, hx, hd⟩ := hcon (u.image fun i => i.1.1)
      (by
        intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        exact i.1.2)
      (1 / (((u.sup Prod.snd : ℕ) : ℝ) + 1)) (by positivity)
    have hps : p ∈ states A := hp.1.1
    have px : 0 < weightAt p x := by
      rcases (wt_nonneg hps x).eq_or_lt with h0 | h0
      · rw [wt_zero_right hps h0.symm, ← h0] at hx; simp at hx
      · exact h0
    have py : 0 < weightAt p y := by
      rcases (wt_nonneg hps y).eq_or_lt with h0 | h0
      · rw [wt_zero_right hps h0.symm, ← h0] at hy; simp at hy
      · exact h0
    refine ⟨(vs p y, vs p x), ⟨subset_closure ⟨p, hp, x, y, px, py, rfl⟩, ?_, ?_⟩, ?_⟩
    · change t ≤ weightAt (vs p y) a
      rw [wt_vs, le_div_iff₀ py]; exact hy.le
    · change t ≤ weightAt (vs p x) b
      rw [wt_vs, le_div_iff₀ px]; exact hx.le
    · simp only [mem_iInter]
      intro i hi
      change weightAt (vs p x) i.1.1 ≤ _
      rw [wt_vs, div_le_iff₀ px]
      refine (hd _ (Finset.mem_image_of_mem _ hi)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ px.le
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : i.2 ≤ u.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
      have : (i.2 : ℝ) ≤ ((u.sup Prod.snd : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
  have hφ : φ ∈ states A := (hR hcl).1
  have hψ : ψ ∈ states A := (hR hcl).2
  have hψa : ¬ sees ψ a := by
    refine hD a ha ψ hψ fun d hd => ?_
    refine le_antisymm ?_ (wt_nonneg hψ d)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := mem_iInter.mp hz (⟨d, hd⟩, n)
    have : weightAt ψ d ≤ 1 / ((n:ℝ) + 1) := this
    linarith
  have hφa' : 0 < weightAt φ a := lt_of_lt_of_le ht hφa
  have hψb' : 0 < weightAt ψ b := lt_of_lt_of_le ht hψb
  obtain ⟨p, hp, hpa, hpφ⟩ := pure_below hφ hφa'
  obtain ⟨q, hq, hqb, hqψ⟩ := pure_below hψ hψb'
  have hne : ¬ sameIdeal I p q := by
    intro hs
    exact hψa (hqψ a ((hs a ha).mp ⟨1, by simpa using hpa⟩))
  obtain ⟨c, hc, d, hd, hpc, hqd, hno⟩ := h p ⟨hp, a, ha, hpa⟩ q ⟨hq, b, hb, hqb⟩ hne
  obtain ⟨x0, hx0⟩ := hpφ c hpc
  obtain ⟨y0, hy0⟩ := hqψ d hqd
  let O : Set ((A → ℝ) × (A → ℝ)) := {z | 0 < weightAt z.1 (c * x0)} ∩ {z | 0 < weightAt z.2 (d * y0)}
  have hO : IsOpen O := (isOpen_lt continuous_const ((cw _).comp continuous_fst)).inter
    (isOpen_lt continuous_const ((cw _).comp continuous_snd))
  obtain ⟨z, ⟨hz1, hz2⟩, r, hr, x, y, hx, hy, rfl⟩ := mem_closure_iff.mp hcl O hO ⟨hx0, hy0⟩
  exact hno r hr (sees_vs hy ⟨x0, hz1⟩) (sees_vs hx ⟨y0, hz2⟩)

lemma sees_of_at {x : A} (h : ∀ a, p a = atVec q x a) {c : A} (hs : sees p c) : sees q c := by
  obtain ⟨z, hz⟩ := hs
  refine ⟨z * x, ?_⟩
  have : weightAt p (c * z) = weightAt q (c * (z * x)) := by
    rw [weightAt, h]
    simp [atVec, weightAt, star_mul, mul_assoc]
  rwa [← this]

lemma dual_iff (I : Set A) : dualHaus I ↔ primHaus I ∧ separates I := by
  have hR : ∀ p q : A → ℝ, sameRep p q → sameIdeal I p q := by
    rintro p q ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ a _
    exact ⟨sees_of_at hx, sees_of_at hy⟩
  constructor
  · intro h
    refine ⟨fun p hp q hq hn => h p hp q hq fun hs => hn (hR p q hs), ?_⟩
    intro p hp q hq hs
    by_contra hn
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h p hp q hq hn
    exact h3 q hq ((hs a ha).mp h1) h2
  · rintro ⟨h, hs⟩ p hp q hq hn
    exact h p hp q hq fun hi => hn (hs p hp q hq hi)

end Cut
section Aux
variable {A : Type*} [CStarAlgebra A] {p : A → ℝ}

lemma st_cont (hp : p ∈ states A) : Continuous p := by
  refine (LipschitzWith.mk_one fun x y => ?_).continuous
  rw [Real.dist_eq, ← st_sub hp, dist_eq_norm]
  exact st_le hp _

lemma wt_cont (hp : p ∈ states A) : Continuous fun x : A => weightAt p x :=
  (st_cont hp).comp (continuous_star.mul continuous_id)

lemma wt_smul_zero (hp : p ∈ states A) (z : ℂ) {x : A} (h : weightAt p x = 0) :
    weightAt p (z • x) = 0 := by
  have := wt_zero_right hp h (z • (1 : A))
  rwa [smul_one_mul] at this

lemma alg_mul {B : Type*} [Ring B] [Algebra ℂ B] (x y : B) (r s : ℂ) :
    x * y - algebraMap ℂ B (r * s) =
      x * (y - algebraMap ℂ B s) + s • (x - algebraMap ℂ B r) := by
  rw [Algebra.smul_def, mul_sub, mul_sub, Algebra.commutes s x, ← map_mul, mul_comm s r]
  abel

lemma alg_add {B : Type*} [Ring B] [Algebra ℂ B] (x y : B) (r s : ℂ) :
    x + y - algebraMap ℂ B (r + s) =
      (x - algebraMap ℂ B r) + (y - algebraMap ℂ B s) := by
  rw [map_add]; abel

end Aux
section Group
open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Pointwise

section Basic
variable {G : Type} [Group G] [TopologicalSpace G]

noncomputable def uOp (π : reps G) (g : G) : H G →L[ℂ] H G :=
  ((π.val g).toContinuousLinearEquiv : H G →L[ℂ] H G)

lemma uOp_apply (π : reps G) (g : G) (x : H G) : uOp π g x = π.val g x := rfl

lemma uOp_norm (π : reps G) (g : G) : ‖uOp π g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [uOp_apply, LinearIsometryEquiv.norm_map, one_mul]

/-- the group element acting in all representations, with zero scalar part -/
noncomputable def W (g : G) : Ambient G :=
  (0, ⟨fun π => uOp π g, memℓp_infty ⟨1, by rintro _ ⟨π, rfl⟩; exact uOp_norm π g⟩⟩)

lemma W_fst (g : G) : (W g : Ambient G).1 = 0 := rfl
lemma W_apply (g : G) (π : reps G) (x : H G) : (W g : Ambient G).2 π x = π.val g x := rfl

lemma amb_ext {a b : Ambient G} (h1 : a.1 = b.1) (h2 : ∀ (π : reps G) (x : H G), a.2 π x = b.2 π x) :
    a = b := by
  refine Prod.ext h1 (lp.ext ?_)
  funext π
  exact ContinuousLinearMap.ext (h2 π)

lemma mul_app (a b : Ambient G) (π : reps G) (x : H G) : (a * b).2 π x = a.2 π (b.2 π x) := rfl

lemma W_norm (g : G) : ‖(W g : Ambient G)‖ ≤ 1 := by
  rw [norm_prod_le_iff]
  refine ⟨by simp [W], ?_⟩
  exact lp.norm_le_of_forall_le zero_le_one fun π => uOp_norm π g

lemma W_mul (g h : G) : (W g * W h : Ambient G) = W (g*h) := by
  refine amb_ext (by simp [W]) fun π x => ?_
  rw [mul_app, W_apply, W_apply, W_apply, map_mul]; rfl

lemma W_star (g : G) : star (W g : Ambient G) = W g⁻¹ := by
  refine Prod.ext (by simp [W]) (lp.ext ?_)
  funext π
  change star (uOp π g) = uOp π g⁻¹
  rw [ContinuousLinearMap.star_eq_adjoint, uOp, LinearIsometryEquiv.adjoint_eq_symm]
  ext1 x
  rw [uOp_apply, map_inv]; rfl

lemma mul_W_one {a : Ambient G} (ha : a.1 = 0) : a * W 1 = a := by
  refine amb_ext (by simp [ha]) fun π x => ?_
  rw [mul_app, W_apply, map_one]; rfl

lemma mul_W_norm (a : Ambient G) (g : G) : ‖a * W g‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans (by
    have := mul_le_mul_of_nonneg_left (W_norm g) (norm_nonneg a)
    simpa using this)

/-- evaluation at a representation and a vector -/
noncomputable def ev (π : reps G) (x : H G) : Ambient G →L[ℂ] H G :=
  LinearMap.mkContinuous
    { toFun := fun a => a.2 π x
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl } ‖x‖ fun a => by
    change ‖a.2 π x‖ ≤ ‖x‖ * ‖a‖
    rw [mul_comm]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero a.2 π).trans (norm_snd_le a)

lemma ev_apply (π : reps G) (x : H G) (a : Ambient G) : ev π x a = a.2 π x := rfl

end Basic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

lemma int_smul {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : G → E} (hF : Continuous F) :
    Integrable (fun h => f h • F h) (Measure.haar : Measure G) :=
  (hf.smul hF).integrable_of_hasCompactSupport hs.smul_right

lemma shift_cs {f : G → ℂ} (hs : HasCompactSupport f) (g : G) :
    HasCompactSupport fun h => f (g⁻¹ * h) :=
  hs.comp_homeomorph (Homeomorph.mulLeft g⁻¹)

lemma W_ker_app {c : Ambient G} {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h : ∀ (π : reps G) (x : H G), (c.2 π) x = ∫ g : G, f g • (π.val g x) ∂Measure.haar)
    (g : G) (π : reps G) (x : H G) :
    (W g * c).2 π x = ∫ h : G, f (g⁻¹ * h) • (π.val h x) ∂Measure.haar := by
  change uOp π g (c.2 π x) = _
  rw [h, ← ContinuousLinearMap.integral_comp_comm _ (int_smul hf hs (π.2 x)),
    ← integral_mul_left_eq_self (μ := (Measure.haar : Measure G))
      (fun h => f (g⁻¹ * h) • (π.val h x)) g]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [map_smul, uOp_apply, inv_mul_cancel_left, map_mul]
  rfl

lemma W_ker {c : Ambient G} (hc : c ∈ kernels G) (g : G) : W g * c ∈ kernels G := by
  obtain ⟨h0, f, hf, hs, h⟩ := hc
  refine ⟨by simp [h0], fun h => f (g⁻¹ * h), by fun_prop, shift_cs hs g, ?_⟩
  exact W_ker_app hf hs h g

lemma cont_W_ker {c : Ambient G} (hc : c ∈ kernels G) : Continuous fun g : G => W g * c := by
  obtain ⟨h0, f, hf, hs, h⟩ := hc
  rw [continuous_iff_continuousAt]
  intro g0
  let B : G → ℝ := fun g => ∫ h : G, ‖f (g⁻¹ * h) - f (g0⁻¹ * h)‖ ∂Measure.haar
  have hB0 : B g0 = 0 := by simp [B]
  have hBc : ContinuousAt B g0 := by
    obtain ⟨N, hN, hNg⟩ := exists_compact_mem_nhds g0
    have hk : IsCompact (N * tsupport f) := hN.mul hs
    have : ContinuousOn B N := by
      refine continuousOn_integral_of_compact_support (μ := (Measure.haar : Measure G))
        (f := fun g h => ‖f (g⁻¹ * h) - f (g0⁻¹ * h)‖) hk ?_ ?_
      · refine Continuous.continuousOn ?_
        simp only [Function.uncurry_def]
        fun_prop
      · intro g h hg hh
        have z : ∀ g ∈ N, f (g⁻¹ * h) = 0 := by
          intro g hg
          by_contra hne
          exact hh ⟨g, hg, g⁻¹ * h, subset_tsupport f hne, by simp⟩
        simp only [z g hg, z g0 (mem_of_mem_nhds hNg), sub_zero, norm_zero]
    exact this.continuousAt hNg
  have hle : ∀ g, ‖W g * c - W g0 * c‖ ≤ B g := by
    intro g
    have hBn : 0 ≤ B g := integral_nonneg fun h => norm_nonneg _
    have i1 : Continuous fun h => f (g⁻¹ * h) := by fun_prop
    have i2 : Continuous fun h => f (g0⁻¹ * h) := by fun_prop
    have hI : Integrable (fun h => ‖f (g⁻¹ * h) - f (g0⁻¹ * h)‖) (Measure.haar : Measure G) :=
      ((i1.integrable_of_hasCompactSupport (shift_cs hs g)).sub
        (i2.integrable_of_hasCompactSupport (shift_cs hs g0))).norm
    rw [norm_prod_le_iff]
    refine ⟨by simpa [h0] using hBn, ?_⟩
    refine lp.norm_le_of_forall_le hBn fun π => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ hBn fun x => ?_
    change ‖(W g * c).2 π x - (W g0 * c).2 π x‖ ≤ _
    rw [W_ker_app hf hs h, W_ker_app hf hs h, ← integral_sub (int_smul i1 (shift_cs hs g) (π.2 x))
      (int_smul i2 (shift_cs hs g0) (π.2 x)), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hI.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [← sub_smul, norm_smul, LinearIsometryEquiv.norm_map]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun g => norm_nonneg _) hle ?_
  have := hBc.tendsto
  rwa [hB0] at this

lemma star_ker_mul (c : Ambient G) (g : G) : star c * W g = star (W g⁻¹ * c) := by
  rw [star_mul, W_star, inv_inv]

lemma cont_star_ker {c : Ambient G} (hc : c ∈ kernels G) : Continuous fun g : G => star c * W g := by
  simp only [star_ker_mul]
  exact continuous_star.comp ((cont_W_ker hc).comp continuous_inv)

/-- closed span of the translates -/
noncomputable def Lsp (a : Ambient G) : Submodule ℂ (Ambient G) :=
  (Submodule.span ℂ (Set.range fun g : G => a * W g)).topologicalClosure

lemma Lsp_closed (a : Ambient G) : IsClosed (Lsp a : Set (Ambient G)) :=
  Submodule.isClosed_topologicalClosure _

lemma mem_Lsp (a : Ambient G) (g : G) : a * W g ∈ Lsp a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)

lemma int_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : Submodule ℂ E} (hS : IsClosed (S : Set E))
    {F : G → E} (hF : Integrable F (Measure.haar : Measure G)) (h : ∀ g, F g ∈ S) :
    ∫ g, F g ∂(Measure.haar : Measure G) ∈ S := by
  have : IsClosed (S : Set E) := hS
  have key := ContinuousLinearMap.integral_comp_comm S.mkQL hF
  rw [← Submodule.Quotient.mk_eq_zero]
  change S.mkQL (∫ g, F g ∂(Measure.haar : Measure G)) = 0
  rw [← key]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  exact (Submodule.Quotient.mk_eq_zero S).mpr (h g)

lemma star_ker_app {c : Ambient G} {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h : ∀ (π : reps G) (x : H G), (c.2 π) x = ∫ g : G, f g • (π.val g x) ∂Measure.haar)
    (π : reps G) (x : H G) :
    (star c).2 π x = ∫ g : G, star (f g) • (π.val g⁻¹ x) ∂Measure.haar := by
  have hfs : Continuous fun g => star (f g) := by fun_prop
  have hss : HasCompactSupport fun g => star (f g) := hs.comp_left (g := star) (star_zero _)
  have hp : Continuous fun g => π.val g⁻¹ x := (π.2 x).comp continuous_inv
  refine ext_inner_left ℂ fun y => ?_
  rw [← integral_inner (int_smul hfs hss hp)]
  change ⟪y, star (c.2 π) x⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, h,
    ← inner_conj_symm, ← integral_inner (int_smul hf hs (π.2 y)), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm]
  have : ⟪(π.val g) y, x⟫_ℂ = ⟪y, π.val g⁻¹ x⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (π.val g) y (π.val g⁻¹ x), map_inv]
    congr 1
    exact ((π.val g).apply_symm_apply x).symm
  rw [this]; rfl

lemma mul_ker_mem {a b : Ambient G} (ha : a.1 = 0) (hc : Continuous fun g : G => a * W g)
    (hb : b ∈ kernels G) : a * b ∈ Lsp a := by
  obtain ⟨h0, f, hf, hs, h⟩ := hb
  have hI : Integrable (fun g => f g • (a * W g)) (Measure.haar : Measure G) := int_smul hf hs hc
  have e : a * b = ∫ g, f g • (a * W g) ∂(Measure.haar : Measure G) := by
    refine amb_ext ?_ fun π x => ?_
    · have := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.fst ℂ ℂ (Operators G)) hI
      change _ = (ContinuousLinearMap.fst ℂ ℂ (Operators G)) _
      rw [← this]
      simp [ha]
    · rw [mul_app, h, ← ev_apply π x (∫ g, f g • (a * W g) ∂(Measure.haar : Measure G)),
        ← ContinuousLinearMap.integral_comp_comm _ hI,
        ← ContinuousLinearMap.integral_comp_comm _ (int_smul hf hs (π.2 x))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [map_smul]
      rfl
  rw [e]
  exact int_mem (Lsp_closed a) hI fun g => Submodule.smul_mem _ _ (mem_Lsp a g)

lemma mul_star_ker_mem {a b : Ambient G} (ha : a.1 = 0) (hc : Continuous fun g : G => a * W g)
    (hb : b ∈ kernels G) : a * star b ∈ Lsp a := by
  obtain ⟨h0, f, hf, hs, h⟩ := hb
  have hfs : Continuous fun g => star (f g) := by fun_prop
  have hss : HasCompactSupport fun g => star (f g) := hs.comp_left (g := star) (star_zero _)
  have hc' : Continuous fun g : G => a * W g⁻¹ := hc.comp continuous_inv
  have hI : Integrable (fun g => star (f g) • (a * W g⁻¹)) (Measure.haar : Measure G) :=
    int_smul hfs hss hc'
  have e : a * star b = ∫ g, star (f g) • (a * W g⁻¹) ∂(Measure.haar : Measure G) := by
    refine amb_ext ?_ fun π x => ?_
    · have := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.fst ℂ ℂ (Operators G)) hI
      change _ = (ContinuousLinearMap.fst ℂ ℂ (Operators G)) _
      rw [← this]
      simp [ha]
    · have hp : Continuous fun g => π.val g⁻¹ x := (π.2 x).comp continuous_inv
      rw [mul_app, star_ker_app hf hs h,
        ← ev_apply π x (∫ g, star (f g) • (a * W g⁻¹) ∂(Measure.haar : Measure G)),
        ← ContinuousLinearMap.integral_comp_comm _ hI,
        ← ContinuousLinearMap.integral_comp_comm _ (int_smul hfs hss hp)]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [map_smul]
      rfl
  rw [e]
  exact int_mem (Lsp_closed a) hI fun g => Submodule.smul_mem _ _ (mem_Lsp a g⁻¹)

lemma prod_good {v : Ambient G} (hv : v ∈ products G) :
    v.1 = 0 ∧ (Continuous fun g : G => v * W g) ∧ ∀ g : G, v * W g ∈ products G := by
  obtain ⟨b, hb, c, hc, rfl⟩ := hv
  refine ⟨by simp [hb.1], ?_, fun g => ?_⟩
  · simp only [mul_assoc]
    exact continuous_const.mul (cont_star_ker hc)
  · exact ⟨b, hb, W g⁻¹ * c, W_ker hc _, by rw [mul_assoc, star_ker_mul]⟩

lemma star_prod {v : Ambient G} (hv : v ∈ star (products G)) : v ∈ products G := by
  obtain ⟨b, hb, c, hc, h⟩ := hv
  refine ⟨c, hc, b, hb, ?_⟩
  have := congrArg star h
  simpa using this

lemma prod_full {v : Ambient G} (hv : v ∈ products G) : v ∈ full G :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ hv)

/-- elements with norm-continuous right translates staying in the algebra -/
def Good (v : Ambient G) : Prop := (Continuous fun g : G => v * W g) ∧ ∀ g : G, v * W g ∈ full G

lemma isClosed_good : IsClosed {v : Ambient G | Good v} := by
  have h1 : IsClosed {v : Ambient G | Continuous fun g : G => v * W g} := by
    refine isClosed_of_closure_subset fun v hv => ?_
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨fun g => w * W g, hw, fun g => hu ?_⟩
    rw [dist_eq_norm, ← sub_mul]
    refine (mul_W_norm _ _).trans_lt ?_
    rwa [← dist_eq_norm]
  have h2 : IsClosed {v : Ambient G | ∀ g : G, v * W g ∈ full G} := by
    have : {v : Ambient G | ∀ g : G, v * W g ∈ full G} = ⋂ g : G, {v | v * W g ∈ full G} := by
      ext v; exact ⟨fun h => mem_iInter.mpr h, fun h => mem_iInter.mp h⟩
    rw [this]
    exact isClosed_iInter fun g =>
      (StarSubalgebra.isClosed_topologicalClosure (words G)).preimage (continuous_mul_const (W g))
  exact h1.inter h2

lemma good_zero : Good (0 : Ambient G) := by
  refine ⟨(continuous_const (y := (0 : Ambient G))).congr fun g => (zero_mul _).symm, fun g => ?_⟩
  rw [zero_mul]; exact zero_mem _

lemma good_add {v w : Ambient G} (hv : Good v) (hw : Good w) : Good (v + w) := by
  refine ⟨(hv.1.add hw.1).congr fun g => (add_mul _ _ _).symm, fun g => ?_⟩
  rw [add_mul]; exact add_mem (hv.2 g) (hw.2 g)

lemma good_smul (z : ℂ) {v : Ambient G} (hv : Good v) : Good (z • v) := by
  refine ⟨(hv.1.const_smul z).congr fun g => (smul_mul_assoc z v (W g)).symm, fun g => ?_⟩
  rw [smul_mul_assoc]; exact (full G).smul_mem (hv.2 g) z

lemma good_mul {x v : Ambient G} (hx : x ∈ full G) (hv : Good v) : Good (x * v) := by
  refine ⟨((continuous_const (y := x)).mul hv.1).congr fun g => (mul_assoc _ _ _).symm, fun g => ?_⟩
  rw [mul_assoc]; exact mul_mem hx (hv.2 g)

lemma words_good {w : Ambient G} (hw : w ∈ words G) :
    Good (w - algebraMap ℂ (Ambient G) w.1) := by
  have hw' : w ∈ Algebra.adjoin ℂ (products G ∪ star (products G)) := hw
  have sub : ∀ x ∈ Algebra.adjoin ℂ (products G ∪ star (products G)), x ∈ full G := fun x hx =>
    StarSubalgebra.le_topologicalClosure _ (show x ∈ words G from hx)
  induction hw' using Algebra.adjoin_induction with
  | mem x hx =>
    have hx' : x ∈ products G := hx.elim id star_prod
    obtain ⟨h0, h1, h2⟩ := prod_good hx'
    rw [h0, map_zero, sub_zero]
    exact ⟨h1, fun g => prod_full (h2 g)⟩
  | algebraMap r =>
    have : (algebraMap ℂ (Ambient G) r).1 = r := rfl
    rw [this, sub_self]; exact good_zero
  | add x y hx hy ihx ihy =>
    have : x + y - algebraMap ℂ (Ambient G) (x+y).1 =
        (x - algebraMap ℂ (Ambient G) x.1) + (y - algebraMap ℂ (Ambient G) y.1) := alg_add x y x.1 y.1
    rw [this]; exact good_add (ihx hx) (ihy hy)
  | mul x y hx hy ihx ihy =>
    have : x * y - algebraMap ℂ (Ambient G) (x*y).1 =
        x * (y - algebraMap ℂ (Ambient G) y.1) + y.1 • (x - algebraMap ℂ (Ambient G) x.1) := alg_mul x y x.1 y.1
    rw [this]; exact good_add (good_mul (sub x hx) (ihy hy)) (good_smul _ (ihx hx))

lemma full_good {w : Ambient G} (hw : w ∈ full G) (h0 : w.1 = 0) : Good w := by
  have hc : IsClosed {w : Ambient G | Good (w - algebraMap ℂ (Ambient G) w.1)} := by
    refine isClosed_good.preimage (f := fun w : Ambient G => w - algebraMap ℂ (Ambient G) w.1) ?_
    exact continuous_id.sub ((algebraMapCLM ℂ (Ambient G)).continuous.comp continuous_fst)
  have hw' : w ∈ closure (words G : Set (Ambient G)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]; exact hw
  have : Good (w - algebraMap ℂ (Ambient G) w.1) :=
    closure_minimal (fun x hx => words_good hx) hc hw'
  rwa [h0, map_zero, sub_zero] at this

lemma Lsp_mul_right {a : Ambient G} (b : Ambient G) (h : ∀ g : G, a * W g * b ∈ Lsp a)
    {v : Ambient G} (hv : v ∈ Lsp a) : v * b ∈ Lsp a := by
  have hc : IsClosed {v : Ambient G | v * b ∈ Lsp a} :=
    (Lsp_closed a).preimage (continuous_mul_const b)
  have : Lsp a ≤ (Lsp a).comap (LinearMap.mulRight ℂ b) := by
    refine Submodule.topologicalClosure_minimal _ ?_ hc
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact h g
  exact this hv

lemma Lsp_translate (a : Ambient G) (g : G) : Lsp (a * W g) ≤ Lsp a := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Lsp_closed a)
  rw [Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  change a * W g * W h ∈ Lsp a
  rw [mul_assoc, W_mul]
  exact mem_Lsp a _

lemma Lsp_stable {a : Ambient G} (ha : a.1 = 0) (hc : Continuous fun g : G => a * W g)
    {w : Ambient G} (hw : w ∈ full G) : ∀ v ∈ Lsp a, v * w ∈ Lsp a := by
  have h0 : ∀ g : G, (a * W g).1 = 0 := fun g => by simp [ha]
  have h1 : ∀ g : G, Continuous fun h : G => a * W g * W h := fun g => by
    simp only [mul_assoc, W_mul]
    exact hc.comp (continuous_const_mul g)
  have hp : ∀ w ∈ products G, ∀ v ∈ Lsp a, v * w ∈ Lsp a := by
    rintro _ ⟨b, hb, c, hcc, rfl⟩ v hv
    rw [← mul_assoc]
    refine Lsp_mul_right (star c) (fun g => Lsp_translate a g (mul_star_ker_mem (h0 g) (h1 g) hcc)) ?_
    exact Lsp_mul_right b (fun g => Lsp_translate a g (mul_ker_mem (h0 g) (h1 g) hb)) hv
  have hcl : IsClosed {w : Ambient G | ∀ v ∈ Lsp a, v * w ∈ Lsp a} := by
    have : {w : Ambient G | ∀ v ∈ Lsp a, v * w ∈ Lsp a} =
        ⋂ v, ⋂ (_ : v ∈ Lsp a), {w | v * w ∈ Lsp a} := by
      ext w; exact ⟨fun h => mem_iInter₂.mpr h, fun h => mem_iInter₂.mp h⟩
    rw [this]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (Lsp_closed a).preimage (continuous_const_mul v)
  have hw' : w ∈ closure (words G : Set (Ambient G)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]; exact hw
  refine closure_minimal (fun x hx => ?_) hcl hw'
  have hx' : x ∈ Algebra.adjoin ℂ (products G ∪ star (products G)) := hx
  change ∀ v ∈ Lsp a, v * x ∈ Lsp a
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx => exact hp x (hx.elim id star_prod)
  | algebraMap r =>
    intro v hv
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hv
  | add x y hx hy ihx ihy =>
    intro v hv
    rw [mul_add]; exact add_mem (ihx v hv) (ihy v hv)
  | mul x y hx hy ihx ihy =>
    intro v hv
    rw [← mul_assoc]; exact ihy _ (ihx v hv)

lemma ideal_iff (a : full G) : a ∈ groupIdeal G ↔ scalarPart G a = 0 := Iff.rfl

lemma ideal_fst {a : full G} (ha : a ∈ groupIdeal G) : a.val.1 = 0 := ha

lemma trans_eq {a d : full G} (ha : a ∈ groupIdeal G) (hd : d ∈ translates G a) :
    ∃ g : G, d.val = a.val * W g := by
  obtain ⟨h0, g, hg⟩ := hd
  refine ⟨g, amb_ext ?_ fun π x => ?_⟩
  · rw [ideal_fst h0, Prod.fst_mul, ideal_fst ha, zero_mul]
  · rw [hg, mul_app, W_apply]

lemma W_unit {a : Ambient G} (ha : a.1 = 0) (g : G) : (a * W g) * star (a * W g) = a * star a := by
  rw [star_mul, W_star, mul_assoc, ← mul_assoc (W g), W_mul, mul_inv_cancel, ← mul_assoc,
    mul_W_one ha]

lemma trans_prop (a : full G) (ha : a ∈ groupIdeal G) (d : full G) (hd : d ∈ translates G a) :
    d ∈ groupIdeal G ∧ d * star d = a * star a := by
  refine ⟨hd.1, ?_⟩
  obtain ⟨g, hg⟩ := trans_eq ha hd
  apply Subtype.ext
  exact (congrArg (fun z => z * star z) hg).trans (W_unit (ideal_fst ha) g)

/-- the vectors of the ambient algebra lying in the left kernel of a state -/
def nullSub {ψ : full G → ℝ} (hψ : ψ ∈ states (full G)) : Submodule ℂ (Ambient G) where
  carrier := Subtype.val '' {x : full G | weightAt ψ x = 0}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, wt_add_zero hψ hx hy, rfl⟩
  zero_mem' := ⟨0, by
    have : weightAt ψ (0 : full G) = 0 := by
      rw [weightAt, mul_zero, st_zero hψ]
    exact this, rfl⟩
  smul_mem' := by
    rintro z _ ⟨x, hx, rfl⟩
    exact ⟨z • x, wt_smul_zero hψ z hx, rfl⟩

lemma nullSub_closed {ψ : full G → ℝ} (hψ : ψ ∈ states (full G)) :
    IsClosed (nullSub hψ : Set (Ambient G)) := by
  have hf : IsClosed ((full G : StarSubalgebra ℂ (Ambient G)) : Set (Ambient G)) :=
    StarSubalgebra.isClosed_topologicalClosure (words G)
  have h2 : IsClosed {x : full G | weightAt ψ x = 0} := isClosed_eq (wt_cont hψ) continuous_const
  exact hf.isClosedEmbedding_subtypeVal.isClosedMap _ h2

lemma mem_trans {a : full G} (ha : a ∈ groupIdeal G) (g : G) (h : a.val * W g ∈ full G) :
    (⟨a.val * W g, h⟩ : full G) ∈ translates G a := by
  refine ⟨?_, g, fun π x => rfl⟩
  change (a.val * W g).1 = 0
  rw [Prod.fst_mul, ideal_fst ha, zero_mul]

lemma Lsp_null {a : full G} (ha : a ∈ groupIdeal G) {ψ : full G → ℝ} (hψ : ψ ∈ states (full G))
    (h : ∀ d ∈ translates G a, weightAt ψ d = 0) (hg : ∀ g : G, a.val * W g ∈ full G) :
    Lsp a.val ≤ nullSub hψ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (nullSub_closed hψ)
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨a.val * W g, hg g⟩, h _ (mem_trans ha g (hg g)), rfl⟩

lemma trans_detect (a : full G) (ha : a ∈ groupIdeal G) (ψ : full G → ℝ) (hψ : ψ ∈ states (full G))
    (h : ∀ d ∈ translates G a, weightAt ψ d = 0) : ¬ sees ψ a := by
  have hg : Good a.val := full_good a.2 (ideal_fst ha)
  have haL : a.val ∈ Lsp a.val := by
    have := mem_Lsp a.val (1 : G)
    rwa [mul_W_one (ideal_fst ha)] at this
  refine (not_sees hψ).mpr fun x => ?_
  obtain ⟨y, hy, hyx⟩ := Lsp_null ha hψ h hg.2 (Lsp_stable (ideal_fst ha) hg.1 x.2 _ haL)
  have e : y = a * x := Subtype.ext hyx
  exact e ▸ hy
lemma prim_iff : primHaus (groupIdeal G) ↔ uniformTest (groupIdeal G) (translates G) :=
  ⟨haus_test _ _ trans_detect, test_haus (scalarPart G) _ ideal_iff _ trans_prop⟩

lemma both_iff : (primHaus (groupIdeal G) ↔ uniformTest (groupIdeal G) (translates G)) ∧
    (dualHaus (groupIdeal G) ↔ uniformTest (groupIdeal G) (translates G) ∧
      separates (groupIdeal G)) :=
  ⟨prim_iff, (dual_iff _).trans (and_congr_left' prim_iff)⟩

end Group

end OMA.Sol237664

theorem OMA.solution : type_of% @OMA.S_mo_237664.main := by
  intro G _ _ _ _ _ _ _ _
  exact OMA.Sol237664.both_iff
