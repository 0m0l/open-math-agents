import OMAStatements.S_mo_511701

open OMA.S_mo_511701
open Set Filter
open scoped Topology

namespace OMA.P_mo_511701

abbrev X := {p : ℝ × ℝ // |p.1| = |p.2|}
abbrev B := Bool × Bool

def pt (i : B) (r : ℝ) : X :=
  ⟨(if i.1 then r else -r, if i.2 then r else -r), by
    cases i with | mk a b => cases a <;> cases b <;> simp⟩

def rad (x : X) : ℝ := |x.val.1|
noncomputable def lab (x : X) : B :=
  (decide (0 ≤ x.val.1), decide (0 ≤ x.val.2))

lemma rr (x : X) : 0 ≤ rad x := abs_nonneg _
lemma repr (x : X) : pt (lab x) (rad x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · change (if decide (0 ≤ x.val.1) then |x.val.1| else -|x.val.1|) = x.val.1
    by_cases h : 0 ≤ x.val.1
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_nonpos (le_of_not_ge h)]
  · change (if decide (0 ≤ x.val.2) then |x.val.1| else -|x.val.1|) = x.val.2
    rw [x.property]
    by_cases h : 0 ≤ x.val.2
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_nonpos (le_of_not_ge h)]

lemma pd (i j : B) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a) (pt j b) = if i = j then |a-b| else a+b := by
  have h : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩
  have h' : |b-a| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : |a+b| = a+b := abs_of_nonneg (by linarith)
  have hn : |-a-b| = a+b := by rw [abs_of_nonpos (by linarith)]; ring
  have hr : |-a+b| = |a-b| := by rw [show -a+b = -(a-b) by ring, abs_neg]
  cases i with | mk i₁ i₂ =>
    cases j with | mk j₁ j₂ =>
      cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
        simp [pt, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, hp, hn, hr, sub_neg_eq_add,
          neg_sub_neg, max_eq_left, max_eq_right, h, h', abs_sub_comm b a]

lemma dd (p q : X) : dist p q = if lab p = lab q then |rad p-rad q| else rad p+rad q := by
  conv_lhs => rw [← repr p, ← repr q]
  exact pd _ _ _ _ (rr _) (rr _)

lemma pt0 (i j : B) : pt i 0 = pt j 0 := by
  apply Subtype.ext
  simp [pt]

noncomputable def walk (i j : B) (a t : ℝ) : X :=
  if t ≤ a then pt i (a-t) else pt j (t-a)

lemma walkdist (i j : B) (hij : i ≠ j) (a s t : ℝ) :
    dist (walk i j a s) (walk i j a t) = |s-t| := by
  unfold walk
  split <;> split <;> rename_i hs ht
  · rw [pd _ _ _ _ (by linarith) (by linarith), if_pos rfl, show a-s-(a-t) = -(s-t) by ring, abs_neg]
  · rw [pd _ _ _ _ (by linarith) (by linarith), if_neg hij, abs_of_nonpos (by linarith)]
    ring
  · rw [pd _ _ _ _ (by linarith) (by linarith), if_neg (Ne.symm hij), abs_of_nonneg (by linarith)]
    ring
  · rw [pd _ _ _ _ (by linarith) (by linarith), if_pos rfl, show s-a-(t-a) = s-t by ring]

lemma gs : IsGeodesicSpace X := by
  intro p q hpq
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  by_cases h : lab p = lab q
  · rw [dd, if_pos h] at hpos ⊢
    by_cases hab : rad p ≤ rad q
    · rw [abs_of_nonpos (by linarith)] at hpos ⊢
      refine ⟨fun t => pt (lab p) (rad p+t), ⟨hpos, by simpa using repr p, ?_⟩, ?_⟩
      · intro s hs t ht
        rw [pd _ _ _ _ (by linarith [rr p, hs.1]) (by linarith [rr p, ht.1]), if_pos rfl]
        congr 1 <;> ring
      · change pt (lab p) (rad p + -(rad p-rad q)) = q
        rw [show rad p + -(rad p-rad q) = rad q by ring, h, repr]
    · rw [abs_of_nonneg (by linarith)]
      refine ⟨fun t => pt (lab p) (rad p-t), ⟨by linarith, by simpa using repr p, ?_⟩, ?_⟩
      · intro s hs t ht
        rw [pd _ _ _ _ (by linarith [rr q, hs.2]) (by linarith [rr q, ht.2]), if_pos rfl,
          show rad p-s-(rad p-t) = -(s-t) by ring, abs_neg]
      · change pt (lab p) (rad p-(rad p-rad q)) = q
        rw [show rad p-(rad p-rad q)=rad q by ring, h, repr]
  · rw [dd, if_neg h]
    refine ⟨walk (lab p) (lab q) (rad p), ⟨by simpa [dd,h] using hpos, ?_, ?_⟩, ?_⟩
    · simp [walk, rr, repr]
    · intro s hs t ht
      exact walkdist _ _ h _ _ _
    · unfold walk
      split <;> rename_i hh
      · have hz : rad q = 0 := by linarith [rr q]
        rw [hz, add_zero, sub_self, pt0 (lab p) (lab q), ← hz, repr]
      · rw [show rad p+rad q-rad p=rad q by ring, repr]

lemma geod0 {p : X} {g : ℝ → X} {L : ℝ} (hg : IsGeodesicFrom p g L)
    {t : ℝ} (ht : t ∈ Icc 0 L) : dist p (g t) = t := by
  rw [← hg.2.1, hg.2.2 0 ⟨le_rfl, hg.1.le⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

lemma localdist {p : X} {g f : ℝ → X} {L M : ℝ}
    (hg : IsGeodesicFrom p g L) (hf : IsGeodesicFrom p f M) :
    ∃ e > 0, e ≤ L ∧ e ≤ M ∧
      ((∀ s ∈ Ioo 0 e, ∀ t ∈ Ioo 0 e, dist (g s) (f t) = |s-t|) ∨
       (∀ s ∈ Ioo 0 e, ∀ t ∈ Ioo 0 e, dist (g s) (f t) = s+t)) := by
  by_cases hp : rad p = 0
  · let e := min L M
    have he : 0 < e := lt_min hg.1 hf.1
    have heL : e ≤ L := min_le_left _ _
    have heM : e ≤ M := min_le_right _ _
    have aux (k : ℝ → X) (N : ℝ) (hk : IsGeodesicFrom p k N) (hN : e ≤ N) :
        ∀ s ∈ Ioo 0 e, rad (k s) = s ∧ lab (k s) = lab (k (e/2)) := by
      have hr (s : ℝ) (hs : s ∈ Ioo 0 e) : rad (k s) = s := by
        have hd := geod0 hk (show s ∈ Icc 0 N from ⟨hs.1.le, hs.2.le.trans hN⟩)
        rw [dd, hp] at hd
        split at hd <;> simp_all [abs_of_nonneg (rr (k s))]
      intro s hs
      refine ⟨hr s hs, ?_⟩
      have hm : e/2 ∈ Ioo 0 e := ⟨by linarith, by linarith⟩
      have hd := hk.2.2 s ⟨hs.1.le, hs.2.le.trans hN⟩ (e/2) ⟨hm.1.le, hm.2.le.trans hN⟩
      rw [dd, hr s hs, hr _ hm] at hd
      split at hd <;> rename_i h
      · exact h
      · exfalso
        rcases abs_cases (s-e/2) with h₁ | h₁ <;> linarith [h₁.1, hs.1, hm.1]
    refine ⟨e, he, heL, heM, ?_⟩
    by_cases h : lab (g (e/2)) = lab (f (e/2))
    · left
      intro s hs t ht
      rw [dd, (aux g L hg heL s hs).1, (aux f M hf heM t ht).1,
        (aux g L hg heL s hs).2, (aux f M hf heM t ht).2, if_pos h]
    · right
      intro s hs t ht
      rw [dd, (aux g L hg heL s hs).1, (aux f M hf heM t ht).1,
        (aux g L hg heL s hs).2, (aux f M hf heM t ht).2, if_neg h]
  · let e := min (rad p) (min L M)
    have he : 0 < e := lt_min (lt_of_le_of_ne (rr p) (Ne.symm hp)) (lt_min hg.1 hf.1)
    have heL : e ≤ L := (min_le_right _ _).trans (min_le_left _ _)
    have heM : e ≤ M := (min_le_right _ _).trans (min_le_right _ _)
    have her : e ≤ rad p := min_le_left _ _
    have aux (k : ℝ → X) (N : ℝ) (hk : IsGeodesicFrom p k N) (hN : e ≤ N) :
        ∃ b : Bool, ∀ s ∈ Ioo 0 e, lab (k s) = lab p ∧ rad (k s) = rad p + (if b then s else -s) := by
      have hr (s : ℝ) (hs : s ∈ Ioo 0 e) : lab (k s) = lab p ∧
          (rad (k s) = rad p + s ∨ rad (k s) = rad p-s) := by
        have hd := geod0 hk (show s ∈ Icc 0 N from ⟨hs.1.le, hs.2.le.trans hN⟩)
        rw [dd] at hd
        split at hd <;> rename_i hh
        · refine ⟨hh.symm, ?_⟩
          rcases abs_cases (rad p-rad (k s)) with h₁ | h₁ <;> [right; left] <;> linarith [h₁.1]
        · exfalso
          linarith [rr (k s), hs.2]
      have hm : e/2 ∈ Ioo 0 e := ⟨by linarith, by linarith⟩
      obtain hh | hh := (hr _ hm).2
      · refine ⟨true, fun s hs => ⟨(hr s hs).1, ?_⟩⟩
        simp only [ite_true]
        obtain h | h := (hr s hs).2
        · exact h
        · have hd := hk.2.2 s ⟨hs.1.le, hs.2.le.trans hN⟩ (e/2) ⟨hm.1.le, hm.2.le.trans hN⟩
          rw [dd, (hr _ hs).1, (hr _ hm).1, if_pos rfl, h, hh] at hd
          exfalso
          rw [abs_of_nonpos (by linarith [hs.1, hm.1])] at hd
          rcases abs_cases (s-e/2) with h₁ | h₁ <;> linarith [h₁.1, hs.1, hm.1]
      · refine ⟨false, fun s hs => ⟨(hr s hs).1, ?_⟩⟩
        simp only [Bool.false_eq_true, if_false, ← sub_eq_add_neg]
        obtain h | h := (hr s hs).2
        · have hd := hk.2.2 s ⟨hs.1.le, hs.2.le.trans hN⟩ (e/2) ⟨hm.1.le, hm.2.le.trans hN⟩
          rw [dd, (hr _ hs).1, (hr _ hm).1, if_pos rfl, h, hh] at hd
          exfalso
          rw [abs_of_nonneg (by linarith [hs.1, hm.1])] at hd
          rcases abs_cases (s-e/2) with h₁ | h₁ <;> linarith [h₁.1, hs.1, hm.1]
        · exact h
    obtain ⟨b,hb⟩ := aux g L hg heL
    obtain ⟨c,hc⟩ := aux f M hf heM
    refine ⟨e, he, heL, heM, ?_⟩
    cases b <;> cases c
    · left
      intro s hs t ht
      rw [dd, (hb s hs).1, (hc t ht).1, if_pos rfl, (hb s hs).2, (hc t ht).2]
      simp only [Bool.false_eq_true, if_false]
      rw [show rad p + -s - (rad p + -t) = -(s-t) by ring, abs_neg]
    · right
      intro s hs t ht
      rw [dd, (hb s hs).1, (hc t ht).1, if_pos rfl, (hb s hs).2, (hc t ht).2]
      simp only [Bool.false_eq_true, if_false, ite_true]
      rw [abs_of_nonpos (by linarith [hs.1, ht.1])]
      ring
    · right
      intro s hs t ht
      rw [dd, (hb s hs).1, (hc t ht).1, if_pos rfl, (hb s hs).2, (hc t ht).2]
      simp only [Bool.false_eq_true, if_false, ite_true]
      rw [abs_of_nonneg (by linarith [hs.1, ht.1])]
      ring
    · left
      intro s hs t ht
      rw [dd, (hb s hs).1, (hc t ht).1, if_pos rfl, (hb s hs).2, (hc t ht).2]
      simp only [ite_true]
      congr 1 <;> ring

noncomputable def cutoff (κ : ℝ) := Real.pi / (Real.sqrt κ + 1)

lemma cutpos (κ : ℝ) : 0 < cutoff κ := by
  unfold cutoff
  positivity

lemma cutlt {κ s : ℝ} (hs : s ∈ Ioo 0 (cutoff κ)) : Real.sqrt κ * s < Real.pi := by
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt κ+1)).mp hs.2
  nlinarith [hs.1]

lemma comp_small {κ s t : ℝ} (hs : s ∈ Ioo 0 (cutoff κ)) (ht : t ∈ Ioo 0 (cutoff κ)) :
    compAngle κ s t |s-t| = 0 ∧ compAngle κ s t (s+t) = Real.pi := by
  have hst : 2*s*t ≠ 0 := (mul_pos (mul_pos (by norm_num) hs.1) ht.1).ne'
  by_cases h0 : κ = 0
  · simp only [compAngle, if_pos h0]
    constructor
    · rw [show (s^2+t^2-|s-t|^2)/(2*s*t)=1 by
        rw [sq_abs]; field_simp [hs.1.ne', ht.1.ne']; ring, Real.arccos_one]
    · rw [show (s^2+t^2-(s+t)^2)/(2*s*t) = -1 by field_simp [hs.1.ne', ht.1.ne']; ring, Real.arccos_neg_one]
  by_cases hk : 0 < κ
  · have hp : 0 < Real.sqrt κ := Real.sqrt_pos.2 hk
    have hs' := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hs.1) (cutlt hs)
    have ht' := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1) (cutlt ht)
    have hne : Real.sin (Real.sqrt κ*s)*Real.sin (Real.sqrt κ*t) ≠ 0 := by positivity
    simp only [compAngle, if_neg h0, if_pos hk]
    rw [show Real.sqrt κ*|s-t| = |Real.sqrt κ*(s-t)| by rw [abs_mul, abs_of_nonneg hp.le], Real.cos_abs]
    rw [mul_sub, Real.cos_sub, mul_add, Real.cos_add]
    constructor
    · rw [show (Real.cos (Real.sqrt κ*s)*Real.cos (Real.sqrt κ*t)+Real.sin (Real.sqrt κ*s)*Real.sin (Real.sqrt κ*t)-
          Real.cos (Real.sqrt κ*s)*Real.cos (Real.sqrt κ*t))/(Real.sin (Real.sqrt κ*s)*Real.sin (Real.sqrt κ*t))=1 by field_simp; ring, Real.arccos_one]
    · rw [show (Real.cos (Real.sqrt κ*s)*Real.cos (Real.sqrt κ*t)-Real.sin (Real.sqrt κ*s)*Real.sin (Real.sqrt κ*t)-
          Real.cos (Real.sqrt κ*s)*Real.cos (Real.sqrt κ*t))/(Real.sin (Real.sqrt κ*s)*Real.sin (Real.sqrt κ*t))= -1 by field_simp; ring, Real.arccos_neg_one]
  · have hp : 0 < Real.sqrt (-κ) := Real.sqrt_pos.2 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hk) h0))
    have hs' := Real.sinh_pos_iff.2 (mul_pos hp hs.1)
    have ht' := Real.sinh_pos_iff.2 (mul_pos hp ht.1)
    have hne : Real.sinh (Real.sqrt (-κ)*s)*Real.sinh (Real.sqrt (-κ)*t) ≠ 0 := by positivity
    simp only [compAngle, if_neg h0, if_neg hk]
    rw [show Real.sqrt (-κ)*|s-t| = |Real.sqrt (-κ)*(s-t)| by rw [abs_mul, abs_of_nonneg hp.le], Real.cosh_abs, mul_sub, Real.cosh_sub, mul_add, Real.cosh_add]
    constructor
    · rw [show (Real.cosh (Real.sqrt (-κ)*s)*Real.cosh (Real.sqrt (-κ)*t)-(Real.cosh (Real.sqrt (-κ)*s)*Real.cosh (Real.sqrt (-κ)*t)-Real.sinh (Real.sqrt (-κ)*s)*Real.sinh (Real.sqrt (-κ)*t)))/(Real.sinh (Real.sqrt (-κ)*s)*Real.sinh (Real.sqrt (-κ)*t))=1 by field_simp; ring, Real.arccos_one]
    · rw [show (Real.cosh (Real.sqrt (-κ)*s)*Real.cosh (Real.sqrt (-κ)*t)-(Real.cosh (Real.sqrt (-κ)*s)*Real.cosh (Real.sqrt (-κ)*t)+Real.sinh (Real.sqrt (-κ)*s)*Real.sinh (Real.sqrt (-κ)*t)))/(Real.sinh (Real.sqrt (-κ)*s)*Real.sinh (Real.sqrt (-κ)*t))= -1 by field_simp; ring, Real.arccos_neg_one]

lemma comp_pos {κ t : ℝ} (ht : t ∈ Ioo 0 (cutoff κ)) : 0 < compAngle κ t t t := by
  by_cases h0 : κ = 0
  · simp only [compAngle, if_pos h0, Real.arccos_pos]
    rw [div_lt_one (mul_pos (mul_pos (by norm_num) ht.1) ht.1)]
    nlinarith [sq_pos_of_pos ht.1]
  by_cases hk : 0 < κ
  · have hp : 0 < Real.sqrt κ*t := mul_pos (Real.sqrt_pos.2 hk) ht.1
    have hs := Real.sin_pos_of_pos_of_lt_pi hp (cutlt ht)
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0) (cutlt ht).le hp
    rw [Real.cos_zero] at hc
    simp only [compAngle, if_neg h0, if_pos hk, Real.arccos_pos]
    rw [div_lt_one (mul_pos hs hs)]
    nlinarith [Real.cos_sq_add_sin_sq (Real.sqrt κ*t)]
  · have hp : 0 < Real.sqrt (-κ)*t := mul_pos (Real.sqrt_pos.2 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hk) h0))) ht.1
    have hs := Real.sinh_pos_iff.2 hp
    have hc : 1 < Real.cosh (Real.sqrt (-κ)*t) := by
      rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_of_pos hp]
      exact hp
    simp only [compAngle, if_neg h0, if_neg hk, Real.arccos_pos]
    rw [div_lt_one (mul_pos hs hs)]
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ)*t)]

lemma hinge_const (κ : ℝ) (g f : ℝ → X) (θ e : ℝ) (he : 0 < e)
    (h : ∀ s ∈ Ioo 0 e, ∀ t ∈ Ioo 0 e, compAngle κ s t (dist (g s) (f t)) = θ) :
    HasHingeAngle κ g f θ := by
  unfold HasHingeAngle
  apply Tendsto.congr' _ tendsto_const_nhds
  exact eventually_prod_iff.mpr ⟨_, Ioo_mem_nhdsGT he, _, Ioo_mem_nhdsGT he, fun {s} hs {t} ht => (h s hs t ht).symm⟩

lemma pointwise (κ : ℝ) : PointwiseHingeComparison κ X := by
  intro p g f L M hg hf
  obtain ⟨e, he, heL, heM, hd⟩ := localdist hg hf
  let d := min e (cutoff κ)
  have hdpos : 0 < d := lt_min he (cutpos κ)
  have hde : d ≤ e := min_le_left _ _
  have hdc : d ≤ cutoff κ := min_le_right _ _
  obtain h | h := hd
  · have hc : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, compAngle κ s t (dist (g s) (f t)) = 0 := by
      intro s hs t ht
      rw [h s ⟨hs.1, hs.2.trans_le hde⟩ t ⟨ht.1, ht.2.trans_le hde⟩]
      exact (comp_small ⟨hs.1, hs.2.trans_le hdc⟩ ⟨ht.1, ht.2.trans_le hdc⟩).1
    exact ⟨0, hinge_const κ g f 0 d hdpos hc, d, hdpos, hde.trans heL, hde.trans heM,
      fun s hs t ht => (hc s hs t ht).le⟩
  · have hc : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, compAngle κ s t (dist (g s) (f t)) = Real.pi := by
      intro s hs t ht
      rw [h s ⟨hs.1, hs.2.trans_le hde⟩ t ⟨ht.1, ht.2.trans_le hde⟩]
      exact (comp_small ⟨hs.1, hs.2.trans_le hdc⟩ ⟨ht.1, ht.2.trans_le hdc⟩).2
    exact ⟨Real.pi, hinge_const κ g f Real.pi d hdpos hc, d, hdpos, hde.trans heL, hde.trans heM,
      fun s hs t ht => (hc s hs t ht).le⟩

lemma nonuniform (κ : ℝ) : ¬ UniformLocalHingeComparison κ X := by
  intro h
  let i : B := (true,true)
  let j : B := (true,false)
  let k : B := (false,true)
  have hij : i ≠ j := by decide
  have hik : i ≠ k := by decide
  have hjk : j ≠ k := by decide
  obtain ⟨U, hU, h0, ε, hε, hh⟩ := h (pt i 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ h0
  let a := min r (min ε (cutoff κ)) / 4
  have ha : 0 < a := div_pos (lt_min hr (lt_min hε (cutpos κ))) (by norm_num)
  have har : 2*a < r := by dsimp [a]; linarith [min_le_left r (min ε (cutoff κ))]
  have hae : 2*a < ε := by dsimp [a]; linarith [(min_le_right r (min ε (cutoff κ))).trans (min_le_left ε (cutoff κ))]
  have hac : 2*a < cutoff κ := by dsimp [a]; linarith [(min_le_right r (min ε (cutoff κ))).trans (min_le_right ε (cutoff κ)), cutpos κ]
  have mem (b : B) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2*a) : pt b z ∈ U := by
    apply hball
    rw [Metric.mem_ball, pd _ _ _ _ hz (by norm_num)]
    split <;> simp [abs_of_nonneg hz] <;> linarith
  let g := walk i j a
  let f := walk i k a
  have hg : IsGeodesicFrom (pt i a) g (3*a) := by
    refine ⟨by positivity, ?_, fun s hs t ht => walkdist i j hij a s t⟩
    simp [g, walk, ha.le]
  have hf : IsGeodesicFrom (pt i a) f (3*a) := by
    refine ⟨by positivity, ?_, fun s hs t ht => walkdist i k hik a s t⟩
    simp [f, walk, ha.le]
  have inU (b : B) (t : ℝ) (ht : t ∈ Icc 0 (3*a)) : walk i b a t ∈ U := by
    unfold walk
    split <;> apply mem <;> linarith [ht.1, ht.2]
  have hang : HasHingeAngle κ g f 0 := by
    apply hinge_const κ g f 0 a ha
    intro s hs t ht
    have hc := (comp_small (κ := κ) (s := s) (t := t) ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩).1
    rw [show dist (g s) (f t) = |s-t| by
      simp only [g, f, walk, if_pos hs.2.le, if_pos ht.2.le]
      rw [pd _ _ _ _ (by linarith [hs.2]) (by linarith [ht.2]), if_pos rfl, show a-s-(a-t)= -(s-t) by ring, abs_neg]]
    exact hc
  have ht : 2*a ∈ Ioo 0 (min ε (3*a)) := ⟨by positivity, lt_min hae (by linarith)⟩
  have hh' := hh _ (mem i a ha.le (by linarith)) g f _ _ 0 hg hf (inU j) (inU k) hang _ ht _ ht
  have hd : dist (g (2*a)) (f (2*a)) = 2*a := by
    simp only [g, f, walk, if_neg (show ¬ 2*a ≤ a by linarith)]
    rw [pd _ _ _ _ (by linarith) (by linarith), if_neg hjk]
    ring
  rw [hd] at hh'
  exact (not_lt_of_ge hh') (comp_pos ⟨by positivity, hac⟩)

end OMA.P_mo_511701

open OMA.P_mo_511701

theorem OMA.solution : type_of% @OMA.S_mo_511701.main := by
  intro κ h
  letI : LocallyCompactSpace X := (isClosed_eq (continuous_abs.comp continuous_fst)
    (continuous_abs.comp continuous_snd)).locallyCompactSpace
  exact nonuniform κ (h X gs (pointwise κ))
