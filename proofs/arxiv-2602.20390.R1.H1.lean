import OMAReductions.R_arxiv_2602_20390_R1

-- Step arxiv-2602.20390.R1.H1: hypothesis H1 of reduction arxiv-2602.20390.R1
-- Credit: @nunukim
-- The polynomial is evaluated in Horner form on rational coefficient lists. `shift a c` is the
-- Taylor shift (`p (a + t)`), `encl w c` encloses the values on `0 ≤ t ≤ w`, `denc w c` encloses
-- the derivative. Three pieces of `[4, 5]` have a sign; on the bracket the derivative is positive.

namespace OMA.PivotRoot

def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * ev cs x

def dev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | _ :: cs, x => ev cs x + x * dev cs x

def addL : List ℚ → List ℚ → List ℚ
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: addL u v

def shift (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => addL [c] (addL ((shift a cs).map (a * ·)) (0 :: shift a cs))

def encl (w : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | c :: cs => (c + min 0 (w * (encl w cs).1), c + max 0 (w * (encl w cs).2))

def denc (w : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | _ :: cs => ((encl w cs).1 + min 0 (w * (denc w cs).1), (encl w cs).2 + max 0 (w * (denc w cs).2))

lemma ev_addL (u v : List ℚ) (x : ℝ) : ev (addL u v) x = ev u x + ev v x := by
  induction u generalizing v with
  | nil => simp [addL, ev]
  | cons a u ih =>
    cases v with
    | nil => simp [addL, ev]
    | cons b v => simp only [addL, ev, ih]; push_cast; ring

lemma ev_map (a : ℚ) (s : List ℚ) (x : ℝ) : ev (s.map (a * ·)) x = a * ev s x := by
  induction s with
  | nil => simp [ev]
  | cons b s ih => simp only [List.map, ev, ih]; push_cast; ring

lemma ev_shift (a : ℚ) (c : List ℚ) (t : ℝ) : ev (shift a c) t = ev c (a + t) := by
  induction c with
  | nil => simp [shift, ev]
  | cons b cs ih =>
    simp only [shift, ev_addL, ev_map, ev, ih]; push_cast; ring

lemma lo_mul {w t L v : ℝ} (hw : 0 ≤ w) (ht0 : 0 ≤ t) (htw : t ≤ w) (hL : L ≤ v) :
    min 0 (w * L) ≤ t * v := by
  rcases le_total 0 v with h | h
  · exact (min_le_left _ _).trans (mul_nonneg ht0 h)
  · exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left hL hw).trans (mul_le_mul_of_nonpos_right htw h))

lemma hi_mul {w t U v : ℝ} (hw : 0 ≤ w) (ht0 : 0 ≤ t) (htw : t ≤ w) (hU : v ≤ U) :
    t * v ≤ max 0 (w * U) := by
  rcases le_total v 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos ht0 h).trans (le_max_left _ _)
  · exact ((mul_le_mul_of_nonneg_right htw h).trans (mul_le_mul_of_nonneg_left hU hw)).trans
      (le_max_right _ _)

lemma encl_spec {w : ℚ} {t : ℝ} (hw : (0 : ℝ) ≤ w) (ht0 : 0 ≤ t) (htw : t ≤ w) (c : List ℚ) :
    ((encl w c).1 : ℝ) ≤ ev c t ∧ ev c t ≤ ((encl w c).2 : ℝ) := by
  induction c with
  | nil => simp [encl, ev]
  | cons a cs ih =>
    obtain ⟨hL, hU⟩ := ih
    simp only [encl, ev]
    push_cast [Rat.cast_min, Rat.cast_max]
    exact ⟨by linarith [lo_mul hw ht0 htw hL], by linarith [hi_mul hw ht0 htw hU]⟩

lemma denc_spec {w : ℚ} {t : ℝ} (hw : (0 : ℝ) ≤ w) (ht0 : 0 ≤ t) (htw : t ≤ w) (c : List ℚ) :
    ((denc w c).1 : ℝ) ≤ dev c t ∧ dev c t ≤ ((denc w c).2 : ℝ) := by
  induction c with
  | nil => simp [denc, dev]
  | cons a cs ih =>
    obtain ⟨hL, hU⟩ := ih
    obtain ⟨eL, eU⟩ := encl_spec hw ht0 htw cs
    simp only [denc, dev]
    push_cast [Rat.cast_min, Rat.cast_max]
    exact ⟨by linarith [lo_mul hw ht0 htw hL], by linarith [hi_mul hw ht0 htw hU]⟩

lemma hasDerivAt_ev (c : List ℚ) (x : ℝ) : HasDerivAt (ev c) (dev c x) x := by
  induction c with
  | nil => simpa [ev, dev] using hasDerivAt_const x (0 : ℝ)
  | cons a cs ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a : ℝ)
    simpa [ev, dev] using h

lemma neg_on (c : List ℚ) (l w : ℚ) (hw : 0 ≤ w) (h : (encl w (shift l c)).2 < 0) (x : ℝ)
    (h1 : (l : ℝ) ≤ x) (h2 : x ≤ l + w) : ev c x < 0 := by
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have h3 := (encl_spec hw' (t := x - l) (by linarith) (by linarith) (shift l c)).2
  rw [ev_shift, add_sub_cancel] at h3
  have h4 : ((encl w (shift l c)).2 : ℝ) < 0 := by exact_mod_cast h
  linarith

lemma pos_on (c : List ℚ) (l w : ℚ) (hw : 0 ≤ w) (h : 0 < (encl w (shift l c)).1) (x : ℝ)
    (h1 : (l : ℝ) ≤ x) (h2 : x ≤ l + w) : 0 < ev c x := by
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have h3 := (encl_spec hw' (t := x - l) (by linarith) (by linarith) (shift l c)).1
  rw [ev_shift, add_sub_cancel] at h3
  have h4 : (0 : ℝ) < ((encl w (shift l c)).1 : ℝ) := by exact_mod_cast h
  linarith

lemma mono_on (c : List ℚ) (l w : ℚ) (hw : 0 ≤ w) (h : 0 < (denc w (shift l c)).1) :
    StrictMonoOn (ev (shift l c)) (Set.Icc 0 (w : ℝ)) := by
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have h4 : (0 : ℝ) < ((denc w (shift l c)).1 : ℝ) := by exact_mod_cast h
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_ev _ x).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_ev _ x).deriv]
  linarith [(denc_spec hw' hx.1.le hx.2.le (shift l c)).1]

def C : List ℚ := OMA.S_arxiv_2602_20390.coefficients.map (fun (z : ℤ) => (z : ℚ))

lemma pp_eq (g : ℝ) : OMA.S_arxiv_2602_20390.pivotPolynomial g = ev C g := by
  have key : ∀ l : List ℤ,
      (l : List ℝ).foldr (fun c value => c + g * value) 0 =
        ev (l.map (fun (z : ℤ) => (z : ℚ))) g := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have h : ((a :: l : List ℤ) : List ℝ) = (a : ℝ) :: (l : List ℝ) := rfl
      rw [h, List.foldr_cons, ih]
      simp [ev]
  unfold OMA.S_arxiv_2602_20390.pivotPolynomial C
  exact key _

set_option maxRecDepth 100000 in
lemma n1 : (encl (662585 / 10000000) (shift 4 C)).2 < 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma n2 : (encl (662585 / 10000000) (shift (40662585 / 10000000) C)).2 < 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma n3 : 0 < (encl (867482 / 1000000) (shift (4132518 / 1000000) C)).1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma n4 : 0 < (denc (1 / 1000000) (shift (4132517 / 1000000) C)).1 := by decide +kernel

end OMA.PivotRoot

open OMA.PivotRoot in
theorem OMA.solution : OMA.R_arxiv_2602_20390_R1.H1 := by
  have hA : ∀ x : ℝ, 4 ≤ x → x ≤ 40662585 / 10000000 → ev C x < 0 := fun x h1 h2 =>
    neg_on C 4 (662585 / 10000000) (by norm_num) n1 x (by push_cast; linarith)
      (by push_cast; linarith)
  have hB : ∀ x : ℝ, 40662585 / 10000000 ≤ x → x ≤ 4132517 / 1000000 → ev C x < 0 :=
    fun x h1 h2 => neg_on C (40662585 / 10000000) (662585 / 10000000) (by norm_num) n2 x
      (by push_cast; linarith) (by push_cast; linarith)
  have hC : ∀ x : ℝ, 4132518 / 1000000 ≤ x → x ≤ 5 → 0 < ev C x := fun x h1 h2 =>
    pos_on C (4132518 / 1000000) (867482 / 1000000) (by norm_num) n3 x (by push_cast; linarith)
      (by push_cast; linarith)
  have hM := mono_on C (4132517 / 1000000) (1 / 1000000) (by norm_num) n4
  set F := ev (shift (4132517 / 1000000) C) with hF
  have hFe : ∀ t : ℝ, F t = ev C (4132517 / 1000000 + t) := fun t => by
    rw [hF, ev_shift]; push_cast; rfl
  have hw : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by push_cast; rfl
  rw [hw] at hM
  have hcont : ContinuousOn F (Set.Icc 0 (1 / 1000000 : ℝ)) := fun x _ =>
    (hasDerivAt_ev _ x).continuousAt.continuousWithinAt
  have h0 : F 0 < 0 := by rw [hFe]; exact hB _ (by norm_num) (by norm_num)
  have h1 : 0 < F (1 / 1000000) := by rw [hFe]; exact hC _ (by norm_num) (by norm_num)
  obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨h0, h1⟩
  refine ⟨4132517 / 1000000 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · rw [pp_eq, ← hFe]; exact htz
  · intro x hx hpx
    rw [pp_eq] at hpx
    rcases le_total x (40662585 / 10000000) with c1 | c1
    · exact absurd hpx (hA x hx.1 c1).ne
    rcases le_total x (4132517 / 1000000) with c2 | c2
    · exact absurd hpx (hB x c1 c2).ne
    rcases le_total (4132518 / 1000000) x with c3 | c3
    · exact absurd hpx (hC x c3 hx.2).ne'
    have hx0 : F (x - 4132517 / 1000000) = 0 := by rw [hFe, add_sub_cancel]; exact hpx
    have := hM.injOn ⟨by linarith, by linarith⟩ ⟨ht.1.le, ht.2.le⟩ (hx0.trans htz.symm)
    linarith
