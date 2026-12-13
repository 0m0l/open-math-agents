import OMAReductions.R_mo_200568_R1
import Mathlib

/-!
For commuting interval maps with a finite composition fixed set, the factors
preserve the two types of displacement sign changes and act inversely on their
ranks. The intermediate value theorem on each consecutive gap gives the
between-ranks inequality.
-/

namespace OMA.Mo200568Crossings

open Set

private def ray (a : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  if right then a + t else a - t

private def coord (a : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  if right then t - a else a - t

private theorem coord_ray (a : ℝ) (right : Bool) (t : ℝ) :
    coord a right (ray a right t) = t := by
  cases right <;> simp [coord, ray]

private theorem ray_coord (a : ℝ) (right : Bool) (t : ℝ) :
    ray a right (coord a right t) = t := by
  cases right <;> simp [coord, ray]

private theorem ray_zero (a : ℝ) (right : Bool) : ray a right 0 = a := by
  cases right <;> simp [ray]

private theorem coord_self (a : ℝ) (right : Bool) : coord a right a = 0 := by
  cases right <;> simp [coord]

private theorem continuous_ray (a : ℝ) (right : Bool) : Continuous (ray a right) := by
  cases right
  · change Continuous (fun t : ℝ => a - t)
    fun_prop
  · change Continuous (fun t : ℝ => a + t)
    fun_prop

private theorem continuous_coord (a : ℝ) (right : Bool) : Continuous (coord a right) := by
  cases right
  · change Continuous (fun t : ℝ => a - t)
    fun_prop
  · change Continuous (fun t : ℝ => t - a)
    fun_prop

private def strictSign (positive : Bool) (v : ℝ) : Prop :=
  if positive then 0 < v else v < 0

private def weakSign (positive : Bool) (v : ℝ) : Prop :=
  if positive then 0 ≤ v else v ≤ 0

private theorem weak_of_strict {b : Bool} {v : ℝ} (h : strictSign b v) :
    weakSign b v := by
  cases b <;> simp [strictSign, weakSign] at * <;> exact h.le

private theorem not_weak_iff {b : Bool} {v : ℝ} :
    ¬ weakSign b v ↔ strictSign (!b) v := by
  cases b <;> simp [weakSign, strictSign]

private theorem opposite_signs {b : Bool} {v : ℝ}
    (h : strictSign b v) (h' : strictSign (!b) v) : False :=
  (not_weak_iff.mpr h') (weak_of_strict h)

private def sideSign (d : ℝ → ℝ) (a : ℝ) (right positive : Bool) : Prop :=
  ∃ r > 0, ∀ t ∈ Ioo 0 r, strictSign positive (d (ray a right t))

private def crossing (d : ℝ → ℝ) (a : ℝ) (down : Bool) : Prop :=
  d a = 0 ∧ sideSign d a false down ∧ sideSign d a true (!down)

private theorem side_sign_unique {d : ℝ → ℝ} {a : ℝ} {right b c : Bool}
    (hb : sideSign d a right b) (hc : sideSign d a right c) : b = c := by
  obtain ⟨r, hr, h⟩ := hb
  obtain ⟨s, hs, h'⟩ := hc
  let t := min r s / 2
  have ht : 0 < t := half_pos (lt_min hr hs)
  have htr : t < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hts : t < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hb' := h t ⟨ht, htr⟩
  have hc' := h' t ⟨ht, hts⟩
  cases b <;> cases c <;> first | rfl | exact False.elim (opposite_signs hb' hc')

private theorem sample_right {d : ℝ → ℝ} {a c : ℝ} {b : Bool}
    (h : sideSign d a true b) (hac : a < c) : ∃ t ∈ Ioo a c, strictSign b (d t) := by
  obtain ⟨r, hr, hrs⟩ := h
  have hmin : 0 < min r (c - a) := lt_min hr (sub_pos.mpr hac)
  let t := min r (c - a) / 2
  have ht : 0 < t := half_pos hmin
  have htr : t < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have htc : t < c - a := (half_lt_self hmin).trans_le (min_le_right _ _)
  exact ⟨a + t, ⟨by linarith, by linarith⟩, by simpa [ray] using hrs t ⟨ht, htr⟩⟩

private theorem sample_left {d : ℝ → ℝ} {a c : ℝ} {b : Bool}
    (h : sideSign d c false b) (hac : a < c) : ∃ t ∈ Ioo a c, strictSign b (d t) := by
  obtain ⟨r, hr, hrs⟩ := h
  have hmin : 0 < min r (c - a) := lt_min hr (sub_pos.mpr hac)
  let t := min r (c - a) / 2
  have ht : 0 < t := half_pos hmin
  have htr : t < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have htc : t < c - a := (half_lt_self hmin).trans_le (min_le_right _ _)
  exact ⟨c - t, ⟨by linarith, by linarith⟩, by simpa [ray] using hrs t ⟨ht, htr⟩⟩

private theorem side_sign_exists {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {a : ℝ} (right : Bool) :
    ∃ b, sideSign d a right b := by
  have hopen : IsOpen ({x | d x = 0} \ ({a} : Set ℝ))ᶜ :=
    (hfin.sdiff (t := {a})).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen a (by simp)
  let q := d ∘ ray a right
  have cq : Continuous q := hd.comp (continuous_ray _ _)
  have hn (t : ℝ) (ht : t ∈ Ioo 0 r) : q t ≠ 0 := by
    intro he
    have hne : ray a right t ≠ a := by
      have := ht.1
      cases right <;> simp [ray] <;> linarith
    have hm : ray a right t ∈ Metric.ball a r := by
      have := ht.1
      have := ht.2
      cases right <;> simp [ray, Metric.mem_ball, abs_lt] <;> constructor <;> linarith
    exact hball hm ⟨he, hne⟩
  have nocross {u v : ℝ} (hu : u ∈ Ioo 0 r) (hv : v ∈ Ioo 0 r)
      (hu' : q u ≤ 0) (hv' : 0 ≤ q v) : False := by
    rcases le_total u v with huv | hvu
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc huv cq.continuousOn ⟨hu', hv'⟩
      exact hn z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩ he
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hvu cq.continuousOn ⟨hu', hv'⟩
      exact hn z ⟨hv.1.trans_le hz.1, hz.2.trans_lt hu.2⟩ he
  have hmid : r / 2 ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  rcases lt_or_gt_of_ne (hn _ hmid) with hneg | hpos
  · refine ⟨false, r, hr, fun t ht => ?_⟩
    exact lt_of_not_ge (fun h => nocross hmid ht hneg.le h)
  · refine ⟨true, r, hr, fun t ht => ?_⟩
    exact lt_of_not_ge (fun h => nocross ht hmid h hpos.le)

private def disp (h : ℝ → ℝ) (t : ℝ) : ℝ := h t - t

private def away (h : ℝ → ℝ) (a : ℝ) (right : Bool) : Prop :=
  sideSign (disp h) a right right

private theorem away_coord {h : ℝ → ℝ} {a : ℝ} {right : Bool} :
    away h a right ↔
      ∃ r > 0, ∀ t ∈ Ioo 0 r, t < coord a right (h (ray a right t)) := by
  have equiv (t : ℝ) :
      strictSign right (disp h (ray a right t)) ↔ t < coord a right (h (ray a right t)) := by
    cases right <;> simp only [strictSign, disp, ray, coord, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> intro hh <;> linarith
  simp only [away, sideSign, equiv]

/-- An outward-moving side transfers across the factors by applying the intermediate
value theorem first from zero and then, if necessary, from the image under the second factor. -/
private theorem transfer_normalized {F G : ℝ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (F0 : F 0 = 0) (G0 : G 0 = 0) {r : ℝ} (hr : 0 < r) (hFr : 0 < F r)
    (move : ∀ t ∈ Ioc 0 r, t < G (F t)) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, 0 < G y ∧ y < F (G y) := by
  have hopen : IsOpen (G ⁻¹' Iio r) := isOpen_Iio.preimage cG
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [G0] using hr)
  refine ⟨min ε (F r), lt_min hε hFr, ?_⟩
  intro y hy
  have hyε := hy.2.trans_le (min_le_left ε (F r))
  have hyFr := hy.2.trans_le (min_le_right ε (F r))
  have hypos := hy.1
  have hGy : G y < r := hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hypos] using hyε)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hr.le cF.continuousOn
    (show y ∈ Icc (F 0) (F r) from ⟨by rw [F0]; exact hypos.le, hyFr.le⟩)
  have htp : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro he
    rw [← he, F0] at hFt
    exact hypos.ne hFt
  have htG : t < G y := by simpa only [hFt] using move t ⟨htp, ht.2⟩
  refine ⟨htp.trans htG, ?_⟩
  by_contra! hyG
  obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc hGy.le cF.continuousOn
    (show y ∈ Icc (F (G y)) (F r) from ⟨hyG, hyFr.le⟩)
  have hzG := move z ⟨(htp.trans htG).trans_le hz.1, hz.2⟩
  rw [hFz] at hzG
  exact hzG.not_ge hz.1

private theorem transfer_away {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {a b : ℝ} (hf : f a = b) (hg : g b = a) {s : Bool}
    (ha : away (g ∘ f) a s) :
    ∃ u : Bool, away (f ∘ g) b u ∧
      ∃ δ > 0, ∀ y ∈ Ioo 0 δ, 0 < coord a s (g (ray b u y)) := by
  obtain ⟨R, hR, hmove⟩ := away_coord.mp ha
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hfne : f (ray a s r) ≠ b := by
    intro he
    have hh := hmove r ⟨hr, hrR⟩
    change r < coord a s (g (f (ray a s r))) at hh
    rw [he, hg, coord_self] at hh
    exact hh.not_ge hr.le
  have hside : ∃ u : Bool, 0 < coord b u (f (ray a s r)) := by
    rcases lt_or_gt_of_ne hfne with hh | hh
    · exact ⟨false, sub_pos.mpr hh⟩
    · exact ⟨true, sub_pos.mpr hh⟩
  obtain ⟨u, hu⟩ := hside
  let F (t : ℝ) := coord b u (f (ray a s t))
  let G (t : ℝ) := coord a s (g (ray b u t))
  have cF : Continuous F := (continuous_coord _ _).comp (cf.comp (continuous_ray _ _))
  have cG : Continuous G := (continuous_coord _ _).comp (cg.comp (continuous_ray _ _))
  have F0 : F 0 = 0 := by simp [F, ray_zero, hf, coord_self]
  have G0 : G 0 = 0 := by simp [G, ray_zero, hg, coord_self]
  obtain ⟨δ, hδ, ht⟩ := transfer_normalized cF cG F0 G0 hr hu (fun t ht => by
    simpa only [G, F, ray_coord, Function.comp_apply] using hmove t ⟨ht.1, ht.2.trans_lt hrR⟩)
  refine ⟨u, away_coord.mpr ⟨δ, hδ, ?_⟩, δ, hδ, fun y hy => (ht y hy).1⟩
  intro y hy
  simpa only [F, G, ray_coord, Function.comp_apply] using (ht y hy).2

private theorem crossing_maps {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hcomm : g ∘ f = f ∘ g)
    (hfin : {x | disp (f ∘ g) x = 0}.Finite) {a : ℝ} {b : Bool}
    (ha : crossing (disp (f ∘ g)) a b) :
    crossing (disp (f ∘ g)) (f a) b := by
  have hga : g (f a) = a := by
    change (g ∘ f) a = a
    rw [hcomm]
    exact sub_eq_zero.mp ha.1
  have hz : disp (f ∘ g) (f a) = 0 := by simp [disp, hga]
  cases b with
  | false =>
    have hL : away (g ∘ f) a false := by rw [hcomm]; exact ha.2.1
    have hR : away (g ∘ f) a true := by rw [hcomm]; exact ha.2.2
    obtain ⟨u, hu, r, hr, hleft⟩ := transfer_away cf cg rfl hga hL
    obtain ⟨v, hv, s, hs, hright⟩ := transfer_away cf cg rfl hga hR
    have huv : u ≠ v := by
      intro he
      subst v
      let y := min r s / 2
      have hm : 0 < min r s := lt_min hr hs
      have hy : 0 < y := half_pos hm
      have hl := hleft y ⟨hy, (half_lt_self hm).trans_le (min_le_left _ _)⟩
      have hh := hright y ⟨hy, (half_lt_self hm).trans_le (min_le_right _ _)⟩
      simp only [coord, Bool.false_eq_true, if_false, if_true] at hl hh
      linarith
    refine ⟨hz, ?_, ?_⟩
    · cases u <;> cases v <;> simp_all [away]
    · cases u <;> cases v <;> simp_all [away]
  | true =>
    have cD : Continuous (disp (f ∘ g)) := (cf.comp cg).sub continuous_id
    have hn (u : Bool) : ¬ away (f ∘ g) (f a) u := by
      intro hu
      obtain ⟨s, hs, _⟩ := transfer_away cg cf hga rfl hu
      rw [hcomm] at hs
      cases s
      · exact Bool.noConfusion (side_sign_unique hs ha.2.1)
      · exact Bool.noConfusion (side_sign_unique hs ha.2.2)
    obtain ⟨u, hu⟩ := side_sign_exists cD hfin (a := f a) false
    obtain ⟨v, hv⟩ := side_sign_exists cD hfin (a := f a) true
    refine ⟨hz, ?_, ?_⟩
    · cases u
      · exact (hn false hu).elim
      · exact hu
    · cases v
      · exact hv
      · exact (hn true hv).elim

private theorem sign_near {d : ℝ → ℝ} (hd : Continuous d) {a : ℝ} {b : Bool}
    (h : strictSign b (d a)) :
    ∃ r > 0, ∀ t ∈ Ioo (a - r) (a + r), strictSign b (d t) := by
  have hopen : IsOpen {t | strictSign b (d t)} := by
    cases b
    · exact isOpen_lt hd continuous_const
    · exact isOpen_lt continuous_const hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen a h
  refine ⟨r, hr, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The first point approached by negative values between a positive and a
negative value is a down-crossing when the zero set is finite. -/
private theorem down_between {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {l r : ℝ} (hlr : l < r)
    (hl : 0 < d l) (hr : d r < 0) : ∃ c ∈ Ioo l r, crossing d c true := by
  let S : Set ℝ := {t | t ∈ Icc l r ∧ d t < 0}
  have hS : S.Nonempty := ⟨r, ⟨hlr.le, le_rfl⟩, hr⟩
  have hB : BddBelow S := ⟨l, fun _ ht => ht.1.1⟩
  let c := sInf S
  have hc_lower {t : ℝ} (ht : t ∈ S) : c ≤ t := csInf_le hB ht
  have close (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ S, t < c + ε :=
    exists_lt_of_csInf_lt hS (by linarith)
  have hlc : l < c := by
    obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := true) hl
    have hc : l + ε ≤ c := le_csInf hS (fun t ht => by
      by_contra! hlt
      have hp : 0 < d t := hsign t ⟨by linarith [ht.1.1], hlt⟩
      exact hp.not_gt ht.2)
    linarith
  have hcr : c < r := by
    obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := false) hr
    let step := min ε (r - l) / 2
    have hm : 0 < min ε (r - l) := lt_min hε (sub_pos.mpr hlr)
    have hstep : 0 < step := half_pos hm
    have hstepε : step < ε := (half_lt_self hm).trans_le (min_le_left _ _)
    have hstepl : step < r - l := (half_lt_self hm).trans_le (min_le_right _ _)
    have ht : r - step ∈ S := ⟨⟨by linarith, by linarith⟩,
      hsign _ ⟨by linarith, by linarith⟩⟩
    exact (hc_lower ht).trans_lt (by linarith)
  have hz : d c = 0 := by
    rcases lt_trichotomy (d c) 0 with hn | hz | hp
    · obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := false) hn
      let step := min ε (c - l) / 2
      have hm : 0 < min ε (c - l) := lt_min hε (sub_pos.mpr hlc)
      have hstep : 0 < step := half_pos hm
      have hstepε : step < ε := (half_lt_self hm).trans_le (min_le_left _ _)
      have hstepl : step < c - l := (half_lt_self hm).trans_le (min_le_right _ _)
      have ht : c - step ∈ S := ⟨⟨by linarith, by linarith⟩,
        hsign _ ⟨by linarith, by linarith⟩⟩
      linarith [hc_lower ht]
    · exact hz
    · obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := true) hp
      obtain ⟨t, ht, hlt⟩ := close ε hε
      have hdt : 0 < d t := hsign t ⟨by linarith [hc_lower ht], hlt⟩
      exact (hdt.not_gt ht.2).elim
  obtain ⟨b, hb⟩ := side_sign_exists hd hfin (a := c) false
  obtain ⟨b', hb'⟩ := side_sign_exists hd hfin (a := c) true
  refine ⟨c, ⟨hlc, hcr⟩, hz, ?_, ?_⟩
  · cases b
    · obtain ⟨t, ht, hn⟩ := sample_left hb hlc
      have htS : t ∈ S := ⟨⟨ht.1.le, (ht.2.trans hcr).le⟩, hn⟩
      exact ((hc_lower htS).not_gt ht.2).elim
    · exact hb
  · cases b'
    · exact hb'
    · obtain ⟨ε, hε, hs⟩ := hb'
      obtain ⟨t, ht, hlt⟩ := close ε hε
      have hct : c < t := by
        apply lt_of_le_of_ne (hc_lower ht)
        rintro rfl
        exact ht.2.ne hz
      have hp := hs (t - c)
        ⟨sub_pos.mpr hct, (sub_lt_iff_lt_add).mpr (by linarith)⟩
      have hdc : 0 < d t := by simpa [ray, strictSign] using hp
      exact (hdc.not_gt ht.2).elim

private theorem crossing_between {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {l r : ℝ} (hlr : l < r) {b : Bool}
    (hl : strictSign b (d l)) (hr : strictSign (!b) (d r)) :
    ∃ c ∈ Ioo l r, crossing d c b := by
  cases b
  · have hfin' : {x | -d x = 0}.Finite := by simpa only [neg_eq_zero] using hfin
    obtain ⟨c, hc, h⟩ := down_between hd.neg hfin' hlr
      (neg_pos.mpr hl) (neg_neg_of_pos hr)
    exact ⟨c, hc, by simpa [crossing, sideSign, strictSign] using h⟩
  · exact down_between hd hfin hlr hl hr

private theorem strict_sign_ne_zero {b : Bool} {v : ℝ} (h : strictSign b v) :
    v ≠ 0 := by
  rintro rfl
  cases b <;> simp [strictSign] at h

/-- Between successive crossings the displacement has the sign on the right
of the first crossing, with equality allowed at any intervening zeros. -/
private theorem gap_sign {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {a c : ℝ} {b : Bool}
    (ha : sideSign d a true b) (ha0 : d a = 0) (hc0 : d c = 0)
    (hgap : ∀ t ∈ Ioo a c, ∀ u, ¬ crossing d t u) :
    ∀ t ∈ Icc a c, weakSign b (d t) := by
  intro t ht
  by_contra hn
  have hs := not_weak_iff.mp hn
  have hz := strict_sign_ne_zero hs
  have hat : a < t := lt_of_le_of_ne ht.1 (fun e => hz (e ▸ ha0))
  have htc : t < c := lt_of_le_of_ne ht.2 (fun e => hz (e.symm ▸ hc0))
  obtain ⟨v, hv, hvs⟩ := sample_right ha hat
  obtain ⟨z, hz', hcross⟩ := crossing_between hd hfin hv.2 hvs hs
  exact hgap z ⟨hv.1.trans hz'.1, hz'.2.trans htc⟩ b hcross

private theorem parity_succ (i : ℕ) :
    (!(decide (i % 2 = 1))) = decide ((i + 1) % 2 = 1) := by
  by_cases ho : i % 2 = 1
  · have he : (i + 1) % 2 ≠ 1 := by omega
    simp [ho, he]
  · have he : (i + 1) % 2 = 1 := by omega
    simp [ho, he]

private theorem parity_compl (i : ℕ) :
    (!(decide (i % 2 = 1))) = decide (i % 2 = 0) := by
  by_cases ho : i % 2 = 1
  · simp [ho]
  · have he : i % 2 = 0 := by omega
    simp [he]

private theorem ordered_crossings {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {t | d t = 0}.Finite) (hunit : ∀ t, d t = 0 → t ∈ Icc (0 : ℝ) 1)
    (hleft : ∀ t < 0, 0 < d t) (hright : ∀ t > 1, d t < 0) :
    ∃ (n : ℕ) (x : ℕ → ℝ),
      StrictMono x ∧ n % 2 = 1 ∧ n ≤ {t | d t = 0}.ncard ∧
      (∀ i, 1 ≤ i → i ≤ n → crossing d (x i) (decide (i % 2 = 1))) ∧
      (∀ t, (∃ b, crossing d t b) → ∃ i, 1 ≤ i ∧ i ≤ n ∧ x i = t) ∧
      (∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
        weakSign (decide (i % 2 = 0)) (d t)) ∧
      (∀ t ≤ x 1, 0 ≤ d t) ∧ (∀ t ≥ x n, d t ≤ 0) := by
  classical
  let C : Set ℝ := {t | ∃ b, crossing d t b}
  have hsub : C ⊆ {t | d t = 0} := by
    rintro t ⟨b, hb⟩
    exact hb.1
  have hC := hfin.subset hsub
  let n := hC.toFinset.card
  let e : Fin n ↪o ℝ := hC.toFinset.orderEmbOfFin rfl
  have hEn (j : Fin n) : e j ∈ C :=
    hC.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ j)
  have hEu (j : Fin n) : e j ∈ Icc (0 : ℝ) 1 := hunit _ (hsub (hEn j))
  obtain ⟨a, _, ha⟩ := down_between hd hfin (show (-1 : ℝ) < 2 by norm_num)
    (hleft _ (by norm_num)) (hright _ (by norm_num))
  have hn : 0 < n := Finset.card_pos.mpr ⟨a, hC.mem_toFinset.mpr ⟨true, ha⟩⟩
  let x (i : ℕ) : ℝ :=
    if hi : 1 ≤ i ∧ i ≤ n then
      e ⟨i - 1, by omega⟩
    else if i = 0 then -1 else (i : ℝ) + 1
  have at_rank (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      x i = e ⟨i - 1, by omega⟩ := dif_pos ⟨hi, hin⟩
  have xzero : x 0 = -1 := by simp [x]
  have beyond (i : ℕ) (hi : n < i) : x i = (i : ℝ) + 1 := by
    have hz : i ≠ 0 := by omega
    simp [x, hi.not_ge, hz]
  have x_unit (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : x i ∈ Icc (0 : ℝ) 1 := by
    rw [at_rank i hi hin]
    exact hEu _
  have xs : StrictMono x := by
    intro i j hij
    by_cases h0 : i = 0
    · subst i
      rw [xzero]
      by_cases hjn : j ≤ n
      · exact (show (-1 : ℝ) < 0 by norm_num).trans_le (x_unit j (by omega) hjn).1
      · rw [beyond j (by omega)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    · have h1 : 1 ≤ i := by omega
      by_cases hjn : j ≤ n
      · rw [at_rank i h1 (by omega), at_rank j (by omega) hjn]
        apply e.strictMono
        change i - 1 < j - 1
        omega
      · rw [beyond j (by omega)]
        by_cases hin : i ≤ n
        · have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          exact (x_unit i h1 hin).2.trans_lt (by linarith)
        · rw [beyond i (by omega)]
          have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
          exact add_lt_add_left hcast 1
  have at_cross (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ∃ b, crossing d (x i) b := by
    rw [at_rank i hi hin]
    exact hEn _
  have cover (t : ℝ) (ht : ∃ b, crossing d t b) : ∃ i, 1 ≤ i ∧ i ≤ n ∧ x i = t := by
    have ht' : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hC.mem_toFinset.mpr ht
    obtain ⟨i, hi⟩ := ht'
    have h₁ : 1 ≤ (i : ℕ) + 1 := by omega
    have h₂ : (i : ℕ) + 1 ≤ n := i.isLt
    refine ⟨(i : ℕ) + 1, h₁, h₂, ?_⟩
    rw [at_rank _ h₁ h₂]
    simpa using hi
  have no_gap (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
      ∀ t ∈ Ioo (x i) (x (i+1)), ∀ b, ¬ crossing d t b := by
    intro t ht b hcross
    obtain ⟨j, _, _, rfl⟩ := cover t ⟨b, hcross⟩
    have h₁ := xs.lt_iff_lt.mp ht.1
    have h₂ := xs.lt_iff_lt.mp ht.2
    omega
  have left_sign (t : ℝ) (ht : t ≤ x 1) : 0 ≤ d t := by
    by_contra! h
    have ht0 : 0 ≤ t := le_of_not_gt (fun h0 => (hleft t h0).not_gt h)
    obtain ⟨z, hz, hcross⟩ := down_between hd hfin (show -1 < t by linarith)
      (hleft _ (by norm_num)) h
    obtain ⟨i, hi, _, rfl⟩ := cover z ⟨true, hcross⟩
    exact (xs.monotone hi).not_gt (hz.2.trans_le ht)
  have right_sign (t : ℝ) (ht : x n ≤ t) : d t ≤ 0 := by
    by_contra! h
    have ht1 : t ≤ 1 := le_of_not_gt (fun h1 => (hright t h1).not_gt h)
    obtain ⟨z, hz, hcross⟩ := down_between hd hfin (show t < 2 by linarith)
      h (hright _ (by norm_num))
    obtain ⟨i, _, hin, rfl⟩ := cover z ⟨true, hcross⟩
    exact (xs.monotone hin).not_gt (ht.trans_lt hz.1)
  have first : crossing d (x 1) true := by
    obtain ⟨b, hb⟩ := at_cross 1 le_rfl hn
    cases b
    · obtain ⟨t, ht, hs⟩ := sample_left hb.2.1 (sub_lt_self (x 1) zero_lt_one)
      exact ((not_weak_iff (b := true)).mpr hs (left_sign t ht.2.le)).elim
    · exact hb
  have last : crossing d (x n) true := by
    obtain ⟨b, hb⟩ := at_cross n hn le_rfl
    cases b
    · obtain ⟨t, ht, hs⟩ := sample_right hb.2.2 (lt_add_of_pos_right (x n) zero_lt_one)
      exact ((not_weak_iff (b := false)).mpr hs (right_sign t ht.1.le)).elim
    · exact hb
  have next (i : ℕ) (hi : 1 ≤ i) (hin : i < n) {b : Bool} (hb : crossing d (x i) b) :
      crossing d (x (i + 1)) (!b) := by
    obtain ⟨b', hb'⟩ := at_cross (i+1) (by omega) hin
    have hs := gap_sign hd hfin hb.2.2 hb.1 hb'.1 (no_gap i hi hin)
    by_cases he : b' = !b
    · exact he ▸ hb'
    · have he' : b' = b := by cases b <;> cases b' <;> simp_all
      obtain ⟨t, ht, ht'⟩ := sample_left hb'.2.1 (xs (show i < i+1 by omega))
      rw [he'] at ht'
      have hnw : ¬ weakSign (!b) (d t) := not_weak_iff.mpr (by simpa using ht')
      exact (hnw (hs t ⟨ht.1.le, ht.2.le⟩)).elim
  have par (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (x i) (decide (i % 2 = 1)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i = 0
      · subst i
        exact first
      · rw [← parity_succ i]
        exact next i (by omega) (by omega) (ih (by omega) (by omega))
  have hodd : n % 2 = 1 := by
    have he := side_sign_unique (par n hn le_rfl).2.1 last.2.1
    exact of_decide_eq_true he
  have cap : n ≤ {t | d t = 0}.ncard := by
    change hC.toFinset.card ≤ _
    rw [← Set.ncard_eq_toFinset_card C hC]
    exact Set.ncard_le_ncard hsub hfin
  refine ⟨n, x, xs, hodd, cap, par, cover, ?_, left_sign, right_sign⟩
  intro i hi hin
  rw [← parity_compl i]
  have h := par i hi hin.le
  exact gap_sign hd hfin h.2.2 h.1 (par (i+1) (by omega) hin).1 (no_gap i hi hin)

private theorem mem_rank_list {i n : ℕ} : i ∈ List.range' 1 n ↔ i ∈ Icc 1 n := by
  simp only [List.mem_range', one_mul, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hi, hin⟩
    exact ⟨i - 1, by omega, by omega⟩

private theorem index_of_inverse {n : ℕ} {p : ℕ → ℕ} (inj : InjOn p (Icc 1 n))
    {i j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hp : p j = i) :
    ((List.range' 1 n).map p).idxOf i + 1 = j := by
  let w := (List.range' 1 n).map p
  have hnd : w.Nodup := List.Nodup.map_on
    (fun _ hu _ hv he => inj (mem_rank_list.mp hu) (mem_rank_list.mp hv) he)
    (List.nodup_range' _)
  have hl : j - 1 < w.length := by simpa [w] using (show j - 1 < n by omega)
  have hval : w[j - 1] = i := by
    simp only [w, List.getElem_map, List.getElem_range'_1]
    rw [show 1 + (j - 1) = j by omega, hp]
  have he : w.idxOf w[j - 1] = j - 1 := hnd.idxOf_getElem (j - 1) hl
  rw [hval] at he
  change w.idxOf i + 1 = j
  omega

end OMA.Mo200568Crossings

open Set OMA.Mo200568Crossings

theorem OMA.solution : OMA.R_mo_200568_R1.H1 := by
  classical
  intro f g cf cg mf mg comm hfin
  -- Projection onto the interval gives the outer displacement signs, including at endpoint crossings.
  let J := Icc (0 : ℝ) 1
  let project : ℝ → J := projIcc 0 1 zero_le_one
  let F (t : ℝ) := f (project t)
  let G (t : ℝ) := g (project t)
  have cF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp cf).comp continuous_projIcc
  have cG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp cg).comp continuous_projIcc
  have mF (t : ℝ) : F t ∈ J := mf (project t).property
  have mG (t : ℝ) : G t ∈ J := mg (project t).property
  have proj_eq {t : ℝ} (ht : t ∈ J) : (project t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have eqF {t : ℝ} (ht : t ∈ J) : F t = f t := congrArg f (proj_eq ht)
  have eqG {t : ℝ} (ht : t ∈ J) : G t = g t := congrArg g (proj_eq ht)
  have hcomm : G ∘ F = F ∘ G := by
    funext t
    change G (F t) = F (G t)
    rw [eqG (mF t), eqF (mG t)]
    exact (comm _ (project t).property).symm
  let d := disp (F ∘ G)
  have hd : Continuous d := (cF.comp cG).sub continuous_id
  have hdisp {t : ℝ} (ht : t ∈ J) : d t = f (g t) - t := by
    change F (G t) - t = f (g t) - t
    rw [eqF (mG t), eqG ht]
  have hunit (t : ℝ) (ht : d t = 0) : t ∈ J := by
    have he : F (G t) = t := sub_eq_zero.mp ht
    rw [← he]
    exact mF _
  have hZ : {t | d t = 0} = OMA.S_mo_200568.fixComp f g := by
    ext t
    change d t = 0 ↔ t ∈ J ∧ f (g t) = t
    constructor
    · intro hz
      have hu := hunit t hz
      exact ⟨hu, sub_eq_zero.mp ((hdisp hu).symm.trans hz)⟩
    · rintro ⟨hu, hz⟩
      exact (hdisp hu).trans (sub_eq_zero.mpr hz)
  have hfZ : {t | d t = 0}.Finite := hZ.symm ▸ hfin
  have hl (t : ℝ) (ht : t < 0) : 0 < d t := sub_pos.mpr (ht.trans_le (mF (G t)).1)
  have hr (t : ℝ) (ht : 1 < t) : d t < 0 := sub_neg.mpr ((mF (G t)).2.trans_lt ht)
  obtain ⟨n, x, xs, odd, cap, crosses, cover, signs, left, right⟩ :=
    ordered_crossings hd hfZ hunit hl hr
  have unit (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : x i ∈ J :=
    hunit _ (crosses i hi hin).1
  have fixed (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : F (G (x i)) = x i :=
    sub_eq_zero.mp (crosses i hi hin).1
  have fixed' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : G (F (x i)) = x i := by
    change (G ∘ F) (x i) = x i
    rw [hcomm]
    exact fixed i hi hin
  let rank (t : ℝ) : ℕ := if h : ∃ b, crossing d t b then (cover t h).choose else 0
  have rank_spec (t : ℝ) (ht : ∃ b, crossing d t b) :
      1 ≤ rank t ∧ rank t ≤ n ∧ x (rank t) = t := by
    rw [show rank t = (cover t ht).choose from dif_pos ht]
    exact (cover t ht).choose_spec
  let p (i : ℕ) := rank (F (x i))
  let q (i : ℕ) := rank (G (x i))
  have crossF (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (F (x i)) (decide (i % 2 = 1)) :=
    crossing_maps cF cG hcomm hfZ (crosses i hi hin)
  have crossG (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (G (x i)) (decide (i % 2 = 1)) := by
    have he : disp (G ∘ F) = d := congrArg disp hcomm
    have hz : {t | disp (G ∘ F) t = 0}.Finite := by rw [he]; exact hfZ
    have hc : crossing (disp (G ∘ F)) (x i) (decide (i % 2 = 1)) := by
      rw [he]
      exact crosses i hi hin
    rw [← he]
    exact crossing_maps cG cF hcomm.symm hz hc
  have pdata (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      1 ≤ p i ∧ p i ≤ n ∧ x (p i) = F (x i) :=
    rank_spec _ ⟨_, crossF i hi hin⟩
  have qdata (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      1 ≤ q i ∧ q i ≤ n ∧ x (q i) = G (x i) :=
    rank_spec _ ⟨_, crossG i hi hin⟩
  have inj : InjOn p (Icc 1 n) := by
    intro i hi j hj hp
    apply xs.injective
    rw [← fixed' i hi.1 hi.2, ← fixed' j hj.1 hj.2,
      ← (pdata i hi.1 hi.2).2.2, ← (pdata j hj.1 hj.2).2.2, hp]
  have inverse (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ((List.range' 1 n).map p).idxOf i + 1 = q i := by
    obtain ⟨hql, hqu, hqx⟩ := qdata i hi hin
    apply index_of_inverse inj hql hqu
    apply xs.injective
    rw [(pdata (q i) hql hqu).2.2, hqx, fixed i hi hin]
  have parity (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : p i % 2 = i % 2 := by
    obtain ⟨hpl, hpu, hpx⟩ := pdata i hi hin
    have h := crossF i hi hin
    rw [← hpx] at h
    have he := side_sign_unique h.2.1 (crosses (p i) hpl hpu).2.1
    by_cases ho : i % 2 = 1 <;> by_cases hp : p i % 2 = 1 <;>
      simp [ho, hp] at he <;> omega
  have between (i j : ℕ) (hi : 1 ≤ i) (hin : i < n) (hj : 1 ≤ j) (hjn : j ≤ n)
      (hlow : min (p i) (p (i+1)) < p j) (hhigh : p j < max (p i) (p (i+1))) :
      if i % 2 = 0 then i+1 < j else j < i := by
    have hf₁ := (pdata i hi hin.le).2.2
    have hf₂ := (pdata (i+1) (by omega) hin).2.2
    have hmem : x (p j) ∈ uIcc (F (x i)) (F (x (i+1))) := by
      rw [uIcc, ← hf₁, ← hf₂, ← xs.monotone.map_min, ← xs.monotone.map_max]
      exact ⟨(xs hlow).le, (xs hhigh).le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc cF.continuousOn hmem
    rw [uIcc_of_le (xs.monotone (by omega : i ≤ i+1))] at ht
    have htj : F (G t) = x j := by
      change (F ∘ G) t = x j
      rw [← hcomm]
      change G (F t) = x j
      rw [he, (pdata j hj hjn).2.2, fixed' j hj hjn]
    have hne : j ≠ i ∧ j ≠ i+1 := by
      rcases le_total (p i) (p (i+1)) with hh | hh
      · simp only [min_eq_left hh, max_eq_right hh] at hlow hhigh
        exact ⟨fun h => hlow.ne' (congrArg p h), fun h => hhigh.ne (congrArg p h)⟩
      · simp only [min_eq_right hh, max_eq_left hh] at hlow hhigh
        exact ⟨fun h => hhigh.ne (congrArg p h), fun h => hlow.ne' (congrArg p h)⟩
    have hs := signs i hi hin t ht
    change weakSign _ (F (G t) - t) at hs
    rw [htj] at hs
    by_cases hm : i % 2 = 0
    · rw [if_pos hm]
      have htx : t ≤ x j := sub_nonneg.mp (by simpa [weakSign, hm] using hs)
      have := xs.le_iff_le.mp (ht.1.trans htx)
      omega
    · rw [if_neg hm]
      have htx : x j ≤ t := sub_nonpos.mp (by simpa [weakSign, hm] using hs)
      have := xs.le_iff_le.mp (htx.trans ht.2)
      omega
  let m := n / 2
  have hn : 2 * m + 1 = n := by dsimp [m]; omega
  refine ⟨m, x, p, ?_⟩
  dsimp only
  rw [hn]
  refine ⟨xs, hZ ▸ cap, inj, ?_, ?_, ?_, ?_, between⟩
  · intro i hi hin
    have hu := unit i hi hin
    obtain ⟨hpl, hpu, hpx⟩ := pdata i hi hin
    refine ⟨hu, hpl, hpu, parity i hi hin, (eqF hu).symm.trans hpx.symm, ?_, ?_⟩
    · rw [inverse i hi hin]
      exact (eqG hu).symm.trans (qdata i hi hin).2.2.symm
    · exact sub_eq_zero.mp ((hdisp hu).symm.trans (crosses i hi hin).1)
  · intro i hi hin t ht
    have hu : t ∈ J := ⟨(unit i hi hin.le).1.trans ht.1,
      ht.2.trans (unit (i+1) (by omega) hin).2⟩
    have hs := signs i hi hin t ht
    rw [hdisp hu] at hs
    by_cases he : i % 2 = 0
    · exact if_pos he ▸ sub_nonneg.mp (by simpa [weakSign, he] using hs)
    · exact if_neg he ▸ sub_nonpos.mp (by simpa [weakSign, he] using hs)
  · intro t ht
    have hu : t ∈ J := ⟨ht.1, ht.2.trans (unit 1 le_rfl (by omega)).2⟩
    exact sub_nonneg.mp ((hdisp hu) ▸ left t ht.2)
  · intro t ht
    have hu : t ∈ J := ⟨(unit n (by omega) le_rfl).1.trans ht.1, ht.2⟩
    exact sub_nonpos.mp ((hdisp hu) ▸ right t ht.1)
