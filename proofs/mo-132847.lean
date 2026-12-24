import OMAStatements.S_mo_132847
import Mathlib

namespace OMA_H_C

open OMA.S_mo_132847 Set Filter Topology MeasureTheory
open scoped ContDiff

lemma nearSign {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : f t ≠ 0) :
    ∀ᶠ r in 𝓝 t, f r ≠ 0 ∧ (0 < f r ↔ 0 < f t) := by
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [hf.continuousAt.eventually_lt (continuousAt_const (y := (0:ℝ))) h] with r hr
    exact ⟨ne_of_lt hr, iff_of_false (not_lt_of_ge hr.le) (not_lt_of_ge h.le)⟩
  · filter_upwards [(continuousAt_const (y := (0:ℝ))).eventually_lt hf.continuousAt h] with r hr
    exact ⟨ne_of_gt hr, iff_of_true hr h⟩

lemma mulSign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with j | j
  · simp [not_lt_of_ge h.le, not_lt_of_ge j.le, mul_pos_of_neg_of_neg h j]
  · simp [not_lt_of_ge h.le, j, not_lt_of_ge (mul_neg_of_neg_of_pos h j).le]
  · simp [h, not_lt_of_ge j.le, not_lt_of_ge (mul_neg_of_pos_of_neg h j).le]
  · simp [h, j, mul_pos h j]

lemma gapOfSign (K : Knot) (s : ℝ) (hs : s ≠ 0)
    (h : ∀ t, K.u t = 0 → 0 < s * K.v t) : Gap K := by
  let N : Set (ℝ × ℝ) := {q | K.u q.2 + q.1 * K.v q.2 ≠ 0 ∨ 0 < s * K.v q.2}
  have hn : IsOpen N := by
    exact (isOpen_ne_fun ((K.su.continuous.comp continuous_snd).add
      (continuous_fst.mul (K.sv.continuous.comp continuous_snd))) continuous_const).union
      (isOpen_lt continuous_const (continuous_const.mul (K.sv.continuous.comp continuous_snd)))
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ N := by
    rintro ⟨b,t⟩ ⟨hb, ht⟩
    have e : b = 0 := hb
    subst b
    change K.u t + 0 * K.v t ≠ 0 ∨ 0 < s * K.v t
    by_cases e : K.u t = 0
    · exact Or.inr (h t e)
    · exact Or.inl (by simpa using e)
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hn hsub
  obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp hU 0 (h0 (by simp))
  refine ⟨s,-ε,ε,hs,by linarith,?_⟩
  intro b hb t ht
  have hper : Function.Periodic (fun r => (K.u r, K.v r)) 1 :=
    fun r => Prod.ext (K.pu r) (K.pv r)
  obtain ⟨r,hr,heu⟩ := hper.exists_mem_Ico₀ (by norm_num) t
  have hbu : b ∈ U := hε (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hb)
  have hh := hUV (show (b,r) ∈ U ×ˢ V from ⟨hbu, hV ⟨hr.1, hr.2.le⟩⟩)
  change K.u r + b * K.v r ≠ 0 ∨ 0 < s * K.v r at hh
  have eu := congrArg Prod.fst heu
  have ev := congrArg Prod.snd heu
  change K.u t = K.u r at eu
  change K.v t = K.v r at ev
  rw [← eu, ← ev] at hh
  exact hh.resolve_left (fun hn => hn ht)

lemma binaryGap (K : Knot) (h : Binary K) : Gap K := by
  classical
  rcases h with ⟨p, ⟨_, hreg, hcusp⟩, hp, hz⟩
  let g : ℝ → Prop := fun t => if K.u t = 0 then 0 < K.v t else (0 < K.u t ↔ p t = 1)
  have hg : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 (by
    intro t
    by_cases ht : K.u t = 0
    · have hv := K.regular t ht
      filter_upwards [nearSign K.sv.continuous hv, hcusp t ht] with r hr hc
      by_cases hru : K.u r = 0
      · simp only [g, ht, hru, if_true]
        exact propext hr.2
      · have e := hc hru
        rw [hz t ht, zero_add] at e
        have ep : p r = 1 ↔ 0 < K.u r * K.v t := by rw [e]; split <;> simp_all
        simp only [g, ht, hru, if_true, if_false]
        rw [ep, mulSign hru hv]
        exact propext (by by_cases hq : 0 < K.u r <;> simp [hq])
    · filter_upwards [nearSign K.su.continuous ht, hreg t ht] with r hr hp'
      simp only [g, ht, hr.1, if_false, hp', hr.2])
  have hg0 : ∀ t, g t = g 0 := fun t => hg.apply_eq_of_preconnectedSpace t 0
  by_cases h0 : g 0
  · refine gapOfSign K 1 one_ne_zero fun t ht => ?_
    have hgt : g t := (hg0 t).mpr h0
    simpa [g, ht] using hgt
  · refine gapOfSign K (-1) (by norm_num) fun t ht => ?_
    have hgt : ¬ 0 < K.v t := by simpa [g, ht] using (fun hgt : g t => h0 ((hg0 t).mp hgt))
    have hn : K.v t < 0 := lt_of_le_of_ne (le_of_not_gt hgt) (K.regular t ht)
    simpa using neg_pos.mpr hn

noncomputable def shear (K : Knot) (b : ℝ) : Knot where
  x t := K.x t + b * K.y t
  y := K.y
  z t := K.z t + (b / 2) * (K.y t * K.y t)
  u t := K.u t + b * K.v t
  v := K.v
  sx := K.sx.add (contDiff_const.mul K.sy)
  sy := K.sy
  sz := K.sz.add (contDiff_const.mul (K.sy.mul K.sy))
  su := K.su.add (contDiff_const.mul K.sv)
  sv := K.sv
  px t := by simp only [K.px t, K.py t]
  py := K.py
  pz t := by simp only [K.pz t, K.py t]
  pu t := by simp only [K.pu t, K.pv t]
  pv := K.pv
  dx t := (K.dx t).add ((K.dy t).const_mul b)
  dy := K.dy
  contact t := by
    have e : K.y t * (K.u t + b * K.v t) =
        K.y t * K.u t + (b / 2) * (K.v t * K.y t + K.y t * K.v t) := by ring
    rw [e]
    exact (K.contact t).add (((K.dy t).mul (K.dy t)).const_mul (b / 2))
  regular t h hv := K.regular t (by simpa [hv] using h) hv
  embedded a c hx hy hz := K.embedded a c (by rwa [hy, add_left_inj] at hx) hy
    (by rwa [hy, add_left_inj] at hz)

lemma shearStep (K : Knot) (b : ℝ) : Step K (shear K b) := by
  refine ⟨fun r => shear K (r * b), ?_, by simp, ?_⟩
  · simp only [zero_mul]
    cases K
    simp [shear]
  · intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ((K.sx.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul
        (K.sy.comp contDiff_snd))).contDiffOn
    · exact (K.sy.comp contDiff_snd).contDiffOn
    · exact ((K.sz.comp contDiff_snd).add
        (((contDiff_fst.mul contDiff_const).div_const 2).mul
          ((K.sy.comp contDiff_snd).mul (K.sy.comp contDiff_snd)))).contDiffOn

lemma ordinaryShear (K : Knot) {a d : ℝ} (had : a < d) :
    ∃ b ∈ Ioo a d, Ordinary (shear K b) := by
  classical
  let f : ℝ → ℝ := fun t => -K.u t / K.v t
  let S : Set ℝ := {t | HasDerivAt f 0 t}
  have hm : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro t ht
      have hh : HasDerivAt f 0 t := ht
      simpa using hh.hasFDerivAt.hasFDerivWithinAt (s := S)
    · simp
  have hex : ∃ b ∈ Ioo a d, b ∉ f '' S := by
    by_contra! h
    have hh : volume (Ioo a d) ≤ volume (f '' S) := measure_mono (show Ioo a d ⊆ f '' S from h)
    rw [hm, Real.volume_Ioo] at hh
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr had))) hh
  obtain ⟨b,hb,hbs⟩ := hex
  refine ⟨b,hb,?_⟩
  intro t ht hd
  change K.u t + b * K.v t = 0 at ht
  have hv : K.v t ≠ 0 := fun e => K.regular t (by simpa [e] using ht) e
  have huD := (K.su.differentiable (by simp) t).hasDerivAt
  have hvD := (K.sv.differentiable (by simp) t).hasDerivAt
  have hd' := (huD.add (hvD.const_mul b)).deriv
  change deriv (fun r => K.u r + b * K.v r) t = 0 at hd
  change deriv (fun r => K.u r + b * K.v r) t = _ at hd'
  rw [hd] at hd'
  have hfb : f t = b := (div_eq_iff hv).2 (by linarith)
  apply hbs
  refine ⟨t, ?_, hfb⟩
  change HasDerivAt f 0 t
  have e : K.u t = -b * K.v t := by linarith
  have eqn : ((-deriv K.u t) * K.v t - (-K.u t) * deriv K.v t) / K.v t ^ 2 = 0 := by
    apply (div_eq_zero_iff).2
    left
    rw [e]
    linear_combination K.v t * hd'
  rw [← eqn]
  exact huD.neg.div hvD hv

lemma signBinary (K : Knot) (s : ℝ) (hs : s ≠ 0)
    (h : ∀ t, K.u t = 0 → 0 < s * K.v t) : Binary K := by
  classical
  let p : ℝ → ℤ := fun t => if 0 < K.u t * s then 1 else 0
  have hz : ∀ t, K.u t = 0 → p t = 0 := by
    intro t ht
    simp [p, ht]
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_, hz⟩
  · intro t
    simp only [p, K.pu t]
  · intro t ht
    filter_upwards [nearSign K.su.continuous ht] with r hr
    simp only [p, mulSign hr.1 hs, mulSign ht hs, hr.2]
  · intro t ht
    have hvt := h t ht
    have hv := K.regular t ht
    have hh := (mulSign hs hv).mp hvt
    apply Filter.Eventually.of_forall
    intro r hr
    simp only [hz t ht, zero_add, p, mulSign hr hs, mulSign hr hv, hh]
  · intro t
    unfold p
    split <;> simp

end OMA_H_C

open OMA.S_mo_132847 OMA_H_C in
theorem OMA.solution : type_of% @OMA.S_mo_132847.main := by
  intro K
  constructor
  · rintro ⟨_, L, hKL, _, hB⟩
    exact ⟨L, hKL, binaryGap L hB⟩
  · rintro ⟨M, hKM, s, a, d, hs, had, h⟩
    obtain ⟨b,hb,ho⟩ := ordinaryShear M had
    have hi : Isotopic K (shear M b) := Relation.EqvGen.trans _ _ _ hKM
      (Relation.EqvGen.rel _ _ (shearStep M b))
    have hB := signBinary (shear M b) s hs (h b hb)
    refine ⟨?_, shear M b, hi, ho, hB⟩
    obtain ⟨p,hp,_,_⟩ := hB
    exact ⟨shear M b, hi, ho, p, hp⟩
