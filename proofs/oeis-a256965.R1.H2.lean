import OMAReductions.R_oeis_a256965_R1

/- Classical Steiner tree on three corners, together with the half diagonal
   from the center to the fourth. The fence problem is credited to Sudharsan
   Rajendiran in the statement. The reduction is by green1052. -/
open MeasureTheory Set OMA.S_oeis_a256965

namespace Fence224

def pt (x y : ℝ) : P := WithLp.toLp 2 ![x,y]

@[simp] lemma fst (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma snd (x y : ℝ) : pt x y 1 = y := rfl

def arm (t a b : ℝ) := segment ℝ (pt t t) (pt a b)

def fence (t : ℝ) := ((arm t 0 0 ∪ arm t 1 0) ∪ arm t 0 1) ∪ arm (1/2) 1 1

lemma mix {a b c s : ℝ} (ha : a < c) (hb : b < c) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1-s)*a+s*b < c := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    simpa using ha
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.le),
      mul_pos h (sub_pos.mpr hb)]

lemma corners {a b c s t : ℝ} (h0 : 0 < c) (ha : a < c) (hb : b < c) (hd : a+b < c)
    (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) : s*a+t*b < c := by
  have h := mix (mix h0 ha hs.1 hs.2) (mix hb hd hs.1 hs.2) ht.1 ht.2
  convert h using 1
  ring

lemma side {x y : P} {f : P →ₗ[ℝ] ℝ} {c : ℝ}
    (h : ∀ z ∈ segment ℝ x y, f z ≠ c) (hx : f x < c) : f y < c := by
  by_contra! hy
  have hm : c ∈ segment ℝ (f x) (f y) := by
    rw [segment_eq_Icc (hx.le.trans hy)]
    exact ⟨hx.le, hy⟩
  obtain ⟨a,b,ha,hb,hab,he⟩ := hm
  apply h _ ⟨a,b,ha,hb,hab,rfl⟩
  rw [map_add, map_smul, map_smul]
  exact he

lemma cover (t : ℝ) : IsFence (fence t) := by
  intro L hL hm
  obtain ⟨x,hx,hs⟩ := hm
  have hdim : Module.finrank ℝ (P ⧸ L.direction) = Module.finrank ℝ ℝ := by
    have h := L.direction.finrank_quotient_add_finrank
    rw [hL, show Module.finrank ℝ P = 2 from finrank_euclideanSpace_fin] at h
    rw [Module.finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  let f := e.toLinearMap.comp L.direction.mkQ
  by_contra hn
  have avoid : ∀ z ∈ fence t, f z ≠ f x := by
    intro z hz he
    apply hn
    refine ⟨z,?_,hz⟩
    apply (AffineSubspace.vsub_right_mem_direction_iff_mem (s := L) hx z).mp
    exact (Submodule.Quotient.eq L.direction).mp (e.injective he)
  have bad (g : P →ₗ[ℝ] ℝ) (hg : ∀ z ∈ fence t, g z ≠ g x)
      (hy : g (pt t t) < g x) : False := by
    have h0 := side (y := pt 0 0) (fun z hz => hg z (.inl (.inl (.inl hz)))) hy
    have h1 := side (y := pt 1 0) (fun z hz => hg z (.inl (.inl (.inr hz)))) hy
    have h2 := side (y := pt 0 1) (fun z hz => hg z (.inl (.inr hz))) hy
    have hd : pt 1 1 = pt 1 0 + pt 0 1 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    have hc : pt (1/2) (1/2) = (1/2:ℝ) • pt 1 1 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    have h3 : g (pt (1/2) (1/2)) < g x := by
      rw [hc,hd,map_smul,map_add,smul_eq_mul]
      linarith
    have h4 := side (y := pt 1 1) (fun z hz => hg z (.inr hz)) h3
    rw [hd,map_add] at h4
    rw [show pt 0 0 = 0 by apply PiLp.ext; intro i; fin_cases i <;> simp, map_zero] at h0
    have hx' : x = x 0 • pt 1 0 + x 1 • pt 0 1 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    have h5 := congrArg g hx'
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h5
    exact (corners h0 h1 h2 h4 (hs 0) (hs 1)).ne h5.symm
  rcases lt_or_gt_of_ne (avoid (pt t t) (.inl (.inl (.inl (left_mem_segment ℝ _ _))))) with h|h
  · exact bad f avoid h
  · exact bad (-f) (fun z hz => fun he => avoid z hz (neg_injective he)) (neg_lt_neg h)

lemma addArm (E : Set P) (t a b : ℝ)
    (h : ∀ z ∈ E, z ∈ arm t a b → z = pt t t) :
    μH[1] (E ∪ arm t a b) = μH[1] E + μH[1] (arm t a b) := by
  have hc : IsCompact (arm t a b) := by
    rw [arm, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  apply measure_union₀ hc.measurableSet.nullMeasurableSet
  let _ := Measure.nullSingletonClass_hausdorff P (d := 1) (by norm_num)
  exact measure_mono_null (t := {pt t t}) (fun z hz => h z hz.1 hz.2) (measure_singleton _)

lemma coord {t a b : ℝ} {z : P} (h : z ∈ arm t a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z 0 = (1-s)*t+s*a ∧ z 1 = (1-s)*t+s*b := by
  rw [arm,segment_eq_image] at h
  obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := h
  exact ⟨s,hs,hs',by simp,by simp⟩

lemma same {z : P} {t : ℝ} (h : z 0 = t) (k : z 1 = t) : z = pt t t := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h
  · exact k

lemma length (t : ℝ) (ht : t ≤ 1/2) :
    μH[1] (fence t) = μH[1] (arm t 0 0) + μH[1] (arm t 1 0) +
      μH[1] (arm t 0 1) + μH[1] (arm (1/2) 1 1) := by
  unfold fence
  have h1 : ∀ z ∈ arm t 0 0, z ∈ arm t 1 0 → z = pt t t := by
    intro z hz hw
    obtain ⟨s,hs,hs',hs0,hs1⟩ := coord hw
    obtain ⟨u,hu,hu',hu0,hu1⟩ := coord hz
    have he : s = 0 := by linarith
    rw [he] at hs0 hs1
    exact same (by simpa using hs0) (by simpa using hs1)
  have h2 : ∀ z ∈ arm t 0 0 ∪ arm t 1 0, z ∈ arm t 0 1 → z = pt t t := by
    intro z hz hw
    obtain ⟨s,hs,hs',hs0,hs1⟩ := coord hw
    have he : s = 0 := by
      rcases hz with hz|hz <;> obtain ⟨u,hu,hu',hu0,hu1⟩ := coord hz <;> linarith
    rw [he] at hs0 hs1
    exact same (by simpa using hs0) (by simpa using hs1)
  have h3 : ∀ z ∈ (arm t 0 0 ∪ arm t 1 0) ∪ arm t 0 1,
      z ∈ arm (1/2) 1 1 → z = pt (1/2) (1/2) := by
    intro z hz hw
    obtain ⟨s,hs,hs',hs0,hs1⟩ := coord hw
    have he : s = 0 := by
      rcases hz with (hz|hz)|hz <;> obtain ⟨u,hu,hu',hu0,hu1⟩ := coord hz <;>
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu')]
    rw [he] at hs0 hs1
    exact same (by simpa using hs0) (by simpa using hs1)
  rw [addArm _ _ _ _ h3,addArm _ _ _ _ h2,addArm _ _ _ _ h1]

lemma distance (t a b : ℝ) : μH[1] (arm t a b) =
    ENNReal.ofReal (Real.sqrt ((t-a)^2+(t-b)^2)) := by
  rw [arm, hausdorffMeasure_segment, edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma total (r s t : ℝ) (hr : r = Real.sqrt 2) (hs : s = Real.sqrt 3)
    (ht : t = (3-s)/6) :
    μH[1] (fence t) = ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3/2)) := by
  have hr' : 0 ≤ r := hr.symm ▸ Real.sqrt_nonneg 2
  have hs' : 0 ≤ s := hs.symm ▸ Real.sqrt_nonneg 3
  have hr2 : r^2 = 2 := by rw [hr,Real.sq_sqrt (by norm_num)]
  have hs2 : s^2 = 3 := by rw [hs,Real.sq_sqrt (by norm_num)]
  have ht0 : 0 ≤ t := by nlinarith
  have ht' : t ≤ 1/2 := by linarith
  rw [length t ht',distance,distance,distance,distance]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have one : Real.sqrt ((t-0)^2+(t-0)^2) = r*t := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    linear_combination -t^2 * hr2
  have two : Real.sqrt ((t-1)^2+(t-0)^2) = r*s/3 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [ht]
    linear_combination -s^2/9 * hr2 - hs2/6
  have last : Real.sqrt (((1:ℝ)/2-1)^2+(1/2-1)^2) = r/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    linear_combination -hr2/4
  have cross : Real.sqrt (3/2) = r*s/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).mpr
    linear_combination -s^2/4 * hr2 - hs2/2
  rw [one, two, add_comm ((t-0)^2) ((t-1)^2), two, last, cross, ← hr, ht]
  ring_nf

end Fence224

theorem OMA.solution : OMA.R_oeis_a256965_R1.H2 := by
  exact ⟨_, Fence224.cover _, Fence224.total _ _ _ rfl rfl rfl⟩
