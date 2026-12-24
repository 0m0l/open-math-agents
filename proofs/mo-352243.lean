import OMAStatements.S_mo_352243
import Mathlib

-- Problem: mo-352243
-- Upstream: https://mathoverflow.net/questions/352243
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set OMA.S_mo_352243
namespace OMA.Aux_mo_352243

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma vertex (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) :
    (fun j => if i = j then (1 : ℝ) else 0) ∈ simplexOn s := by
  refine ⟨⟨fun j => by dsimp; split <;> norm_num, by simp⟩, fun j hj => ?_⟩
  exact if_neg (by rintro rfl; contradiction)

lemma atVertex (v : Fin m → E) (i : Fin m) :
    interpolate v (fun j => if i = j then 1 else 0) = v i := by
  simp [interpolate, ite_smul]

lemma interpCont (v : Fin m → E) : Continuous (interpolate v) := by
  unfold interpolate
  fun_prop

lemma inside (v : Fin m → E) {s : Finset (Fin m)} {x : Fin m → ℝ}
    (hx : x ∈ simplexOn s) {B : Set E} (hc : Convex ℝ B)
    (hv : ∀ i ∈ s, v i ∈ B) : interpolate v x ∈ B := by
  unfold interpolate
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun i _ hi => by rw [hx.2 i hi, zero_smul])]
  apply hc.sum_mem (fun i _ => hx.1.1 i) _ hv
  rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx.2 i hi)]
  exact hx.1.2

lemma hull (v : Fin m → E) (s : Finset (Fin m)) :
    interpolate v '' simplexOn s = convexHull ℝ (v '' (s : Set (Fin m))) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx =>
    inside v hx (convex_convexHull ℝ _) fun i hi =>
      subset_convexHull ℝ _ ⟨i, hi, rfl⟩) (convexHull_min ?_ ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, vertex s i hi, atVertex v i⟩
  · have hc : Convex ℝ (simplexOn s) := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
      simp [hx.2 i hi, hy.2 i hi]
    apply hc.is_linear_image
    constructor
    · intro x y
      simp [interpolate, add_smul, Finset.sum_add_distrib]
    · intro a x
      simp [interpolate, Finset.smul_sum, mul_smul]

open Real

noncomputable def wave (t : unitInterval) : ℝ :=
  t.val * sin (π * (1 / (2 * t.val)))

lemma bound (t : unitInterval) : |wave t| ≤ t.val := by
  rw [wave, abs_mul, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right t.property.1 (abs_sin_le_one _)

noncomputable def path : C(unitInterval, ℝ × ℝ) where
  toFun t := (wave t, t.val * wave t)
  continuous_toFun := by
    have hc : Continuous wave := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      by_cases ht : t.val = 0
      · apply Metric.continuousAt_iff.mpr
        intro ε hε
        refine ⟨ε, hε, fun x hx => ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, ht, sub_zero, abs_of_nonneg x.property.1] at hx
        rw [Real.dist_eq, show wave t = 0 by simp [wave, ht], sub_zero]
        exact (bound x).trans_lt hx
      · unfold wave
        fun_prop (disch := positivity)
    exact hc.prodMk (continuous_subtype_val.mul hc)

lemma origin : path 0 = (0,0) := by
  change (wave 0, (0 : unitInterval).val * wave 0) = _
  simp [wave]

noncomputable def ratio (z : ℝ × ℝ) : ℝ := z.1 / (2 * z.2)

lemma valid (z : range path) (hz : z.val ≠ (0,0)) :
    z.val.2 ≠ 0 ∧ ∀ n : ℕ, ratio z.val ≠ n := by
  rcases z with ⟨_, t, rfl⟩
  change (wave t, t.val * wave t) ≠ (0,0) at hz
  have hw : wave t ≠ 0 := fun h => hz (by simp [h])
  have ht : t.val ≠ 0 := fun h => hw (by simp [wave, h])
  refine ⟨mul_ne_zero ht hw, fun n hn => hw ?_⟩
  change wave t / (2 * (t.val * wave t)) = n at hn
  have he : 1 / (2 * t.val) = (n : ℝ) := by
    rw [← hn]
    field_simp
  rw [wave, he, mul_comm π, sin_nat_mul_pi, mul_zero]

lemma samples (n : ℕ) : ∃ z : range path, z.val ≠ (0,0) ∧ ratio z.val = n + 1/2 := by
  let t : unitInterval := ⟨1 / (2 * (n : ℝ) + 1), by
    constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht : 0 < t.val := by dsimp [t]; positivity
  have he : 1 / (2 * t.val) = n + 1/2 := by
    dsimp [t]
    field_simp
  have hw : wave t ≠ 0 := by
    rw [wave, he, show π * (n + 1/2 : ℝ) = π / 2 + n * π by ring,
      sin_add_nat_mul_pi, sin_pi_div_two]
    exact mul_ne_zero ht.ne' (by simp)
  refine ⟨⟨path t, t, rfl⟩, fun h => hw (congrArg Prod.fst h), ?_⟩
  change wave t / (2 * (t.val * wave t)) = _
  rw [← he]
  field_simp

lemma separated {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (g : X → range path) (hg : Continuous g) (ho : ∀ x, (g x).val ≠ (0,0))
    (x y : X) {i j : ℕ} (hij : i < j)
    (hx : ratio (g x).val = i + 1/2) (hy : ratio (g y).val = j + 1/2) : False := by
  have hc : Continuous (fun a => ratio (g a).val) :=
    hg.subtype_val.fst.div (continuous_const.mul hg.subtype_val.snd)
      (fun a => mul_ne_zero (by norm_num) (valid _ (ho a)).1)
  have h : (j : ℝ) ∈ Icc (ratio (g x).val) (ratio (g y).val) := by
    rw [hx, hy]
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    constructor <;> linarith
  obtain ⟨a, _, ha⟩ := isPreconnected_univ.intermediate_value
    (mem_univ x) (mem_univ y) hc.continuousOn h
  exact (valid _ (ho a)).2 j ha

lemma impossible : ¬ IsFinitePolyhedron (range path) := by
  rintro ⟨k, K, hf, ⟨e⟩⟩
  let o : range path := ⟨(0,0), 0, origin⟩
  let := hf.fintype
  let piece := fun c : K.faces × Fin k × Bool =>
    convexHull ℝ (c.1.val : Set (Fin k → ℝ)) ∩
      (if c.2.2 then {x | x c.2.1 < (e o).val c.2.1}
       else {x | (e o).val c.2.1 < x c.2.1})
  choose z hz hr using samples
  have cover (n : ℕ) : ∃ c, (e (z n)).val ∈ piece c := by
    obtain ⟨s, hs, h⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (e (z n)).property
    have hn : ∃ i, (e (z n)).val i ≠ (e o).val i := by
      by_contra! hEq
      exact hz n (congrArg Subtype.val (e.injective (Subtype.ext (funext hEq))))
    obtain ⟨i, hi⟩ := hn
    rcases lt_or_gt_of_ne hi with hl | hl
    · exact ⟨(⟨s,hs⟩,i,true), h, hl⟩
    · exact ⟨(⟨s,hs⟩,i,false), h, hl⟩
  choose c hc using cover
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite c
  have cv : Convex ℝ (piece (c i)) := by
    apply (convex_convexHull ℝ _).inter
    have hl : IsLinearMap ℝ (fun x : Fin k → ℝ => x (c i).2.1) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    split
    · exact convex_halfSpace_lt hl _
    · exact convex_halfSpace_gt hl _
  let := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  let inc : piece (c i) → K.space := fun p =>
    ⟨p.val, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_, (c i).1.property, p.property.1⟩⟩
  let g := e.symm ∘ inc
  have hg : Continuous g := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have ho (p : piece (c i)) : (g p).val ≠ (0,0) := by
    intro hp
    have heq : inc p = e o := e.symm.injective (by rw [e.symm_apply_apply]; exact Subtype.ext hp)
    have hval : p.val = (e o).val := congrArg Subtype.val heq
    have hp' := p.property.2
    rw [hval] at hp'
    split at hp' <;> simp at hp'
  let a : piece (c i) := ⟨_, hc i⟩
  let b : piece (c i) := ⟨(e (z j)).val, he.symm ▸ hc j⟩
  have ha : ratio (g a).val = i + 1/2 := by
    change ratio (e.symm (e (z i))).val = _
    rw [e.symm_apply_apply, hr]
  have hb : ratio (g b).val = j + 1/2 := by
    change ratio (e.symm (e (z j))).val = _
    rw [e.symm_apply_apply, hr]
  rcases lt_or_gt_of_ne hne with h | h
  · exact separated g hg ho a b h ha hb
  · exact separated g hg ho b a h hb ha

end OMA.Aux_mo_352243

open OMA.Aux_mo_352243

theorem OMA.solution : type_of% @OMA.S_mo_352243.main := by
  constructor
  · intro E _ _ d D f U ε hD hU hε hf hu
    obtain ⟨r, hr, hsub⟩ := (hD.image_of_continuousOn hf).exists_thickening_subset_open
      hU hu.image_subset
    have hpos := lt_min hε hr
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hD.uniformContinuousOn_of_continuous hf) _ hpos
    refine ⟨δ, hδ, ?_⟩
    intro m v F S hmap hmesh
    refine ⟨interpCont _, ?_, ?_, ?_, ?_⟩
    · simp only [S, image_iUnion, hull]
    · have hcont : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (interpolate v p.2))
          (Icc (0 : ℝ) 1 ×ˢ S) :=
        hf.comp ((interpCont v).comp continuous_snd).continuousOn (fun _ hp => hmap hp.2)
      exact ((continuous_const.sub continuous_fst).continuousOn.smul hcont).add
        (continuous_fst.continuousOn.smul ((interpCont (f ∘ v)).comp continuous_snd).continuousOn)
    · intro p hp
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hp.2
      have hd := hmap hp.2
      have hb : interpolate (f ∘ v) p.2 ∈ Metric.ball (f (interpolate v p.2)) (min ε r) := by
        apply inside _ hx (convex_ball _ _)
        intro i hi
        have hv := hmap (mem_iUnion₂.mpr ⟨s, hs, vertex s i hi⟩)
        rw [atVertex] at hv
        exact hclose _ hv _ hd (hmesh s hs _ hx i hi)
      have ht : deform f v p ∈ Metric.ball (f (interpolate v p.2)) (min ε r) :=
        convex_ball _ _ (Metric.mem_ball_self hpos) hb (sub_nonneg.mpr hp.1.2) hp.1.1
          (sub_add_cancel _ _)
      obtain ⟨he, hsmall⟩ := lt_min_iff.mp (Metric.mem_ball.mp ht)
      exact ⟨he, hsub (Metric.mem_thickening_iff.mpr ⟨_, ⟨_, hd, rfl⟩, hsmall⟩)⟩
    · intro x hx t
      simp only [deform, ← hx, ← add_smul, sub_add_cancel, one_smul]
  · refine ⟨path, ?_, ?_, impossible⟩
    · rw [origin]
      intro h
      have he := congrArg Prod.fst h
      change (0 : ℝ) = wave 1 at he
      norm_num [wave, ← div_eq_mul_one_div, Real.sin_pi_div_two] at he
    · rintro _ ⟨t, rfl⟩
      left
      rw [origin, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      change dist (wave t) 0 < 2 ∧ dist (t.val * wave t) 0 < 2
      simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg t.property.1]
      have h := (bound t).trans t.property.2
      exact ⟨by linarith, (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt
        (by linarith)⟩
