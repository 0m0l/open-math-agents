import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2
import Mathlib

/-!
# Critical finite sets in dimension four

This strengthens the finite critical graph reduction in PR 329159 for the
middle range 0.308 d² ≤ R² < 0.381 d² isolated by @zxcipo753 in R2.
We use Helly's theorem for the five-point witness and Jung's contact-point
argument
for the minimum enclosing ball. All estimates below use diameter scale d.

* If the minimum ball of the graph and witness has squared radius at least
  0.37867975 d², five reflected facet cones give a coloring with squared
  distances at most 0.999999 d² within each color.
* A near-regular tetrahedron or a near-equilateral triangle supported
  close to a hyperplane also gives a uniform five-coloring.
* H1 concerns the remaining configurations with 0.31 d² < R² < 0.37867975 d².
  It includes separation, contact weights, criticality, a directional
  condition and a prohibition on pentagons in common neighborhoods.
* H2 concerns points in a ball of squared radius 0.31 d². They need
  only lie within distance d of one witness farther than 0.5549 d
  from the center.

For the directional condition in H1, observe that a cap
at height 0.252 times the diameter scale can be partitioned into four
classes at the required threshold. The complement must therefore contain
a long edge. The cap partition uses the four cones of a tetrahedron in
the three perpendicular coordinates.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R1

open Metric
open scoped RealInnerProductSpace

/-- Use four dimensions only for the five-point Helly witness. A closed ball
of radius 0.5549d would have squared radius strictly below 0.308d². -/
lemma support_points {s : Set (EuclideanSpace ℝ (Fin 4))} {d : ℝ} (hd : 0 < d)
    (hlo : ∀ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ), (∀ x ∈ s, dist x c ^ 2 ≤ q) →
      308 / 1000 * d ^ 2 ≤ q) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin 4)), (↑W : Set _) ⊆ s ∧ W.card ≤ 5 ∧
      ∀ z, ∃ w ∈ W, 0.5549 * d < dist w z := by
  classical
  by_contra! h
  let F : s → Set (EuclideanSpace ℝ (Fin 4)) := fun x => closedBall x.val (0.5549*d)
  have hi : (⋂ x, F x).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun x => convex_closedBall _ _) (fun x => isCompact_closedBall _ _)
    intro I hI
    have hcard : I.card ≤ 5 := by simpa using hI
    let W := I.image (fun x => x.val)
    have hw : (↑W : Set _) ⊆ s := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    obtain ⟨z, hz⟩ := h W hw (Finset.card_image_le.trans hcard)
    refine ⟨z, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    rw [mem_closedBall, dist_comm]
    exact hz x.val (Finset.mem_image_of_mem _ hx)
  obtain ⟨z, hz⟩ := hi
  have hq := hlo z ((0.5549*d)^2) (by
    intro x hx
    have hxz : z ∈ closedBall x (0.5549*d) := Set.mem_iInter.mp hz ⟨x, hx⟩
    rw [mem_closedBall, dist_comm] at hxz
    exact pow_le_pow_left₀ dist_nonneg hxz 2)
  nlinarith [sq_pos_of_pos hd]

/-- A uniform bound on monochromatic distances for every finite subset
extends to a strict cover, even when the set is neither closed nor finite. -/
lemma finite_lift {s : Set (EuclideanSpace ℝ (Fin 4))} (hb : Bornology.IsBounded s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < diam s)
    (test : ∀ t : Finset (EuclideanSpace ℝ (Fin 4)), (↑t : Set _) ⊆ s →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) :
    Borsuk.HasBorsukCover 5 s := by
  classical
  let η := (diam s - r) / 3
  have he : 0 < η := by unfold η; linarith
  obtain ⟨N, hN, hf, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hb.isCompact_closure he
  obtain ⟨f, hcol⟩ := test hf.toFinset (by simpa using hN)
  let C := fun i => {x | ∃ y ∈ N, f y = i ∧ dist x y < η}
  refine ⟨C, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hyn, hy'⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨f y, y, hyn, rfl, hy'⟩
  intro i
  have hp : ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ r + 2*η := by
    rintro x ⟨a, ha, hai, hxa⟩ y ⟨b, hb', hbi, hyb⟩
    have hab := hcol a (hf.mem_toFinset.mpr ha) b (hf.mem_toFinset.mpr hb') (hai.trans hbi.symm)
    linarith [dist_triangle x a y, dist_triangle a b y, dist_comm b y]
  apply lt_of_le_of_lt (ediam_le_of_forall_dist_le hp)
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0 ≤ r + 2*η by positivity) |>.mpr
    (show r + 2*η < diam s by unfold η; linarith) |>.trans_le (by
      rw [diam]
      exact ENNReal.ofReal_toReal_le)


/-- Greedily thin any finite approximation while retaining coverage. -/
lemma thin {E : Type*} [MetricSpace E] (s : Finset E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ρ < dist x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨t, ht, hsep, hnet⟩ := ih
    by_cases h : ∃ y ∈ t, dist x y ≤ ρ
    · refine ⟨t, ht.trans (Finset.subset_insert _ _), hsep, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact h
      · exact hnet y hys
    push Not at h
    refine ⟨insert x t, Finset.insert_subset_insert x ht, ?_, ?_⟩
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with rfl | hut
      · rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact (hne rfl).elim
        · exact h v hvt
      rcases Finset.mem_insert.mp hv with rfl | hvt
      · rw [dist_comm]
        exact h u hut
      · exact hsep u hut v hvt hne
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact ⟨_, Finset.mem_insert_self _ _, by simpa⟩
      obtain ⟨v, hv, huv⟩ := hnet u hus
      exact ⟨v, Finset.mem_insert_of_mem hv, huv⟩

section Graph
variable {E : Type*} [MetricSpace E] {s : Finset E} {r : ℝ}

/-- If a five-coloring of a vertex deletion omits a color on the neighbors,
it extends over the deleted vertex. -/
lemma forced_colors (hr : 0 ≤ r)
    (bad : ¬ ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r)
    (x : E) (f : E → Fin 5)
    (hf : ∀ u ∈ s, ∀ v ∈ s, u ≠ x → v ≠ x → f u = f v → dist u v ≤ r) :
    ∀ i, ∃ y ∈ s, r < dist x y ∧ f y = i := by
  classical
  intro i
  by_contra h
  have hs : ∀ y ∈ s, f y = i → dist x y ≤ r := by
    intro y hy hi
    exact le_of_not_gt fun hy' => h ⟨y, hy, hy', hi⟩
  apply bad
  refine ⟨fun z => if z = x then i else f z, ?_⟩
  intro u hu v hv heq
  by_cases hux : u = x
  · subst u
    by_cases hvx : v = x
    · simpa [hvx]
    · exact hs v hv (by simpa [hvx] using heq.symm)
  by_cases hvx : v = x
  · subst v
    rw [dist_comm]
    exact hs u hu (by simpa [hux] using heq)
  exact hf u hu v hv hux hvx (by simpa [hux, hvx] using heq)

/-- A vertex-critical obstruction has at least five neighbors at every
vertex, and its open neighborhoods form an antichain. -/
lemma critical_graph (hr : 0 ≤ r)
    (bad : ¬ ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r)
    (minimal : ∀ t ⊂ s, ∃ f : E → Fin 5, ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) :
    ∀ x ∈ s,
      (∃ g : Fin 5 → E, Function.Injective g ∧ ∀ i, g i ∈ s ∧ r < dist x (g i)) ∧
      (∀ y ∈ s, x ≠ y → ∃ z ∈ s, r < dist x z ∧ dist y z ≤ r) := by
  classical
  intro x hx
  obtain ⟨f, hf⟩ := minimal (s.erase x) (Finset.erase_ssubset hx)
  have hcol := forced_colors hr bad x f (fun u hu v hv hu' hv' =>
    hf u (Finset.mem_erase.mpr ⟨hu', hu⟩) v (Finset.mem_erase.mpr ⟨hv', hv⟩))
  constructor
  · choose g hg hgf using hcol
    refine ⟨g, ?_, fun i => ⟨hg i, (hgf i).1⟩⟩
    intro i j hij
    exact (hgf i).2.symm.trans ((congrArg f hij).trans (hgf j).2)
  · intro y hy hne
    obtain ⟨z, hz, hxz, hzy⟩ := hcol (f y)
    have hzx : z ≠ x := by
      intro h
      rw [h, dist_self] at hxz
      linarith
    exact ⟨z, hz, hxz, hf y (Finset.mem_erase.mpr ⟨hne.symm, hy⟩)
      z (Finset.mem_erase.mpr ⟨hzx, hz⟩) hzy.symm⟩

end Graph

/-- It suffices to handle packings at one quarter of the coloring margin. -/
lemma separated_lift {s : Set (EuclideanSpace ℝ (Fin 4))} (hb : Bornology.IsBounded s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < diam s)
    (test : ∀ t : Finset (EuclideanSpace ℝ (Fin 4)), (↑t : Set _) ⊆ s →
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → (diam s - r)/4 < dist x y) →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) :
    Borsuk.HasBorsukCover 5 s := by
  apply finite_lift hb (show 0 ≤ (diam s + r)/2 by linarith) (by linarith)
  intro t ht
  obtain ⟨u, hut, hsep, hcov⟩ := thin t (show 0 ≤ (diam s - r)/4 by linarith)
  obtain ⟨f, hf⟩ := test u (fun x hx => ht (hut hx)) hsep
  choose! g hg hclose using hcov
  refine ⟨fun x => f (g x), ?_⟩
  intro x hx y hy heq
  have h := hf _ (hg x hx) _ (hg y hy) heq
  linarith [dist_triangle x (g x) y, dist_triangle (g x) (g y) y,
    dist_comm (g y) y, hclose x hx, hclose y hy]

open Metric Filter Topology
open scoped RealInnerProductSpace

theorem min_ball (s : Finset (EuclideanSpace ℝ (Fin 4))) (hs : s.Nonempty) :
    ∃ c : (EuclideanSpace ℝ (Fin 4)), ∃ R : ℝ, (∀ x ∈ s, dist x c ≤ R) ∧
      (∀ y : (EuclideanSpace ℝ (Fin 4)), ∃ x ∈ s, R ≤ dist x y) ∧
      c ∈ convexHull ℝ {x | x ∈ s ∧ dist x c = R} := by
  let f (z : (EuclideanSpace ℝ (Fin 4))) := s.sup' hs (fun x => dist x z)
  have hc : Continuous f :=
    Continuous.finset_sup'_apply (f := fun x z : (EuclideanSpace ℝ (Fin 4)) => dist x z) hs
      (fun _ _ => continuous_const.dist continuous_id)
  have ge (x) (hx : x ∈ s) (z : (EuclideanSpace ℝ (Fin 4))) : dist x z ≤ f z :=
    Finset.le_sup' (fun x => dist x z) hx
  obtain ⟨a,ha⟩ := hs
  have hn : a ∈ closedBall a (f a) := mem_closedBall.mpr (ge a ha a)
  obtain ⟨c,_,hm⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a,hn⟩ hc.continuousOn
  have opt (y : (EuclideanSpace ℝ (Fin 4))) : ∃ x ∈ s, f c ≤ dist x y := by
    by_cases hy : y ∈ closedBall a (f a)
    · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' (show s.Nonempty from ⟨a,ha⟩) (fun x => dist x y)
      exact ⟨x,hx,(hm hy).trans_eq he⟩
    · rw [mem_closedBall, dist_comm] at hy
      exact ⟨a,ha,(hm hn).trans (le_of_not_ge hy)⟩
  refine ⟨c,f c,fun x hx => ge x hx c,opt,?_⟩
  let T : Set (EuclideanSpace ℝ (Fin 4)) := {x | x ∈ s ∧ dist x c = f c}
  obtain ⟨b,hb,he⟩ := opt c
  have hbT : b ∈ T := ⟨hb,le_antisymm (ge b hb c) he⟩
  have fin : T.Finite := s.finite_toSet.subset fun _ hx => hx.1
  have cv := convex_convexHull ℝ T
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨b,subset_convexHull ℝ T hbT⟩ (fin.isCompact_convexHull ℝ).isComplete cv c
  by_contra bad
  have hcp : 0 < ‖c-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact bad hp))
  let y (t : ℝ) := (1-t) • c + t • p
  have shrink : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ (s : Set (EuclideanSpace ℝ (Fin 4))), dist x (y t) < f c := by
    refine s.finite_toSet.eventually_all.mpr fun x hx => ?_
    rcases (ge x hx c).lt_or_eq with lt|eq
    · have hc' : Continuous (fun t => dist x (y t)) := by unfold y; fun_prop
      exact (hc'.continuousWithinAt.eventually (gt_mem_nhds (by simpa [y] using lt)))
    have proj := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp hmin x
      (subset_convexHull ℝ T ⟨hx,eq⟩)
    have smaller : dist x p < f c := by
      have he : ‖c-x‖^2 = ‖c-p‖^2 - 2 * ⟪c-p,x-p⟫ + ‖x-p‖^2 := by
        rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
      rw [← eq, dist_comm x c, dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (c-x)]
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
    change 0 < t at ht
    change t < 1 at hu
    rw [dist_eq_norm, show x-y t = (1-t) • (x-c) + t • (x-p) by unfold y; module]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sub_nonneg.mpr hu.le),
      ← dist_eq_norm, ← dist_eq_norm, eq]
    nlinarith
  obtain ⟨t,ht⟩ := shrink.exists
  obtain ⟨x,hx,le⟩ := opt (y t)
  exact (ht x hx).not_ge le

theorem bilinear {a b c d e f : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hb : a ≤ b) (hc : a ≤ c) (hd : e ≤ d) (hf : e ≤ f) :
    2*(a*d+b*e-c*f) ≤ 0.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  let U := b^2+2*a^2
  let V := d^2+2*e^2
  let Z := a*d+b*e-a*e
  have hup : 3*Z^2 ≤ U*V := by
    have h₁ : 0 ≤ 2*a*(b-a)*(d-e)^2 := by
      have := sub_nonneg.mpr hb
      positivity
    have h₂ : 0 ≤ 2*e*(b-a)^2*(d-e) := by
      have := sub_nonneg.mpr hd
      positivity
    unfold U V Z
    linear_combination h₁ + h₂ + sq_nonneg ((b-a)*(d-e)-a*e) + 5*sq_nonneg (a*e)
  have hsum : 2*Z ≤ 0.58*(U+V) := by
    have h₀ : 0 ≤ U+V := by unfold U V; positivity
    nlinarith only [hup,sq_nonneg (U-V),sq_nonneg (U+V),h₀]
  have hcf := mul_le_mul hc hf he (ha.trans hc)
  unfold U V Z at hsum
  nlinarith only [hsum,hcf,pow_le_pow_left₀ ha hc 2,pow_le_pow_left₀ he hf 2]

theorem cone_cross {a b c d e f : ℝ} (ha : (0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c)) (hb : (0 ≤ d+e ∧ 0 ≤ d+f ∧ 0 ≤ e+f))
    (h₁ : a ≤ 0) (h₂ : e ≤ 0) :
    (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have h := bilinear (a:= -a) (b:=b) (c:=c) (d:=d) (e:= -e) (f:=f)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem cone_pos {a b c d e f : ℝ} (ha : (0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c)) (h₁ : a ≤ 0)
    (h₂ : 0 ≤ d) (h₃ : 0 ≤ e) (h₄ : 0 ≤ f) :
    (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have h := bilinear (a:= -a) (b:=b) (c:=c) (d:=d) (e:=0) (f:=f)
    (by linarith) le_rfl (by linarith) (by linarith) h₂ h₄
  nlinarith only [h,sq_nonneg e,mul_nonneg (by linarith : 0 ≤ b) h₃]

theorem same_sign {a b c d e f : ℝ} (h₁ : 0 ≤ a*d) (h₂ : 0 ≤ b*e) (h₃ : 0 ≤ c*f) :
    (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d,sq_nonneg e,sq_nonneg f]

theorem cone_left {a b c d e f : ℝ} (ha : (0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c)) (hb : (0 ≤ d+e ∧ 0 ≤ d+f ∧ 0 ≤ e+f)) (h₁ : a ≤ 0) :
    (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  rcases le_total d 0 with hd|hd
  · exact same_sign (mul_nonneg_of_nonpos_of_nonpos h₁ hd)
      (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  rcases le_total e 0 with he|he
  · exact cone_cross ha hb h₁ he
  rcases le_total f 0 with hf|hf
  · have ha' : (0 ≤ a+c ∧ 0 ≤ a+b ∧ 0 ≤ c+b) := by grind
    have hb' : (0 ≤ d+f ∧ 0 ≤ d+e ∧ 0 ≤ f+e) := by grind
    linarith only [cone_cross ha' hb' h₁ hf]
  exact cone_pos ha h₁ hd he hf

theorem cone_bound {a b c d e f : ℝ} (ha : (0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c)) (hb : (0 ≤ d+e ∧ 0 ≤ d+f ∧ 0 ≤ e+f)) :
    (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have h₁ : (0 ≤ b+a ∧ 0 ≤ b+c ∧ 0 ≤ a+c) := by grind
  have h₂ : (0 ≤ c+a ∧ 0 ≤ c+b ∧ 0 ≤ a+b) := by grind
  have h₃ : (0 ≤ e+d ∧ 0 ≤ e+f ∧ 0 ≤ d+f) := by grind
  have h₄ : (0 ≤ f+d ∧ 0 ≤ f+e ∧ 0 ≤ d+e) := by grind
  rcases le_total a 0 with h|ha'
  · exact cone_left ha hb h
  rcases le_total b 0 with h|hb'
  · linarith only [cone_left h₁ h₃ h]
  rcases le_total c 0 with h|hc'
  · linarith only [cone_left h₂ h₄ h]
  rcases le_total d 0 with h|hd'
  · linarith only [cone_left hb ha h]
  rcases le_total e 0 with h|he'
  · linarith only [cone_left h₃ h₁ h]
  rcases le_total f 0 with h|hf'
  · linarith only [cone_left h₄ h₂ h]
  exact same_sign (mul_nonneg ha' hd') (mul_nonneg hb' he') (mul_nonneg hc' hf')

theorem tetra :
    ∃ F : ℝ → ℝ → ℝ → Fin 4, ∀ a b c d e f, F a b c = F d e f →
      (a-d)^2+(b-e)^2+(c-f)^2 ≤ 1.58*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  let S := fun a b c : ℝ => ![(0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c),(0 ≤ a+(-b) ∧ 0 ≤ a+(-c) ∧ 0 ≤ (-b)+(-c)),(0 ≤ (-a)+b ∧ 0 ≤ (-a)+(-c) ∧ 0 ≤ b+(-c)),(0 ≤ (-a)+(-b) ∧ 0 ≤ (-a)+c ∧ 0 ≤ (-b)+c)]
  have ex (a b c : ℝ) : ∃ i : Fin 4, S a b c i := by
    by_contra! h
    have h₀ : ¬ (0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c) := h 0
    have h₁ : ¬ (0 ≤ a+(-b) ∧ 0 ≤ a+(-c) ∧ 0 ≤ (-b)+(-c)) := h 1
    have h₂ : ¬ (0 ≤ (-a)+b ∧ 0 ≤ (-a)+(-c) ∧ 0 ≤ b+(-c)) := h 2
    have h₃ : ¬ (0 ≤ (-a)+(-b) ∧ 0 ≤ (-a)+c ∧ 0 ≤ (-b)+c) := h 3
    grind
  choose F hF using ex
  refine ⟨F,?_⟩
  intro a b c d e f he
  have h₁ := hF a b c
  have h₂ := hF d e f
  rw [he] at h₁
  generalize F d e f = i at h₁ h₂
  fin_cases i <;> simp only [S] at h₁ h₂ <;> linarith only [cone_bound h₁ h₂]

theorem coordinates (x c : (EuclideanSpace ℝ (Fin 4))) :
    ∃ P : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)), (∀ y z, dist y z ^ 2 = (P y 0-P z 0)^2 + (P y 1-P z 1)^2 +
      (P y 2-P z 2)^2 + (P y 3-P z 3)^2) ∧
      (∀ y, dist y c ^ 2 = P y 0 ^ 2 + P y 1 ^ 2 + P y 2 ^ 2 + P y 3 ^ 2) ∧
      (∀ y, dist y x ^ 2 = dist y c ^ 2 + dist x c ^ 2 - 2 * P y 0 * dist x c) := by
  let w : (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.single 0 (dist x c)
  let T := Submodule.reflection (ℝ ∙ ((x-c)-w))ᗮ
  have hw : ‖x-c‖ = ‖w‖ := by simp [w,← dist_eq_norm]
  let P := fun y => T (y-c)
  have px : P x = w := Submodule.reflection_sub hw
  have D (y z : (EuclideanSpace ℝ (Fin 4))) : dist y z ^ 2 = (P y 0-P z 0)^2 + (P y 1-P z 1)^2 +
      (P y 2-P z 2)^2 + (P y 3-P z 3)^2 := by
    have hi : dist (P y) (P z) = dist y z := by
      rw [show dist (P y) (P z) = dist (y-c) (z-c) from T.dist_map _ _,dist_sub_right]
    rw [← hi,EuclideanSpace.dist_sq_eq,Fin.sum_univ_four]
    simp [Real.dist_eq]
  have C (y : (EuclideanSpace ℝ (Fin 4))) : dist y c ^ 2 = P y 0 ^ 2 + P y 1 ^ 2 + P y 2 ^ 2 + P y 3 ^ 2 := by
    have pc : P c = 0 := by simp [P]
    simpa [pc] using D y c
  refine ⟨P,D,C,?_⟩
  intro y
  rw [D y x,C y,px]
  simp [w]
  ring

/-- The cap opposite x has a four-coloring whenever its squared
cross-sectional radius is at most r²/3.16. -/
theorem cover {x c : (EuclideanSpace ℝ (Fin 4))} {h R r : ℝ} (hx : x ≠ c) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (ht : 3.16*(R-h^2) ≤ r^2) :
    ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 4, ∀ y z : (EuclideanSpace ℝ (Fin 4)), f y = f z → dist y c ^2 ≤ R → dist z c ^2 ≤ R →
      dist y c ^2 + dist x c ^2 + 2*h*dist x c ≤ dist y x ^2 →
      dist z c ^2 + dist x c ^2 + 2*h*dist x c ≤ dist z x ^2 →
      dist y z ≤ r := by
  obtain ⟨P,D,C,X⟩ := coordinates x c
  obtain ⟨F,hF⟩ := tetra
  refine ⟨fun y => F (P y 1) (P y 2) (P y 3),?_⟩
  intro y z he hy hz hyx hzx
  have h₁ := hF (P y 1) (P y 2) (P y 3) (P z 1) (P z 2) (P z 3) he
  have hxc := dist_pos.mpr hx
  have h₂ : h ≤ -P y 0 := by nlinarith only [hxc,hyx,X y]
  have h₃ : h ≤ -P z 0 := by nlinarith only [hxc,hzx,X z]
  have h₄ := mul_le_mul h₂ h₃ hh (hh.trans h₂)
  have h₅ := pow_le_pow_left₀ hh h₂ 2
  have h₆ := pow_le_pow_left₀ hh h₃ 2
  have hdist : dist y z ^2 ≤ r^2 := by
    linarith only [ht,h₁,h₄,h₅,h₆,hy,hz,D y z,C y,C z]
  nlinarith only [hdist,hr]

/-- The complement of a four-colorable cap must contain a long edge. -/
lemma escape {s : Finset (EuclideanSpace ℝ (Fin 4))} {c : (EuclideanSpace ℝ (Fin 4))} {d r : ℝ} (hd : 0 < d) (hr : 0.999*d ≤ r)
    (bad : ¬ ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ y ∈ s, ∀ z ∈ s, f y = f z → dist y z ≤ r)
    (hball : ∀ y ∈ s, dist y c ^2 ≤ 0.37868*d^2) (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ≠ c) :
    ∃ y ∈ s, ∃ z ∈ s, r < dist y z ∧
      dist y x ^2 < dist y c ^2 + dist x c ^2 + 0.504*d*dist x c ∧
      dist z x ^2 < dist z c ^2 + dist x c ^2 + 0.504*d*dist x c := by
  classical
  have ht : 3.16*(0.37868*d^2-(0.252*d)^2) ≤ r^2 := by nlinarith
  obtain ⟨f,hf⟩ := cover hx (by positivity : 0 ≤ 0.252*d) (by linarith : 0 ≤ r) ht
  rw [show 0.504*d = 2*(0.252*d) by ring]
  let A := fun y => dist y x ^2 < dist y c ^2 + dist x c ^2 + 2*(0.252*d)*dist x c
  by_contra! h
  apply bad
  refine ⟨fun y => if A y then Fin.last 4 else (f y).castSucc,?_⟩
  intro y hy z hz he
  by_cases h₁ : A y <;> by_cases h₂ : A z <;> simp only [h₁,h₂,ite_true,ite_false] at he
  · exact le_of_not_gt fun e => (h y hy z hz e h₁).not_gt h₂
  · exact False.elim (Fin.castSucc_ne_last (f z) he.symm)
  · exact False.elim (Fin.castSucc_ne_last (f y) he)
  · exact hf y z (Fin.castSucc_injective _ he) (hball y hy) (hball z hz)
      (le_of_not_gt h₁) (le_of_not_gt h₂)

section Pentagon
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

omit [InnerProductSpace ℝ E] in
theorem five_sum (a b c d e : E) :
    ‖a+b+c+d+e‖^2 ≤ 5*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2) := by
  have h : ‖a+b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,
      norm_add_le (a+b+c+d) e]
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [h',sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖a‖-‖e‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖b‖-‖e‖),
    sq_nonneg (‖c‖-‖d‖),sq_nonneg (‖c‖-‖e‖),sq_nonneg (‖d‖-‖e‖)]

/-- A rational upper bound 29/8 for the largest Laplacian eigenvalue
of the pentagon, proved by direct quadratic forms. -/
theorem spectral (a b c d e : E) :
    8*(‖a-b‖^2+‖b-c‖^2+‖c-d‖^2+‖d-e‖^2+‖e-a‖^2) ≤
      29*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2) := by
  let u := fun x y z : E => (2:ℝ) • x + (3:ℝ) • y + (2:ℝ) • z
  have h := five_sum (u e a b) (u a b c) (u b c d) (u c d e) (u d e a)
  have he : u e a b + u a b c + u b c d + u c d e + u d e a = (7:ℝ) • (a+b+c+d+e) := by
    unfold u
    module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7)] at h
  have h' : 4*‖a+b+c+d+e‖^2 ≤
      ‖u e a b‖^2 + ‖u a b c‖^2 + ‖u b c d‖^2 + ‖u c d e‖^2 + ‖u d e a‖^2 := by
    linarith only [h,sq_nonneg ‖a+b+c+d+e‖]
  unfold u at h'
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_comm] at h' ⊢
  linear_combination h'

theorem enclosure_identity (x y z c : E) :
    dist z (c - (7/16:ℝ) • ((x-c)+(y-c))) ^2 =
      1.875 * dist z c ^2 + (105/128)*(dist x c ^2 + dist y c ^2) -
        (7/16)*(dist z x ^2 + dist z y ^2) - (49/256)*dist x y ^2 := by
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring

theorem five_bounds {D : ℝ} {x y c : E}
    (hx : dist x c ^ 2 ≤ 0.37868*D^2) (hy : dist y c ^ 2 ≤ 0.37868*D^2)
    (hxy : 0.98*D ≤ dist x y) (hD : 0 < D) :
    ∃ p : E, ∀ z, dist z c ^ 2 ≤ 0.37868*D^2 →
      0.9985*D ≤ dist x z → 0.9985*D ≤ dist y z →
      dist z p ^ 2 ≤ 0.2752*D^2 := by
  refine ⟨c - (7/16:ℝ) • ((x-c)+(y-c)),?_⟩
  intro z hz h₁ h₂
  rw [enclosure_identity,dist_comm z x,dist_comm z y]
  have h₃ := pow_le_pow_left₀ (by positivity) hxy 2
  have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₅ := pow_le_pow_left₀ (by positivity) h₂ 2
  linarith only [hx,hy,hz,h₃,h₄,h₅,sq_nonneg D]

theorem no_loop {D : ℝ} {p a b c d e : E} (hD : 0 < D)
    (ha : dist a p ^2 ≤ 0.2752*D^2) (hb : dist b p ^2 ≤ 0.2752*D^2)
    (hc : dist c p ^2 ≤ 0.2752*D^2) (hd : dist d p ^2 ≤ 0.2752*D^2)
    (he : dist e p ^2 ≤ 0.2752*D^2)
    (hab : 0.999*D ≤ dist a b) (hbc : 0.999*D ≤ dist b c)
    (hcd : 0.999*D ≤ dist c d) (hde : 0.999*D ≤ dist d e)
    (hea : 0.999*D ≤ dist e a) : False := by
  have h := spectral (a-p) (b-p) (c-p) (d-p) (e-p)
  simp only [sub_sub_sub_cancel_right,← dist_eq_norm] at h
  have far {x y : E} (hx : 0.999*D ≤ dist x y) : 0.998*D^2 ≤ dist x y ^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg D]
  linarith only [h,ha,hb,hc,hd,he,far hab,far hbc,far hcd,far hde,far hea,sq_pos_of_pos hD]

/-- In the upper radius band, even the enlarged common neighborhood
of two points at separation ≥0.98D admits no closed walk of length five
with successive distances ≥0.999D. A triangle would suffice for such
a walk, by traversing one edge twice more. -/
theorem no_five {s : Finset E} {c x y : E} {D : ℝ} (hD : 0 < D)
    (hc : ∀ z ∈ s, dist z c ^2 ≤ 0.37868*D^2) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : 0.98*D ≤ dist x y)
    (w : ℕ → E) (hw : w 5 = w 0)
    (he : ∀ i < 5, w i ∈ s ∧ 0.9985*D ≤ dist x (w i) ∧
      0.9985*D ≤ dist y (w i) ∧ 0.999*D ≤ dist (w i) (w (i+1))) : False := by
  obtain ⟨p,hp⟩ := five_bounds (hc x hx) (hc y hy) hxy hD
  have h (i : ℕ) (hi : i < 5) : dist (w i) p ^2 ≤ 0.2752*D^2 :=
    hp _ (hc _ (he i hi).1) (he i hi).2.1 (he i hi).2.2.1
  have e (i : ℕ) (hi : i < 5) := (he i hi).2.2.2
  exact no_loop hD (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
    (h 3 (by decide)) (h 4 (by decide)) (e 0 (by decide)) (e 1 (by decide))
    (e 2 (by decide)) (e 3 (by decide)) (by rw [← hw]; exact e 4 (by decide))

end Pentagon

/-!
## Five reflected facet cones

Five contact points give a simplex containing the center. The displacement
from a point to the center is a nonnegative combination of the vertices
of some centered facet. The inequalities below bound its sorted coefficients
and squared length. A rational combination of products of those inequalities
bounds the distance for any two points assigned to that facet.
-/
namespace Upper
lemma positive (a b c d : ℝ) :
    0 ≤ (a^2+b^2+c^2+d^2)/2 - 0.12132025*(a+b+c+d)^2 := by
  linarith only [sq_nonneg (a-b), sq_nonneg (c-d), sq_nonneg (a+b-c-d),
    sq_nonneg (a+b+c+d)]

lemma envelope {a b c d q : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : d ≤ c) (hd : 0 ≤ d)
    (hq : q ≤ 0.4) (hu : a+q ≤ 0.62132025 + 0.2426405*(a+b+c+d))
    (hl : (a^2+b^2+c^2+d^2)/2 - 0.12132025*(a+b+c+d)^2 ≤ q) :
    (0 ≤ a-b ∧ 0 ≤ b-c ∧ 0 ≤ c-d ∧ 0 ≤ d ∧ 0 ≤ 0.4-q ∧
      0 ≤ 0.62132025 + 0.2426405*(a+b+c+d) - a - q ∧
      0 ≤ q - (0.707 * (a + b - 2 * 0.2426405 * (a+b+c+d)) - 0.707^2 * 2 * (1 - 2 * 0.2426405) / 2) ∧
      0 ≤ q - (0.55 * (a - 1 * 0.2426405 * (a+b+c+d)) - 0.55^2 * 1 * (1 - 1 * 0.2426405) / 2) ∧
      0 ≤ q - (0.9 * (a + b + c - 3 * 0.2426405 * (a+b+c+d)) - 0.9^2 * 3 * (1 - 3 * 0.2426405) / 2)) := by
  refine ⟨sub_nonneg.mpr ha,sub_nonneg.mpr hb,sub_nonneg.mpr hc,hd, sub_nonneg.mpr hq,
    by linarith only [hu],?_,?_,?_⟩
  · linarith only [hl, positive (a-0.707) (b-0.707) c d]
  · linarith only [hl, positive (a-0.55) b c d]
  · linarith only [hl, positive (a-0.9) (b-0.9) (c-0.9) d]

set_option maxHeartbeats 4000000 in
lemma bilinear {a b c d q e f g h r : ℝ} (X : (0 ≤ a-b ∧ 0 ≤ b-c ∧ 0 ≤ c-d ∧ 0 ≤ d ∧ 0 ≤ 0.4-q ∧
      0 ≤ 0.62132025 + 0.2426405*(a+b+c+d) - a - q ∧
      0 ≤ q - (0.707 * (a + b - 2 * 0.2426405 * (a+b+c+d)) - 0.707^2 * 2 * (1 - 2 * 0.2426405) / 2) ∧
      0 ≤ q - (0.55 * (a - 1 * 0.2426405 * (a+b+c+d)) - 0.55^2 * 1 * (1 - 1 * 0.2426405) / 2) ∧
      0 ≤ q - (0.9 * (a + b + c - 3 * 0.2426405 * (a+b+c+d)) - 0.9^2 * 3 * (1 - 3 * 0.2426405) / 2))) (Y : (0 ≤ e-f ∧ 0 ≤ f-g ∧ 0 ≤ g-h ∧ 0 ≤ h ∧ 0 ≤ 0.4-r ∧
      0 ≤ 0.62132025 + 0.2426405*(e+f+g+h) - e - r ∧
      0 ≤ r - (0.707 * (e + f - 2 * 0.2426405 * (e+f+g+h)) - 0.707^2 * 2 * (1 - 2 * 0.2426405) / 2) ∧
      0 ≤ r - (0.55 * (e - 1 * 0.2426405 * (e+f+g+h)) - 0.55^2 * 1 * (1 - 1 * 0.2426405) / 2) ∧
      0 ≤ r - (0.9 * (e + f + g - 3 * 0.2426405 * (e+f+g+h)) - 0.9^2 * 3 * (1 - 3 * 0.2426405) / 2))) :
    q+r+0.2426405*(a+b+c+d)*(e+f+g+h)-(a*h+b*g+c*f+d*e) ≤ 0.999999 := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8⟩ := X
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7,y8⟩ := Y
  linear_combination
    (27163894608158405547046498763748484259920000000/13844872496593440581609824537720870149429958353) * mul_nonneg x5 y5 +
    (8703557142636905455036703700721093750000/13950118695371774408418127069208157972903) * mul_nonneg x4 y6 +
    (8703557142636905455036703700721093750000/13950118695371774408418127069208157972903) * mul_nonneg x6 y4 +
    (117007016981440122924980572569152108113803383092669391/96574959921675611245742649810317348812622757684600000) * mul_nonneg x0 y0 +
    (1306421080819582950976196415250487856720773877454949/11202097756831889092964036413826786353428462876375000) * mul_nonneg x3 y3 +
    (23557640908800831693814541823468679702810367161/27689744993186881163219649075441740298859916706) * mul_nonneg x2 y5 +
    (23557640908800831693814541823468679702810367161/27689744993186881163219649075441740298859916706) * mul_nonneg x5 y2 +
    (2963567794287789921443375000/80761177294937811402423534171) * mul_nonneg x2 y6 +
    (2963567794287789921443375000/80761177294937811402423534171) * mul_nonneg x6 y2 +
    (87049429790474568252767750639017955081704594233262589/118036062126492413744796571990387870770983370503400000) * mul_nonneg x0 y1 +
    (87049429790474568252767750639017955081704594233262589/118036062126492413744796571990387870770983370503400000) * mul_nonneg x1 y0 +
    (23161744805/264935648961) * mul_nonneg x2 y2 +
    (60827596570756005974753501566944683686320794051024031032448366144901249/1068137300935076153887410454052389859854216371556932952047072237681000000) * mul_nonneg x0 y3 +
    (60827596570756005974753501566944683686320794051024031032448366144901249/1068137300935076153887410454052389859854216371556932952047072237681000000) * mul_nonneg x3 y0 +
    (5504760430287640884078787880629775544652549754203981818687899/3111201704829231236784574775322405909103716432296192492362962) * mul_nonneg x0 y5 +
    (5504760430287640884078787880629775544652549754203981818687899/3111201704829231236784574775322405909103716432296192492362962) * mul_nonneg x5 y0 +
    (10892326274541317750000/156903431376999511194309) * mul_nonneg x1 y6 +
    (10892326274541317750000/156903431376999511194309) * mul_nonneg x6 y1 +
    (29438/514719) * mul_nonneg x1 y2 +
    (29438/514719) * mul_nonneg x2 y1 +
    (20046622115156008243719914432735425694587006513/261162251795606280544468801357481336887003500000) * mul_nonneg x1 y3 +
    (20046622115156008243719914432735425694587006513/261162251795606280544468801357481336887003500000) * mul_nonneg x3 y1 +
    (4376817001428785667449629991507096750284000000000000/12256602568656737671528127076578069646757502960702193) * mul_nonneg x5 y6 +
    (4376817001428785667449629991507096750284000000000000/12256602568656737671528127076578069646757502960702193) * mul_nonneg x6 y5 +
    (1339481750703758557618257955425419748375959280789505081089706/10090628007069685078296610316204142680274094148232359194530807) * mul_nonneg x3 y4 +
    (1339481750703758557618257955425419748375959280789505081089706/10090628007069685078296610316204142680274094148232359194530807) * mul_nonneg x4 y3 +
    (26284698487035063351214042626697082230248599769094541/268850346163965338231136873931842872482283109033000000) * mul_nonneg x2 y3 +
    (26284698487035063351214042626697082230248599769094541/268850346163965338231136873931842872482283109033000000) * mul_nonneg x3 y2 +
    (25686871239596873721688750000/5252614215287490415818302162141421) * mul_nonneg x4 y7 +
    (25686871239596873721688750000/5252614215287490415818302162141421) * mul_nonneg x7 y4 +
    (43291992768265099399280982921231702804173/26897923909149342809590911813476615686287) * mul_nonneg x1 y5 +
    (43291992768265099399280982921231702804173/26897923909149342809590911813476615686287) * mul_nonneg x5 y1 +
    (1308887937196262286281548372177783229276170931200/29304687731872221867193919258570873100568858884597) * mul_nonneg x3 y7 +
    (1308887937196262286281548372177783229276170931200/29304687731872221867193919258570873100568858884597) * mul_nonneg x7 y3 +
    (95048528787146839323688559272771120476551799850/482874799608378056228713249051586744063113788423) * mul_nonneg x0 y8 +
    (95048528787146839323688559272771120476551799850/482874799608378056228713249051586744063113788423) * mul_nonneg x8 y0 +
    (8547902077360344484983083637933744125920310119563301/708216372758954482468779431942327224625900223020400000) * mul_nonneg x0 y2 +
    (8547902077360344484983083637933744125920310119563301/708216372758954482468779431942327224625900223020400000) * mul_nonneg x2 y0


lemma linear {v : Fin 4 → (EuclideanSpace ℝ (Fin 4))} (radius : ∀ i, 0.37867975 ≤ ‖v i‖^2)
    (sep : ∀ i j, ‖v i - v j‖^2 ≤ 1) {x : (EuclideanSpace ℝ (Fin 4))} (a : Fin 4 → ℝ)
    (an : ∀ i, 0 ≤ a i) (ac : ∑ i, a i • v i = x) (i : Fin 4) :
    a i - 0.2426405 * (∑ j, a j) ≤ 2 * ⟪x,v i⟫ := by
  have lb (j : Fin 4) :
      (if i = j then a j else 0) - 0.2426405*a j ≤ 2 * ⟪a j • v j,v i⟫ := by
    rw [real_inner_smul_left]
    by_cases he : i = j
    · subst i
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      linarith only [mul_le_mul_of_nonneg_left (radius j) (an j)]
    · simp only [he, ↓reduceIte]
      have h := sep j i
      rw [norm_sub_sq_real] at h
      have hji : -0.2426405 ≤ 2*⟪v j,v i⟫ := by linarith [radius i,radius j]
      linarith only [mul_le_mul_of_nonneg_left hji (an j)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => lb j)
  simpa only [Finset.sum_sub_distrib, Fintype.sum_ite_eq, ← Finset.mul_sum,
    ← sum_inner, ac] using h

lemma product {v : Fin 4 → (EuclideanSpace ℝ (Fin 4))} (radius : ∀ i, 0.37867975 ≤ ‖v i‖^2)
    (sep : ∀ i j, ‖v i - v j‖^2 ≤ 1) {x y : (EuclideanSpace ℝ (Fin 4))} (a b : Fin 4 → ℝ)
    (an : ∀ i, 0 ≤ a i) (ac : ∑ i, a i • v i = x)
    (bn : ∀ i, 0 ≤ b i) (bc : ∑ i, b i • v i = y) :
    (∑ i, a i * b i) - 0.2426405 * (∑ i, a i) * (∑ j, b j) ≤ 2 * ⟪x,y⟫ := by
  have he := congrArg (fun z => ⟪x,z⟫) bc
  change ⟪x, ∑ i, b i • v i⟫ = ⟪x,y⟫ at he
  rw [← he, inner_sum, Finset.mul_sum, Finset.mul_sum (a := (2:ℝ)), ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_right (linear radius sep a an ac i) (bn i)]

lemma sorted {v : Fin 4 → (EuclideanSpace ℝ (Fin 4))} (radius : ∀ i, 0.37867975 ≤ ‖v i‖^2)
    (sep : ∀ i j, ‖v i - v j‖^2 ≤ 1) {x : (EuclideanSpace ℝ (Fin 4))} (a : Fin 4 → ℝ)
    (an : ∀ i, 0 ≤ a i) (ac : ∑ i, a i • v i = x) (ap : ∀ i, ‖x + v i‖^2 ≤ 1) (ash : ‖x‖^2 ≤ 0.4) (σ : Equiv.Perm (Fin 4)) (hs : Antitone (a ∘ σ)) :
    0 ≤ (a (σ 0))-(a (σ 1)) ∧ 0 ≤ (a (σ 1))-(a (σ 2)) ∧ 0 ≤ (a (σ 2))-(a (σ 3)) ∧ 0 ≤ (a (σ 3)) ∧ 0 ≤ 0.4-(‖x‖^2) ∧
      0 ≤ 0.62132025 + 0.2426405*((a (σ 0))+(a (σ 1))+(a (σ 2))+(a (σ 3))) - (a (σ 0)) - (‖x‖^2) ∧
      0 ≤ (‖x‖^2) - (0.707 * ((a (σ 0)) + (a (σ 1)) - 2 * 0.2426405 * ((a (σ 0))+(a (σ 1))+(a (σ 2))+(a (σ 3)))) - 0.707^2 * 2 * (1 - 2 * 0.2426405) / 2) ∧
      0 ≤ (‖x‖^2) - (0.55 * ((a (σ 0)) - 1 * 0.2426405 * ((a (σ 0))+(a (σ 1))+(a (σ 2))+(a (σ 3)))) - 0.55^2 * 1 * (1 - 1 * 0.2426405) / 2) ∧
      0 ≤ (‖x‖^2) - (0.9 * ((a (σ 0)) + (a (σ 1)) + (a (σ 2)) - 3 * 0.2426405 * ((a (σ 0))+(a (σ 1))+(a (σ 2))+(a (σ 3)))) - 0.9^2 * 3 * (1 - 3 * 0.2426405) / 2) := by
  apply envelope (hs (show (0:Fin 4) ≤ 1 by decide)) (hs (show (1:Fin 4) ≤ 2 by decide))
    (hs (show (2:Fin 4) ≤ 3 by decide)) (an _) ash
  all_goals simp only [Function.comp_apply]
  · have h := ap (σ 0)
    rw [norm_add_sq_real] at h
    have l := linear radius sep a an ac (σ 0)
    rw [← Equiv.sum_comp σ a, Fin.sum_univ_four] at l
    linarith only [radius (σ 0),l,h]
  · have h := product radius sep a a an ac an ac
    rw [real_inner_self_eq_norm_sq, ← Equiv.sum_comp σ (fun i => a i * a i),
      ← Equiv.sum_comp σ a, Fin.sum_univ_four, Fin.sum_univ_four] at h
    linarith only [h]

lemma diameter {v : Fin 4 → (EuclideanSpace ℝ (Fin 4))} (radius : ∀ i, 0.37867975 ≤ ‖v i‖^2)
    (sep : ∀ i j, ‖v i - v j‖^2 ≤ 1) {x y : (EuclideanSpace ℝ (Fin 4))} (a b : Fin 4 → ℝ)
    (an : ∀ i, 0 ≤ a i) (ac : ∑ i, a i • v i = x) (ap : ∀ i, ‖x + v i‖^2 ≤ 1) (ash : ‖x‖^2 ≤ 0.4)
    (bn : ∀ i, 0 ≤ b i) (bc : ∑ i, b i • v i = y) (bp : ∀ i, ‖y + v i‖^2 ≤ 1) (bsh : ‖y‖^2 ≤ 0.4) : ‖x-y‖^2 ≤ 0.999999 := by
  let σ := Fin.revPerm.trans (Tuple.sort a)
  let τ := Tuple.sort b
  have h : Antitone (a ∘ σ) := fun _ _ hij =>
    Tuple.monotone_sort a (Fin.rev_le_rev.mpr hij)
  have k : Monotone (b ∘ τ) := Tuple.monotone_sort b
  have l : Antitone (b ∘ Fin.revPerm.trans τ) := fun _ _ hij => k (Fin.rev_le_rev.mpr hij)
  have R := (h.antivary k).sum_mul_le_sum_mul_comp_perm (σ := σ.trans τ.symm)
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at R
  have hp := product radius sep a b an ac bn bc
  rw [← Equiv.sum_comp σ (fun i => a i*b i), ← Equiv.sum_comp σ a,
    ← Equiv.sum_comp τ b] at hp
  simp only [Fin.sum_univ_four] at R hp
  have ht : ‖x‖^2+‖y‖^2+0.2426405*
      (a (σ 0)+a (σ 1)+a (σ 2)+a (σ 3))*
      (b (τ 3)+b (τ 2)+b (τ 1)+b (τ 0))-
      (a (σ 0)*b (τ 0)+a (σ 1)*b (τ 1)+a (σ 2)*b (τ 2)+
      a (σ 3)*b (τ 3)) ≤ 0.999999 :=
    bilinear (sorted radius sep a an ac ap ash σ h) (sorted radius sep b bn bc bp bsh _ l)
  rw [norm_sub_sq_real]
  linarith only [hp,R,ht]

/-- Drop one barycentric coordinate after subtracting a multiple of
the center's unique positive weights. -/
theorem decompose (z : Fin 5 → (EuclideanSpace ℝ (Fin 4))) (w : Fin 5 → ℝ) (c x : (EuclideanSpace ℝ (Fin 4)))
    (h : AffineIndependent ℝ z) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1)
    (hb : ∑ i, w i • z i = c) :
    ∃ (i : Fin 5) (u : Fin 4 → ℝ), (∀ j, 0 ≤ u j) ∧
      ∑ j, u j • (z (i.succAbove j)-c) = c-x := by
  let B : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)) := ⟨z,h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  let a := fun i => B.coord i x
  have hs : ∑ i, a i = 1 := B.sum_coord_apply_eq_one x
  have hx : ∑ i, a i • z i = x := B.linear_combination_coord_eq_self x
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => a i / w i) Finset.univ_nonempty
  let M := a i / w i
  let b := fun j => M * w j - a j
  have bs : ∑ j, b j • (z j - c) = c - x := by
    simp only [b, sub_smul, mul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul, hb,hm,hx,hs,one_smul]
    abel
  have bi : b i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hw i).ne')
  rw [Fin.sum_univ_succAbove _ i, bi, zero_smul, zero_add] at bs
  exact ⟨i,fun j => b (i.succAbove j), fun j =>
    sub_nonneg.mpr ((div_le_iff₀ (hw _)).mp (hi _ (Finset.mem_univ _))),bs⟩

theorem scaled (d : ℝ) (hd : 0 < d) (x y : (EuclideanSpace ℝ (Fin 4))) :
    ‖d⁻¹ • (x-y)‖^2 = dist x y ^ 2 / d^2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    dist_eq_norm, div_eq_inv_mul]

set_option maxHeartbeats 1600000 in
theorem high (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ) (hd : 0 < d) (diam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d)
    (lower : ∀ y : (EuclideanSpace ℝ (Fin 4)), ∃ x ∈ s, 0.37867975*d^2 ≤ dist x y ^2) :
    ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ 0.9999999*d := by
  have hp := sq_pos_of_pos hd
  obtain ⟨x,hx,_⟩ := lower 0
  obtain ⟨c,R,cover,_,h⟩ := min_ball s ⟨x,hx⟩
  obtain ⟨ι,fi,Z,w,hz0,ind,pos,mass,bary⟩ := eq_pos_convex_span_of_mem_convexHull h
  have mem (i : ι) := (hz0 ⟨i,rfl⟩).1
  have contact (i : ι) := (hz0 ⟨i,rfl⟩).2
  obtain ⟨u,hu,hu'⟩ := lower c
  have hr := hu'.trans (pow_le_pow_left₀ dist_nonneg (cover u hu) 2)
  have card : Fintype.card ι ≤ 5 := by
    apply ind.card_le_finrank_succ.trans
    simpa using Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (Set.range Z)))

  have moment (x : (EuclideanSpace ℝ (Fin 4))) :
      ∑ i, w i * dist x (Z i)^2 = dist x c ^ 2 + R^2 := by
    have hz : ∑ i, w i • (Z i-c) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, bary, ← Finset.sum_smul,
        mass, one_smul, sub_self]
    calc
      _ = ∑ i, (w i * (dist x c^2 + R^2) -
          2 * ⟪x-c, w i • (Z i-c)⟫) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right, ← contact i, dist_eq_norm, dist_eq_norm, dist_eq_norm,
          ← sub_sub_sub_cancel_right x (Z i) c, norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum,
          hz, inner_zero_right, mass]
        ring

  have row (i : ι) :
      (∑ j, w j * (d^2 - dist (Z i) (Z j)^2)) = d^2 - 2*R^2 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass, moment, contact]
    ring

  have weight (i : ι) : w i * d^2 ≤ d^2 - 2*R^2 := by
    classical
    rw [← row i]
    have h := Finset.single_le_sum (f := fun j => w j * (d^2 - dist (Z i) (Z j)^2))
      (s := Finset.univ) (fun j _ => mul_nonneg (pos j).le
        (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (diam _ (mem i) _ (mem j)) 2)))
      (Finset.mem_univ i)
    simpa using h

  have jung : d^2 ≤ (Fintype.card ι : ℝ) * (d^2 - 2*R^2) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => weight i
    rwa [← Finset.sum_mul, mass, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h

  have hc : Fintype.card ι = 5 := by
    interval_cases k : Fintype.card ι <;> norm_num at jung ⊢ <;> linarith
  have hu : R^2 ≤ 0.4*d^2 := by rw [hc] at jung; norm_num at jung; linarith
  let e := (Fintype.equivFinOfCardEq hc).symm
  let z := Z ∘ e
  have hz (i) := mem (e i)
  let v := fun i => d⁻¹ • (z i - c)
  have cap (x y) (hx : x ∈ s) (hy : y ∈ s) : ‖d⁻¹ • (x-y)‖^2 ≤ 1 := by
    rw [scaled d hd]
    exact (div_le_one hp).mpr (pow_le_pow_left₀ dist_nonneg (diam _ hx _ hy) 2)
  let F (i : Fin 5) := fun j => v (i.succAbove j)
  have radius (i : Fin 5) : ∀ j, 0.37867975 ≤ ‖F i j‖^2 := by
      intro j
      unfold F v z
      rw [Function.comp_apply, scaled d hd, contact]
      exact (le_div_iff₀ hp).mpr hr
  have sep (i : Fin 5) : ∀ j k, ‖F i j - F i k‖^2 ≤ 1 := by
      intro j k
      unfold F v
      rw [← smul_sub,sub_sub_sub_cancel_right]
      exact cap _ _ (hz _) (hz _)
  have hi : AffineIndependent ℝ z := ind.comp_embedding e.toEmbedding
  have hm : ∑ i, w (e i) = 1 := (Equiv.sum_comp e w).trans mass
  have hb : ∑ i, w (e i) • z i = c :=
    (Equiv.sum_comp e (fun j => w j • Z j)).trans bary
  let X (x : (EuclideanSpace ℝ (Fin 4))) := d⁻¹ • (c-x)
  have point (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ s) : ∃ i : Fin 5, ∃ a : Fin 4 → ℝ,
      (∀ j, 0 ≤ a j) ∧ (∑ j, a j • F i j = X x) ∧
      (∀ j, ‖X x + F i j‖^2 ≤ 1) ∧ ‖X x‖^2 ≤ 0.4 := by
    obtain ⟨i,a,ha,hs⟩ := decompose z _ c x hi (fun i => pos (e i)) hm hb
    refine ⟨i,a,ha,?_,?_,?_⟩
    · change (∑ j, a j • d⁻¹ • (z (i.succAbove j)-c)) = _
      simp_rw [smul_comm _ d⁻¹, ← Finset.smul_sum,hs]
      rfl
    · intro j
      change ‖d⁻¹ • (c-x) + d⁻¹ • (z (i.succAbove j)-c)‖^2 ≤ 1
      rw [← smul_add, add_comm, sub_add_sub_cancel]
      exact cap _ _ (hz _) hx
    · unfold X
      rw [scaled d hd,dist_comm, div_le_iff₀ hp]
      exact (pow_le_pow_left₀ dist_nonneg (cover x hx) 2).trans hu
  choose! f hf using point
  refine ⟨f,fun x hx y hy he => ?_⟩
  have hy' := hf y hy
  rw [← he] at hy'
  obtain ⟨a,an,ac,ap,ash⟩ := hf x hx
  obtain ⟨b,bn,bc,bp,bsh⟩ := hy'
  have ht := diameter (radius (f x)) (sep (f x)) a b an ac ap ash bn bc bp bsh
  unfold X at ht
  rw [← smul_sub, sub_sub_sub_cancel_left, scaled d hd,dist_comm,div_le_iff₀ hp] at ht
  nlinarith [dist_nonneg (x:=x) (y:=y)]

end Upper

namespace Anchor
/-!
# Five colors from four nearly equidistant anchors

Normalize the diameter to one and center the enclosing ball at the origin.
For an exact regular tetrahedron with centroid b, measure x from b. Record
its signed height h above the tetrahedron, its excess squared norm
t = ‖x‖² - 3/8 and its deficits Aᵢ = 1 - dist(x,vᵢ)² to the centered vertices.
The frame identity gives

  dist(x,y)² = 1 + 4 t(x)t(y) - 2 h(x)h(y) - A(x) · A(y).

The enclosing ball bounds t in terms of h. Color the cap h ≥ 0.155 with
one color and the rest by a largest deficit. The scalar estimates below
give a uniform bound of 0.999 for squared distances within each class.

Compactness supplies an exact tetrahedron close to the approximate one.
A slight contraction toward its centroid restores the four unit-ball
constraints while retaining a strict diameter gap. The resulting theorem
uniform_four needs no graph or support assumptions.
-/

namespace Tetra
open scoped RealInnerProductSpace
open Module Metric Filter Topology
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4000 in
theorem uniform_four :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (c : (EuclideanSpace ℝ (Fin 4))) (d r : ℝ), 0 < d → (1-δ)*d ≤ r →
    (∀ x ∈ s, dist x c ^ 2 ≤ 0.381*d^2) → (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
    (∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧ (∀ i j, i ≠ j → r < dist (p i) (p j))) →
    ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r := by
  let Data := {p : (Fin 4 → ℝ) × (ℝ) × (ℝ) //
      (∀ i, 0 ≤ p.1 i) ∧
      (∑ i, p.1 i = 1 - 4*p.2.1) ∧
      (∑ i, (p.1 i)^2 = 1 + 4*p.2.1^2 - 2*p.2.2^2) ∧
      (p.2.2^2 ≤ 0.375+p.2.1) ∧
      (p.2.1 ≤ 0.023 + 0.146 * max 0 p.2.2)}
  let S (x : Data) := ∑ i, x.val.1 i
  let D (x y : Data) := ∑ i, x.val.1 i * y.val.1 i

  have s_eq (x : Data) : (S x) = 1 - 4*x.val.2.1 := x.property.2.1
  have s_pos (x : Data) : 0 ≤ (S x) := Finset.sum_nonneg fun i _ => x.property.1 i
  have d_nonneg (x y : Data) : 0 ≤ (D x) y :=
    Finset.sum_nonneg fun i _ => mul_nonneg (x.property.1 i) (y.property.1 i)
  have d_symm (x y : Data) : (D x) y = (D y) x := by
    unfold D
    simp_rw [mul_comm]
  have d_sq (x : Data) : (D x) x = 1 + 4*x.val.2.1^2 - 2*x.val.2.2^2 := by
    unfold D
    simp_rw [← sq]
    exact x.property.2.2.1

  have d_ceiling (x y : Data) (b : ℝ) (hb : ∀ i, y.val.1 i ≤ b) :
      (D x) y ≤ (S x) * b := by
    unfold D S
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (x.property.1 i)

  have d_floor (x y : Data) (b : ℝ) (hb : ∀ i, b ≤ y.val.1 i) :
      (S x) * b ≤ (D x) y := by
    unfold D S
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (x.property.1 i)

  have cap (x y : Data) (hx : 0.155 ≤ x.val.2.2) (hy : 0.155 ≤ y.val.2.2) :
      0.001 + 4*x.val.2.1*y.val.2.1 - 2*x.val.2.2*y.val.2.2 ≤ (D x) y := by
    have h₁ : x.val.2.1 ≤ 0.30*x.val.2.2 := by
      have h := x.property.2.2.2.2
      rw [max_eq_right (by linarith)] at h
      linarith
    have h₂ : y.val.2.1 ≤ 0.30*y.val.2.2 := by
      have h := y.property.2.2.2.2
      rw [max_eq_right (by linarith)] at h
      linarith
    have hh : 0.024 ≤ x.val.2.2*y.val.2.2 := by nlinarith
    have hn := d_nonneg x y
    by_cases h : x.val.2.1 + y.val.2.1 ≤ -0.21
    · have hc : ((S x) + (S y))^2 ≤ 4 * ((D x) x + 2*(D x) y + (D y) y) := by
        let u := fun i => x.val.1 i + y.val.1 i
        have hz : 0 ≤ ∑ i, (4*u i - ((S x)+(S y)))^2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        unfold u at hz
        unfold S at hz
        unfold S D
        simp only [Fin.sum_univ_four] at hz ⊢
        linarith only [hz]
      rw [s_eq, s_eq, d_sq, d_sq] at hc
      nlinarith [sq_nonneg (x.val.2.2+y.val.2.2-0.31)]
    rcases le_total 0 x.val.2.1 with ha | ha <;> rcases le_total 0 y.val.2.1 with hb | hb
    · linarith [mul_le_mul h₁ h₂ hb (by linarith)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ha hb]
    · linarith [mul_nonpos_of_nonpos_of_nonneg ha hb]
    · have hl : (x.val.2.1 + y.val.2.1)^2 ≤ 0.21^2 := by nlinarith
      nlinarith [sq_nonneg (x.val.2.1-y.val.2.1)]

  have avg {x : Data} {i : Fin 4} (hi : ∀ j, x.val.1 j ≤ x.val.1 i) :
      (S x) ≤ 4*x.val.1 i := by
    calc (S x) ≤ ∑ _j : Fin 4, x.val.1 i := Finset.sum_le_sum fun j _ => hi j
         _ = _ := by simp

  have prod_le (x y : Data) (i : Fin 4) : x.val.1 i * y.val.1 i ≤ (D x) y :=
    Finset.single_le_sum (f := fun j => x.val.1 j * y.val.1 j)
      (fun j _ => mul_nonneg (x.property.1 j) (y.property.1 j)) (Finset.mem_univ i)

  /- The two vectors have a common largest entry. Their inner product
  is at least 4/25 times the product of their coordinate sums. -/
  have overlap (x y : Data) {i : Fin 4} (hx : ∀ j, x.val.1 j ≤ x.val.1 i)
      (hy : ∀ j, y.val.1 j ≤ y.val.1 i) : 0.16*(S x)*(S y) ≤ (D x) y := by
    let u := x.val.1 i * (S y) + y.val.1 i * (S x)
    have ht : u - 4*x.val.1 i*y.val.1 i ≤ (D x) y := by
      have hq : 0 ≤ ∑ j, (x.val.1 i - x.val.1 j)*(y.val.1 i - y.val.1 j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hx j)) (sub_nonneg.mpr (hy j))
      unfold u S D
      simp only [Fin.sum_univ_four] at hq ⊢
      linarith only [hq]
    have hg : 0.5*(S x)*(S y) ≤ u := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_right (avg hx) (s_pos y),
        mul_le_mul_of_nonneg_right (avg hy) (s_pos x)]
    rcases le_total (0.8*(S x)*(S y)) u with hu | hu
    · linarith only [ht, hu, prod_le x y i]
    have hp : 0 ≤ (u-0.2*(S x)*(S y))*(0.8*(S x)*(S y)-u) :=
      mul_nonneg (by linarith) (by linarith)
    have hz := sq_nonneg (x.val.1 i*(S y) - y.val.1 i*(S x))
    rcases lt_or_ge 0 ((S x)*(S y)) with he | he
    case inr => linarith [(d_nonneg x) y]
    apply le_of_mul_le_mul_right _ he
    have hk := mul_le_mul_of_nonneg_right ht he.le
    unfold u at hk hp
    linarith only [hk, hp, hz]

  have sharpened (x y : Data) {i : Fin 4} (hx : ∀ j, x.val.1 j ≤ x.val.1 i)
      (hy : ∀ j, y.val.1 j ≤ y.val.1 i) (hh : 0 ≤ x.val.2.2) (hh' : x.val.2.2 ≤ 0.155) (ht : -0.1 ≤ x.val.2.1) :
      0.225*(S y) ≤ (D x) y := by
    have hm : 0.95 ≤ (S x)*x.val.1 i := by
      have h := d_ceiling x x _ hx
      rw [d_sq] at h
      nlinarith [sq_nonneg x.val.2.1]
    have ha : 0.675 ≤ x.val.1 i := by nlinarith [(s_eq x), x.property.1 i]
    have hms : x.val.1 i ≤ (S x) := Finset.single_le_sum (f := x.val.1) (fun j _ => x.property.1 j) (Finset.mem_univ i)
    have hs : 0.9 ≤ (S x) := by nlinarith [x.property.1 i]
    have hn := avg hy
    let l := (S y) - 3*y.val.1 i
    rcases le_total l 0 with hl | hl
    · unfold l at hl
      linarith [prod_le x y i, mul_le_mul_of_nonneg_right ha (y.property.1 i)]
    have lower : ∀ j, l ≤ y.val.1 j := by
      intro j
      have he : ∑ k ∈ Finset.univ.erase j, y.val.1 k ≤ ∑ _k ∈ Finset.univ.erase j, y.val.1 i :=
        Finset.sum_le_sum fun k _ => hy k
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)] at he
      norm_num at he
      unfold l S
      linarith
    have hb : x.val.1 i*(y.val.1 i-l) ≤ ∑ k, x.val.1 k*(y.val.1 k-l) :=
      Finset.single_le_sum (f := fun k => x.val.1 k*(y.val.1 k-l))
        (fun k _ => mul_nonneg (x.property.1 k) (sub_nonneg.mpr (lower k))) (Finset.mem_univ i)
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hb
    change x.val.1 i*y.val.1 i-x.val.1 i*l ≤ (D x) y-(S x)*l at hb
    have hu := mul_le_mul_of_nonneg_right hs hl
    have hv := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (lower i))
    unfold l at hb hu hv
    linarith only [hb, hu, hv]

  have basic_gap (x y : Data) {i : Fin 4} (hx : ∀ j, x.val.1 j ≤ x.val.1 i)
      (hy : ∀ j, y.val.1 j ≤ y.val.1 i) (l m : ℝ) (hl : x.val.2.1 ≤ l) (hm : y.val.2.1 ≤ m)
      (hl' : -0.375 ≤ l) :
      0.16 - 0.64*(l+m) - 1.44*l*m + 4*x.val.2.1*y.val.2.1 ≤ (D x) y := by
    have h := overlap x y hx hy
    rw [s_eq, s_eq] at h
    have ha : 0 ≤ 0.64 + 1.44*y.val.2.1 := by nlinarith [y.property.2.2.2.1, sq_nonneg y.val.2.2]
    have hb : 0 ≤ 0.64 + 1.44*l := by linarith
    linarith only [h, mul_nonneg ha (sub_nonneg.mpr hl), mul_nonneg hb (sub_nonneg.mpr hm)]

  have mixed (x y : Data) {i : Fin 4} (hx : ∀ j, x.val.1 j ≤ x.val.1 i)
      (hy : ∀ j, y.val.1 j ≤ y.val.1 i)
      (ha : 0 ≤ x.val.2.2) (hu : x.val.2.2 ≤ 0.155) (hb : y.val.2.2 ≤ 0) :
      0.001 + 4*x.val.2.1*y.val.2.1 - 2*x.val.2.2*y.val.2.2 ≤ (D x) y := by
    have hy' := y.property.2.2.2.2
    rw [max_eq_left hb] at hy'
    have hx' := x.property.2.2.2.2
    rw [max_eq_right ha] at hx'
    have hlow : -0.631 ≤ y.val.2.2 := by nlinarith [y.property.2.2.2.1]
    have hm : -0.196 ≤ 2*x.val.2.2*y.val.2.2 := by nlinarith
    rcases le_total x.val.2.1 (-0.1) with ht | ht
    · linarith [basic_gap x y hx hy (-0.1) 0.023 ht (by linarith) (by norm_num)]
    have h := sharpened x y hx hy ha hu ht
    rw [s_eq] at h
    have ht' : x.val.2.1 ≤ 0.046 := by linarith
    have h₀ : 0 ≤ 0.9 + 4*x.val.2.1 := by linarith
    linarith [mul_le_mul_of_nonneg_left (show y.val.2.1 ≤ 0.023 by linarith) h₀]

  have base (x y : Data) {i : Fin 4} (hx : ∀ j, x.val.1 j ≤ x.val.1 i)
      (hy : ∀ j, y.val.1 j ≤ y.val.1 i) (ha : x.val.2.2 ≤ 0.155) (hb : y.val.2.2 ≤ 0.155) :
      0.001 + 4*x.val.2.1*y.val.2.1 - 2*x.val.2.2*y.val.2.2 ≤ (D x) y := by
    have ht : x.val.2.1 ≤ 0.046 := by
      have h : max 0 x.val.2.2 ≤ 0.155 := max_le (by norm_num) ha
      linarith [x.property.2.2.2.2]
    have hu : y.val.2.1 ≤ 0.046 := by
      have h : max 0 y.val.2.2 ≤ 0.155 := max_le (by norm_num) hb
      linarith [y.property.2.2.2.2]
    have hg := basic_gap x y hx hy _ _ ht hu (by norm_num)
    rcases le_total 0 x.val.2.2 with h | h <;> rcases le_total 0 y.val.2.2 with k | k
    · linarith [mul_nonneg h k]
    · exact mixed x y hx hy h ha k
    · rw [d_symm]
      linarith only [mixed y x hy hx k hb h]
    · linarith [mul_nonneg_of_nonpos_of_nonpos h k]

  let Frame := {p : (EuclideanSpace ℝ (Fin 4)) × (Fin 4 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) //
      (∑ i, p.2.1 i = 0) ∧
      (∀ i, ‖p.2.1 i‖^2 = 0.375) ∧
      (∀ i j, i ≠ j → ⟪p.2.1 i,p.2.1 j⟫ = -0.125) ∧
      (∀ i, ⟪p.2.1 i,p.2.2⟫ = 0) ∧
      (‖p.2.2‖ = 1) ∧
      (0 ≤ ⟪-p.1,p.2.2⟫) ∧
      (∀ i, ‖p.1+p.2.1 i‖^2 ≤ 0.381)}
  have normal_exists (v : Fin 4 → (EuclideanSpace ℝ (Fin 4))) (h : ∑ i, v i = 0) (b : (EuclideanSpace ℝ (Fin 4))) :
      ∃ n : (EuclideanSpace ℝ (Fin 4)), ‖n‖ = 1 ∧ (∀ i, ⟪v i,n⟫ = 0) ∧ 0 ≤ ⟪-b,n⟫ := by
    let f := fun j : Fin 3 => v j.succ
    let U := Submodule.span ℝ (Set.range f)
    have hr : finrank ℝ U ≤ 3 := by simpa [U, Set.finrank] using finrank_range_le_card (R := ℝ) f
    have hn : Uᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro he
      rw [he] at hr
      norm_num at hr
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    let n := NormedSpace.normalize w
    have hunit : ‖n‖ = 1 := NormedSpace.norm_normalize hw0
    have hmem : n ∈ Uᗮ := Uᗮ.smul_mem _ hw
    have hm : ∀ j : Fin 3, ⟪v j.succ,n⟫ = 0 := by
      intro j
      exact (Submodule.mem_orthogonal U n).mp hmem (f j) (Submodule.subset_span ⟨j,rfl⟩)
    have hall : ∀ i, ⟪v i,n⟫ = 0 := by
      intro i
      refine Fin.cases ?_ hm i
      have he := congrArg (fun x => ⟪x,n⟫) h
      simp only [Fin.sum_univ_four, inner_add_left, inner_zero_left] at he
      have h1 : ⟪v 1,n⟫ = 0 := hm 0
      have h2 : ⟪v 2,n⟫ = 0 := hm 1
      have h3 : ⟪v 3,n⟫ = 0 := hm 2
      linarith
    rcases le_total 0 ⟪-b,n⟫ with ho | ho
    · exact ⟨n,hunit,hall,ho⟩
    · exact ⟨-n, by simpa, by simp [inner_neg_right, hall], by rw [inner_neg_right]; exact neg_nonneg.mpr ho⟩

  have build_frame (p : Fin 4 → (EuclideanSpace ℝ (Fin 4))) (hp : ∀ i, ‖p i‖^2 ≤ 0.381)
      (he : ∀ i j, i ≠ j → dist (p i) (p j) = 1) :
      ∃ F : Frame, ∀ i, F.val.1 + F.val.2.1 i = p i := by
    let b := (1/4:ℝ) • ∑ i, p i
    let v := fun i => p i - b
    have hv : ∀ i, b + v i = p i := by intro i; unfold v; abel
    have hz : ∑ i, v i = 0 := by
      simp only [v, b, Fin.sum_univ_four]
      module
    have hd : ∀ i j, i ≠ j → dist (v i) (v j) = 1 := by
      intro i j hij
      simpa only [v, dist_sub_right] using he i j hij
    have hs : ∀ i, 4*‖v i‖^2 + ∑ j, ‖v j‖^2 = 3 := by
      intro i
      have hsum : ∑ j, dist (v i) (v j)^2 = 3 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), dist_self]
        have haux : ∑ j ∈ Finset.univ.erase i, dist (v i) (v j)^2 =
            ∑ _j ∈ Finset.univ.erase i, (1:ℝ) := by
          exact Finset.sum_congr rfl fun j hj => by
            rw [hd i j (Finset.mem_erase.mp hj).1.symm]; norm_num
        rw [haux, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        norm_num
      simp only [dist_eq_norm, norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← inner_sum, hz, inner_zero_right, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
      linarith
    have sq : ∀ i, ‖v i‖^2 = 0.375 := by
      intro i
      have hh : ∀ j, ‖v j‖^2 = ‖v i‖^2 := by
        intro j
        linarith [hs i, hs j]
      have haux := hs i
      simp_rw [show ∑ j, ‖v j‖^2 = 4*‖v i‖^2 by
        rw [Fin.sum_univ_four, hh 0, hh 1, hh 2, hh 3]; ring] at haux
      linarith
    have off : ∀ i j, i ≠ j → ⟪v i,v j⟫ = -0.125 := by
      intro i j hij
      have h := congrArg (fun x : ℝ => x^2) (hd i j hij)
      simp only [dist_eq_norm, norm_sub_sq_real, sq] at h
      linarith
    obtain ⟨n, hunit, hn, ho⟩ := normal_exists v hz b
    exact ⟨⟨(b,v,n),hz,sq,off,hn,hunit,ho, by simpa only [hv]⟩, hv⟩

  have resolution (F : Frame) (x y : (EuclideanSpace ℝ (Fin 4))) :
      2 * (∑ i, ⟪x,F.val.2.1 i⟫ * ⟪y,F.val.2.1 i⟫) + ⟪x,F.val.2.2⟫*⟪y,F.val.2.2⟫ = ⟪x,y⟫ := by
    let u := fun i => Real.sqrt 2 • F.val.2.1 i + (1/2:ℝ) • F.val.2.2
    have hon : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        F.property.2.2.2.1, show ∀ k, ⟪F.val.2.2,F.val.2.1 k⟫ = 0 by intro k; rw [real_inner_comm,F.property.2.2.2.1],
        real_inner_self_eq_norm_sq, norm_smul, F.property.2.2.2.2.1, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      split
      · rename_i h
        subst j
        rw [real_inner_self_eq_norm_sq, F.property.2.1]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      · rename_i h
        rw [F.property.2.2.1 i j h]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    let B := basisOfOrthonormalOfCardEqFinrank hon (by simp)
    let O := B.toOrthonormalBasis (by simpa only [B, coe_basisOfOrthonormalOfCardEqFinrank])
    have hh := O.sum_inner_mul_inner x y
    have hu : (O : Fin 4 → (EuclideanSpace ℝ (Fin 4))) = u := by
      simp only [O, Module.Basis.coe_toOrthonormalBasis, B, coe_basisOfOrthonormalOfCardEqFinrank]
    have hx : ∑ i, ⟪x,F.val.2.1 i⟫ = 0 := by rw [← inner_sum, F.property.1, inner_zero_right]
    have hy : ∑ i, ⟪y,F.val.2.1 i⟫ = 0 := by rw [← inner_sum, F.property.1, inner_zero_right]
    rw [hu] at hh
    simp only [u, show ∀ z, ⟪z,y⟫ = ⟪y,z⟫ from fun _ => real_inner_comm _ _,
      inner_add_right, real_inner_smul_right] at hh
    simp only [Fin.sum_univ_four] at hx hy hh ⊢
    rw [real_inner_comm x y] at hh
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination hh - (Real.sqrt 2 / 2 * ⟪y,F.val.2.2⟫)*hx -
      (Real.sqrt 2 / 2 * ⟪x,F.val.2.2⟫)*hy -
      (⟪x,F.val.2.1 0⟫*⟪y,F.val.2.1 0⟫ + ⟪x,F.val.2.1 1⟫*⟪y,F.val.2.1 1⟫ +
        ⟪x,F.val.2.1 2⟫*⟪y,F.val.2.1 2⟫ + ⟪x,F.val.2.1 3⟫*⟪y,F.val.2.1 3⟫)*hs

  let t (x : (EuclideanSpace ℝ (Fin 4))) := ‖x‖^2 - 0.375
  let h (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) := ⟪x,F.val.2.2⟫
  let A (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) (i : Fin 4) := 0.25 - t x + 2 * ⟪x,F.val.2.1 i⟫

  have total (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) : ∑ i, (A F) x i = 1 - 4*t x := by
    have hx : ∑ i, ⟪x,F.val.2.1 i⟫ = 0 := by rw [← inner_sum, F.property.1, inner_zero_right]
    unfold A
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hx,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring

  have deficit (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) (i : Fin 4) : (A F) x i = 1 - dist x (F.val.2.1 i)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real, F.property.2.1]
    unfold A t
    ring

  have distance (F : Frame) (x y : (EuclideanSpace ℝ (Fin 4))) :
      dist x y^2 = 1 + 4*t x*t y - 2*(h F) x*(h F) y - ∑ i, (A F) x i * (A F) y i := by
    have hx : ∑ i, ⟪x,F.val.2.1 i⟫ = 0 := by rw [← inner_sum, F.property.1, inner_zero_right]
    have hy : ∑ i, ⟪y,F.val.2.1 i⟫ = 0 := by rw [← inner_sum, F.property.1, inner_zero_right]
    have hr := (resolution F) x y
    rw [dist_eq_norm, norm_sub_sq_real]
    simp only [A, t, h, Fin.sum_univ_four] at hx hy hr ⊢
    linear_combination 2*hr + (1.25 - 2*‖y‖^2)*hx + (1.25 - 2*‖x‖^2)*hy

  have vertical (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) : ((h F) x)^2 ≤ 0.375 + t x := by
    have he := abs_real_inner_le_norm x F.val.2.2
    rw [F.property.2.2.2.2.1, mul_one] at he
    unfold t h
    nlinarith [sq_abs ⟪x,F.val.2.2⟫, abs_nonneg ⟪x,F.val.2.2⟫]

  have center_min (F : Frame) (i : Fin 4) : 0.619 ≤ (A F) (-F.val.1) i := by
    rw [deficit, dist_eq_norm, neg_sub_left, norm_neg, add_comm (F.val.2.1 i) F.val.1]
    linarith [F.property.2.2.2.2.2.2 i]

  have center_norm (F : Frame) : ‖F.val.1‖^2 ≤ 0.006 := by
    have h₀ := (total F) (-F.val.1)
    simp only [Fin.sum_univ_four, t, norm_neg] at h₀
    linarith [(center_min F) 0,(center_min F) 1,(center_min F) 2,(center_min F) 3]

  have center_max (F : Frame) (i : Fin 4) : (A F) (-F.val.1) i ≤ 0.643 := by
    have hh : (A F) (-F.val.1) i - 0.619 ≤ ∑ k, ((A F) (-F.val.1) k - 0.619) :=
      Finset.single_le_sum (f := fun j => (A F) (-F.val.1) j - 0.619)
        (fun j _ => sub_nonneg.mpr ((center_min F) j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, (total F), Finset.sum_const] at hh
    norm_num [t] at hh
    linarith [sq_nonneg ‖F.val.1‖]

  have upper (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) (hx : ∀ i, 0 ≤ (A F) x i) (hb : ‖F.val.1+x‖^2 ≤ 0.381) :
      t x ≤ 0.023 + 0.146 * max 0 ((h F) x) := by
    have hp : 0 ≤ (h F) (-F.val.1) := F.property.2.2.2.2.2.1
    have hu : (h F) (-F.val.1) ≤ 0.078 := by
      have h₁ := (vertical F) (-F.val.1)
      unfold t at h₁
      rw [norm_neg] at h₁
      nlinarith [(center_norm F)]
    have hmax : 0 ≤ max 0 ((h F) x) := le_max_left _ _
    have hmul := mul_le_mul (le_max_right 0 ((h F) x)) hu hp hmax
    have hsum : ∑ i, (A F) x i * (A F) (-F.val.1) i ≤ (1 - 4*t x)*0.643 := by
      rw [← (total F), Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((center_max F) i) (hx i)
    have he := (distance F) x (-F.val.1)
    rw [dist_eq_norm, sub_neg_eq_add, add_comm x F.val.1] at he
    rcases le_total (t x) 0 with ht | ht
    · linarith
    · have hlow : -0.375 ≤ t (-F.val.1) := by unfold t; linarith [sq_nonneg ‖-F.val.1‖]
      linarith only [hmax, hb, hmul, hsum, he, mul_le_mul_of_nonneg_left hlow ht]

  /- Package the identities at a point relative to the centroid. -/
  let data (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) (hb : ‖F.val.1+x‖^2 ≤ 0.381) (hx : ∀ i, dist x (F.val.2.1 i) ≤ 1) :
      Data := by
    have hA : ∀ i, 0 ≤ (A F) x i := by
      intro i
      rw [deficit]
      nlinarith [hx i, dist_nonneg (x := x) (y := F.val.2.1 i)]
    refine ⟨((A F) x, t x, (h F) x), hA, (total F) x, ?_, (vertical F) x, (upper F) x hA hb⟩
    have he := (distance F) x x
    rw [dist_self] at he
    simp_rw [sq]
    linarith

  /- Color the high cap separately, and the remainder by a nearest anchor. -/
  have exact_colors (F : Frame) :
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x y : (EuclideanSpace ℝ (Fin 4)), ‖F.val.1+x‖^2 ≤ 0.381 → ‖F.val.1+y‖^2 ≤ 0.381 →
        (∀ i, dist x (F.val.2.1 i) ≤ 1) → (∀ i, dist y (F.val.2.1 i) ≤ 1) →
        f x = f y → dist x y ^ 2 ≤ 0.999 := by
    classical
    have hsel : ∀ x : (EuclideanSpace ℝ (Fin 4)), ∃ i, ∀ j, (A F) x j ≤ (A F) x i := by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ ((A F) x) Finset.univ_nonempty
      exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
    choose g hg using hsel
    refine ⟨fun x => if 0.155 ≤ (h F) x then Fin.last 4 else (g x).castSucc, ?_⟩
    intro x y hx hy hxa hya he
    let X := (data F) x hx hxa
    let Y := (data F) y hy hya
    have hbound : 0.001 + 4*X.val.2.1*Y.val.2.1 - 2*X.val.2.2*Y.val.2.2 ≤ (D X) Y := by
      by_cases a : 0.155 ≤ (h F) x <;> by_cases b : 0.155 ≤ (h F) y
      · exact (cap X) Y a b
      · simp only [a,b, ↓reduceIte] at he
        exact ((g y).castSucc_lt_last.ne he.symm).elim
      · simp only [a,b, ↓reduceIte] at he
        exact ((g x).castSucc_lt_last.ne he).elim
      · have hij : g x = g y := by simpa [a,b] using he
        exact (base X) Y (hg x) (by rw [hij]; exact hg y) (le_of_not_ge a) (le_of_not_ge b)
    change 0.001 + 4*t x*t y - 2*(h F) x*(h F) y ≤ ∑ i, (A F) x i * (A F) y i at hbound
    linarith only [hbound, (distance F) x y]

  /- Four points with all six lengths close to one are uniformly close to
  a regular tetrahedron inside the very same closed enclosing ball. -/
  have approximate :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, ‖p i‖^2 ≤ 0.381) →
        (∀ i j, i ≠ j → 1-δ < dist (p i) (p j) ∧ dist (p i) (p j) ≤ 1) →
        ∃ q : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, ‖q i‖^2 ≤ 0.381) ∧
          (∀ i j, i ≠ j → dist (q i) (q j) = 1) ∧
          ∀ i, dist (p i) (q i) ≤ 0.00001 := by
    by_contra! hn
    let ε := fun n : ℕ => (1/2:ℝ)^n
    have he : ∀ n, 0 < ε n := by intro n; unfold ε; positivity
    choose p hb hd hbad using fun n => hn (ε n) (he n)
    have hmem : ∀ n, p n ∈ closedBall (0 : Fin 4 → (EuclideanSpace ℝ (Fin 4))) 1 := by
      intro n
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
      intro i
      nlinarith [hb n i]
    obtain ⟨q, _, φ, hm, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
    have ht' : ∀ i, Tendsto (fun n => p (φ n) i) atTop (𝓝 (q i)) := tendsto_pi_nhds.mp ht
    have hε : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp hm.tendsto_atTop
    have hbq : ∀ i, ‖q i‖^2 ≤ 0.381 := fun i =>
      le_of_tendsto ((ht' i).norm.pow 2) (Eventually.of_forall fun n => hb (φ n) i)
    have heq : ∀ i j, i ≠ j → dist (q i) (q j) = 1 := by
      intro i j hij
      have hlim := (ht' i).dist (ht' j)
      apply le_antisymm
      · exact le_of_tendsto hlim (Eventually.of_forall fun n => (hd (φ n) i j hij).2)
      · have hlow : 1-0 ≤ dist (q i) (q j) :=
          le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hε) hlim
            (Eventually.of_forall fun n => (hd (φ n) i j hij).1.le)
        simpa using hlow
    have hclose : ∀ᶠ n in atTop, ∀ i, dist (p (φ n) i) (q i) < 0.00001 :=
      eventually_all.mpr fun i => Metric.tendsto_nhds.mp (ht' i) _ (by norm_num)
    obtain ⟨n, hn⟩ := hclose.exists
    obtain ⟨i, hi⟩ := hbad (φ n) q hbq heq
    exact (hn i).asymm hi

  /- A contraction of 1/10000 towards the anchor centroid absorbs errors
  of 1/100000 in the positions of the four anchors. -/
  have contract (F : Frame) (x : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖^2 ≤ 0.381)
      (ha : ∀ i, dist x (F.val.1 + F.val.2.1 i) ≤ 1.00001) :
      ‖F.val.1 + (0.9999:ℝ) • (x-F.val.1)‖^2 ≤ 0.381 ∧
        ∀ i, dist ((0.9999:ℝ) • (x-F.val.1)) (F.val.2.1 i) ≤ 1 := by
    have h₁ : ‖(0.9999:ℝ)‖ = 0.9999 := by norm_num
    have h₂ : ‖(0.0001:ℝ)‖ = 0.0001 := by norm_num
    constructor
    · have hs := Real.sq_sqrt (show (0:ℝ) ≤ 0.381 by norm_num)
      have hp := Real.sqrt_nonneg 0.381
      have hxb : ‖F.val.1‖ ≤ Real.sqrt 0.381 := by nlinarith [(center_norm F), norm_nonneg F.val.1]
      have hxx : ‖x‖ ≤ Real.sqrt 0.381 := by nlinarith [norm_nonneg x]
      have hu : ‖F.val.1 + (0.9999:ℝ) • (x-F.val.1)‖ ≤ Real.sqrt 0.381 := by
        rw [show F.val.1 + (0.9999:ℝ) • (x-F.val.1) = (0.9999:ℝ) • x + (0.0001:ℝ) • F.val.1 by module]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, h₁, h₂]
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hs.le
    · intro i
      have hi : ‖F.val.2.1 i‖ ≤ 0.62 := by nlinarith [F.property.2.1 i]
      have h := ha i
      rw [dist_eq_norm] at h ⊢
      rw [show (0.9999:ℝ) • (x-F.val.1) - F.val.2.1 i =
        (0.9999:ℝ) • (x-(F.val.1+F.val.2.1 i)) - (0.0001:ℝ) • F.val.2.1 i by module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, h₁, h₂]
      linarith

  /- The enclosing and anchor balls alone suffice for a uniform coloring. -/
  have near_colors :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, ‖p i‖^2 ≤ 0.381) →
        (∀ i j, i ≠ j → 1-δ < dist (p i) (p j) ∧ dist (p i) (p j) ≤ 1) →
        ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x y : (EuclideanSpace ℝ (Fin 4)), ‖x‖^2 ≤ 0.381 → ‖y‖^2 ≤ 0.381 →
          (∀ i, dist x (p i) ≤ 1) → (∀ i, dist y (p i) ≤ 1) →
          f x = f y → dist x y ≤ 1-δ := by
    obtain ⟨ε, he, happ⟩ := approximate
    let δ := min ε 0.0001
    have hδε : δ ≤ ε := min_le_left _ _
    have hδ : δ ≤ 0.0001 := min_le_right _ _
    refine ⟨δ, lt_min he (by norm_num), ?_⟩
    intro p hp hdist
    obtain ⟨q, hq, hedges, hnear⟩ := happ p hp (by
      intro i j hij
      obtain ⟨h, h'⟩ := hdist i j hij
      exact ⟨by linarith, h'⟩)
    obtain ⟨F, hf⟩ := build_frame q hq hedges
    obtain ⟨f, hcol⟩ := (exact_colors F)
    have ha : ∀ z : (EuclideanSpace ℝ (Fin 4)), (∀ i, dist z (p i) ≤ 1) → ∀ i, dist z (F.val.1 + F.val.2.1 i) ≤ 1.00001 := by
      intro z hz i
      rw [hf]
      linarith only [hz i, hnear i, dist_triangle z (p i) (q i)]
    refine ⟨fun x => f ((0.9999:ℝ) • (x-F.val.1)), ?_⟩
    intro x y hx hy hxp hyp heq
    obtain ⟨hx', hxa⟩ := contract F x hx (ha x hxp)
    obtain ⟨hy', hya⟩ := contract F y hy (ha y hyp)
    have h := hcol _ _ hx' hy' hxa hya heq
    rw [dist_smul₀, dist_sub_right, show ‖(0.9999:ℝ)‖ = 0.9999 by norm_num] at h
    nlinarith only [hδ, h]

  have normalized_dist {d : ℝ} (hd : 0 < d) (c x y : (EuclideanSpace ℝ (Fin 4))) :
      dist (d⁻¹ • (x-c)) (d⁻¹ • (y-c)) = dist x y / d := by
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

  obtain ⟨δ, hδ, h⟩ := near_colors
  refine ⟨δ, hδ, ?_⟩
  rintro s c d r hd hr hb hu ⟨p, hp, he⟩
  let L := fun x => d⁻¹ • (x-c)
  have hL : ∀ x ∈ s, ‖L x‖^2 ≤ 0.381 := by
    intro x hx
    have h0 : L c = 0 := by simp [L]
    rw [← dist_zero_right (L x), ← h0]
    unfold L
    rw [normalized_dist hd, div_pow, div_le_iff₀ (by positivity)]
    exact hb x hx
  have hdist : ∀ x ∈ s, ∀ i, dist (L x) (L (p i)) ≤ 1 := by
    intro x hx i
    unfold L
    rw [normalized_dist hd, div_le_iff₀ hd, one_mul]
    exact hu x hx _ (hp i)
  obtain ⟨f, hf⟩ := h (fun i => L (p i)) (fun i => hL _ (hp i)) (by
    intro i j hij
    refine ⟨?_, hdist _ (hp i) j⟩
    unfold L
    rw [normalized_dist hd, lt_div_iff₀ hd]
    exact hr.trans_lt (he i j hij))
  refine ⟨fun x => f (L x), ?_⟩
  intro x hx y hy heq
  have hc := hf _ _ (hL x hx) (hL y hy) (hdist _ hx) (hdist _ hy) heq
  unfold L at hc
  rw [normalized_dist hd, div_le_iff₀ hd] at hc
  exact hc.trans hr

end Tetra

/-!
# Nearly equilateral diameter triangles near a supporting hyperplane

Normalize the diameter to one and place the triangle centroid at zero.
For a limiting equilateral triangle v with normal plane spanned by n,w,
let h and k be a point's coordinates along n and w, where h ≥ 0.
Write t = ‖x‖² - 1/3 and Aᵢ = 1 - dist(x,vᵢ)². We have

  dist(x,y)² = 1 + 3 t(x)t(y) - 2 (h(x)h(y) + k(x)k(y)) - A(x) · A(y).

Suppose every point is within 1-η of some anchor. Give points with
|k| ≥ 1.3 max(t,0) + η²/10000 two colors according to the sign of k.
Give the remaining points three colors according to the largest Aᵢ.
The scalar estimates below ensure that each color has distances strictly
less than one. Compactness of the space of bad pairs supplies a common
margin for small perturbations of the triangle and the supporting plane.

If a near-tetrahedron coloring theorem is available, apply it when the
assumed η fails, by adjoining the exceptional point as a fourth vertex.
-/

namespace Triangle
open scoped RealInnerProductSpace
open Module Metric Filter Topology
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4000 in
theorem uniform_triangle {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ) (p : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (n : (EuclideanSpace ℝ (Fin 4))),
      0 < d → (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) → (∀ i, p i ∈ s) →
      (∀ i j, i ≠ j → (1-δ)*d ≤ dist (p i) (p j)) →
      ‖n‖ = 1 → (∀ x ∈ s, -δ*d ≤ ⟪x-p 0,n⟫) → (∀ i, ⟪p i-p 0,n⟫ ≤ δ*d) →
      (∀ x ∈ s, ∃ i, dist x (p i) ≤ (1-η)*d) →
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ (1-δ)*d := by
  let Data (η : ℝ) := {p : (Fin 3 → ℝ) × (ℝ) × (ℝ) × (ℝ) //
      (∀ i, 0 ≤ p.1 i) ∧
      (∀ i, p.1 i ≤ 1) ∧
      (∑ i, p.1 i = 1-3*p.2.1) ∧
      (η ≤ 1-3*p.2.1) ∧
      (-1/3 ≤ p.2.1) ∧
      (0 ≤ p.2.2.1) ∧
      (3*p.2.1*(1-p.2.1) ≤ p.2.2.1^2+p.2.2.2^2) ∧
      (|p.2.2.2| ≤ 1)}
  let D {η : ℝ} (x y : Data η) := ∑ i, x.val.1 i * y.val.1 i

  have nonneg {η : ℝ} (x y : Data η) : 0 ≤ (D x) y :=
    Finset.sum_nonneg fun i _ => mul_nonneg (x.property.1 i) (y.property.1 i)

  have mid {η : ℝ} (x y : Data η) (i : Fin 3) : x.val.1 i * y.val.1 i ≤ (D x) y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (x.property.1 j) (y.property.1 j)) (Finset.mem_univ i)

  have avg {η : ℝ} (x : Data η) {i : Fin 3} (hi : ∀ j, x.val.1 j ≤ x.val.1 i) : 1-3*x.val.2.1 ≤ 3*x.val.1 i := by
    rw [← x.property.2.2.1, Fin.sum_univ_three]
    linarith [hi 0, hi 1, hi 2]

  have common {η : ℝ} (x y : Data η) {i : Fin 3} (hi : ∀ j, x.val.1 j ≤ x.val.1 i) (hj : ∀ j, y.val.1 j ≤ y.val.1 i)
      (he : 0 < η) : η^2 ≤ 9*(D x) y := by
    have h := mul_le_mul (x.property.2.2.2.1.trans ((avg x) hi)) (y.property.2.2.2.1.trans ((avg y) hj)) he.le
      (mul_nonneg (by norm_num) (x.property.1 i))
    nlinarith only [h, (mid x) y i]

  have neg {η : ℝ} (x y : Data η) (hx : x.val.2.1 ≤ 0) (hy : y.val.2.1 ≤ 0) :
      4*x.val.2.1*y.val.2.1 ≤ (D x) y := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x.val.1 Finset.univ_nonempty
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ y.val.1 Finset.univ_nonempty
    have h₁ : ∀ k, x.val.1 k ≤ x.val.1 i := fun k => hi k (Finset.mem_univ _)
    have h₂ : ∀ k, y.val.1 k ≤ y.val.1 j := fun k => hj k (Finset.mem_univ _)
    by_cases he : i = j
    · subst j
      have ha : -2*x.val.2.1 ≤ x.val.1 i := by linarith [(avg x) h₁, x.property.2.2.2.2.1]
      have hb : -2*y.val.2.1 ≤ y.val.1 i := by linarith [(avg y) h₂, y.property.2.2.2.2.1]
      nlinarith only [mul_le_mul ha hb (by linarith) (x.property.1 i), (mid x) y i]
    have aux (a b c : Fin 3) (ht : x.val.1 a + x.val.1 b + x.val.1 c = 1-3*x.val.2.1)
        (hu : y.val.1 a + y.val.1 b + y.val.1 c = 1-3*y.val.2.1)
        (hd : (D x) y = x.val.1 a*y.val.1 a + x.val.1 b*y.val.1 b + x.val.1 c*y.val.1 c)
        (hac : x.val.1 c ≤ x.val.1 a) (hba : y.val.1 a ≤ y.val.1 b) (hbc : y.val.1 c ≤ y.val.1 b) :
        4*x.val.2.1*y.val.2.1 ≤ (D x) y := by
      have ha : -3*x.val.2.1 ≤ x.val.1 b + x.val.1 c := by linarith [x.property.2.1 a]
      have hb : -3*y.val.2.1 ≤ y.val.1 a + y.val.1 c := by linarith [y.property.2.1 b]
      nlinarith only [hd, mul_le_mul ha hb (by linarith) (add_nonneg (x.property.1 b) (x.property.1 c)),
        mul_le_mul_of_nonneg_right hac (y.property.1 a), mul_le_mul_of_nonneg_left hba (x.property.1 b),
        mul_le_mul_of_nonneg_left hbc (x.property.1 b), mul_nonneg (x.property.1 a) (y.property.1 a),
        mul_nonneg (x.property.1 c) (y.property.1 c), mul_nonneg_of_nonpos_of_nonpos hx hy]
    obtain ⟨k, hk⟩ : ∃ k, ({i,j,k} : Finset (Fin 3)) = Finset.univ ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
    have hs (f : Fin 3 → ℝ) : f i + f j + f k = ∑ l, f l := by
      rw [← hk.1, Finset.sum_insert (by simp [he, hk.2.1]), Finset.sum_insert (by simp [hk.2.2]),
        Finset.sum_singleton, add_assoc]
    exact aux i j k ((hs x.val.1).trans x.property.2.2.1) ((hs y.val.1).trans y.property.2.2.1)
      (hs (fun l => x.val.1 l*y.val.1 l)).symm (h₁ k) (h₂ i) (h₂ k)

  have cap {η : ℝ} (x y : Data η) {e : ℝ} (he : 0 < e)
      (hx : 1.3*max x.val.2.1 0 + e ≤ |x.val.2.2.2|) (hy : 1.3*max y.val.2.1 0 + e ≤ |y.val.2.2.2|)
      (hs : 0 ≤ x.val.2.2.2*y.val.2.2.2) :
      3*x.val.2.1*y.val.2.1 < (D x) y + 2*(x.val.2.2.1*y.val.2.2.1+x.val.2.2.2*y.val.2.2.2) := by
    have hh := mul_nonneg x.property.2.2.2.2.2.1 y.property.2.2.2.2.2.1
    have h : 1.3*max x.val.2.1 0 * (1.3*max y.val.2.1 0) < x.val.2.2.2*y.val.2.2.2 := by
      rw [← abs_of_nonneg hs, abs_mul]
      exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith)
        (by have := le_max_right x.val.2.1 0; linarith) (by have := le_max_right y.val.2.1 0; linarith)
    rcases le_total 0 x.val.2.1 with a | a <;> rcases le_total 0 y.val.2.1 with b | b
    · rw [max_eq_left a, max_eq_left b] at h
      nlinarith only [h, hh, (nonneg x) y, mul_nonneg a b]
    · rw [max_eq_right b] at h
      nlinarith only [h, hh, (nonneg x) y, mul_nonpos_of_nonneg_of_nonpos a b]
    · rw [max_eq_right a] at h
      nlinarith only [h, hh, (nonneg x) y, mul_nonpos_of_nonpos_of_nonneg a b]
    · rw [max_eq_right a] at h
      nlinarith only [h, hh, (neg x) y a b, mul_nonneg_of_nonpos_of_nonpos a b]

  have tall {η : ℝ} (x : Data η) {e : ℝ} (he : 0 < e) (hη : 0 < η)
      (hx : |x.val.2.2.2| ≤ 1.3*max x.val.2.1 0 + e) (ha : 10*e ≤ x.val.2.1) :
      2*x.val.2.1 ≤ x.val.2.2.1 ∧ |x.val.2.2.2| ≤ 1.4*x.val.2.1 := by
    have hp : 0 ≤ x.val.2.1 := by linarith
    rw [max_eq_left hp] at hx
    have hu : |x.val.2.2.2| ≤ 1.4*x.val.2.1 := by linarith
    have hh : (2*x.val.2.1)^2 ≤ x.val.2.2.1^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg x.val.2.2.2) hu 2
      rw [sq_abs] at h
      nlinarith only [h, x.property.2.2.2.2.2.2.1, mul_nonneg hp (show 0 ≤ 1-3*x.val.2.1 by linarith [x.property.2.2.2.1]), sq_nonneg x.val.2.1]
    exact ⟨le_of_sq_le_sq hh x.property.2.2.2.2.2.1, hu⟩

  have small {η : ℝ} (x y : Data η) (he : 0 < η)
      (hx : |x.val.2.2.2| ≤ 1.3*max x.val.2.1 0 + η^2/10000) (ha : x.val.2.1 ≤ 10*(η^2/10000))
      (hd : η^2 ≤ 9*(D x) y) :
      3*x.val.2.1*y.val.2.1 < (D x) y + 2*(x.val.2.2.1*y.val.2.2.1+x.val.2.2.2*y.val.2.2.2) := by
    have hk : |x.val.2.2.2| ≤ 14*(η^2/10000) := by
      have ht : max x.val.2.1 0 ≤ 10*(η^2/10000) := max_le ha (by positivity)
      linarith
    have h := mul_le_mul hk y.property.2.2.2.2.2.2.2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    have h' := (abs_le.mp h).1
    have hm := mul_nonneg x.property.2.2.2.2.2.1 y.property.2.2.2.2.2.1
    have hd' : 3*x.val.2.1*y.val.2.1 ≤ 3/4*(D x) y + 10*(η^2/10000) := by
      rcases le_total 0 x.val.2.1 with a|a <;> rcases le_total 0 y.val.2.1 with b|b
      · nlinarith only [mul_le_mul ha (show y.val.2.1 ≤ 1/3 by linarith [y.property.2.2.2.1]) b (by positivity), (nonneg x) y]
      · nlinarith only [mul_nonpos_of_nonneg_of_nonpos a b, (nonneg x) y, sq_nonneg η]
      · nlinarith only [mul_nonpos_of_nonpos_of_nonneg a b, (nonneg x) y, sq_nonneg η]
      · linarith [(neg x) y a b, sq_nonneg η]
    linarith [sq_pos_of_pos he]

  have base {η : ℝ} (x y : Data η) {i : Fin 3} (hi : ∀ j, x.val.1 j ≤ x.val.1 i) (hj : ∀ j, y.val.1 j ≤ y.val.1 i)
      (he : 0 < η) (hx : |x.val.2.2.2| ≤ 1.3*max x.val.2.1 0 + η^2/10000)
      (hy : |y.val.2.2.2| ≤ 1.3*max y.val.2.1 0 + η^2/10000) :
      3*x.val.2.1*y.val.2.1 < (D x) y + 2*(x.val.2.2.1*y.val.2.2.1+x.val.2.2.2*y.val.2.2.2) := by
    rcases le_total x.val.2.1 (10*(η^2/10000)) with a | a
    · exact (small x) y he hx a ((common x) y hi hj he)
    rcases le_total y.val.2.1 (10*(η^2/10000)) with b | b
    · have h := (small y) x he hy b ((common y) x hj hi he)
      rw [show (D y) x = (D x) y by unfold D; simp only [mul_comm]] at h
      linarith only [h]
    obtain ⟨hh, hk⟩ := (tall x) (by positivity) he hx a
    obtain ⟨hh', hk'⟩ := (tall y) (by positivity) he hy b
    have hp : 0 < x.val.2.1 := lt_of_lt_of_le (by positivity) a
    have hq : 0 < y.val.2.1 := lt_of_lt_of_le (by positivity) b
    have h := mul_le_mul hk hk' (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    nlinarith only [(abs_le.mp h).1, mul_le_mul hh hh' (by positivity) x.property.2.2.2.2.2.1, mul_pos hp hq, (nonneg x) y]

  let t (x : (EuclideanSpace ℝ (Fin 4))) := ‖x‖^2 - 1/3
  let A (v : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (x : (EuclideanSpace ℝ (Fin 4))) (i : Fin 3) := 1 - dist x (v i)^2
  let threshold (η : ℝ) (x : (EuclideanSpace ℝ (Fin 4))) := 1.3 * max (t x) 0 + η^2/10000

  let Frame (v : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (n w : (EuclideanSpace ℝ (Fin 4))) : Prop :=
      (∑ i, v i = 0) ∧
      (∀ i j, i ≠ j → dist (v i) (v j) = 1) ∧
      (‖n‖ = 1) ∧
      (‖w‖ = 1) ∧
      (⟪n,w⟫ = 0) ∧
      (∀ i, ⟪v i,n⟫ = 0) ∧
      (∀ i, ⟪v i,w⟫ = 0)
  have square {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (l : Fin 3) : ‖v l‖^2 = 1/3 := by
    have hd := F.2.1
    have hz := F.1
    have hs : ∀ i, 3*‖v i‖^2 + ∑ j, ‖v j‖^2 = 2 := by
      intro i
      have hsum : ∑ j, dist (v i) (v j)^2 = 2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), dist_self]
        have haux : ∑ j ∈ Finset.univ.erase i, dist (v i) (v j)^2 =
            ∑ _j ∈ Finset.univ.erase i, (1:ℝ) := by
          exact Finset.sum_congr rfl fun j hj => by
            rw [hd i j (Finset.mem_erase.mp hj).1.symm]; norm_num
        rw [haux, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        norm_num
      simp only [dist_eq_norm, norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← inner_sum, hz, inner_zero_right, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
      linarith
    have sq : ∀ i, ‖v i‖^2 = 1/3 := by
      intro i
      have hh : ∀ j, ‖v j‖^2 = ‖v i‖^2 := by
        intro j
        linarith [hs i, hs j]
      have haux := hs i
      simp_rw [show ∑ j, ‖v j‖^2 = 3*‖v i‖^2 by
        rw [Fin.sum_univ_three, hh 0, hh 1, hh 2]; ring] at haux
      linarith
    exact sq l

  have off {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (i j : Fin 3) (h : i ≠ j) : ⟪v i,v j⟫ = -1/6 := by
    have he := congrArg (fun d : ℝ => d^2) (F.2.1 i j h)
    simp only [dist_eq_norm, norm_sub_sq_real, (square F)] at he
    linarith

  have resolution {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (x y : (EuclideanSpace ℝ (Fin 4))) :
      2 * (∑ i, ⟪x,v i⟫ * ⟪y,v i⟫) + ⟪x,n⟫*⟪y,n⟫ + ⟪x,w⟫*⟪y,w⟫ = ⟪x,y⟫ := by
    let u : Fin 4 → (EuclideanSpace ℝ (Fin 4)) := ![v 0 - v 1, Real.sqrt 3 • v 2, n, w]
    have hv : ⟪v 0-v 1,v 2⟫ = 0 := by
      rw [inner_sub_left, (off F) 0 2 (by decide), (off F) 1 2 (by decide), sub_self]
    have hv' : ⟪v 2,v 0-v 1⟫ = 0 := by rw [real_inner_comm, hv]
    have hn : ‖v 0-v 1‖ = 1 := by rw [← dist_eq_norm]; exact F.2.1 0 1 (by decide)
    have hnv : ∀ i, ⟪n,v i⟫ = 0 := by intro i; rw [real_inner_comm,F.2.2.2.2.2.1]
    have hwv : ∀ i, ⟪w,v i⟫ = 0 := by intro i; rw [real_inner_comm,F.2.2.2.2.2.2]
    have hwn : ⟪w,n⟫ = 0 := by rw [real_inner_comm,F.2.2.2.2.1]
    have hvn : ⟪v 0-v 1,n⟫ = 0 := by rw [inner_sub_left,F.2.2.2.2.2.1,F.2.2.2.2.2.1,sub_self]
    have hvw : ⟪v 0-v 1,w⟫ = 0 := by rw [inner_sub_left,F.2.2.2.2.2.2,F.2.2.2.2.2.2,sub_self]
    have hnv' : ⟪n,v 0-v 1⟫ = 0 := by rw [real_inner_comm,hvn]
    have hwv' : ⟪w,v 0-v 1⟫ = 0 := by rw [real_inner_comm,hvw]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hon : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [u, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn, hv, hv', hnv, hwv, hwn, hvn, hvw, hnv', hwv',
          F.2.2.2.2.2.1, F.2.2.2.2.2.2, F.2.2.2.2.1, F.2.2.1, F.2.2.2.1, (square F), norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    let B := basisOfOrthonormalOfCardEqFinrank hon (by simp)
    let O := B.toOrthonormalBasis (by simpa only [B, coe_basisOfOrthonormalOfCardEqFinrank])
    have hh := O.sum_inner_mul_inner x y
    have hu : (O : Fin 4 → (EuclideanSpace ℝ (Fin 4))) = u := by
      simp only [O, Module.Basis.coe_toOrthonormalBasis, B, coe_basisOfOrthonormalOfCardEqFinrank]
    have hx : ∑ i, ⟪x,v i⟫ = 0 := by rw [← inner_sum, F.1, inner_zero_right]
    have hy : ∑ i, ⟪y,v i⟫ = 0 := by rw [← inner_sum, F.1, inner_zero_right]
    rw [hu] at hh
    simp only [Fin.sum_univ_three] at hx hy ⊢
    simp only [Fin.sum_univ_four, show u 0 = v 0 - v 1 from rfl, show u 1 = Real.sqrt 3 • v 2 from rfl,
      show u 2 = n from rfl, show u 3 = w from rfl, inner_sub_right,
      inner_sub_left, real_inner_smul_right, real_inner_smul_left] at hh
    have he : ∀ z : (EuclideanSpace ℝ (Fin 4)), ⟪z,y⟫ = ⟪y,z⟫ := fun _ => real_inner_comm _ _
    simp only [he] at hh
    rw [real_inner_comm x y] at hh
    linear_combination hh - (⟪x,v 2⟫*⟪y,v 2⟫)*hs +
      (⟪y,v 0⟫ + ⟪y,v 1⟫)*hx - ⟪x,v 2⟫*hy

  have deficit {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (x : (EuclideanSpace ℝ (Fin 4))) (i : Fin 3) :
      A v x i = 1/3 - t x + 2*⟪x,v i⟫ := by
    unfold A t
    rw [dist_eq_norm, norm_sub_sq_real, (square F)]
    ring

  have total {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (x : (EuclideanSpace ℝ (Fin 4))) :
      ∑ i, A v x i = 1-3*t x := by
    simp only [(deficit F), Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
      F.1, inner_zero_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring

  have distance {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (x y : (EuclideanSpace ℝ (Fin 4))) :
      dist x y^2 = 1 + 3*t x*t y - 2*(⟪x,n⟫*⟪y,n⟫+⟪x,w⟫*⟪y,w⟫) - ∑ i, A v x i * A v y i := by
    have hx : ∑ i, ⟪x,v i⟫ = 0 := by rw [← inner_sum, F.1, inner_zero_right]
    have hy : ∑ i, ⟪y,v i⟫ = 0 := by rw [← inner_sum, F.1, inner_zero_right]
    have hr := (resolution F) x y
    rw [dist_eq_norm, norm_sub_sq_real]
    simp only [(deficit F), t, Fin.sum_univ_three] at hx hy hr ⊢
    linear_combination 2*hr + (4/3 - 2*‖y‖^2)*hx + (4/3 - 2*‖x‖^2)*hy

  let data {v : Fin 3 → (EuclideanSpace ℝ (Fin 4))} {n w : (EuclideanSpace ℝ (Fin 4))} (F : Frame v n w) (η : ℝ) (x : (EuclideanSpace ℝ (Fin 4)))
      (hx : ∀ i, dist x (v i) ≤ 1) (hs : η ≤ 1-3*t x) (hh : 0 ≤ ⟪x,n⟫) : Data η := by
    refine ⟨(A v x,t x,⟪x,n⟫,⟪x,w⟫),?_,?_,(total F) x,hs,?_,hh,?_,?_⟩
    · intro i
      unfold A
      nlinarith [hx i, (show 0 ≤ dist x (v i) from dist_nonneg)]
    · intro i
      unfold A
      linarith [sq_nonneg (dist x (v i))]
    · unfold t
      linarith [sq_nonneg ‖x‖]
    · have hp : ∀ i, 0 ≤ A v x i := by
        intro i
        unfold A
        nlinarith [hx i, (show 0 ≤ dist x (v i) from dist_nonneg)]
      have h := (distance F) x x
      have h' := (total F) x
      rw [dist_self] at h
      simp only [Fin.sum_univ_three] at h h'
      nlinarith only [h, congrArg (fun z : ℝ => z^2) h',
        mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2), mul_nonneg (hp 1) (hp 2)]
    · have h := abs_real_inner_le_norm x w
      rw [F.2.2.2.1, mul_one] at h
      have hp : ∀ i, 0 ≤ A v x i := by
        intro i
        unfold A
        nlinarith [hx i, (show 0 ≤ dist x (v i) from dist_nonneg)]
      have ht : 0 ≤ 1 - 3*t x := by rw [← (total F)]; exact Finset.sum_nonneg fun i _ => hp i
      unfold t at ht
      exact h.trans (by nlinarith)

  /- A candidate counterexample to a uniform gap. Each condition is closed. -/
  let Bad (η δ : ℝ) (q : ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)))) : Prop :=
    let v := q.1
    let n := q.2.1
    let w := q.2.2.1
    let x := q.2.2.2.1
    let y := q.2.2.2.2
    (∑ i, v i) = 0 ∧
    (∀ i j, i ≠ j → 1-δ ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ 1) ∧
    ‖n‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪n,w⟫ = 0 ∧
    (∀ i, |⟪v i,n⟫| ≤ δ) ∧ (∀ i, ⟪v i,w⟫ = 0) ∧
    (∀ i, dist x (v i) ≤ 1) ∧ (∀ i, dist y (v i) ≤ 1) ∧
    (∃ i, η ≤ A v x i) ∧ (∃ i, η ≤ A v y i) ∧
    -δ ≤ ⟪x,n⟫ ∧ -δ ≤ ⟪y,n⟫ ∧ 1-δ ≤ dist x y ∧
    ((threshold η x ≤ |⟪x,w⟫| ∧ threshold η y ≤ |⟪y,w⟫| ∧ 0 ≤ ⟪x,w⟫*⟪y,w⟫) ∨
     (|⟪x,w⟫| ≤ threshold η x ∧ |⟪y,w⟫| ≤ threshold η y ∧
       ∃ i, (∀ j, A v x j ≤ A v x i) ∧ ∀ j, A v y j ≤ A v y i))

  have impossible {η : ℝ} (he : 0 < η) (q : ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)))) (h : Bad η 0 q) : False := by
    rcases q with ⟨v,n,w,x,y⟩
    change Bad η 0 (v,n,w,x,y) at h
    simp only [Bad, sub_zero, neg_zero, abs_nonpos_iff] at h
    obtain ⟨hz,hd,hn,hw,hnw,hvn,hvw,hx,hy,hs,hu,ha,hb,hxy,h⟩ := h
    have F : Frame v n w :=
      ⟨hz,fun i j hij => (hd i j hij).2.antisymm (hd i j hij).1,hn,hw,hnw,hvn,hvw⟩
    have sep (z : (EuclideanSpace ℝ (Fin 4))) (h : ∀ i, dist z (v i) ≤ 1) (a : ∃ i, η ≤ A v z i) : η ≤ 1-3*t z := by
      rw [← (total F)]
      obtain ⟨i,hi⟩ := a
      refine hi.trans (Finset.single_le_sum ?_ (Finset.mem_univ i))
      intro j _
      unfold A
      nlinarith [h j, (show 0 ≤ dist z (v j) from dist_nonneg)]
    let X := (data F) η x hx (sep x hx hs) ha
    let Y := (data F) η y hy (sep y hy hu) hb
    have H : 3*X.val.2.1*Y.val.2.1 < (D X) Y + 2*(X.val.2.2.1*Y.val.2.2.1+X.val.2.2.2*Y.val.2.2.2) := by
      rcases h with ⟨a,b,c⟩|⟨a,b,i,d,e⟩
      · exact (cap X) Y (e := η^2/10000) (by positivity) a b c
      · exact (base X) Y d e he a b
    change 3*t x*t y < (∑ i, A v x i * A v y i) + 2*(⟪x,n⟫*⟪y,n⟫+⟪x,w⟫*⟪y,w⟫) at H
    nlinarith only [H, (distance F) x y, hxy]

  have closed_bad (η : ℝ) : IsClosed {z : ℝ × ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4))) | Bad η z.1 z.2} := by
    simp only [Bad, threshold, t, A, Set.ofPred_and, Set.ofPred_or, Set.ofPred_forall, Set.ofPred_exists]
    repeat' first
      | apply IsClosed.inter
      | apply IsClosed.union
      | apply isClosed_iInter; intro i
      | apply isClosed_iUnion_of_finite; intro i
      | apply isClosed_eq <;> fun_prop
      | apply isClosed_le <;> fun_prop

  have uniform {η : ℝ} (he : 0 < η) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ q : ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4))), ‖q‖ ≤ 2 → ¬Bad η δ q := by
    by_contra! hn
    let ε := fun n : ℕ => (1/2:ℝ)^n
    have hpos : ∀ n, 0 < ε n := by intro n; unfold ε; positivity
    choose q hq hbad using fun n => hn (ε n) (hpos n)
    have hmem : ∀ n, q n ∈ closedBall (0 : ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)))) 2 := by
      intro n
      rw [mem_closedBall, dist_zero_right]
      exact hq n
    obtain ⟨p, _, φ, hm, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
    have hε : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp hm.tendsto_atTop
    exact impossible he p ((closed_bad η).mem_of_tendsto (hε.prodMk_nhds ht)
      (Eventually.of_forall fun n => hbad (φ n)))

  have complement (v : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (n : (EuclideanSpace ℝ (Fin 4))) (hz : ∑ i, v i = 0) :
      ∃ w : (EuclideanSpace ℝ (Fin 4)), ‖w‖ = 1 ∧ ⟪n,w⟫ = 0 ∧ ∀ i, ⟪v i,w⟫ = 0 := by
    let f : Fin 3 → (EuclideanSpace ℝ (Fin 4)) := ![n,v 0,v 1]
    let U := Submodule.span ℝ (Set.range f)
    have hr : finrank ℝ U ≤ 3 := by simpa [U, Set.finrank] using finrank_range_le_card (R := ℝ) f
    have hn : Uᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro he
      rw [he] at hr
      norm_num at hr
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    let w := NormedSpace.normalize a
    have hunit : ‖w‖ = 1 := NormedSpace.norm_normalize ha0
    have hmem : w ∈ Uᗮ := Uᗮ.smul_mem _ ha
    have hm : ∀ j : Fin 3, ⟪f j,w⟫ = 0 := by
      intro j
      exact (Submodule.mem_orthogonal U w).mp hmem (f j) (Submodule.subset_span ⟨j,rfl⟩)
    refine ⟨w,hunit,hm 0,?_⟩
    have h₀ : ⟪v 0,w⟫ = 0 := hm 1
    have h₁ : ⟪v 1,w⟫ = 0 := hm 2
    have he := congrArg (fun z => ⟪z,w⟫) hz
    simp only [Fin.sum_univ_three, inner_add_left, inner_zero_left, h₀, h₁, zero_add] at he
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact he

  have unit_radius (v : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (hz : ∑ i, v i = 0) (x : (EuclideanSpace ℝ (Fin 4))) (hx : ∀ i, dist x (v i) ≤ 1) :
      ‖x‖ ≤ 1 := by
    have h : ∑ i, ‖x-v i‖ ≤ ∑ _i : Fin 3, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← dist_eq_norm]
      exact hx i
    have h' := (norm_sum_le _ _).trans h
    rw [Finset.sum_sub_distrib, hz, sub_zero, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, nsmul_eq_mul] at h'
    norm_num at h'
    linarith

  have colors {η : ℝ} (he : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (n : (EuclideanSpace ℝ (Fin 4))), (∑ i, v i) = 0 →
        (∀ i j, i ≠ j → 1-δ ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ 1) →
        ‖n‖ = 1 → (∀ i, |⟪v i,n⟫| ≤ δ) →
        ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x y : (EuclideanSpace ℝ (Fin 4)), (∀ i, dist x (v i) ≤ 1) → (∀ i, dist y (v i) ≤ 1) →
          (∃ i, η ≤ A v x i) → (∃ i, η ≤ A v y i) → -δ ≤ ⟪x,n⟫ → -δ ≤ ⟪y,n⟫ →
          f x = f y → dist x y ≤ 1-δ := by
    classical
    obtain ⟨δ,hδ,hun⟩ := uniform he
    refine ⟨δ,hδ,?_⟩
    intro v n hz hd hn hvn
    obtain ⟨w, hw, hnw, hvw⟩ := complement v n hz
    have hsel : ∀ x : (EuclideanSpace ℝ (Fin 4)), ∃ i, ∀ j, A v x j ≤ A v x i := by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (A v x) Finset.univ_nonempty
      exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
    choose g hg using hsel
    let c : (EuclideanSpace ℝ (Fin 4)) → Fin 3 ⊕ Bool := fun x =>
      if threshold η x ≤ |⟪x,w⟫| then Sum.inr (decide (0 ≤ ⟪x,w⟫)) else Sum.inl (g x)
    let e : (Fin 3 ⊕ Bool) ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun x => e (c x), ?_⟩
    intro x y hx hy hs hu ha hb hcol
    have hc := e.injective hcol
    have hv : ‖v‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
      intro i
      apply unit_radius v hz
      intro j
      by_cases h : i = j
      · rw [h, dist_self]; norm_num
      · exact (hd i j h).2
    have hq : ‖((v,n,w,x,y) : ((Fin 3 → (EuclideanSpace ℝ (Fin 4))) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4))))‖ ≤ 2 := by
      simp only [Prod.norm_def, max_le_iff, hn, hw]
      have hx' := unit_radius v hz x hx
      have hy' := unit_radius v hz y hy
      constructor
      · linarith
      · exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    by_contra! h
    refine hun (v,n,w,x,y) hq ⟨hz,hd,hn,hw,hnw,hvn,hvw,hx,hy,hs,hu,ha,hb,h.le,?_⟩
    by_cases a : threshold η x ≤ |⟪x,w⟫| <;> by_cases b : threshold η y ≤ |⟪y,w⟫|
    · refine Or.inl ⟨a,b,?_⟩
      by_cases p : 0 ≤ ⟪x,w⟫ <;> by_cases q : 0 ≤ ⟪y,w⟫
      · exact mul_nonneg p q
      · simp [c,a,b,p,q] at hc
      · simp [c,a,b,p,q] at hc
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge p) (le_of_not_ge q)
    · simp [c,a,b] at hc
    · simp [c,a,b] at hc
    · have hij : g x = g y := by simpa [c,a,b] using hc
      exact Or.inr ⟨le_of_not_ge a,le_of_not_ge b,g x,hg x,by rw [hij]; exact hg y⟩

  have normalized_dist {d : ℝ} (hd : 0 < d) (c x y : (EuclideanSpace ℝ (Fin 4))) :
      dist (d⁻¹ • (x-c)) (d⁻¹ • (y-c)) = dist x y / d := by
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

  obtain ⟨ε,hε,h⟩ := colors he
  refine ⟨ε/2,by positivity,?_⟩
  intro s d p n hd hu hp hh hn hs ht hc
  let c := (1/3:ℝ) • ∑ i, p i
  let L := fun x : (EuclideanSpace ℝ (Fin 4)) => d⁻¹ • (x-c)
  let v := fun i => L (p i)
  have hz : ∑ i, v i = 0 := by
    simp only [v,L,c,Fin.sum_univ_three]
    module
  have hdist (x y : (EuclideanSpace ℝ (Fin 4))) : dist (L x) (L y) = dist x y / d := normalized_dist hd c x y
  have hv (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ s) (i : Fin 3) : dist (L x) (v i) ≤ 1 := by
    unfold v
    rw [hdist, div_le_iff₀ hd, one_mul]
    exact hu x hx _ (hp i)
  have hpair : ∀ i j, i ≠ j → 1-ε ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ 1 := by
    intro i j hij
    refine ⟨?_,hv _ (hp i) j⟩
    unfold v
    rw [hdist, le_div_iff₀ hd]
    linarith only [hh i j hij, mul_pos hε hd]
  have hlo (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ s) : -ε ≤ ⟪L x,n⟫ := by
    unfold L c
    rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hd, Fin.sum_univ_three,
      inner_sub_left, real_inner_smul_left, inner_add_left, inner_add_left]
    have h₀ := hs x hx
    have h₁ := ht 1
    have h₂ := ht 2
    simp only [inner_sub_left] at h₀ h₁ h₂
    linarith only [h₀,h₁,h₂,mul_pos hε hd]
  have hvn : ∀ i, |⟪v i,n⟫| ≤ ε := by
    intro i
    refine abs_le.mpr ⟨hlo _ (hp i),?_⟩
    unfold v L c
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_iff₀ hd, Fin.sum_univ_three,
      inner_sub_left, real_inner_smul_left, inner_add_left, inner_add_left]
    have h₀ := ht i
    have h₁ := hs _ (hp 1)
    have h₂ := hs _ (hp 2)
    simp only [inner_sub_left] at h₀ h₁ h₂
    linarith only [h₀,h₁,h₂,mul_pos hε hd]
  have hsep (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ s) : ∃ i, η ≤ A v (L x) i := by
    obtain ⟨i,hi⟩ := hc x hx
    have ha : dist (L x) (v i) ≤ 1-η := by
      unfold v
      rw [hdist, div_le_iff₀ hd]
      exact hi
    refine ⟨i,?_⟩
    unfold A
    nlinarith [hv x hx i, (show 0 ≤ dist (L x) (v i) from dist_nonneg)]
  obtain ⟨f,hf⟩ := h v n hz hpair hn hvn
  refine ⟨fun x => f (L x),?_⟩
  intro x hx y hy heq
  have hxy := hf _ _ (hv x hx) (hv y hy) (hsep x hx) (hsep y hy) (hlo x hx) (hlo y hy) heq
  rw [hdist,div_le_iff₀ hd] at hxy
  linarith only [hxy,mul_pos hε hd]

end Triangle

open scoped RealInnerProductSpace
/-- One absolute tolerance works for a nearly regular tetrahedron or a
nearly exposed equilateral triangle at the diameter scale. -/
theorem anchor_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (c : (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, dist x c ^ 2 ≤ 0.381*d^2) →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      ((∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → (1-δ)*d ≤ dist (p i) (p j)) ∨
       (∃ (p : Fin 3 → (EuclideanSpace ℝ (Fin 4))) (n : (EuclideanSpace ℝ (Fin 4))), (∀ i, p i ∈ s) ∧
        (∀ i j, i ≠ j → (1-δ)*d ≤ dist (p i) (p j)) ∧
        ‖n‖ = 1 ∧ (∀ x ∈ s, -δ*d ≤ ⟪x-p 0,n⟫) ∧ (∀ i, ⟪p i-p 0,n⟫ ≤ δ*d))) →
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ (1-δ)*d := by
  obtain ⟨α, hα, hfour⟩ := Tetra.uniform_four
  obtain ⟨β, hβ, hthree⟩ := Triangle.uniform_triangle hα
  let δ := min (α/2) β
  have ha : δ < α := (min_le_left _ _).trans_lt (by linarith)
  have hb : δ ≤ β := min_le_right _ _
  refine ⟨δ,lt_min (by positivity) hβ,?_⟩
  intro s c d hd hball hu h
  have ha' : (1-α)*d < (1-δ)*d := mul_lt_mul_of_pos_right (by linarith) hd
  have hb' : (1-β)*d ≤ (1-δ)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have aux (p : Fin 4 → (EuclideanSpace ℝ (Fin 4))) (hp : ∀ i, p i ∈ s)
      (he : ∀ i j, i ≠ j → (1-α)*d < dist (p i) (p j)) :
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ (1-δ)*d := by
    obtain ⟨f,hf⟩ := hfour s c d ((1-α)*d) hd le_rfl hball hu ⟨p,hp,he⟩
    exact ⟨f,fun x hx y hy hxy => (hf x hx y hy hxy).trans ha'.le⟩
  rcases h with ⟨p,hp,he⟩|⟨p,n,hp,he,hn,hs,ht⟩
  · exact aux p hp fun i j hij => ha'.trans_le (he i j hij)
  by_cases hc : ∀ x ∈ s, ∃ i, dist x (p i) ≤ (1-α)*d
  · obtain ⟨f,hf⟩ := hthree s d p n hd hu hp
      (fun i j hij => hb'.trans (he i j hij)) hn
      (fun x hx => (show -β*d ≤ -δ*d from mul_le_mul_of_nonneg_right (neg_le_neg hb) hd.le).trans (hs x hx))
      (fun i => (ht i).trans (mul_le_mul_of_nonneg_right hb hd.le)) hc
    exact ⟨f,fun x hx y hy hxy => (hf x hx y hy hxy).trans hb'⟩
  push Not at hc
  obtain ⟨x,hx,hx'⟩ := hc
  let q : Fin 4 → (EuclideanSpace ℝ (Fin 4)) := Fin.cons x p
  have hq : ∀ i, q i ∈ s := by
    intro i
    refine Fin.cases hx ?_ i
    exact fun j => hp j
  apply aux q hq
  intro i
  refine Fin.cases ?_ ?_ i
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact fun h => (h rfl).elim
    · exact fun k _ => hx' k
  · intro j k
    refine Fin.cases ?_ ?_ k
    · intro _
      rw [dist_comm]
      exact hx' j
    · intro l hne
      exact ha'.trans_le (he j l (fun e => hne (congrArg Fin.succ e)))


end Anchor

/-- The remaining finite test, with a fixed tolerance for both anchor exclusions. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (s W : Finset E) (c : E) (d r R : ℝ) (ι : Type) (_ : Fintype ι)
      (p : ι → E) (w : ι → ℝ),
    0 < d → r < d → (1-δ)*d ≤ r → 0.99999999*d ≤ r →
    W.card ≤ 5 → (∀ z, ∃ x ∈ W, 0.5549*d < dist x z) →
    (∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, dist x y ≤ d) →
    0.31*d^2 < R^2 → R^2 < 0.37867975*d^2 →
    (∀ x ∈ s ∪ W, dist x c ≤ R) → (∀ i, p i ∈ s ∪ W ∧ dist (p i) c = R) →
    AffineIndependent ℝ p → Fintype.card ι ≤ 5 → (∀ i, 0 < w i) → ∑ i, w i = 1 → ∑ i, w i • p i = c →
    (∀ x ∈ s, 0.3846*d < dist x c) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (d-r)/4 < dist x y) →
    (∀ t ⊂ s, ∃ f : E → Fin 5, ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) →
    (∀ x ∈ s,
      (∃ g : Fin 5 → E, Function.Injective g ∧ ∀ i, g i ∈ s ∧ r < dist x (g i)) ∧
      (∀ y ∈ s, x ≠ y → ∃ z ∈ s, r < dist x z ∧ dist y z ≤ r)) →
    (¬ ∃ q : Fin 4 → E, (∀ i, q i ∈ s ∪ W) ∧
      ∀ i j, i ≠ j → (1-η)*d ≤ dist (q i) (q j)) →
    (¬ ∃ (q : Fin 3 → E) (n : E), (∀ i, q i ∈ s ∪ W) ∧
      (∀ i j, i ≠ j → (1-η)*d ≤ dist (q i) (q j)) ∧
      ‖n‖ = 1 ∧ (∀ x ∈ s ∪ W, -η*d ≤ ⟪x-q 0,n⟫) ∧ (∀ i, ⟪q i-q 0,n⟫ ≤ η*d)) →
    (∀ x : E, x ≠ c → ∃ y ∈ s, ∃ z ∈ s, r < dist y z ∧
      dist y x^2 < dist y c^2 + dist x c^2 + 0.504*d*dist x c ∧
      dist z x^2 < dist z c^2 + dist x c^2 + 0.504*d*dist x c) →
    (∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, 0.98*d ≤ dist x y →
      ¬ ∃ v : ℕ → E, v 5 = v 0 ∧ ∀ i < 5, v i ∈ s ∪ W ∧
        0.9985*d ≤ dist x (v i) ∧ 0.9985*d ≤ dist y (v i) ∧
        0.999*d ≤ dist (v i) (v (i+1))) →
    ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r

/-- A uniform diameter gap in the low circumradius range. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  ∀ (s : Finset E) (c w : E) (d : ℝ), 0 < d → 0.5549*d < dist w c →
    (∀ x ∈ s, dist x c ^2 ≤ 0.31*d^2) → (∀ x ∈ s, dist x w ≤ d) →
    ∃ f : E → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ 0.999999*d

theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R2.H3 := by
  classical
  rintro test low S hbounded hn hlo ⟨c,q,hq,hball⟩
  obtain ⟨η,hη,anchors⟩ := Anchor.anchor_bound
  obtain ⟨δ,hδ,paint⟩ := test η hη
  let d := diam S
  have hd : 0 < d := diam_pos hn hbounded
  obtain ⟨W, hW, hcard, hres⟩ := support_points hd hlo
  let ε := min (min δ η) 0.00000001
  have hε : 0 < ε := lt_min (lt_min hδ hη) (by norm_num)
  let r := (1-ε)*d
  have hr : r < d := by unfold r; nlinarith
  have hεr : (1-ε)*d ≤ r := le_rfl
  have h₁ : (1-δ)*d ≤ r := by
    have : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith
  have h₂ : (1-η)*d ≤ r := by
    have : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  have h₃ : 0.99999999*d ≤ r := by
    have : ε ≤ 0.00000001 := min_le_right _ _
    nlinarith
  have h₀ : 0.999*d ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  apply separated_lift hbounded hr0 hr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs hnet
    have ht : ∀ t ⊂ s, ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r := by
      intro t ht
      exact ih t ht (fun _ hx => hs (ht.1 hx))
        (fun x hx y hy => hnet x (ht.1 hx) y (ht.1 hy))
    by_contra bad
    have hg := critical_graph hr0 bad ht
    have hmem : ∀ x ∈ s ∪ W, x ∈ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hs h
      · exact hW h
    have hu : ∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, dist x y ≤ d :=
      fun x hx y hy => dist_le_diam_of_mem hbounded (hmem x hx) (hmem y hy)
    have hc : ∀ x ∈ s ∪ W, dist x c ^ 2 < 0.381*d^2 := by
      intro x hx
      have hl := hball x (hmem x hx)
      unfold d
      linarith only [hl, hq]
    have lift : ∀ q : ℝ, q ≤ r → ¬ ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, f x = f y → dist x y ≤ q := by
      rintro q hq ⟨f,hf⟩
      exact bad ⟨f,fun _ hx _ hy he =>
        (hf _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy) he).trans hq⟩
    obtain ⟨u,hu',_⟩ := hres c
    obtain ⟨z,R,hcover,opt,hz⟩ := min_ball (s ∪ W) ⟨u,Finset.mem_union_right _ hu'⟩
    obtain ⟨ι,fi,p,w,hp,hi,hpos,hm,hb⟩ := eq_pos_convex_span_of_mem_convexHull hz
    have hL : 0.31*d^2 < R^2 := by
      by_contra! h
      obtain ⟨v,hv,hv'⟩ := hres z
      obtain ⟨f,hf⟩ := low s z v d hd hv'
        (fun x hx => (pow_le_pow_left₀ dist_nonneg (hcover x (Finset.mem_union_left W hx)) 2).trans h)
        (fun x hx => hu x (Finset.mem_union_left W hx) v (Finset.mem_union_right s hv))
      exact bad ⟨f,fun x hx y hy he => (hf x hx y hy he).trans (by linarith)⟩
    have hU : R^2 < 0.37867975*d^2 := by
      by_contra! h
      apply lift _ (show 0.9999999*d ≤ r by linarith)
      apply Upper.high _ d hd hu
      intro y
      obtain ⟨x,hx,hxy⟩ := opt y
      have hR : 0 ≤ R := dist_nonneg.trans (hcover u (Finset.mem_union_right _ hu'))
      exact ⟨x,hx,h.trans (pow_le_pow_left₀ hR hxy 2)⟩
    have hB (x) (hx : x ∈ s ∪ W) : dist x z ^2 ≤ 0.37868*d^2 := by
      have H := pow_le_pow_left₀ dist_nonneg (hcover _ hx) 2
      nlinarith
    have hK : Fintype.card ι ≤ 5 := by
      apply hi.card_le_finrank_succ.trans
      simpa using Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (Set.range p)))
    apply bad
    refine paint s W z d r R ι fi p w hd hr h₁ h₃ hcard hres hu hL hU hcover
      (fun i => hp ⟨i,rfl⟩) hi hK hpos hm hb ?_ hnet ht hg ?_ ?_
      (escape hd h₀ bad (fun x hx => hB x (Finset.mem_union_left W hx))) ?_
    · intro x hx
      obtain ⟨g,_,hg'⟩ := (hg x hx).1
      obtain ⟨hy,hxy⟩ := hg' 0
      have H : dist (g 0) z < 0.61539*d := by
        nlinarith only [hB _ (Finset.mem_union_left W hy),hd,dist_nonneg (x := g 0) (y := z)]
      linarith only [hd,h₃,hxy,H,dist_triangle x z (g 0),dist_comm z (g 0)]
    · exact fun h => lift _ h₂ (anchors _ c _ hd (fun x hx => (hc x hx).le) hu (.inl h))
    · exact fun h => lift _ h₂ (anchors _ c _ hd (fun x hx => (hc x hx).le) hu (.inr h))
    · rintro x hx y hy hxy ⟨v,hv,he⟩
      exact no_five hd hB hx hy hxy v hv he

end OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R1
