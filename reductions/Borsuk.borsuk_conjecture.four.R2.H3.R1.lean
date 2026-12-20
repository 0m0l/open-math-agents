import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2
import Mathlib

/-!
# Finite critical configurations in the intermediate circumradius band

The two remaining tests concern finite point sets in four dimensions.
Join points at distance greater than r, where r approaches the diameter
scale d from below. Each test asks for a positive, uniform gap on its own
class. The smaller gap works for both.

The support set W has at most five points by Helly's theorem. They witness
the lower radius bound to within 0.0001d. They need not belong to the
critical graph. A finite internal net and a separated subcover transfer the
coloring back to the original bounded set.

Only deletion-minimal obstructions need be tested. Each vertex has at least
five neighbors, no two open neighborhoods are comparable, and every vertex
lies outside the ball of radius 0.38d about the enclosing center. Two
weighted variance estimates restrict the common neighbors of pairs and
triples. A tetrahedron of long edges, when present, gives four anchors
whose 0.93d balls cover both the graph and the support.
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

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The slack in the weighted variance inequality is the squared norm of
the weighted sum relative to the specified center. -/
lemma five_variance (x y u v w c : E) (a b : ℝ) :
    a^2 * dist x y ^ 2 +
      b^2 * (dist u v ^ 2 + dist u w ^ 2 + dist v w ^ 2) +
      a*b * (dist x u ^ 2 + dist x v ^ 2 + dist x w ^ 2 +
        dist y u ^ 2 + dist y v ^ 2 + dist y w ^ 2) ≤
    (2*a+3*b) * (a*(dist x c ^ 2 + dist y c ^ 2) +
      b*(dist u c ^ 2 + dist v c ^ 2 + dist w c ^ 2)) := by
  have h := sq_nonneg ‖a • ((x-c)+(y-c)) + b • ((u-c)+(v-c)+(w-c))‖
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm] at h ⊢
  linear_combination h

/-- Two points with three common neighbors satisfy this pair of weighted
bounds. The first controls the distance between the original two points,
and the second controls the spread of their common neighbors. -/
lemma five_bounds {s : Finset E} {c : E} {d r : ℝ}
    (hd : 0 < d) (hr : 0.999*d ≤ r)
    (hball : ∀ x ∈ s, dist x c ^ 2 ≤ 0.381*d^2)
    {x y u v w : E} (hx : x ∈ s) (hy : y ∈ s) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (hxu : r < dist x u) (hxv : r < dist x v) (hxw : r < dist x w)
    (hyu : r < dist y u) (hyv : r < dist y v) (hyw : r < dist y w) :
    (r < dist u v → r < dist u w → r < dist v w → dist x y ≤ 0.62*d) ∧
    (r < dist x y → 0.98*d < dist u v → 0.98*d < dist u w → dist v w ≤ 0.98*d) := by
  have far : ∀ z : ℝ, r < z → 0.998*d^2 ≤ z^2 := by
    intro z hz
    nlinarith [sq_nonneg d]
  have close : ∀ z : ℝ, 0.98*d < z → 0.9604*d^2 ≤ z^2 := by
    intro z hz
    nlinarith
  have h1 := far _ hxu
  have h2 := far _ hxv
  have h3 := far _ hxw
  have h4 := far _ hyu
  have h5 := far _ hyv
  have h6 := far _ hyw
  have ex := hball x hx
  have ey := hball y hy
  have eu := hball u hu
  have ev := hball v hv
  have ew := hball w hw
  constructor
  · intro huv huw hvw
    by_contra! h
    have hh : 0.3844*d^2 ≤ dist x y ^ 2 := by nlinarith only [hd, h]
    have ht := five_variance x y u v w c 2 3
    norm_num at ht
    linarith [far _ huv, far _ huw, far _ hvw, sq_pos_of_pos hd]
  · intro hxy huv huw
    by_contra! hvw
    have ht := five_variance x y u v w c 1 2
    norm_num at ht
    linarith [far _ hxy, close _ huv, close _ huw, close _ hvw, sq_pos_of_pos hd]

end Geometry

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

section Anchors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma anchor_variance (z a b u v c : E) :
    2*(dist z a ^ 2 + dist z b ^ 2 + dist z u ^ 2 + dist z v ^ 2) +
    4*(dist a b ^ 2 + dist a u ^ 2 + dist a v ^ 2 + dist b u ^ 2 +
      dist b v ^ 2 + dist u v ^ 2) ≤
    9*(dist z c ^ 2 + 2*(dist a c ^ 2 + dist b c ^ 2 + dist u c ^ 2 + dist v c ^ 2)) := by
  have h := sq_nonneg ‖(z-c) + (2:ℝ) • ((a-c)+(b-c)+(u-c)+(v-c))‖
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_comm] at h ⊢
  linear_combination h

/-- A tetrahedron with six long edges gives a 0.93d cover of the whole ball
by the four balls about its vertices. -/
lemma near_four {s : Finset E} {c : E} {d r : ℝ} (hd : 0 < d) (hr : 0.999*d ≤ r)
    (hball : ∀ x ∈ s, dist x c ^ 2 ≤ 0.381*d^2)
    (p : Fin 4 → E) (hp : ∀ i, p i ∈ s) (hedge : ∀ i j, i ≠ j → r < dist (p i) (p j)) :
    ∀ z ∈ s, ∃ i, dist z (p i) ≤ 0.93*d := by
  intro z hz
  by_contra! hh
  have far : ∀ i j, i ≠ j → 0.998*d^2 ≤ dist (p i) (p j)^2 := by
    intro i j h
    nlinarith [hedge i j h]
  have hz' : ∀ i, 0.8649*d^2 ≤ dist z (p i)^2 := by
    intro i
    nlinarith [hh i]
  have hb : ∀ i, dist (p i) c ^ 2 ≤ 0.381*d^2 := fun i => hball _ (hp i)
  linarith only [anchor_variance z (p 0) (p 1) (p 2) (p 3) c,
    hball z hz, hb 0, hb 1, hb 2, hb 3, hz' 0, hz' 1, hz' 2, hz' 3, sq_pos_of_pos hd,
    far 0 1 (by decide), far 0 2 (by decide), far 0 3 (by decide),
    far 1 2 (by decide), far 1 3 (by decide), far 2 3 (by decide)]
end Anchors

/-- The critical graph has no tetrahedron of long edges. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (s W : Finset (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4)) (d r : ℝ),
    0 < d → r < d → (1-δ)*d ≤ r → 0.999*d ≤ r →
    W.card ≤ 5 → (∀ z, ∃ w ∈ W, 0.5549*d < dist w z) →
    (∀ x ∈ s ∪ W, dist x c ^ 2 < 0.381*d^2) →
    (∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, dist x y ≤ d) →
    (∀ x ∈ s, 0.38*d < dist x c) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (d-r)/4 < dist x y) →
    (∀ x ∈ s,
      (∃ g : Fin 5 → EuclideanSpace ℝ (Fin 4),
        Function.Injective g ∧ ∀ i, g i ∈ s ∧ r < dist x (g i)) ∧
      (∀ y ∈ s, x ≠ y → ∃ z ∈ s, r < dist x z ∧ dist y z ≤ r)) →
    (∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s,
      r < dist x u → r < dist x v → r < dist x w →
      r < dist y u → r < dist y v → r < dist y w →
      (r < dist u v → r < dist u w → r < dist v w → dist x y ≤ 0.62*d) ∧
      (r < dist x y → 0.98*d < dist u v → 0.98*d < dist u w → dist v w ≤ 0.98*d)) →
    (∀ t ⊂ s, ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
      ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) →
    (¬ ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
      ∀ i j, i ≠ j → r < dist (p i) (p j)) →
    ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r

/-- The critical graph contains a tetrahedron of long edges. Its vertices
also cover the support points and critical vertices at radius 0.93d. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (s W : Finset (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4)) (d r : ℝ),
    0 < d → r < d → (1-δ)*d ≤ r → 0.999*d ≤ r →
    W.card ≤ 5 → (∀ z, ∃ w ∈ W, 0.5549*d < dist w z) →
    (∀ x ∈ s ∪ W, dist x c ^ 2 < 0.381*d^2) →
    (∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, dist x y ≤ d) →
    (∀ x ∈ s, 0.38*d < dist x c) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (d-r)/4 < dist x y) →
    (∀ x ∈ s,
      (∃ g : Fin 5 → EuclideanSpace ℝ (Fin 4),
        Function.Injective g ∧ ∀ i, g i ∈ s ∧ r < dist x (g i)) ∧
      (∀ y ∈ s, x ≠ y → ∃ z ∈ s, r < dist x z ∧ dist y z ≤ r)) →
    (∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s,
      r < dist x u → r < dist x v → r < dist x w →
      r < dist y u → r < dist y v → r < dist y w →
      (r < dist u v → r < dist u w → r < dist v w → dist x y ≤ 0.62*d) ∧
      (r < dist x y → 0.98*d < dist u v → 0.98*d < dist u w → dist v w ≤ 0.98*d)) →
    (∀ t ⊂ s, ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
      ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r) →
    (∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
      (∀ i j, i ≠ j → r < dist (p i) (p j)) ∧
      ∀ z ∈ s ∪ W, ∃ i, dist z (p i) ≤ 0.93*d) →
    ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r

theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R2.H3 := by
  classical
  rintro ⟨δ₁, hδ₁, test₁⟩ ⟨δ₂, hδ₂, test₂⟩ S hb hn hlo ⟨c, q, hq, hball⟩
  let d := diam S
  have hd : 0 < d := diam_pos hn hb
  obtain ⟨W, hW, hcard, hres⟩ := support_points hd hlo
  let δ := min (min δ₁ δ₂) 0.001
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hδa : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 0.001 := min_le_right _ _
  let r := (1-δ)*d
  have hr : r < d := by unfold r; nlinarith
  have h1 : (1-δ₁)*d ≤ r := by unfold r; nlinarith
  have h2 : (1-δ₂)*d ≤ r := by unfold r; nlinarith
  have h3 : 0.999*d ≤ r := by unfold r; nlinarith
  have hr0 : 0 ≤ r := by linarith
  apply separated_lift hb hr0 hr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs hsep
    have hsub : ∀ t ⊂ s, ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ t, ∀ y ∈ t, f x = f y → dist x y ≤ r := by
      intro t ht
      exact ih t ht (fun _ hx => hs (ht.1 hx))
        (fun x hx y hy => hsep x (ht.1 hx) y (ht.1 hy))
    by_contra bad
    have graph := critical_graph hr0 bad hsub
    have hmem : ∀ x ∈ s ∪ W, x ∈ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hs h
      · exact hW h
    have hdist : ∀ x ∈ s ∪ W, ∀ y ∈ s ∪ W, dist x y ≤ d :=
      fun x hx y hy => dist_le_diam_of_mem hb (hmem x hx) (hmem y hy)
    have hmax : ∀ x ∈ s ∪ W, dist x c ^ 2 < 0.381*d^2 := by
      intro x hx
      have hl := hball x (hmem x hx)
      unfold d
      linarith only [hl, hq]
    have hcenter : ∀ x ∈ s, dist x c ^ 2 ≤ 0.381*d^2 :=
      fun x hx => (hmax x (Finset.mem_union_left _ hx)).le
    have hmin : ∀ x ∈ s, 0.38*d < dist x c := by
      intro x hx
      obtain ⟨g, _, hg⟩ := (graph x hx).1
      obtain ⟨hy, hxy⟩ := hg 0
      have hupper : dist (g 0) c ≤ 0.618*d := by
        nlinarith only [hcenter _ hy, hd, dist_nonneg (x := g 0) (y := c)]
      linarith only [hxy, h3, hupper, hd, dist_triangle x c (g 0), dist_comm c (g 0)]
    have spread := fun x hx y hy u hu v hv w hw =>
      five_bounds hd h3 hcenter (x := x) hx (y := y) hy (u := u) hu (v := v) hv (w := w) hw
    apply bad
    by_cases htet : ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → r < dist (p i) (p j)
    · obtain ⟨p, hp, hedges⟩ := htet
      refine test₂ s W c d r hd hr h2 h3 hcard hres hmax hdist hmin hsep graph spread hsub
        ⟨p, hp, hedges, ?_⟩
      exact near_four hd h3 (fun x hx => (hmax x hx).le) p
        (fun i => Finset.mem_union_left _ (hp i)) hedges
    · exact test₁ s W c d r hd hr h1 h3 hcard hres hmax hdist hmin hsep graph spread hsub htet
end OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R1
