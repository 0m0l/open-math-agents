import OMAStatements.S_mo_98088
import Mathlib

open OMA.S_mo_98088
open scoped InnerProductSpace

namespace OMA_Helpers

variable {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)

lemma lower (T : Tree n s) (z : Fin n → Point d) (h : feasible W w z T)
    (y : Fin s → Point d) (x : Point d) :
    total (fun i => ⟪p i, z i⟫_ℝ) T - ⟪x, total z T⟫_ℝ ≤ cost W w p y T x := by
  have edge (x v q : Point d) (t : ℝ) (ht : ‖q‖ ≤ t) :
      ⟪v, q⟫_ℝ - ⟪x, q⟫_ℝ ≤ t * dist x v := by
    rw [← inner_sub_left, dist_comm, dist_eq_norm, mul_comm t]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  induction T generalizing x with
  | tip i => exact edge x (p i) (z i) _ h
  | fork j l r hl hr =>
    rw [feasible] at h
    have e := edge x (y j) _ _ h.1
    simp only [total, inner_add_right] at e
    simp only [total, inner_add_right, cost]
    linarith only [e, hl h.2.1 (y j), hr h.2.2 (y j)]

lemma net {a b δ : ℝ} (hd : 0 < δ) :
    ∃ grid : Finset (Point d), ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ := by
  classical
  have hc : IsCompact {v : Point d | inBox a b v} := by
    have eq : {v : Point d | inBox a b v} =
        (WithLp.toLp 2) '' (Set.Icc (fun _ : Fin d => a) (fun _ => b)) := by
      ext v
      constructor
      · intro h
        exact ⟨v.ofLp, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
      · rintro ⟨u, h, rfl⟩ i
        exact ⟨h.1 i, h.2 i⟩
    rw [eq]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  obtain ⟨t, ht, hfin, hcov⟩ := hc.finite_cover_balls hd
  refine ⟨hfin.toFinset, fun v hv => ?_⟩
  obtain ⟨g, hg, hgv⟩ := Set.mem_iUnion₂.mp (hcov hv)
  exact ⟨g, hfin.mem_toFinset.mpr hg, (dist_comm _ _).le.trans (Metric.mem_ball.mp hgv).le⟩

lemma approx (root : Point d) (family : Finset (Tree n s)) (hf : family.Nonempty)
    (a b δ : ℝ) (hab : a ≤ b) (hd : 0 ≤ δ) (hx : inBox a b root)
    (hp : ∀ i, inBox a b (p i)) (grid : Finset (Point d))
    (hg : ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ) :
    ∃ T ∈ family, ∃ y : Fin s → Point d, (∀ j, y j ∈ grid) ∧
      ∀ U ∈ family, ∀ u : Fin s → Point d,
        cost W w p y T root ≤ cost W w p u U root + 2 * δ * priceSum W w U := by
  classical
  let c (v : Point d) : Point d := WithLp.toLp 2 (fun i => max a (min b (v i)))
  have cin (v) : inBox a b (c v) := fun i =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have fix (v) (hv : inBox a b v) : c v = v := by
    ext i
    exact (congrArg (max a) (min_eq_right (hv i).2)).trans (max_eq_right (hv i).1)
  have short (v t) : dist (c v) (c t) ≤ dist v t := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg ?_ _)
    change dist (max a (min b (v i))) (max a (min b (t i))) ≤ dist (v i) (t i)
    simp only [Real.dist_eq, abs_eq_max_neg, min_def, max_def]
    grind
  choose g gm gd using fun v => hg _ (cin v)
  let f (q : Tree n s × (Fin s → ↥grid)) := cost W w p (fun j => (q.2 j).val) q.1 root
  have hn : (family ×ˢ (Finset.univ : Finset (Fin s → ↥grid))).Nonempty :=
    hf.product ⟨fun _ => ⟨g root, gm root⟩, Finset.mem_univ _⟩
  obtain ⟨⟨T, y⟩, ht, hmin⟩ := Finset.exists_min_image _ f hn
  refine ⟨T, (Finset.mem_product.mp ht).1, fun j => (y j).val, fun j => (y j).property,
    fun U hu u => ?_⟩
  refine le_trans (hmin (U, fun j => ⟨g (u j), gm _⟩)
    (Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)) ?_
  have edge (V : Tree n s) (x x' v v' : Point d)
      (ex : dist x' (c x) ≤ δ) (ev : dist v' (c v) ≤ δ) :
      price W w V * dist x' v' ≤ price W w V * dist x v + 2 * δ * price W w V := by
    rw [mul_comm (2 * δ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith only [ex, ev, short x v, dist_triangle x' (c x) v',
      dist_triangle (c x) (c v) v', dist_comm v' (c v)]
  have aux (V : Tree n s) (x x' : Point d) (ex : dist x' (c x) ≤ δ) :
      cost W w p (g ∘ u) V x' ≤ cost W w p u V x + 2 * δ * priceSum W w V := by
    induction V generalizing x x' with
    | tip i => exact edge (.tip i) x x' (p i) (p i) ex (by rw [fix _ (hp i), dist_self]; exact hd)
    | fork j l r hl hr =>
      simp only [cost, priceSum, Function.comp_apply]
      linarith only [edge (.fork j l r) x x' _ _ ex (gd (u j)),
        hl _ _ (gd (u j)), hr _ _ (gd (u j))]
  exact aux U root root (by rw [fix _ hx, dist_self]; exact hd)

lemma memFull (T : Tree n s) : T ∈ fullTrees n s ↔ full T := by
  classical
  have pos (V : Tree n s) : 0 < (labels V).length := by
    induction V with
    | tip => simp [labels]
    | fork _ _ _ hl hr => simp only [labels, List.length_append]; omega
  have mem (V : Tree n s) (k : ℕ) (hk : (labels V).length ≤ k + 1) :
      V ∈ trees n s k := by
    induction V generalizing k with
    | tip i => cases k <;> simp [trees]
    | fork j l r hl hr =>
      simp only [labels, List.length_append] at hk
      have := pos l
      have pr := pos r
      cases k with
      | zero => omega
      | succ k =>
        rw [trees]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(j, l, r), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hl k (by omega), hr k (by omega)⟩⟩, rfl⟩)
  rw [fullTrees, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem T n (by rw [h.length_eq, List.length_ofFn]; omega), h⟩⟩

lemma bound (hw : 0 ≤ W) (V : Tree n s) :
    priceSum W w V ≤ (2 * ((labels V).length : ℝ) - 1) * (W / 2) := by
  have edge (T : Tree n s) : price W w T ≤ W / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (total w T - W / 2)]⟩
  induction V with
  | tip i => norm_num [labels, priceSum]; exact edge (.tip i)
  | fork j l r hl hr =>
    simp only [labels, List.length_append, Nat.cast_add, priceSum]
    linarith only [edge (.fork j l r), hl, hr]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_98088.main := by
  intro n s d rw w p root W
  refine ⟨fun T z h y => lower W w p T z h y root, approx W w p root, memFull, ?_⟩
  rintro hw ⟨U, hu⟩ a b δ hab hd hx hp
  obtain ⟨grid, hg⟩ := net (d := d) (a := a) (b := b) hd
  obtain ⟨T, ht, y, hy, h⟩ := approx W w p root (fullTrees n s)
    ⟨U, (memFull U).mpr hu⟩ a b δ hab hd.le hx hp grid hg
  refine ⟨grid, T, ht, hg, y, hy, fun V hv u => ?_⟩
  apply (h V ((memFull V).mpr hv) u).trans
  apply add_le_add_right
  have e := bound W w hw V
  rw [hv.length_eq, List.length_ofFn] at e
  linarith only [mul_le_mul_of_nonneg_left e hd.le]
