import OMAReductions.R_mo_309734_R1_H2_R1
import Mathlib

/-!
# Reduction of mo-309734.R1.H2.R1.H4 (the transverse polyhedron)

This follows H. Whitney, *Geometric Integration Theory*, Ch. IV, Part B. No manifold occurs in the two hypotheses:

* `H1`: the chains of simplices of a fat triangulation span a fat derived subdivision, for any choice of interior points;
* `H2`: a retraction that is close to a linear projection has a fixed point in a transverse simplex if and only if the
  simplex meets the corresponding plane, and the two points are close.

What is proved here: the vertices of the polyhedron `K` are averages of points of the submanifold in the
`(N - n)`-simplices of `L`, and its simplices are spanned by chains. Near each point `m` a piecewise affine map, close to
the identity, carries `K` onto the tangent plane at `m` (`straighten`). Hence the retraction is locally bi-Lipschitz on
`K` and maps `K` onto the submanifold (`analysis_core`), which gives the homeomorphism and the immersion of the simplices.
-/

-- Credit: @nlhoahiep

namespace OMA.R_mo_309734_R1_H2_R1_H4_R1

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry

/-- **Derived subdivisions.** Choose a point `p s` in the interior of every simplex `s` of a fat triangulation, with
barycentric coordinates at least `e`. The chains of simplices then span the simplices of a simplicial complex, and
the full flags in an `N`-simplex `t` span simplices that contain a ball of radius `η · diam t`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (θ e : ℝ), 0 < θ → 0 < e → ∃ η : ℝ, 0 < η ∧
    ∀ (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (p : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N))),
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ z, closedBall z (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
      ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, e ≤ a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s) →
    ∃ K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      (∀ c : Finset (EuclideanSpace ℝ (Fin N)), c ∈ K.faces ↔ ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧
        (∀ s ∈ C, s ∈ L.faces) ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧ (c : Set (EuclideanSpace ℝ (Fin N))) = p '' C) ∧
      ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) → C.card = N + 1 →
        ∀ t ∈ L.faces, t.card = N + 1 → (∀ s ∈ C, s ∈ L.faces ∧ s ⊆ t) →
        ∃ z, closedBall z (η * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))

/-- **Transverse faces.** Let `F` be an idempotent map of `ℝ^N` (a retraction to its set of fixed points) that is close
to a linear projection `P` of rank `n` on a ball around a fixed point `o`. Let `τ` be an `(N - n)`-simplex in the
ball whose proper faces stay away from the fixed points of `F`. Then `τ` contains a fixed point of `F` if and only if it
meets the plane `o + range P`, and the points correspond to each other up to a small error. -/
def H2 : Prop :=
  ∀ (n N : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε → ∃ κ : ℝ, 0 < κ ∧
    ∀ (l b : ℝ) (P : (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin N))) (F : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N))) (o : (EuclideanSpace ℝ (Fin N))), 1 ≤ l → 0 < b →
    (∀ v, ‖P v‖ ≤ l * ‖v‖) → (∀ v, P (P v) = P v) →
    Module.finrank ℝ (LinearMap.range (P : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) = n →
    F o = o → (∀ x, F (F x) = F x) →
    (∀ x ∈ closedBall o (2 * b), ∀ y ∈ closedBall o (2 * b),
      ‖F x - F y - P (x - y)‖ ≤ κ / l ^ 4 * ‖x - y‖) →
    ∀ τ : Finset (EuclideanSpace ℝ (Fin N)), τ.card + n = N + 1 → AffineIndependent ℝ ((↑) : τ → (EuclideanSpace ℝ (Fin N))) →
    (τ : Set (EuclideanSpace ℝ (Fin N))) ⊆ closedBall o b →
    (∀ s ⊂ τ, s.Nonempty → ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), ∀ y, F y = y → ρ * b ≤ dist x y) →
    (∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), F x = x → ∃ y ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))),
      y - o ∈ LinearMap.range (P : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) ∧ dist x y ≤ ε / l ^ 3 * b) ∧
    ∀ y ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), y - o ∈ LinearMap.range (P : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) →
      ∃ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), F x = x ∧ dist x y ≤ ε / l ^ 3 * b

/-- A positive continuous function has a positive continuous minorant that varies slowly at its own scale. -/
theorem slow_minorant {E : Type*} [PseudoMetricSpace E] (g : E → ℝ) (hg : Continuous g)
    (hpos : ∀ x, 0 < g x) {C : ℝ} (hC : 0 < C) :
    ∃ h : E → ℝ, Continuous h ∧ (∀ x, 0 < h x) ∧
      ∀ x y, dist x y ≤ C * h x → C * h x ≤ g y := by
  have hbdd : ∀ x, BddBelow (range fun y => g y + dist x y) := fun x =>
    ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg (hpos y).le dist_nonneg⟩
  set k : E → ℝ := fun x => ⨅ y, (g y + dist x y) with hk
  have hkg : ∀ x, k x ≤ g x := fun x => by
    have := ciInf_le (hbdd x) x
    simpa using this
  have hkl : ∀ x y, k x ≤ k y + dist x y := by
    intro x y
    have : Nonempty E := ⟨x⟩
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => ?_
    have h1 := ciInf_le (hbdd x) z
    have h2 := dist_triangle x y z
    show k x - dist x y ≤ g z + dist y z
    linarith
  have hkp : ∀ x, 0 < k x := by
    intro x
    have : Nonempty E := ⟨x⟩
    have h1 : ∀ᶠ y in nhds x, g x / 2 < g y :=
      hg.continuousAt.eventually (lt_mem_nhds (half_lt_self (hpos x)))
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine lt_of_lt_of_le (lt_min (half_pos (hpos x)) he) (le_ciInf fun y => ?_)
    rcases lt_or_ge (dist y x) e with h | h
    · exact (min_le_left _ _).trans ((hb h).le.trans (le_add_of_nonneg_right dist_nonneg))
    · rw [dist_comm] at h
      exact (min_le_right _ _).trans (h.trans (le_add_of_nonneg_left (hpos y).le))
  have hkc : Continuous k := by
    refine (LipschitzWith.of_le_add fun x y => hkl x y).continuous
  refine ⟨fun x => k x / (2 * C), hkc.div_const _, fun x => div_pos (hkp x) (by positivity), ?_⟩
  intro x y hxy
  have h1 : C * (k x / (2 * C)) = k x / 2 := by field_simp
  simp only [h1] at hxy ⊢
  linarith [hkl x y, hkg y]

/-- Moving nonnegative weights in a direction with a negative entry until the first weight vanishes. -/
theorem first_zero {V : Type*} (A : Finset V) (a u : V → ℝ) (ha : ∀ v ∈ A, 0 ≤ a v)
    (hu : ∃ v ∈ A, u v < 0) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ v ∈ A, 0 ≤ a v + s * u v) ∧ ∃ v ∈ A, u v < 0 ∧ a v + s * u v = 0 := by
  classical
  obtain ⟨v₁, hv₁, hu₁⟩ := hu
  obtain ⟨w, hw, hmin⟩ := (A.filter fun v => u v < 0).exists_min_image (fun v => a v / (-u v))
    ⟨v₁, Finset.mem_filter.2 ⟨hv₁, hu₁⟩⟩
  obtain ⟨hwA, hwu⟩ := Finset.mem_filter.1 hw
  have hwu' : 0 < -u w := by linarith
  refine ⟨a w / (-u w), div_nonneg (ha w hwA) hwu'.le, fun v hv => ?_, w, hwA, hwu, ?_⟩
  · rcases lt_or_ge (u v) 0 with h | h
    · have h1 := hmin v (Finset.mem_filter.2 ⟨hv, h⟩)
      have h2 : 0 < -u v := by linarith
      have h3 := (le_div_iff₀ h2).1 h1
      linarith
    · have := ha v hv
      have h2 := div_nonneg (ha w hwA) hwu'.le
      positivity
  · have : u w ≠ 0 := hwu.ne
    field_simp
    ring

theorem mem_hull_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Finset V) (x : V) :
    x ∈ convexHull ℝ (A : Set V) ↔ ∃ a : V → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v = 1 ∧
      ∑ v ∈ A, a v • v = x := by
  rw [Finset.mem_convexHull']

/-- A weight that vanishes can be dropped. -/
theorem mem_hull_erase {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (A : Finset V)
    (a : V → ℝ) (ha : ∀ v ∈ A, 0 ≤ a v) (h1 : ∑ v ∈ A, a v = 1) {w : V} (hw : w ∈ A)
    (h0 : a w = 0) : ∑ v ∈ A, a v • v ∈ convexHull ℝ ((A.erase w : Finset V) : Set V) := by
  refine (mem_hull_iff _ _).2 ⟨a, fun v hv => ha v (Finset.mem_of_mem_erase hv), ?_, ?_⟩
  · rw [← h1, ← Finset.add_sum_erase A _ hw, h0, zero_add]
  · rw [← Finset.add_sum_erase A _ hw, h0, zero_smul, zero_add]

/-- Too many points have a nontrivial combination of total weight `0` in a given subspace. -/
theorem exists_direction {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (A : Finset V)
    (hA : Module.finrank ℝ V + 1 < A.card + Module.finrank ℝ W) :
    ∃ u : V → ℝ, (∃ v ∈ A, u v ≠ 0) ∧ ∑ v ∈ A, u v = 0 ∧ ∑ v ∈ A, u v • v ∈ W := by
  classical
  let Φ : (A → ℝ) →ₗ[ℝ] ℝ × (V ⧸ W) :=
    (∑ v : A, LinearMap.proj v).prod
      (W.mkQ ∘ₗ ∑ v : A, (LinearMap.toSpanSingleton ℝ V v) ∘ₗ LinearMap.proj v)
  have hlt : Module.finrank ℝ (ℝ × (V ⧸ W)) < Module.finrank ℝ (A → ℝ) := by
    have := W.finrank_quotient_add_finrank
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    omega
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  have h1 : ∑ v : A, u v = 0 := by
    have := congrArg Prod.fst (LinearMap.mem_ker.1 hu)
    simpa [Φ] using this
  have h2 : ∑ v : A, u v • (v : V) ∈ W := by
    have := congrArg Prod.snd (LinearMap.mem_ker.1 hu)
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa [Φ] using this
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hu0
  refine ⟨fun x => if hx : x ∈ A then u ⟨x, hx⟩ else 0, ⟨v, v.2, by simpa using hv⟩, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort]
    simpa using h1
  · rw [← Finset.sum_coe_sort A]
    simpa using h2

/-- If an affine subspace of dimension `n` misses all faces with at most `N - n` vertices and meets a face, then each
vertex of this face lies in a subface with `N - n + 1` vertices that the subspace meets. -/
theorem plane_section {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (o : V) (A : Finset V)
    (hav : ∀ s ⊆ A, s.Nonempty → s.card + Module.finrank ℝ W ≤ Module.finrank ℝ V →
      ∀ x ∈ convexHull ℝ (s : Set V), x - o ∉ W)
    (hA : ∃ x ∈ convexHull ℝ (A : Set V), x - o ∈ W) {v : V} (hv : v ∈ A) :
    ∃ τ ⊆ A, v ∈ τ ∧ τ.card + Module.finrank ℝ W = Module.finrank ℝ V + 1 ∧
      ∃ x ∈ convexHull ℝ (τ : Set V), x - o ∈ W := by
  classical
  -- a minimal face that meets the subspace
  obtain ⟨C, hC, hmin⟩ := (A.powerset.filter fun s : Finset V =>
    ∃ x ∈ convexHull ℝ (s : Set V), x - o ∈ W).exists_min_image
    Finset.card ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset_self A, hA⟩⟩
  obtain ⟨hCA, x, hx, hxW⟩ := Finset.mem_filter.1 hC
  rw [Finset.mem_powerset] at hCA
  obtain ⟨a, ha0, ha1, rfl⟩ := (mem_hull_iff C x).1 hx
  have hCne : C.Nonempty := by
    rcases C.eq_empty_or_nonempty with rfl | h
    · simp at ha1
    · exact h
  have hdrop : ∀ b : V → ℝ, (∀ w ∈ C, 0 ≤ b w) → ∑ w ∈ C, b w = 1 → ∑ w ∈ C, b w • w - o ∈ W →
      ∀ w ∈ C, b w ≠ 0 := by
    intro b hb0 hb1 hbW w hw hbw
    have h1 := hmin (C.erase w) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      ((Finset.erase_subset _ _).trans hCA), _, mem_hull_erase C b hb0 hb1 hw hbw, hbW⟩)
    exact absurd (Finset.card_erase_lt_of_mem hw) (not_lt.2 h1)
  have hker : ∀ u : V → ℝ, ∑ w ∈ C, u w = 0 → ∑ w ∈ C, u w • w ∈ W → ∀ w ∈ C, u w = 0 := by
    intro u hu1 hu2
    by_contra! hne
    have hneg : ∃ w ∈ C, u w < 0 := by
      by_contra! hpos
      obtain ⟨w, hw, hw0⟩ := hne
      exact hw0 ((Finset.sum_eq_zero_iff_of_nonneg hpos).1 hu1 w hw)
    obtain ⟨s, _, h1, w, hw, _, h2⟩ := first_zero C a u ha0 hneg
    refine hdrop (fun w => a w + s * u w) h1 ?_ ?_ w hw h2
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, ha1, mul_zero, add_zero]
    · have : ∑ w ∈ C, (a w + s * u w) • w - o = (∑ w ∈ C, a w • w - o) + s • ∑ w ∈ C, u w • w := by
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; abel
      rw [this]
      exact W.add_mem hxW (W.smul_mem _ hu2)
  have hc1 : Module.finrank ℝ V + 1 ≤ C.card + Module.finrank ℝ W := by
    by_contra! h
    exact hav C hCA hCne (by omega) _ hx hxW
  have hc2 : C.card + Module.finrank ℝ W ≤ Module.finrank ℝ V + 1 := by
    by_contra! h
    obtain ⟨u, ⟨w, hw, hw0⟩, h1, h2⟩ := exists_direction W C h
    exact hw0 (hker u h1 h2 w hw)
  by_cases hvC : v ∈ C
  · exact ⟨C, hCA, hvC, le_antisymm hc2 hc1, _, hx, hxW⟩
  obtain ⟨u, ⟨w, hw, hw0⟩, h1, h2⟩ := exists_direction W (insert v C)
    (by rw [Finset.card_insert_of_notMem hvC]; omega)
  rw [Finset.sum_insert hvC] at h1 h2
  have huv : u v ≠ 0 := by
    intro h0
    rw [h0, zero_add] at h1
    rw [h0, zero_smul, zero_add] at h2
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hw0 h0
    · exact hw0 (hker u h1 h2 w hw)
  -- normalize the sign
  obtain ⟨u, huv, h1, h2⟩ : ∃ u : V → ℝ, 0 < u v ∧ u v + ∑ w ∈ C, u w = 0 ∧
      u v • v + ∑ w ∈ C, u w • w ∈ W := by
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨fun w => -u w, by simpa using h, ?_, ?_⟩
      · rw [Finset.sum_neg_distrib]; linarith
      · have := W.neg_mem h2
        rw [neg_add, ← Finset.sum_neg_distrib] at this
        simpa only [neg_smul] using this
    · exact ⟨u, h, h1, h2⟩
  have hneg : ∃ w ∈ C, u w < 0 := by
    by_contra! hpos
    have := Finset.sum_nonneg hpos
    linarith
  obtain ⟨s, hs, h3, w₀, hw₀, _, h4⟩ := first_zero C a u ha0 hneg
  set b : V → ℝ := fun w => if w = v then s * u v else a w + s * u w with hb
  have hbC : ∀ w ∈ C, b w = a w + s * u w := fun w hw => by
    simp only [hb]; rw [if_neg (fun h : w = v => hvC (by rw [← h]; exact hw))]
  have hbv : b v = s * u v := by simp [hb]
  have hw₀v : w₀ ≠ v := by rintro rfl; exact hvC hw₀
  have e1 : ∑ w ∈ insert v C, b w = 1 := by
    rw [Finset.sum_insert hvC, hbv, Finset.sum_congr rfl hbC, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha1]
    linear_combination s * h1
  have e2 : ∑ w ∈ insert v C, b w • w - o = (∑ w ∈ C, a w • w - o) +
      s • (u v • v + ∑ w ∈ C, u w • w) := by
    rw [Finset.sum_insert hvC, hbv, Finset.sum_congr rfl fun w hw => by rw [hbC w hw]]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
    abel
  refine ⟨(insert v C).erase w₀, (Finset.erase_subset _ _).trans
    (Finset.insert_subset hv hCA), Finset.mem_erase.2 ⟨hw₀v.symm, Finset.mem_insert_self _ _⟩, ?_,
    _, mem_hull_erase (insert v C) b ?_ e1 (Finset.mem_insert_of_mem hw₀)
      ((hbC w₀ hw₀).trans h4), ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hw₀), Finset.card_insert_of_notMem hvC]
    omega
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rw [hbv]; positivity
    · rw [hbC w hw]; exact h3 w hw
  · rw [e2]
    exact W.add_mem hxW (W.smul_mem _ h2)

/-- The points of an affine subspace in a simplex lie in the simplices spanned by chains of faces, when an interior
point of each face that meets the subspace is chosen in it. -/
theorem chain_cover {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (W : Submodule ℝ V)
    (o : V) (q : Finset V → V) : ∀ (k : ℕ) (A : Finset V), A.card = k →
    (∀ s ⊆ A, s.Nonempty → (∃ x ∈ convexHull ℝ (s : Set V), x - o ∈ W) → q s - o ∈ W ∧
      ∃ b : V → ℝ, (∀ v ∈ s, 0 < b v) ∧ ∑ v ∈ s, b v = 1 ∧ ∑ v ∈ s, b v • v = q s) →
    ∀ x ∈ convexHull ℝ (A : Set V), x - o ∈ W →
    ∃ c : Finset (Finset V), c.Nonempty ∧ IsChain (· ⊆ ·) (c : Set (Finset V)) ∧
      (∀ s ∈ c, s ⊆ A ∧ s.Nonempty ∧ ∃ x ∈ convexHull ℝ (s : Set V), x - o ∈ W) ∧
      x ∈ convexHull ℝ (q '' (c : Set (Finset V))) := by
  intro k
  induction k with
  | zero =>
    intro A hA _ x hx
    rw [Finset.card_eq_zero.1 hA] at hx
    simp at hx
  | succ k ih =>
    intro A hA hq x hx hxW
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hqW, b, hb0, hb1, hbq⟩ := hq A Subset.rfl hAne ⟨x, hx, hxW⟩
    by_cases hxq : x = q A
    · refine ⟨{A}, by simp, by simp, fun s hs => ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hs]
        exact ⟨Subset.rfl, hAne, x, hx, hxW⟩
      · simp [hxq]
    obtain ⟨a, ha0, ha1, hax⟩ := (mem_hull_iff A x).1 hx
    have hneg : ∃ v ∈ A, (fun v => a v - b v) v < 0 := by
      by_contra! hpos
      have h1 : ∑ v ∈ A, (a v - b v) = 0 := by rw [Finset.sum_sub_distrib, ha1, hb1, sub_self]
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 h1
      refine hxq ?_
      rw [← hax, ← hbq]
      exact Finset.sum_congr rfl fun v hv => by rw [sub_eq_zero.1 (h2 v hv)]
    obtain ⟨s, hs, h1, w, hw, _, h2⟩ := first_zero A a _ ha0 hneg
    have e1 : ∑ v ∈ A, (a v + s * (a v - b v)) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha1, hb1]; ring
    have e2 : ∑ v ∈ A, (a v + s * (a v - b v)) • v = x + s • (x - q A) := by
      simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.sum_sub_distrib]
      rw [hax, hbq]
    have hy := mem_hull_erase A _ h1 e1 hw h2
    rw [e2] at hy
    have hyW : x + s • (x - q A) - o ∈ W := by
      have : x + s • (x - q A) - o = (x - o) + s • ((x - o) - (q A - o)) := by
        rw [sub_sub_sub_cancel_right]; abel
      rw [this]
      exact W.add_mem hxW (W.smul_mem _ (W.sub_mem hxW hqW))
    obtain ⟨c, _, hcc, hcA, hyc⟩ := ih (A.erase w) (by rw [Finset.card_erase_of_mem hw, hA]; rfl)
      (fun s hs => hq s (hs.trans (Finset.erase_subset _ _))) _ hy hyW
    refine ⟨insert A c, Finset.insert_nonempty _ _, ?_, fun s hs => ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact hcc.insert fun s hs _ => Or.inr ((hcA s hs).1.trans (Finset.erase_subset _ _))
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨Subset.rfl, hAne, x, hx, hxW⟩
      · exact ⟨(hcA s hs).1.trans (Finset.erase_subset _ _), (hcA s hs).2⟩
    · have hq1 : q A ∈ convexHull ℝ (q '' ((insert A c : Finset _) : Set (Finset V))) :=
        subset_convexHull ℝ _ ⟨A, by simp, rfl⟩
      have hy1 := convexHull_mono (image_mono (Finset.coe_subset.2 (Finset.subset_insert A c))) hyc
      have h3 : x = (1 / (1 + s)) • (x + s • (x - q A)) + (s / (1 + s)) • q A := by
        have : (1 + s) ≠ 0 := by positivity
        have h4 : (1 / (1 + s)) • (x + s • (x - q A)) + (s / (1 + s)) • q A =
            ((1 + s) / (1 + s)) • x := by
          rw [smul_add, smul_smul, smul_sub]
          have : 1 / (1 + s) * s = s / (1 + s) := by ring
          rw [this, add_div, add_smul]
          abel
        rw [h4, div_self this, one_smul]
      rw [h3]
      exact (convex_convexHull ℝ _) hy1 hq1 (by positivity) (by positivity) (by field_simp)

/-- A chain of finite sets between `A` and `B` extends to one with a member of each cardinality. -/
theorem chain_extend {V : Type*} [DecidableEq V] (B : Finset V) : ∀ (k : ℕ) (A : Finset V), A ⊆ B →
    B.card = A.card + k → ∀ c : Finset (Finset V), IsChain (· ⊆ ·) (c : Set (Finset V)) →
    (∀ s ∈ c, A ⊆ s ∧ s ⊆ B) → ∃ c' : Finset (Finset V), c ⊆ c' ∧
      IsChain (· ⊆ ·) (c' : Set (Finset V)) ∧ (∀ s ∈ c', A ⊆ s ∧ s ⊆ B) ∧ c'.card = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro A hAB hk c _ hc
    have hAB' : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    refine ⟨{A}, fun s hs => ?_, by simp, by simp [hAB], by simp⟩
    rw [Finset.mem_singleton]
    exact ((hc s hs).2.trans hAB'.symm.subset).antisymm (hc s hs).1
  | succ k ih =>
    intro A hAB hk c hcc hc
    -- a point in all members of the chain that differ from `A`
    obtain ⟨v, hvB, hvA, hv⟩ : ∃ v ∈ B, v ∉ A ∧ ∀ s ∈ c, s ≠ A → v ∈ s := by
      rcases (c.erase A).eq_empty_or_nonempty with he | hne
      · have hne : (B \ A).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAB]; omega
        obtain ⟨v, hv⟩ := hne
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
        refine ⟨v, h1, h2, fun s hs hsA => ?_⟩
        have : s ∈ c.erase A := Finset.mem_erase.2 ⟨hsA, hs⟩
        rw [he] at this
        exact absurd this (Finset.notMem_empty _)
      · obtain ⟨s₀, hs₀, hmin⟩ := (c.erase A).exists_min_image Finset.card hne
        obtain ⟨hs₀A, hs₀c⟩ := Finset.mem_erase.1 hs₀
        obtain ⟨v, hv, hvA⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.2 ⟨(hc s₀ hs₀c).1, Ne.symm hs₀A⟩)
        refine ⟨v, (hc s₀ hs₀c).2 hv, hvA, fun s hs hsA => ?_⟩
        rcases eq_or_ne s₀ s with rfl | hne
        · exact hv
        rcases hcc (Finset.mem_coe.2 hs₀c) (Finset.mem_coe.2 hs) hne with h | h
        · exact h hv
        · rw [Finset.eq_of_subset_of_card_le h (hmin s (Finset.mem_erase.2 ⟨hsA, hs⟩))]
          exact hv
    obtain ⟨c', h1, h2, h3, h4⟩ := ih (insert v A) (Finset.insert_subset hvB hAB)
      (by rw [Finset.card_insert_of_notMem hvA]; omega) (c.erase A)
      (hcc.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      (fun s hs => by
        obtain ⟨hsA, hs⟩ := Finset.mem_erase.1 hs
        exact ⟨Finset.insert_subset (hv s hs hsA) (hc s hs).1, (hc s hs).2⟩)
    have hA' : A ∉ c' := fun h => hvA ((h3 A h).1 (Finset.mem_insert_self _ _))
    refine ⟨insert A c', fun s hs => ?_, ?_, fun s hs => ?_, ?_⟩
    · by_cases hsA : s = A
      · exact Finset.mem_insert.2 (Or.inl hsA)
      · exact Finset.mem_insert_of_mem (h1 (Finset.mem_erase.2 ⟨hsA, hs⟩))
    · rw [Finset.coe_insert]
      exact h2.insert fun s hs _ => Or.inl ((Finset.subset_insert _ _).trans (h3 s hs).1)
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨Subset.rfl, hAB⟩
      · exact ⟨(Finset.subset_insert _ _).trans (h3 s hs).1, (h3 s hs).2⟩
    · rw [Finset.card_insert_of_notMem hA', h4]

/-- A point of a simplex that is far from the face opposite to `v` has a large weight at `v`. -/
theorem weight_of_dist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
    (A : Finset V) {d e : ℝ} (hd : diam (A : Set V) ≤ d) (he1 : e ≤ 1) (hd0 : 0 < d)
    (a : V → ℝ) (ha0 : ∀ v ∈ A, 0 ≤ a v) (ha1 : ∑ v ∈ A, a v = 1) {v : V} (hv : v ∈ A)
    (hfar : ∀ y ∈ convexHull ℝ ((A.erase v : Finset V) : Set V),
      e * d ≤ dist (∑ v ∈ A, a v • v) y) : e ≤ a v := by
  rcases (sub_nonneg.2 (le_trans (Finset.single_le_sum ha0 hv) ha1.le)).eq_or_lt with h | h
  · linarith
  have hs : ∑ w ∈ A.erase v, a w = 1 - a v := by
    rw [← ha1, ← Finset.add_sum_erase A _ hv]; ring
  set y := ∑ w ∈ A.erase v, (a w / (1 - a v)) • w with hy
  have hyA : y ∈ convexHull ℝ ((A.erase v : Finset V) : Set V) := by
    refine (mem_hull_iff _ _).2 ⟨fun w => a w / (1 - a v),
      fun w hw => div_nonneg (ha0 w (Finset.mem_of_mem_erase hw)) h.le, ?_, rfl⟩
    rw [← Finset.sum_div, hs, div_self h.ne']
  have h1 : ∑ w ∈ A, a w • w - y = a v • (v - y) := by
    have h2 : ∑ w ∈ A.erase v, a w • w = (1 - a v) • y := by
      rw [hy, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ h.ne']
    rw [← Finset.add_sum_erase A _ hv, h2]
    module
  have h3 : dist v y ≤ d := by
    refine le_trans ?_ hd
    rw [← convexHull_diam]
    exact dist_le_diam_of_mem (isBounded_convexHull.2 A.finite_toSet.isBounded)
      (subset_convexHull ℝ _ hv)
      (convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hyA)
  have h4 := hfar y hyA
  rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (ha0 v hv), ← dist_eq_norm] at h4
  have h5 : a v * dist v y ≤ a v * d := mul_le_mul_of_nonneg_left h3 (ha0 v hv)
  exact le_of_mul_le_mul_right (h4.trans h5) hd0

/-- The average of points of faces that together have all vertices is an interior point. -/
theorem average_interior {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (A : Finset V)
    (S : Finset (Finset V)) (hS : ∀ s ∈ S, s ⊆ A) (hSne : S.Nonempty) (x : Finset V → V) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ s ∈ S, ∃ a : V → ℝ, (∀ v ∈ s, e ≤ a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = x s) (hcov : ∀ v ∈ A, ∃ s ∈ S, v ∈ s) :
    ∃ a : V → ℝ, (∀ v ∈ A, e / 2 ^ A.card ≤ a v) ∧ ∑ v ∈ A, a v = 1 ∧
      ∑ v ∈ A, a v • v = (S.card : ℝ)⁻¹ • ∑ s ∈ S, x s := by
  have hx' : ∀ s, ∃ a : V → ℝ, s ∈ S → (∀ v ∈ s, e ≤ a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = x s := fun s => by
    by_cases hs : s ∈ S
    · obtain ⟨a, ha⟩ := hx s hs; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose a ha using hx'
  have hk : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 hSne)
  have hk2 : (S.card : ℝ) ≤ 2 ^ A.card := by
    have h1 : S ⊆ A.powerset := fun s hs => Finset.mem_powerset.2 (hS s hs)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_powerset] at h2
    exact_mod_cast h2
  refine ⟨fun v => (S.card : ℝ)⁻¹ * ∑ s ∈ S, if v ∈ s then a s v else 0, fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨s, hs, hvs⟩ := hcov v hv
    have h1 : e ≤ ∑ s ∈ S, if v ∈ s then a s v else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun s => if v ∈ s then a s v else 0)
        (fun s hs => ?_) hs)
      · simp only [hvs, if_true]; exact (ha s hs).1 v hvs
      · by_cases h : v ∈ s
        · simp only [h, if_true]; exact he.trans ((ha s hs).1 v h)
        · simp [h]
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hk hk2) h1 he (by positivity)
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ s ∈ S, ∑ v ∈ A, (if v ∈ s then a s v else 0) = 1 := fun s hs => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hS s hs)]
      exact (ha s hs).2.1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hk.ne']
  · simp only [mul_smul, Finset.sum_smul, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hS s hs)]
    exact (ha s hs).2.2

/-- A direction of the span of a finite set is a multiple of a difference of two points of its convex hull. -/
theorem vectorSpan_eq_diff {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Finset V) {v : V}
    (hA : A.Nonempty) (hv : v ∈ vectorSpan ℝ (A : Set V)) :
    ∃ a ∈ convexHull ℝ (A : Set V), ∃ b ∈ convexHull ℝ (A : Set V), ∃ l : ℝ, v = l • (a - b) := by
  classical
  let D : Submodule ℝ V :=
    { carrier := {v | ∃ a ∈ convexHull ℝ (A : Set V), ∃ b ∈ convexHull ℝ (A : Set V),
        ∃ l : ℝ, 0 ≤ l ∧ v = l • (a - b)}
      zero_mem' := by
        obtain ⟨x, hx⟩ := hA
        exact ⟨x, subset_convexHull ℝ _ hx, x, subset_convexHull ℝ _ hx, 0, le_rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, l, hl, rfl⟩ ⟨a', ha', b', hb', l', hl', rfl⟩
        rcases (add_nonneg hl hl').eq_or_lt with h | h
        · have h1 : l = 0 := by linarith
          have h2 : l' = 0 := by linarith
          exact ⟨a, ha, b, hb, 0, le_rfl, by simp [h1, h2]⟩
        refine ⟨(l / (l + l')) • a + (l' / (l + l')) • a',
          (convex_convexHull ℝ _) ha ha' (by positivity) (by positivity) (by field_simp),
          (l / (l + l')) • b + (l' / (l + l')) • b',
          (convex_convexHull ℝ _) hb hb' (by positivity) (by positivity) (by field_simp),
          l + l', h.le, ?_⟩
        have e1 : (l + l') * (l / (l + l')) = l := by field_simp
        have e2 : (l + l') * (l' / (l + l')) = l' := by field_simp
        simp only [smul_sub, smul_add, smul_smul, e1, e2]
        abel
      smul_mem' := by
        rintro c _ ⟨a, ha, b, hb, l, hl, rfl⟩
        rcases le_total 0 c with h | h
        · exact ⟨a, ha, b, hb, c * l, by positivity, by rw [smul_smul]⟩
        · refine ⟨b, hb, a, ha, -c * l, mul_nonneg (by linarith) hl, ?_⟩
          rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub] }
  have h1 : vectorSpan ℝ (A : Set V) ≤ D := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, subset_convexHull ℝ _ ha, b, subset_convexHull ℝ _ hb, 1, zero_le_one, by simp⟩
  obtain ⟨a, ha, b, hb, l, _, h⟩ := h1 hv
  exact ⟨a, ha, b, hb, l, h⟩

/-- A map that is `C`-Lipschitz on each member of a locally finite closed cover of a normed space
is `C`-Lipschitz (follow the segment between two points and bound the right slope). -/
theorem lipschitz_of_pieces {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ι → Set V) (hA : LocallyFinite A) (hcov : ⋃ i, A i = univ) (hcl : ∀ i, IsClosed (A i))
    (φ : V → V) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ‖φ x - φ y‖ ≤ C * ‖x - y‖) (x y : V) :
    ‖φ x - φ y‖ ≤ C * ‖x - y‖ := by
  have hφ : Continuous φ := by
    refine hA.continuous hcov hcl fun i => ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun a ha b hb => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    exact h i a ha b hb
  let γ : ℝ → V := fun s => y + s • (x - y)
  have hγ : Continuous γ := by fun_prop
  have hγs : ∀ s z, γ z - γ s = (z - s) • (x - y) := fun s z => by
    simp only [γ]; rw [sub_smul]; abel
  have key := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun s => ‖φ (γ s) - φ y‖) (a := 0) (b := 1) (B := fun s => C * ‖x - y‖ * s)
    (B' := fun _ => C * ‖x - y‖) (by fun_prop) (by simp [γ]) (by fun_prop)
    (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (C * ‖x - y‖)).hasDerivWithinAt)
    ?_ (right_mem_Icc.2 zero_le_one)
  · simpa [γ] using key
  intro s _ r hr
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ z in 𝓝[>] s, γ z ∈ A i := by
    by_contra hno
    simp only [not_exists, Filter.not_frequently] at hno
    obtain ⟨O, hO, hfin⟩ := hA (γ s)
    have h1 : ∀ᶠ z in 𝓝[>] s, γ z ∈ O :=
      (hγ.tendsto s).mono_left nhdsWithin_le_nhds hO
    have h2 : ∀ᶠ z in 𝓝[>] s, ∀ i ∈ {i | (A i ∩ O).Nonempty}, γ z ∉ A i :=
      (Filter.eventually_all_finite hfin).2 fun i _ => hno i
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ (γ z) : γ z ∈ ⋃ i, A i)
    exact hz2 i ⟨_, hi, hz1⟩ hi
  have hs : γ s ∈ A i := (hcl i).mem_of_frequently_of_tendsto hi
    ((hγ.tendsto s).mono_left nhdsWithin_le_nhds)
  refine (hi.and_eventually self_mem_nhdsWithin).mono ?_
  rintro z ⟨hz, hsz⟩
  have hsz' : 0 < z - s := sub_pos.2 hsz
  refine lt_of_le_of_lt ?_ hr
  rw [slope_def_field, div_le_iff₀ hsz']
  have h1 := h i _ hz _ hs
  rw [hγs, norm_smul, Real.norm_of_nonneg hsz'.le] at h1
  have h2 := norm_sub_norm_le (φ (γ z) - φ y) (φ (γ s) - φ y)
  rw [sub_sub_sub_cancel_right] at h2
  calc _ ≤ _ := h2
    _ ≤ _ := h1
    _ = _ := by ring

/-- Values at the vertices of a top-dimensional simplex extend to an affine map. -/
theorem affine_extension {N : ℕ} (t : Finset (EuclideanSpace ℝ (Fin N)))
    (hind : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin N))) (hcard : t.card = N + 1)
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    ∃ g : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ v ∈ t, g v = f v := by
  classical
  let b : AffineBasis t ℝ (EuclideanSpace ℝ (Fin N)) :=
    ⟨(↑), hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hcard])⟩
  let k : t → EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) := fun i =>
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin N)) (f i)).toAffineMap.comp (b.coord i)
  have hk : ∀ i x, k i x = b.coord i x • f i := fun i x => rfl
  have hsum : ∀ (s : Finset t) x, (∑ i ∈ s, k i) x = ∑ i ∈ s, k i x := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine ⟨∑ i, k i, fun v hv => ?_⟩
  rw [hsum, Finset.sum_eq_single (⟨v, hv⟩ : t)]
  · rw [hk]
    have : b.coord ⟨v, hv⟩ v = 1 := b.coord_apply_eq ⟨v, hv⟩
    rw [this, one_smul]
  · intro i _ hi
    have : b.coord i v = 0 := b.coord_apply_ne (j := ⟨v, hv⟩) hi
    rw [hk, this, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An affine map that is bounded by `1` on a ball of radius `ρ` is `1/ρ`-Lipschitz. -/
theorem slope_of_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : V →ᵃ[ℝ] V)
    (c : V) {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ x ∈ closedBall c ρ, ‖ψ x‖ ≤ 1) (x y : V) :
    ‖ψ x - ψ y‖ ≤ 1 / ρ * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hu : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set a : ℝ := ρ / ‖x - y‖ with ha
  have ha0 : 0 < a := by positivity
  have hau : a * ‖x - y‖ = ρ := by rw [ha]; field_simp
  have h1 := h (c + a • (x - y)) (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha0.le, hau])
  have h2 := h (c - a • (x - y)) (by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ha0.le, hau])
  have h5 : ψ (c + a • (x - y)) - ψ (c - a • (x - y)) = (2 * a) • (ψ x - ψ y) := by
    have e1 := ψ.linearMap_vsub (c + a • (x - y)) (c - a • (x - y))
    have e2 := ψ.linearMap_vsub x y
    simp only [vsub_eq_sub] at e1 e2
    rw [← e1, ← e2, ← map_smul]
    congr 1
    rw [mul_smul, two_smul]
    abel
  have h6 := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [h5, norm_smul, Real.norm_of_nonneg (by positivity)] at h6
  have h7 : a * ‖ψ x - ψ y‖ ≤ a * (1 / ρ * ‖x - y‖) := by
    calc _ ≤ 1 := by linarith
      _ = 1 / ρ * (a * ‖x - y‖) := by rw [hau]; field_simp
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 ha0

/-- In a fat triangulation, two top simplices that come close, compared with the size of one of them, share a vertex. -/
theorem star_neighbourhood (N : ℕ) {θ : ℝ} (hθ : 0 < θ) : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
    ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)), L.space = univ →
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) →
    (∀ x, ∃ O ∈ nhds x,
      {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) →
    (∀ t ∈ L.faces, t.card = N + 1 →
      ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
        ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤
        diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
    ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
    ∀ y ∈ convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin N))),
      dist x y ≤ R * diam (t : Set (EuclideanSpace ℝ (Fin N))) → ∃ v ∈ t, v ∈ t' := by
  classical
  refine ⟨min 1 (θ * θ / (2 * (N + 1))), by positivity, min_le_left _ _, ?_⟩
  intro L hsp hpure hlf hfat hgr t ht t' ht' htc htc' x hx y hy hxy
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with hE | hE
  · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht
    obtain ⟨w, hw⟩ := L.nonempty_of_mem_faces ht'
    exact ⟨v, hv, Subsingleton.elim w v ▸ hw⟩
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    exact not_subsingleton _ (inferInstance : Subsingleton (EuclideanSpace ℝ (Fin 0)))
  set d := diam (t : Set (EuclideanSpace ℝ (Fin N))) with hd
  have hd0 : 0 < d := by
    refine lt_of_le_of_ne diam_nonneg fun h0 => ?_
    have h1 : t.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have := dist_le_diam_of_mem t.finite_toSet.isBounded ha hb
      rw [← hd, ← h0] at this
      exact dist_le_zero.1 this
    omega
  obtain ⟨a, ha0, ha1, hax⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨v, hv, hav⟩ : ∃ v ∈ t, 1 / ((N : ℝ) + 1) ≤ a v := by
    refine Finset.exists_le_of_sum_le (L.nonempty_of_mem_faces ht) ?_
    rw [ha1, Finset.sum_const, htc, nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity)]
  refine ⟨v, hv, ?_⟩
  by_contra hvt'
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin N)) zero_le_one
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun u => if u = v then e else 0
  have hf1 : ∀ u, ‖f u‖ ≤ 1 := fun u => by
    by_cases h : u = v
    · simp [f, h, he]
    · simp [f, h]
  have hG : ∀ t : Finset (EuclideanSpace ℝ (Fin N)),
      ∃ g : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N),
      t ∈ L.faces → t.card = N + 1 → ∀ v ∈ t, g v = f v := by
    intro t
    by_cases ht : t ∈ L.faces ∧ t.card = N + 1
    · obtain ⟨g, hg⟩ := affine_extension t (L.indep ht.1) ht.2 f
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨AffineMap.id ℝ _, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose G hG using hG
  have hcov : ∀ x, ∃ t, t ∈ L.faces ∧ t.card = N + 1 ∧
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro x
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 (hsp ▸ mem_univ x : x ∈ L.space)
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, convexHull_mono (Finset.coe_subset.2 hst) hx⟩
  choose T hT hTc hTx using hcov
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ∀ t ∈ L.faces, t.card = N + 1 →
        ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), F x = G t x := by
    refine ⟨fun x => G (T x) x, fun t ht htc x hx => ?_⟩
    have h1 := L.inter_subset_convexHull (hT x) ht ⟨hTx x, hx⟩
    have h2 : convexHull ℝ ((T x : Set (EuclideanSpace ℝ (Fin N))) ∩ t) ⊆
        (G (T x) - G t) ⁻¹' {0} := by
      refine convexHull_min (fun v hv => ?_) ((convex_singleton _).affine_preimage _)
      show G (T x) v - G t v = 0
      rw [hG _ (hT x) (hTc x) v hv.1, hG t ht htc v hv.2, sub_self]
    exact sub_eq_zero.1 (h2 h1)
  have hbound : ∀ t ∈ L.faces, t.card = N + 1 →
      ∀ z ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), ‖G t z‖ ≤ 1 := by
    intro t ht htc z hz
    have h2 : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ⊆ G t ⁻¹' closedBall 0 1 := by
      refine convexHull_min (fun u hu => ?_) ((convex_closedBall _ _).affine_preimage _)
      rw [mem_preimage, mem_closedBall_zero_iff, hG t ht htc u hu]
      exact hf1 u
    exact mem_closedBall_zero_iff.1 (h2 hz)
  have hzero : ∀ t ∈ L.faces, t.card = N + 1 → v ∉ t →
      ∀ z ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), G t z = 0 := by
    intro t ht htc hvt z hz
    have h2 : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ⊆ G t ⁻¹' {0} := by
      refine convexHull_min (fun u hu => ?_) ((convex_singleton _).affine_preimage _)
      have : u ≠ v := by rintro rfl; exact hvt hu
      show G t u = 0
      rw [hG t ht htc u hu]
      simp [f, this]
    exact h2 hz
  have hLip : ‖F x - F y‖ ≤ 1 / (θ * (θ * d)) * ‖x - y‖ := by
    refine lipschitz_of_pieces
      (fun t : {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ L.faces ∧ t.card = N + 1} =>
        convexHull ℝ ((t : Finset (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))))
      ?_ ?_ ?_ F _ (by positivity) ?_ x y
    · intro x
      obtain ⟨O, hO, hfin⟩ := hlf x
      exact ⟨O, hO, (hfin.preimage Subtype.val_injective.injOn).subset
        fun t ht => ⟨t.2.1, ht⟩⟩
    · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨T x, hT x, hTc x⟩, hTx x⟩
    · intro t
      exact (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    · rintro ⟨s, hs, hsc⟩ p hp q hq
      rw [hF s hs hsc p hp, hF s hs hsc q hq]
      by_cases hvs : v ∈ s
      · obtain ⟨c, hc⟩ := hfat s hs hsc
        have h1 := hgr t ht s hs htc hsc ⟨v, hv, hvs⟩
        refine slope_of_bounded (G s) c (by positivity) (fun z hz => hbound s hs hsc z (hc ?_)) p q
        exact closedBall_subset_closedBall (mul_le_mul_of_nonneg_left h1 hθ.le) hz
      · rw [hzero s hs hsc hvs p hp, hzero s hs hsc hvs q hq, sub_self, norm_zero]
        positivity
  have hFx : F x = a v • e := by
    rw [hF t ht htc x hx, ← hax]
    have h1 : ∀ z, G t z = (G t).linear z + G t 0 := fun z => congrFun (G t).decomp z
    have h2 : (G t) (∑ u ∈ t, a u • u) = ∑ u ∈ t, a u • f u := by
      rw [h1, map_sum]
      have h3 : ∀ u ∈ t, a u • f u = (G t).linear (a u • u) + a u • G t 0 := fun u hu => by
        rw [← hG t ht htc u hu, h1 u, smul_add, map_smul]
      rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← Finset.sum_smul, ha1, one_smul]
    rw [h2, Finset.sum_eq_single v]
    · simp [f]
    · intro u _ hu
      simp [f, hu]
    · exact fun h => absurd hv h
  rw [hFx, hF t' ht' htc' y hy, hzero t' ht' htc' hvt' y hy, sub_zero, norm_smul, he, mul_one,
    Real.norm_of_nonneg (ha0 v hv), ← dist_eq_norm] at hLip
  have h1 : dist x y ≤ θ * θ / (2 * (N + 1)) * d :=
    hxy.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le)
  have h2 : 1 / (θ * (θ * d)) * dist x y ≤ 1 / (θ * (θ * d)) * (θ * θ / (2 * (N + 1)) * d) := by
    gcongr
  have h3 : 1 / (θ * (θ * d)) * (θ * θ / (2 * ((N : ℝ) + 1)) * d) = 1 / ((N : ℝ) + 1) / 2 := by
    field_simp
  have h4 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- A contraction of a ball that almost fixes the centre has a fixed point. -/
theorem fixed_point_ball {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (G : V → V) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h0 : ‖G 0‖ ≤ ρ / 2)
    (h : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖G z - G z'‖ ≤ 1 / 2 * ‖z - z'‖) :
    ∃ z, ‖z‖ ≤ ρ ∧ G z = z := by
  have hmaps : MapsTo G (closedBall 0 ρ) (closedBall 0 ρ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    have h1 := h z 0 hz (by simpa using hρ)
    have h2 := norm_add_le (G z - G 0) (G 0)
    rw [sub_add_cancel] at h2
    rw [sub_zero] at h1
    linarith
  have hc : ContractingWith (1 / 2) (hmaps.restrict G (closedBall 0 ρ) (closedBall 0 ρ)) := by
    refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have := h z z' (mem_closedBall_zero_iff.1 z.2) (mem_closedBall_zero_iff.1 z'.2)
    rw [← dist_eq_norm, ← dist_eq_norm] at this
    change dist (G z) (G z') ≤ _
    refine this.trans (le_of_eq ?_)
    simp [Subtype.dist_eq]
  obtain ⟨z, hz, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hρ) (edist_ne_top _ _)
  exact ⟨z, mem_closedBall_zero_iff.1 hz, hfix⟩

/-- The analytic core. A set `X`, given with the pieces `H t` that contain its points, is straightened near each point
of `M` to the tangent plane `i m + W m` by a map `Ψ` close to the identity. A map `F` onto `i M` that is close to a
projection to `W m` near `i m` is then locally bi-Lipschitz on `X`, and maps `X` onto `i M`. -/
theorem analysis_core {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : V → V) (i : M → V) (H : ι → Set V) (d : ι → ℝ) (adj : ι → ι → Prop) (Xr : V → ι → Prop)
    (W : M → Submodule ℝ V) (P : M → V →L[ℝ] V) (Λ : M → ℝ) {θ R s : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1) (hs : s = R * θ / 100)
    (hd : ∀ t, 0 < d t) (hΛ : ∀ m, 1 ≤ Λ m) (hP : ∀ m v, ‖P m v‖ ≤ Λ m * ‖v‖)
    (hPW : ∀ m v, P m v ∈ W m) (hPid : ∀ m, ∀ w ∈ W m, P m w = w)
    (hF : ∀ x, ∃ m, F x = i m) (hFi : ∀ m, F (i m) = i m) (hcov : ∀ x, ∃ t, x ∈ H t)
    (hdia : ∀ t, ∀ x ∈ H t, ∀ y ∈ H t, dist x y ≤ d t) (hrefl : ∀ t, adj t t)
    (hadj : ∀ t t', adj t t' → d t' ≤ d t / θ ∧ ∃ v, v ∈ H t ∧ v ∈ H t')
    (hstar : ∀ t t' x y, x ∈ H t → y ∈ H t' → dist x y ≤ R * d t → adj t t')
    (hAL : ∀ m t, i m ∈ H t → ∀ x y, dist x (i m) ≤ 8 * d t / θ → dist y (i m) ≤ 8 * d t / θ →
      ‖F x - F y - P m (x - y)‖ ≤ s / Λ m ^ 2 * ‖x - y‖)
    (hXH : ∀ x t, Xr x t → x ∈ H t ∧ ∃ m, i m ∈ H t)
    (hΨ : ∀ m t, i m ∈ H t → ∃ Ψ : V → V,
      (∀ x y, ‖(Ψ x - x) - (Ψ y - y)‖ ≤ s / Λ m ^ 3 * ‖x - y‖) ∧
      (∀ t', adj t t' → ∀ x ∈ H t', dist (Ψ x) x ≤ s / Λ m ^ 3 * (d t / θ)) ∧
      (∀ t' x, adj t t' → Xr x t' → Ψ x - i m ∈ W m) ∧
      (∀ t' y, adj t t' → y ∈ H t' → y - i m ∈ W m → ∃ x, Xr x t' ∧ Ψ x = y)) :
    (∀ x y t, Xr x t → Xr y t → ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧
    (∀ x t, Xr x t → ∃ e : ℝ, 0 < e ∧ ∀ y t', Xr y t' → dist (F x) (F y) ≤ e →
      ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧ ∀ m, ∃ x t, Xr x t ∧ F x = i m := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 100 := by
    rw [hs]
    have : R * θ ≤ 1 * 1 := mul_le_mul hR1 hθ1 hθ.le zero_le_one
    linarith
  -- the small constants at a point
  have hk : ∀ m, ∃ k k₁ : ℝ, k = s / Λ m ^ 3 ∧ k₁ = s / Λ m ^ 2 ∧ 0 < k ∧ 0 < k₁ ∧ k ≤ s ∧ k₁ ≤ s ∧
      Λ m * k ≤ s ∧ Λ m ^ 2 * k₁ = s ∧ Λ m ^ 3 * k = s := by
    intro m
    have h1 := hΛ m
    have h0 : 0 < Λ m := by linarith
    refine ⟨_, _, rfl, rfl, by positivity, by positivity, div_le_self hs0.le (one_le_pow₀ h1),
      div_le_self hs0.le (one_le_pow₀ h1), ?_, by field_simp, by field_simp⟩
    have : Λ m * (s / Λ m ^ 3) = s / Λ m ^ 2 := by field_simp
    rw [this]
    exact div_le_self hs0.le (one_le_pow₀ h1)
  have hdθ : ∀ t, d t ≤ d t / θ := fun t => by
    rw [le_div_iff₀ hθ]
    exact mul_le_of_le_one_right (hd t).le hθ1
  have hsd : ∀ t, s * (d t / θ) = R * d t / 100 := fun t => by rw [hs]; field_simp
  have hnear : ∀ m t, i m ∈ H t → ∀ t' x, adj t t' → x ∈ H t' → dist x (i m) ≤ 2 * (d t / θ) := by
    intro m t hm t' x htt' hx
    obtain ⟨h1, v, hv, hv'⟩ := hadj t t' htt'
    have h2 := hdia t' x hx v hv'
    have h3 := hdia t v hv (i m) hm
    have h4 := dist_triangle x v (i m)
    linarith [hdθ t]
  -- points of `X` hardly move
  have hmove : ∀ m t, i m ∈ H t → ∀ t' x, adj t t' → Xr x t' → dist (F x) x ≤ R * d t / 8 := by
    intro m t hm t' x htt' hx
    obtain ⟨Ψ, -, h2, h3, -⟩ := hΨ m t hm
    obtain ⟨k, k₁, hkd, hk₁d, hk0, hk₁0, hks, hk₁s, hΛk, -, -⟩ := hk m
    have hal := hAL m t hm
    rw [← hk₁d] at hal
    rw [← hkd] at h2
    have hD : 0 < d t / θ := div_pos (hd t) hθ
    have hdt := hd t
    have hxm := hnear m t hm t' x htt' (hXH x t' hx).1
    have hz := h2 t' htt' x (hXH x t' hx).1
    have hzW := h3 t' x htt' hx
    set z := Ψ x
    have h8 : 8 * d t / θ = 8 * (d t / θ) := by ring
    have hzD : dist z x ≤ d t / θ := hz.trans (by
      calc k * (d t / θ) ≤ 1 * (d t / θ) := by gcongr; linarith
        _ = _ := one_mul _)
    have hzm : dist z (i m) ≤ 3 * (d t / θ) := by linarith [dist_triangle z x (i m)]
    have e1 := hal z (i m) (by rw [h8]; linarith) (by rw [dist_self]; positivity)
    rw [hFi, hPid m _ hzW] at e1
    have e2 : F z - i m - (z - i m) = F z - z := by abel
    rw [e2, ← dist_eq_norm, ← dist_eq_norm] at e1
    have e3 := hal x z (by rw [h8]; linarith) (by rw [h8]; linarith)
    have e4 := hP m (x - z)
    have e5 : F x - F z = (F x - F z - P m (x - z)) + P m (x - z) := by abel
    have e6 := norm_add_le (F x - F z - P m (x - z)) (P m (x - z))
    rw [← e5] at e6
    rw [← dist_eq_norm x z, dist_comm x z] at e3 e4
    rw [← dist_eq_norm] at e6
    have h1 : k₁ * dist z (i m) ≤ s * (3 * (d t / θ)) := by gcongr
    have h1' : k₁ * dist z x ≤ s * (d t / θ) := by gcongr
    have h1'' : Λ m * dist z x ≤ s * (d t / θ) := by
      calc Λ m * dist z x ≤ Λ m * (k * (d t / θ)) := by
            gcongr; linarith [hΛ m]
        _ = (Λ m * k) * (d t / θ) := by ring
        _ ≤ _ := by gcongr
    have h1''' : dist z x ≤ s * (d t / θ) := hz.trans (by gcongr)
    have h9 := dist_triangle4 (F x) (F z) z x
    have h10 := hsd t
    have h11 : 0 < R * d t := mul_pos hR (hd t)
    linarith
  -- the bi-Lipschitz estimate for neighbouring points
  have hcore : ∀ t t' x y, adj t t' → Xr x t → Xr y t' → ‖x - y‖ ≤ 2 * ‖F x - F y‖ := by
    intro t t' x y htt' hx hy
    obtain ⟨hxt, m, hm⟩ := hXH x t hx
    obtain ⟨Ψ, h1, -, h3, -⟩ := hΨ m t hm
    obtain ⟨k, k₁, hkd, hk₁d, hk0, hk₁0, hks, hk₁s, hΛk, -, -⟩ := hk m
    have hD : 0 < d t / θ := div_pos (hd t) hθ
    have h8 : 8 * d t / θ = 8 * (d t / θ) := by ring
    have hxm := hnear m t hm t x (hrefl t) hxt
    have hym := hnear m t hm t' y htt' (hXH y t' hy).1
    have e1 := hAL m t hm x y (by rw [h8]; linarith) (by rw [h8]; linarith)
    have e2 := h1 x y
    rw [← hk₁d] at e1
    rw [← hkd] at e2
    have hW : Ψ x - Ψ y ∈ W m := by
      have := (W m).sub_mem (h3 t x (hrefl t) hx) (h3 t' y htt' hy)
      rwa [sub_sub_sub_cancel_right] at this
    have e3 := hPid m _ hW
    have e4 : P m (x - y) = (x - y) + ((Ψ x - x) - (Ψ y - y)) - P m ((Ψ x - x) - (Ψ y - y)) := by
      have h9 : P m (x - y) = P m (Ψ x - Ψ y) - P m ((Ψ x - x) - (Ψ y - y)) := by
        rw [← map_sub]; congr 1; abel
      rw [h9, e3]; abel
    have e5 := hP m ((Ψ x - x) - (Ψ y - y))
    set q := (Ψ x - x) - (Ψ y - y)
    have e6 : x - y = (F x - F y) - (F x - F y - P m (x - y)) - q + P m q := by rw [e4]; abel
    have e7 : ‖x - y‖ ≤ ‖F x - F y‖ + ‖F x - F y - P m (x - y)‖ + ‖q‖ + ‖P m q‖ := by
      conv_lhs => rw [e6]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_sub_le _ _
    have hu := norm_nonneg (x - y)
    have e8 : k₁ * ‖x - y‖ ≤ s * ‖x - y‖ := by gcongr
    have e9 : k * ‖x - y‖ ≤ s * ‖x - y‖ := by gcongr
    have e10 : Λ m * ‖q‖ ≤ s * ‖x - y‖ := by
      calc Λ m * ‖q‖ ≤ Λ m * (k * ‖x - y‖) := by gcongr; linarith [hΛ m]
        _ = (Λ m * k) * ‖x - y‖ := by ring
        _ ≤ _ := by gcongr
    have e11 : s * ‖x - y‖ ≤ 1 / 100 * ‖x - y‖ := by gcongr
    linarith
  refine ⟨fun x y t hx hy => hcore t t x y (hrefl t) hx hy,
    fun x t hx => ⟨R * d t / 8, by have := hd t; positivity, fun y t' hy hxy => ?_⟩, fun m => ?_⟩
  · obtain ⟨hxt, m, hm⟩ := hXH x t hx
    obtain ⟨hyt, m', hm'⟩ := hXH y t' hy
    have h1 := hmove m t hm t x (hrefl t) hx
    have h2 := hmove m' t' hm' t' y (hrefl t') hy
    have h3 := dist_triangle4 x (F x) (F y) y
    rw [dist_comm x (F x)] at h3
    have hp : 0 < R * d t := mul_pos hR (hd t)
    have hp' : 0 < R * d t' := mul_pos hR (hd t')
    rcases le_total (d t') (d t) with h | h
    · have h4 : R * d t' ≤ R * d t := by gcongr
      exact hcore t t' x y (hstar t t' x y hxt hyt (by linarith)) hx hy
    · have h4 : R * d t ≤ R * d t' := by gcongr
      have := hcore t' t y x (hstar t' t y x hyt hxt (by rw [dist_comm]; linarith)) hy hx
      rwa [norm_sub_rev, norm_sub_rev (F x)]
  · obtain ⟨t, hm⟩ := hcov (i m)
    obtain ⟨Ψ, h1, h2, h3, h4⟩ := hΨ m t hm
    obtain ⟨k, k₁, hkd, hk₁d, hk0, hk₁0, hks, hk₁s, hΛk, hΛ2, hΛ3⟩ := hk m
    have hal := hAL m t hm
    rw [← hk₁d] at hal
    rw [← hkd] at h1 h2
    have hΛ1 := hΛ m
    have hΛ0 : 0 < Λ m := by linarith
    have hD : 0 < d t / θ := div_pos (hd t) hθ
    have h8 : 8 * d t / θ = 8 * (d t / θ) := by ring
    have hdt := hd t
    set ρ := R * d t / Λ m with hρ
    have hρ0 : 0 < ρ := by positivity
    have hPz : ∀ z, ‖z‖ ≤ ρ → ‖P m z‖ ≤ R * d t := fun z hz => by
      calc ‖P m z‖ ≤ Λ m * ‖z‖ := hP m z
        _ ≤ Λ m * ρ := by gcongr
        _ = R * d t := by rw [hρ]; field_simp
    -- the preimage in `X` of a small tangent vector
    have ha : ∀ z, ∃ a, ‖z‖ ≤ ρ → ∃ t', adj t t' ∧ Xr a t' ∧ Ψ a = i m + P m z := by
      intro z
      by_cases hz : ‖z‖ ≤ ρ
      · obtain ⟨t', ht'⟩ := hcov (i m + P m z)
        have h5 : adj t t' := hstar t t' (i m) _ hm ht' (by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hPz z hz)
        obtain ⟨a, ha1, ha2⟩ := h4 t' _ h5 ht' (by rw [add_sub_cancel_left]; exact hPW m z)
        exact ⟨a, fun _ => ⟨t', h5, ha1, ha2⟩⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose a ha using ha
    have hanear : ∀ z, ‖z‖ ≤ ρ → dist (a z) (i m) ≤ 2 * (d t / θ) := fun z hz => by
      obtain ⟨t', h5, h6, -⟩ := ha z hz
      exact hnear m t hm t' _ h5 (hXH _ _ h6).1
    obtain ⟨z, hz, hfix⟩ := fixed_point_ball (fun z => P m z - P m (F (a z) - i m)) hρ0.le (by
        obtain ⟨t', h5, h6, h7⟩ := ha 0 (by simpa using hρ0.le)
        have h9 := h2 t' h5 _ (hXH _ _ h6).1
        rw [h7, map_zero, add_zero] at h9
        have e1 := hal (a 0) (i m) (by
          rw [h8]; linarith [hanear 0 (by simpa using hρ0.le)]) (by rw [dist_self]; positivity)
        rw [hFi, ← dist_eq_norm (a 0), dist_comm (a 0)] at e1
        have e2 := hP m (a 0 - i m)
        rw [← dist_eq_norm (a 0), dist_comm (a 0)] at e2
        have e3 := norm_add_le (F (a 0) - i m - P m (a 0 - i m)) (P m (a 0 - i m))
        rw [sub_add_cancel] at e3
        have e4 : ‖F (a 0) - i m‖ ≤ 2 * Λ m * (k * (d t / θ)) := by
          have : k₁ * dist (i m) (a 0) ≤ Λ m * dist (i m) (a 0) := by gcongr; linarith
          have h10 : Λ m * dist (i m) (a 0) ≤ Λ m * (k * (d t / θ)) := by gcongr
          linarith
        rw [map_zero, zero_sub, norm_neg]
        calc ‖P m (F (a 0) - i m)‖ ≤ Λ m * ‖F (a 0) - i m‖ := hP m _
          _ ≤ Λ m * (2 * Λ m * (k * (d t / θ))) := by gcongr
          _ = 2 * (Λ m ^ 3 * k) * (d t / θ) / Λ m := by field_simp
          _ = 2 * (s * (d t / θ)) / Λ m := by rw [hΛ3]; ring
          _ = ρ / 50 := by rw [hsd, hρ]; ring
          _ ≤ ρ / 2 := by linarith) (by
      intro z z' hz hz'
      obtain ⟨t₁, -, -, h7⟩ := ha z hz
      obtain ⟨t₂, -, -, h7'⟩ := ha z' hz'
      have e1 := hal (a z) (a z') (by rw [h8]; linarith [hanear z hz])
        (by rw [h8]; linarith [hanear z' hz'])
      have e2 := h1 (a z) (a z')
      set b := a z - a z' with hb
      set w := P m (z - z') with hw
      have hwW : w ∈ W m := hPW m _
      have e3 : (Ψ (a z) - a z) - (Ψ (a z') - a z') = w - b := by
        rw [h7, h7', hw, hb, map_sub]; abel
      rw [e3] at e2
      have hb2 : ‖b‖ ≤ 2 * ‖w‖ := by
        have h9 := norm_sub_norm_le b w
        rw [norm_sub_rev w b] at e2
        have h10 : k * ‖b‖ ≤ 1 / 2 * ‖b‖ := by gcongr; linarith
        linarith
      have e4 : (P m z - P m (F (a z) - i m)) - (P m z' - P m (F (a z') - i m)) =
          -P m ((F (a z) - F (a z') - P m b) - P m (w - b)) := by
        have h9 : P m w = w := hPid m w hwW
        have l1 : (P m z - P m (F (a z) - i m)) - (P m z' - P m (F (a z') - i m)) =
            w - P m (F (a z) - F (a z')) := by
          rw [hw]; simp only [map_sub]; abel
        have l2 : P m ((F (a z) - F (a z') - P m b) - P m (w - b)) = P m (F (a z) - F (a z')) - w := by
          rw [(P m).map_sub (F (a z) - F (a z') - P m b), hPid m _ (hPW m (w - b)),
            (P m).map_sub (F (a z) - F (a z')), hPid m _ (hPW m b), (P m).map_sub w b, h9]
          abel
        rw [l1, l2]; abel
      have e5 : ‖w‖ ≤ Λ m * ‖z - z'‖ := hP m _
      have e6 : ‖P m (w - b)‖ ≤ Λ m * (k * ‖b‖) := (hP m _).trans (by gcongr)
      show ‖(P m z - P m (F (a z) - i m)) - (P m z' - P m (F (a z') - i m))‖ ≤ _
      rw [e4, norm_neg]
      have h12 := norm_nonneg (z - z')
      calc ‖P m ((F (a z) - F (a z') - P m b) - P m (w - b))‖
          ≤ Λ m * ‖(F (a z) - F (a z') - P m b) - P m (w - b)‖ := hP m _
        _ ≤ Λ m * (k₁ * ‖b‖ + Λ m * (k * ‖b‖)) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add e1 e6)
        _ ≤ Λ m * (k₁ * (2 * (Λ m * ‖z - z'‖)) + Λ m * (k * (2 * (Λ m * ‖z - z'‖)))) := by
          have : ‖b‖ ≤ 2 * (Λ m * ‖z - z'‖) := by linarith
          gcongr
        _ = 2 * (Λ m ^ 2 * k₁) * ‖z - z'‖ + 2 * (Λ m ^ 3 * k) * ‖z - z'‖ := by ring
        _ = 4 * s * ‖z - z'‖ := by rw [hΛ2, hΛ3]; ring
        _ ≤ 1 / 2 * ‖z - z'‖ := by gcongr; linarith)
    obtain ⟨t', h5, h6, h7⟩ := ha z hz
    refine ⟨a z, t', h6, ?_⟩
    have hzW : z ∈ W m := by rw [← hfix]; exact (W m).sub_mem (hPW m _) (hPW m _)
    have hker : P m (F (a z) - i m) = 0 := by
      have : P m z - P m (F (a z) - i m) = z := hfix
      rw [hPid m z hzW] at this
      simpa using this
    have h9 := hmove m t hm t' _ h5 h6
    have h10 : dist (F (a z)) (i m) ≤ 8 * d t / θ := by
      have h11 := dist_triangle (F (a z)) (a z) (i m)
      have h12 := hanear z hz
      have h13 : R * d t ≤ 1 * d t := by gcongr
      have h14 := hdθ t
      rw [h8]
      linarith
    obtain ⟨m₁, hm₁⟩ := hF (a z)
    have h11 := hal (F (a z)) (i m) h10 (by rw [dist_self]; positivity)
    rw [hker, sub_zero, hFi, hm₁, hFi] at h11
    have h12 := norm_nonneg (i m₁ - i m)
    have h13 : k₁ * ‖i m₁ - i m‖ ≤ 1 / 2 * ‖i m₁ - i m‖ := by gcongr; linarith
    rw [hm₁]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- The scale at which `i ∘ r` is close to its derivative, a projection to the tangent plane. -/
theorem retraction_scale {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)) (hi : ContMDiff (𝓡 n) (𝓡 N) ∞ i)
    (hic : Topology.IsClosedEmbedding i)
    (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M) (hU : IsOpen U)
    (hiU : range i ⊆ U) (hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U) (hri : ∀ x, r (i x) = x)
    {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∃ Λ : EuclideanSpace ℝ (Fin N) → ℝ, Continuous Λ ∧ (∀ x, 1 ≤ Λ x) ∧
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
    ∀ m, ∃ P : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
      (∀ v, ‖P v‖ ≤ Λ (i m) * ‖v‖) ∧ (∀ v, ∃ u, P v = mfderiv (𝓡 n) (𝓡 N) i m u) ∧
      (∀ u, P (mfderiv (𝓡 n) (𝓡 N) i m u) = mfderiv (𝓡 n) (𝓡 N) i m u) ∧
      ∀ d, d ≤ g (i m) → ∀ x, dist x (i m) ≤ C * d → x ∈ U ∧
        HasFDerivAt (fun y => i (r y)) (fderiv ℝ (fun y => i (r y)) x) x ∧
        ‖fderiv ℝ (fun y => i (r y)) x - P‖ ≤ s / Λ (i m) ^ 4 := by
  classical
  set F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y => i (r y) with hF
  have hFs : ContDiffOn ℝ ∞ F U := contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn hr)
  have hFc : ContinuousOn (fderiv ℝ F) U := hFs.continuousOn_fderiv_of_isOpen hU (by simp)
  have hFd : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hFs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcat : ∀ p ∈ U, ContinuousAt (fderiv ℝ F) p := fun p hp => hFc.continuousAt (hU.mem_nhds hp)
  -- a continuous bound for the derivative along the submanifold
  obtain ⟨Λ, hΛ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p => {l : ℝ | 1 ≤ l ∧ (p ∈ range i → ‖fderiv ℝ F p‖ ≤ l)})
    (fun p => by
      refine OrdConnected.convex ⟨?_⟩
      rintro a ⟨ha, ha'⟩ b _ c hc
      exact ⟨ha.trans hc.1, fun h => (ha' h).trans hc.1⟩)
    (fun p => by
      by_cases hp : p ∈ range i
      · refine ⟨‖fderiv ℝ F p‖ + 1, ?_⟩
        have h1 : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ F y‖ < ‖fderiv ℝ F p‖ + 1 :=
          (hcat p (hiU hp)).norm.eventually (gt_mem_nhds (lt_add_one _))
        exact h1.mono fun y hy => ⟨by linarith [norm_nonneg (fderiv ℝ F p)], fun _ => hy.le⟩
      · refine ⟨1, ?_⟩
        filter_upwards [hic.isClosed_range.isOpen_compl.mem_nhds hp] with y hy
        exact ⟨le_rfl, fun h => absurd h hy⟩)
  have hΛ1 : ∀ x, 1 ≤ Λ x := fun x => (hΛ x).1
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p => {e : ℝ | 0 < e ∧ (p ∈ range i → ∀ x, dist x p ≤ C * e → x ∈ U ∧
      ‖fderiv ℝ F x - fderiv ℝ F p‖ ≤ s / Λ p ^ 4)})
    (fun p => by
      refine OrdConnected.convex ⟨?_⟩
      rintro a ⟨ha, _⟩ b ⟨_, hb⟩ c hc
      exact ⟨ha.trans_le hc.1, fun h x hx => hb h x (hx.trans (by gcongr; exact hc.2))⟩)
    (fun p => by
      by_cases hp : p ∈ range i
      swap
      · refine ⟨1, ?_⟩
        filter_upwards [hic.isClosed_range.isOpen_compl.mem_nhds hp] with y hy
        exact ⟨one_pos, fun h => absurd h hy⟩
      set l := Λ p + 1 with hl
      have hl0 : 0 < l := by linarith [hΛ1 p]
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ U ∧ dist (fderiv ℝ F y) (fderiv ℝ F p) < s / l ^ 4 / 2 :=
        Filter.Eventually.and (hU.mem_nhds (hiU hp))
          ((hcat p (hiU hp)).eventually (Metric.ball_mem_nhds _ (by positivity)))
      obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨e / (4 * C), ?_⟩
      have h2 : ∀ᶠ y in 𝓝 p, Λ y < l := Λ.continuous.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _))
      filter_upwards [h2, Metric.ball_mem_nhds p (half_pos he)] with y hy hyp
      refine ⟨by positivity, fun _ x hx => ?_⟩
      have h3 : C * (e / (4 * C)) = e / 4 := by field_simp
      rw [h3] at hx
      rw [mem_ball] at hyp
      have h4 := hb (show dist x p < e by linarith [dist_triangle x y p])
      have h5 := hb (show dist y p < e by linarith)
      refine ⟨h4.1, ?_⟩
      rw [← dist_eq_norm]
      have h6 := dist_triangle_right (fderiv ℝ F x) (fderiv ℝ F y) (fderiv ℝ F p)
      have h7 : s / l ^ 4 ≤ s / Λ y ^ 4 := by
        have := hΛ1 y
        gcongr
      linarith [h4.2, h5.2])
  refine ⟨Λ, Λ.continuous, hΛ1, g, g.continuous, fun x => (hg x).1, fun m => ?_⟩
  have hmU : i m ∈ U := hiU (mem_range_self m)
  have hrd : MDifferentiableAt (𝓡 N) (𝓡 n) r (i m) :=
    (hr.contMDiffAt (hU.mem_nhds hmU)).mdifferentiableAt (by simp)
  have hid' : ∀ y, MDifferentiableAt (𝓡 n) (𝓡 N) i y := fun y => hi.mdifferentiableAt (by simp)
  refine ⟨fderiv ℝ F (i m), fun v => ?_, fun v => ?_, fun u => ?_, fun d hd x hx => ?_⟩
  · exact ((fderiv ℝ F (i m)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hΛ (i m)).2 (mem_range_self m)) (norm_nonneg v))
  · have h1 : mfderiv (𝓡 N) (𝓡 N) F (i m) =
        (mfderiv (𝓡 n) (𝓡 N) i (r (i m))).comp (mfderiv (𝓡 N) (𝓡 n) r (i m)) :=
      mfderiv_comp (i m) (hid' _) hrd
    rw [← mfderiv_eq_fderiv, h1]
    have h2 : ∀ m', m' = m → ∀ w : EuclideanSpace ℝ (Fin n),
        ∃ u : EuclideanSpace ℝ (Fin n), (mfderiv (𝓡 n) (𝓡 N) i m' : _ →L[ℝ] _) w =
          (mfderiv (𝓡 n) (𝓡 N) i m : _ →L[ℝ] _) u := by
      rintro _ rfl w; exact ⟨w, rfl⟩
    exact h2 _ (hri m) _
  · have h1 : mfderiv (𝓡 n) (𝓡 N) (F ∘ i) m =
        (mfderiv (𝓡 N) (𝓡 N) F (i m)).comp (mfderiv (𝓡 n) (𝓡 N) i m) :=
      mfderiv_comp m (hFd _ hmU).differentiableAt.mdifferentiableAt (hid' m)
    have h2 : F ∘ i = i := funext fun x => congrArg i (hri x)
    rw [h2, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L u) h1).symm
  · obtain ⟨h1, h2⟩ := (hg (i m)).2 (mem_range_self m) x (hx.trans (by gcongr))
    exact ⟨h1, hFd x h1, h2⟩

/-- A face whose interior point lies in another face is contained in it. -/
theorem face_subset_of_interior {V : Type*} [AddCommGroup V] [Module ℝ V] (L : SimplicialComplex ℝ V)
    {s s' : Finset V} (hs : s ∈ L.faces) (hs' : s' ∈ L.faces) {x : V}
    (h : ∃ a : V → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = x)
    (hx : x ∈ convexHull ℝ (s' : Set V)) : s ⊆ s' := by
  classical
  obtain ⟨a, ha0, ha1, hax⟩ := h
  have h1 := L.inter_subset_convexHull hs hs'
    ⟨(mem_hull_iff _ _).2 ⟨a, fun v hv => (ha0 v hv).le, ha1, hax⟩, hx⟩
  rw [← Finset.coe_inter] at h1
  obtain ⟨b, -, hb1, hbx⟩ := (mem_hull_iff _ _).1 h1
  have e1 : ∑ v ∈ s, (if v ∈ s' then b v else 0) = 1 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hb1]
  have e2 : ∑ v ∈ s, (if v ∈ s' then b v else 0) • v = x := by
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hbx]
  have h3 := affineIndependent_iff.1 (L.indep hs) Finset.univ
    (fun v => a v - if (v : V) ∈ s' then b v else 0)
    (by rw [Finset.sum_coe_sort s fun v => a v - if v ∈ s' then b v else 0,
          Finset.sum_sub_distrib, ha1, e1, sub_self])
    (by rw [Finset.sum_coe_sort s fun v => (a v - if v ∈ s' then b v else 0) • v]
        simp only [sub_smul]
        rw [Finset.sum_sub_distrib, hax, e2, sub_self])
  intro v hv
  by_contra hvs
  have h4 := h3 ⟨v, hv⟩ (Finset.mem_univ _)
  simp only [hvs, if_false, sub_zero] at h4
  exact (ha0 v hv).ne' h4

/-- The map that is affine on each simplex of a triangulation, with small prescribed values at the vertices, has a small
Lipschitz constant. -/
theorem pl_extension {N : ℕ} (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (hcov : ∀ x, ∃ t ∈ K.faces, t.card = N + 1 ∧ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    (hlf : ∀ x, ∃ O ∈ nhds x, {s ∈ K.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite)
    (f : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N))) {c : ℝ} (hc : 0 < c)
    (hf : ∀ t ∈ K.faces, t.card = N + 1 → ∃ z ρ, 0 < ρ ∧
      closedBall z ρ ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ∧ ∀ v ∈ t, ‖f v‖ ≤ c * ρ) :
    ∃ F : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)), (∀ x y, ‖F x - F y‖ ≤ c * ‖x - y‖) ∧
      ∀ t ∈ K.faces, t.card = N + 1 → ∃ G : (EuclideanSpace ℝ (Fin N)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin N)), (∀ v ∈ t, G v = f v) ∧
        ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), F x = G x := by
  classical
  have hG : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), ∃ g : (EuclideanSpace ℝ (Fin N)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin N)),
      t ∈ K.faces → t.card = N + 1 → ∀ v ∈ t, g v = f v := by
    intro t
    by_cases ht : t ∈ K.faces ∧ t.card = N + 1
    · obtain ⟨g, hg⟩ := affine_extension t (K.indep ht.1) ht.2 f
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨AffineMap.id ℝ _, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose G hG using hG
  choose T hT hTc hTx using hcov
  have hF : ∀ t ∈ K.faces, t.card = N + 1 → ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), G (T x) x = G t x := by
    intro t ht htc x hx
    have h1 := K.inter_subset_convexHull (hT x) ht ⟨hTx x, hx⟩
    have h2 : convexHull ℝ ((T x : Set (EuclideanSpace ℝ (Fin N))) ∩ t) ⊆ (G (T x) - G t) ⁻¹' {0} := by
      refine convexHull_min (fun v hv => ?_) ((convex_singleton _).affine_preimage _)
      show G (T x) v - G t v = 0
      rw [hG _ (hT x) (hTc x) v hv.1, hG t ht htc v hv.2, sub_self]
    exact sub_eq_zero.1 (h2 h1)
  refine ⟨fun x => G (T x) x, ?_, fun t ht htc => ⟨G t, hG t ht htc, hF t ht htc⟩⟩
  refine lipschitz_of_pieces
    (fun t : {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ K.faces ∧ t.card = N + 1} =>
      convexHull ℝ ((t : Finset (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)))) ?_ ?_ ?_ _ c hc.le ?_
  · intro x
    obtain ⟨O, hO, hfin⟩ := hlf x
    exact ⟨O, hO, (hfin.preimage Subtype.val_injective.injOn).subset fun t ht => ⟨t.2.1, ht⟩⟩
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨T x, hT x, hTc x⟩, hTx x⟩
  · intro t
    exact (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  · rintro ⟨t, ht, htc⟩ x hx y hy
    show ‖G (T x) x - G (T y) y‖ ≤ _
    rw [hF t ht htc x hx, hF t ht htc y hy]
    obtain ⟨z, ρ, hρ, hball, hsm⟩ := hf t ht htc
    have hcρ : 0 < c * ρ := by positivity
    have h2 : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ⊆ G t ⁻¹' closedBall 0 (c * ρ) := by
      refine convexHull_min (fun u hu => ?_) ((convex_closedBall _ _).affine_preimage _)
      rw [mem_preimage, mem_closedBall_zero_iff, hG t ht htc u hu]
      exact hsm u hu
    have h3 := slope_of_bounded ((c * ρ)⁻¹ • G t) z hρ (fun w hw => by
      have h4 := mem_closedBall_zero_iff.1 (h2 (hball hw))
      show ‖(c * ρ)⁻¹ • G t w‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hcρ, mul_one]
      exact h4) x y
    have h5 : ((c * ρ)⁻¹ • G t) x - ((c * ρ)⁻¹ • G t) y = (c * ρ)⁻¹ • (G t x - G t y) := by
      rw [smul_sub]; rfl
    rw [h5, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hcρ] at h3
    calc _ ≤ _ := h3
      _ = _ := by field_simp

theorem chain_max {V : Type*} (C : Finset (Finset V)) (hC : C.Nonempty)
    (hch : IsChain (· ⊆ ·) (C : Set (Finset V))) : ∃ s ∈ C, ∀ s' ∈ C, s' ⊆ s := by
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image Finset.card hC
  refine ⟨s, hs, fun s' hs' => ?_⟩
  rcases hch.total (Finset.mem_coe.2 hs) (Finset.mem_coe.2 hs') with h | h
  · exact (Finset.eq_of_subset_of_card_le h (hmax s' hs')).symm.subset
  · exact h

theorem chain_min {V : Type*} (C : Finset (Finset V)) (hC : C.Nonempty)
    (hch : IsChain (· ⊆ ·) (C : Set (Finset V))) : ∃ s ∈ C, ∀ s' ∈ C, s ⊆ s' := by
  obtain ⟨s, hs, hmin⟩ := C.exists_min_image Finset.card hC
  refine ⟨s, hs, fun s' hs' => ?_⟩
  rcases hch.total (Finset.mem_coe.2 hs) (Finset.mem_coe.2 hs') with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin s' hs')).symm.subset

/-- A chain of nonempty subsets of `t` extends to a full flag. -/
theorem full_chain {V : Type*} [DecidableEq V] {N : ℕ} (t : Finset V) (htc : t.card = N + 1)
    (C : Finset (Finset V)) (hC : C.Nonempty) (hch : IsChain (· ⊆ ·) (C : Set (Finset V)))
    (hCt : ∀ s ∈ C, s.Nonempty ∧ s ⊆ t) : ∃ C' : Finset (Finset V), C ⊆ C' ∧
      IsChain (· ⊆ ·) (C' : Set (Finset V)) ∧ (∀ s ∈ C', s.Nonempty ∧ s ⊆ t) ∧
      C'.card = N + 1 := by
  obtain ⟨s, hs, hmin⟩ := chain_min C hC hch
  obtain ⟨v, hv⟩ := (hCt s hs).1
  obtain ⟨C', h1, h2, h3, h4⟩ := chain_extend t N {v}
    (Finset.singleton_subset_iff.2 ((hCt s hs).2 hv)) (by rw [htc, Finset.card_singleton, add_comm])
    C hch (fun s' hs' => ⟨Finset.singleton_subset_iff.2 (hmin s' hs' hv), (hCt s' hs').2⟩)
  exact ⟨C', h1, h2, fun s hs => ⟨⟨v, Finset.singleton_subset_iff.1 (h3 s hs).1⟩, (h3 s hs).2⟩, h4⟩

/-- Basic properties of a derived subdivision `K` of a triangulation `L`. -/
theorem derived_facts {N : ℕ} (L K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (p : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)))
    (hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1)
    (hlf : ∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite)
    (hp : ∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s)
    (hK : ∀ c : Finset (EuclideanSpace ℝ (Fin N)), c ∈ K.faces ↔ ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧
      (∀ s ∈ C, s ∈ L.faces) ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧ (c : Set (EuclideanSpace ℝ (Fin N))) = p '' C) :
    InjOn p L.faces ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
      ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧
        (∀ s ∈ C, s.Nonempty ∧ s ⊆ t) ∧ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ K.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ c ∈ K.faces, c.card = N + 1 → ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), ∃ t ∈ L.faces, t.card = N + 1 ∧
      IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧ C.card = N + 1 ∧ (∀ s ∈ C, s ∈ L.faces ∧ s ⊆ t) ∧
      (c : Set (EuclideanSpace ℝ (Fin N))) = p '' C) := by
  classical
  have hpm : ∀ s ∈ L.faces, p s ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := fun s hs => by
    obtain ⟨a, h1, h2, h3⟩ := hp s hs
    exact (mem_hull_iff _ _).2 ⟨a, fun v hv => (h1 v hv).le, h2, h3⟩
  have hinj : InjOn p L.faces := fun s hs s' hs' h =>
    (face_subset_of_interior L hs hs' (hp s hs) (h ▸ hpm s' hs')).antisymm
      (face_subset_of_interior L hs' hs (hp s' hs') (h ▸ hpm s hs))
  refine ⟨hinj, fun t ht htc x hx => ?_, fun x => ?_, fun c hc hcc => ?_⟩
  · obtain ⟨C, h1, h2, h3, h4⟩ := chain_cover (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) 0 p _ t rfl
      (fun s hs hsne _ => ⟨Submodule.mem_top, hp s (L.down_closed ht hs hsne)⟩) x hx Submodule.mem_top
    exact ⟨C, h1, h2, fun s hs => ⟨(h3 s hs).2.1, (h3 s hs).1⟩, h4⟩
  · obtain ⟨O, hO, hfin⟩ := hlf x
    refine ⟨O, hO, ((hfin.toFinset.biUnion fun s => (s.powerset.image p).powerset).finite_toSet).subset ?_⟩
    rintro c ⟨hc, y, hyc, hyO⟩
    obtain ⟨C, hCne, hCL, hch, hcC⟩ := (hK c).1 hc
    obtain ⟨s, hs, hmax⟩ := chain_max C hCne hch
    have h1 : convexHull ℝ (c : Set (EuclideanSpace ℝ (Fin N))) ⊆ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [hcC]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨s', hs', rfl⟩
      exact convexHull_mono (Finset.coe_subset.2 (hmax s' hs')) (hpm s' (hCL s' hs'))
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨s, hfin.mem_toFinset.2 ⟨hCL s hs, y, h1 hyc, hyO⟩, Finset.mem_powerset.2 fun v hv => ?_⟩
    obtain ⟨s', hs', rfl⟩ := (hcC ▸ Finset.mem_coe.2 hv : v ∈ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
    exact Finset.mem_image_of_mem p (Finset.mem_powerset.2 (hmax s' hs'))
  · obtain ⟨C, hCne, hCL, hch, hcC⟩ := (hK c).1 hc
    obtain ⟨s, hs, hmax⟩ := chain_max C hCne hch
    obtain ⟨t, ht, hst, htc⟩ := hpure s (hCL s hs)
    refine ⟨C, t, ht, htc, hch, ?_, fun s' hs' => ⟨hCL s' hs', (hmax s' hs').trans hst⟩, hcC⟩
    have h1 : c = C.image p := Finset.coe_injective (by rw [hcC, Finset.coe_image])
    rw [← hcc, h1, Finset.card_image_of_injOn (hinj.mono fun s hs => hCL s hs)]

/-- The average of interior points of faces that together have all vertices is an interior point. -/
theorem average_pos {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (A : Finset V)
    (S : Finset (Finset V)) (hS : ∀ s ∈ S, s ⊆ A) (hSne : S.Nonempty) (x : Finset V → V)
    (hx : ∀ s ∈ S, ∃ a : V → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = x s) (hcov : ∀ v ∈ A, ∃ s ∈ S, v ∈ s) :
    ∃ a : V → ℝ, (∀ v ∈ A, 0 < a v) ∧ ∑ v ∈ A, a v = 1 ∧
      ∑ v ∈ A, a v • v = (S.card : ℝ)⁻¹ • ∑ s ∈ S, x s := by
  have hx' : ∀ s, ∃ a : V → ℝ, s ∈ S → (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = x s := fun s => by
    by_cases hs : s ∈ S
    · obtain ⟨a, ha⟩ := hx s hs; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose a ha using hx'
  obtain ⟨e, he, hea⟩ : ∃ e : ℝ, 0 < e ∧ ∀ s ∈ S, ∀ v ∈ s, e ≤ a s v := by
    set Q : Finset ℝ := S.biUnion fun s => s.image (a s) with hQ
    have hmem : ∀ s ∈ S, ∀ v ∈ s, a s v ∈ Q := fun s hs v hv =>
      Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem _ hv⟩
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs v hv => by
        have := hmem s hs v hv
        rw [h] at this
        exact absurd this (Finset.notMem_empty _)⟩
    · refine ⟨Q.min' h, ?_, fun s hs v hv => Q.min'_le _ (hmem s hs v hv)⟩
      obtain ⟨s, hs, h1⟩ := Finset.mem_biUnion.1 (Q.min'_mem h)
      obtain ⟨v, hv, h2⟩ := Finset.mem_image.1 h1
      rw [← h2]
      exact (ha s hs).1 v hv
  obtain ⟨b, h1, h2, h3⟩ := average_interior A S hS hSne x he.le
    (fun s hs => ⟨a s, hea s hs, (ha s hs).2⟩) hcov
  exact ⟨b, fun v hv => lt_of_lt_of_le (by positivity) (h1 v hv), h2, h3⟩

theorem average_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} (S : Finset ι)
    (hS : S.Nonempty) (x y : ι → V) {d : ℝ} (h : ∀ s ∈ S, dist (x s) (y s) ≤ d) :
    ‖(S.card : ℝ)⁻¹ • ∑ s ∈ S, y s - (S.card : ℝ)⁻¹ • ∑ s ∈ S, x s‖ ≤ d := by
  have hk : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 hS)
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hk]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ d fun s hs => ?_).trans ?_)
  · rw [← dist_eq_norm, dist_comm]; exact h s hs
  · rw [nsmul_eq_mul]

theorem average_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) (o : V)
    {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (x : ι → V) (h : ∀ s ∈ S, x s - o ∈ W) :
    (S.card : ℝ)⁻¹ • ∑ s ∈ S, x s - o ∈ W := by
  have hk : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hS).ne'
  have h1 : (S.card : ℝ)⁻¹ • ∑ s ∈ S, x s - o = (S.card : ℝ)⁻¹ • ∑ s ∈ S, (x s - o) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  rw [h1]
  exact W.smul_mem _ (W.sum_mem h)

/-- **Straightening.** The chains of simplices that meet the submanifold span simplices with vertices `p s`. Near the top
simplex `t` a map close to the identity carries them onto the pieces of the plane `o + W`. -/
theorem straighten {N n : ℕ} (L K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (p p₀ : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)))
    (Z : Set (Finset (EuclideanSpace ℝ (Fin N)))) (S : Finset (EuclideanSpace ℝ (Fin N)) → Finset (Finset (EuclideanSpace ℝ (Fin N))))
    (hS : ∀ s τ, τ ∈ S s ↔ τ ⊆ s ∧ τ ∈ Z)
    (hcovL : ∀ x, ∃ t ∈ L.faces, t.card = N + 1 ∧ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    (hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1)
    (hlf : ∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite)
    (hZ : ∀ τ ∈ Z, τ.card + n = N + 1)
    (hp : ∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s)
    (hpS : ∀ s, (S s).Nonempty → p s = ((S s).card : ℝ)⁻¹ • ∑ τ ∈ S s, p₀ τ)
    (hK : ∀ c : Finset (EuclideanSpace ℝ (Fin N)), c ∈ K.faces ↔ ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧
      (∀ s ∈ C, s ∈ L.faces) ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧ (c : Set (EuclideanSpace ℝ (Fin N))) = p '' C)
    {θ η δ c : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hδ : 0 < δ) (hc : 0 < c) (hδc : δ ≤ c * (η * θ * θ))
    (hball : ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) → C.card = N + 1 →
      ∀ t ∈ L.faces, t.card = N + 1 → (∀ s ∈ C, s ∈ L.faces ∧ s ⊆ t) →
      ∃ z, closedBall z (η * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))))
    (hgr : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N))))
    (hd : ∀ t ∈ L.faces, t.card = N + 1 → 0 < diam (t : Set (EuclideanSpace ℝ (Fin N))))
    (t : Finset (EuclideanSpace ℝ (Fin N))) (ht : t ∈ L.faces) (htc : t.card = N + 1)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hW : Module.finrank ℝ W = n) (o : (EuclideanSpace ℝ (Fin N)))
    (h1 : ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ τ ⊆ t', τ ∈ Z →
      ∃ q ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), q - o ∈ W ∧ dist (p₀ τ) q ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    (h2 : ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ τ ⊆ t', τ.card + n = N + 1 →
      (∃ q ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), q - o ∈ W) → τ ∈ Z)
    (h3 : ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ s ⊆ t', s.Nonempty →
      s.card + n ≤ N → ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), x - o ∉ W) :
    ∃ Ψ : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)), (∀ x y, ‖(Ψ x - x) - (Ψ y - y)‖ ≤ c * ‖x - y‖) ∧
      (∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ x ∈ convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin N))),
        dist (Ψ x) x ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty →
        IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) → (∀ s ∈ C, s.Nonempty ∧ s ⊆ t' ∧ (S s).Nonempty) →
        ∀ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))), Ψ x - o ∈ W) ∧
      ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ y ∈ convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin N))),
        y - o ∈ W → ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧
          (∀ s ∈ C, s.Nonempty ∧ s ⊆ t' ∧ (S s).Nonempty) ∧
          ∃ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))), Ψ x = y := by
  classical
  obtain ⟨hinj, hcovK, hlfK, htopK⟩ := derived_facts L K p hpure hlf hp hK
  have hD : 0 < δ * diam (t : Set (EuclideanSpace ℝ (Fin N))) := mul_pos hδ (hd t ht htc)
  -- the points of the plane
  have hq : ∀ τ, ∃ q, ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → τ ⊆ t' → τ ∈ Z →
      q ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))) ∧ q - o ∈ W ∧ dist (p₀ τ) q ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro τ
    by_cases h : ∃ t' ∈ L.faces, t'.card = N + 1 ∧ (∃ v ∈ t, v ∈ t') ∧ τ ⊆ t' ∧ τ ∈ Z
    · obtain ⟨t', a1, a2, a3, a4, a5⟩ := h
      obtain ⟨q, hq⟩ := h1 t' a1 a2 a3 τ a4 a5
      exact ⟨q, fun _ _ _ _ _ _ => hq⟩
    · exact ⟨0, fun t' a1 a2 a3 a4 a5 => absurd ⟨t', a1, a2, a3, a4, a5⟩ h⟩
  choose q₀ hq₀ using hq
  let q : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun s => ((S s).card : ℝ)⁻¹ • ∑ τ ∈ S s, q₀ τ
  let good : Finset (EuclideanSpace ℝ (Fin N)) → Prop := fun s =>
    (S s).Nonempty ∧ ∃ t' ∈ L.faces, t'.card = N + 1 ∧ (∃ v ∈ t, v ∈ t') ∧ s ⊆ t'
  let F : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun s => if good s then q s - p s else 0
  have hFn : ∀ s, ‖F s‖ ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro s
    by_cases hs : good s
    · obtain ⟨hne, t', a1, a2, a3, a4⟩ := hs
      have : F s = q s - p s := if_pos ⟨hne, t', a1, a2, a3, a4⟩
      rw [this, hpS s hne]
      exact average_near (S s) hne p₀ q₀ fun τ hτ =>
        (hq₀ τ t' a1 a2 a3 (((hS s τ).1 hτ).1.trans a4) ((hS s τ).1 hτ).2).2.2
    · have : F s = 0 := if_neg hs
      rw [this, norm_zero]
      exact hD.le
  let f : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun v => if h : ∃ s ∈ L.faces, p s = v then F h.choose else 0
  have hf : ∀ s ∈ L.faces, f (p s) = F s := by
    intro s hs
    have h : ∃ s' ∈ L.faces, p s' = p s := ⟨s, hs, rfl⟩
    have e1 : f (p s) = F h.choose := dif_pos h
    rw [e1, hinj h.choose_spec.1 hs h.choose_spec.2]
  -- a full flag spans a top simplex of the derived subdivision
  have hfull : ∀ t' ∈ L.faces, t'.card = N + 1 → ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty →
      IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) → (∀ s ∈ C, s.Nonempty ∧ s ⊆ t') →
      ∃ u ∈ K.faces, u.card = N + 1 ∧ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ⊆ (u : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t' ht' ht'c C hC hch hCt
    obtain ⟨C', a1, a2, a3, a4⟩ := full_chain t' ht'c C hC hch hCt
    have hCL : ∀ s ∈ C', s ∈ L.faces := fun s hs => L.down_closed ht' (a3 s hs).2 (a3 s hs).1
    refine ⟨C'.image p, (hK _).2 ⟨C', hC.mono a1, hCL, a2, Finset.coe_image⟩, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (hinj.mono fun s hs => hCL s hs), a4]
    · rw [Finset.coe_image]
      exact image_mono (Finset.coe_subset.2 a1)
  obtain ⟨Φ, hΦ, hΦG⟩ := pl_extension K (fun x => by
      obtain ⟨t', ht', ht'c, hx⟩ := hcovL x
      obtain ⟨C, a1, a2, a3, a4⟩ := hcovK t' ht' ht'c x hx
      obtain ⟨u, b1, b2, b3⟩ := hfull t' ht' ht'c C a1 a2 a3
      exact ⟨u, b1, b2, convexHull_mono b3 a4⟩) hlfK f hc (fun u hu huc => by
      obtain ⟨C, t', ht', ht'c, a1, a2, a3, a4⟩ := htopK u hu huc
      obtain ⟨z, hz⟩ := hball C a1 a2 t' ht' ht'c a3
      refine ⟨z, η * diam (t' : Set (EuclideanSpace ℝ (Fin N))), mul_pos hη (hd t' ht' ht'c), by rw [a4]; exact hz, ?_⟩
      intro v hv
      obtain ⟨s, hs, rfl⟩ := (a4 ▸ Finset.mem_coe.2 hv : v ∈ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
      obtain ⟨hsL, hst'⟩ := a3 s hs
      rw [hf s hsL]
      by_cases hg : good s
      · refine (hFn s).trans ?_
        obtain ⟨_, t'', b1, b2, b3, b4⟩ := hg
        obtain ⟨w, hw⟩ := L.nonempty_of_mem_faces hsL
        have e1 := hgr t ht t'' b1 htc b2 b3
        have e2 := hgr t'' b1 t' ht' b2 ht'c ⟨w, b4 hw, hst' hw⟩
        calc δ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ c * (η * θ * θ) * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by gcongr
          _ = c * η * (θ * (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))) := by ring
          _ ≤ c * η * (θ * diam (t'' : Set (EuclideanSpace ℝ (Fin N)))) := by gcongr
          _ ≤ c * η * diam (t' : Set (EuclideanSpace ℝ (Fin N))) := by gcongr
          _ = _ := by ring
      · have : F s = 0 := if_neg hg
        rw [this, norm_zero]
        have := hd t' ht' ht'c
        positivity)
  -- the map is affine on the simplex of each chain
  have key : ∀ t' ∈ L.faces, t'.card = N + 1 → ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty →
      IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) → (∀ s ∈ C, s.Nonempty ∧ s ⊆ t') →
      ∃ G : (EuclideanSpace ℝ (Fin N)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin N)), (∀ s ∈ C, G (p s) = F s) ∧
        ∀ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))), Φ x = G x := by
    intro t' ht' ht'c C hC hch hCt
    obtain ⟨u, b1, b2, b3⟩ := hfull t' ht' ht'c C hC hch hCt
    obtain ⟨G, hG1, hG2⟩ := hΦG u b1 b2
    refine ⟨G, fun s hs => ?_, fun x hx => hG2 x (convexHull_mono b3 hx)⟩
    rw [hG1 _ (Finset.mem_coe.1 (b3 ⟨s, hs, rfl⟩)),
      hf s (L.down_closed ht' (hCt s hs).2 (hCt s hs).1)]
  have hqW : ∀ s, good s → q s - o ∈ W := by
    rintro s ⟨hne, t', a1, a2, a3, a4⟩
    exact average_mem W o (S s) hne q₀ fun τ hτ =>
      (hq₀ τ t' a1 a2 a3 (((hS s τ).1 hτ).1.trans a4) ((hS s τ).1 hτ).2).2.1
  have hpq : ∀ s, good s → p s + F s = q s := fun s hs => by
    have : F s = q s - p s := if_pos hs
    rw [this]; abel
  refine ⟨fun x => x + Φ x, fun x y => ?_, fun t' ht' ht'c hadj x hx => ?_,
    fun t' ht' ht'c hadj C hC hch hCt x hx => ?_, fun t' ht' ht'c hadj y hy hyW => ?_⟩
  · rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hΦ x y
  · obtain ⟨C, a1, a2, a3, a4⟩ := hcovK t' ht' ht'c x hx
    obtain ⟨G, hG1, hG2⟩ := key t' ht' ht'c C a1 a2 a3
    rw [dist_eq_norm, add_sub_cancel_left, hG2 x a4]
    have h5 : convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))) ⊆ G ⁻¹' closedBall 0 (δ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) := by
      refine convexHull_min ?_ ((convex_closedBall _ _).affine_preimage _)
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_preimage, mem_closedBall_zero_iff, hG1 s hs]
      exact hFn s
    exact mem_closedBall_zero_iff.1 (h5 a4)
  · obtain ⟨G, hG1, hG2⟩ := key t' ht' ht'c C hC hch fun s hs => ⟨(hCt s hs).1, (hCt s hs).2.1⟩
    have hconv : Convex ℝ {y : (EuclideanSpace ℝ (Fin N)) | y - o ∈ W} := by
      intro a ha b hb r s hr hs hrs
      have : r • a + s • b - o = r • (a - o) + s • (b - o) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hrs, one_smul]
      show r • a + s • b - o ∈ W
      rw [this]
      exact W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)
    have h5 : convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))) ⊆
        (AffineMap.id ℝ (EuclideanSpace ℝ (Fin N)) + G) ⁻¹' {y : (EuclideanSpace ℝ (Fin N)) | y - o ∈ W} := by
      refine convexHull_min ?_ (hconv.affine_preimage _)
      rintro _ ⟨s, hs, rfl⟩
      show p s + G (p s) - o ∈ W
      have hg : good s := ⟨(hCt s hs).2.2, t', ht', ht'c, hadj, (hCt s hs).2.1⟩
      rw [hG1 s hs, hpq s hg]
      exact hqW s hg
    show x + Φ x - o ∈ W
    rw [hG2 x hx]
    exact h5 hx
  · have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
    have hsec : ∀ s ⊆ t', s.Nonempty → (∃ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), x - o ∈ W) →
        ∀ v ∈ s, ∃ τ ∈ S s, v ∈ τ := by
      intro s hs _ hsW v hv
      obtain ⟨τ, c1, c2, c3, c4⟩ := plane_section W o s (fun s' hs' hne hcard => by
        rw [hW, hN] at hcard
        exact h3 t' ht' ht'c hadj s' (hs'.trans hs) hne hcard) hsW hv
      rw [hW, hN] at c3
      exact ⟨τ, (hS s τ).2 ⟨c1, h2 t' ht' ht'c hadj τ (c1.trans hs) c3 c4⟩, c2⟩
    obtain ⟨C, a1, a2, a3, a4⟩ := chain_cover W o q _ t' rfl (fun s hs hsne hsW => by
      obtain ⟨v, hv⟩ := hsne
      obtain ⟨τ, hτ, -⟩ := hsec s hs ⟨v, hv⟩ hsW v hv
      refine ⟨hqW s ⟨⟨τ, hτ⟩, t', ht', ht'c, hadj, hs⟩, ?_⟩
      refine average_pos s (S s) (fun τ hτ => ((hS s τ).1 hτ).1) ⟨τ, hτ⟩ q₀ (fun τ hτ => ?_)
        (hsec s hs ⟨v, hv⟩ hsW)
      obtain ⟨hτs, hτZ⟩ := (hS s τ).1 hτ
      obtain ⟨b1, b2, -⟩ := hq₀ τ t' ht' ht'c hadj (hτs.trans hs) hτZ
      obtain ⟨a, c1, c2, c3⟩ := (mem_hull_iff _ _).1 b1
      refine ⟨a, fun w hw => lt_of_le_of_ne (c1 w hw) fun h0 => ?_, c2, c3⟩
      have h6 := mem_hull_erase τ a c1 c2 hw h0.symm
      rw [c3] at h6
      refine h3 t' ht' ht'c hadj (τ.erase w) ((Finset.erase_subset _ _).trans (hτs.trans hs)) ?_ ?_ _ h6 b2
      · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h6⟩)
      · have := hZ τ hτZ
        have h7 := Finset.card_erase_add_one hw
        omega) y hy hyW
    have hC : ∀ s ∈ C, s.Nonempty ∧ s ⊆ t' ∧ (S s).Nonempty := fun s hs => by
      obtain ⟨c1, ⟨v, hv⟩, c3⟩ := a3 s hs
      obtain ⟨τ, hτ, -⟩ := hsec s c1 ⟨v, hv⟩ c3 v hv
      exact ⟨⟨v, hv⟩, c1, ⟨τ, hτ⟩⟩
    obtain ⟨G, hG1, hG2⟩ := key t' ht' ht'c C a1 a2 fun s hs => ⟨(hC s hs).1, (hC s hs).2.1⟩
    have h5 : q '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) = (AffineMap.id ℝ (EuclideanSpace ℝ (Fin N)) + G) '' (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))) := by
      rw [image_image]
      refine image_congr fun s hs => ?_
      show q s = p s + G (p s)
      rw [hG1 s hs, hpq s ⟨(hC s hs).2.2, t', ht', ht'c, hadj, (hC s hs).2.1⟩]
    rw [h5, ← AffineMap.image_convexHull] at a4
    obtain ⟨x, hx, hxy⟩ := a4
    refine ⟨C, a1, a2, hC, x, hx, ?_⟩
    show x + Φ x = y
    rw [hG2 x hx]
    exact hxy

/-- The polyhedron cut out by a fat triangulation in general position, for a retraction `F` that is close to linear
projections at the scale of the triangulation. -/
theorem cut (h1 : H1) (h2 : H2) {n N : ℕ} (hN : 1 ≤ N) {θ ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ κ : ℝ, 0 < κ ∧
    ∀ (M : Type) (i : M → (EuclideanSpace ℝ (Fin N))) (F : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N))) (P : M → (EuclideanSpace ℝ (Fin N)) →L[ℝ] (EuclideanSpace ℝ (Fin N))) (l : M → ℝ),
    (∀ x, ∃ m, F x = i m) → (∀ m, F (i m) = i m) → (∀ m, 1 ≤ l m) →
    (∀ m v, ‖P m v‖ ≤ l m * ‖v‖) → (∀ m v, P m (P m v) = P m v) →
    (∀ m, Module.finrank ℝ (LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) = n) →
    ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)), L.space = univ →
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) →
    (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
      ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
      θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ s ⊆ t, s.Nonempty → s.card + n ≤ N →
      ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), ∀ m : M, ρ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ dist x (i m)) →
    (∀ m, ∀ t ∈ L.faces, t.card = N + 1 → i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) → ∀ x y,
      dist x (i m) ≤ 8 * diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ → dist y (i m) ≤ 8 * diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ →
      ‖F x - F y - P m (x - y)‖ ≤ κ / l m ^ 4 * ‖x - y‖) →
    ∃ K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      (∀ x, ∃ O ∈ nhds x, {s ∈ K.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
      (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) ∧
      (∀ u ∈ K.faces, ∃ t ∈ L.faces, t.card = N + 1 ∧
        convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))) ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ∧ ∃ m, i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ u ∈ K.faces, ∀ x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))),
        ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧
      (∀ x ∈ K.space, ∃ e : ℝ, 0 < e ∧ ∀ y ∈ K.space, dist (F x) (F y) ≤ e →
        ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧
      ∀ m, ∃ x ∈ K.space, F x = i m := by
  classical
  obtain ⟨R, hR, hR1, hstar⟩ := star_neighbourhood N hθ
  set s₀ := R * θ / 100 with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  set e := ρ / 2 ^ (N + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨η₀, hη₀, h1⟩ := h1 N θ e hθ he0
  set η := min η₀ 1 with hη
  have hη0 : 0 < η := lt_min hη₀ one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨κ₀, hκ₀, h2⟩ := h2 n N (ρ * θ ^ 2 / 2) (s₀ * η * θ ^ 3 / 2) (by positivity) (by positivity)
  refine ⟨min κ₀ (min s₀ (ρ * θ ^ 2 / 8)), by positivity, ?_⟩
  set κ := min κ₀ (min s₀ (ρ * θ ^ 2 / 8)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ κ₀ := min_le_left _ _
  have hκ2 : κ ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ ρ * θ ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  intro M i F P l hF hFi hl hP hPP hrk L hsp hpure hlf hfat hgr hav hAL
  have hNf : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  have hcovL : ∀ x, ∃ t ∈ L.faces, t.card = N + 1 ∧ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro x
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 (hsp ▸ mem_univ x : x ∈ L.space)
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, convexHull_mono (Finset.coe_subset.2 hst) hx⟩
  have hd : ∀ t ∈ L.faces, t.card = N + 1 → 0 < diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t _ htc
    refine lt_of_le_of_ne diam_nonneg fun h0 => ?_
    have h1 : t.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have := dist_le_diam_of_mem t.finite_toSet.isBounded ha hb
      rw [← h0] at this
      exact dist_le_zero.1 this
    omega
  have hdia : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
      dist x y ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t x hx y hy
    rw [← convexHull_diam]
    exact dist_le_diam_of_mem (isBounded_convexHull.2 t.finite_toSet.isBounded) hx hy
  have hadj : ∀ t ∈ L.faces, t.card = N + 1 → ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') →
      diam (t' : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ := by
    rintro t ht htc t' ht' ht'c ⟨v, hv, hv'⟩
    rw [le_div_iff₀ hθ, mul_comm]
    exact hgr t' ht' t ht ht'c htc ⟨v, hv', hv⟩
  have hdθ : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ := fun t => by
    rw [le_div_iff₀ hθ]
    exact mul_le_of_le_one_right diam_nonneg hθ1
  have hnear : ∀ m, ∀ t ∈ L.faces, t.card = N + 1 → i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ x ∈ convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin N))),
      dist x (i m) ≤ 2 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ) := by
    rintro m t ht htc hm t' ht' ht'c ⟨v, hv, hv'⟩ x hx
    have a1 := hadj t ht htc t' ht' ht'c ⟨v, hv, hv'⟩
    have a2 := hdia t' x hx v (subset_convexHull ℝ _ hv')
    have a3 := hdia t v (subset_convexHull ℝ _ hv) (i m) hm
    linarith [dist_triangle x v (i m), hdθ t]
  have hself : ∀ t ∈ L.faces, ∃ v ∈ t, v ∈ t := fun t ht => by
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht
    exact ⟨v, hv, hv⟩
  have hPid : ∀ m, ∀ w ∈ LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))), P m w = w := by
    rintro m _ ⟨v, rfl⟩
    exact hPP m v
  have hnN : ∀ _ : M, n ≤ N := fun m => by
    have := Submodule.finrank_le (LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))))
    rwa [hrk m, hNf] at this
  have hkl : ∀ m, κ / l m ^ 4 ≤ κ := fun m => div_le_self hκ0.le (one_le_pow₀ (hl m))
  -- small faces do not meet the tangent planes
  have hT : ∀ m, ∀ t ∈ L.faces, t.card = N + 1 → i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ s ⊆ t', s.Nonempty → s.card + n ≤ N →
      ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), x - i m ∉ LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) := by
    intro m t ht htc hm t' ht' ht'c htt' s hs hsne hsc x hx hxW
    have hdt := hd t ht htc
    have hD : 0 < diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ := by positivity
    have a1 := hnear m t ht htc hm t' ht' ht'c htt' x (convexHull_mono (Finset.coe_subset.2 hs) hx)
    have h8 : 8 * diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ = 8 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ) := by ring
    have a2 := hAL m t ht htc hm x (i m) (by rw [h8]; linarith) (by rw [dist_self]; positivity)
    obtain ⟨m', hm'⟩ := hF x
    rw [hPid m _ hxW, hFi, sub_sub_sub_cancel_right, hm', ← dist_eq_norm, ← dist_eq_norm,
      dist_comm] at a2
    have a3 := hav t' ht' ht'c s hs hsne hsc x hx m'
    have a4 := hgr t ht t' ht' htc ht'c htt'
    have a5 : κ / l m ^ 4 * dist x (i m) ≤ ρ * θ ^ 2 / 8 * (2 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ)) := by
      exact mul_le_mul ((hkl m).trans hκ3) a1 dist_nonneg (by positivity)
    have a6 : ρ * θ ^ 2 / 8 * (2 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ)) = ρ * (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) / 4 := by
      field_simp; ring
    have a7 : ρ * (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ≤ ρ * diam (t' : Set (EuclideanSpace ℝ (Fin N))) := by gcongr
    have a8 : 0 < ρ * (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) := by positivity
    linarith
  -- comparison of the submanifold and its tangent planes on the transverse faces
  have hcmp : ∀ m, ∀ t ∈ L.faces, t.card = N + 1 → i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ t' ∈ L.faces, t'.card = N + 1 → (∃ v ∈ t, v ∈ t') → ∀ τ ⊆ t', τ.card + n = N + 1 →
      (∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), F x = x → ∃ y ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))),
        y - i m ∈ LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) ∧
          dist x y ≤ s₀ * η * θ ^ 2 / l m ^ 3 * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
      ∀ y ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), y - i m ∈ LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) →
        ∃ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))), F x = x := by
    intro m t ht htc hm t' ht' ht'c htt' τ hτ hτc
    have hdt := hd t ht htc
    have hl0 : 0 < l m := by linarith [hl m]
    have hD : 0 < diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ := by positivity
    have hτne : τ.Nonempty := Finset.card_pos.1 (by have := hnN m; omega)
    have h8 : 8 * diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ = 8 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ) := by ring
    obtain ⟨a1, a2⟩ := h2 (l m) (2 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ)) (P m) F (i m) (hl m) (by positivity)
      (hP m) (hPP m) (hrk m) (hFi m) (fun x => by obtain ⟨m', hm'⟩ := hF x; rw [hm', hFi])
      (fun x hx y hy => by
        rw [mem_closedBall] at hx hy
        refine (hAL m t ht htc hm x y (by rw [h8]; linarith) (by rw [h8]; linarith)).trans ?_
        gcongr)
      τ hτc (L.indep (L.down_closed ht' hτ hτne))
      (fun x hx => hnear m t ht htc hm t' ht' ht'c htt' x (subset_convexHull ℝ _ (hτ hx)))
      (fun s hs hsne x hx y hy => by
        obtain ⟨m', hm'⟩ := hF y
        have b1 := Finset.card_lt_card hs
        have b2 := hav t' ht' ht'c s (hs.1.trans hτ) hsne (by omega) x hx m'
        rw [← hm', hy] at b2
        have b3 := hgr t ht t' ht' htc ht'c htt'
        calc ρ * θ ^ 2 / 2 * (2 * (diam (t : Set (EuclideanSpace ℝ (Fin N))) / θ)) = ρ * (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) := by
              field_simp
          _ ≤ ρ * diam (t' : Set (EuclideanSpace ℝ (Fin N))) := by gcongr
          _ ≤ _ := b2)
    refine ⟨fun x hx hxF => ?_, fun y hy hyW => ?_⟩
    · obtain ⟨y, b1, b2, b3⟩ := a1 x hx hxF
      refine ⟨y, b1, b2, b3.trans (le_of_eq ?_)⟩
      field_simp
    · obtain ⟨x, b1, b2, -⟩ := a2 y hy hyW
      exact ⟨x, b1, b2⟩
  -- the transverse faces that meet the submanifold, and the chosen points
  let Z : Set (Finset (EuclideanSpace ℝ (Fin N))) := {τ | τ ∈ L.faces ∧ τ.card + n = N + 1 ∧ ∃ m, i m ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N)))}
  let p₀ : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun τ => if h : ∃ m, i m ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))) then i h.choose else 0
  have hp₀ : ∀ τ ∈ Z, p₀ τ ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N))) ∧ ∃ m, p₀ τ = i m := by
    rintro τ ⟨-, -, h⟩
    have : p₀ τ = i h.choose := dif_pos h
    rw [this]
    exact ⟨h.choose_spec, _, rfl⟩
  let S : Finset (EuclideanSpace ℝ (Fin N)) → Finset (Finset (EuclideanSpace ℝ (Fin N))) := fun s => s.powerset.filter (· ∈ Z)
  have hS : ∀ s τ, τ ∈ S s ↔ τ ⊆ s ∧ τ ∈ Z := fun s τ => by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
  have hSmem : ∀ s, (S s).Nonempty → ∃ m, i m ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := by
    rintro s ⟨τ, hτ⟩
    obtain ⟨a1, -, -, m, hm⟩ := (hS s τ).1 hτ
    exact ⟨m, convexHull_mono (Finset.coe_subset.2 a1) hm⟩
  have hScov : ∀ s ∈ L.faces, (S s).Nonempty → ∀ v ∈ s, ∃ τ ∈ S s, v ∈ τ := by
    intro s hs hSs v hv
    obtain ⟨m, hm⟩ := hSmem s hSs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    have hmt := convexHull_mono (Finset.coe_subset.2 hst) hm
    obtain ⟨τ, c1, c2, c3, y, c4, c5⟩ := plane_section (LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) (i m) s
      (fun s' hs' hne hcard => by
        rw [hrk m, hNf] at hcard
        exact hT m t ht htc hmt t ht htc (hself t ht) s' (hs'.trans hst) hne hcard)
      ⟨i m, hm, by rw [sub_self]; exact Submodule.zero_mem _⟩ hv
    rw [hrk m, hNf] at c3
    obtain ⟨x, d1, d2⟩ := (hcmp m t ht htc hmt t ht htc (hself t ht) τ (c1.trans hst) c3).2 y c4 c5
    obtain ⟨m', hm'⟩ := hF x
    refine ⟨τ, (hS s τ).2 ⟨c1, L.down_closed hs c1 ⟨v, c2⟩, c3, m', ?_⟩, c2⟩
    rw [← hm', d2]; exact d1
  have hZw : ∀ τ ∈ Z, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ τ, ρ ≤ a v) ∧ ∑ v ∈ τ, a v = 1 ∧ ∑ v ∈ τ, a v • v = p₀ τ := by
    intro τ hτ
    obtain ⟨b1, m, hm⟩ := hp₀ τ hτ
    obtain ⟨hτL, hτc, -⟩ := hτ
    obtain ⟨t, ht, hτt, htc⟩ := hpure τ hτL
    obtain ⟨a, c1, c2, c3⟩ := (mem_hull_iff _ _).1 b1
    refine ⟨a, fun v hv => ?_, c2, c3⟩
    refine weight_of_dist τ (diam_mono (Finset.coe_subset.2 hτt) t.finite_toSet.isBounded) hρ1
      (hd t ht htc) a c1 c2 hv fun y hy => ?_
    rw [c3, hm, dist_comm]
    have h7 := Finset.card_erase_add_one hv
    exact hav t ht htc (τ.erase v) ((Finset.erase_subset _ _).trans hτt)
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hy⟩)) (by omega) y hy m
  let p : Finset (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun s => if (S s).Nonempty then ((S s).card : ℝ)⁻¹ • ∑ τ ∈ S s, p₀ τ
    else (s.card : ℝ)⁻¹ • ∑ v ∈ s, v
  have hpS : ∀ s, (S s).Nonempty → p s = ((S s).card : ℝ)⁻¹ • ∑ τ ∈ S s, p₀ τ := fun s hs => if_pos hs
  have hpw : ∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, e ≤ a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s := by
    intro s hs
    have hsc : s.card ≤ N + 1 := by
      obtain ⟨t, -, hst, htc⟩ := hpure s hs
      exact htc ▸ Finset.card_le_card hst
    by_cases hSs : (S s).Nonempty
    · obtain ⟨a, c1, c2, c3⟩ := average_interior s (S s) (fun τ hτ => ((hS s τ).1 hτ).1) hSs p₀ hρ.le
        (fun τ hτ => hZw τ ((hS s τ).1 hτ).2)
        (fun v hv => hScov s hs hSs v hv)
      refine ⟨a, fun v hv => le_trans ?_ (c1 v hv), c2, by rw [c3, hpS s hSs]⟩
      rw [he]
      gcongr
      norm_num
    · have h0 : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty_of_mem_faces hs))
      refine ⟨fun _ => (s.card : ℝ)⁻¹, fun v _ => ?_, ?_, ?_⟩
      · rw [he, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h0]
        have h3 : (s.card : ℝ) ≤ 2 ^ (N + 1) := by
          have h4 : s.card ≤ 2 ^ (N + 1) := hsc.trans Nat.lt_two_pow_self.le
          exact_mod_cast h4
        calc ρ * s.card ≤ 1 * s.card := by gcongr
          _ ≤ _ := by rw [one_mul]; exact h3
      · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne']
      · have : p s = (s.card : ℝ)⁻¹ • ∑ v ∈ s, v := if_neg hSs
        rw [this, Finset.smul_sum]
  have hp : ∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s := fun s hs => by
    obtain ⟨a, c1, c2⟩ := hpw s hs
    exact ⟨a, fun v hv => he0.trans_le (c1 v hv), c2⟩
  have hpm : ∀ s ∈ L.faces, p s ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := fun s hs => by
    obtain ⟨a, c1, c2, c3⟩ := hp s hs
    exact (mem_hull_iff _ _).2 ⟨a, fun v hv => (c1 v hv).le, c2, c3⟩
  obtain ⟨K', hK', hball⟩ := h1 L p hfat hpw
  obtain ⟨hinj, -, hlfK, -⟩ := derived_facts L K' p hpure hlf hp hK'
  -- the pieces of the polyhedron
  let X : (EuclideanSpace ℝ (Fin N)) → {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ L.faces ∧ t.card = N + 1} → Prop := fun x t =>
    ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ s ∈ C, s.Nonempty ∧ s ⊆ t.1 ∧ (S s).Nonempty) ∧ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
  obtain ⟨r1, r2, r3⟩ := analysis_core F i
    (fun t : {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ L.faces ∧ t.card = N + 1} => convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin N))))
    (fun t => diam (t.1 : Set (EuclideanSpace ℝ (Fin N)))) (fun t t' => ∃ v ∈ t.1, v ∈ t'.1) X
    (fun m => LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) P l hθ hθ1 hR hR1 hs₀
    (fun t => hd t.1 t.2.1 t.2.2) hl hP (fun m v => ⟨v, rfl⟩) hPid hF hFi
    (fun x => by obtain ⟨t, a1, a2, a3⟩ := hcovL x; exact ⟨⟨t, a1, a2⟩, a3⟩)
    (fun t => hdia t.1) (fun t => hself t.1 t.2.1)
    (fun t t' h => ⟨hadj t.1 t.2.1 t.2.2 t'.1 t'.2.1 t'.2.2 h, by
      obtain ⟨v, hv, hv'⟩ := h
      exact ⟨v, subset_convexHull ℝ _ hv, subset_convexHull ℝ _ hv'⟩⟩)
    (fun t t' x y hx hy hxy => hstar L hsp hpure hlf hfat hgr t.1 t.2.1 t'.1 t'.2.1 t.2.2 t'.2.2
      x hx y hy hxy)
    (fun m t hm x y hx hy => by
      refine (hAL m t.1 t.2.1 t.2.2 hm x y hx hy).trans ?_
      have hl0 : 0 < l m := by linarith [hl m]
      gcongr
      · exact hl m
      · norm_num)
    (by
      rintro x t ⟨C, ⟨s, hs⟩, a2, a3, a4⟩
      refine ⟨convexHull_min ?_ (convex_convexHull ℝ _) a4, ?_⟩
      · rintro _ ⟨s', hs', rfl⟩
        exact convexHull_mono (Finset.coe_subset.2 (a3 s' hs').2.1)
          (hpm s' (L.down_closed t.2.1 (a3 s' hs').2.1 (a3 s' hs').1))
      · obtain ⟨m, hm⟩ := hSmem s (a3 s hs).2.2
        exact ⟨m, convexHull_mono (Finset.coe_subset.2 (a3 s hs).2.1) hm⟩)
    (by
      intro m t hm
      have hl0 : 0 < l m := by linarith [hl m]
      obtain ⟨Ψ, a1, a2, a3, a4⟩ := straighten (n := n) L K' p p₀ Z S hS hcovL hpure hlf
        (fun τ hτ => hτ.2.1) hp hpS hK' (θ := θ) (η := η) (δ := s₀ * η * θ ^ 2 / l m ^ 3)
        (c := s₀ / l m ^ 3) hθ hη0 (by positivity) (by positivity) (le_of_eq (by ring))
        (fun C b1 b2 t' b3 b4 b5 => by
          obtain ⟨z, hz⟩ := hball C b1 b2 t' b3 b4 b5
          exact ⟨z, (closedBall_subset_closedBall
            (mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg)).trans hz⟩)
        hgr hd t.1 t.2.1 t.2.2 (LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) (hrk m) (i m)
        (fun t' b1 b2 b3 τ b4 b5 => by
          obtain ⟨c1, m', c2⟩ := hp₀ τ b5
          exact (hcmp m t.1 t.2.1 t.2.2 hm t' b1 b2 b3 τ b4 b5.2.1).1 _ c1 (by rw [c2, hFi]))
        (fun t' b1 b2 b3 τ b4 b5 b6 => by
          obtain ⟨y, c1, c2⟩ := b6
          obtain ⟨x, d1, d2⟩ := (hcmp m t.1 t.2.1 t.2.2 hm t' b1 b2 b3 τ b4 b5).2 y c1 c2
          obtain ⟨m', hm'⟩ := hF x
          have hτne : τ.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, c1⟩)
          refine ⟨L.down_closed b1 b4 hτne, b5, m', ?_⟩
          rw [← hm', d2]; exact d1)
        (hT m t.1 t.2.1 t.2.2 hm)
      refine ⟨Ψ, a1, fun t' h x hx => (a2 t'.1 t'.2.1 t'.2.2 h x hx).trans ?_, ?_, ?_⟩
      · have hdt := hd t.1 t.2.1 t.2.2
        have b1 : η * θ ^ 2 ≤ 1 := mul_le_one₀ hη1 (by positivity) (pow_le_one₀ hθ.le hθ1)
        have b2 := hdθ t.1
        calc s₀ * η * θ ^ 2 / l m ^ 3 * diam (t.1 : Set (EuclideanSpace ℝ (Fin N)))
            = s₀ / l m ^ 3 * (η * θ ^ 2) * diam (t.1 : Set (EuclideanSpace ℝ (Fin N))) := by ring
          _ ≤ s₀ / l m ^ 3 * 1 * (diam (t.1 : Set (EuclideanSpace ℝ (Fin N))) / θ) := by gcongr
          _ = _ := by rw [mul_one]
      · rintro t' x h ⟨C, b1, b2, b3, b4⟩
        exact a3 t'.1 t'.2.1 t'.2.2 h C b1 b2 b3 x b4
      · intro t' y h hy hyW
        obtain ⟨C, b1, b2, b3, x, b4, b5⟩ := a4 t'.1 t'.2.1 t'.2.2 h y hy hyW
        exact ⟨x, ⟨C, b1, b2, b3, b4⟩, b5⟩)
  -- the polyhedron
  let G : Set (Finset (EuclideanSpace ℝ (Fin N))) := {u | ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧
    (∀ s ∈ C, s ∈ L.faces ∧ (S s).Nonempty) ∧ IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧
      (u : Set (EuclideanSpace ℝ (Fin N))) = p '' C}
  have hGK : G ⊆ K'.faces := by
    rintro u ⟨C, a1, a2, a3, a4⟩
    exact (hK' u).2 ⟨C, a1, fun s hs => (a2 s hs).1, a3, a4⟩
  let K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)) :=
    { faces := G
      isRelLowerSet_faces := by
        intro u hu
        refine ⟨K'.nonempty_of_mem_faces (hGK hu), fun v hvu hv => ?_⟩
        obtain ⟨C, a1, a2, a3, a4⟩ := hu
        have a5 : (v : Set (EuclideanSpace ℝ (Fin N))) = p '' ((C.filter fun s => p s ∈ v : Finset (Finset (EuclideanSpace ℝ (Fin N)))) : Set (Finset (EuclideanSpace ℝ (Fin N)))) := by
          ext x
          constructor
          · intro hx
            obtain ⟨s, hs, rfl⟩ := (a4 ▸ Finset.coe_subset.2 hvu hx : x ∈ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
            exact ⟨s, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs, hx⟩), rfl⟩
          · rintro ⟨s, hs, rfl⟩
            exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
        refine ⟨C.filter fun s => p s ∈ v, ?_, fun s hs => a2 s (Finset.mem_filter.1 hs).1,
          a3.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)), a5⟩
        obtain ⟨x, hx⟩ := hv
        obtain ⟨s, hs, -⟩ := (a5 ▸ Finset.mem_coe.2 hx : x ∈ p '' _)
        exact ⟨s, hs⟩
      indep := fun hs => K'.indep (hGK hs)
      inter_subset_convexHull := fun hs ht => K'.inter_subset_convexHull (hGK hs) (hGK ht) }
  have hGX : ∀ u ∈ G, ∃ t : {t : Finset (EuclideanSpace ℝ (Fin N)) // t ∈ L.faces ∧ t.card = N + 1},
      ∀ x ∈ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin N))), X x t := by
    rintro u ⟨C, a1, a2, a3, a4⟩
    obtain ⟨s, hs, hmax⟩ := chain_max C a1 a3
    obtain ⟨t, ht, hst, htc⟩ := hpure s (a2 s hs).1
    exact ⟨⟨t, ht, htc⟩, fun x hx => ⟨C, a1, a3, fun s' hs' =>
      ⟨L.nonempty_of_mem_faces (a2 s' hs').1, (hmax s' hs').trans hst, (a2 s' hs').2⟩, a4 ▸ hx⟩⟩
  have hXm : ∀ x t, X x t → x ∈ convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin N))) ∧ ∃ m, i m ∈ convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin N))) := by
    rintro x t ⟨C, ⟨s, hs⟩, a2, a3, a4⟩
    refine ⟨convexHull_min ?_ (convex_convexHull ℝ _) a4, ?_⟩
    · rintro _ ⟨s', hs', rfl⟩
      exact convexHull_mono (Finset.coe_subset.2 (a3 s' hs').2.1)
        (hpm s' (L.down_closed t.2.1 (a3 s' hs').2.1 (a3 s' hs').1))
    · obtain ⟨m, hm⟩ := hSmem s (a3 s hs).2.2
      exact ⟨m, convexHull_mono (Finset.coe_subset.2 (a3 s hs).2.1) hm⟩
  have hsp1 : ∀ x ∈ K.space, ∃ t, X x t := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht⟩ := hGX u hu
    exact ⟨t, ht x hxu⟩
  have hsp2 : ∀ x t, X x t → x ∈ K.space := by
    rintro x t ⟨C, a1, a2, a3, a4⟩
    refine SimplicialComplex.mem_space_iff.2 ⟨C.image p, ⟨C, a1, fun s hs =>
      ⟨L.down_closed t.2.1 (a3 s hs).2.1 (a3 s hs).1, (a3 s hs).2.2⟩, a2, Finset.coe_image⟩, ?_⟩
    rw [Finset.coe_image]
    exact a4
  refine ⟨K, fun x => ?_, ?_, fun u hu => ?_, fun u hu x hx y hy => ?_, fun x hx => ?_, fun m => ?_⟩
  · obtain ⟨O, hO, hfin⟩ := hlfK x
    exact ⟨O, hO, hfin.subset fun u hu => ⟨hGK hu.1, hu.2⟩⟩
  · rintro u ⟨C, a1, a2, a3, a4⟩
    obtain ⟨s, hs, hmax⟩ := chain_max C a1 a3
    obtain ⟨s', hs', hmin⟩ := chain_min C a1 a3
    obtain ⟨t, ht, hst, htc⟩ := hpure s (a2 s hs).1
    obtain ⟨τ, hτ⟩ := (a2 s' hs').2
    obtain ⟨hτs, hτZ⟩ := (hS s' τ).1 hτ
    have hτc := hτZ.2.1
    obtain ⟨C', b1, b2, b3, b4⟩ := chain_extend t n τ ((hτs.trans (hmax s' hs')).trans hst)
      (by omega) C a3 (fun s'' h => ⟨hτs.trans (hmin s'' h), (hmax s'' h).trans hst⟩)
    have hC'L : ∀ s ∈ C', s ∈ L.faces := fun s'' h =>
      L.down_closed ht (b3 s'' h).2 ((L.nonempty_of_mem_faces hτZ.1).mono (b3 s'' h).1)
    refine ⟨C'.image p, ⟨C', a1.mono b1, fun s'' h =>
      ⟨hC'L s'' h, ⟨τ, (hS s'' τ).2 ⟨(b3 s'' h).1, hτZ⟩⟩⟩, b2, Finset.coe_image⟩, ?_, ?_⟩
    · rw [← Finset.coe_subset, a4, Finset.coe_image]
      exact image_mono (Finset.coe_subset.2 b1)
    · rw [Finset.card_image_of_injOn (hinj.mono fun s hs => hC'L s hs), b4]
  · obtain ⟨t, ht⟩ := hGX u hu
    obtain ⟨x, hx⟩ := K'.nonempty_of_mem_faces (hGK hu)
    exact ⟨t.1, t.2.1, t.2.2, fun y hy => (hXm y t (ht y hy)).1,
      (hXm x t (ht x (subset_convexHull ℝ _ hx))).2⟩
  · obtain ⟨t, ht⟩ := hGX u hu
    exact r1 x y t (ht x hx) (ht y hy)
  · obtain ⟨t, ht⟩ := hsp1 x hx
    obtain ⟨e, he, h⟩ := r2 x t ht
    refine ⟨e, he, fun y hy hxy => ?_⟩
    obtain ⟨t', ht'⟩ := hsp1 y hy
    exact h y t' ht' hxy
  · obtain ⟨x, t, hx, hxm⟩ := r3 m
    exact ⟨x, hsp2 x t hx, hxm⟩

/-- **Main theorem**: the two steps imply `H4` of the reduction `mo-309734.R1.H2.R1`. -/
theorem main : H1 → H2 → OMA.R_mo_309734_R1_H2_R1.H4 := by
  intro h1 h2 n N θ ρ hθ hρ M _ _ _ _ _ i hi hic him U r hU hiU hr hri
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- the trivial case of a point
    refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, ?_⟩
    rintro L ⟨hsp, hpure, hlf, -, -⟩ - -
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
    · refine ⟨⊥, by simp [SimplicialComplex.space_bot], fun x hx => ?_, fun s hs => ?_, ?_, fun t ht => ?_⟩
      · rw [SimplicialComplex.space_bot] at hx; exact absurd hx (notMem_empty _)
      · exact absurd hs (notMem_empty _)
      · have : IsEmpty ((⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space) := by
          rw [SimplicialComplex.space_bot]; infer_instance
        exact ⟨Homeomorph.empty, fun x => isEmptyElim x⟩
      · exact absurd ht (notMem_empty _)
    · have hMs : Subsingleton M := ⟨fun a b => hic.injective (Subsingleton.elim _ _)⟩
      obtain rfl : n = 0 := by
        let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 0) := mfderiv (𝓡 n) (𝓡 0) i m
        have h := LinearMap.finrank_le_finrank_of_injective
          (f := (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0))) (him m)
        simpa using h
      refine ⟨L, fun x _ => hiU ⟨m, Subsingleton.elim _ _⟩, fun x _ => hlf x, hpure,
        ⟨{ toFun := fun x => r x
           invFun := fun m => ⟨i m, hsp ▸ mem_univ _⟩
           left_inv := fun x => Subtype.ext (Subsingleton.elim _ _)
           right_inv := fun x => Subsingleton.elim _ _
           continuous_toFun := continuous_of_const fun _ _ => Subsingleton.elim _ _
           continuous_invFun := continuous_of_const fun _ _ => Subtype.ext (Subsingleton.elim _ _) },
          fun x => rfl⟩, fun t _ _ x _ v _ _ => ?_⟩
      exact hsub.elim v 0
  have hθ₁ : 0 < min θ 1 := lt_min hθ one_pos
  have hρ₁ : 0 < min ρ 1 := lt_min hρ one_pos
  obtain ⟨κ, hκ, hcut⟩ := cut h1 h2 (n := n) hN hθ₁ (min_le_right _ _) hρ₁ (min_le_right _ _)
  obtain ⟨Λ, -, hΛ1, g, hg, hgpos, hsc⟩ := retraction_scale i hi hic U r hU hiU hr hri
    (C := 8 / min θ 1) (by positivity) hκ
  obtain ⟨h, hh, hhpos, hhg⟩ := slow_minorant g hg hgpos one_pos
  refine ⟨h, hh, hhpos, ?_⟩
  rintro L ⟨hsp, hpure, hlf, hfat, hgr⟩ hmesh hav
  choose P hP1 hP2 hP3 hP4 using hsc
  -- the scale of the simplices that meet the submanifold
  have hdia : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
      dist x y ≤ diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    intro t x hx y hy
    rw [← convexHull_diam]
    exact dist_le_diam_of_mem (isBounded_convexHull.2 t.finite_toSet.isBounded) hx hy
  have hscale : ∀ m, ∀ t ∈ L.faces, t.card = N + 1 → i m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) →
      diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g (i m) := by
    intro m t ht htc hm
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht
    have a1 := hmesh t ht htc v hv
    have a2 := hhg v (i m) (by
      rw [one_mul]; exact (hdia t v (subset_convexHull ℝ _ hv) _ hm).trans a1)
    rw [one_mul] at a2
    exact a1.trans a2
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := hcut M i (fun y => i (r y)) P (fun m => Λ (i m))
    (fun x => ⟨r x, rfl⟩) (fun m => congrArg i (hri m)) (fun m => hΛ1 _) hP1
    (fun m v => by obtain ⟨u, hu⟩ := hP2 m v; rw [hu]; exact hP3 m u)
    (fun m => by
      let D : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin N)) := mfderiv (𝓡 n) (𝓡 N) i m
      have a1 : LinearMap.range (P m : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) =
          LinearMap.range (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))) := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          obtain ⟨u, hu⟩ := hP2 m v
          exact ⟨u, hu.symm⟩
        · rintro _ ⟨u, rfl⟩
          exact ⟨D u, hP3 m u⟩
      rw [a1, LinearMap.finrank_range_of_inj (f := (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N)))) (him m)]
      simp)
    L hsp hpure hlf
    (fun t ht htc => by
      obtain ⟨c, hc⟩ := hfat t ht htc
      exact ⟨c, (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg)).trans hc⟩)
    (fun t ht t' ht' htc ht'c hv =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg).trans (hgr t ht t' ht' htc ht'c hv))
    (fun t ht htc s hs hsne hsc x hx m =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) diam_nonneg).trans (hav t ht htc s hs hsne hsc x hx m))
    (fun m t ht htc hm x y hx hy => by
      have a1 : 8 * diam (t : Set (EuclideanSpace ℝ (Fin N))) / min θ 1 = 8 / min θ 1 * diam (t : Set (EuclideanSpace ℝ (Fin N))) := by ring
      rw [a1] at hx hy
      have a2 := hP4 m _ (hscale m t ht htc hm)
      exact (convex_closedBall (i m) (8 / min θ 1 * diam (t : Set (EuclideanSpace ℝ (Fin N))))).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz => (a2 z hz).2.1.hasFDerivWithinAt) (fun z hz => (a2 z hz).2.2) hy hx)
  have hKU : ∀ x ∈ K.space, x ∈ U ∧ HasFDerivAt (fun y => i (r y)) (fderiv ℝ (fun y => i (r y)) x) x := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, htc, hut, m, hm⟩ := k3 u hu
    have a1 := hdia t x (hut hxu) _ hm
    have a2 := hP4 m _ (hscale m t ht htc hm) x (a1.trans (by
      have : 1 ≤ 8 / min θ 1 := by
        rw [le_div_iff₀ hθ₁]
        linarith [min_le_right θ 1]
      exact le_mul_of_one_le_left diam_nonneg this))
    exact ⟨a2.1, a2.2.1⟩
  have hsurj : ∀ m, ∃ x ∈ K.space, r x = m := fun m => by
    obtain ⟨x, hx, hxm⟩ := k6 m
    exact ⟨x, hx, hic.injective hxm⟩
  choose q hqK hqr using hsurj
  have hinj : ∀ x ∈ K.space, ∀ y ∈ K.space, r x = r y → x = y := by
    intro x hx y hy hxy
    obtain ⟨e, he, a1⟩ := k5 x hx
    have a2 := a1 y hy (by rw [hxy, dist_self]; exact he.le)
    rw [hxy, sub_self, norm_zero, mul_zero] at a2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 a2)
  refine ⟨K, fun x hx => (hKU x hx).1, fun x _ => k1 x, k2,
    ⟨{ toFun := fun x => r x
       invFun := fun m => ⟨q m, hqK m⟩
       left_inv := fun x => Subtype.ext (hinj _ (hqK _) _ x.2 (hqr _))
       right_inv := fun m => hqr m
       continuous_toFun := (hr.continuousOn.mono fun x hx => (hKU x hx).1).restrict
       continuous_invFun := ?_ }, fun x => rfl⟩, ?_⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun m => ?_) _
    obtain ⟨e, he, a1⟩ := k5 (q m) (hqK m)
    rw [Metric.continuousAt_iff']
    intro ε hε
    have a2 : ∀ᶠ m' in 𝓝 m, dist (i m') (i m) < min e (ε / 2) :=
      hi.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (lt_min he (half_pos hε)))
    filter_upwards [a2] with m' hm'
    have a3 := a1 (q m') (hqK m') (by
      rw [hqr, hqr, dist_comm]; exact (hm'.trans_le (min_le_left _ _)).le)
    rw [hqr, hqr, ← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (i m)] at a3
    linarith [hm'.trans_le (min_le_right _ _)]
  · intro t ht _ x hx v hv hv0
    obtain ⟨a, ha, b, hb, l, rfl⟩ := vectorSpan_eq_diff t (K.nonempty_of_mem_faces ht) hv
    rcases eq_or_ne l 0 with rfl | hl
    · rw [zero_smul]
    have hxK : x ∈ K.space := K.convexHull_subset_space ht hx
    obtain ⟨hxU, hFx⟩ := hKU x hxK
    set F : (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N)) := fun y => i (r y) with hF
    have hDv : fderiv ℝ F x (l • (a - b)) = 0 := by
      have b1 : mfderiv (𝓡 N) (𝓡 N) F x =
          (mfderiv (𝓡 n) (𝓡 N) i (r x)).comp (mfderiv (𝓡 N) (𝓡 n) r x) :=
        mfderiv_comp x (hi.mdifferentiableAt (by simp))
          ((hr.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at b1
      have b2 := congrArg (fun T => T (l • (a - b))) b1
      refine b2.trans ?_
      show (mfderiv (𝓡 n) (𝓡 N) i (r x)) ((mfderiv (𝓡 N) (𝓡 n) r x) (l • (a - b))) = 0
      rw [hv0]
      exact map_zero _
    rw [map_smul, smul_eq_zero, or_iff_right hl, ← sub_sub_sub_cancel_right a b x, map_sub] at hDv
    have hline : ∀ c : (EuclideanSpace ℝ (Fin N)), HasDerivAt (fun s : ℝ => F (x + s • (c - x))) (fderiv ℝ F x (c - x)) 0 := by
      intro c
      have b1 : HasDerivAt (fun s : ℝ => x + s • (c - x)) (c - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c - x)).const_add x
      exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hFx b1 (by simp)
    have hφ := (hline a).sub (hline b)
    rw [hDv, hasDerivAt_iff_isLittleO_nhds_zero] at hφ
    by_contra hne
    have hab : 0 < ‖a - b‖ := by
      rw [norm_pos_iff]
      rintro h0
      exact hne (by rw [h0, smul_zero])
    obtain ⟨δ, hδ, hsm⟩ := Metric.eventually_nhds_iff.1 (hφ.def (show 0 < ‖a - b‖ / 4 by positivity))
    have hs0 : 0 < min (δ / 2) 1 := by positivity
    have c1 := hsm (y := min (δ / 2) 1) (by
      rw [dist_zero_right, Real.norm_of_nonneg hs0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    set s := min (δ / 2) 1 with hs
    have hs1 : s ≤ 1 := min_le_right _ _
    have hmem : ∀ c ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))), x + s • (c - x) ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
      intro c hc
      have := (convex_convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) hx hc (sub_nonneg.2 hs1) hs0.le (by ring)
      convert this using 1
      module
    have c2 := k4 t ht _ (hmem a ha) _ (hmem b hb)
    have c3 : x + s • (a - x) - (x + s • (b - x)) = s • (a - b) := by module
    rw [c3, norm_smul, Real.norm_of_nonneg hs0.le] at c2
    simp only [Pi.sub_apply, zero_add, zero_smul, add_zero, sub_self, sub_zero, smul_zero] at c1
    rw [Real.norm_of_nonneg hs0.le] at c1
    have c4 : 0 < s * ‖a - b‖ := by positivity
    have c5 : ‖F (x + s • (a - x)) - F (x + s • (b - x))‖ ≤ ‖a - b‖ / 4 * s := c1
    have c6 : s * ‖a - b‖ ≤ 2 * ‖F (x + s • (a - x)) - F (x + s • (b - x))‖ := c2
    linarith

end OMA.R_mo_309734_R1_H2_R1_H4_R1
