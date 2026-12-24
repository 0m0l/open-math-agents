import OMAReductions.R_mo_309734_R1
import Mathlib

/-!
# Reduction of mo-309734.R1.H2 (polyhedral approximation of a closed submanifold)

This follows H. Whitney, *Geometric Integration Theory*, Ch. IV, Part B. The four hypotheses are:

* `H1`: `ℝ^N` has fat, locally finite triangulations of arbitrarily small prescribed mesh (no manifold involved);
* `H2`: a fat triangulation stays a fat triangulation when its vertices are moved slightly (no manifold involved);
* `H3`: the vertices can be moved slightly so that the simplices of dimension less than `N - n` avoid the submanifold;
* `H4`: a fine fat triangulation in such a position cuts out the polyhedron.

What is proved here: the choice of the constants and of the mesh (through a slowly varying minorant of a positive
function), and the transfer of the general position estimate to the moved triangulation.
-/

-- Credit: @nlhoahiep

namespace OMA.R_mo_309734_R1_H2_R1

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry

/-- **Fat triangulations of `ℝ^N` with prescribed mesh.** There is `θ > 0`, depending only on `N`, such that for every
positive continuous `g` there is a locally finite triangulation of `ℝ^N` whose `N`-simplices are `θ`-fat (they contain
a ball of radius `θ · diam`), have comparable diameters when they share a vertex, and have diameter at most `g` at their vertices. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → (∀ x, 0 < g x) →
    ∃ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    L.space = univ ∧
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
    (∃ v ∈ t, v ∈ t') →
    θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ t,
    diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g x)

/-- **Stability of fat triangulations.** Moving each vertex of a fat triangulation of `ℝ^N` by at most `δ` times the
diameter of every `N`-simplex containing it gives a triangulation again, which is `θ/4`-fat. -/
def H2 : Prop :=
  ∀ (N : ℕ) (θ : ℝ), 0 < θ → ∃ δ : ℝ, 0 < δ ∧ ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    L.space = univ ∧
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
    (∃ v ∈ t, v ∈ t') →
    θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    ∀ f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ v ∈ t, dist (f v) v ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) →
    InjOn f {v | {v} ∈ L.faces} ∧ ∃ L' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    (∀ s' : Finset (EuclideanSpace ℝ (Fin N)), s' ∈ L'.faces ↔
    ∃ s ∈ L.faces, (s' : Set (EuclideanSpace ℝ (Fin N))) = f '' s) ∧
    L'.space = univ ∧
    (∀ s ∈ L'.faces, ∃ t ∈ L'.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ L'.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L'.faces, t.card = N + 1 → ∃ c, closedBall c ((θ / 4) * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L'.faces, ∀ t' ∈ L'.faces, t.card = N + 1 → t'.card = N + 1 →
    (∃ v ∈ t, v ∈ t') →
    (θ / 4) * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N))))

/-- **General position.** The vertices of a fat triangulation of `ℝ^N`, fine enough with respect to a closed
`n`-dimensional submanifold, can be moved slightly so that all simplices of dimension less than `N - n` stay away from
the submanifold, at a distance proportional to the size of the simplices around them. -/
def H3 : Prop :=
  ∀ (n N : ℕ) (θ δ : ℝ), 0 < θ → 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i →
    Topology.IsClosedEmbedding i → (∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x)) →
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
    ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    L.space = univ ∧
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
    (∃ v ∈ t, v ∈ t') →
    θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ t,
    diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g x) →
    ∃ f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    ∀ t ∈ L.faces, t.card = N + 1 →
    (∀ v ∈ t, dist (f v) v ≤ δ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    ∀ s ⊆ t, s.Nonempty → s.card + n ≤ N →
    ∀ x ∈ convexHull ℝ (f '' (s : Set (EuclideanSpace ℝ (Fin N)))), ∀ m : M,
    ρ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ dist x (i m)

/-- **The transverse polyhedron.** Let `L` be a fat triangulation of `ℝ^N`, fine enough with respect to a closed
`n`-dimensional submanifold `M`, whose simplices of dimension less than `N - n` stay away from `M`. Then the simplices
of `L` that meet `M` give a polyhedron `K` which the retraction `r` maps homeomorphically onto `M`, immersing each
closed `n`-simplex. -/
def H4 : Prop :=
  ∀ (n N : ℕ) (θ ρ : ℝ), 0 < θ → 0 < ρ →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ i →
    Topology.IsClosedEmbedding i → (∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x)) →
    ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M),
    IsOpen U → range i ⊆ U → ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U → (∀ x, r (i x) = x) →
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
    ∀ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
    L.space = univ ∧
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = N + 1) ∧
    (∀ x, ∃ O ∈ nhds x, {s ∈ L.faces | (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ t ∈ L.faces, t.card = N + 1 → ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N))))
    ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.card = N + 1 → t'.card = N + 1 →
    (∃ v ∈ t, v ∈ t') →
    θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ diam (t' : Set (EuclideanSpace ℝ (Fin N)))) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ x ∈ t,
    diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ g x) →
    (∀ t ∈ L.faces, t.card = N + 1 → ∀ s ⊆ t, s.Nonempty → s.card + n ≤ N →
    ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))), ∀ m : M, ρ * diam (t : Set (EuclideanSpace ℝ (Fin N))) ≤ dist x (i m)) →
    ∃ K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)), K.space ⊆ U ∧
    (∀ x ∈ K.space, ∃ O ∈ nhds x, {s ∈ K.faces |
    (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩ O).Nonempty}.Finite) ∧
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) ∧
    (∃ h : K.space ≃ₜ M, ∀ x, h x = r x) ∧
    ∀ t ∈ K.faces, t.card = n + 1 →
    ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
    ∀ v ∈ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin N))),
    mfderiv (𝓡 N) (𝓡 n) r x v = 0 → v = 0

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

/-- Moving the points of a finite set by at most its diameter at most triples the diameter. -/
theorem diam_image_le {E : Type*} [PseudoMetricSpace E] (t : Finset E) (f : E → E)
    (hf : ∀ v ∈ t, dist (f v) v ≤ Metric.diam (t : Set E)) :
    Metric.diam (f '' (t : Set E)) ≤ 3 * Metric.diam (t : Set E) := by
  have hd : 0 ≤ Metric.diam (t : Set E) := Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  have h1 := Metric.dist_le_diam_of_mem t.finite_toSet.isBounded hv hw
  have h2 := dist_triangle4 (f v) v w (f w)
  have h3 := hf v hv
  have h4 := hf w hw
  rw [dist_comm] at h4
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_309734_R1.H2 := by
  classical
  intro h1 h2 h3 h4 n N M _ _ _ _ _ i hi hic hid U r hU hiU hr hri
  obtain ⟨θ, hθ, hL⟩ := h1 N
  obtain ⟨δ, hδ, hS⟩ := h2 N θ hθ
  obtain ⟨ρ, hρ, hG⟩ := h3 n N θ (min δ 1) hθ (lt_min hδ one_pos)
  obtain ⟨a, hac, hap, hA⟩ := hG M i hi hic hid
  obtain ⟨b, hbc, hbp, hB⟩ := h4 n N (θ / 4) (ρ / 3) (by positivity) (by positivity) M i hi hic hid
    U r hU hiU hr hri
  obtain ⟨c, hcc, hcp, hc⟩ := slow_minorant b hbc hbp (C := 4) (by norm_num)
  obtain ⟨L, l1, l2, l3, l4, l5, hmesh⟩ := hL (fun x => min (a x) (c x)) (hac.min hcc)
    (fun x => lt_min (hap x) (hcp x))
  have hgood := And.intro l1 (And.intro l2 (And.intro l3 (And.intro l4 l5)))
  obtain ⟨f, hf⟩ := hA L hgood fun t ht htc x hx => (hmesh t ht htc x hx).trans (min_le_left _ _)
  have hd0 : ∀ t : Finset (EuclideanSpace ℝ (Fin N)),
    0 ≤ Metric.diam (t : Set (EuclideanSpace ℝ (Fin N))) := fun _ => Metric.diam_nonneg
  obtain ⟨hinj, L', hL', hgood'⟩ := hS L hgood f fun t ht htc v hv =>
    ((hf t ht htc).1 v hv).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hd0 t))
  have hf1 : ∀ t ∈ L.faces, t.card = N + 1 → ∀ v ∈ t,
      dist (f v) v ≤ Metric.diam (t : Set (EuclideanSpace ℝ (Fin N))) := fun t ht htc v hv =>
    ((hf t ht htc).1 v hv).trans (mul_le_of_le_one_left (hd0 t) (min_le_right _ _))
  have hinjt : ∀ t ∈ L.faces, Set.InjOn f (t : Set (EuclideanSpace ℝ (Fin N))) := fun t ht =>
    hinj.mono fun v hv => L.down_closed ht (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  -- every top simplex of the new triangulation comes from one of the old triangulation
  have htop : ∀ t' ∈ L'.faces, t'.card = N + 1 → ∃ t ∈ L.faces, t.card = N + 1 ∧
      (t' : Set (EuclideanSpace ℝ (Fin N))) = f '' t := by
    intro t' ht' hc'
    obtain ⟨t, ht, he⟩ := (hL' t').1 ht'
    refine ⟨t, ht, ?_, he⟩
    have h5 : t' = t.image f := by
      apply Finset.coe_injective
      rw [he, Finset.coe_image]
    rw [← hc', h5, Finset.card_image_of_injOn (hinjt t ht)]
  refine hB L' hgood' ?_ ?_
  · intro t' ht' hc' x hx
    obtain ⟨t, ht, htc, he⟩ := htop t' ht' hc'
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht
    have h5 := diam_image_le t f (hf1 t ht htc)
    have h6 : dist x (f v) ≤ Metric.diam (t' : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [← convexHull_diam]
      refine Metric.dist_le_diam_of_mem (isBounded_convexHull.2 t'.finite_toSet.isBounded)
        (subset_convexHull ℝ _ hx) ?_
      refine subset_convexHull ℝ _ ?_
      rw [he]
      exact ⟨v, hv, rfl⟩
    have h7 := hf1 t ht htc v hv
    have h8 := (hmesh t ht htc v hv).trans (min_le_right _ _)
    have h9 := dist_triangle x (f v) v
    rw [he] at h6 ⊢
    have h10 := hc v x (by rw [dist_comm]; linarith)
    linarith [hd0 t]
  · intro t' ht' hc' s' hs' hne hcard x hx m
    obtain ⟨t, ht, htc, he⟩ := htop t' ht' hc'
    have h5 : (s' : Set (EuclideanSpace ℝ (Fin N))) = f '' (t.filter fun v => f v ∈ s' : Finset _) := by
      ext y
      constructor
      · intro hy
        have : y ∈ f '' (t : Set (EuclideanSpace ℝ (Fin N))) := by rw [← he]; exact hs' hy
        obtain ⟨v, hv, rfl⟩ := this
        exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv, hy⟩), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    have h6 : s' = (t.filter fun v => f v ∈ s').image f := by
      apply Finset.coe_injective
      rw [Finset.coe_image]
      exact h5
    have h7 : (t.filter fun v => f v ∈ s').card = s'.card := by
      conv_rhs => rw [h6]
      exact (Finset.card_image_of_injOn ((hinjt t ht).mono (Finset.coe_subset.2
        (Finset.filter_subset _ _)))).symm
    have h8 := (hf t ht htc).2 (t.filter fun v => f v ∈ s') (Finset.filter_subset _ _)
      (Finset.card_pos.1 (by rw [h7]; exact Finset.card_pos.2 hne)) (by rw [h7]; exact hcard) x
      (by rw [← h5]; exact hx) m
    have h9 := diam_image_le t f (hf1 t ht htc)
    rw [he]
    refine le_trans ?_ h8
    calc ρ / 3 * Metric.diam (f '' (t : Set (EuclideanSpace ℝ (Fin N))))
        ≤ ρ / 3 * (3 * Metric.diam (t : Set (EuclideanSpace ℝ (Fin N)))) := by gcongr
      _ = ρ * Metric.diam (t : Set (EuclideanSpace ℝ (Fin N))) := by ring

end OMA.R_mo_309734_R1_H2_R1
